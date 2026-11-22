//! What the exec code of M4 must guarantee: the response-head parser, and the connection as a
//! sans-IO state machine that the shell drives with four kinds of events. The exec types and
//! their spec-level meaning are declared here so that the link between exec results and the
//! spec is part of the frozen spec. There are no exec function bodies in this file.
//!
//! The shell (M5) owns the sockets and the buffers. For each event it calls `step` with the
//! octets it has not yet had consumed from that side (`input`), and it must then:
//!   - drop the first `r.consumed` octets of that side's buffer and keep the rest, in order, in
//!     front of newer octets (S-2);
//!   - write the octets appended to `out_upstream` to the upstream and those appended to
//!     `out_client` to the client, each in order (S-2);
//!   - if `r.close`: write out everything appended so far, then close both connections, and
//!     call `step` no more (S-9); the upstream connection is never reused or pooled (S-1);
//!   - read the client only while `r.want_client_read` (S-10): this is the back-pressure that
//!     serialises exchanges (D-087). Report a client end of stream at most once (ClientEof),
//!     and pass no more client octets after it;
//!   - read the upstream whenever the upstream connection is open, and report every octet read
//!     (UpstreamData) and its end of stream (UpstreamEof) promptly, also while no request is
//!     outstanding (S-11): this is how unsolicited upstream data is detected (P-4);
//!   - drain: after a step that consumed octets and did not close, call `step` again with the
//!     remaining octets of that side before waiting for more input on it, until a call consumes
//!     0 or closes (S-14); report an end of stream only after every octet received on that side
//!     was offered (S-15);
//!   - write to either connection only octets appended by `step`, never its own (S-2, S-17).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::proxy_contract::*;
#[allow(unused_imports)]
use super::response::*;
#[allow(unused_imports)]
use super::response_framing::*;
#[allow(unused_imports)]
use super::response_transform::*;
#[allow(unused_imports)]
use super::connection::*;
#[allow(unused_imports)]
use crate::parse::types::*;

verus! {

// ------------------------------------------------------------------ response-head parser

/// A parsed response head: the status number, where the reason-phrase is, and the field lines
/// in order (spans into the parser's buffer, as M1 `HeadSpans`).
#[derive(Debug)]
pub struct ResponseHeadSpans {
    pub status: u16,
    pub reason: Span,
    pub fields: Vec<FieldSpans>,
}

impl ResponseHeadSpans {
    pub open spec fn wf(&self, len: nat) -> bool {
        &&& self.reason.wf(len)
        &&& forall|i: int| 0 <= i < self.fields@.len() ==> (#[trigger] self.fields@[i]).wf(len)
    }

    pub open spec fn view(&self, buf: Seq<u8>) -> ResponseHead {
        ResponseHead { status: self.status as nat, reason: self.reason.view(buf), fields: fields_view(self.fields@, buf) }
    }
}

/// Result of one call of the streaming response-head parser.
#[derive(Debug)]
pub enum ResponseParseResult {
    Complete { head: ResponseHeadSpans, consumed: usize },
    Incomplete,
    Reject,
}

impl ResponseParseResult {
    pub open spec fn view(&self, buf: Seq<u8>) -> RespParseOutcome {
        match *self {
            ResponseParseResult::Complete { head, consumed } => RespParseOutcome::Complete {
                head: head.view(buf),
                consumed: consumed as nat,
            },
            ResponseParseResult::Incomplete => RespParseOutcome::Incomplete,
            ResponseParseResult::Reject => RespParseOutcome::Reject,
        }
    }

    /// Every span lies inside the consumed prefix; the number of fields respects the limit.
    pub open spec fn wf(&self, len: nat, limits: Limits) -> bool {
        match *self {
            ResponseParseResult::Complete { head, consumed } => {
                &&& consumed <= len
                &&& consumed <= limits.max_head_len
                &&& head.wf(consumed as nat)
                &&& head.fields@.len() <= limits.max_fields
            },
            _ => true,
        }
    }
}

/// The exec response-head parser: `parse_response_head_contract` (response.rs).
pub trait ResponseHeadParser {
    fn parse_response_head(buf: &[u8], limits: &Limits) -> (r: ResponseParseResult)
        ensures
            r.wf(buf@.len(), *limits),
            parse_response_head_contract(buf@, *limits, r.view(buf@)),
    ;
}

// ------------------------------------------------------------------ configuration, exec side

/// Exec form of `ConnConfigView`.
pub struct ConnConfig {
    pub proxy: ProxyConfig,
    pub resp_head_limits: Limits,
    pub resp_body_limits: BodyLimits,
    pub max_interim: usize,
}

impl ConnConfig {
    pub open spec fn view(&self) -> ConnConfigView {
        ConnConfigView {
            proxy: self.proxy.view(),
            resp_head_limits: self.resp_head_limits,
            resp_body_limits: self.resp_body_limits,
            max_interim: self.max_interim as nat,
        }
    }
}

// ------------------------------------------------------------------ the connection, exec side

/// What the shell reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnEvent {
    /// `input` is the unconsumed client octets.
    ClientData,
    /// `input` is the unconsumed upstream octets.
    UpstreamData,
    /// The client stream ended (`input` is ignored).
    ClientEof,
    /// The upstream stream ended (`input` is ignored).
    UpstreamEof,
}

impl ConnEvent {
    pub open spec fn view(&self) -> EventView {
        match *self {
            ConnEvent::ClientData => EventView::ClientData,
            ConnEvent::UpstreamData => EventView::UpstreamData,
            ConnEvent::ClientEof => EventView::ClientEof,
            ConnEvent::UpstreamEof => EventView::UpstreamEof,
        }
    }
}

/// Result of one step: plain data for the shell.
#[derive(Clone, Copy, Debug)]
pub struct ConnStep {
    /// Number of octets of `input` consumed.
    pub consumed: usize,
    /// Close both connections (after writing the output), and call `step` no more.
    pub close: bool,
    /// The shell may read (and report) further client octets.
    pub want_client_read: bool,
}

/// The histories after a step: the consumed prefix of `input` is appended to the client or the
/// upstream input history (according to the event), the octets appended to the output vectors
/// to the output histories; only a ClientData step writes toward the upstream; an end-of-stream
/// event consumes nothing.
pub open spec fn hist_step(
    oh: ConnHist,
    ev: EventView,
    input: Seq<u8>,
    consumed: nat,
    up0: Seq<u8>,
    up1: Seq<u8>,
    cl0: Seq<u8>,
    cl1: Seq<u8>,
    nh: ConnHist,
) -> bool {
    &&& consumed <= input.len()
    &&& up0.is_prefix_of(up1)
    &&& cl0.is_prefix_of(cl1)
    &&& nh.ci == oh.ci + if ev is ClientData { input.subrange(0, consumed as int) } else { Seq::<u8>::empty() }
    &&& nh.ui == oh.ui + if ev is UpstreamData { input.subrange(0, consumed as int) } else { Seq::<u8>::empty() }
    &&& (ev is ClientEof || ev is UpstreamEof) ==> consumed == 0
    &&& nh.uo == oh.uo + up1.subrange(up0.len() as int, up1.len() as int)
    &&& nh.co == oh.co + cl1.subrange(cl0.len() as int, cl1.len() as int)
    &&& !(ev is ClientData) ==> up1 == up0
    &&& nh.ueof == (oh.ueof || ev is UpstreamEof)
    &&& nh.ceof == (oh.ceof || ev is ClientEof)
}

/// The exec connection. The implementer provides one type implementing this trait; the state
/// layout and `inv()` are the implementer's, the contract is frozen here.
pub trait ConnectionCore: Sized {
    spec fn inv(&self) -> bool;

    spec fn config(&self) -> ConnConfigView;

    /// Ghost histories of the four octet streams (connection.rs `ConnHist`).
    spec fn hist(&self) -> ConnHist;

    /// Their meaning (connection.rs `ConnView`), related to them by `conn_inv`.
    spec fn view(&self) -> ConnView;

    spec fn closed(&self) -> bool;

    fn new(cfg: &ConnConfig) -> (c: Self)
        requires
            conn_config_wf(cfg.view()),
        ensures
            c.inv(),
            c.config() == cfg.view(),
            c.hist() == hist_start(),
            c.view() == view_start(),
            !c.closed(),
    ;

    /// One event. With `o`/`n` the state before/after, `ov`/`nv` their views:
    /// (i)    histories grow exactly as `hist_step` says, and `conn_inv` holds (P-1 .. P-4 via
    ///        theorems_m4.rs);
    /// (ii)   bounded output: at most 8 + pseudonym-length octets per consumed octet toward the
    ///        upstream (as M3), and toward the client plus one fixed tail (an error response of
    ///        at most 73 octets, or the 5-octet end of a re-framed body);
    /// (iii)  closing: once closed, nothing is consumed or written; a close is always justified
    ///        (`close_justified`); a completed exchange that requires it closes; an upstream end
    ///        of stream closes; a client end of stream closes unless the proxy is waiting for the
    ///        answer to a completely forwarded request (RFC 9112 §9.6: a half-close "does not
    ///        imply that the client is no longer interested in a response"); left-over upstream
    ///        octets with no request outstanding close (P-4);
    /// (iv)   proxy-generated responses: written only once, only when justified
    ///        (`error_justified`), always followed by close; a close on an upstream event while
    ///        the outstanding request has no final head writes 502; a close on client octets
    ///        before any final head writes 400 or 417, and 417 when no request is outstanding
    ///        and the input starts with a head refused for its Expect (`expect_head`, D-105);
    ///        an upstream end of stream completes a response delimited by it (UntilClose: the
    ///        proxy writes the last chunk);
    /// (v)    progress: a step that consumes nothing from a non-empty input and does not close
    ///        could not have done anything with it: for client octets, the proxy is waiting for
    ///        an answer, or the M3 request side is waiting (`waiting_is_justified`, within
    ///        `wait_bound`); for upstream octets, `resp_waiting_justified`. `want_client_read`
    ///        is exactly: open, client not ended, not waiting for an answer;
    /// (vi)   monotone view: complete requests and complete answers are only appended (D-098);
    /// (vii)  `early` set exactly when a final head is consumed while the request is in progress
    ///        (D-096).
    fn step(&mut self, ev: ConnEvent, input: &[u8], out_upstream: &mut Vec<u8>, out_client: &mut Vec<u8>) -> (r:
        ConnStep)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).config() == old(self).config(),
            // (i)
            hist_step(
                old(self).hist(),
                ev.view(),
                input@,
                r.consumed as nat,
                old(out_upstream)@,
                final(out_upstream)@,
                old(out_client)@,
                final(out_client)@,
                final(self).hist(),
            ),
            conn_inv(final(self).hist(), final(self).view(), final(self).config()),
            // (ii)
            final(self).hist().uo.len() <= (8 + final(self).config().proxy.pseudonym.len()) * final(self).hist().ci.len(),
            final(self).hist().co.len() <= (8 + final(self).config().proxy.pseudonym.len()) * final(self).hist().ui.len()
                + 73,
            // (iii)
            final(self).closed() == r.close,
            old(self).closed() ==> r.close && r.consumed == 0 && final(out_upstream)@ == old(out_upstream)@
                && final(out_client)@ == old(out_client)@ && final(self).view() == old(self).view(),
            !old(self).closed() && r.close ==> close_justified(
                old(self).hist(),
                old(self).view(),
                ev.view(),
                input@,
                final(self).hist(),
                final(self).view(),
                final(self).config(),
            ),
            exchange_closes(final(self).view(), final(self).config()) ==> r.close,
            ev is UpstreamEof ==> r.close,
            final(self).hist().ceof && !awaiting_response(final(self).view()) ==> r.close,
            !old(self).closed() && ev is ClientEof ==> (r.close <==> !awaiting_response(old(self).view())),
            ev is UpstreamData && !outstanding(final(self).view()) && r.consumed < input@.len() ==> r.close,
            // (iv)
            final(self).view().error != old(self).view().error ==> old(self).view().error is None
                && (final(self).view().error matches Some(s) && error_justified(
                s,
                old(self).hist(),
                old(self).view(),
                ev.view(),
                input@,
                final(self).hist(),
                final(self).config(),
            )),
            final(self).view().error is Some ==> r.close,
            !old(self).closed() && r.close && (ev is UpstreamData || ev is UpstreamEof)
                && outstanding(final(self).view()) && final(self).view().fin is None
                ==> final(self).view().error is Some,
            !old(self).closed() && r.close && ev is ClientData && final(self).view().fin is None
                ==> final(self).view().error is Some,
            // D-105 (amends D-093): RFC 9110 §10.1.1 "A server that receives an Expect field
            // value containing a member other than 100-continue MAY respond with a 417
            // (Expectation Failed)"; the proxy does, so that a client retries without it.
            !old(self).closed() && r.close && ev is ClientData && old(self).view().cur is None
                && !awaiting_response(old(self).view()) && expect_head(input@, old(self).config().proxy.head_limits)
                ==> final(self).view().error == Some(417nat),
            !old(self).closed() && ev is UpstreamEof && outstanding(old(self).view())
                && (old(self).view().fin matches Some(f) && response_framing(cur_req(old(self).view()).method, f,
                    old(self).config().resp_body_limits) is UntilClose)
                ==> final(self).view().answers.len() == old(self).view().answers.len() + 1,
            // (v)
            !old(self).closed() && ev is ClientData && r.consumed == 0 && !r.close && input@.len() > 0
                ==> awaiting_response(old(self).view()) || (input@.len() < wait_bound(final(self).config().proxy) && waiting_is_justified(
                old(self).hist().ci,
                input@,
                final(self).config().proxy,
            )),
            !old(self).closed() && ev is UpstreamData && r.consumed == 0 && !r.close && input@.len() > 0
                ==> resp_waiting_justified(old(self).view(), input@, final(self).config()),
            r.want_client_read == (!r.close && !final(self).hist().ceof && !awaiting_response(final(self).view())),
            // (vi) D-098 (M4 review F9): the decomposition only grows. The complete requests and
            //      the complete answers of the state before are a prefix of those after, so the
            //      view at every moment is an extension of the view at every earlier moment and
            //      "answer i was consumed while request i was outstanding" (P-2, P-3) is a
            //      statement about the actual order of events (RFC 9112 §9.2, §9.3.2).
            old(self).view().reqs.is_prefix_of(final(self).view().reqs),
            old(self).view().answers.is_prefix_of(final(self).view().answers),
            // (vii) D-096 (M4 review F4): `early` records exactly that the final head of the
            //      answer was consumed while its request was still in progress (`cur` Some); the
            //      exchange then closes when its answer completes (`exchange_closes`), so body
            //      octets that an upstream which answered early did not read (RFC 9112 §9.3) are
            //      never followed by another request on that upstream connection.
            final(self).view().early == (old(self).view().early || (old(self).view().cur is Some
                && old(self).view().fin is None && final(self).view().fin is Some)),
    ;
}

} // verus!
