//! What the exec code of M3 must guarantee: the head transformation and the request side of the
//! proxy as a sans-IO state machine. The exec types and their spec-level meaning are declared
//! here so that the link between exec results and the spec is part of the frozen spec. There
//! are no exec function bodies in this file.
//!
//! The proxy is fed the octets the client sent (`input`, which the caller owns), says how many
//! it consumed, and appends to `out` the octets to send upstream. Octets not consumed must be
//! presented again, followed by newer ones, in the next call. The ghost history `consumed()` /
//! `emitted()` is every client octet consumed and every upstream octet written so far.
//!
//! Obligations of the caller (the M5 shell), recorded in D-062 and TCB.md S-1 .. S-8:
//! - present unconsumed octets again, in order, before newer ones, and write exactly the
//!   octets appended to `out`, in order, to the upstream (S-2);
//! - never reuse, pool or share the upstream connection unless `idle()` is true (S-1): when
//!   it is false a prefix of a request has been written there, and any further octets on that
//!   connection would be read as part of it (review M-2, `witness_partial_absorbs_next`);
//! - after Rejected: answer 400 and close the client connection (D-041); after Rejected, or at
//!   the end of the client stream, while `idle()` is false: close the upstream connection
//!   (S-1);
//! - after Closed or Rejected forward nothing more from that client (S-3); after Closed:
//!   forward the response(s), then close (RFC 9112 §9.6);
//! - the upstream is an HTTP/1.1 server (D-063, S-4).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::contract::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::body_contract::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::stream::*;
#[allow(unused_imports)]
use crate::parse::types::*;

verus! {

// ------------------------------------------------------------------ configuration, exec side

/// Exec form of `ProxyConfigView`.
pub struct ProxyConfig {
    pub via_pseudonym: Vec<u8>,
    pub head_limits: Limits,
    pub body_limits: BodyLimits,
}

impl ProxyConfig {
    pub open spec fn view(&self) -> ProxyConfigView {
        ProxyConfigView {
            pseudonym: self.via_pseudonym@,
            head_limits: self.head_limits,
            body_limits: self.body_limits,
        }
    }
}

// ------------------------------------------------------------------ head transformation, exec side

/// What the proxy needs to know about an accepted head besides the octets it forwards.
pub struct HeadVerdict {
    pub framing: FramingExec,
    pub close: bool,
}

/// The exec head transformation: given a parsed head (spans into `buf`), it either rejects
/// (None, nothing written) or appends exactly the canonical spelling of the transformed head
/// to `out` and returns the framing of the request and whether it carries "close".
pub trait HeadTransform {
    fn transform_head_exec(head: &HeadSpans, buf: &[u8], cfg: &ProxyConfig, out: &mut Vec<u8>) -> (r: Option<
        HeadVerdict,
    >)
        requires
            head.wf(buf@.len()),
            valid_request_head(head.view(buf@)),
            proxy_config_wf(cfg.view()),
        ensures
            match transform_request_head(head.view(buf@), cfg.view()) {
                Some(h2) => r matches Some(v) && v.framing.view() == request_framing(
                    head.view(buf@),
                    cfg.body_limits,
                ) && v.close == has_close(head.view(buf@)) && final(out)@ == old(out)@ + serialize_request_head(h2),
                None => r is None && final(out)@ == old(out)@,
            },
    ;
}

// ------------------------------------------------------------------ the proxy invariant (T5)

/// The body of the request in progress: `bb` is the body octets consumed so far, `pb` the body
/// octets written for them.
///   ContentLength(n)  every consumed body octet is written at once, and the body is not complete
///   Chunked           `pb` is canonical chunks of content `concat(pieces)`; the consumed octets
///                     are not yet a whole body but can still become one, and the content
///                     written is the start of the content of every body they can become (M2
///                     `data_is_committed`)
///   NoBody, Invalid   impossible (a request without body is complete with its head)
pub open spec fn body_in_progress(f: Framing, bl: BodyLimits, bb: Seq<u8>, pb: Seq<u8>) -> bool {
    match f {
        Framing::ContentLength(n) => pb == bb && bb.len() < n,
        Framing::Chunked => exists|pieces: Seq<Seq<u8>>|
            pb == #[trigger] serialize_chunks(pieces)
            && !has_complete_body_prefix(f, bl, bb)
            && can_still_complete(f, bl, bb)
            && data_is_committed(f, bl, BodyProgress { consumed: bb, data: concat(pieces) }),
        _ => false,
    }
}

/// The request in progress: `tail` is the octets of it consumed so far, `partial` the octets
/// written for it so far. Either nothing of it is consumed or written (its head is not
/// consumed before it is complete and accepted), or its head `hb` is complete, accepted and
/// transformed, the transformed head is written, and the body is in progress.
pub open spec fn partial_ok(tail: Seq<u8>, partial: Seq<u8>, cfg: ProxyConfigView) -> bool {
    ||| tail.len() == 0 && partial.len() == 0
    ||| exists|hb: Seq<u8>, bb: Seq<u8>, head: RequestHead, pb: Seq<u8>|
        tail == hb + bb
        && #[trigger] accepts(hb, head, cfg.head_limits)
        && #[trigger] body_in_progress(request_framing(head, cfg.body_limits), cfg.body_limits, bb, pb)
        && (transform_request_head(head, cfg) matches Some(h2) && partial == serialize_request_head(h2) + pb)
}

/// T5, the running proxy. The client octets consumed so far are complete requests `reqs`
/// (spelled `bs`) followed by the part `tail` of at most one more; the proxy accepted every one
/// of `reqs` and wrote exactly their forwarded spellings (for some cutting `pieces` of their
/// content), followed by the octets `partial` for the request in progress. Only the last
/// complete request may carry "close", and after it nothing is consumed.
pub open spec fn proxy_inv(consumed: Seq<u8>, emitted: Seq<u8>, cfg: ProxyConfigView) -> bool {
    exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>,
           tail: Seq<u8>, partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] partial_ok(tail, partial, cfg)
        && consumed == concat(bs) + tail
        && emitted == concat(emits(outs, pieces, cfg.body_limits)) + partial
        && close_only_last(reqs)
        && (reqs.len() >= 1 && has_close(reqs.last().head) ==> tail.len() == 0)
}

/// Rejection is justified: whatever octets follow `seen`, no run of requests the proxy would
/// accept reaches beyond the first `n` octets.
pub open spec fn nothing_more_accepted(seen: Seq<u8>, n: nat, cfg: ProxyConfigView) -> bool {
    forall|p: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>|
        #[trigger] wire_messages(p, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && (p.is_prefix_of(seen) || seen.is_prefix_of(p))
        ==> p.len() <= n
}

/// `consumed` is complete requests of which the last carries the connection option "close".
pub open spec fn ends_with_close(consumed: Seq<u8>, cfg: ProxyConfigView) -> bool {
    exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>|
        #[trigger] wire_messages(consumed, bs, reqs, cfg.head_limits, cfg.body_limits) && reqs.len() >= 1
            && has_close(reqs.last().head)
}

/// A step that consumes nothing and asks for more input saw fewer octets than this.
pub open spec fn wait_bound(cfg: ProxyConfigView) -> nat {
    (cfg.head_limits.max_head_len + cfg.body_limits.max_trailer_len) as nat
}

/// The proxy is at a message boundary: the client octets consumed so far are exactly a run of
/// complete requests, all accepted. (With `proxy_inv` this also means that the octets written
/// are exactly their forwarded spellings, with no partial request: `thm_boundary_output`.)
pub open spec fn at_boundary(consumed: Seq<u8>, cfg: ProxyConfigView) -> bool {
    exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>|
        #[trigger] wire_messages(consumed, bs, reqs, cfg.head_limits, cfg.body_limits) && #[trigger] proxy_maps(
            reqs,
            outs,
            cfg,
        )
}

/// A step may consume nothing and ask for more (NeedInput) only when nothing can be done with
/// `input` yet. `pre` is the history before the step. One of:
///   - the input is empty;
///   - at a message boundary: no prefix of the input is a complete acceptable head (the head
///     parser's Incomplete, M1 `has_accepted_prefix`);
///   - inside a chunked body (`pre` is complete requests, then an accepted head `hb` with
///     chunked framing, then body octets `bb`): even with the whole input, no complete body
///     exists yet (the decoder's "consumed nothing" case, M2 `decode_step_contract`; it waits
///     for a chunk-size line, or for the whole trailer section and final CRLF).
/// Inside a Content-Length body only the first case applies: available body octets are
/// forwarded at once.
pub open spec fn waiting_is_justified(pre: Seq<u8>, input: Seq<u8>, cfg: ProxyConfigView) -> bool {
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    ||| input.len() == 0
    ||| at_boundary(pre, cfg) && !has_accepted_prefix(input, hl)
    ||| exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, hb: Seq<u8>, head: RequestHead, bb: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, hl, bl)
        && pre == concat(bs) + hb + bb
        && #[trigger] accepts(hb, head, hl)
        && request_framing(head, bl) == Framing::Chunked
        && !#[trigger] has_complete_body_prefix(Framing::Chunked, bl, bb + input)
}

// ------------------------------------------------------------------ the proxy, exec side

/// Status after one step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProxyStatus {
    /// Call again with the unconsumed octets and more.
    NeedInput,
    /// This step found that the client stream can never continue with an accepted request.
    Rejected,
    /// No further octet will be consumed: after a request with "close", or after an earlier
    /// Rejected or Closed.
    Closed,
}

/// Result of one step.
#[derive(Clone, Copy, Debug)]
pub struct ProxyStep {
    /// Number of octets of `input` consumed.
    pub consumed: usize,
    pub status: ProxyStatus,
}

/// The exec request-side proxy. The implementer provides one type implementing this trait;
/// the state layout and `inv()` are the implementer's, the contract is frozen here.
pub trait RequestProxy: Sized {
    spec fn inv(&self) -> bool;

    spec fn config(&self) -> ProxyConfigView;

    /// Ghost history: every client octet consumed so far.
    spec fn consumed(&self) -> Seq<u8>;

    /// Ghost history: every octet written toward the upstream so far.
    spec fn emitted(&self) -> Seq<u8>;

    spec fn closed(&self) -> bool;

    /// The proxy is between requests: everything consumed is complete accepted requests, and
    /// (by `proxy_inv`, `thm_boundary_output`) everything written is their complete forwarded
    /// spellings. The shell may reuse the upstream connection only while this is true
    /// (TCB.md S-1).
    fn idle(&self) -> (b: bool)
        requires
            self.inv(),
        ensures
            b == at_boundary(self.consumed(), self.config()),
    ;

    fn new(cfg: &ProxyConfig) -> (p: Self)
        requires
            proxy_config_wf(cfg.view()),
        ensures
            p.inv(),
            p.config() == cfg.view(),
            p.consumed() == Seq::<u8>::empty(),
            p.emitted() == Seq::<u8>::empty(),
            !p.closed(),
    ;

    /// One step on the octets `input` (the caller's unconsumed client octets).
    /// (i)   the history grows by the consumed prefix of `input` and by exactly what is
    ///       appended to `out`, and `proxy_inv` holds (T5);
    /// (ii)  at most 8 + pseudonym-length output octets per consumed octet, overall; the proxy
    ///       keeps no client octets of its own beyond O(1) decoder state (the caller's buffer
    ///       holds at most `wait_bound` octets the proxy has not consumed, see (iv));
    /// (iii) once closed, nothing is consumed and nothing written; Rejected only when no
    ///       continuation can be accepted; Closed only after a request with "close", and then
    ///       always;
    /// (iv)  progress: a step that consumes nothing and asks for more saw fewer than
    ///       `wait_bound` octets, and could not have done anything with them
    ///       (`waiting_is_justified`, against the history before the step). This excludes a
    ///       proxy that sits on a complete acceptable head, or on available Content-Length body
    ///       octets, or on a complete chunked body (review M-3: `witness_idle_step_admitted`,
    ///       `witness_withhold_complete_request`). It does not force consuming in a particular
    ///       granularity: any step that consumes at least one octet is allowed. That the proxy
    ///       holds O(1) client octets is a property of the implementer's state type (see (ii)),
    ///       not a clause.
    fn step(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).config() == old(self).config(),
            r.consumed <= input@.len(),
            final(self).consumed() == old(self).consumed() + input@.subrange(0, r.consumed as int),
            old(out)@.is_prefix_of(final(out)@),
            final(self).emitted() == old(self).emitted() + final(out)@.subrange(
                old(out)@.len() as int,
                final(out)@.len() as int,
            ),
            proxy_inv(final(self).consumed(), final(self).emitted(), final(self).config()),
            final(self).emitted().len() <= (8 + final(self).config().pseudonym.len()) * final(self).consumed().len(),
            final(self).closed() == !(r.status is NeedInput),
            old(self).closed() ==> r.consumed == 0 && final(out)@ == old(out)@ && r.status is Closed,
            !old(self).closed() && r.status is Rejected ==> nothing_more_accepted(
                old(self).consumed() + input@,
                final(self).consumed().len(),
                final(self).config(),
            ),
            !old(self).closed() && r.status is Closed ==> ends_with_close(final(self).consumed(), final(self).config()),
            ends_with_close(final(self).consumed(), final(self).config()) ==> final(self).closed(),
            r.status is NeedInput && r.consumed == 0 ==> input@.len() < wait_bound(final(self).config()),
            r.status is NeedInput && r.consumed == 0 ==> waiting_is_justified(
                old(self).consumed(),
                input@,
                final(self).config(),
            ),
    ;
}

} // verus!
