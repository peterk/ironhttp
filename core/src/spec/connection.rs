//! M4: the connection-level model. One client connection and one upstream connection (TCB.md
//! S-1), four octet histories, and the invariant that relates them: the request side is the M3
//! proxy; the upstream answers are read one request at a time, strictly in order; the client
//! receives exactly the forwarded answers, in the same order.
//!
//! No pipelining toward the upstream (D-087): the proxy forwards one request and reads no further
//! client request until the answer to it is completely forwarded. Client octets that arrive
//! early stay unconsumed (back-pressure, not rejection). RFC 9112 §9.3.2: an intermediary "MAY
//! pipeline those requests when forwarding them inbound"; it is not required to.
//!
//! Vocabulary. An exchange is one client request and the upstream's answer to it (interim heads
//! and a final response, response_framing.rs `Answer`). A request is "started" once its head is
//! consumed (complete, accepted, forwarded). The request "outstanding" is the started request
//! whose answer is not yet complete; there is at most one.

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
use super::proxy_contract::*;
#[allow(unused_imports)]
use super::response::*;
#[allow(unused_imports)]
use super::response_framing::*;
#[allow(unused_imports)]
use super::response_transform::*;

verus! {

/// The four octet histories of a connection, and whether the upstream stream has ended.
pub ghost struct ConnHist {
    /// Every client octet consumed so far.
    pub ci: Seq<u8>,
    /// Every octet written toward the upstream so far.
    pub uo: Seq<u8>,
    /// Every upstream octet consumed so far.
    pub ui: Seq<u8>,
    /// Every octet written toward the client so far.
    pub co: Seq<u8>,
    /// The upstream stream has ended (the shell reported its end).
    pub ueof: bool,
    /// The client stream has ended (the shell reported its end).
    pub ceof: bool,
}

/// What the histories mean: the decomposition that `conn_inv` relates to them.
pub ghost struct ConnView {
    /// The complete client requests consumed, as received.
    pub reqs: Seq<Request>,
    /// The head of the client request in progress (consumed, accepted, forwarded; its body is
    /// not complete), if any.
    pub cur: Option<RequestHead>,
    /// The final head of the answer to the last started request was consumed while that request
    /// was still in progress (`cur` Some): the upstream answered before the request was
    /// completely forwarded (D-096, M4 review F4). Set by the step that consumes such a final
    /// head (`ConnectionCore::step`), never cleared; the exchange then closes (`exchange_closes`).
    pub early: bool,
    /// The complete upstream answers consumed, as received: `answers[i]` answers request i.
    pub answers: Seq<Answer>,
    /// The upstream octets consumed of the answer in progress.
    pub ub: Seq<u8>,
    /// The interim heads of the answer in progress consumed so far.
    pub interim: Seq<ResponseHead>,
    /// The final head of the answer in progress, once consumed.
    pub fin: Option<ResponseHead>,
    /// The body octets of the answer in progress consumed so far.
    pub bb: Seq<u8>,
    /// The status of the response the proxy generated (written last), if any.
    pub error: Option<nat>,
}

/// The heads of the started requests, in order: the complete ones, then the one in progress.
pub open spec fn started_heads(v: ConnView) -> Seq<RequestHead> {
    Seq::new(v.reqs.len(), |i: int| v.reqs[i].head) + match v.cur {
        Some(h) => seq![h],
        None => Seq::<RequestHead>::empty(),
    }
}

/// A request is outstanding: one more request started than answers complete.
pub open spec fn outstanding(v: ConnView) -> bool {
    started_heads(v).len() == v.answers.len() + 1
}

/// The head of the outstanding request (meaningful only when `outstanding(v)`).
pub open spec fn cur_req(v: ConnView) -> RequestHead {
    started_heads(v)[v.answers.len() as int]
}

/// The outstanding request is completely forwarded and the proxy waits for (the rest of) its
/// answer: no client octet is consumed now (D-087).
pub open spec fn awaiting_response(v: ConnView) -> bool {
    outstanding(v) && v.cur is None
}

/// The methods of the first `k` started requests.
pub open spec fn methods_of(heads: Seq<RequestHead>, k: nat) -> Seq<Seq<u8>> {
    Seq::new(k, |i: int| heads[i].method)
}

// ------------------------------------------------------------------ the request side

/// The client octets `tail` after the complete requests, and the upstream octets `partial` written
/// for them: nothing when no request is in progress; otherwise (M3 `partial_ok` with the head
/// named) an accepted head `hb` spelling `cur`, body octets `bb` of a body not yet complete, the
/// forwarded head and the body octets written so far.
pub open spec fn tail_ok(tail: Seq<u8>, partial: Seq<u8>, cur: Option<RequestHead>, pcfg: ProxyConfigView) -> bool {
    let hl = pcfg.head_limits;
    let bl = pcfg.body_limits;
    match cur {
        None => tail.len() == 0 && partial.len() == 0,
        Some(h) => exists|hb: Seq<u8>, bb: Seq<u8>, pb: Seq<u8>|
            tail == hb + bb
            && #[trigger] accepts(hb, h, hl)
            && #[trigger] body_in_progress(request_framing(h, bl), bl, bb, pb)
            && (transform_request_head(h, pcfg) matches Some(h2) && partial == serialize_request_head(h2) + pb),
    }
}

/// The request side, exactly M3 `proxy_inv` with its requests named: the client octets `ci` are
/// the complete requests `reqs` and then `tail`; the upstream octets `uo` are their forwarded
/// spellings and then `partial`; and the request in progress, if any, has head `cur`.
pub open spec fn requests_sent(ci: Seq<u8>, uo: Seq<u8>, reqs: Seq<Request>, cur: Option<RequestHead>, pcfg: ProxyConfigView) -> bool {
    let hl = pcfg.head_limits;
    let bl = pcfg.body_limits;
    exists|bs: Seq<Seq<u8>>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>, tail: Seq<u8>, partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, hl, bl)
        && #[trigger] proxy_maps(reqs, outs, pcfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] tail_ok(tail, partial, cur, pcfg)
        && ci == concat(bs) + tail
        && uo == concat(emits(outs, pieces, bl)) + partial
        && close_only_last(reqs)
        && (reqs.len() >= 1 && has_close(reqs.last().head) ==> tail.len() == 0)
}

// ------------------------------------------------------------------ the response side

/// The complete answers: `ubs[i]` is the octets of `as_[i]`, the answer to the request with head
/// `heads[i]`, and the proxy accepts it. Only the last may be delimited by the end of the
/// upstream stream (`ended`).
pub open spec fn answers_read(ubs: Seq<Seq<u8>>, heads: Seq<RequestHead>, as_: Seq<Answer>, ended: bool, cfg: ConnConfigView) -> bool {
    &&& ubs.len() == as_.len()
    &&& as_.len() <= heads.len()
    &&& forall|i: int|
        0 <= i < as_.len() ==> wire_answer(
            #[trigger] ubs[i],
            heads[i].method,
            as_[i],
            cfg.resp_head_limits,
            cfg.resp_body_limits,
            ended && i == as_.len() - 1,
        ) && answer_ok(heads[i].method, as_[i], cfg)
}

/// `aps[i]` cuts the content of `as_[i]` into pieces (as M3 `pieces_fit`).
pub open spec fn pieces_fit_answers(as_: Seq<Answer>, aps: Seq<Seq<Seq<u8>>>) -> bool {
    &&& aps.len() == as_.len()
    &&& forall|i: int| 0 <= i < as_.len() ==> concat(#[trigger] aps[i]) == as_[i].response.body
}

/// The octets written for each complete answer.
pub open spec fn emit_answers(heads: Seq<RequestHead>, as_: Seq<Answer>, aps: Seq<Seq<Seq<u8>>>, cfg: ConnConfigView) -> Seq<Seq<u8>> {
    Seq::new(as_.len(), |i: int| emit_answer(heads[i], as_[i], aps[i], cfg))
}

/// The answers the client receives for the complete answers.
pub open spec fn forward_answers(heads: Seq<RequestHead>, as_: Seq<Answer>, cfg: ConnConfigView) -> Seq<Answer> {
    Seq::new(as_.len(), |i: int| forward_answer(heads[i], as_[i], cfg))
}

/// The body of the answer in progress: `bb` is the body octets consumed so far, `pb` the octets
/// written for them. ContentLength and Chunked as M3 `body_in_progress` for requests; UntilClose
/// (re-framed as chunked, D-084): every consumed octet is written at once as chunk data, within
/// the content limit. NoBody and Invalid: impossible (no body in progress).
pub open spec fn resp_body_in_progress(f: RespFraming, bl: BodyLimits, bb: Seq<u8>, pb: Seq<u8>) -> bool {
    match f {
        RespFraming::ContentLength(n) => body_in_progress(Framing::ContentLength(n), bl, bb, pb),
        RespFraming::Chunked => body_in_progress(Framing::Chunked, bl, bb, pb),
        RespFraming::UntilClose => bb.len() <= bl.max_content_length && exists|pieces: Seq<Seq<u8>>|
            pb == #[trigger] serialize_chunks(pieces) && concat(pieces) == bb,
        _ => false,
    }
}

/// The proxy-generated response, if any.
pub open spec fn error_octets(e: Option<nat>) -> Seq<u8> {
    match e {
        Some(s) => error_response(s),
        None => Seq::<u8>::empty(),
    }
}

/// The answer in progress to the request `req`: `v.ub` is complete interim heads `v.interim`
/// (each accepted, each written at once), then, once `v.fin` is Some(f), the final head f
/// (accepted, written at once) and body octets `v.bb` of a body not yet complete. `cb` is the
/// client octets written for it: the forwarded interims, then either the forwarded final head and
/// the body written so far, or (before any final head) at most one proxy-generated response.
pub open spec fn current_ok(v: ConnView, req: RequestHead, cb: Seq<u8>, cfg: ConnConfigView) -> bool {
    let rhl = cfg.resp_head_limits;
    let rbl = cfg.resp_body_limits;
    exists|ib: Seq<u8>, hb: Seq<u8>|
        v.ub == #[trigger] (ib + hb + v.bb)
        && wire_interims(ib, v.interim, rhl)
        && interims_ok(req.method, v.interim, cfg)
        && match v.fin {
            None => hb.len() == 0 && v.bb.len() == 0 && cb == emit_interims(req, v.interim, cfg) + error_octets(v.error)
                // D-094 (M4 review F1): a proxy-generated response written while a request is
                // outstanding is a 502 (the upstream's answer failed), or a 400 for the request
                // still in progress (its body refused, so the upstream holds an incomplete
                // request and the connection closes). Never a 400 or 417 once the outstanding
                // request is completely forwarded: the upstream may execute that request, and
                // the client reads the error as its answer (RFC 9112 §9.2 pairing; RFC 9110
                // §15.5.1: a 400 is about the request it answers; §15.5.18: 417 only for a
                // request with an Expect it did not meet, and every started request has no Expect
                // or exactly "100-continue", which the proxy meets by forwarding, D-059, D-105).
                && (v.error matches Some(s) ==> s == 502 || (s == 400 && v.cur is Some)),
            Some(f) => v.error is None
                && resp_accepts(hb, f, rhl)
                && is_final_status(f.status)
                && response_acceptable(req.method, f, cfg)
                && exists|pb: Seq<u8>|
                    #[trigger] resp_body_in_progress(response_framing(req.method, f, rbl), rbl, v.bb, pb)
                    && cb == emit_interims(req, v.interim, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
        }
}

/// What is consumed and written beyond the complete answers: `v.ub` upstream octets and `cb`
/// client octets. While no request is outstanding nothing of a further answer has been consumed
/// (P-4), and `cb` is empty or one 400 or 417 for a request refused before it was started; while
/// a request is outstanding, the answer in progress is as `current_ok`.
pub open spec fn rest_ok(v: ConnView, heads: Seq<RequestHead>, cb: Seq<u8>, cfg: ConnConfigView) -> bool {
    let k = v.answers.len();
    if heads.len() == k {
        &&& v.ub.len() == 0 && v.interim.len() == 0 && v.fin is None
        &&& cb == error_octets(v.error)
        &&& v.error matches Some(s) ==> s == 400 || s == 417
    } else {
        current_ok(v, heads[k as int], cb, cfg)
    }
}

/// The upstream stream has ended right after the complete answers (so the last of them may be
/// one delimited by the end of the stream).
pub open spec fn upstream_ended(h: ConnHist, v: ConnView) -> bool {
    h.ueof && v.ub.len() == 0
}

/// THE CONNECTION INVARIANT. With `heads` the started requests and `k` the complete answers:
///   (a) request side: `ci`, `uo` are the M3 request stream for `v.reqs`, `v.cur` (so
///       `proxy_inv` holds, `thm_conn_proxy_inv`);
///   (b) strict alternation: k <= |heads| <= k + 1 -- at most one request is outstanding, and no
///       answer is read for a request that has not been started (P-3);
///   (c) upstream side: `ui` is exactly the answers `v.answers` to heads[0], heads[1], ... in
///       order, then the octets `v.ub` of the answer in progress (P-2);
///   (d) client side: `co` is exactly the forwarded spellings of those answers, in the same
///       order, then `cb` for the exchange in progress (P-2);
///   (e) `rest_ok`: nothing of an answer is consumed while no request is outstanding (P-4), and
///       the answer in progress is as `current_ok` (a proxy-generated response for an
///       outstanding request is a 502, or a 400 while that request is still in progress, D-094);
///   (f) `early` is set only after a final head (D-096);
///   (g) no request is started after a GET or DELETE with Content-Length content: such a request
///       is the last started one (D-104; its exchange closes, `exchange_closes`).
pub open spec fn conn_inv(h: ConnHist, v: ConnView, cfg: ConnConfigView) -> bool {
    let heads = started_heads(v);
    let k = v.answers.len();
    &&& requests_sent(h.ci, h.uo, v.reqs, v.cur, cfg.proxy)
    &&& k <= heads.len() <= k + 1
    &&& v.error matches Some(s) ==> is_error_status(s)
    // D-096: `early` is set only while the answer to it is in progress after its final head, or
    // once that answer is complete (and the exchange then closes).
    &&& v.early ==> (outstanding(v) && v.fin is Some) || (k >= 1 && heads.len() == k)
    // D-104: a GET/DELETE with content is never followed by another request on this connection.
    &&& forall|i: int| 0 <= i < heads.len() - 1 ==> !content_on_get_delete(#[trigger] heads[i], cfg.proxy.body_limits)
    &&& exists|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
        #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
        && #[trigger] pieces_fit_answers(v.answers, aps)
        && #[trigger] rest_ok(v, heads, cb, cfg)
        && h.ui == concat(ubs) + v.ub
        && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb
}

/// The empty connection.
pub open spec fn hist_start() -> ConnHist {
    ConnHist { ci: Seq::empty(), uo: Seq::empty(), ui: Seq::empty(), co: Seq::empty(), ueof: false, ceof: false }
}

pub open spec fn view_start() -> ConnView {
    ConnView {
        reqs: Seq::empty(),
        cur: None,
        early: false,
        answers: Seq::empty(),
        ub: Seq::empty(),
        interim: Seq::empty(),
        fin: None,
        bb: Seq::empty(),
        error: None,
    }
}

// ------------------------------------------------------------------ closing, errors, waiting

/// The exchange just completed requires closing both connections (D-085): the last started
/// request has its answer complete, and either that request is still in progress (the upstream
/// answered early, before the request body was complete, D-088), or its final head was consumed
/// while the request was still in progress (`v.early`, D-096: the upstream may not have read the
/// rest of the body, RFC 9112 §9.3 "A server MUST read the entire request message body or close
/// the connection after sending its response"; if it did neither, the body octets it skipped
/// would be read as a request and its answer paired with the next one), or `closes_after` holds
/// (which includes a GET/DELETE with content, D-104).
pub open spec fn exchange_closes(v: ConnView, cfg: ConnConfigView) -> bool {
    let heads = started_heads(v);
    &&& v.answers.len() >= 1
    &&& heads.len() == v.answers.len()
    &&& v.cur is Some || v.early || closes_after(heads.last(), v.answers.last().response.head, cfg)
}

/// Some prefix of `s` is a complete answer to `req` that the proxy accepts. Only the whole of
/// `s` may be an answer delimited by the end of the stream (`eos`).
pub open spec fn answer_possible(s: Seq<u8>, req: RequestHead, cfg: ConnConfigView) -> bool {
    exists|n: int, a: Answer, eos: bool|
        0 <= n <= s.len() && (eos ==> n == s.len()) && #[trigger] wire_answer(
            s.subrange(0, n),
            req.method,
            a,
            cfg.resp_head_limits,
            cfg.resp_body_limits,
            eos,
        ) && answer_ok(req.method, a, cfg)
}

/// However the upstream octets `seen` of the answer to `req` continue, no acceptable answer
/// results: refusing it is never spurious (as M1 `Reject`).
pub open spec fn answer_hopeless(seen: Seq<u8>, req: RequestHead, cfg: ConnConfigView) -> bool {
    forall|ext: Seq<u8>| !#[trigger] answer_possible(seen + ext, req, cfg)
}

/// Some prefix of `input` is an M1-accepted request head whose Expect field lines are not exactly
/// one "100-continue" (`!expect_value_ok`, so there is at least one Expect line): the proxy
/// refuses it (D-105), and the answer is 417 (D-086, D-093 as amended by D-105; RFC 9110
/// §10.1.1: "A server that receives an Expect field value containing a member other than
/// 100-continue MAY respond with a 417 (Expectation Failed) status code"). A head with exactly
/// "Expect: 100-continue" that is refused for another reason is not an `expect_head` (400).
pub open spec fn expect_head(input: Seq<u8>, hl: Limits) -> bool {
    exists|n: int, head: RequestHead|
        0 <= n <= input.len() && #[trigger] accepts(input.subrange(0, n), head, hl) && !expect_value_ok(head.fields)
}

/// A step on upstream octets `input` may consume nothing and keep the connection open only
/// when nothing can be done with them yet: a request is outstanding and either no final head is
/// consumed and no prefix of the input is an acceptable response head (the head parser's
/// Incomplete), or the body is chunked and not even the whole input completes it (the M2
/// decoder's "consumed nothing"). With ContentLength or UntilClose framing available octets are
/// consumed at once. With no request outstanding upstream octets are never consumed: the step
/// must close (P-4).
pub open spec fn resp_waiting_justified(v: ConnView, input: Seq<u8>, cfg: ConnConfigView) -> bool {
    let rhl = cfg.resp_head_limits;
    let rbl = cfg.resp_body_limits;
    &&& outstanding(v)
    &&& match v.fin {
        None => !resp_has_accepted_prefix(input, rhl) && input.len() < rhl.max_head_len,
        Some(f) => response_framing(cur_req(v).method, f, rbl) is Chunked
            && !has_complete_body_prefix(Framing::Chunked, rbl, v.bb + input) && input.len() < rbl.max_trailer_len,
    }
}

/// The events the shell reports (exec enum `ConnEvent` in conn_contract.rs).
pub ghost enum EventView {
    ClientData,
    UpstreamData,
    ClientEof,
    UpstreamEof,
}

/// Closing the connection in this step is justified (never spurious). `oh`, `ov` before the
/// step, `nh`, `nv` after it, `input` the octets offered. One of:
///   - an end of stream was reported in this step, or the client stream has ended and the
///     proxy is not waiting for an answer (nothing more can happen on the connection);
///   - the exchange just completed requires closing (`exchange_closes`);
///   - client octets, while the proxy is not waiting for an answer: no continuation of the
///     client stream can be accepted (M3 `nothing_more_accepted`);
///   - upstream octets: the answer in progress cannot become acceptable (`answer_hopeless`);
///   - upstream octets with no request outstanding are left over (unsolicited data, P-4;
///     RFC 9112 §9.2: "If a client receives data on a connection that doesn't have outstanding
///     requests, the client MUST NOT consider that data to be a valid response; the client
///     SHOULD close the connection", D-089).
pub open spec fn close_justified(oh: ConnHist, ov: ConnView, ev: EventView, input: Seq<u8>, nh: ConnHist, nv: ConnView, cfg: ConnConfigView) -> bool {
    ||| ev is ClientEof || ev is UpstreamEof
    ||| nh.ceof && !awaiting_response(nv)
    ||| exchange_closes(nv, cfg)
    ||| ev is ClientData && !awaiting_response(ov) && nothing_more_accepted(oh.ci + input, nh.ci.len(), cfg.proxy)
    ||| ev is UpstreamData && outstanding(ov) && answer_hopeless(ov.ub + input, cur_req(ov), cfg)
    ||| ev is UpstreamData && !outstanding(nv) && nh.ui.len() < oh.ui.len() + input.len()
}

/// Writing a proxy-generated response in this step is justified (D-086):
///   400   the proxy is not waiting for an answer (so the 400 cannot be taken for the answer to
///         a forwarded, complete request) and the client stream cannot continue with an
///         accepted request;
///   417   the same, no request in progress, and the unconsumed input starts with an accepted
///         head carrying an Expect other than exactly "100-continue" (`expect_head`; the step
///         contract then requires 417 rather than 400, conn_contract.rs (iv), D-105);
///   502   a request is outstanding and either the upstream stream ended before its final head,
///         or its answer cannot become acceptable.
pub open spec fn error_justified(s: nat, oh: ConnHist, ov: ConnView, ev: EventView, input: Seq<u8>, nh: ConnHist, cfg: ConnConfigView) -> bool {
    ||| s == 400 && ev is ClientData && !awaiting_response(ov) && nothing_more_accepted(oh.ci + input, nh.ci.len(), cfg.proxy)
    ||| s == 417 && ev is ClientData && !awaiting_response(ov) && nothing_more_accepted(oh.ci + input, nh.ci.len(), cfg.proxy) && ov.cur is None
        && expect_head(input, cfg.proxy.head_limits)
    ||| s == 502 && outstanding(ov) && (ev is UpstreamEof || ev is UpstreamData && answer_hopeless(
        ov.ub + input,
        cur_req(ov),
        cfg,
    ))
}

// ------------------------------------------------------------------ what a client reads

/// Every reading of `concat(e)` by a client that sent requests with methods `ms` -- the M4
/// grammar, ANY limits, the stream ending there or not -- has exactly the boundaries `e` and
/// exactly the answers `fwd`.
pub open spec fn client_reading_unique(e: Seq<Seq<u8>>, ms: Seq<Seq<u8>>, fwd: Seq<Answer>) -> bool {
    forall|bs2: Seq<Seq<u8>>, as2: Seq<Answer>, hl2: Limits, bl2: BodyLimits, eos: bool|
        #[trigger] wire_answers(concat(e), bs2, ms, as2, hl2, bl2, eos) ==> bs2 == e && as2 == fwd
}

} // verus!
