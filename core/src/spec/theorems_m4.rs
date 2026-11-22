//! M4 theorem statements. Each is a closed proposition `thm_xxx() -> bool`; the prover supplies,
//! outside spec/, a `proof fn ... ensures thm_xxx()`. Nothing here is a proof.
//!
//! The pairing theorems:
//!   P-1  a response stream has at most one reading as one answer per request, given the
//!        request methods (`thm_answer_boundary`, `thm_answers_unique`), and the proxy's
//!        client-side output is such a stream (`thm_pairing`)
//!   P-2  the i-th answer the client reads is the forwarded form of the i-th answer read from
//!        the upstream, which answered the i-th forwarded request (`thm_pairing`, with the
//!        strict alternation of `conn_inv`)
//!   P-3  nothing of an answer is read or written before its request was started (`conn_inv`
//!        (b), (e)); a proxy-generated response is the answer to the outstanding request or to
//!        a refused one, at a response boundary (`thm_error_paired`)
//!   P-4  no upstream octet is consumed while no request is outstanding (`conn_inv` (e)), and
//!        left-over upstream octets close the connection (`ConnectionCore::step`)
//! Truncation (D-037): an answer cut short is never read as complete (`thm_incomplete_never_read`).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::proxy_contract::*;
#[allow(unused_imports)]
use super::theorems_m2::*;
#[allow(unused_imports)]
use super::response::*;
#[allow(unused_imports)]
use super::response_framing::*;
#[allow(unused_imports)]
use super::response_transform::*;
#[allow(unused_imports)]
use super::connection::*;

verus! {

// ====================================================================== the response head

/// A response head has one meaning: one octet string spells at most one head.
pub open spec fn thm_response_head_unique() -> bool {
    forall|b: Seq<u8>, h1: ResponseHead, h2: ResponseHead|
        #[trigger] wire_response_head(b, h1) && #[trigger] wire_response_head(b, h2) ==> h1 == h2
}

/// A response head ends at the first empty line: no head is a proper prefix of another.
pub open spec fn thm_response_head_prefix_free() -> bool {
    forall|b1: Seq<u8>, h1: ResponseHead, b2: Seq<u8>, h2: ResponseHead|
        #[trigger] wire_response_head(b1, h1) && #[trigger] wire_response_head(b2, h2) && b1.is_prefix_of(b2)
            ==> b1 == b2
}

/// Every parsed head is well-formed.
pub open spec fn thm_response_head_valid() -> bool {
    forall|b: Seq<u8>, h: ResponseHead| #[trigger] wire_response_head(b, h) ==> valid_response_head(h)
}

/// The canonical spelling of a well-formed head is a wire spelling of it.
pub open spec fn thm_serialize_response_correct() -> bool {
    forall|h: ResponseHead| valid_response_head(h) ==> wire_response_head(#[trigger] serialize_response_head(h), h)
}

// ====================================================================== framing

/// RFC 9112 §6.3 rule 1: a response to HEAD, or with status 1xx, 204 or 304.
pub open spec fn bodiless_response(req_method: Seq<u8>, s: nat) -> bool {
    is_interim_status(s) || s == 204 || s == 304 || eq_ignore_case(req_method, m_head())
}

/// Rule 1: such a response never has a body; it is NoBody or refused.
pub open spec fn thm_resp_framing_bodiless() -> bool {
    forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits|
        bodiless_response(m, h.status) ==> (#[trigger] response_framing(m, h, bl) is NoBody || response_framing(m, h, bl) is Invalid)
}

/// D-077 as amended by D-106: a 1xx response is accepted only without any Transfer-Encoding or
/// Content-Length line (and without a look-alike name); a 204 also with exactly one framing
/// line, "Content-Length: 0" (the value exactly "0", D-026). Otherwise they are refused.
/// (Before D-106 the 204 case was the same as the 1xx case.)
pub open spec fn thm_resp_framing_1xx_204() -> bool {
    forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits| {
        &&& is_interim_status(h.status) ==> (#[trigger] response_framing(m, h, bl) is NoBody
            <==> no_framing_field(h.fields) && !has_framing_lookalike(h.fields))
        &&& h.status == 204 ==> (response_framing(m, h, bl) is NoBody <==> (no_framing_field(h.fields)
            || framed_by_content_length(h.fields, 0, bl)) && !has_framing_lookalike(h.fields))
        &&& is_interim_status(h.status) || h.status == 204 ==> (response_framing(m, h, bl) is NoBody
            || response_framing(m, h, bl) is Invalid)
    }
}

/// The other side: a body framing is chosen only from exactly one framing field line (or none,
/// for UntilClose), never for a bodiless response, and never with a look-alike name.
pub open spec fn thm_resp_framing_pinned() -> bool {
    forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits| {
        let f = #[trigger] response_framing(m, h, bl);
        &&& f matches RespFraming::ContentLength(n) ==> framed_by_content_length(h.fields, n, bl)
        &&& f is Chunked ==> framed_by_chunked(h.fields)
        &&& f is UntilClose ==> no_framing_field(h.fields)
        &&& !(f is NoBody || f is Invalid) ==> !bodiless_response(m, h.status) && !has_framing_lookalike(h.fields)
    }
}

/// The response-splitting shapes (RFC 9112 §11.1, §6.3 rules 3 and 5) are refused for EVERY
/// response, whatever the method and status: both Transfer-Encoding and Content-Length; two
/// Content-Length lines (equal or not); two Transfer-Encoding lines; a Transfer-Encoding other
/// than "chunked"; a Content-Length value that is not canonical decimal; a look-alike name.
pub open spec fn thm_resp_framing_attacks() -> bool {
    forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits, i: int, j: int|
        0 <= i < h.fields.len() && 0 <= j < h.fields.len() && (
            (is_te_field(#[trigger] h.fields[i]) && is_cl_field(#[trigger] h.fields[j]))
            || (i < j && is_cl_field(h.fields[i]) && is_cl_field(h.fields[j]))
            || (i < j && is_te_field(h.fields[i]) && is_te_field(h.fields[j]))
            || (is_te_field(h.fields[i]) && !eq_ignore_case(h.fields[i].value, coding_chunked()))
            || (is_cl_field(h.fields[i]) && !is_content_length_value(h.fields[i].value))
            || is_framing_lookalike(h.fields[i])
        ) ==> (#[trigger] response_framing(m, h, bl)) is Invalid
}

// ====================================================================== the forwarded head

/// The forwarded head of an accepted response head is well-formed.
pub open spec fn thm_forward_response_valid() -> bool {
    forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) ==> valid_response_head(
            #[trigger] forward_response_head(req, h, cfg),
        )
}

/// The framing the client reads from the forwarded head (same method, content limit at least the
/// proxy's) is the framing of the body the proxy writes: the received one, with UntilClose
/// re-framed as chunked (D-084). So no forwarded response is delimited by closing.
pub open spec fn thm_forward_response_framing() -> bool {
    forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView, obl: BodyLimits|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) && obl.max_content_length
            >= cfg.resp_body_limits.max_content_length ==> {
            let f = response_framing(req.method, h, cfg.resp_body_limits);
            &&& #[trigger] response_framing(req.method, forward_response_head(req, h, cfg), obl) == if f is UntilClose {
                RespFraming::Chunked
            } else {
                f
            }
            &&& !(f is Invalid)
        }
}

/// The forwarded head is clean: its only hop-by-hop fields are the proxy's own
/// "transfer-encoding: chunked" and "connection: close"; no field nominated by the received
/// Connection is forwarded; no look-alike framing name; and it carries "connection: close"
/// exactly when it is a final response after which the proxy closes (`closes_after`).
pub open spec fn thm_forward_response_clean() -> bool {
    forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) ==> {
            let g = #[trigger] forward_response_head(req, h, cfg);
            &&& forall|i: int|
                0 <= i < g.fields.len() && is_hop_by_hop_name(#[trigger] g.fields[i].name) ==> g.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                } || g.fields[i] == close_field()
            &&& forall|i: int|
                0 <= i < g.fields.len() ==> !nominated(h.fields, #[trigger] g.fields[i].name) || g.fields[i] == close_field()
            &&& !has_framing_lookalike(g.fields)
            &&& (exists|i: int| 0 <= i < g.fields.len() && #[trigger] g.fields[i] == close_field()) <==> (
            is_final_status(h.status) && closes_after(req, h, cfg))
        }
}

/// D-106: the forwarded head of an accepted 1xx or 204 response has no Content-Length and no
/// Transfer-Encoding line (a received "Content-Length: 0" on a 204 is removed; RFC 9110 §8.6,
/// RFC 9112 §6.1: "A server MUST NOT send" them there).
pub open spec fn thm_forward_1xx_204_no_framing() -> bool {
    forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) && (is_interim_status(h.status) || h.status
            == 204) ==> no_framing_field(#[trigger] forward_response_head(req, h, cfg).fields)
}

// ====================================================================== proxy-generated responses

/// The proxy's 400, 417 and 502 are well-formed, at most 73 octets, and are read as one complete
/// answer (no content, nothing after it belongs to it) to a request with ANY method, by any
/// client whose limits admit a 31-octet line, two fields and 73 octets.
pub open spec fn thm_error_responses() -> bool {
    forall|s: nat, m: Seq<u8>, ohl: Limits, obl: BodyLimits, eos: bool|
        is_error_status(s) && ohl.max_line_len >= 31 && ohl.max_fields >= 2 && ohl.max_head_len >= 73 ==> {
            &&& valid_response_head(error_head(s))
            &&& error_response(s).len() <= 73
            &&& #[trigger] wire_answer(error_response(s), m, error_answer(s), ohl, obl, eos)
        }
}

// ====================================================================== P-1: reading answers

/// The response boundary theorem: an answer that is complete without the end of the stream has
/// no proper extension that is also an answer to the same method, and it spells one answer.
/// (HEAD, 1xx, 204, 304 end with the head; Content-Length after n octets; chunked after the
/// last chunk.)
pub open spec fn thm_answer_boundary() -> bool {
    forall|b1: Seq<u8>, a1: Answer, b2: Seq<u8>, a2: Answer, m: Seq<u8>, hl: Limits, bl: BodyLimits, eos: bool|
        #[trigger] wire_answer(b1, m, a1, hl, bl, false) && #[trigger] wire_answer(b2, m, a2, hl, bl, eos)
            && b1.is_prefix_of(b2) ==> b1 == b2 && a1 == a2
}

/// P-1. Given the methods of the requests, a response stream has at most one reading as one
/// answer per request, in order: the same boundaries and the same answers, whatever limits
/// and whether or not the stream ended there.
pub open spec fn thm_answers_unique() -> bool {
    forall|s: Seq<u8>, ms: Seq<Seq<u8>>, bs1: Seq<Seq<u8>>, a1: Seq<Answer>, hl1: Limits, bl1: BodyLimits, eos1: bool,
           bs2: Seq<Seq<u8>>, a2: Seq<Answer>, hl2: Limits, bl2: BodyLimits, eos2: bool|
        #[trigger] wire_answers(s, bs1, ms, a1, hl1, bl1, eos1) && #[trigger] wire_answers(s, bs2, ms, a2, hl2, bl2, eos2)
            ==> bs1 == bs2 && a1 == a2
}

// ====================================================================== the running connection

/// The request side of every connection state is the M3 proxy state: so the no-smuggling
/// theorem `thm_end_to_end` (theorems_m3.rs) holds for `ci`, `uo`.
pub open spec fn thm_conn_proxy_inv() -> bool {
    forall|h: ConnHist, v: ConnView, cfg: ConnConfigView|
        #[trigger] conn_inv(h, v, cfg) ==> proxy_inv(h.ci, h.uo, cfg.proxy)
}

/// THE PAIRING THEOREM (P-1, P-2).
///
/// What it claims. Take any state of a verified `ConnectionCore` (every reachable state satisfies
/// `conn_inv` under a well-formed configuration), with started requests `heads` (as received
/// from the client) and complete upstream answers `v.answers`, k of them. Then:
///   - upstream: the upstream octets consumed are exactly the octets of answers[0], ...,
///     answers[k-1], in order, answers[i] being an accepted answer to a request with the method
///     of heads[i], followed only by the start of the answer in progress;
///   - client: the client octets written start with E[0], ..., E[k-1], E[i] being the forwarded
///     spelling of answers[i] (for some cutting of its content);
///   - every reading of E[0..k] by a client that sent requests with the methods of heads[0..k],
///     under ANY limits, ending the stream there or not, finds exactly the boundaries E and
///     exactly the answers forward_answer(heads[i], answers[i]); and the client's limits as in
///     `client_limits_ok` suffice for such a reading.
/// With `conn_inv` (b) (at most one request outstanding at every moment) this says that the
/// i-th answer the client reads is the transformation of what the upstream sent while request i
/// was the only request outstanding on the upstream connection (and `proxy_inv` says what was
/// forwarded as request i).
///
/// What it does NOT claim.
///   - Nothing about which answer the UPSTREAM meant for which request: it is assumed to answer
///     in order (RFC 9112 §9.2; TCB.md S-4). Octets it sends before a request is forwarded close
///     the connection only if the shell delivers them before that (S-11; race, M4 notes U-4).
///   - Nothing about the content: it is the upstream's (forwarded unchanged).
///   - The tail beyond E: see `thm_error_paired` and `thm_incomplete_never_read`.
pub open spec fn thm_pairing() -> bool {
    forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, ohl: Limits, obl: BodyLimits|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && #[trigger] client_limits_ok(cfg, ohl, obl)
            ==> exists|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>| {
            let heads = started_heads(v);
            let k = v.answers.len();
            let e = emit_answers(heads, v.answers, aps, cfg);
            let ms = methods_of(heads, k);
            let fwd = forward_answers(heads, v.answers, cfg);
            &&& #[trigger] answers_read(ubs, started_heads(v), v.answers, upstream_ended(h, v), cfg)
            &&& concat(ubs).is_prefix_of(h.ui)
            &&& #[trigger] pieces_fit_answers(v.answers, aps)
            &&& concat(e).is_prefix_of(h.co)
            &&& wire_answers(concat(e), e, ms, fwd, ohl, obl, false)
            &&& client_reading_unique(e, ms, fwd)
        }
}

/// Non-vacuity of `thm_pairing` and `thm_error_paired` (D-097, M4 review F5): for every
/// well-formed configuration there are client limits (head limits `ohl`, body limits `obl`) that
/// satisfy `client_limits_ok`, i.e. limits under which a client can read every head and body the
/// proxy forwards (RFC 9110 §5.4: field limits are the recipient's choice; D-061 growth rule).
pub open spec fn thm_client_limits_exist() -> bool {
    forall|cfg: ConnConfigView|
        #[trigger] conn_config_wf(cfg) ==> exists|ohl: Limits, obl: BodyLimits| client_limits_ok(cfg, ohl, obl)
}

/// The client output `h.co` read as the k complete answers (spelled `emit_answers(.., aps, ..)`),
/// then one more answer to a request with method `m`: the forwarded interim heads of the answer
/// in progress (if a request is outstanding), then the proxy-generated response.
pub open spec fn error_reading(h: ConnHist, v: ConnView, cfg: ConnConfigView, aps: Seq<Seq<Seq<u8>>>, ohl: Limits, obl: BodyLimits, m: Seq<u8>) -> bool {
    let heads = started_heads(v);
    let k = v.answers.len();
    let e = emit_answers(heads, v.answers, aps, cfg);
    let hs = if outstanding(v) { v.interim } else { Seq::<ResponseHead>::empty() };
    let s = match v.error { Some(s) => s, None => 0 };
    let last = Answer {
        interim: Seq::new(hs.len(), |j: int| forward_response_head(cur_req(v), hs[j], cfg)),
        response: error_answer(s).response,
    };
    wire_answers(
        h.co,
        e.push(h.co.subrange(concat(e).len() as int, h.co.len() as int)),
        methods_of(heads, k).push(m),
        forward_answers(heads, v.answers, cfg).push(last),
        ohl,
        obl,
        false,
    )
}

/// P-3 for proxy-generated responses. If the proxy wrote one, the whole client output is read as
/// the k complete answers, then one more answer -- the forwarded interim heads of the answer in
/// progress, then the error response as its final response -- to the outstanding request, or, if
/// none is outstanding (400/417 for a request refused before it was started), to a request with
/// ANY method. So the error response is never read as part of another response, nor as the
/// answer to a different request.
pub open spec fn thm_error_paired() -> bool {
    forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, ohl: Limits, obl: BodyLimits|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && #[trigger] client_limits_ok(cfg, ohl, obl)
            && v.error is Some ==> exists|aps: Seq<Seq<Seq<u8>>>|
            #[trigger] pieces_fit_answers(v.answers, aps) && forall|m: Seq<u8>|
                (outstanding(v) ==> m == cur_req(v).method) ==> #[trigger] error_reading(h, v, cfg, aps, ohl, obl, m)
}

/// D-104: content on GET or DELETE closes the connection. In every connection state, no request
/// was started after a GET or DELETE with Content-Length content (`content_on_get_delete`), and
/// once the answer to such a request is complete the exchange requires closing both connections
/// (`exchange_closes`, which the step contract (iii) turns into `close`; its final response
/// carries "connection: close", `thm_forward_response_clean`). So the upstream connection that
/// received such content never carries another request of this proxy: if a back-end that
/// ignores content on GET/DELETE executes it as a request, that happens on this one connection
/// only (S-1, S-16), and its answer to it is never forwarded (no request is outstanding for it:
/// left-over upstream octets close the connection, P-4, D-089; or the connection is closed).
pub open spec fn thm_get_delete_content_last() -> bool {
    forall|h: ConnHist, v: ConnView, cfg: ConnConfigView|
        #[trigger] conn_inv(h, v, cfg) ==> {
            let heads = started_heads(v);
            &&& forall|i: int|
                0 <= i < heads.len() - 1 ==> !content_on_get_delete(#[trigger] heads[i], cfg.proxy.body_limits)
            &&& heads.len() >= 1 && heads.len() == v.answers.len() && content_on_get_delete(
                heads.last(),
                cfg.proxy.body_limits,
            ) ==> exchange_closes(v, cfg)
        }
}

/// Truncation (D-037; RFC 9112 §8: "A client that receives an incomplete response message ...
/// MUST record the message as incomplete"). While a request is outstanding and the proxy wrote
/// no error response, the client octets written so far are NOT a complete reading as one answer
/// per started request -- under any limits, even if the stream ends there. So when the proxy
/// closes in the middle of an answer (upstream end of stream inside a Content-Length or chunked
/// body, a refused chunked body, ...), the client sees an incomplete response, never a complete
/// one. (The proxy never writes a response delimited by closing, `thm_forward_response_framing`.)
pub open spec fn thm_incomplete_never_read() -> bool {
    forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, bs2: Seq<Seq<u8>>, as2: Seq<Answer>, hl2: Limits,
           bl2: BodyLimits, eos: bool|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && outstanding(v) && v.error is None
            ==> !#[trigger] wire_answers(h.co, bs2, methods_of(started_heads(v), v.answers.len() + 1), as2, hl2, bl2, eos)
}

} // verus!
