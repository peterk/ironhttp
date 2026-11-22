//! M3 theorem statements. Each is a closed proposition `thm_xxx() -> bool`; the prover
//! supplies, outside spec/, a `proof fn ... ensures thm_xxx()`. Nothing here is a proof.
//!
//! The no-smuggling theorem in layers:
//!   T1  a stream of octets is at most one sequence of requests, with one set of boundaries
//!   T2  what the proxy writes is a valid stream: exactly the forwarded requests
//!   T3  any strict recipient (the M1/M2 grammar, any limits) reads exactly those requests,
//!       with exactly the proxy's message boundaries and the client's body octets
//!   T4  the same for the lenient recipient of recipient.rs
//!   T5  at every moment the running proxy has written a prefix of that output
//!       (stated as `proxy_inv` in proxy_contract.rs; consequence below)
//! The headline statement a user should read is `thm_end_to_end` (at the end): T3 + T4 for
//! every state of the running proxy.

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
use super::target::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::stream::*;
#[allow(unused_imports)]
use super::recipient::*;
#[allow(unused_imports)]
use super::proxy_contract::*;

verus! {

// ====================================================================== one request

/// The forwarded head is well-formed (so its canonical spelling is a head, M1
/// `thm_serialize_correct`) and its target is origin-form.
pub open spec fn thm_transform_valid() -> bool {
    forall|head: RequestHead, cfg: ProxyConfigView|
        proxy_config_wf(cfg) ==> (#[trigger] transform_request_head(head, cfg) matches Some(h) ==> valid_request_head(h)
            && is_origin_form(h.target))
}

/// The forwarded head announces exactly the framing the proxy read (same kind, same length),
/// also for a recipient whose content limit is at least the proxy's (D-055, D-043, D-047).
pub open spec fn thm_transform_framing() -> bool {
    forall|head: RequestHead, cfg: ProxyConfigView, h: RequestHead, bl: BodyLimits|
        #![trigger transform_request_head(head, cfg), request_framing(h, bl)]
        transform_request_head(head, cfg) == Some(h) && bl.max_content_length >= cfg.body_limits.max_content_length
            ==> request_framing(h, bl) == request_framing(head, cfg.body_limits) && !(request_framing(
            head,
            cfg.body_limits,
        ) is Invalid)
}

/// The forwarded head is clean: its only hop-by-hop field is the proxy's own
/// "transfer-encoding: chunked"; no Expect other than one "100-continue" line, and that only
/// on a request with content (D-105; was: no Expect at all); no field named by the received
/// Connection; exactly the received single Host line; no look-alike framing name (D-039,
/// D-051 .. D-055).
pub open spec fn thm_transform_clean() -> bool {
    forall|head: RequestHead, cfg: ProxyConfigView|
        #[trigger] transform_request_head(head, cfg) matches Some(h) ==> {
            &&& forall|i: int|
                0 <= i < h.fields.len() && is_hop_by_hop_name(#[trigger] h.fields[i].name) ==> h.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                }
            &&& expect_value_ok(h.fields)
            &&& has_expect(h.fields) ==> !framing_is_empty(request_framing(h, cfg.body_limits))
            &&& forall|i: int| 0 <= i < h.fields.len() ==> !nominated(head.fields, #[trigger] h.fields[i].name)
            &&& field_values(h.fields, n_host()) == field_values(head.fields, n_host())
            &&& field_values(h.fields, n_host()).len() == 1
            &&& !has_framing_lookalike(h.fields)
        }
}

/// D-066 as amended by D-104. An accepted GET, HEAD or DELETE is one of the exact tokens (D-095)
/// and is forwarded with the same method. HEAD has no content: its framing, and the framing the
/// forwarded head announces, is no body or "content-length: 0". GET and DELETE are never
/// chunked: no body, or Content-Length (in the forwarded head the same canonical length). So a
/// back-end that frames these methods as bodiless (not RFC-compliant, RFC 9112 §6, but
/// deployed; review M-1, `witness_a17_method_blind`) reads a HEAD exactly as T3/T4 do; for a
/// GET/DELETE with content it may read the content as a further request, and the M4 theorem
/// `thm_get_delete_content_last` says that no request is forwarded after it on that connection.
/// (Before D-104 this theorem said `framing_is_empty` for all three methods.)
pub open spec fn thm_bodiless_methods() -> bool {
    forall|head: RequestHead, cfg: ProxyConfigView|
        is_bodiless_method(head.method) ==> (#[trigger] transform_request_head(head, cfg) matches Some(h) ==> {
            &&& h.method == head.method
            &&& head.method == m_get() || head.method == m_head() || head.method == m_delete()
            &&& head.method == m_head() ==> framing_is_empty(request_framing(head, cfg.body_limits))
                && framing_is_empty(request_framing(h, cfg.body_limits))
            &&& !(request_framing(head, cfg.body_limits) is Chunked)
            &&& !(request_framing(h, cfg.body_limits) is Chunked)
            &&& request_framing(h, cfg.body_limits) == request_framing(head, cfg.body_limits)
        })
}

/// The canonical decimal spelling of n is a canonical Content-Length value denoting n, and
/// for n < 2^64 it has at most 20 digits.
pub open spec fn thm_decimal_digits_correct() -> bool {
    forall|n: nat|
        is_content_length_value(#[trigger] decimal_digits(n)) && decimal_value(decimal_digits(n)) == n && (n
            <= 0xffff_ffff_ffff_ffff ==> decimal_digits(n).len() <= 20)
}

/// The M2 gap (review m-2, `lemma_head_then_body_is_request`): an accepted head followed by
/// the octets a body decoder consumed up to Done is an accepted request, whose content is the
/// data the decoder handed out and whose trailers are the ones it reported. (`pre` is the
/// decoder's history before its last step; for a fresh decoder it is `progress_start()`.)
pub open spec fn thm_head_then_body() -> bool {
    forall|hb: Seq<u8>, head: RequestHead, pre: BodyProgress, input: Seq<u8>, out: StepOutcome, hl: Limits, bl: BodyLimits|
        #[trigger] accepts(hb, head, hl) && #[trigger] decode_step_contract(
            request_framing(head, bl),
            bl,
            pre,
            input,
            out,
        ) ==> (out.status matches StepStatusView::Done { trailers } ==> wire_request(
            hb + advance(pre, input, out).consumed,
            Request { head: head, body: advance(pre, input, out).data, trailers: trailers },
            hl,
            bl,
        ))
}

// ====================================================================== T1: streams

/// T1. A stream is at most one sequence of requests, and its message boundaries are unique.
pub open spec fn thm_stream_unique() -> bool {
    forall|s: Seq<u8>, bs1: Seq<Seq<u8>>, a: Seq<Request>, bs2: Seq<Seq<u8>>, b: Seq<Request>, hl: Limits, bl: BodyLimits|
        #[trigger] wire_messages(s, bs1, a, hl, bl) && #[trigger] wire_messages(s, bs2, b, hl, bl) ==> bs1 == bs2
            && a == b
}

/// T1, prefix form. If `s1` is a prefix of `s2`, the requests of `s1` are the first requests
/// of `s2`, with the same boundaries.
pub open spec fn thm_stream_prefix() -> bool {
    forall|s1: Seq<u8>, bs1: Seq<Seq<u8>>, a: Seq<Request>, s2: Seq<u8>, bs2: Seq<Seq<u8>>, b: Seq<Request>, hl: Limits, bl: BodyLimits|
        #[trigger] wire_messages(s1, bs1, a, hl, bl) && #[trigger] wire_messages(s2, bs2, b, hl, bl)
            && s1.is_prefix_of(s2) ==> bs1.is_prefix_of(bs2) && a.is_prefix_of(b)
}

// ====================================================================== T2, T3: the output

/// T2. For any client stream `s` of requests that the proxy accepts, and any cutting of their
/// contents into pieces, the proxy's output is a valid stream of exactly the forwarded
/// requests, the i-th spelled `emits(..)[i]`, within the output limits of `out_limits_ok`.
pub open spec fn thm_output_wellformed() -> bool {
    forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, out_hl: Limits|
        proxy_config_wf(cfg)
        && #[trigger] out_limits_ok(cfg, out_hl)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        ==> wire_messages(
            concat(emits(outs, pieces, cfg.body_limits)),
            emits(outs, pieces, cfg.body_limits),
            outs,
            out_hl,
            cfg.body_limits,
        )
}

/// T3, NO SMUGGLING (strict recipient). Same premises as T2. Then ANY reading of the proxy's
/// output by the M1/M2 grammar, under ANY limits `hl2`, `bl2`, has exactly the proxy's
/// message boundaries (`bs2` = the emitted messages) and exactly the forwarded requests: the
/// same number of messages, the i-th being the proxy's transformation of the i-th client
/// request, with the client's body octets.
pub open spec fn thm_no_smuggling_strict() -> bool {
    forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        proxy_config_wf(cfg)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] wire_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, parsed, hl2, bl2)
        ==> {
            &&& bs2 == emits(outs, pieces, cfg.body_limits)
            &&& parsed == outs
            &&& forall|i: int| 0 <= i < parsed.len() ==>
                    (#[trigger] parsed[i]).body == reqs[i].body && proxy_request(reqs[i], cfg) == Some(parsed[i])
        }
}

// ====================================================================== T4: lenient recipient

/// The lenient recipient reads every strictly valid request as the same request: same octets,
/// same content. (So it is a genuine superset of the strict grammar, and T4 is not vacuous.)
pub open spec fn thm_lenient_superset() -> bool {
    forall|b: Seq<u8>, r: Request, hl: Limits, bl: BodyLimits|
        #[trigger] wire_request(b, r, hl, bl) ==> lenient_request(b, r.body)
}

/// T4, NO SMUGGLING (lenient recipient). Same premises as T2. Then every reading of the
/// proxy's output by the lenient recipient has exactly the proxy's message boundaries and the
/// client's body octets. With T2 and `thm_lenient_superset` there is exactly one such reading.
pub open spec fn thm_no_smuggling_lenient() -> bool {
    forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
        proxy_config_wf(cfg)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] lenient_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, bodies2)
        ==> {
            &&& bs2 == emits(outs, pieces, cfg.body_limits)
            &&& forall|i: int| 0 <= i < bodies2.len() ==> #[trigger] bodies2[i] == reqs[i].body
        }
}

// ====================================================================== T5: the running proxy

/// T5. Whatever the client sends next: if the octets consumed so far, continued by `ext`, are
/// requests the proxy accepts, then what the proxy has written so far is a prefix of its
/// output for those requests (T2, T3, T4 apply to that output). Together with the step
/// contract of `RequestProxy` (nothing is written after Rejected or Closed).
pub open spec fn thm_emitted_is_prefix() -> bool {
    forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>, ext: Seq<u8>, bs2: Seq<Seq<u8>>,
           reqs2: Seq<Request>, outs2: Seq<Request>|
        proxy_config_wf(cfg)
        && #[trigger] proxy_inv(consumed, emitted, cfg)
        && #[trigger] wire_messages(consumed + ext, bs2, reqs2, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs2, outs2, cfg)
        ==> exists|pieces2: Seq<Seq<Seq<u8>>>|
            #[trigger] pieces_fit(reqs2, pieces2)
            && emitted.is_prefix_of(concat(emits(outs2, pieces2, cfg.body_limits)))
}

/// At a message boundary nothing partial has been written: if the consumed octets are
/// complete accepted requests (`at_boundary`, what `RequestProxy::idle` reports), the octets
/// written are exactly their forwarded spellings. This is what makes reuse of the upstream
/// connection safe when `idle()` (TCB.md S-1).
pub open spec fn thm_boundary_output() -> bool {
    forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>|
        proxy_config_wf(cfg) && #[trigger] proxy_inv(consumed, emitted, cfg) && #[trigger] at_boundary(consumed, cfg)
            ==> exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>|
            #[trigger] wire_messages(consumed, bs, reqs, cfg.head_limits, cfg.body_limits)
            && #[trigger] proxy_maps(reqs, outs, cfg)
            && #[trigger] pieces_fit(reqs, pieces)
            && emitted == concat(emits(outs, pieces, cfg.body_limits))
}

/// "close" is final (D-060, review m-4). If a run of complete requests `c2` whose last request
/// carries "close" is a prefix of what the proxy consumed, then the proxy consumed exactly
/// `c2`, and wrote exactly the forwarded spellings of those requests: nothing after the
/// "close" request is consumed or forwarded. Follows from the close clauses of `proxy_inv`
/// (`close_only_last`, no tail after a "close" request) and T1.
pub open spec fn thm_close_is_final() -> bool {
    forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>, c2: Seq<u8>, bs2: Seq<Seq<u8>>, reqs2: Seq<Request>|
        proxy_config_wf(cfg)
        && #[trigger] proxy_inv(consumed, emitted, cfg)
        && #[trigger] wire_messages(c2, bs2, reqs2, cfg.head_limits, cfg.body_limits)
        && c2.is_prefix_of(consumed)
        && reqs2.len() >= 1
        && has_close(reqs2.last().head)
        ==> consumed == c2 && exists|outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>|
            #[trigger] proxy_maps(reqs2, outs, cfg)
            && #[trigger] pieces_fit(reqs2, pieces)
            && emitted == concat(emits(outs, pieces, cfg.body_limits))
}

// ====================================================================== the headline

/// Every strict reading (M1/M2 grammar, ANY limits) of the octets `concat(e)` has exactly the
/// boundaries `e`, exactly the requests `outs`, and the client's content `reqs[i].body`.
pub open spec fn strict_reading_unique(e: Seq<Seq<u8>>, outs: Seq<Request>, reqs: Seq<Request>) -> bool {
    forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        #[trigger] wire_messages(concat(e), bs2, parsed, hl2, bl2) ==> bs2 == e && parsed == outs && forall|i: int|
            0 <= i < parsed.len() ==> (#[trigger] parsed[i]).body == reqs[i].body
}

/// Every lenient reading (recipient.rs) of `concat(e)` has exactly the boundaries `e` and the
/// client's content.
pub open spec fn lenient_reading_unique(e: Seq<Seq<u8>>, reqs: Seq<Request>) -> bool {
    forall|bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
        #[trigger] lenient_messages(concat(e), bs2, bodies2) ==> bs2 == e && forall|i: int|
            0 <= i < bodies2.len() ==> #[trigger] bodies2[i] == reqs[i].body
}

/// The no-smuggling property of one proxy state (`consumed` client octets, `emitted` upstream
/// octets): the consumed octets are complete requests `reqs` (spelled `bs`) and the start
/// `tail` of at most one more; the proxy accepted each of `reqs` and wrote their forwarded
/// spellings `emits(..)` (requests `outs`), then `partial` for the request in progress (empty,
/// or its forwarded head and a prefix of its forwarded body); and every strict and every
/// lenient reading of the complete part has exactly the proxy's boundaries and the client's
/// content.
pub open spec fn end_to_end(consumed: Seq<u8>, emitted: Seq<u8>, cfg: ProxyConfigView) -> bool {
    exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>, tail: Seq<u8>,
           partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] partial_ok(tail, partial, cfg)
        && consumed == concat(bs) + tail
        && emitted == concat(emits(outs, pieces, cfg.body_limits)) + partial
        && strict_reading_unique(emits(outs, pieces, cfg.body_limits), outs, reqs)
        && lenient_reading_unique(emits(outs, pieces, cfg.body_limits), reqs)
}

/// THE NO-SMUGGLING THEOREM (headline; T1 .. T5 composed).
///
/// What it claims. Take any state of a verified `RequestProxy` (every state reached by `new`
/// and `step` satisfies `proxy_inv` under a well-formed configuration). Whatever the client
/// sent, the client octets the proxy consumed are complete requests R1..Rk followed by the
/// start of at most one more, and the octets it wrote upstream are E1..Ek followed by P, where
/// Ei is the forwarded form of Ri (same method, origin-form target, cleaned fields, one
/// canonical framing line, Via, Ri's content) and P is empty or the forwarded head of the
/// request in progress plus a prefix of its body. Then:
///   - every reading of E1..Ek by a strict recipient (the M1/M2 grammar), under ANY size
///     limits, finds exactly the messages E1..Ek, i.e. the forwarded requests, with the
///     client's content;
///   - every reading of E1..Ek by the lenient recipient model of recipient.rs (bare LF line
///     ends, leading empty lines, "_" read as "-", Content-Length lists and leading zeros,
///     chunk extensions, and ANY framing for shapes outside the RFC) finds exactly the
///     messages E1..Ek with the client's content.
/// So no recipient in either model sees a request boundary the proxy did not see, or content
/// the client did not send.
///
/// What it does NOT claim.
///   - Nothing about how P followed by octets that are not this proxy's is read: the shell
///     must not put other octets after P (`RequestProxy::idle`, TCB.md S-1, S-3).
///   - Nothing about recipients outside the two models: method-dependent framing (a back-end
///     that ignores content on GET/DELETE: `thm_bodiless_methods` and, at the connection level,
///     M4 `thm_get_delete_content_last`, D-104), HTTP/1.0 or TE-ignoring upstreams (S-4), name foldings
///     other than case and "_" (D-067), 32-bit length overflow (D-071), bare CR line ends;
///     see TCB.md S-6 and docs/M3_SPEC_NOTES.md U-3.
///   - Nothing about responses (M4), timeouts or liveness beyond the step contract (S-7).
///   - The deployment assumptions S-1 .. S-8 of TCB.md (the shell feeds and writes octets
///     faithfully, the upstream is HTTP/1.1, its limits are adequate or it fails closed, the
///     configuration is validated) are assumed, not proved.
pub open spec fn thm_end_to_end() -> bool {
    forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>|
        proxy_config_wf(cfg) && #[trigger] proxy_inv(consumed, emitted, cfg) ==> end_to_end(consumed, emitted, cfg)
}

} // verus!
