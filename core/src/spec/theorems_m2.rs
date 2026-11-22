//! M2 theorem statements. Each is a closed proposition `thm_xxx() -> bool`; the prover
//! supplies, outside spec/, a `proof fn ... ensures thm_xxx()`. Nothing here is a proof.
//! The helper predicates in this file are used by the statements only.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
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

verus! {

// ====================================================================== framing

/// No field line is a Content-Length or a Transfer-Encoding.
pub open spec fn no_framing_field(fields: Seq<Field>) -> bool {
    forall|j: int| 0 <= j < fields.len() ==> !is_te_field(#[trigger] fields[j]) && !is_cl_field(fields[j])
}

/// Field line `i` exists, and no OTHER field line is a Content-Length or a Transfer-Encoding.
pub open spec fn only_framing_field_at(fields: Seq<Field>, i: int) -> bool {
    &&& 0 <= i < fields.len()
    &&& forall|j: int|
        0 <= j < fields.len() && j != i ==> !is_te_field(#[trigger] fields[j]) && !is_cl_field(fields[j])
}

/// Exactly one framing field line, and it is "Transfer-Encoding: chunked" (any letter case).
pub open spec fn framed_by_chunked(fields: Seq<Field>) -> bool {
    exists|i: int|
        #[trigger] only_framing_field_at(fields, i) && is_te_field(fields[i]) && eq_ignore_case(
            fields[i].value,
            coding_chunked(),
        )
}

/// Exactly one framing field line, and it is a Content-Length whose value is the canonical
/// decimal spelling of `n`, with `n` not above the limit.
pub open spec fn framed_by_content_length(fields: Seq<Field>, n: nat, limits: BodyLimits) -> bool {
    exists|i: int|
        #[trigger] only_framing_field_at(fields, i) && is_cl_field(fields[i]) && is_content_length_value(
            fields[i].value,
        ) && decimal_value(fields[i].value) == n && n <= limits.max_content_length
}

/// NoBody exactly when the head has neither a Content-Length nor a Transfer-Encoding line
/// (and no look-alike name).
pub open spec fn thm_framing_no_body_iff() -> bool {
    forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) is NoBody <==> no_framing_field(head.fields)
            && !has_framing_lookalike(head.fields)
}

/// Chunked exactly when the head has one framing field line and it is
/// "Transfer-Encoding: chunked" (and there is no look-alike name).
pub open spec fn thm_framing_chunked_iff() -> bool {
    forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) is Chunked <==> framed_by_chunked(head.fields)
            && !has_framing_lookalike(head.fields)
}

/// ContentLength(n) exactly when the head has one framing field line and it is a
/// Content-Length with the canonical decimal value n, within the limit (and there is no
/// look-alike name). Stated as the two directions.
/// (Together with the two statements above: every other head is Invalid.)
pub open spec fn thm_framing_content_length_iff() -> bool {
    &&& forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) matches Framing::ContentLength(n) ==> framed_by_content_length(
            head.fields,
            n,
            limits,
        ) && !has_framing_lookalike(head.fields)
    &&& forall|head: RequestHead, limits: BodyLimits, n: nat|
        #[trigger] framed_by_content_length(head.fields, n, limits) && !has_framing_lookalike(head.fields)
            ==> request_framing(head, limits) == Framing::ContentLength(n)
}

/// Look-alike names (A04, D-039): a head with a field whose name is not Content-Length or
/// Transfer-Encoding but becomes one of them when "_" is read as "-" is Invalid, whatever
/// else the head contains.
pub open spec fn thm_framing_lookalike_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_framing_lookalike(#[trigger] head.fields[i]) ==> (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid
}

/// A01, A02 (CL.TE, TE.CL): a head with both a Transfer-Encoding line and a Content-Length
/// line is Invalid, whatever their values and order.
pub open spec fn thm_framing_te_and_cl_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < head.fields.len() && 0 <= j < head.fields.len() && is_te_field(#[trigger] head.fields[i])
            && is_cl_field(#[trigger] head.fields[j]) ==> (#[trigger] request_framing(head, limits)) is Invalid
}

/// A03, A04, A06: a head with a Transfer-Encoding line whose value is anything but
/// "chunked" (any letter case) is Invalid: other codings, comma lists, parameters, quotes,
/// inner whitespace, obs-text, the empty value.
pub open spec fn thm_framing_te_not_chunked_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && !eq_ignore_case(
            head.fields[i].value,
            coding_chunked(),
        ) ==> (#[trigger] request_framing(head, limits)) is Invalid
}

/// A05: a head with two Transfer-Encoding lines is Invalid, whatever their values.
pub open spec fn thm_framing_duplicate_te_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && is_te_field(
            #[trigger] head.fields[j],
        ) ==> (#[trigger] request_framing(head, limits)) is Invalid
}

/// A07: a head with two Content-Length lines is Invalid, even when their values are equal.
pub open spec fn thm_framing_duplicate_cl_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && is_cl_field(
            #[trigger] head.fields[j],
        ) ==> (#[trigger] request_framing(head, limits)) is Invalid
}

/// A08: a head with a Content-Length line whose value is not a canonical decimal number
/// within the limit is Invalid: sign, whitespace, comma, hex, leading zero, empty, too large.
pub open spec fn thm_framing_bad_cl_invalid() -> bool {
    forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && !(is_content_length_value(
            head.fields[i].value,
        ) && decimal_value(head.fields[i].value) <= limits.max_content_length) ==> (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid
}

// ====================================================================== chunked coding

/// Unambiguity: a chunked body has one content and one list of trailer fields.
pub open spec fn thm_chunked_unambiguous() -> bool {
    forall|b: Seq<u8>, d1: Seq<u8>, t1: Seq<Field>, d2: Seq<u8>, t2: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b, d1, t1, limits) && #[trigger] wire_chunked_body(b, d2, t2, limits)
            ==> d1 == d2 && t1 == t2
}

/// Prefix-freeness: no chunked body is a proper prefix of another chunked body, so the
/// place where a chunked body ends in an octet stream is unambiguous.
pub open spec fn thm_chunked_prefix_free() -> bool {
    forall|b1: Seq<u8>, d1: Seq<u8>, t1: Seq<Field>, b2: Seq<u8>, d2: Seq<u8>, t2: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b1, d1, t1, limits) && #[trigger] wire_chunked_body(b2, d2, t2, limits)
            && b1.is_prefix_of(b2) ==> b1 == b2
}

/// `s` starts with one strict chunk:  chunk-size CRLF chunk-data CRLF,  the size having no
/// leading zero, being the exact length of the data, and being at most `max`.
pub open spec fn starts_with_chunk(s: Seq<u8>, max: nat) -> bool {
    exists|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
        s == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
            == data.len() && data.len() <= max
}

/// `s` is exactly the end of a chunked body with trailer fields `trailers`:
///   "0" CRLF *( field-line CRLF ) CRLF
pub open spec fn is_chunked_end(s: Seq<u8>, trailers: Seq<Field>) -> bool {
    exists|tb: Seq<u8>| s == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, trailers)
}

/// `s` starts with a strict chunk-size line: 1 to 16 hex digits and then directly CR LF.
/// The digits have no leading zero (unless the line is the single digit "0") and their
/// value is at most `max`.
pub open spec fn starts_with_size_line(s: Seq<u8>, max: nat) -> bool {
    exists|k: int|
        1 <= k <= 16 && k + 2 <= s.len() && all_hexdig(#[trigger] s.subrange(0, k)) && s.subrange(k, k + 2)
            == crlf() && hex_value(s.subrange(0, k)) <= max && (k >= 2 ==> s[0] != 0x30)
}

/// Strict structure (A11, A13, A14, A18). Cut a chunked body after any number of whole
/// chunks (`p` is those chunks, `s` is the rest). Then the rest either starts with one
/// more strict chunk, or it is exactly the end "0 CRLF trailer-section CRLF" and the
/// content is exactly the data of the chunks before the cut. There is no third
/// possibility: no chunk extension, no bare LF or bare CR as a terminator, no whitespace
/// around a size, no size above the limit, no trailer line that is not a strict field line.
pub open spec fn thm_chunked_structure() -> bool {
    forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(p + s, d, t, limits) ==> starts_with_chunk(
            s,
            limits.max_content_length as nat,
        ) || (is_chunked_end(s, t) && d == concat(chunks))
}

/// A11, A13, A14 in one line. At every chunk boundary of a chunked body (the start of
/// the body, or just after a whole chunk) comes a strict chunk-size line: hex digits and
/// then directly CR LF. So the octet after the digits is never ";" (no extension), never
/// SP or HTAB, never a bare LF, and a CR there is always followed by LF. The size has at
/// most 16 digits and is at most `max_content_length`, so it cannot overflow a u64.
pub open spec fn thm_chunk_size_line_strict() -> bool {
    forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(p + s, d, t, limits)
            ==> starts_with_size_line(s, limits.max_content_length as nat)
}

/// Every field of the list is a well-formed field (token name, strict field value).
pub open spec fn all_valid_fields(fields: Seq<Field>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i])
}

/// A18: the trailer fields of a chunked body are well-formed fields, exactly as header
/// fields are; there are at most `max_trailer_fields` of them; and the body ends with a
/// trailer section `tb` spelling them plus the final CRLF, together at most
/// `max_trailer_len` octets.
pub open spec fn thm_trailers_valid() -> bool {
    forall|b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| #[trigger]
        wire_chunked_body(b, d, t, limits) ==> all_valid_fields(t) && t.len() <= limits.max_trailer_fields && exists|
            tb: Seq<u8>,
        |
            #[trigger] wire_field_lines(tb, t) && tb.len() + 2 <= limits.max_trailer_len && tb.len() + 2 <= b.len()
                && b.subrange(b.len() - tb.len() - 2, b.len() as int) == tb + crlf()
}

// ====================================================================== whole request

/// THE message-boundary theorem. If an octet string is an accepted request, then no
/// proper prefix of it and no extension of it is an accepted request, and it spells
/// exactly one request (one head, one content, one list of trailers). So in an octet
/// stream the first request and the place where it ends are determined.
pub open spec fn thm_request_boundary() -> bool {
    forall|b1: Seq<u8>, r1: Request, b2: Seq<u8>, r2: Request, head_limits: Limits, limits: BodyLimits|
        #[trigger] wire_request(b1, r1, head_limits, limits) && #[trigger] wire_request(b2, r2, head_limits, limits)
            && b1.is_prefix_of(b2) ==> b1 == b2 && r1 == r2
}

/// Stream form of the boundary theorem: if two prefixes of one octet stream are both
/// accepted requests, they are the same prefix and the same request. The first request of
/// a stream, and where it ends, is unique.
pub open spec fn thm_first_request_unique() -> bool {
    forall|s: Seq<u8>, n1: int, r1: Request, n2: int, r2: Request, head_limits: Limits, limits: BodyLimits|
        0 <= n1 <= s.len() && 0 <= n2 <= s.len() && #[trigger] wire_request(
            s.subrange(0, n1),
            r1,
            head_limits,
            limits,
        ) && #[trigger] wire_request(s.subrange(0, n2), r2, head_limits, limits) ==> n1 == n2 && r1 == r2
}

/// A17: where a request ends depends on the framing of its head and on nothing else (not
/// on the method). Let `hb` be an accepted head and `b` an accepted request that starts
/// with `hb`. Then `b` has that head; if the framing is NoBody, `b` is exactly `hb` (a GET,
/// or a POST, without framing fields has no body: the next octet starts the next request);
/// if the framing is ContentLength(n), `b` is `hb` plus exactly n octets, which are the
/// content (also for GET, HEAD, DELETE, OPTIONS).
pub open spec fn thm_a17_request_end() -> bool {
    forall|hb: Seq<u8>, head: RequestHead, b: Seq<u8>, r: Request, head_limits: Limits, limits: BodyLimits|
        #[trigger] accepts(hb, head, head_limits) && hb.is_prefix_of(b) && #[trigger] wire_request(
            b,
            r,
            head_limits,
            limits,
        ) ==> {
            &&& r.head == head
            &&& request_framing(head, limits) is NoBody ==> b == hb && r.body.len() == 0
            &&& request_framing(head, limits) matches Framing::ContentLength(n) ==> b.len() == hb.len() + n
                && r.body == b.subrange(hb.len() as int, b.len() as int) && r.trailers.len() == 0
        }
}

// ====================================================================== canonical serializer

/// The canonical hex spelling of a number n >= 1 is a strict chunk-size with value n.
pub open spec fn thm_hex_digits_correct() -> bool {
    forall|n: nat| n >= 1 ==> is_chunk_size(#[trigger] hex_digits(n)) && hex_value(hex_digits(n)) == n
}

/// The trailers are well-formed fields and their canonical spelling is within the limits.
pub open spec fn trailers_fit(trailers: Seq<Field>, limits: BodyLimits) -> bool {
    &&& forall|i: int| 0 <= i < trailers.len() ==> valid_field(#[trigger] trailers[i])
    &&& trailers.len() <= limits.max_trailer_fields
    &&& serialize_fields(trailers).len() + 2 <= limits.max_trailer_len
}

/// Serializer correctness: content cut into pieces in any way (empty pieces allowed),
/// spelled as canonical chunks followed by the canonical end, is a chunked body with
/// exactly that content and those trailers.
pub open spec fn thm_serialize_chunked_correct() -> bool {
    forall|pieces: Seq<Seq<u8>>, trailers: Seq<Field>, limits: BodyLimits|
        concat(pieces).len() <= limits.max_content_length && trailers_fit(trailers, limits)
            ==> #[trigger] wire_chunked_body(
            serialize_chunks(pieces) + serialize_last_chunk(trailers),
            concat(pieces),
            trailers,
            limits,
        )
}

/// The pieces and trailers are something the framing can carry:
///   NoBody            no content, no trailers
///   ContentLength(n)  exactly n octets of content, no trailers
///   Chunked           content within the limit, trailers well-formed and within the limits
///   Invalid           nothing
pub open spec fn body_parts_fit(framing: Framing, limits: BodyLimits, pieces: Seq<Seq<u8>>, trailers: Seq<Field>) -> bool {
    match framing {
        Framing::NoBody => concat(pieces).len() == 0 && trailers.len() == 0,
        Framing::ContentLength(n) => concat(pieces).len() == n && trailers.len() == 0,
        Framing::Chunked => concat(pieces).len() <= limits.max_content_length && trailers_fit(trailers, limits),
        Framing::Invalid => false,
    }
}

/// Body serializer correctness: when the pieces and trailers fit the framing, the canonical
/// spelling is a body of that framing with exactly that content and those trailers.
/// (Without the premise it is not: six octets are no ContentLength(5) body, and a trailer
/// value containing CR LF would end a chunked body early.)
pub open spec fn thm_serialize_body_correct() -> bool {
    forall|framing: Framing, limits: BodyLimits, pieces: Seq<Seq<u8>>, trailers: Seq<Field>|
        #[trigger] body_parts_fit(framing, limits, pieces, trailers) ==> wire_body(
            framing,
            limits,
            serialize_body(framing, pieces, trailers),
            concat(pieces),
            trailers,
        )
}

/// Round trip: the content and trailers of any accepted body, re-emitted canonically
/// under the same framing (the content cut into pieces in any way), are again an accepted
/// body with the same content and the same trailers. For a chunked body the canonical
/// trailer section must still fit the limits (it can be one octet per field longer than
/// the received one, D-019).
pub open spec fn thm_serialize_body_roundtrip() -> bool {
    forall|framing: Framing, limits: BodyLimits, b: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>, pieces: Seq<Seq<u8>>|
        #[trigger] wire_body(framing, limits, b, body, trailers) && #[trigger] concat(pieces) == body && (framing
            is Chunked ==> trailers_fit(trailers, limits)) ==> wire_body(
            framing,
            limits,
            serialize_body(framing, pieces, trailers),
            body,
            trailers,
        )
}

// ====================================================================== decoder contract

/// A Done answer is the only possible final answer. If Done satisfies the step contract,
/// then Reject does not, and any other Done that satisfies it is the same (same number of
/// consumed octets, same data, same trailers).
pub open spec fn thm_decode_done_unique() -> bool {
    forall|framing: Framing, limits: BodyLimits, pre: BodyProgress, input: Seq<u8>, o1: StepOutcome, o2: StepOutcome|
        #[trigger] decode_step_contract(framing, limits, pre, input, o1) && #[trigger] decode_step_contract(
            framing,
            limits,
            pre,
            input,
            o2,
        ) && o1.status is Done ==> !(o2.status is Reject) && (o2.status is Done ==> o1 == o2)
}

} // verus!
