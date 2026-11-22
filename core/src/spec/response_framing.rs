//! M4: how the body of a response is delimited (RFC 9112 §6.3, all eight rules in order), the
//! response body on the wire, and a whole "answer" to one request: zero or more interim (1xx)
//! heads, then one final response (RFC 9112 §9.2; RFC 9110 §15.2).
//!
//! `response_framing` is a spec function: total and deterministic by construction. Unlike
//! request framing it depends on the request method (HEAD, CONNECT) and on the status code.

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
use super::response::*;

verus! {

/// How the body of a response is delimited.
pub ghost enum RespFraming {
    /// No body: the response ends with its head. RFC 9112 §6.3 rule 1.
    NoBody,
    /// The body is exactly this many octets. Rule 6.
    ContentLength(nat),
    /// The body is in the chunked transfer coding. Rule 4.
    Chunked,
    /// The body is every octet until the server closes the connection. Rule 8.
    UntilClose,
    /// The proxy cannot frame this response so that every recipient agrees; it is refused.
    Invalid,
}

/// `limits` without a content limit (largest u64). Used for responses to HEAD and 304, whose
/// Content-Length announces the length of a body that is not sent (RFC 9110 §8.6), so the
/// content limit does not apply; the value must still fit in a u64 (D-078).
pub open spec fn any_length(limits: BodyLimits) -> BodyLimits {
    BodyLimits {
        max_content_length: 0xffff_ffff_ffff_ffffu64,
        max_trailer_len: limits.max_trailer_len,
        max_trailer_fields: limits.max_trailer_fields,
    }
}

/// RFC 9112 §6.3 for a response to a request with method `req_method`, every ambiguous case
/// refused. `f` is the M2 request-framing decision applied to the response's field lines: it is
/// Invalid on a look-alike framing name (D-039), on both Transfer-Encoding and Content-Length
/// (rule 3, D-021), on a Transfer-Encoding other than one line "chunked" (rule 4 second part,
/// D-022), and on an invalid or duplicate Content-Length (rule 5, D-024 .. D-026).
///   rule 1: "Any response to a HEAD request and any response with a 1xx (Informational), 204
///           (No Content), or 304 (Not Modified) status code is always terminated by the first
///           empty line after the header fields"                                   -> NoBody
///           but for 1xx and 204 any Transfer-Encoding or Content-Length line is refused (RFC
///           9112 §6.1, RFC 9110 §8.6: "A server MUST NOT send" them there; D-077), except
///           that a 204 may carry exactly one "Content-Length: 0" line and no
///           Transfer-Encoding (D-106, user-approved 2026-11-20; the line is not forwarded,
///           `resp_framing_fields`); for HEAD and 304 they may be present but must be valid
///           (D-078).
///   rule 2: "Any 2xx (Successful) response to a CONNECT request implies that the connection
///           will become a tunnel"; CONNECT is never forwarded (D-058)             -> Invalid
///   rules 3 .. 6 as for requests                     -> Chunked / ContentLength(n) / Invalid
///   rule 8: "Otherwise, this is a response message without a declared message body length, so
///           the message body length is determined by the number of octets received prior to
///           the server closing the connection."                                  -> UntilClose
/// HEAD is recognised ignoring ASCII case, as D-066 does for the bodiless methods (D-079).
pub open spec fn response_framing(req_method: Seq<u8>, head: ResponseHead, limits: BodyLimits) -> RespFraming {
    let s = head.status;
    let f = request_framing(fields_only(head.fields), limits);
    if is_interim_status(s) || s == 204 {
        if f is NoBody || (s == 204 && f == Framing::ContentLength(0)) {
            RespFraming::NoBody
        } else {
            RespFraming::Invalid
        }
    } else if eq_ignore_case(req_method, m_head()) || s == 304 {
        if request_framing(fields_only(head.fields), any_length(limits)) is Invalid {
            RespFraming::Invalid
        } else {
            RespFraming::NoBody
        }
    } else if eq_ignore_case(req_method, m_connect()) && 200 <= s <= 299 {
        RespFraming::Invalid
    } else {
        match f {
            Framing::NoBody => RespFraming::UntilClose,
            Framing::ContentLength(n) => RespFraming::ContentLength(n),
            Framing::Chunked => RespFraming::Chunked,
            Framing::Invalid => RespFraming::Invalid,
        }
    }
}

/// `bytes` is the body of a response with framing `f`, carrying content `body` and trailer
/// fields `trailers`. `eos` says that the stream ends right after `bytes`.
///   NoBody, ContentLength, Chunked   as for requests (M2 `wire_body`)
///   UntilClose  the body is everything up to the end of the stream (rule 8), so only with
///               `eos`; RFC 9112 §8: "A response that has neither chunked transfer coding nor
///               Content-Length is terminated by closure of the connection and, if the header
///               section was received intact, is considered complete"; the content limit
///               applies (D-080)
///   Invalid     no octet string is a body
pub open spec fn wire_resp_body(f: RespFraming, limits: BodyLimits, bytes: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>, eos: bool) -> bool {
    match f {
        RespFraming::NoBody => wire_body(Framing::NoBody, limits, bytes, body, trailers),
        RespFraming::ContentLength(n) => wire_body(Framing::ContentLength(n), limits, bytes, body, trailers),
        RespFraming::Chunked => wire_body(Framing::Chunked, limits, bytes, body, trailers),
        RespFraming::UntilClose => eos && body == bytes && trailers.len() == 0 && bytes.len()
            <= limits.max_content_length,
        RespFraming::Invalid => false,
    }
}

/// Everything the upstream sends for one request (RFC 9112 §9.2: "More than one response
/// message per request only occurs when one or more informational responses (1xx ...)
/// precede a final response to the same request"): the interim heads, then the final response.
pub ghost struct Answer {
    pub interim: Seq<ResponseHead>,
    pub response: Response,
}

/// `bytes` is exactly the interim heads `hs`, one after the other, each an acceptable head with
/// a 1xx status. RFC 9110 §15.2: "A 1xx response is terminated by the end of the header
/// section; it cannot contain content or trailers."
pub open spec fn wire_interims(bytes: Seq<u8>, hs: Seq<ResponseHead>, limits: Limits) -> bool {
    exists|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && bytes == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], limits) && is_interim_status(hs[k].status)
}

/// `bytes` is the answer `a` to a request with method `req_method`: interim heads, then an
/// acceptable final head (non-1xx status), then the body its framing calls for. Nothing before,
/// between or after. `eos`: the stream ends right after `bytes` (matters only for UntilClose).
pub open spec fn wire_answer(bytes: Seq<u8>, req_method: Seq<u8>, a: Answer, hl: Limits, bl: BodyLimits, eos: bool) -> bool {
    exists|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        bytes == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, hl) && resp_accepts(hb, a.response.head, hl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(req_method, a.response.head, bl),
            bl,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        )
}

/// `s` is, for the request methods `methods` in order, exactly one answer each: `bs[i]` is the
/// octets of answer `as_[i]` to the request with method `methods[i]`. Only the last answer may
/// end at the end of the stream (`eos`). This is how a client that sent requests with these
/// methods reads a response stream (RFC 9112 §9.2: it "MUST associate each received response
/// message on that connection to the first outstanding request that has not yet received a
/// final (non-1xx) response").
pub open spec fn wire_answers(s: Seq<u8>, bs: Seq<Seq<u8>>, methods: Seq<Seq<u8>>, as_: Seq<Answer>, hl: Limits, bl: BodyLimits, eos: bool) -> bool {
    &&& bs.len() == as_.len()
    &&& methods.len() == as_.len()
    &&& s == concat(bs)
    &&& forall|i: int|
        0 <= i < as_.len() ==> wire_answer(#[trigger] bs[i], methods[i], as_[i], hl, bl, eos && i == as_.len() - 1)
}

} // verus!
