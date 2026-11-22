//! M4: the response head. The status-line grammar, the abstract response head, the wire
//! grammar (a relation, parallel to M1 `wire_request_head`), the canonical serializer, size
//! limits and what the streaming exec response-head parser must guarantee.
//! Sources: RFC 9112 §2.1, §4; RFC 9110 §15.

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

verus! {

/// A response head. RFC 9112 §2.1 and §4:
///   HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]
///   status-line  = HTTP-version SP status-code SP [ reason-phrase ]
/// `status` is the number the three digits denote. `reason` is the reason-phrase octets exactly
/// as received (possibly empty). `fields` keeps every field line, in order, duplicates included.
/// There is no version component: the only accepted version is HTTP/1.1 (D-073).
pub ghost struct ResponseHead {
    pub status: nat,
    pub reason: Seq<u8>,
    pub fields: Seq<Field>,
}

/// A whole response: head, content (the body with any transfer coding removed) and trailer
/// fields (always empty unless the body was chunked).
pub ghost struct Response {
    pub head: ResponseHead,
    pub body: Seq<u8>,
    pub trailers: Seq<Field>,
}

/// RFC 9110 §15: "All valid status codes are within the range of 100 to 599, inclusive."
/// "Values outside the range 100..599 are invalid." Only these are accepted (D-074).
pub open spec fn is_valid_status(s: nat) -> bool {
    100 <= s <= 599
}

/// RFC 9110 §15.2: "The 1xx (Informational) class of status code indicates an interim response".
pub open spec fn is_interim_status(s: nat) -> bool {
    100 <= s <= 199
}

/// A status that is not 1xx: the response is the final response to its request
/// (RFC 9112 §9.2: "a final (non-1xx) response").
pub open spec fn is_final_status(s: nat) -> bool {
    200 <= s <= 599
}

/// RFC 9112 §4:  status-code = 3DIGIT
/// The three digit octets of a status code 100..599, most significant first.
pub open spec fn status_digits(s: nat) -> Seq<u8> {
    seq![(0x30 + s / 100) as u8, (0x30 + (s / 10) % 10) as u8, (0x30 + s % 10) as u8]
}

/// RFC 9112 §4:  reason-phrase = 1*( HTAB / SP / VCHAR / obs-text )
/// Together with the brackets of  [ reason-phrase ]  in the status-line: any number (also zero)
/// of these octets. So no CR, no LF, no other control octet, no DEL.
pub open spec fn is_reason_phrase(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_ows_byte(#[trigger] s[i]) || is_field_vchar(s[i])
}

/// RFC 9112 §4:  status-line = HTTP-version SP status-code SP [ reason-phrase ]
/// Exactly one SP after the version, exactly three digits, then the SP that the ABNF requires
/// even when the reason-phrase is empty ("A server MUST send the space that separates the
/// status-code from the reason-phrase even when the reason-phrase is absent", D-075).
/// A further SP is the first octet of the reason-phrase (SP is a reason-phrase octet).
pub open spec fn wire_status_line(line: Seq<u8>, h: ResponseHead) -> bool {
    &&& is_valid_status(h.status)
    &&& is_reason_phrase(h.reason)
    &&& line == http_version_1_1() + seq![SP] + status_digits(h.status) + seq![SP] + h.reason
}

/// RFC 9112 §2.1, without the message body, for a response:
///   HTTP-message = start-line CRLF *( field-line CRLF ) CRLF ;  start-line = status-line
/// The field lines follow exactly the M1 grammar (`wire_field_lines`). No empty line before the
/// status-line, CRLF only (as D-001, D-003 for requests).
pub open spec fn wire_response_head(bytes: Seq<u8>, h: ResponseHead) -> bool {
    exists|status_line: Seq<u8>, field_lines: Seq<u8>|
        bytes == status_line + crlf() + field_lines + crlf()
            && #[trigger] wire_status_line(status_line, h)
            && #[trigger] wire_field_lines(field_lines, h.fields)
}

/// Well-formedness of an abstract response head.
pub open spec fn valid_response_head(h: ResponseHead) -> bool {
    &&& is_valid_status(h.status)
    &&& is_reason_phrase(h.reason)
    &&& forall|i: int| 0 <= i < h.fields.len() ==> valid_field(#[trigger] h.fields[i])
}

/// The one canonical wire spelling of a response head (the form the proxy emits):
///   "HTTP/1.1" SP status-code SP reason-phrase CRLF *( field-name ":" SP field-value CRLF ) CRLF
/// The reason-phrase is the one received, unchanged (D-075); the SP before it is always written.
pub open spec fn serialize_response_head(h: ResponseHead) -> Seq<u8> {
    http_version_1_1() + seq![SP] + status_digits(h.status) + seq![SP] + h.reason + crlf()
        + serialize_fields(h.fields) + crlf()
}

// ------------------------------------------------------------------ limits

/// A request head with only the given field lines. Used to apply the M1/M2 definitions
/// `within_limits` and `request_framing` to response fields: both look only at the field lines
/// (and `within_limits` at the octets).
pub open spec fn fields_only(fields: Seq<Field>) -> RequestHead {
    RequestHead { method: Seq::<u8>::empty(), target: Seq::<u8>::empty(), fields: fields }
}

/// Sensible response-head limits: the shortest status line ("HTTP/1.1 200 ", 13 octets) fits in
/// a line, and a head of one maximal line plus CRLF CRLF fits in the head limit.
pub open spec fn resp_limits_wf(limits: Limits) -> bool {
    13 <= limits.max_line_len && limits.max_line_len + 4 <= limits.max_head_len
}

/// `bytes` is an acceptable response head spelling `h`: grammatical and within the M1 limits
/// (head length, number of field lines, line length; D-015 applied to responses, D-076).
pub open spec fn resp_accepts(bytes: Seq<u8>, h: ResponseHead, limits: Limits) -> bool {
    wire_response_head(bytes, h) && within_limits(bytes, fields_only(h.fields), limits)
}

/// Some prefix of `buf` is an acceptable response head.
pub open spec fn resp_has_accepted_prefix(buf: Seq<u8>, limits: Limits) -> bool {
    exists|n: int, h: ResponseHead| 0 <= n <= buf.len() && #[trigger] resp_accepts(buf.subrange(0, n), h, limits)
}

// ------------------------------------------------------------------ parser contract

/// Spec-level result of one call of the response-head parser (as M1 `ParseOutcome`).
pub ghost enum RespParseOutcome {
    /// The first `consumed` octets of the buffer are a response head, spelling `head`.
    Complete { head: ResponseHead, consumed: nat },
    /// No head yet; more octets are needed.
    Incomplete,
    /// No head, and no further octets can ever produce one.
    Reject,
}

/// The contract of the streaming response-head parser, exactly as M1
/// `parse_request_head_contract`: Complete only on an acceptable head; Incomplete only below
/// the head limit and when no prefix is an acceptable head; Reject only when no extension of
/// the buffer has an acceptable head as a prefix (never spurious).
pub open spec fn parse_response_head_contract(buf: Seq<u8>, limits: Limits, out: RespParseOutcome) -> bool {
    match out {
        RespParseOutcome::Complete { head, consumed } => {
            consumed <= buf.len() && resp_accepts(buf.subrange(0, consumed as int), head, limits)
        },
        RespParseOutcome::Incomplete => {
            &&& !resp_has_accepted_prefix(buf, limits)
            &&& buf.len() < limits.max_head_len
        },
        RespParseOutcome::Reject => {
            forall|ext: Seq<u8>| !#[trigger] resp_has_accepted_prefix(buf + ext, limits)
        },
    }
}

} // verus!
