//! The message-framing decision: which of the three ways (no body, Content-Length,
//! chunked) delimits the body of a request, as a function of its head.
//! Sources: RFC 9112 §6, §6.1, §6.2, §6.3; RFC 9110 §5.1, §8.6.
//!
//! `request_framing` is a spec function, so it is total (every head gets exactly one
//! answer) and deterministic (the same head always gets the same answer) by construction.
//! It does not look at the method: RFC 9112 §6 "Request message framing is independent of
//! method semantics."

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::body_limits::*;

verus! {

/// ASCII lower-casing of one octet: "A".."Z" (%x41-5A) map to "a".."z" (%x61-7A); every
/// other octet, including every octet >= 0x80, is unchanged.
pub open spec fn ascii_lower(b: u8) -> u8 {
    if 0x41 <= b <= 0x5A {
        (b + 0x20) as u8
    } else {
        b
    }
}

/// `a` and `b` are the same octet string up to ASCII letter case.
/// RFC 9110 §5.1: "Field names are case-insensitive".
/// RFC 9112 §7: "All transfer-coding names are case-insensitive".
pub open spec fn eq_ignore_case(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> ascii_lower(#[trigger] a[i]) == ascii_lower(b[i])
}

/// "content-length" (RFC 9110 §8.6)
pub open spec fn name_content_length() -> Seq<u8> {
    seq![b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h']
}

/// "transfer-encoding" (RFC 9112 §6.1)
pub open spec fn name_transfer_encoding() -> Seq<u8> {
    seq![b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// "chunked" (RFC 9112 §7.1)
pub open spec fn coding_chunked() -> Seq<u8> {
    seq![b'c', b'h', b'u', b'n', b'k', b'e', b'd']
}

/// `f` is a Content-Length field line (name compared case-insensitively).
pub open spec fn is_cl_field(f: Field) -> bool {
    eq_ignore_case(f.name, name_content_length())
}

/// `f` is a Transfer-Encoding field line (name compared case-insensitively).
pub open spec fn is_te_field(f: Field) -> bool {
    eq_ignore_case(f.name, name_transfer_encoding())
}

/// Name folding used only to detect look-alike names (D-039): ASCII lower-casing, and
/// then "_" (%x5F) is read as "-" (%x2D). Gateways in the CGI tradition do not tell the
/// two apart.
pub open spec fn fold_name_octet(b: u8) -> u8 {
    if b == 0x5F {
        0x2Du8
    } else {
        ascii_lower(b)
    }
}

/// `a` and `b` are the same octet string after `fold_name_octet`.
pub open spec fn eq_folded(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int|
        0 <= i < a.len() ==> fold_name_octet(#[trigger] a[i]) == fold_name_octet(b[i])
}

/// `f` is not a Content-Length or Transfer-Encoding field line, but its name becomes one
/// of those two names when "_" is read as "-" (for example "Transfer_Encoding",
/// "content_length"). RFC 9110 §5.1 makes such a name a different field; a lenient
/// recipient may still take it for a framing field.
pub open spec fn is_framing_lookalike(f: Field) -> bool {
    ||| eq_folded(f.name, name_content_length()) && !is_cl_field(f)
    ||| eq_folded(f.name, name_transfer_encoding()) && !is_te_field(f)
}

/// Some field line of the head is a framing look-alike.
pub open spec fn has_framing_lookalike(fields: Seq<Field>) -> bool {
    exists|i: int| 0 <= i < fields.len() && is_framing_lookalike(#[trigger] fields[i])
}

/// The values of all field lines named `name` (case-insensitively), in order, one entry
/// per field line. Nothing is split at commas and nothing is merged.
pub open spec fn field_values(fields: Seq<Field>, name: Seq<u8>) -> Seq<Seq<u8>>
    decreases fields.len(),
{
    if fields.len() == 0 {
        Seq::<Seq<u8>>::empty()
    } else if eq_ignore_case(fields[0].name, name) {
        seq![fields[0].value] + field_values(fields.drop_first(), name)
    } else {
        field_values(fields.drop_first(), name)
    }
}

/// Value of a decimal digit octet ("0" = %x30 is 0, ..., "9" = %x39 is 9); 0 for any other octet.
pub open spec fn digit_value(b: u8) -> nat {
    if is_digit(b) {
        (b - 0x30) as nat
    } else {
        0
    }
}

/// The number a string of decimal digits denotes, most significant digit first.
/// RFC 9112 §6.2: "the anticipated size, as a decimal number of octets".
pub open spec fn decimal_value(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        10 * decimal_value(s.drop_last()) + digit_value(s.last())
    }
}

/// RFC 9110 §8.6:  Content-Length = 1*DIGIT
/// Stricter than the ABNF (D-026): no leading zero, except that the value zero is the one
/// octet "0". No sign, no whitespace, no comma list (D-025): only DIGIT octets.
pub open spec fn is_content_length_value(s: Seq<u8>) -> bool {
    &&& s.len() >= 1
    &&& forall|i: int| 0 <= i < s.len() ==> is_digit(#[trigger] s[i])
    &&& s.len() >= 2 ==> s[0] != 0x30
}

/// How the body of a request is delimited.
pub ghost enum Framing {
    /// No body: the request ends with its head. RFC 9112 §6.3 rule 7.
    NoBody,
    /// The body is exactly this many octets. RFC 9112 §6.3 rule 6.
    ContentLength(nat),
    /// The body is in the chunked transfer coding. RFC 9112 §6.3 rule 4.
    Chunked,
    /// The head does not determine a body length that every recipient agrees on; the
    /// request is rejected.
    Invalid,
}

/// RFC 9112 §6.3 for requests, with every ambiguous case rejected:
///   rule 7:  neither field present                                      -> NoBody
///   rule 4:  one Transfer-Encoding line whose value is "chunked"
///            (any letter case), and no Content-Length line             -> Chunked
///   rule 6:  one Content-Length line whose value is a canonical decimal
///            number not above the limit, and no Transfer-Encoding line -> ContentLength
///   rule 3 (both fields present, D-021), rule 4 second part (chunked not the final
///   coding) and rule 5 (invalid Content-Length), and every other case
///   (D-022 .. D-027)                                                    -> Invalid
/// Before any of these: a head with a framing look-alike name (D-039)   -> Invalid
pub open spec fn request_framing(head: RequestHead, limits: BodyLimits) -> Framing {
    let te = field_values(head.fields, name_transfer_encoding());
    let cl = field_values(head.fields, name_content_length());
    if has_framing_lookalike(head.fields) {
        Framing::Invalid
    } else if te.len() == 0 && cl.len() == 0 {
        Framing::NoBody
    } else if te.len() == 1 && cl.len() == 0 && eq_ignore_case(te[0], coding_chunked()) {
        Framing::Chunked
    } else if te.len() == 0 && cl.len() == 1 && is_content_length_value(cl[0]) && decimal_value(cl[0])
        <= limits.max_content_length {
        Framing::ContentLength(decimal_value(cl[0]))
    } else {
        Framing::Invalid
    }
}

} // verus!
