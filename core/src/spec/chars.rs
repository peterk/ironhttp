//! Octet classes and lexical elements.
//! Sources: RFC 5234 Appendix B.1 (core rules), RFC 9110 §5.5, §5.6.2, §5.6.3,
//! RFC 9112 §2.3, §3.2.

use vstd::prelude::*;

verus! {

/// RFC 5234 B.1:  HTAB = %x09
pub const HTAB: u8 = 0x09;

/// RFC 5234 B.1:  LF = %x0A
pub const LF: u8 = 0x0A;

/// RFC 5234 B.1:  CR = %x0D
pub const CR: u8 = 0x0D;

/// RFC 5234 B.1:  SP = %x20
pub const SP: u8 = 0x20;

/// The ":" of RFC 9112 §5:  field-line = field-name ":" OWS field-value OWS
pub const COLON: u8 = 0x3A;

/// RFC 5234 B.1:  CRLF = CR LF
pub open spec fn crlf() -> Seq<u8> {
    seq![CR, LF]
}

/// RFC 5234 B.1:  DIGIT = %x30-39
pub open spec fn is_digit(b: u8) -> bool {
    0x30 <= b <= 0x39
}

/// RFC 5234 B.1:  ALPHA = %x41-5A / %x61-7A
pub open spec fn is_alpha(b: u8) -> bool {
    (0x41 <= b <= 0x5A) || (0x61 <= b <= 0x7A)
}

/// RFC 5234 B.1:  VCHAR = %x21-7E
pub open spec fn is_vchar(b: u8) -> bool {
    0x21 <= b <= 0x7E
}

/// RFC 9110 §5.5:  obs-text = %x80-FF
pub open spec fn is_obs_text(b: u8) -> bool {
    0x80 <= b
}

/// RFC 9110 §5.6.2:
///   tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*"
///         / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
///         / DIGIT / ALPHA
pub open spec fn is_tchar(b: u8) -> bool {
    b == 0x21  // "!"
    || b == 0x23  // "#"
    || b == 0x24  // "$"
    || b == 0x25  // "%"
    || b == 0x26  // "&"
    || b == 0x27  // "'"
    || b == 0x2A  // "*"
    || b == 0x2B  // "+"
    || b == 0x2D  // "-"
    || b == 0x2E  // "."
    || b == 0x5E  // "^"
    || b == 0x5F  // "_"
    || b == 0x60  // "`"
    || b == 0x7C  // "|"
    || b == 0x7E  // "~"
    || is_digit(b) || is_alpha(b)
}

/// RFC 9110 §5.6.2:  token = 1*tchar
pub open spec fn is_token(s: Seq<u8>) -> bool {
    s.len() >= 1 && forall|i: int| 0 <= i < s.len() ==> is_tchar(#[trigger] s[i])
}

/// One octet of optional whitespace. RFC 9110 §5.6.3:  OWS = *( SP / HTAB )
pub open spec fn is_ows_byte(b: u8) -> bool {
    b == SP || b == HTAB
}

/// RFC 9110 §5.6.3:  OWS = *( SP / HTAB )
pub open spec fn is_ows(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_ows_byte(#[trigger] s[i])
}

/// RFC 9110 §5.5:  field-vchar = VCHAR / obs-text
pub open spec fn is_field_vchar(b: u8) -> bool {
    is_vchar(b) || is_obs_text(b)
}

/// RFC 9110 §5.5:
///   field-value   = *field-content
///   field-content = field-vchar
///                   [ 1*( SP / HTAB / field-vchar ) field-vchar ]
/// "A field value does not include leading or trailing whitespace."
///
/// Written here as the equivalent direct characterisation (see D-012): every octet is
/// SP, HTAB or field-vchar, and a non-empty value starts and ends with a field-vchar.
pub open spec fn is_field_value(s: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> is_ows_byte(#[trigger] s[i]) || is_field_vchar(s[i])
    &&& s.len() >= 1 ==> is_field_vchar(s[0]) && is_field_vchar(s[s.len() - 1])
}

/// RFC 9112 §3.2:
///   request-target = origin-form / absolute-form / authority-form / asterisk-form
/// "No whitespace is allowed in the request-target."
///
/// M1 treats the target lexically only (D-009): a non-empty run of VCHAR octets. This is a
/// deliberate superset of the four forms; M3 refines it.
pub open spec fn is_request_target(s: Seq<u8>) -> bool {
    s.len() >= 1 && forall|i: int| 0 <= i < s.len() ==> is_vchar(#[trigger] s[i])
}

/// RFC 9112 §2.3:
///   HTTP-version = HTTP-name "/" DIGIT "." DIGIT
///   HTTP-name    = %s"HTTP"
/// The only version accepted and emitted is the eight octets "HTTP/1.1" (D-007).
pub open spec fn http_version_1_1() -> Seq<u8> {
    seq![0x48u8, 0x54u8, 0x54u8, 0x50u8, 0x2Fu8, 0x31u8, 0x2Eu8, 0x31u8]  // H T T P / 1 . 1
}

} // verus!
