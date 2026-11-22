//! The wire grammar, as a relation between octets and the abstract request head, and the
//! canonical serializer.
//!
//! `wire_x(bytes, m)` reads: "`bytes` is a valid wire spelling of `m`".
//! `+` on `Seq<u8>` is concatenation.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;

verus! {

/// RFC 9112 §3:  request-line = method SP request-target SP HTTP-version
/// RFC 9112 §3.1:  method = token
pub open spec fn wire_request_line(line: Seq<u8>, m: RequestHead) -> bool {
    &&& is_token(m.method)
    &&& is_request_target(m.target)
    &&& line == m.method + seq![SP] + m.target + seq![SP] + http_version_1_1()
}

/// RFC 9112 §5:  field-line = field-name ":" OWS field-value OWS
/// RFC 9110 §5.1:  field-name = token
/// `ows1` and `ows2` are the optional whitespace before and after the value; they are not
/// part of the field (RFC 9112 §5.1).
pub open spec fn wire_field_line(line: Seq<u8>, f: Field) -> bool {
    &&& is_token(f.name)
    &&& is_field_value(f.value)
    &&& exists|ows1: Seq<u8>, ows2: Seq<u8>|
        #[trigger] is_ows(ows1) && #[trigger] is_ows(ows2)
            && line == f.name + seq![COLON] + ows1 + f.value + ows2
}

/// RFC 9112 §2.1:  *( field-line CRLF )
/// `bytes` is exactly one "field-line CRLF" per element of `fields`, in order.
pub open spec fn wire_field_lines(bytes: Seq<u8>, fields: Seq<Field>) -> bool
    decreases fields.len(),
{
    if fields.len() == 0 {
        bytes.len() == 0
    } else {
        exists|line: Seq<u8>, rest: Seq<u8>|
            bytes == #[trigger] (line + crlf() + rest)
                && wire_field_line(line, fields[0])
                && wire_field_lines(rest, fields.drop_first())
    }
}

/// RFC 9112 §2.1, without the message body:
///   HTTP-message = start-line CRLF
///                  *( field-line CRLF )
///                  CRLF
///   start-line   = request-line / status-line
pub open spec fn wire_request_head(bytes: Seq<u8>, m: RequestHead) -> bool {
    exists|request_line: Seq<u8>, field_lines: Seq<u8>|
        bytes == request_line + crlf() + field_lines + crlf()
            && #[trigger] wire_request_line(request_line, m)
            && #[trigger] wire_field_lines(field_lines, m.fields)
}

/// Canonical spelling of one field line plus its CRLF:  field-name ":" SP field-value CRLF
/// RFC 9112 §5.1: "a single SP preceding the field line value is preferred". (D-014)
pub open spec fn serialize_field(f: Field) -> Seq<u8> {
    f.name + seq![COLON, SP] + f.value + crlf()
}

/// Canonical spelling of  *( field-line CRLF )
pub open spec fn serialize_fields(fields: Seq<Field>) -> Seq<u8>
    decreases fields.len(),
{
    if fields.len() == 0 {
        Seq::<u8>::empty()
    } else {
        serialize_field(fields[0]) + serialize_fields(fields.drop_first())
    }
}

/// The one canonical wire spelling of a request head (the form the proxy emits):
///   method SP request-target SP "HTTP/1.1" CRLF *( field-name ":" SP field-value CRLF ) CRLF
pub open spec fn serialize_request_head(m: RequestHead) -> Seq<u8> {
    m.method + seq![SP] + m.target + seq![SP] + http_version_1_1() + crlf()
        + serialize_fields(m.fields) + crlf()
}

} // verus!
