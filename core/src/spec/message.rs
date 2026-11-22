//! The abstract request head: what a request head *means*, independent of how it was
//! spelled on the wire.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;

verus! {

/// One field line. RFC 9112 §5:  field-line = field-name ":" OWS field-value OWS
/// `name` holds the octets exactly as received (no case folding in M1, D-011).
/// `value` is the field line value without the surrounding OWS (RFC 9112 §5.1).
pub ghost struct Field {
    pub name: Seq<u8>,
    pub value: Seq<u8>,
}

/// A request head. RFC 9112 §2.1 and §3:
///   HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]
///   request-line = method SP request-target SP HTTP-version
/// `fields` keeps every field line, in the order received, duplicates included.
/// There is no version component: the only accepted version is HTTP/1.1 (D-007).
pub ghost struct RequestHead {
    pub method: Seq<u8>,
    pub target: Seq<u8>,
    pub fields: Seq<Field>,
}

/// RFC 9110 §5.1:  field-name = token
/// RFC 9110 §5.5:  field-value = *field-content
pub open spec fn valid_field(f: Field) -> bool {
    is_token(f.name) && is_field_value(f.value)
}

/// Well-formedness of an abstract request head.
/// RFC 9112 §3.1:  method = token
/// RFC 9112 §3.2:  request-target (lexical over-approximation, D-009)
pub open spec fn valid_request_head(m: RequestHead) -> bool {
    &&& is_token(m.method)
    &&& is_request_target(m.target)
    &&& forall|i: int| 0 <= i < m.fields.len() ==> valid_field(#[trigger] m.fields[i])
}

} // verus!
