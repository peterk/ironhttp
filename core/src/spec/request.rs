//! A whole request on the wire: head followed by the body that the head's framing calls for.
//! RFC 9112 §2.1:
//!   HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]
//! RFC 9112 §6:  message-body = *OCTET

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

verus! {

/// A whole request: its head, its content (the body with any transfer coding removed) and
/// its trailer fields (always empty unless the body was chunked).
pub ghost struct Request {
    pub head: RequestHead,
    pub body: Seq<u8>,
    pub trailers: Seq<Field>,
}

/// `bytes` is the message body of a request with framing `framing`, carrying content
/// `body` and trailer fields `trailers`. RFC 9112 §6.3:
///   NoBody            rule 7: "the message body length is zero"
///   ContentLength(n)  rule 6: "its decimal value defines the expected message body
///                     length in octets"; the content is the body itself
///   Chunked           rule 4: "reading and decoding the chunked data until the transfer
///                     coding indicates the data is complete"
///   Invalid           no octet string is a body
pub open spec fn wire_body(framing: Framing, limits: BodyLimits, bytes: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>) -> bool {
    match framing {
        Framing::NoBody => bytes.len() == 0 && body.len() == 0 && trailers.len() == 0,
        Framing::ContentLength(n) => bytes.len() == n && body == bytes && trailers.len() == 0,
        Framing::Chunked => wire_chunked_body(bytes, body, trailers, limits),
        Framing::Invalid => false,
    }
}

/// `bytes` is an accepted request `r`: an accepted head (M1 `accepts`: grammatical and
/// within the head limits) directly followed by the body that the framing of that head
/// calls for. Nothing before, between or after.
pub open spec fn wire_request(bytes: Seq<u8>, r: Request, head_limits: Limits, limits: BodyLimits) -> bool {
    exists|hb: Seq<u8>, bb: Seq<u8>|
        bytes == hb + bb
            && #[trigger] accepts(hb, r.head, head_limits)
            && #[trigger] wire_body(request_framing(r.head, limits), limits, bb, r.body, r.trailers)
}

/// Canonical spelling of a body (the form the proxy emits), given its content cut into
/// `pieces` in any way: for ContentLength the content verbatim; for Chunked one canonical
/// chunk per non-empty piece, then the canonical last-chunk and trailers. Only meaningful
/// when the pieces and trailers fit the framing (see `thm_serialize_body_correct`).
/// How the head is rewritten to announce this framing is M3.
pub open spec fn serialize_body(framing: Framing, pieces: Seq<Seq<u8>>, trailers: Seq<Field>) -> Seq<u8> {
    match framing {
        Framing::ContentLength(n) => concat(pieces),
        Framing::Chunked => serialize_chunks(pieces) + serialize_last_chunk(trailers),
        _ => Seq::<u8>::empty(),
    }
}

} // verus!
