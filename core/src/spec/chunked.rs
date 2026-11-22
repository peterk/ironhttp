//! The chunked transfer coding (RFC 9112 §7.1) as a relation between octets and the
//! decoded content plus trailer fields, and the canonical chunk serializer.
//!
//!   chunked-body   = *chunk
//!                    last-chunk
//!                    trailer-section
//!                    CRLF
//!   chunk          = chunk-size [ chunk-ext ] CRLF
//!                    chunk-data CRLF
//!   chunk-size     = 1*HEXDIG
//!   last-chunk     = 1*("0") [ chunk-ext ] CRLF
//!   chunk-data     = 1*OCTET ; a sequence of chunk-size octets
//!   trailer-section = *( field-line CRLF )          (RFC 9112 §7.1.2)
//!
//! Stricter than the ABNF: no chunk-ext at all (D-028), no leading zeros in a chunk-size and
//! the last-chunk is the single octet "0" (D-030).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::body_limits::*;

verus! {

/// RFC 5234 B.1:  HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
/// ABNF strings are case-insensitive (RFC 5234 §2.3), so "a".."f" are included;
/// RFC 9110 §2.1: "HEXDIG (hexadecimal 0-9/A-F/a-f)".
pub open spec fn is_hexdig(b: u8) -> bool {
    is_digit(b) || (0x41 <= b <= 0x46) || (0x61 <= b <= 0x66)
}

/// Value of a hex digit octet: "0".."9" are 0..9, "A".."F" and "a".."f" are 10..15;
/// 0 for any other octet.
pub open spec fn hexdig_value(b: u8) -> nat {
    if is_digit(b) {
        (b - 0x30) as nat
    } else if 0x41 <= b <= 0x46 {
        (b - 0x41 + 10) as nat
    } else if 0x61 <= b <= 0x66 {
        (b - 0x61 + 10) as nat
    } else {
        0
    }
}

/// The number a string of hex digits denotes, most significant digit first.
/// RFC 9112 §7.1: "The chunk-size field is a string of hex digits indicating the size of
/// the chunk-data in octets."
pub open spec fn hex_value(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        16 * hex_value(s.drop_last()) + hexdig_value(s.last())
    }
}

/// Every octet of `s` is a HEXDIG.
pub open spec fn all_hexdig(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_hexdig(#[trigger] s[i])
}

/// RFC 9112 §7.1:  chunk-size = 1*HEXDIG   -- of a chunk that is not the last-chunk.
/// Stricter than the ABNF (D-030): the first digit is not "0". So the size is at least 1
/// (as chunk-data = 1*OCTET requires) and has exactly one spelling up to letter case.
pub open spec fn is_chunk_size(s: Seq<u8>) -> bool {
    s.len() >= 1 && all_hexdig(s) && s[0] != 0x30
}

/// RFC 9112 §7.1:  *chunk
///   chunk      = chunk-size CRLF chunk-data CRLF        (no chunk-ext, D-028)
///   chunk-data = 1*OCTET ; a sequence of chunk-size octets
/// `bytes` is exactly one chunk per element of `chunks`, in order; `chunks[i]` is the
/// chunk-data of the i-th chunk.
pub open spec fn wire_chunks(bytes: Seq<u8>, chunks: Seq<Seq<u8>>) -> bool
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        bytes.len() == 0
    } else {
        exists|size: Seq<u8>, rest: Seq<u8>|
            bytes == #[trigger] (size + crlf() + chunks[0] + crlf() + rest)
                && is_chunk_size(size)
                && hex_value(size) == chunks[0].len()
                && wire_chunks(rest, chunks.drop_first())
    }
}

/// All the pieces one after the other.
pub open spec fn concat(pieces: Seq<Seq<u8>>) -> Seq<u8>
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::<u8>::empty()
    } else {
        pieces[0] + concat(pieces.drop_first())
    }
}

/// RFC 9112 §7.1:  last-chunk = 1*("0") [ chunk-ext ] CRLF
/// Stricter than the ABNF (D-028, D-030): exactly the three octets "0" CR LF.
pub open spec fn last_chunk() -> Seq<u8> {
    seq![0x30u8, CR, LF]
}

/// RFC 9112 §7.1:  chunked-body = *chunk last-chunk trailer-section CRLF
/// RFC 9112 §7.1.2:  trailer-section = *( field-line CRLF )
/// `bytes` is a chunked body whose content (all chunk-data, in order) is `data` and whose
/// trailer fields are `trailers`, and it is within `limits`.
/// `cb` is the "*chunk" part, `tb` the trailer-section. Trailer field lines follow exactly
/// the M1 grammar of header field lines (D-031).
pub open spec fn wire_chunked_body(bytes: Seq<u8>, data: Seq<u8>, trailers: Seq<Field>, limits: BodyLimits) -> bool {
    exists|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        bytes == cb + last_chunk() + tb + crlf()
            && #[trigger] wire_chunks(cb, chunks)
            && #[trigger] wire_field_lines(tb, trailers)
            && data == concat(chunks)
            && data.len() <= limits.max_content_length
            && tb.len() + 2 <= limits.max_trailer_len
            && trailers.len() <= limits.max_trailer_fields
}

/// The lower-case hex digit octet for d < 16: "0".."9", "a".."f".
pub open spec fn hexdig_of(d: nat) -> u8 {
    if d < 10 {
        (0x30 + d) as u8
    } else {
        (0x61 + d - 10) as u8
    }
}

/// Canonical spelling of a number in hex: lower case, no leading zeros ("0" for zero).
pub open spec fn hex_digits(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 16 {
        seq![hexdig_of(n)]
    } else {
        hex_digits(n / 16) + seq![hexdig_of(n % 16)]
    }
}

/// Canonical spelling of one chunk carrying `data` (D-032):
///   chunk-size (lower-case hex, no leading zeros) CRLF chunk-data CRLF
/// An empty piece is spelled as nothing at all: a chunk of size zero would be the
/// last-chunk and end the body.
pub open spec fn serialize_chunk(data: Seq<u8>) -> Seq<u8> {
    if data.len() == 0 {
        Seq::<u8>::empty()
    } else {
        hex_digits(data.len()) + crlf() + data + crlf()
    }
}

/// Canonical spelling of content sent as several chunks, one chunk per non-empty piece.
pub open spec fn serialize_chunks(pieces: Seq<Seq<u8>>) -> Seq<u8>
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::<u8>::empty()
    } else {
        serialize_chunk(pieces[0]) + serialize_chunks(pieces.drop_first())
    }
}

/// Canonical spelling of the end of a chunked body:
///   "0" CRLF *( field-name ":" SP field-value CRLF ) CRLF
/// Only meaningful when every trailer is a `valid_field` (as for `serialize_request_head`).
pub open spec fn serialize_last_chunk(trailers: Seq<Field>) -> Seq<u8> {
    last_chunk() + serialize_fields(trailers) + crlf()
}

} // verus!
