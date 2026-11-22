//! The position of the streaming chunked decoder inside the grammar (M2), and what every
//! chunked body that agrees with the octets consumed so far must look like.
//!
//! `ChunkPos` describes where the decoder stands: `p` is the whole chunks consumed so far
//! (`wire_chunks(p, chunks)`), and `phase` / `digits` / `part` say how far into the current
//! chunk (or into the last-chunk line) it is. `pos_consumed` and `pos_data` are the ghost
//! history that corresponds to a position.
//!
//! - `lemma_pos_reading`: every chunked body that agrees with the consumed octets is strictly
//!   longer than them, has the data handed out as a prefix of its content, and its next
//!   octet satisfies `pos_next_ok`. This one lemma gives the NeedMore clauses
//!   (`lemma_pos_no_prefix`, `lemma_pos_committed`) and justifies every Reject
//!   (`lemma_pos_bad_byte`).
//! - `lemma_pos_step_*`: consuming an octet (or a run of data) moves to a new well-formed
//!   position.
//! - the trailer section: lemmas about every M1 tail that agrees with the input.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use super::lines::*;
#[allow(unused_imports)]
use super::head::*;
#[allow(unused_imports)]
use super::numbers::*;
#[allow(unused_imports)]
use super::chunked::*;

verus! {

/// Where the chunked decoder stands relative to the last chunk boundary.
#[derive(Clone, Copy, Debug)]
pub enum Phase {
    /// At a chunk boundary: nothing of the next size line consumed.
    Start,
    /// One or more digits of a chunk-size consumed.
    Size,
    /// The chunk-size and the CR after it consumed.
    SizeCr,
    /// The size line consumed; inside the chunk-data, or just after it.
    Data,
    /// The chunk-data and the CR after it consumed.
    DataLf,
    /// The "0" of the last-chunk consumed.
    Zero,
    /// "0" CR consumed.
    ZeroCr,
    /// The last-chunk line "0" CR LF consumed: at the trailer section.
    Trailer,
}

/// A position of the chunked decoder.
pub ghost struct ChunkPos {
    pub phase: Phase,
    /// The whole chunks consumed so far.
    pub p: Seq<u8>,
    /// Their chunk-data.
    pub chunks: Seq<Seq<u8>>,
    /// The size digits of the current chunk consumed so far.
    pub digits: Seq<u8>,
    /// The data of the current chunk consumed so far.
    pub part: Seq<u8>,
}

/// The octets consumed since the last chunk boundary.
pub open spec fn pos_mid(c: ChunkPos) -> Seq<u8> {
    match c.phase {
        Phase::Start => Seq::<u8>::empty(),
        Phase::Size => c.digits,
        Phase::SizeCr => c.digits + seq![CR],
        Phase::Data => c.digits + crlf() + c.part,
        Phase::DataLf => c.digits + crlf() + c.part + seq![CR],
        Phase::Zero => seq![0x30u8],
        Phase::ZeroCr => seq![0x30u8, CR],
        Phase::Trailer => last_chunk(),
    }
}

/// All octets consumed at this position.
pub open spec fn pos_consumed(c: ChunkPos) -> Seq<u8> {
    c.p + pos_mid(c)
}

/// All content handed out at this position.
pub open spec fn pos_data(c: ChunkPos) -> Seq<u8> {
    concat(c.chunks) + c.part
}

/// Inside a chunk (its size line has at least one digit).
pub open spec fn pos_in_chunk(c: ChunkPos) -> bool {
    c.phase is Size || c.phase is SizeCr || c.phase is Data || c.phase is DataLf
}

/// The size of the current chunk as far as its digits are known.
pub open spec fn pos_need(c: ChunkPos) -> nat {
    if pos_in_chunk(c) {
        hex_value(c.digits)
    } else {
        0
    }
}

/// Well-formed position.
pub open spec fn pos_wf(c: ChunkPos, limits: BodyLimits) -> bool {
    &&& wire_chunks(c.p, c.chunks)
    &&& concat(c.chunks).len() + pos_need(c) <= limits.max_content_length
    &&& c.part.len() <= pos_need(c)
    &&& pos_in_chunk(c) ==> is_chunk_size(c.digits)
    &&& !pos_in_chunk(c) ==> c.digits.len() == 0
    &&& (c.phase is Size || c.phase is SizeCr) ==> c.part.len() == 0
    &&& c.phase is DataLf ==> c.part.len() == pos_need(c)
}

/// What the next octet of any chunked body through this position must satisfy.
pub open spec fn pos_next_ok(c: ChunkPos, limits: BodyLimits, y: u8) -> bool {
    match c.phase {
        Phase::Start => is_hexdig(y) && (y != 0x30 ==> concat(c.chunks).len() + hexdig_value(y)
            <= limits.max_content_length),
        Phase::Size => y == CR || (is_hexdig(y) && concat(c.chunks).len() + 16 * hex_value(c.digits) + hexdig_value(
            y,
        ) <= limits.max_content_length),
        Phase::SizeCr => y == LF,
        Phase::Data => c.part.len() == pos_need(c) ==> y == CR,
        Phase::DataLf => y == LF,
        Phase::Zero => y == CR,
        Phase::ZeroCr => y == LF,
        Phase::Trailer => true,
    }
}

/// The conclusion of the reading lemmas, for a body `b` (content `d`, trailers `t`).
pub open spec fn pos_reading(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>) -> bool {
    let cl = pos_consumed(c).len() as int;
    let dl = pos_data(c).len() as int;
    &&& b.len() > cl
    &&& dl <= d.len()
    &&& d.subrange(0, dl) == pos_data(c)
    &&& pos_next_ok(c, limits, b[cl])
    &&& c.phase is Trailer ==> {
        &&& wire_tail(b.subrange(cl, b.len() as int), t)
        &&& b.len() - cl <= limits.max_trailer_len
        &&& t.len() <= limits.max_trailer_fields
        &&& d == pos_data(c)
    }
}

/// From the last chunk boundary on, a body that agrees with the consumed octets is a
/// `chunked_rest` that agrees with `pos_mid`.
pub proof fn lemma_pos_rest(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        wire_chunked_body(b, d, t, limits),
        comparable(pos_consumed(c), b),
    ensures
        c.p.len() <= b.len(),
        concat(c.chunks).len() <= d.len(),
        d.subrange(0, concat(c.chunks).len() as int) == concat(c.chunks),
        chunked_rest(
            b.subrange(c.p.len() as int, b.len() as int),
            d.subrange(concat(c.chunks).len() as int, d.len() as int),
            t,
            limits,
            concat(c.chunks).len(),
        ),
        comparable(pos_mid(c), b.subrange(c.p.len() as int, b.len() as int)),
{
    let cons = pos_consumed(c);
    let pl = c.p.len() as int;
    assert forall|k: int| 0 <= k < c.p.len() && k < b.len() implies c.p[k] == b[k] by {
        assert(cons[k] == c.p[k]);
    }
    lemma_body_is_rest(b, d, t, limits);
    lemma_chunks_then_rest(c.p, c.chunks, b, d, t, limits, 0);
    let s = b.subrange(pl, b.len() as int);
    let mid = pos_mid(c);
    assert forall|k: int| 0 <= k < mid.len() && k < s.len() implies mid[k] == s[k] by {
        assert(cons[pl + k] == mid[k]);
        assert(cons[pl + k] == b[pl + k]);
    }
}

/// Reading at a chunk boundary or inside a size line.
proof fn lemma_pos_reading_size(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        wire_chunked_body(b, d, t, limits),
        comparable(pos_consumed(c), b),
        c.phase is Start || c.phase is Size,
    ensures
        pos_reading(c, limits, b, d, t),
{
    lemma_pos_rest(c, limits, b, d, t);
    let pl = c.p.len() as int;
    let used = concat(c.chunks).len();
    let s = b.subrange(pl, b.len() as int);
    let d2 = d.subrange(used as int, d.len() as int);
    let k = c.digits.len() as int;
    lemma_rest_first(s, d2, t, limits, used);
    assert(pos_data(c) =~= concat(c.chunks));
    assert(pos_mid(c) =~= c.digits);
    assert(pos_consumed(c).len() == pl + k);
    if k > 0 {
        assert(c.digits[0] == s[0]);
    }
    if s[0] == 0x30 {
        assert(k == 0);
        assert(b[pl] == s[0]);
    } else {
        let (q, n) = lemma_rest_chunk(s, d2, t, limits, used);
        lemma_chunk_hexdigs(s, q, n);
        let size = s.subrange(0, q);
        if q < k {
            assert(c.digits[q] == s[q]);
            assert(is_hexdig(c.digits[q]));
            assert(false);
        }
        assert(b[pl + k] == s[k]);
        if q > k {
            assert(size.subrange(0, k) =~= c.digits) by {
                assert forall|j: int| 0 <= j < k implies size.subrange(0, k)[j] == c.digits[j] by {
                    assert(c.digits[j] == s[j]);
                }
            }
            lemma_hex_take_step(size, k);
            lemma_hex_prefix_le(size, k + 1);
            assert(size[k] == s[k]);
            assert(is_hexdig(s[k]));
            if k == 0 {
                lemma_hex_empty(size.subrange(0, 0));
            }
        }
    }
}

/// Reading after the CR of a size line: inside the chunk.
proof fn lemma_pos_reading_data(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        wire_chunked_body(b, d, t, limits),
        comparable(pos_consumed(c), b),
        c.phase is SizeCr || c.phase is Data || c.phase is DataLf,
    ensures
        pos_reading(c, limits, b, d, t),
{
    lemma_pos_rest(c, limits, b, d, t);
    let pl = c.p.len() as int;
    let used = concat(c.chunks).len();
    let s = b.subrange(pl, b.len() as int);
    let d2 = d.subrange(used as int, d.len() as int);
    let k = c.digits.len() as int;
    let mid = pos_mid(c);
    let m = c.part.len() as int;
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    assert(mid.len() > k);
    assert(mid[k] == CR);
    assert forall|j: int| 0 <= j < k implies mid[j] == c.digits[j] by {}
    lemma_rest_first(s, d2, t, limits, used);
    assert(mid[0] == s[0]);
    let (q, n) = lemma_rest_chunk(s, d2, t, limits, used);
    lemma_chunk_hexdigs(s, q, n);
    if q < k {
        assert(mid[q] == s[q]);
        assert(is_hexdig(c.digits[q]));
        assert(false);
    }
    assert(mid[k] == s[k]);
    assert(q == k);
    assert(s.subrange(0, q) =~= c.digits) by {
        assert forall|j: int| 0 <= j < k implies s.subrange(0, q)[j] == c.digits[j] by {
            assert(mid[j] == s[j]);
        }
    }
    assert(n == hex_value(c.digits));
    let cl = pos_consumed(c).len() as int;
    assert(cl == pl + mid.len());
    assert(b[cl] == s[mid.len() as int]);
    if c.phase is SizeCr {
        assert(mid.len() == k + 1);
        assert(pos_data(c) =~= concat(c.chunks));
    } else {
        assert(mid.len() == k + 2 + m + (if c.phase is DataLf { 1int } else { 0int }));
        assert forall|j: int| 0 <= j < m implies c.part[j] == d2[j] by {
            assert(mid[k + 2 + j] == c.part[j]);
            assert(mid[k + 2 + j] == s[k + 2 + j]);
            assert(d2.subrange(0, n)[j] == d2[j]);
            assert(chunk_data(s, q, n)[j] == s[k + 2 + j]);
        }
        assert(d.subrange(0, used + m) =~= pos_data(c)) by {
            assert forall|j: int| 0 <= j < used + m implies #[trigger] d[j] == pos_data(c)[j] by {
                if j < used {
                    assert(d.subrange(0, used as int)[j] == d[j]);
                } else {
                    assert(d2[j - used] == d[j]);
                }
            }
        }
    }
}

/// Reading inside or after the last-chunk line.
proof fn lemma_pos_reading_zero(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        wire_chunked_body(b, d, t, limits),
        comparable(pos_consumed(c), b),
        c.phase is Zero || c.phase is ZeroCr || c.phase is Trailer,
    ensures
        pos_reading(c, limits, b, d, t),
{
    lemma_pos_rest(c, limits, b, d, t);
    let pl = c.p.len() as int;
    let used = concat(c.chunks).len();
    let s = b.subrange(pl, b.len() as int);
    let d2 = d.subrange(used as int, d.len() as int);
    let mid = pos_mid(c);
    assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30 && last_chunk()[1] == CR && last_chunk()[2] == LF);
    lemma_rest_first(s, d2, t, limits, used);
    assert(mid[0] == s[0]);
    lemma_rest_zero(s, d2, t, limits, used);
    let cl = pos_consumed(c).len() as int;
    assert(cl == pl + mid.len());
    assert(b[cl] == s[mid.len() as int]);
    assert(pos_data(c) =~= concat(c.chunks));
    assert(d =~= concat(c.chunks));
    assert(d.subrange(0, used as int) =~= d);
    if c.phase is Trailer {
        assert(b.subrange(cl, b.len() as int) =~= s.subrange(3, s.len() as int));
    }
}

/// THE reading lemma: what every chunked body that agrees with the consumed octets looks like.
pub proof fn lemma_pos_reading(c: ChunkPos, limits: BodyLimits, b: Seq<u8>, d: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        wire_chunked_body(b, d, t, limits),
        comparable(pos_consumed(c), b),
    ensures
        pos_reading(c, limits, b, d, t),
{
    match c.phase {
        Phase::Start | Phase::Size => lemma_pos_reading_size(c, limits, b, d, t),
        Phase::SizeCr | Phase::Data | Phase::DataLf => lemma_pos_reading_data(c, limits, b, d, t),
        _ => lemma_pos_reading_zero(c, limits, b, d, t),
    }
}

/// The decoder has not run past the end of a body: no prefix of the consumed octets is a
/// complete chunked body.
pub proof fn lemma_pos_no_prefix(c: ChunkPos, limits: BodyLimits)
    requires
        pos_wf(c, limits),
    ensures
        !has_complete_body_prefix(Framing::Chunked, limits, pos_consumed(c)),
{
    let cons = pos_consumed(c);
    if has_complete_body_prefix(Framing::Chunked, limits, cons) {
        let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
            0 <= n <= cons.len() && #[trigger] wire_body(
                Framing::Chunked,
                limits,
                cons.subrange(0, n),
                body,
                trailers,
            );
        let b = cons.subrange(0, n);
        assert forall|k: int| 0 <= k < cons.len() && k < b.len() implies cons[k] == b[k] by {}
        lemma_pos_reading(c, limits, b, body, trailers);
    }
}

/// The data handed out is a prefix of the content of every body through this position.
pub proof fn lemma_pos_committed(c: ChunkPos, limits: BodyLimits)
    requires
        pos_wf(c, limits),
    ensures
        data_is_committed(
            Framing::Chunked,
            limits,
            BodyProgress { consumed: pos_consumed(c), data: pos_data(c) },
        ),
{
    let cons = pos_consumed(c);
    let pd = pos_data(c);
    assert forall|ext: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>| #[trigger]
        wire_body(Framing::Chunked, limits, cons + ext, body, trailers) implies pd.is_prefix_of(body) by {
        let b = cons + ext;
        assert forall|k: int| 0 <= k < cons.len() && k < b.len() implies cons[k] == b[k] by {}
        lemma_pos_reading(c, limits, b, body, trailers);
    }
}

/// An octet that no body can have next: nothing that starts with the consumed octets and
/// that octet has a complete body as a prefix.
pub proof fn lemma_pos_bad_byte(c: ChunkPos, limits: BodyLimits, x: u8, z: Seq<u8>)
    requires
        pos_wf(c, limits),
        !pos_next_ok(c, limits, x),
    ensures
        !has_complete_body_prefix(Framing::Chunked, limits, pos_consumed(c).push(x) + z),
{
    let cons = pos_consumed(c);
    let w = cons.push(x) + z;
    if has_complete_body_prefix(Framing::Chunked, limits, w) {
        let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
            0 <= n <= w.len() && #[trigger] wire_body(Framing::Chunked, limits, w.subrange(0, n), body, trailers);
        let b = w.subrange(0, n);
        assert forall|k: int| 0 <= k < cons.len() && k < b.len() implies cons[k] == b[k] by {
            assert(w[k] == cons[k]);
        }
        lemma_pos_reading(c, limits, b, body, trailers);
        assert(b[cons.len() as int] == w[cons.len() as int]);
        assert(w[cons.len() as int] == x);
    }
}

// ---------------------------------------------------------------------- viability

/// Whole chunks followed by the shortest end "0" CRLF CRLF are a complete chunked body.
pub proof fn lemma_end_witness(p: Seq<u8>, chunks: Seq<Seq<u8>>, limits: BodyLimits)
    requires
        wire_chunks(p, chunks),
        concat(chunks).len() <= limits.max_content_length,
        body_limits_wf(limits),
    ensures
        has_complete_body_prefix(Framing::Chunked, limits, p + last_chunk() + crlf()),
{
    let t = Seq::<Field>::empty();
    let tail = crlf();
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    assert(tail.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(wire_field_lines(tail.subrange(0, tail.len() - 2), t));
    assert(wire_tail(tail, t));
    lemma_body_build(p, chunks, tail, t, limits);
    let w = p + last_chunk() + crlf();
    assert(w.subrange(0, w.len() as int) =~= w);
    assert(wire_body(Framing::Chunked, limits, w.subrange(0, w.len() as int), concat(chunks), t));
}

/// The completion of the current chunk: its data filled up with zero octets.
pub open spec fn pos_fill(c: ChunkPos) -> Seq<u8> {
    Seq::new((pos_need(c) - c.part.len()) as nat, |i: int| 0u8)
}

/// Inside a chunk: finishing it (filler data, CRLF) gives whole chunks.
proof fn lemma_finish_chunk(c: ChunkPos, limits: BodyLimits)
    requires
        pos_wf(c, limits),
        pos_in_chunk(c),
    ensures
        wire_chunks(c.p + c.digits + crlf() + (c.part + pos_fill(c)) + crlf(), c.chunks.push(c.part + pos_fill(c))),
        concat(c.chunks.push(c.part + pos_fill(c))).len() <= limits.max_content_length,
{
    let full = c.part + pos_fill(c);
    assert(full.len() == hex_value(c.digits));
    lemma_chunks_push(c.p, c.chunks, c.digits, full);
    lemma_concat_push(c.chunks, full);
}

/// Every well-formed position can still become a complete chunked body.
pub proof fn lemma_pos_can_complete(c: ChunkPos, limits: BodyLimits)
    requires
        pos_wf(c, limits),
        body_limits_wf(limits),
    ensures
        can_still_complete(Framing::Chunked, limits, pos_consumed(c)),
{
    let cons = pos_consumed(c);
    let end = last_chunk() + crlf();
    assert(crlf() =~= seq![CR, LF]);
    assert(last_chunk() =~= seq![0x30u8, CR, LF]);
    if pos_in_chunk(c) {
        lemma_finish_chunk(c, limits);
        let full = c.part + pos_fill(c);
        let p2 = c.p + c.digits + crlf() + full + crlf();
        let chunks2 = c.chunks.push(full);
        lemma_end_witness(p2, chunks2, limits);
        let w = p2 + last_chunk() + crlf();
        let ext: Seq<u8> = match c.phase {
            Phase::Size => crlf() + full + crlf() + end,
            Phase::SizeCr => seq![LF] + full + crlf() + end,
            Phase::Data => pos_fill(c) + crlf() + end,
            _ => seq![LF] + end,
        };
        if c.phase is DataLf {
            assert(pos_fill(c) =~= Seq::<u8>::empty());
        }
        assert(cons + ext =~= w);
        assert(has_complete_body_prefix(Framing::Chunked, limits, cons + ext));
    } else {
        lemma_end_witness(c.p, c.chunks, limits);
        let w = c.p + last_chunk() + crlf();
        let ext: Seq<u8> = match c.phase {
            Phase::Start => end,
            Phase::Zero => seq![CR, LF] + crlf(),
            Phase::ZeroCr => seq![LF] + crlf(),
            _ => crlf(),
        };
        assert(cons + ext =~= w);
        assert(has_complete_body_prefix(Framing::Chunked, limits, cons + ext));
    }
}

// ---------------------------------------------------------------------- transitions

/// Consuming one more size digit.
pub open spec fn pos_after_digit(c: ChunkPos, y: u8) -> ChunkPos {
    ChunkPos { phase: Phase::Size, p: c.p, chunks: c.chunks, digits: c.digits.push(y), part: c.part }
}

pub proof fn lemma_pos_step_digit(c: ChunkPos, limits: BodyLimits, y: u8)
    requires
        pos_wf(c, limits),
        c.phase is Start || c.phase is Size,
        is_hexdig(y),
        c.phase is Start ==> y != 0x30,
        concat(c.chunks).len() + 16 * pos_need(c) + hexdig_value(y) <= limits.max_content_length,
    ensures
        pos_wf(pos_after_digit(c, y), limits),
        pos_consumed(pos_after_digit(c, y)) == pos_consumed(c).push(y),
        pos_data(pos_after_digit(c, y)) == pos_data(c),
        hex_value(pos_after_digit(c, y).digits) == 16 * pos_need(c) + hexdig_value(y),
{
    let c2 = pos_after_digit(c, y);
    lemma_hex_push(c.digits, y);
    if c.phase is Start {
        lemma_hex_empty(c.digits);
    }
    assert(c2.digits[0] == if c.digits.len() == 0 { y } else { c.digits[0] });
    assert forall|i: int| 0 <= i < c2.digits.len() implies is_hexdig(#[trigger] c2.digits[i]) by {
        if i < c.digits.len() {
            assert(is_hexdig(c.digits[i]));
        }
    }
    assert(pos_consumed(c2) =~= pos_consumed(c).push(y));
}

/// The position after one of the fixed framing octets.
pub open spec fn pos_after_fixed(c: ChunkPos) -> ChunkPos {
    let ph = match c.phase {
        Phase::Start => Phase::Zero,
        Phase::Size => Phase::SizeCr,
        Phase::SizeCr => Phase::Data,
        Phase::Data => Phase::DataLf,
        Phase::Zero => Phase::ZeroCr,
        _ => Phase::Trailer,
    };
    ChunkPos { phase: ph, p: c.p, chunks: c.chunks, digits: c.digits, part: c.part }
}

/// Consuming a fixed framing octet: "0" at a boundary, CR after the size, LF after that,
/// CR after the data, CR and LF of the last-chunk line.
pub proof fn lemma_pos_step_fixed(c: ChunkPos, limits: BodyLimits, y: u8)
    requires
        pos_wf(c, limits),
        match c.phase {
            Phase::Start => y == 0x30,
            Phase::Size => y == CR,
            Phase::SizeCr => y == LF,
            Phase::Data => y == CR && c.part.len() == pos_need(c),
            Phase::Zero => y == CR,
            Phase::ZeroCr => y == LF,
            _ => false,
        },
    ensures
        pos_wf(pos_after_fixed(c), limits),
        pos_consumed(pos_after_fixed(c)) == pos_consumed(c).push(y),
        pos_data(pos_after_fixed(c)) == pos_data(c),
        pos_need(pos_after_fixed(c)) == pos_need(c),
{
    let c2 = pos_after_fixed(c);
    assert(crlf() =~= seq![CR, LF]);
    assert(last_chunk() =~= seq![0x30u8, CR, LF]);
    assert(pos_mid(c2) =~= pos_mid(c).push(y));
    assert(pos_consumed(c2) =~= pos_consumed(c).push(y));
}

/// The position after the LF that ends a chunk: a new chunk boundary.
pub open spec fn pos_after_chunk(c: ChunkPos) -> ChunkPos {
    ChunkPos {
        phase: Phase::Start,
        p: c.p + c.digits + crlf() + c.part + crlf(),
        chunks: c.chunks.push(c.part),
        digits: Seq::<u8>::empty(),
        part: Seq::<u8>::empty(),
    }
}

pub proof fn lemma_pos_step_chunk_end(c: ChunkPos, limits: BodyLimits)
    requires
        pos_wf(c, limits),
        c.phase is DataLf,
    ensures
        pos_wf(pos_after_chunk(c), limits),
        pos_consumed(pos_after_chunk(c)) == pos_consumed(c).push(LF),
        pos_data(pos_after_chunk(c)) == pos_data(c),
{
    let c2 = pos_after_chunk(c);
    lemma_chunks_push(c.p, c.chunks, c.digits, c.part);
    lemma_concat_push(c.chunks, c.part);
    assert(crlf() =~= seq![CR, LF]);
    assert(pos_consumed(c2) =~= pos_consumed(c).push(LF));
    assert(pos_data(c2) =~= pos_data(c));
}

/// The position after consuming a run of chunk-data.
pub open spec fn pos_after_data(c: ChunkPos, run: Seq<u8>) -> ChunkPos {
    ChunkPos { phase: c.phase, p: c.p, chunks: c.chunks, digits: c.digits, part: c.part + run }
}

pub proof fn lemma_pos_step_data(c: ChunkPos, limits: BodyLimits, run: Seq<u8>)
    requires
        pos_wf(c, limits),
        c.phase is Data,
        c.part.len() + run.len() <= pos_need(c),
    ensures
        pos_wf(pos_after_data(c, run), limits),
        pos_consumed(pos_after_data(c, run)) == pos_consumed(c) + run,
        pos_data(pos_after_data(c, run)) == pos_data(c) + run,
{
    let c2 = pos_after_data(c, run);
    assert(pos_consumed(c2) =~= pos_consumed(c) + run);
    assert(pos_data(c2) =~= pos_data(c) + run);
}

/// The position of a fresh decoder.
pub open spec fn pos_start() -> ChunkPos {
    ChunkPos {
        phase: Phase::Start,
        p: Seq::<u8>::empty(),
        chunks: Seq::<Seq<u8>>::empty(),
        digits: Seq::<u8>::empty(),
        part: Seq::<u8>::empty(),
    }
}

pub proof fn lemma_pos_start(limits: BodyLimits)
    ensures
        pos_wf(pos_start(), limits),
        pos_consumed(pos_start()) == Seq::<u8>::empty(),
        pos_data(pos_start()) == Seq::<u8>::empty(),
{
    assert(concat(pos_start().chunks) =~= Seq::<u8>::empty());
    assert(pos_consumed(pos_start()) =~= Seq::<u8>::empty());
    assert(pos_data(pos_start()) =~= Seq::<u8>::empty());
}

// ---------------------------------------------------------------------- trailer section

/// `tl` is an M1 tail (`*( field-line CRLF ) CRLF`) for the fields `t` that agrees with
/// `input` (it is a prefix of `input`, or `input` is a prefix of it). Used as the trigger
/// of the quantified facts below, so that they do not feed themselves.
pub open spec fn tail_cand(tl: Seq<u8>, t: Seq<Field>, input: Seq<u8>) -> bool {
    wire_tail(tl, t) && comparable(tl, input)
}

/// Loop invariant of the trailer scan, completeness side: every tail that agrees with
/// `input` has `input[0..pos)` as its first `k` field lines.
pub open spec fn tail_inv(input: Seq<u8>, pos: int, k: int) -> bool {
    forall|tl: Seq<u8>, t: Seq<Field>|
        #[trigger] tail_cand(tl, t, input) ==> tl.len() >= pos && k <= t.len() && wire_tail(
            tl.subrange(pos, tl.len() as int),
            t.skip(k),
        )
}

/// Every tail that agrees with `input` has at least `m` octets.
pub open spec fn tail_min(input: Seq<u8>, m: int) -> bool {
    forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) ==> tl.len() >= m
}

/// Every tail that agrees with `input` has more than `k` fields, and `line` is its field line `k`.
pub open spec fn tail_field(input: Seq<u8>, line: Seq<u8>, k: int) -> bool {
    forall|tl: Seq<u8>, t: Seq<Field>|
        #[trigger] tail_cand(tl, t, input) ==> k < t.len() && wire_field_line(line, t[k])
}

/// No tail that agrees with `input` is within the trailer limits.
pub open spec fn no_tail(input: Seq<u8>, limits: BodyLimits) -> bool {
    forall|tl: Seq<u8>, t: Seq<Field>|
        #[trigger] tail_cand(tl, t, input) ==> tl.len() > limits.max_trailer_len || t.len()
            > limits.max_trailer_fields
}

pub proof fn lemma_tail_inv_init(input: Seq<u8>)
    ensures
        tail_inv(input, 0, 0),
{
    assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies tl.len()
        >= 0 && 0 <= t.len() && wire_tail(tl.subrange(0, tl.len() as int), t.skip(0)) by {
        assert(tl.subrange(0, tl.len() as int) =~= tl);
        assert(t.skip(0) =~= t);
    }
}

/// No CR in `input[pos..n)`: every tail is longer than `n`.
pub proof fn lemma_tail_no_cr(input: Seq<u8>, pos: int, k: int, n: int)
    requires
        tail_inv(input, pos, k),
        0 <= pos <= n <= input.len(),
        forall|j: int| pos <= j < n ==> #[trigger] input[j] != CR,
    ensures
        tail_min(input, n + 1),
{
    assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies tl.len()
        >= n + 1 by {
        let rest = tl.subrange(pos, tl.len() as int);
        assert(wire_tail(rest, t.skip(k)));
        if tl.len() <= n {
            let a = tl.len() - 2;
            assert(rest[rest.len() - 2] == tl[a]);
            assert(tl[a] == input[a]);
            assert(false);
        }
    }
}

/// The first CR of `input[pos..)` is at `q`: the line `input[pos..q)` is the next field
/// line of every tail (or, if empty, the end of every tail), and LF must follow.
pub proof fn lemma_tail_cr(input: Seq<u8>, limits: BodyLimits, pos: int, k: int, q: int)
    requires
        tail_inv(input, pos, k),
        0 <= k,
        0 <= pos <= q < input.len(),
        input[q] == CR,
        forall|j: int| pos <= j < q ==> #[trigger] input[j] != CR,
    ensures
        tail_min(input, q + 2),
        q + 1 < input.len() && input[q + 1] != LF ==> no_tail(input, limits),
        q > pos ==> tail_field(input, input.subrange(pos, q), k) && tail_inv(input, q + 2, k + 1),
{
    assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies {
        &&& tl.len() >= q + 2
        &&& tl[q + 1] == LF
        &&& q > pos ==> {
            &&& k < t.len()
            &&& wire_field_line(input.subrange(pos, q), t[k])
            &&& wire_tail(tl.subrange(q + 2, tl.len() as int), t.skip(k + 1))
        }
    } by {
        let rest = tl.subrange(pos, tl.len() as int);
        let fs = t.skip(k);
        assert(wire_tail(rest, fs));
        if tl.len() <= q {
            let a = tl.len() - 2;
            assert(rest[rest.len() - 2] == tl[a]);
            assert(tl[a] == input[a]);
            assert(false);
        }
        assert(tl[q] == input[q]);
        assert(rest[q - pos] == tl[q]);
        assert forall|j: int| 0 <= j < q - pos implies #[trigger] rest[j] != CR by {
            assert(rest[j] == tl[pos + j]);
            assert(tl[pos + j] == input[pos + j]);
        }
        lemma_tail_step(rest, fs, q - pos);
        if q == pos {
            assert(rest[1] == tl[q + 1]);
        } else {
            assert(rest[q - pos + 1] == tl[q + 1]);
            assert(k < t.len());
            assert(fs[0] == t[k]);
            assert(rest.subrange(0, q - pos) =~= input.subrange(pos, q)) by {
                assert forall|j: int| 0 <= j < q - pos implies rest.subrange(0, q - pos)[j] == input.subrange(
                    pos,
                    q,
                )[j] by {
                    assert(rest[j] == tl[pos + j]);
                    assert(tl[pos + j] == input[pos + j]);
                }
            }
            assert(rest.subrange(q - pos + 2, rest.len() as int) =~= tl.subrange(q + 2, tl.len() as int));
            assert(fs.drop_first() =~= t.skip(k + 1));
        }
    }
    assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies tl.len()
        >= q + 2 by {}
    if q + 1 < input.len() && input[q + 1] != LF {
        assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies tl.len()
            > limits.max_trailer_len || t.len() > limits.max_trailer_fields by {
            assert(tl[q + 1] == input[q + 1]);
        }
    }
    if q > pos {
        assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies k
            < t.len() && wire_field_line(input.subrange(pos, q), t[k]) by {}
        assert forall|tl: Seq<u8>, t: Seq<Field>| #[trigger] tail_cand(tl, t, input) implies tl.len()
            >= q + 2 && k + 1 <= t.len() && wire_tail(tl.subrange(q + 2, tl.len() as int), t.skip(k + 1)) by {}
    }
}

/// Every tail is longer than the trailer limit.
pub proof fn lemma_no_tail_min(input: Seq<u8>, limits: BodyLimits, m: int)
    requires
        tail_min(input, m),
        m > limits.max_trailer_len,
    ensures
        no_tail(input, limits),
{
}

/// The next line of every tail is not a field line, or would be one field too many.
pub proof fn lemma_no_tail_field(input: Seq<u8>, limits: BodyLimits, line: Seq<u8>, k: int)
    requires
        tail_field(input, line, k),
        (forall|f: Field| !wire_field_line(line, f)) || k >= limits.max_trailer_fields,
    ensures
        no_tail(input, limits),
{
}

/// At the trailer section with no acceptable tail ahead: reject.
pub proof fn lemma_trailer_reject(c: ChunkPos, limits: BodyLimits, input: Seq<u8>)
    requires
        pos_wf(c, limits),
        c.phase is Trailer,
        no_tail(input, limits),
    ensures
        forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(
            Framing::Chunked,
            limits,
            pos_consumed(c) + input + ext,
        ),
{
    let cons = pos_consumed(c);
    let cl = cons.len() as int;
    assert forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, limits, cons + input + ext) by {
        let w = cons + input + ext;
        if has_complete_body_prefix(Framing::Chunked, limits, w) {
            let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
                0 <= n <= w.len() && #[trigger] wire_body(Framing::Chunked, limits, w.subrange(0, n), body, trailers);
            let b = w.subrange(0, n);
            assert forall|j: int| 0 <= j < cons.len() && j < b.len() implies cons[j] == b[j] by {
                assert(w[j] == cons[j]);
            }
            lemma_pos_reading(c, limits, b, body, trailers);
            let tl = b.subrange(cl, b.len() as int);
            assert forall|j: int| 0 <= j < tl.len() && j < input.len() implies tl[j] == input[j] by {
                assert(tl[j] == w[cl + j]);
            }
            assert(tail_cand(tl, trailers, input));
        }
    }
}

/// At the trailer section with every tail longer than the input: nothing complete yet.
pub proof fn lemma_trailer_wait(c: ChunkPos, limits: BodyLimits, input: Seq<u8>)
    requires
        pos_wf(c, limits),
        c.phase is Trailer,
        tail_min(input, input.len() as int + 1),
    ensures
        !has_complete_body_prefix(Framing::Chunked, limits, pos_consumed(c) + input),
{
    let cons = pos_consumed(c);
    let cl = cons.len() as int;
    let w = cons + input;
    if has_complete_body_prefix(Framing::Chunked, limits, w) {
        let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
            0 <= n <= w.len() && #[trigger] wire_body(Framing::Chunked, limits, w.subrange(0, n), body, trailers);
        let b = w.subrange(0, n);
        assert forall|j: int| 0 <= j < cons.len() && j < b.len() implies cons[j] == b[j] by {
            assert(w[j] == cons[j]);
        }
        lemma_pos_reading(c, limits, b, body, trailers);
        let tl = b.subrange(cl, b.len() as int);
        assert forall|j: int| 0 <= j < tl.len() && j < input.len() implies tl[j] == input[j] by {
            assert(tl[j] == w[cl + j]);
        }
        assert(tail_cand(tl, trailers, input));
    }
}

/// At the trailer section with a complete tail within the limits: the body is complete.
pub proof fn lemma_trailer_done(c: ChunkPos, limits: BodyLimits, tail: Seq<u8>, t: Seq<Field>)
    requires
        pos_wf(c, limits),
        c.phase is Trailer,
        wire_tail(tail, t),
        tail.len() <= limits.max_trailer_len,
        t.len() <= limits.max_trailer_fields,
    ensures
        wire_chunked_body(pos_consumed(c) + tail, pos_data(c), t, limits),
{
    lemma_body_build(c.p, c.chunks, tail, t, limits);
    assert(pos_data(c) =~= concat(c.chunks));
}

} // verus!
