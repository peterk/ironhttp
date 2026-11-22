//! The chunked transfer coding read from the front (M2).
//!
//! The relation `wire_chunked_body` hides all positions behind existentials. This file
//! turns it into a step-by-step reading:
//!
//! - `chunked_rest(s, d, t, limits, used)`: `s` is the rest of a chunked body from a chunk
//!   boundary on (`*chunk last-chunk trailer-section CRLF`), carrying content `d` and
//!   trailers `t`, when `used` octets of content came before. With `used == 0` it is
//!   `wire_chunked_body` itself.
//! - such a rest starts with "0" exactly when it is the end (`chunked_end_at`), and
//!   otherwise starts with one chunk whose size line ends at the first CR (`chunk_at`)
//!   followed by another rest.
//! - `lemma_chunks_then_rest`: whole chunks already read are a prefix of every body that
//!   agrees with them, and what follows is again a rest.
//! - `lemma_rest_unique`: a rest has one reading and no rest is a proper prefix of another.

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
use crate::spec::chunked::*;
#[allow(unused_imports)]
use super::lines::*;
#[allow(unused_imports)]
use super::head::*;
#[allow(unused_imports)]
use super::numbers::*;

verus! {

/// `a` and `b` agree on every position they both have (one is a prefix of the other).
pub open spec fn comparable(a: Seq<u8>, b: Seq<u8>) -> bool {
    forall|k: int| #![trigger a[k]] #![trigger b[k]] 0 <= k < a.len() && k < b.len() ==> a[k] == b[k]
}

/// One chunk followed by `rest`:  chunk-size CRLF chunk-data CRLF rest
/// Opaque: proofs see its octets through `lemma_chunk_index` only, so that the
/// concatenation chain does not feed vstd's sequence quantifiers (stability).
#[verifier::opaque]
pub open spec fn chunk_cat(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>) -> Seq<u8> {
    size + crlf() + data + crlf() + rest
}

/// Octets of `chunk_cat`, by position.
pub proof fn lemma_chunk_index(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>)
    ensures
        chunk_cat(size, data, rest).len() == size.len() + data.len() + 4 + rest.len(),
        forall|k: int|
            0 <= k < size.len() + data.len() + 4 + rest.len() ==> #[trigger] chunk_cat(size, data, rest)[k] == (if k
                < size.len() {
                size[k]
            } else if k == size.len() {
                CR
            } else if k == size.len() + 1 {
                LF
            } else if k < size.len() + 2 + data.len() {
                data[k - size.len() - 2]
            } else if k == size.len() + 2 + data.len() {
                CR
            } else if k == size.len() + 3 + data.len() {
                LF
            } else {
                rest[k - size.len() - 4 - data.len()]
            }),
{
    reveal(chunk_cat);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
}

/// `chunk_cat` is the concatenation that `wire_chunks` and `starts_with_chunk` use.
pub proof fn lemma_chunk_cat_def(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>)
    ensures
        chunk_cat(size, data, rest) == size + crlf() + data + crlf() + rest,
{
    reveal(chunk_cat);
}

/// The end of a body after the chunks `cb`:  cb last-chunk tb CRLF.  Opaque like `chunk_cat`.
#[verifier::opaque]
pub open spec fn end_cat(cb: Seq<u8>, tb: Seq<u8>) -> Seq<u8> {
    cb + last_chunk() + tb + crlf()
}

pub proof fn lemma_end_cat_def(cb: Seq<u8>, tb: Seq<u8>)
    ensures
        end_cat(cb, tb) == cb + last_chunk() + tb + crlf(),
{
    reveal(end_cat);
}

/// Length and first octet of `end_cat`.
pub proof fn lemma_end_cat_first(cb: Seq<u8>, tb: Seq<u8>)
    ensures
        end_cat(cb, tb).len() == cb.len() + tb.len() + 5,
        end_cat(cb, tb)[0] == if cb.len() > 0 { cb[0] } else { 0x30u8 },
{
    reveal(end_cat);
    assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30);
    assert(crlf().len() == 2);
}

/// Octets of `end_cat` with no chunks in front, by position.
pub proof fn lemma_end_cat_empty(cb: Seq<u8>, tb: Seq<u8>)
    requires
        cb.len() == 0,
    ensures
        end_cat(cb, tb).len() == tb.len() + 5,
        end_cat(cb, tb)[0] == 0x30,
        end_cat(cb, tb)[1] == CR,
        end_cat(cb, tb)[2] == LF,
        forall|k: int| 0 <= k < tb.len() ==> #[trigger] end_cat(cb, tb)[3 + k] == tb[k],
        end_cat(cb, tb)[tb.len() as int + 3] == CR,
        end_cat(cb, tb)[tb.len() as int + 4] == LF,
{
    reveal(end_cat);
    assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30 && last_chunk()[1] == CR && last_chunk()[2] == LF);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
}

/// A chunk in front of an end is a chunk followed by an end.
pub proof fn lemma_end_cat_chunk(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>, tb: Seq<u8>)
    ensures
        end_cat(chunk_cat(size, data, rest), tb) == chunk_cat(size, data, end_cat(rest, tb)),
{
    reveal(end_cat);
    reveal(chunk_cat);
    assert(end_cat(chunk_cat(size, data, rest), tb) =~= chunk_cat(size, data, end_cat(rest, tb)));
}

/// The first chunk of non-empty chunks.
pub proof fn lemma_chunks_first(cb: Seq<u8>, chunks: Seq<Seq<u8>>) -> (r: (Seq<u8>, Seq<u8>))
    requires
        wire_chunks(cb, chunks),
        chunks.len() > 0,
    ensures
        cb == chunk_cat(r.0, chunks[0], r.1),
        is_chunk_size(r.0),
        hex_value(r.0) == chunks[0].len(),
        wire_chunks(r.1, chunks.drop_first()),
{
    let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
        cb == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
            == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
    lemma_chunk_cat_def(size, chunks[0], rest);
    (size, rest)
}

/// Positional description of a string that starts with a strict chunk: the size line is
/// `s[0..q)`, its value is `n`, CR LF at `q`, `n` octets of data, CR LF.
pub open spec fn chunk_at(s: Seq<u8>, q: int, n: int) -> bool {
    &&& 1 <= q
    &&& 0 <= n
    &&& q + n + 4 <= s.len()
    &&& is_chunk_size(s.subrange(0, q))
    &&& hex_value(s.subrange(0, q)) == n
    &&& s[q] == CR
    &&& s[q + 1] == LF
    &&& s[q + 2 + n] == CR
    &&& s[q + 3 + n] == LF
}

/// The chunk-data of the chunk described by `chunk_at(s, q, n)`.
pub open spec fn chunk_data(s: Seq<u8>, q: int, n: int) -> Seq<u8> {
    s.subrange(q + 2, q + 2 + n)
}

/// What follows the chunk described by `chunk_at(s, q, n)`.
pub open spec fn chunk_rest(s: Seq<u8>, q: int, n: int) -> Seq<u8> {
    s.subrange(q + 4 + n, s.len() as int)
}

pub proof fn lemma_chunk_split(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>)
    requires
        is_chunk_size(size),
        hex_value(size) == data.len(),
    ensures
        chunk_at(chunk_cat(size, data, rest), size.len() as int, data.len() as int),
        chunk_cat(size, data, rest).subrange(0, size.len() as int) == size,
        chunk_data(chunk_cat(size, data, rest), size.len() as int, data.len() as int) == data,
        chunk_rest(chunk_cat(size, data, rest), size.len() as int, data.len() as int) == rest,
{
    let b = chunk_cat(size, data, rest);
    let q = size.len() as int;
    let n = data.len() as int;
    lemma_chunk_index(size, data, rest);
    assert(b.subrange(0, q) =~= size);
    assert(chunk_data(b, q, n) =~= data);
    assert(chunk_rest(b, q, n) =~= rest);
}

pub proof fn lemma_chunk_build(s: Seq<u8>, q: int, n: int)
    requires
        chunk_at(s, q, n),
    ensures
        s == chunk_cat(s.subrange(0, q), chunk_data(s, q, n), chunk_rest(s, q, n)),
{
    lemma_chunk_index(s.subrange(0, q), chunk_data(s, q, n), chunk_rest(s, q, n));
    assert(s =~= chunk_cat(s.subrange(0, q), chunk_data(s, q, n), chunk_rest(s, q, n)));
}

/// The size line consists of hex digits: no CR before `q`, and the first octet is not "0".
pub proof fn lemma_chunk_hexdigs(s: Seq<u8>, q: int, n: int)
    requires
        chunk_at(s, q, n),
    ensures
        forall|k: int| 0 <= k < q ==> is_hexdig(#[trigger] s[k]) && s[k] != CR,
        s[0] != 0x30,
        n >= 1,
{
    let size = s.subrange(0, q);
    assert forall|k: int| 0 <= k < q implies is_hexdig(#[trigger] s[k]) && s[k] != CR by {
        assert(is_hexdig(size[k]));
    }
    assert(size[0] == s[0]);
    lemma_hex_pos(size);
}

/// `s` is the rest of a chunked body from a chunk boundary on, with content `d` and
/// trailers `t`; `used` octets of content precede it. (The existential of
/// `wire_chunked_body`, with the content limit reduced by `used`.)
#[verifier::opaque]
pub open spec fn chunked_rest(s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat) -> bool {
    exists|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        s == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && used + d.len() <= limits.max_content_length && tb.len() + 2
            <= limits.max_trailer_len && t.len() <= limits.max_trailer_fields
}

/// Introduction of `chunked_rest` from its witnesses.
pub proof fn lemma_rest_intro(
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
    used: nat,
    chunks: Seq<Seq<u8>>,
    cb: Seq<u8>,
    tb: Seq<u8>,
)
    requires
        s == end_cat(cb, tb),
        wire_chunks(cb, chunks),
        wire_field_lines(tb, t),
        d == concat(chunks),
        used + d.len() <= limits.max_content_length,
        tb.len() + 2 <= limits.max_trailer_len,
        t.len() <= limits.max_trailer_fields,
    ensures
        chunked_rest(s, d, t, limits, used),
{
    reveal(chunked_rest);
    lemma_end_cat_def(cb, tb);
}

/// Elimination of `chunked_rest`: its witnesses `(chunks, cb, tb)`.
pub proof fn lemma_rest_elim(s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat) -> (r: (
    Seq<Seq<u8>>,
    Seq<u8>,
    Seq<u8>,
))
    requires
        chunked_rest(s, d, t, limits, used),
    ensures
        s == end_cat(r.1, r.2),
        wire_chunks(r.1, r.0),
        wire_field_lines(r.2, t),
        d == concat(r.0),
        used + d.len() <= limits.max_content_length,
        r.2.len() + 2 <= limits.max_trailer_len,
        t.len() <= limits.max_trailer_fields,
{
    reveal(chunked_rest);
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        s == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && used + d.len() <= limits.max_content_length && tb.len() + 2
            <= limits.max_trailer_len && t.len() <= limits.max_trailer_fields;
    lemma_end_cat_def(cb, tb);
    (chunks, cb, tb)
}

pub proof fn lemma_body_is_rest(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    ensures
        wire_chunked_body(b, d, t, limits) <==> chunked_rest(b, d, t, limits, 0),
{
    if wire_chunked_body(b, d, t, limits) {
        let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
            b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
                tb,
                t,
            ) && d == concat(chunks) && d.len() <= limits.max_content_length && tb.len() + 2
                <= limits.max_trailer_len && t.len() <= limits.max_trailer_fields;
        lemma_end_cat_def(cb, tb);
        lemma_rest_intro(b, d, t, limits, 0, chunks, cb, tb);
    }
    if chunked_rest(b, d, t, limits, 0) {
        let (chunks, cb, tb) = lemma_rest_elim(b, d, t, limits, 0);
        lemma_end_cat_def(cb, tb);
        assert(wire_chunks(cb, chunks) && wire_field_lines(tb, t));
    }
}

/// The end of a chunked body, positionally:  "0" CR LF, then an M1 tail
/// (`*( field-line CRLF ) CRLF`) within the trailer limits.
pub open spec fn chunked_end_at(s: Seq<u8>, t: Seq<Field>, limits: BodyLimits) -> bool {
    &&& s.len() >= 5
    &&& s[0] == 0x30
    &&& s[1] == CR
    &&& s[2] == LF
    &&& wire_tail(s.subrange(3, s.len() as int), t)
    &&& s.len() - 3 <= limits.max_trailer_len
    &&& t.len() <= limits.max_trailer_fields
}

/// Every rest has at least 5 octets and starts with a hex digit.
pub proof fn lemma_rest_first(s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat)
    requires
        chunked_rest(s, d, t, limits, used),
    ensures
        s.len() >= 5,
        is_hexdig(s[0]),
        used + d.len() <= limits.max_content_length,
{
    let (chunks, cb, tb) = lemma_rest_elim(s, d, t, limits, used);
    lemma_end_cat_first(cb, tb);
    if chunks.len() > 0 {
        let (size, rest) = lemma_chunks_first(cb, chunks);
        lemma_chunk_index(size, chunks[0], rest);
        assert(cb[0] == size[0]);
        assert(is_hexdig(size[0]));
    }
}

/// A rest that starts with "0" is exactly the end, and carries no content.
pub proof fn lemma_rest_zero(s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat)
    requires
        chunked_rest(s, d, t, limits, used),
        s.len() > 0 ==> s[0] == 0x30,
    ensures
        chunked_end_at(s, t, limits),
        d.len() == 0,
{
    let (chunks, cb, tb) = lemma_rest_elim(s, d, t, limits, used);
    lemma_end_cat_first(cb, tb);
    if chunks.len() > 0 {
        let (size, rest) = lemma_chunks_first(cb, chunks);
        lemma_chunk_index(size, chunks[0], rest);
        assert(cb[0] == size[0]);
        assert(false);
    }
    assert(cb.len() == 0);
    lemma_end_cat_empty(cb, tb);
    let tail = s.subrange(3, s.len() as int);
    assert(tail.subrange(0, tail.len() - 2) =~= tb) by {
        assert forall|k: int| 0 <= k < tb.len() implies tail.subrange(0, tail.len() - 2)[k] == tb[k] by {
            assert(s[3 + k] == tb[k]);
        }
    }
}

/// A rest that does not start with "0" starts with one strict chunk, followed by a rest.
/// Returns `(q, n)`: the length of the size line and the chunk size.
pub proof fn lemma_rest_chunk(s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat) -> (r: (int, int))
    requires
        chunked_rest(s, d, t, limits, used),
        s.len() > 0 ==> s[0] != 0x30,
    ensures
        chunk_at(s, r.0, r.1),
        r.1 <= d.len(),
        d.subrange(0, r.1) == chunk_data(s, r.0, r.1),
        chunked_rest(chunk_rest(s, r.0, r.1), d.subrange(r.1, d.len() as int), t, limits, (used + r.1) as nat),
{
    let (chunks, cb, tb) = lemma_rest_elim(s, d, t, limits, used);
    lemma_end_cat_first(cb, tb);
    if chunks.len() == 0 {
        assert(false);
    }
    let (size, rest0) = lemma_chunks_first(cb, chunks);
    let data = chunks[0];
    let rest2 = end_cat(rest0, tb);
    lemma_end_cat_chunk(size, data, rest0, tb);
    assert(s == chunk_cat(size, data, rest2));
    lemma_chunk_split(size, data, rest2);
    let q = size.len() as int;
    let n = data.len() as int;
    let d3 = concat(chunks.drop_first());
    assert(d == data + d3);
    assert(d.subrange(0, n) =~= data);
    assert(d.subrange(n, d.len() as int) =~= d3);
    lemma_rest_intro(rest2, d3, t, limits, (used + n) as nat, chunks.drop_first(), rest0, tb);
    (q, n)
}

/// The end is a rest.
pub proof fn lemma_rest_build_end(s: Seq<u8>, t: Seq<Field>, limits: BodyLimits, used: nat)
    requires
        chunked_end_at(s, t, limits),
        used <= limits.max_content_length,
    ensures
        chunked_rest(s, Seq::<u8>::empty(), t, limits, used),
{
    let tail = s.subrange(3, s.len() as int);
    let tb = tail.subrange(0, tail.len() - 2);
    let chunks = Seq::<Seq<u8>>::empty();
    let cb = Seq::<u8>::empty();
    lemma_end_cat_empty(cb, tb);
    assert(s =~= end_cat(cb, tb)) by {
        assert forall|k: int| 0 <= k < s.len() implies s[k] == end_cat(cb, tb)[k] by {
            if 3 <= k < 3 + tb.len() {
                assert(end_cat(cb, tb)[3 + (k - 3)] == tb[k - 3]);
                assert(tb[k - 3] == tail[k - 3]);
            } else if k >= 3 + tb.len() {
                assert(tail[k - 3] == s[k]);
            }
        }
    }
    assert(wire_chunks(cb, chunks));
    assert(concat(chunks) =~= Seq::<u8>::empty());
    lemma_rest_intro(s, Seq::<u8>::empty(), t, limits, used, chunks, cb, tb);
}

/// One chunk in front of chunks.
pub proof fn lemma_chunks_cons(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>, chunks: Seq<Seq<u8>>)
    requires
        is_chunk_size(size),
        hex_value(size) == data.len(),
        wire_chunks(rest, chunks),
    ensures
        wire_chunks(chunk_cat(size, data, rest), seq![data] + chunks),
        concat(seq![data] + chunks) == data + concat(chunks),
{
    let cs = seq![data] + chunks;
    assert(cs[0] == data);
    assert(cs.drop_first() =~= chunks);
    lemma_chunk_cat_def(size, data, rest);
    assert(chunk_cat(size, data, rest) == size + crlf() + cs[0] + crlf() + rest);
}

/// A strict chunk followed by a rest is a rest.
pub proof fn lemma_rest_build_chunk(
    s: Seq<u8>,
    q: int,
    n: int,
    d3: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
    used: nat,
)
    requires
        chunk_at(s, q, n),
        chunked_rest(chunk_rest(s, q, n), d3, t, limits, (used + n) as nat),
    ensures
        chunked_rest(s, chunk_data(s, q, n) + d3, t, limits, used),
{
    let r = chunk_rest(s, q, n);
    let (chunks3, cb3, tb) = lemma_rest_elim(r, d3, t, limits, (used + n) as nat);
    let size = s.subrange(0, q);
    let data = chunk_data(s, q, n);
    lemma_chunk_build(s, q, n);
    lemma_chunks_cons(size, data, cb3, chunks3);
    lemma_end_cat_chunk(size, data, cb3, tb);
    lemma_rest_intro(
        s,
        data + d3,
        t,
        limits,
        used,
        seq![data] + chunks3,
        chunk_cat(size, data, cb3),
        tb,
    );
}

/// Two strings that agree where they overlap and both start with a strict chunk have the
/// same size line.
pub proof fn lemma_chunk_same(s1: Seq<u8>, q1: int, n1: int, s2: Seq<u8>, q2: int, n2: int)
    requires
        chunk_at(s1, q1, n1),
        chunk_at(s2, q2, n2),
        comparable(s1, s2),
    ensures
        q1 == q2,
        n1 == n2,
        chunk_data(s1, q1, n1) == chunk_data(s2, q2, n2),
        comparable(chunk_rest(s1, q1, n1), chunk_rest(s2, q2, n2)),
        s1.subrange(0, q1 + 4 + n1) == s2.subrange(0, q1 + 4 + n1),
{
    lemma_chunk_hexdigs(s1, q1, n1);
    lemma_chunk_hexdigs(s2, q2, n2);
    if q1 < q2 {
        assert(s1[q1] == s2[q1]);
        assert(is_hexdig(s2[q1]));
        assert(false);
    }
    if q2 < q1 {
        assert(s1[q2] == s2[q2]);
        assert(is_hexdig(s1[q2]));
        assert(false);
    }
    assert(s1.subrange(0, q1) =~= s2.subrange(0, q2)) by {
        assert forall|k: int| 0 <= k < q1 implies s1.subrange(0, q1)[k] == s2.subrange(0, q2)[k] by {
            assert(s1[k] == s2[k]);
        }
    }
    assert(chunk_data(s1, q1, n1) =~= chunk_data(s2, q2, n2)) by {
        assert forall|k: int| 0 <= k < n1 implies chunk_data(s1, q1, n1)[k] == chunk_data(s2, q2, n2)[k] by {
            assert(s1[q1 + 2 + k] == s2[q1 + 2 + k]);
        }
    }
    let r1 = chunk_rest(s1, q1, n1);
    let r2 = chunk_rest(s2, q2, n2);
    assert forall|k: int| 0 <= k < r1.len() && k < r2.len() implies r1[k] == r2[k] by {
        assert(s1[q1 + 4 + n1 + k] == s2[q1 + 4 + n1 + k]);
    }
    let m = q1 + 4 + n1;
    let a1 = s1.subrange(0, m);
    let a2 = s2.subrange(0, m);
    assert(a1 =~= a2) by {
        assert forall|k: int| 0 <= k < m implies #[trigger] a1[k] == a2[k] by {
            assert(s1[k] == s2[k]);
        }
    }
}

/// Index bookkeeping for `lemma_chunks_then_rest`: equal up to `m`, and after `m` one
/// rest is a prefix of the other.
proof fn lemma_join_prefix(p: Seq<u8>, b: Seq<u8>, m: int)
    requires
        0 <= m <= p.len(),
        m <= b.len(),
        p.subrange(0, m) == b.subrange(0, m),
        p.len() - m <= b.len() - m,
        b.subrange(m, b.len() as int).subrange(0, p.len() - m) == p.subrange(m, p.len() as int),
    ensures
        b.subrange(0, p.len() as int) == p,
        b.subrange(p.len() as int, b.len() as int) == b.subrange(m, b.len() as int).subrange(
            p.len() - m,
            b.len() - m,
        ),
{
    let rb = b.subrange(m, b.len() as int);
    let rp = p.subrange(m, p.len() as int);
    assert forall|k: int| 0 <= k < p.len() implies #[trigger] b[k] == p[k] by {
        if k < m {
            assert(p.subrange(0, m)[k] == p[k]);
            assert(b.subrange(0, m)[k] == b[k]);
        } else {
            assert(rb.subrange(0, p.len() - m)[k - m] == rb[k - m]);
            assert(rp[k - m] == p[k]);
        }
    }
    assert(b.subrange(0, p.len() as int) =~= p);
    assert(b.subrange(p.len() as int, b.len() as int) =~= rb.subrange(p.len() - m, b.len() - m));
}

/// Index bookkeeping for `lemma_chunks_then_rest`, content side.
proof fn lemma_join_data(d: Seq<u8>, n: int, c0: Seq<u8>, c3: Seq<u8>)
    requires
        0 <= n <= d.len(),
        d.subrange(0, n) == c0,
        c3.len() <= d.len() - n,
        d.subrange(n, d.len() as int).subrange(0, c3.len() as int) == c3,
    ensures
        d.subrange(0, n + c3.len()) == c0 + c3,
        d.subrange(n + c3.len(), d.len() as int) == d.subrange(n, d.len() as int).subrange(
            c3.len() as int,
            d.len() - n,
        ),
{
    let d3 = d.subrange(n, d.len() as int);
    let cl3 = c3.len() as int;
    assert forall|k: int| 0 <= k < n + cl3 implies #[trigger] d[k] == (c0 + c3)[k] by {
        if k < n {
            assert(d.subrange(0, n)[k] == d[k]);
        } else {
            assert(d3.subrange(0, cl3)[k - n] == d3[k - n]);
        }
    }
    assert(d.subrange(0, n + cl3) =~= c0 + c3);
    assert(d.subrange(n + cl3, d.len() as int) =~= d3.subrange(cl3, d.len() - n));
}

/// Whole chunks already read are a prefix of every rest that agrees with them, their data
/// is a prefix of its content, and what follows them is again a rest.
pub proof fn lemma_chunks_then_rest(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    b: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
    used: nat,
)
    requires
        wire_chunks(p, chunks),
        chunked_rest(b, d, t, limits, used),
        comparable(p, b),
    ensures
        p.len() <= b.len(),
        b.subrange(0, p.len() as int) == p,
        concat(chunks).len() <= d.len(),
        d.subrange(0, concat(chunks).len() as int) == concat(chunks),
        chunked_rest(
            b.subrange(p.len() as int, b.len() as int),
            d.subrange(concat(chunks).len() as int, d.len() as int),
            t,
            limits,
            used + concat(chunks).len(),
        ),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(b.subrange(0, 0) =~= p);
        assert(concat(chunks).len() == 0);
        assert(d.subrange(0, 0) =~= concat(chunks));
        assert(b.subrange(0, b.len() as int) =~= b);
        assert(d.subrange(0, d.len() as int) =~= d);
    } else {
        let (size, rest_p) = lemma_chunks_first(p, chunks);
        let c0 = chunks[0];
        lemma_chunk_split(size, c0, rest_p);
        let qp = size.len() as int;
        let n0 = c0.len() as int;
        lemma_chunk_hexdigs(p, qp, n0);
        lemma_rest_first(b, d, t, limits, used);
        assert(p[0] == b[0]);
        let (q, n) = lemma_rest_chunk(b, d, t, limits, used);
        lemma_chunk_same(p, qp, n0, b, q, n);
        let rb = chunk_rest(b, q, n);
        let d3 = d.subrange(n, d.len() as int);
        lemma_chunks_then_rest(rest_p, chunks.drop_first(), rb, d3, t, limits, (used + n) as nat);
        let c3 = concat(chunks.drop_first());
        assert(concat(chunks) == c0 + c3);
        let m = q + 4 + n;
        assert(p.len() == m + rest_p.len());
        lemma_join_prefix(p, b, m);
        lemma_join_data(d, n, c0, c3);
    }
}

/// An M1 tail (`*( field-line CRLF ) CRLF`) has one reading, and no tail is a proper
/// prefix of another.
pub proof fn lemma_tail_prefix_unique(t1: Seq<u8>, f1: Seq<Field>, t2: Seq<u8>, f2: Seq<Field>)
    requires
        wire_tail(t1, f1),
        wire_tail(t2, f2),
        t1.len() <= t2.len(),
        comparable(t1, t2),
    ensures
        t1 == t2,
        f1 == f2,
{
    let l1 = t1.len() as int;
    let l2 = t2.len() as int;
    let tb1 = t1.subrange(0, l1 - 2);
    let tb2 = t2.subrange(0, l2 - 2);
    lemma_field_lines_shape(tb1, f1);
    lemma_field_lines_shape(tb2, f2);
    if l1 < l2 {
        let a = l1 - 2;
        assert(t1[a] == t2[a]);
        assert(tb2[a] == CR);
        if a == 0 {
            assert(is_tchar(tb2[0]));
            assert(false);
        } else {
            lemma_field_lines_end(tb1, f1);
            assert(tb1[a - 2] == CR);
            assert(t1[a - 2] == t2[a - 2]);
            assert(tb2[a - 2] == CR);
            assert(false);
        }
    }
    assert(t1 =~= t2);
    lemma_field_lines_unique(tb1, f1, f2);
}

/// A rest has one reading (content and trailers), and no rest is a proper prefix of
/// another rest.
pub proof fn lemma_rest_unique(
    s1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    limits1: BodyLimits,
    u1: nat,
    s2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
    limits2: BodyLimits,
    u2: nat,
)
    requires
        chunked_rest(s1, d1, t1, limits1, u1),
        chunked_rest(s2, d2, t2, limits2, u2),
        s1.len() <= s2.len(),
        comparable(s1, s2),
    ensures
        s1 == s2,
        d1 == d2,
        t1 == t2,
    decreases s1.len(),
{
    lemma_rest_first(s1, d1, t1, limits1, u1);
    lemma_rest_first(s2, d2, t2, limits2, u2);
    assert(s1[0] == s2[0]);
    if s1[0] == 0x30 {
        lemma_rest_zero(s1, d1, t1, limits1, u1);
        lemma_rest_zero(s2, d2, t2, limits2, u2);
        let x1 = s1.subrange(3, s1.len() as int);
        let x2 = s2.subrange(3, s2.len() as int);
        assert forall|k: int| 0 <= k < x1.len() && k < x2.len() implies x1[k] == x2[k] by {
            assert(s1[3 + k] == s2[3 + k]);
        }
        lemma_tail_prefix_unique(x1, t1, x2, t2);
        assert(s1 =~= s2) by {
            assert(s1.len() == s2.len());
            assert forall|k: int| 0 <= k < s1.len() implies s1[k] == s2[k] by {
                if k >= 3 {
                    assert(x1[k - 3] == s1[k]);
                    assert(x2[k - 3] == s2[k]);
                }
            }
        }
        assert(d1 =~= d2);
    } else {
        let (q1, n1) = lemma_rest_chunk(s1, d1, t1, limits1, u1);
        let (q2, n2) = lemma_rest_chunk(s2, d2, t2, limits2, u2);
        lemma_chunk_same(s1, q1, n1, s2, q2, n2);
        let r1 = chunk_rest(s1, q1, n1);
        let r2 = chunk_rest(s2, q2, n2);
        lemma_rest_unique(
            r1,
            d1.subrange(n1, d1.len() as int),
            t1,
            limits1,
            (u1 + n1) as nat,
            r2,
            d2.subrange(n2, d2.len() as int),
            t2,
            limits2,
            (u2 + n2) as nat,
        );
        assert(s1.len() == s2.len());
        assert(s1 =~= s2) by {
            assert forall|k: int| 0 <= k < s1.len() implies s1[k] == s2[k] by {}
        }
        assert(d1 =~= d1.subrange(0, n1) + d1.subrange(n1, d1.len() as int));
        assert(d2 =~= d2.subrange(0, n2) + d2.subrange(n2, d2.len() as int));
    }
}

/// Appending one piece to a list of pieces.
pub proof fn lemma_concat_push(cs: Seq<Seq<u8>>, x: Seq<u8>)
    ensures
        concat(cs.push(x)) == concat(cs) + x,
    decreases cs.len(),
{
    let cs2 = cs.push(x);
    if cs.len() == 0 {
        assert(cs2[0] == x);
        assert(cs2.drop_first() =~= Seq::<Seq<u8>>::empty());
        assert(concat(cs2.drop_first()) =~= Seq::<u8>::empty());
        assert(concat(cs2) =~= concat(cs) + x);
    } else {
        lemma_concat_push(cs.drop_first(), x);
        assert(cs2[0] == cs[0]);
        assert(cs2.drop_first() =~= cs.drop_first().push(x));
        assert(concat(cs2) =~= concat(cs) + x);
    }
}

/// Appending one more chunk to whole chunks.
pub proof fn lemma_chunks_push(a: Seq<u8>, cs: Seq<Seq<u8>>, size: Seq<u8>, data: Seq<u8>)
    requires
        wire_chunks(a, cs),
        is_chunk_size(size),
        hex_value(size) == data.len(),
    ensures
        wire_chunks(a + size + crlf() + data + crlf(), cs.push(data)),
    decreases cs.len(),
{
    let cs2 = cs.push(data);
    let whole = a + size + crlf() + data + crlf();
    if cs.len() == 0 {
        let rest = Seq::<u8>::empty();
        assert(cs2[0] == data);
        assert(cs2.drop_first() =~= Seq::<Seq<u8>>::empty());
        assert(wire_chunks(rest, cs2.drop_first()));
        assert(whole =~= size + crlf() + cs2[0] + crlf() + rest);
        assert(whole == size + crlf() + cs2[0] + crlf() + rest);
    } else {
        let (s0, r0) = choose|s0: Seq<u8>, r0: Seq<u8>|
            a == #[trigger] (s0 + crlf() + cs[0] + crlf() + r0) && is_chunk_size(s0) && hex_value(s0) == cs[0].len()
                && wire_chunks(r0, cs.drop_first());
        lemma_chunks_push(r0, cs.drop_first(), size, data);
        let rest = r0 + size + crlf() + data + crlf();
        assert(cs2[0] == cs[0]);
        assert(cs2.drop_first() =~= cs.drop_first().push(data));
        assert(whole =~= s0 + crlf() + cs2[0] + crlf() + rest);
        assert(whole == s0 + crlf() + cs2[0] + crlf() + rest);
    }
}

/// Whole chunks, the last-chunk line and a tail within the limits are a chunked body.
pub proof fn lemma_body_build(p: Seq<u8>, chunks: Seq<Seq<u8>>, tail: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunks(p, chunks),
        wire_tail(tail, t),
        concat(chunks).len() <= limits.max_content_length,
        tail.len() <= limits.max_trailer_len,
        t.len() <= limits.max_trailer_fields,
    ensures
        wire_chunked_body(p + last_chunk() + tail, concat(chunks), t, limits),
{
    let tb = tail.subrange(0, tail.len() - 2);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    assert(last_chunk().len() == 3);
    assert(tail =~= tb + crlf());
    assert(p + last_chunk() + tail =~= p + last_chunk() + tb + crlf());
    assert(wire_chunks(p, chunks) && wire_field_lines(tb, t));
}

} // verus!
