//! Adversarial review of the M2 spec, part 2: the chunked relation (`spec/chunked.rs`).
//! A deterministic one-step reading of `wire_chunked_body`, uniqueness and prefix-freeness
//! proved independently, the attack classes A11, A13, A14, A18 in general form, and the
//! chunked statements of `spec/theorems_m2.rs` proved from the definitions.
//! Proof obligations only; no statement of `spec/theorems_m2.rs` is used as a fact.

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
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::spec::sanity_m2::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;
#[allow(unused_imports)]
use super::m1_unique::*;

verus! {

// =================================================================== 1. numbers

/// 16 to the power n.
pub open spec fn pow16(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        16 * pow16((n - 1) as nat)
    }
}

pub proof fn lemma_pow16_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow16(a) <= pow16(b),
        pow16(a) >= 1,
    decreases b,
{
    if a < b {
        lemma_pow16_mono(a, (b - 1) as nat);
    } else if a > 0 {
        lemma_pow16_mono((a - 1) as nat, (a - 1) as nat);
    }
}

/// AUDIT (hex_value against positional notation, lower bound): a strict chunk-size of k
/// digits denotes at least 16^(k-1). In particular it is never zero: a chunk of size 0
/// does not exist in `wire_chunks`.
pub proof fn lemma_hex_lower(s: Seq<u8>)
    requires
        is_chunk_size(s),
    ensures
        hex_value(s) >= pow16((s.len() - 1) as nat),
        hex_value(s) >= 1,
    decreases s.len(),
{
    let t = s.drop_last();
    if s.len() == 1 {
        assert(t.len() == 0);
        assert(hex_value(t) == 0);
        assert(is_hexdig(s[0]));
        assert(hexdig_value(s.last()) >= 1);
    } else {
        assert(t[0] == s[0]);
        assert forall|i: int| 0 <= i < t.len() implies is_hexdig(#[trigger] t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_hex_lower(t);
        lemma_pow16_mono(0, (t.len() - 1) as nat);
    }
}

/// AUDIT (hex_value against positional notation, upper bound): k hex digits denote less
/// than 16^k.
pub proof fn lemma_hex_upper(s: Seq<u8>)
    requires
        all_hexdig(s),
    ensures
        hex_value(s) < pow16(s.len()),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies is_hexdig(#[trigger] t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_hex_upper(t);
        assert(is_hexdig(s[s.len() - 1]));
        assert(hexdig_value(s.last()) <= 15);
    }
}

/// A13: a strict chunk-size of 17 or more digits denotes at least 2^64, which is above
/// every `max_content_length` (a u64).
pub proof fn lemma_a13_long_size(s: Seq<u8>)
    requires
        is_chunk_size(s),
        s.len() >= 17,
    ensures
        hex_value(s) > u64::MAX,
{
    lemma_hex_lower(s);
    lemma_pow16_mono(16, (s.len() - 1) as nat);
    assert(pow16(16) == 18446744073709551616) by (compute_only);
}

/// The body of `thm_hex_digits_correct`: `hex_digits` and `hex_value` are inverse on n >= 1
/// (an independent check of `hex_value`: `hex_digits` is defined by division).
pub proof fn lemma_hex_digits_correct(n: nat)
    requires
        n >= 1,
    ensures
        is_chunk_size(hex_digits(n)),
        hex_value(hex_digits(n)) == n,
    decreases n,
{
    if n < 16 {
        let s = hex_digits(n);
        assert(s =~= seq![hexdig_of(n)]);
        assert(s.drop_last().len() == 0);
        assert(hex_value(s.drop_last()) == 0);
        assert(s.last() == hexdig_of(n));
    } else {
        let q = n / 16;
        let r = n % 16;
        lemma_hex_digits_correct(q);
        let a = hex_digits(q);
        assert(hex_digits(n) =~= a.push(hexdig_of(r)));
        lemma_hex_push(a, hexdig_of(r));
        assert(hexdig_value(hexdig_of(r)) == r);
        assert(n == 16 * q + r);
        let s = a.push(hexdig_of(r));
        assert(s[0] == a[0]);
        assert forall|i: int| 0 <= i < s.len() implies is_hexdig(#[trigger] s[i]) by {
            if i < a.len() {
                assert(s[i] == a[i]);
            }
        }
    }
}

// =================================================================== 2. one step of a chunked body

/// A chunked body ends with CR LF and is at least five octets long.
pub proof fn lemma_body_ends_crlf(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunked_body(b, d, t, limits),
    ensures
        b.len() >= 5,
        b[b.len() - 2] == CR,
        b[b.len() - 1] == LF,
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        );
    assert(last_chunk().len() == 3);
    assert(crlf().len() == 2);
    let pre = cb + last_chunk() + tb;
    assert(b[pre.len() as int] == crlf()[0]);
    assert(b[pre.len() as int + 1] == crlf()[1]);
}

/// THE STEP LEMMA. Reading a chunked body from its first octet is deterministic. Let `j`
/// be the position of the first octet that is not a hex digit. Then:
///  - there are 1 to 16 hex digits before it, it is CR, and LF follows (never ";", SP,
///    HTAB, a bare LF, a sign, "x"; never an empty size);
///  - no leading zero, unless the line is the single digit "0";
///  - the value of the digits is at most `max_content_length`;
///  - if the line is "0": the content is empty, the octets are exactly the end of a
///    chunked body ("0" CRLF trailer-section CRLF) and the trailer limits hold;
///  - otherwise, with n the value (n >= 1): n octets of data follow, then CR LF, then what
///    is left is again a chunked body (same trailers, the rest of the content).
pub proof fn lemma_body_step(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, j: int)
    requires
        wire_chunked_body(b, d, t, limits),
        0 <= j < b.len(),
        forall|i: int| 0 <= i < j ==> is_hexdig(#[trigger] b[i]),
        !is_hexdig(b[j]),
    ensures
        1 <= j <= 16,
        j + 2 <= b.len(),
        b[j] == CR,
        b[j + 1] == LF,
        j >= 2 ==> b[0] != 0x30,
        hex_value(b.subrange(0, j)) <= limits.max_content_length,
        b[0] == 0x30 ==> j == 1 && d.len() == 0 && is_chunked_end(b, t) && b.len() - 3 <= limits.max_trailer_len
            && t.len() <= limits.max_trailer_fields,
        b[0] != 0x30 ==> ({
            let n = hex_value(b.subrange(0, j)) as int;
            &&& n >= 1
            &&& is_chunk_size(b.subrange(0, j))
            &&& b.len() >= j + 4 + n + 5
            &&& b[j + 2 + n] == CR
            &&& b[j + 3 + n] == LF
            &&& d.len() >= n
            &&& d.subrange(0, n) == b.subrange(j + 2, j + 2 + n)
            &&& wire_chunked_body(b.subrange(j + 4 + n, b.len() as int), d.subrange(n, d.len() as int), t, limits)
        }),
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && d.len() <= limits.max_content_length && tb.len() + 2 <= limits.max_trailer_len
            && t.len() <= limits.max_trailer_fields;
    assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30 && last_chunk()[1] == CR && last_chunk()[2] == LF);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    if chunks.len() == 0 {
        assert(cb.len() == 0);
        assert(b =~= last_chunk() + tb + crlf());
        assert(b[0] == 0x30);
        assert(b[1] == CR);
        assert(b[2] == LF);
        if j >= 2 {
            assert(is_hexdig(b[1]));
        }
        assert(j == 1);
        let s = b.subrange(0, 1);
        assert(s.drop_last().len() == 0);
        assert(hex_value(s.drop_last()) == 0);
        assert(s.last() == 0x30);
        assert(hex_value(s) == 0);
        assert(is_chunked_end(b, t));
        assert(b.len() == 3 + tb.len() + 2);
    } else {
        let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
            cb == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
        let k = size.len() as int;
        let c0 = chunks[0];
        let n = c0.len() as int;
        let tail = rest + last_chunk() + tb + crlf();
        assert(b =~= size + crlf() + c0 + crlf() + tail);
        assert forall|i: int| 0 <= i < k implies b[i] == size[i] by {}
        assert(b[k] == CR);
        assert(b[k + 1] == LF);
        if j < k {
            assert(is_hexdig(size[j]));
        }
        if j > k {
            assert(is_hexdig(b[k]));
        }
        assert(j == k);
        assert(b.subrange(0, j) =~= size);
        lemma_hex_lower(size);
        let d2 = concat(chunks.drop_first());
        assert(d =~= c0 + d2);
        assert(d.subrange(0, n) =~= c0);
        assert(d.subrange(n, d.len() as int) =~= d2);
        assert(b.subrange(j + 2, j + 2 + n) =~= c0);
        assert(b[j + 2 + n] == CR);
        assert(b[j + 3 + n] == LF);
        assert(b.subrange(j + 4 + n, b.len() as int) =~= tail);
        assert(tail == rest + last_chunk() + tb + crlf() && wire_chunks(rest, chunks.drop_first())
            && wire_field_lines(tb, t));
        assert(wire_chunked_body(tail, d2, t, limits));
        assert(tail.len() >= 5);
        assert(b[0] == size[0]);
        if j >= 17 {
            lemma_a13_long_size(size);
        }
    }
}

/// First position at or after `i` whose octet is not a hex digit (or the length).
pub open spec fn hex_run(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() || !is_hexdig(b[i]) {
        i
    } else {
        hex_run(b, i + 1)
    }
}

pub proof fn lemma_hex_run(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= hex_run(b, i) <= b.len(),
        forall|k: int| i <= k < hex_run(b, i) ==> is_hexdig(#[trigger] b[k]),
        hex_run(b, i) < b.len() ==> !is_hexdig(b[hex_run(b, i)]),
    decreases b.len() - i,
{
    if i < b.len() && is_hexdig(b[i]) {
        lemma_hex_run(b, i + 1);
    }
}

/// The step lemma for a body that sits at `o..n` of a longer octet string `s` (a stream).
/// `j` is the first position at or after `o` that is not a hex digit, looked for in the
/// whole of `s`: it lies inside the body.
pub proof fn lemma_stream_step(s: Seq<u8>, o: int, n: int, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, j: int)
    requires
        0 <= o <= n <= s.len(),
        wire_chunked_body(s.subrange(o, n), d, t, limits),
        o <= j < s.len(),
        forall|i: int| o <= i < j ==> is_hexdig(#[trigger] s[i]),
        !is_hexdig(s[j]),
    ensures
        o + 1 <= j <= o + 16,
        j + 2 <= n,
        s[j] == CR,
        s[j + 1] == LF,
        j >= o + 2 ==> s[o] != 0x30,
        hex_value(s.subrange(o, j)) <= limits.max_content_length,
        s[o] == 0x30 ==> j == o + 1 && d.len() == 0 && is_chunked_end(s.subrange(o, n), t) && n - o - 3
            <= limits.max_trailer_len,
        s[o] != 0x30 ==> ({
            let k = hex_value(s.subrange(o, j)) as int;
            &&& k >= 1
            &&& j + 4 + k + 5 <= n
            &&& s[j + 2 + k] == CR
            &&& s[j + 3 + k] == LF
            &&& d.len() >= k
            &&& wire_chunked_body(s.subrange(j + 4 + k, n), d.subrange(k, d.len() as int), t, limits)
        }),
{
    let b = s.subrange(o, n);
    lemma_body_ends_crlf(b, d, t, limits);
    assert(b[b.len() - 2] == s[n - 2]);
    if j >= n {
        assert(is_hexdig(s[n - 2]));
    }
    let jj = j - o;
    assert forall|i: int| 0 <= i < jj implies is_hexdig(#[trigger] b[i]) by {
        assert(b[i] == s[o + i]);
    }
    assert(b[jj] == s[j]);
    lemma_body_step(b, d, t, limits, jj);
    assert(b.subrange(0, jj) =~= s.subrange(o, j));
    assert(b[0] == s[o]);
    if s[o] != 0x30 {
        let k = hex_value(s.subrange(o, j)) as int;
        assert(b.subrange(jj + 4 + k, b.len() as int) =~= s.subrange(j + 4 + k, n));
        assert(b[jj + 2 + k] == s[j + 2 + k]);
        assert(b[jj + 3 + k] == s[j + 3 + k]);
    }
}

// =================================================================== 3. uniqueness, prefix-freeness

/// Two trailer sections, each followed by the final CRLF, one a prefix of the other: equal.
pub proof fn lemma_trailer_block_prefix(tb1: Seq<u8>, t1: Seq<Field>, tb2: Seq<u8>, t2: Seq<Field>)
    requires
        wire_field_lines(tb1, t1),
        wire_field_lines(tb2, t2),
        (tb1 + crlf()).is_prefix_of(tb2 + crlf()),
    ensures
        tb1 == tb2,
        t1 == t2,
{
    lemma_field_lines_props(tb1, t1);
    lemma_field_lines_props(tb2, t2);
    let a = tb1 + crlf();
    let c = tb2 + crlf();
    let n1 = tb1.len() as int;
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    assert(a =~= c.subrange(0, a.len() as int));
    if n1 < tb2.len() {
        assert(a[n1] == CR);
        assert(c.subrange(0, a.len() as int)[n1] == c[n1]);
        assert(tb2[n1] == CR);
        if n1 == 0 {
            assert(is_tchar(tb2[0]));
        } else {
            assert(a[n1 - 1] == LF);
            assert(c.subrange(0, a.len() as int)[n1 - 1] == c[n1 - 1]);
            assert(tb2[n1 - 1] == LF);
            assert(fl_pos_ok(tb2, n1 - 1));
            assert(is_tchar(tb2[n1]));
        }
        assert(false);
    }
    assert(tb1 =~= tb2) by {
        assert forall|i: int| 0 <= i < n1 implies tb1[i] == tb2[i] by {
            assert(a[i] == c.subrange(0, a.len() as int)[i]);
        }
    }
    lemma_field_lines_unique(tb1, t1, t2);
}

/// INDEPENDENT PROOF of unambiguity and prefix-freeness of the chunked relation (even
/// across different limits): if one chunked body is a prefix of another, they are the
/// same octets, the same content and the same trailer fields. Chunk-data containing
/// "0 CRLF CRLF", or a whole request, changes nothing: only its length is read.
pub proof fn lemma_chunked_prefix(
    b1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    l1: BodyLimits,
    b2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
    l2: BodyLimits,
)
    requires
        wire_chunked_body(b1, d1, t1, l1),
        wire_chunked_body(b2, d2, t2, l2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        d1 == d2,
        t1 == t2,
    decreases b1.len(),
{
    lemma_body_ends_crlf(b1, d1, t1, l1);
    lemma_hex_run(b1, 0);
    let j = hex_run(b1, 0);
    let len1 = b1.len() as int;
    let len2 = b2.len() as int;
    if j > len1 - 2 {
        assert(is_hexdig(b1[len1 - 2]));
    }
    assert(b1 =~= b2.subrange(0, len1));
    assert forall|i: int| 0 <= i < len1 implies b2[i] == b1[i] by {
        assert(b2.subrange(0, len1)[i] == b2[i]);
    }
    assert(b2[j] == b1[j]);
    lemma_body_step(b1, d1, t1, l1, j);
    lemma_body_step(b2, d2, t2, l2, j);
    assert(b1.subrange(0, j) =~= b2.subrange(0, j));
    assert(b2[0] == b1[0]);
    if b1[0] == 0x30 {
        let tb1 = choose|tb: Seq<u8>| b1 == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, t1);
        let tb2 = choose|tb: Seq<u8>| b2 == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, t2);
        assert(last_chunk().len() == 3);
        let a = tb1 + crlf();
        let c = tb2 + crlf();
        assert(a =~= c.subrange(0, a.len() as int)) by {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
                assert(b1[i + 3] == a[i]);
                assert(b2[i + 3] == c[i]);
            }
        }
        lemma_trailer_block_prefix(tb1, t1, tb2, t2);
        assert(d1 =~= d2);
    } else {
        let n = hex_value(b1.subrange(0, j)) as int;
        let r1 = b1.subrange(j + 4 + n, len1);
        let r2 = b2.subrange(j + 4 + n, len2);
        assert(r1 =~= r2.subrange(0, r1.len() as int));
        lemma_chunked_prefix(
            r1,
            d1.subrange(n, d1.len() as int),
            t1,
            l1,
            r2,
            d2.subrange(n, d2.len() as int),
            t2,
            l2,
        );
        assert(len1 == len2);
        assert(b1 =~= b2);
        assert(d1 =~= d1.subrange(0, n) + d1.subrange(n, d1.len() as int));
        assert(d2 =~= d2.subrange(0, n) + d2.subrange(n, d2.len() as int));
    }
}

// =================================================================== 4. at every chunk boundary

/// Sequence arithmetic for `lemma_after_chunks`: `d` starts with `x`, and what follows `x`
/// starts with `y`, so `d` starts with `x + y` and what follows `x + y` is the same.
pub proof fn lemma_split_prefix(d: Seq<u8>, x: Seq<u8>, y: Seq<u8>)
    requires
        d.len() >= x.len(),
        d.subrange(0, x.len() as int) == x,
        d.len() - x.len() >= y.len(),
        d.subrange(x.len() as int, d.len() as int).subrange(0, y.len() as int) == y,
    ensures
        d.len() >= (x + y).len(),
        d.subrange(0, (x + y).len() as int) == x + y,
        d.subrange(x.len() as int, d.len() as int).subrange(y.len() as int, (d.len() - x.len()) as int)
            == d.subrange((x + y).len() as int, d.len() as int),
{
    let n = x.len() as int;
    let m = y.len() as int;
    let d2 = d.subrange(n, d.len() as int);
    assert(d.subrange(0, n + m) =~= d.subrange(0, n) + d2.subrange(0, m));
    assert(d.subrange(0, n + m) =~= x + y);
    assert(d2.subrange(m, d2.len() as int) =~= d.subrange(n + m, d.len() as int));
}

/// What follows any number of whole chunks of a chunked body is again a chunked body
/// (same trailers, the rest of the content). So the step lemma applies at every chunk
/// boundary, not only at the start.
pub proof fn lemma_after_chunks(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
    ensures
        d.len() >= concat(chunks).len(),
        d.subrange(0, concat(chunks).len() as int) == concat(chunks),
        wire_chunked_body(s, d.subrange(concat(chunks).len() as int, d.len() as int), t, limits),
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        assert(p + s =~= s);
        assert(d.subrange(0, d.len() as int) =~= d);
        assert(d.subrange(0, 0) =~= concat(chunks));
    } else {
        let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
            p == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
        let b = p + s;
        let j = size.len() as int;
        let c0 = chunks[0];
        let n = c0.len() as int;
        assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
        assert(b =~= size + crlf() + c0 + crlf() + (rest + s));
        assert forall|i: int| 0 <= i < j implies is_hexdig(#[trigger] b[i]) by {
            assert(b[i] == size[i]);
        }
        assert(b[j] == CR);
        assert(b[0] == size[0]);
        lemma_body_step(b, d, t, limits, j);
        assert(b.subrange(0, j) =~= size);
        assert(b.subrange(j + 4 + n, b.len() as int) =~= rest + s);
        assert(b.subrange(j + 2, j + 2 + n) =~= c0);
        let d2 = d.subrange(n, d.len() as int);
        let cs = chunks.drop_first();
        lemma_after_chunks(rest, cs, s, d2, t, limits);
        assert(concat(chunks) == c0 + concat(cs));
        lemma_split_prefix(d, c0, concat(cs));
    }
}

/// A11 (after the size), A13, A14 in general form. At every chunk boundary of a chunked
/// body (`p` is any number of whole chunks, `s` the rest), let `j` be the first position
/// of `s` that is not a hex digit. Then 1 <= j <= 16, s[j] is CR and s[j+1] is LF. So that
/// octet is never ";" (chunk extension), SP or HTAB (whitespace around the size), a bare
/// LF, "x" (0x prefix); the size is never empty, never signed ("+" and "-" are at j = 0),
/// never longer than 16 digits, never above the limit, never has a leading zero; and "0"
/// alone (the last-chunk) is followed directly by CR LF: "00" and "0;ext" are refused.
pub proof fn lemma_a11_a13_a14_size_line(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
    j: int,
)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
        0 <= j < s.len(),
        forall|i: int| 0 <= i < j ==> is_hexdig(#[trigger] s[i]),
        !is_hexdig(s[j]),
    ensures
        1 <= j <= 16,
        j + 2 <= s.len(),
        s[j] == CR,
        s[j + 1] == LF,
        j >= 2 ==> s[0] != 0x30,
        hex_value(s.subrange(0, j)) <= limits.max_content_length,
        s[0] != 0x30 ==> ({
            let n = hex_value(s.subrange(0, j)) as int;
            n >= 1 && s.len() >= j + 4 + n + 5 && s[j + 2 + n] == CR && s[j + 3 + n] == LF
        }),
{
    lemma_after_chunks(p, chunks, s, d, t, limits);
    lemma_body_step(s, d.subrange(concat(chunks).len() as int, d.len() as int), t, limits, j);
}

/// AUDIT: every chunk of `wire_chunks` is non-empty and no longer than the whole content,
/// so `data.len() <= max_content_length` in `wire_chunked_body` bounds every chunk-size.
pub proof fn lemma_chunks_nonempty_bounded(b: Seq<u8>, chunks: Seq<Seq<u8>>, i: int)
    requires
        wire_chunks(b, chunks),
        0 <= i < chunks.len(),
    ensures
        1 <= chunks[i].len() <= concat(chunks).len(),
    decreases chunks.len(),
{
    let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
        b == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
            == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
    lemma_hex_lower(size);
    if i > 0 {
        assert(chunks.drop_first()[i - 1] == chunks[i]);
        lemma_chunks_nonempty_bounded(rest, chunks.drop_first(), i - 1);
    }
}

// =================================================================== 5. trailers (A18)

/// The request-line "X / HTTP/1.1" followed by CR LF (14 octets).
pub open spec fn fake_request_line() -> Seq<u8> {
    seq![b'X', SP, b'/', SP] + http_version_1_1() + crlf()
}

/// A18 in general form: the end of a chunked body, with a request-line put in place of
/// the last-chunk line "0 CRLF", is an M1 request head whose fields are the trailers.
/// So everything proved about heads in the M1 review holds for a trailer section, with
/// positions shifted by 11 (= 14 - 3): `lemma_a09_*` (no whitespace before the colon),
/// `lemma_a10_no_obs_fold`, `lemma_a11_no_bare_cr_lf`, `lemma_a12_no_ctl`,
/// `lemma_no_colonless_line`, `lemma_fields_valid`.
pub proof fn lemma_a18_end_is_head(e: Seq<u8>, t: Seq<Field>) -> (h: Seq<u8>)
    requires
        is_chunked_end(e, t),
    ensures
        e.len() >= 5,
        e[0] == 0x30 && e[1] == CR && e[2] == LF,
        e[e.len() - 2] == CR && e[e.len() - 1] == LF,
        h == fake_request_line() + e.subrange(3, e.len() as int),
        h.len() == e.len() + 11,
        h[13] == LF,
        forall|k: int| 14 <= k < h.len() ==> #[trigger] h[k] == e[k - 11],
        wire_request_head(h, RequestHead { method: seq![b'X'], target: seq![b'/'], fields: t }),
        forall|i: int| 0 <= i < t.len() ==> valid_field(#[trigger] t[i]),
{
    let tb = choose|tb: Seq<u8>| e == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, t);
    assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30 && last_chunk()[1] == CR && last_chunk()[2] == LF);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    assert(http_version_1_1().len() == 8);
    let h = fake_request_line() + e.subrange(3, e.len() as int);
    let m = RequestHead { method: seq![b'X'], target: seq![b'/'], fields: t };
    let rl = m.method + seq![SP] + m.target + seq![SP] + http_version_1_1();
    assert(e.subrange(3, e.len() as int) =~= tb + crlf());
    assert(h =~= rl + crlf() + tb + crlf());
    assert(is_token(m.method)) by {
        assert(m.method.len() == 1 && is_tchar(m.method[0]));
    }
    assert(is_request_target(m.target)) by {
        assert(m.target.len() == 1 && is_vchar(m.target[0]));
    }
    assert(wire_request_line(rl, m));
    assert(wire_field_lines(tb, m.fields));
    assert(h == rl + crlf() + tb + crlf());
    assert(wire_request_head(h, m));
    assert(fake_request_line().len() == 14);
    assert(fake_request_line()[13] == LF);
    lemma_fields_valid(tb, t);
    h
}

/// A18, the properties themselves, in the coordinates of the end `e` of a chunked body
/// (`e[0..3]` is "0 CRLF"; the trailer section starts at 3):
///  - no control octet other than HTAB, CR, LF; no NUL, no DEL;
///  - CR and LF only together, as CRLF;
///  - no line of the trailer section starts with SP or HTAB (no obs-fold);
///  - the end is "0 CRLF CRLF" (5 octets) or ends with CRLF CRLF: the final empty line
///    cannot be missing.
pub proof fn lemma_a18_trailer_octets(e: Seq<u8>, t: Seq<Field>, i: int)
    requires
        is_chunked_end(e, t),
        3 <= i < e.len(),
    ensures
        byte_ok(e[i]),
        e[i] == CR ==> i + 1 < e.len() && e[i + 1] == LF,
        e[i] == LF ==> e[i - 1] == CR,
        e[i - 1] == LF ==> !is_ows_byte(e[i]),
        e.len() == 5 || (e.len() >= 9 && e[e.len() - 4] == CR && e[e.len() - 3] == LF),
        e.len() > 5 ==> is_tchar(e[3]),
{
    let h = lemma_a18_end_is_head(e, t);
    let m = RequestHead { method: seq![b'X'], target: seq![b'/'], fields: t };
    lemma_a12_no_ctl(h, m, i + 11);
    lemma_a11_no_bare_cr_lf(h, m, i + 11);
    assert(h[i + 11] == e[i]);
    if e[i] == CR {
        assert(h[i + 12] == e[i + 1]);
    }
    if e[i] == LF && i > 3 {
        assert(h[i + 10] == e[i - 1]);
    }
    if e[i - 1] == LF {
        if i == 3 {
            assert(h[13] == LF);
        } else {
            assert(h[i + 10] == e[i - 1]);
        }
        lemma_after_lf(h, m, i + 10);
        assert(!is_tchar(SP) && !is_tchar(HTAB));
    }
    lemma_head_anatomy(h, m);
    assert(h[h.len() - 4] == CR && h[h.len() - 3] == LF);
    if e.len() > 5 {
        if e.len() < 9 {
            // the trailer section is non-empty, so it holds a whole field line
            assert(h[14] == e[3]);
        }
        lemma_after_lf(h, m, 13);
        assert(h[14] == e[3]);
        assert(h[e.len() + 11 - 4] == e[e.len() - 4]);
        assert(h[e.len() + 11 - 3] == e[e.len() - 3]);
        if e.len() == 6 {
            assert(is_tchar(e[3]));
            assert(e[3] == h[14]);
            assert(h[h.len() - 4] == h[13]);
        }
        if e.len() == 7 {
            assert(h[h.len() - 4] == h[14]);
        }
        if e.len() == 8 {
            assert(h[h.len() - 3] == h[16]);
            assert(h[16] == e[5]);
            assert(h[15] == e[4]);
            assert(h[h.len() - 4] == h[15]);
        }
    }
}

// =================================================================== 6. theorem statements

/// `thm_chunked_unambiguous` and `thm_chunked_prefix_free` are provable from the definitions.
pub proof fn audit_chunked_unique_provable()
    ensures
        thm_chunked_unambiguous(),
        thm_chunked_prefix_free(),
{
    assert forall|b: Seq<u8>, d1: Seq<u8>, t1: Seq<Field>, d2: Seq<u8>, t2: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b, d1, t1, limits) && #[trigger] wire_chunked_body(
            b,
            d2,
            t2,
            limits,
        ) implies d1 == d2 && t1 == t2 by {
        assert(b =~= b.subrange(0, b.len() as int));
        lemma_chunked_prefix(b, d1, t1, limits, b, d2, t2, limits);
    }
    assert forall|b1: Seq<u8>, d1: Seq<u8>, t1: Seq<Field>, b2: Seq<u8>, d2: Seq<u8>, t2: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b1, d1, t1, limits) && #[trigger] wire_chunked_body(b2, d2, t2, limits)
            && b1.is_prefix_of(b2) implies b1 == b2 by {
        lemma_chunked_prefix(b1, d1, t1, limits, b2, d2, t2, limits);
    }
}

/// The body of `thm_chunked_structure`.
pub proof fn lemma_structure(p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
    ensures
        starts_with_chunk(s, limits.max_content_length as nat) || (is_chunked_end(s, t) && d == concat(chunks)),
{
    lemma_after_chunks(p, chunks, s, d, t, limits);
    let m = concat(chunks).len() as int;
    let d2 = d.subrange(m, d.len() as int);
    lemma_chunked_start(s, d2, t, limits);
    if s[0] == 0x30 {
        assert(d =~= d.subrange(0, m));
    }
}

/// The body of `thm_chunk_size_line_strict`.
pub proof fn lemma_size_line_strict(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
    ensures
        starts_with_size_line(s, limits.max_content_length as nat),
{
    lemma_after_chunks(p, chunks, s, d, t, limits);
    let d2 = d.subrange(concat(chunks).len() as int, d.len() as int);
    lemma_body_ends_crlf(s, d2, t, limits);
    lemma_hex_run(s, 0);
    let k = hex_run(s, 0);
    if k > s.len() - 2 {
        assert(is_hexdig(s[s.len() - 2]));
    }
    lemma_body_step(s, d2, t, limits, k);
    assert(all_hexdig(s.subrange(0, k))) by {
        assert forall|i: int| 0 <= i < k implies is_hexdig(#[trigger] s.subrange(0, k)[i]) by {
            assert(s.subrange(0, k)[i] == s[i]);
        }
    }
    assert(s.subrange(k, k + 2) =~= crlf());
}

/// `thm_chunked_structure` and `thm_chunk_size_line_strict` are provable from the definitions.
pub proof fn audit_chunked_structure_provable()
    ensures
        thm_chunked_structure(),
        thm_chunk_size_line_strict(),
{
    assert forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(
            p + s,
            d,
            t,
            limits,
        ) implies starts_with_chunk(s, limits.max_content_length as nat) || (is_chunked_end(s, t) && d == concat(
        chunks,
    )) by {
        lemma_structure(p, chunks, s, d, t, limits);
    }
    assert forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(
            p + s,
            d,
            t,
            limits,
        ) implies starts_with_size_line(s, limits.max_content_length as nat) by {
        lemma_size_line_strict(p, chunks, s, d, t, limits);
    }
}

/// A18, first two conjuncts of the amended `thm_trailers_valid` (which is proven by the
/// implementer), cross-checked independently: the trailer fields of any chunked body are
/// well-formed fields and there are at most `max_trailer_fields` of them.
pub proof fn lemma_a18_trailers_valid_fields(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunked_body(b, d, t, limits),
    ensures
        all_valid_fields(t),
        t.len() <= limits.max_trailer_fields,
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && t.len() <= limits.max_trailer_fields;
    lemma_fields_valid(tb, t);
}

/// `thm_hex_digits_correct` is provable from the definitions.
pub proof fn audit_hex_digits_provable()
    ensures
        thm_hex_digits_correct(),
{
    assert forall|n: nat| n >= 1 implies is_chunk_size(#[trigger] hex_digits(n)) && hex_value(hex_digits(n)) == n by {
        lemma_hex_digits_correct(n);
    }
}

} // verus!
