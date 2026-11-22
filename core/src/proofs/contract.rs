//! Lemmas about limits, `accepts` and `has_accepted_prefix`, used by the exec parser and
//! by the contract theorems.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::contract::*;
#[allow(unused_imports)]
use super::lines::*;
#[allow(unused_imports)]
use super::head::*;

verus! {

/// The line-length clause of `within_limits`, restricted to the first `p` octets.
pub open spec fn stretch_ok(h: Seq<u8>, p: int, max: int) -> bool {
    forall|i: int, j: int| 0 <= i <= j <= p && #[trigger] no_cr_lf(h.subrange(i, j)) ==> j - i <= max
}

/// A line-like string contains neither CR nor LF.
pub proof fn lemma_line_like_no_cr_lf(s: Seq<u8>)
    requires
        line_like(s),
    ensures
        no_cr_lf(s),
{
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] != CR && s[k] != LF by {
        assert(line_byte(s[k]));
    }
}

/// Extending `stretch_ok` over one line `h[p..q)` and its CRLF. `p` is a line start
/// (the start of the buffer or just after an LF).
pub proof fn lemma_stretch_extend(h: Seq<u8>, p: int, q: int, max: int)
    requires
        0 <= p <= q,
        q + 2 <= h.len(),
        0 <= max,
        stretch_ok(h, p, max),
        p == 0 || h[p - 1] == LF,
        h[q] == CR,
        h[q + 1] == LF,
        q - p <= max,
    ensures
        stretch_ok(h, q + 2, max),
{
    assert forall|i: int, j: int| 0 <= i <= j <= q + 2 && #[trigger] no_cr_lf(h.subrange(i, j)) implies j - i
        <= max by {
        let s = h.subrange(i, j);
        if j <= p {
        } else {
            if i < p {
                assert(s[p - 1 - i] == h[p - 1]);
                assert(false);
            }
            if j > q {
                if i <= q {
                    assert(s[q - i] == h[q]);
                    assert(false);
                } else if i == q + 1 && j == q + 2 {
                    assert(s[0] == h[q + 1]);
                    assert(false);
                }
            }
        }
    }
}

/// If the first CR LF CR LF of `buf` starts at `d`, the only prefix of any extension of
/// `buf` that can be a head is `buf[0..d+4)`.
pub proof fn lemma_head_ends_at_first_dcrlf(buf: Seq<u8>, ext: Seq<u8>, d: int, n: int, m: RequestHead)
    requires
        dcrlf_at(buf, d),
        forall|k: int| 0 <= k < d ==> !#[trigger] dcrlf_at(buf, k),
        0 <= n <= (buf + ext).len(),
        wire_request_head((buf + ext).subrange(0, n), m),
    ensures
        n == d + 4,
        (buf + ext).subrange(0, n) == buf.subrange(0, d + 4),
{
    let h = (buf + ext).subrange(0, n);
    lemma_head_shape(h, m);
    if n - 4 < d {
        let i = n - 4;
        assert(h[i] == buf[i] && h[i + 1] == buf[i + 1] && h[i + 2] == buf[i + 2] && h[i + 3] == buf[i + 3]);
        assert(dcrlf_at(buf, i));
        assert(false);
    }
    if n - 4 > d {
        assert(h[d] == buf[d] && h[d + 1] == buf[d + 1] && h[d + 2] == buf[d + 2] && h[d + 3] == buf[d + 3]);
        assert(dcrlf_at(h, d));
        assert(false);
    }
    assert(h =~= buf.subrange(0, d + 4));
}

/// If `buf` has no CR LF CR LF ending at or before `lim`, no extension of `buf` has a
/// head of length at most `lim` as a prefix.
pub proof fn lemma_no_dcrlf_no_head(buf: Seq<u8>, ext: Seq<u8>, lim: int, n: int, m: RequestHead)
    requires
        lim <= buf.len(),
        forall|k: int| 0 <= k && k + 4 <= lim ==> !#[trigger] dcrlf_at(buf, k),
        0 <= n <= lim,
        wire_request_head((buf + ext).subrange(0, n), m),
    ensures
        false,
{
    let h = (buf + ext).subrange(0, n);
    lemma_head_shape(h, m);
    let i = n - 4;
    assert(h[i] == buf[i] && h[i + 1] == buf[i + 1] && h[i + 2] == buf[i + 2] && h[i + 3] == buf[i + 3]);
    assert(dcrlf_at(buf, i));
}

/// Reject is justified when the only candidate head `buf[0..d+4)` is not accepted.
pub proof fn lemma_reject_after_dcrlf(buf: Seq<u8>, limits: Limits, d: int)
    requires
        dcrlf_at(buf, d),
        forall|k: int| 0 <= k < d ==> !#[trigger] dcrlf_at(buf, k),
        forall|m: RequestHead| !#[trigger] accepts(buf.subrange(0, d + 4), m, limits),
    ensures
        forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits),
{
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
        if has_accepted_prefix(buf + ext, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
            lemma_head_ends_at_first_dcrlf(buf, ext, d, n, m);
            assert(accepts(buf.subrange(0, d + 4), m, limits));
        }
    }
}

/// With no CR LF CR LF ending within the first `lim` octets, where `lim` is the head
/// limit or the whole buffer: no accepted prefix of any length up to `lim`.
pub proof fn lemma_no_dcrlf_no_accept(buf: Seq<u8>, ext: Seq<u8>, limits: Limits, lim: int)
    requires
        lim <= buf.len(),
        forall|k: int| 0 <= k && k + 4 <= lim ==> !#[trigger] dcrlf_at(buf, k),
        lim == limits.max_head_len || (ext.len() == 0 && lim == buf.len()),
    ensures
        !has_accepted_prefix(buf + ext, limits),
{
    if has_accepted_prefix(buf + ext, limits) {
        let (n, m) = choose|n: int, m: RequestHead|
            0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
        lemma_no_dcrlf_no_head(buf, ext, lim, n, m);
    }
}

/// One step of the exec field loop, for every possible reading `m` of the head at once.
/// `h[p..)` is known to be a tail for `m.fields.skip(k)` and its first CR is at `q`.
pub proof fn lemma_loop_step(h: Seq<u8>, p: int, q: int, k: int)
    requires
        0 <= p <= q < h.len(),
        0 <= k,
        h[q] == CR,
        forall|j: int| p <= j < q ==> #[trigger] h[j] != CR,
    ensures
        forall|m: RequestHead|
            #[trigger] wire_request_head(h, m) && k <= m.fields.len() && wire_tail(
                h.subrange(p, h.len() as int),
                m.fields.skip(k),
            ) ==> {
                &&& q == p ==> m.fields.len() == k && h.len() - p == 2
                &&& q > p ==> {
                    &&& k < m.fields.len()
                    &&& q + 4 <= h.len()
                    &&& h[q + 1] == LF
                    &&& wire_field_line(h.subrange(p, q), m.fields[k])
                    &&& wire_tail(h.subrange(q + 2, h.len() as int), m.fields.skip(k + 1))
                }
            },
{
    assert forall|m: RequestHead|
        #[trigger] wire_request_head(h, m) && k <= m.fields.len() && wire_tail(
            h.subrange(p, h.len() as int),
            m.fields.skip(k),
        ) implies {
        &&& q == p ==> m.fields.len() == k && h.len() - p == 2
        &&& q > p ==> {
            &&& k < m.fields.len()
            &&& q + 4 <= h.len()
            &&& h[q + 1] == LF
            &&& wire_field_line(h.subrange(p, q), m.fields[k])
            &&& wire_tail(h.subrange(q + 2, h.len() as int), m.fields.skip(k + 1))
        }
    } by {
        let t = h.subrange(p, h.len() as int);
        let fs = m.fields.skip(k);
        assert(t[q - p] == h[q]);
        assert forall|j: int| 0 <= j < q - p implies #[trigger] t[j] != CR by {
            assert(t[j] == h[p + j]);
        }
        lemma_tail_step(t, fs, q - p);
        if q > p {
            assert(t[q - p + 1] == h[q + 1]);
            assert(fs[0] == m.fields[k]);
            assert(t.subrange(0, q - p) =~= h.subrange(p, q));
            assert(t.subrange(q - p + 2, t.len() as int) =~= h.subrange(q + 2, h.len() as int));
            assert(fs.drop_first() =~= m.fields.skip(k + 1));
        }
    }
}

} // verus!
