//! M3: the lenient recipient's lines are determined by the octets. On the proxy's canonical
//! output (every line content free of CR and LF, every line ended by CR LF) there is exactly
//! one lenient reading of the line structure of a head and of a chunked body.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::proofs::numbers::*;

verus! {

/// `a` is a prefix of `u`, written positionally.
pub open spec fn pfx(a: Seq<u8>, u: Seq<u8>) -> bool {
    a.len() <= u.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == u[i]
}

/// The rest of `u` after `n` octets.
pub open spec fn skip(u: Seq<u8>, n: int) -> Seq<u8> {
    u.subrange(n, u.len() as int)
}

pub proof fn lemma_pfx_split(a: Seq<u8>, b: Seq<u8>, u: Seq<u8>)
    requires
        pfx(a + b, u),
    ensures
        pfx(a, u),
        pfx(b, skip(u, a.len() as int)),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == u[i] by {
        assert((a + b)[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == skip(u, a.len() as int)[i] by {
        assert((a + b)[a.len() + i] == b[i]);
    }
}

pub proof fn lemma_pfx_join(a: Seq<u8>, b: Seq<u8>, u: Seq<u8>)
    requires
        pfx(a, u),
        a.len() <= u.len(),
        pfx(b, skip(u, a.len() as int)),
    ensures
        pfx(a + b, u),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] (a + b)[i] == u[i] by {
        if i < a.len() {
            assert(a[i] == u[i]);
        } else {
            assert(b[i - a.len()] == skip(u, a.len() as int)[i - a.len()]);
        }
    }
}

/// Two prefixes of one sequence of the same length are equal.
pub proof fn lemma_pfx_same(a: Seq<u8>, b: Seq<u8>, u: Seq<u8>)
    requires
        pfx(a, u),
        pfx(b, u),
        a.len() == b.len(),
    ensures
        a == b,
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(a[i] == u[i]);
        assert(b[i] == u[i]);
    }
    assert(a =~= b);
}

pub proof fn lemma_pfx_skip(a: Seq<u8>, u: Seq<u8>, n: int)
    requires
        0 <= n <= u.len(),
        pfx(a, u),
        n <= a.len(),
    ensures
        pfx(a.subrange(n, a.len() as int), skip(u, n)),
{
    let b = a.subrange(n, a.len() as int);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == skip(u, n)[i] by {
        assert(b[i] == a[n + i]);
    }
}

pub proof fn lemma_skip_skip(u: Seq<u8>, n: int, m: int)
    requires
        0 <= n,
        0 <= m,
        n + m <= u.len(),
    ensures
        skip(skip(u, n), m) == skip(u, n + m),
{
    assert(skip(skip(u, n), m) =~= skip(u, n + m));
}

/// THE line lemma: a lenient line read where the octets hold `L` CR LF (with `L` free of CR
/// and LF) is exactly that line, with content `L`.
pub proof fn lemma_line_det(line: Seq<u8>, c: Seq<u8>, l: Seq<u8>, u: Seq<u8>)
    requires
        lenient_line(line, c),
        pfx(line, u),
        pfx(l + crlf(), u),
        no_cr_lf(l),
    ensures
        line == l + crlf(),
        c == l,
{
    let p = l.len() as int;
    let n = line.len() as int;
    assert((l + crlf())[p] == CR);
    assert((l + crlf())[p + 1] == LF);
    assert(u[p] == CR);
    assert(u[p + 1] == LF);
    assert forall|i: int| 0 <= i < p implies #[trigger] u[i] != CR && u[i] != LF by {
        assert((l + crlf())[i] == l[i]);
    }
    if line == c + seq![LF] {
        assert(line[n - 1] == LF);
        assert(u[n - 1] == LF);
        assert(n - 1 >= p + 1);
        if n - 1 == p + 1 {
            assert(c[p] == line[p]);
            assert(c.last() == c[p]);
            assert(false);
        } else {
            assert(c[p + 1] == line[p + 1]);
            assert(false);
        }
    } else {
        assert(line == c + crlf());
        assert(line[n - 1] == LF);
        assert(u[n - 1] == LF);
        assert(line[n - 2] == CR);
        assert(n - 1 >= p + 1);
        if n - 1 > p + 1 {
            if p + 1 == n - 2 {
                assert(false);
            } else {
                assert(c[p + 1] == line[p + 1]);
                assert(false);
            }
        }
        assert forall|i: int| 0 <= i < p implies c[i] == l[i] by {
            assert(c[i] == line[i]);
            assert((l + crlf())[i] == l[i]);
        }
        assert(c =~= l);
    }
}

/// Lines `L_0` CR LF `L_1` CR LF ...
pub open spec fn canon(ls: Seq<Seq<u8>>) -> Seq<u8>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::<u8>::empty()
    } else {
        ls[0] + crlf() + canon(ls.drop_first())
    }
}

pub open spec fn canon_lines(ls: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).len() >= 1 && no_cr_lf(ls[i])
}

pub proof fn lemma_no_cr_lf_empty()
    ensures
        no_cr_lf(Seq::<u8>::empty()),
{
}

/// A lenient line is not empty.
pub proof fn lemma_line_nonempty(line: Seq<u8>, c: Seq<u8>)
    requires
        lenient_line(line, c),
    ensures
        line.len() >= c.len() + 1,
{
}

/// The lines of a head: on canonical lines followed by an empty line, the lenient reading
/// of non-empty lines and then an empty line is exactly those lines.
pub proof fn lemma_lines_canon(ls: Seq<Seq<u8>>, lines: Seq<Seq<u8>>, mid: Seq<u8>, end: Seq<u8>, u: Seq<u8>)
    requires
        canon_lines(ls),
        lenient_lines(mid, lines),
        forall|i: int| 0 <= i < lines.len() ==> (#[trigger] lines[i]).len() >= 1,
        lenient_line(end, Seq::empty()),
        pfx(mid + end, u),
        pfx(canon(ls) + crlf(), u),
    ensures
        lines == ls,
        mid == canon(ls),
        end == crlf(),
    decreases lines.len(),
{
    lemma_no_cr_lf_empty();
    lemma_pfx_split(mid, end, u);
    if lines.len() == 0 {
        assert(mid.len() == 0);
        assert(mid + end =~= end);
        if ls.len() > 0 {
            assert(canon(ls) + crlf() =~= ls[0] + crlf() + (canon(ls.drop_first()) + crlf()));
            lemma_pfx_split(ls[0] + crlf(), canon(ls.drop_first()) + crlf(), u);
            assert(no_cr_lf(ls[0]));
            lemma_line_det(end, Seq::empty(), ls[0], u);
            assert(false);
        }
        assert(canon(ls) + crlf() =~= Seq::<u8>::empty() + crlf());
        lemma_line_det(end, Seq::empty(), Seq::empty(), u);
        assert(lines =~= ls);
        assert(mid =~= canon(ls));
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            mid == #[trigger] (line + rest) && lenient_line(line, lines[0]) && lenient_lines(rest, lines.drop_first());
        assert(lines[0].len() >= 1);
        assert(mid + end =~= line + (rest + end));
        lemma_pfx_split(line, rest + end, u);
        if ls.len() == 0 {
            assert(canon(ls) + crlf() =~= Seq::<u8>::empty() + crlf());
            lemma_line_det(line, lines[0], Seq::empty(), u);
            assert(false);
        }
        let l0 = ls[0];
        let ls2 = ls.drop_first();
        assert(canon(ls) + crlf() =~= l0 + crlf() + (canon(ls2) + crlf()));
        lemma_pfx_split(l0 + crlf(), canon(ls2) + crlf(), u);
        assert(no_cr_lf(l0));
        lemma_line_det(line, lines[0], l0, u);
        let n = line.len() as int;
        assert forall|i: int| 0 <= i < ls2.len() implies (#[trigger] ls2[i]).len() >= 1 && no_cr_lf(ls2[i]) by {
            assert(ls2[i] == ls[i + 1]);
        }
        assert forall|i: int| 0 <= i < lines.drop_first().len() implies (#[trigger] lines.drop_first()[i]).len() >= 1 by {
            assert(lines.drop_first()[i] == lines[i + 1]);
        }
        lemma_lines_canon(ls2, lines.drop_first(), rest, end, skip(u, n));
        assert(lines =~= ls) by {
            assert forall|i: int| 0 <= i < lines.len() implies lines[i] == ls[i] by {
                if i > 0 {
                    assert(lines[i] == lines.drop_first()[i - 1]);
                    assert(ls[i] == ls2[i - 1]);
                }
            }
        }
        assert(mid =~= canon(ls));
    }
}

/// No empty lines can be read where a canonical non-empty line starts.
pub proof fn lemma_no_empties(pre: Seq<u8>, empties: Seq<Seq<u8>>, l0: Seq<u8>, u: Seq<u8>)
    requires
        lenient_lines(pre, empties),
        forall|i: int| 0 <= i < empties.len() ==> (#[trigger] empties[i]).len() == 0,
        pfx(pre, u),
        pfx(l0 + crlf(), u),
        l0.len() >= 1,
        no_cr_lf(l0),
    ensures
        pre.len() == 0,
        empties.len() == 0,
{
    if empties.len() > 0 {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            pre == #[trigger] (line + rest) && lenient_line(line, empties[0]) && lenient_lines(
                rest,
                empties.drop_first(),
            );
        lemma_pfx_split(line, rest, u);
        assert(empties[0].len() == 0);
        lemma_line_det(line, empties[0], l0, u);
        assert(false);
    }
}

/// No non-empty lines can be read where the octets hold CR LF.
pub proof fn lemma_no_lines_at_crlf(tb: Seq<u8>, tls: Seq<Seq<u8>>, u: Seq<u8>)
    requires
        lenient_lines(tb, tls),
        forall|i: int| 0 <= i < tls.len() ==> (#[trigger] tls[i]).len() >= 1,
        pfx(tb, u),
        pfx(crlf(), u),
    ensures
        tb.len() == 0,
        tls.len() == 0,
{
    lemma_no_cr_lf_empty();
    if tls.len() > 0 {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            tb == #[trigger] (line + rest) && lenient_line(line, tls[0]) && lenient_lines(rest, tls.drop_first());
        lemma_pfx_split(line, rest, u);
        assert(Seq::<u8>::empty() + crlf() =~= crlf());
        assert(tls[0].len() >= 1);
        lemma_line_det(line, tls[0], Seq::empty(), u);
        assert(false);
    }
}

// ------------------------------------------------------------------ chunked

/// A lenient size whose content is all hex digits reads all of them.
pub proof fn lemma_size_full(c: Seq<u8>, n: nat)
    requires
        lenient_size(c, n),
        all_hexdig(c),
    ensures
        n == hex_value(c),
{
    let k = choose|k: int|
        1 <= k <= c.len() && #[trigger] all_hexdig(c.subrange(0, k)) && (k < c.len() ==> !is_hexdig(c[k]))
            && hex_value(c.subrange(0, k)) == n;
    if k < c.len() {
        assert(is_hexdig(c[k]));
    }
    assert(c.subrange(0, k) =~= c);
}

pub proof fn lemma_hex_line(n: nat)
    ensures
        no_cr_lf(hex_digits(n)),
        all_hexdig(hex_digits(n)),
        hex_value(hex_digits(n)) == n,
        hex_digits(n).len() >= 1,
{
    lemma_hex_digits(n);
    assert forall|k: int| 0 <= k < hex_digits(n).len() implies #[trigger] hex_digits(n)[k] != CR && hex_digits(n)[k]
        != LF by {
        assert(is_hexdig(hex_digits(n)[k]));
    }
}

pub proof fn lemma_zero_is_hex()
    ensures
        hex_digits(0) == seq![0x30u8],
        last_chunk() == seq![0x30u8] + crlf(),
{
    assert(hexdig_of(0) == 0x30u8);
    assert(last_chunk() =~= seq![0x30u8] + crlf());
}

/// The chunks of a canonical chunked body: the lenient reading of chunks followed by a size
/// line of value 0 is exactly the canonical chunks, then the canonical last-chunk.
pub proof fn lemma_chunks_canon(
    pieces: Seq<Seq<u8>>,
    cb: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    ll: Seq<u8>,
    lc: Seq<u8>,
    u: Seq<u8>,
)
    requires
        lenient_chunks(cb, chunks),
        lenient_line(ll, lc),
        lenient_size(lc, 0),
        pfx(cb + ll, u),
        pfx(serialize_chunks(pieces) + last_chunk(), u),
    ensures
        cb == serialize_chunks(pieces),
        concat(chunks) == concat(pieces),
        ll == last_chunk(),
    decreases pieces.len(),
{
    lemma_zero_is_hex();
    lemma_hex_line(0);
    lemma_pfx_split(cb, ll, u);
    if pieces.len() == 0 {
        assert(serialize_chunks(pieces) + last_chunk() =~= last_chunk());
        if chunks.len() > 0 {
            let (sl, sc, el, rest) = choose|sl: Seq<u8>, sc: Seq<u8>, el: Seq<u8>, rest: Seq<u8>|
                cb == #[trigger] (sl + chunks[0] + el + rest) && #[trigger] lenient_line(sl, sc) && lenient_size(
                    sc,
                    chunks[0].len(),
                ) && chunks[0].len() >= 1 && lenient_line(el, Seq::empty()) && lenient_chunks(rest, chunks.drop_first());
            assert(cb =~= sl + (chunks[0] + el + rest));
            lemma_pfx_split(sl, chunks[0] + el + rest, u);
            lemma_line_det(sl, sc, hex_digits(0), u);
            lemma_size_full(sc, chunks[0].len());
            assert(false);
        }
        assert(cb.len() == 0);
        assert(cb + ll =~= ll);
        lemma_line_det(ll, lc, hex_digits(0), u);
        assert(cb =~= serialize_chunks(pieces));
        assert(concat(chunks) =~= concat(pieces));
    } else if pieces[0].len() == 0 {
        let rest_p = pieces.drop_first();
        assert(serialize_chunks(pieces) =~= serialize_chunks(rest_p));
        lemma_chunks_canon(rest_p, cb, chunks, ll, lc, u);
        assert(concat(pieces) =~= concat(rest_p));
    } else {
        let q = pieces[0];
        let rest_p = pieces.drop_first();
        let h = hex_digits(q.len());
        lemma_hex_line(q.len());
        let canon_rest = serialize_chunks(rest_p) + last_chunk();
        assert(serialize_chunks(pieces) + last_chunk() =~= h + crlf() + (q + crlf() + canon_rest));
        lemma_pfx_split(h + crlf(), q + crlf() + canon_rest, u);
        if chunks.len() == 0 {
            assert(cb.len() == 0);
            assert(cb + ll =~= ll);
            lemma_line_det(ll, lc, h, u);
            lemma_size_full(lc, 0);
            assert(false);
        }
        let (sl, sc, el, rest) = choose|sl: Seq<u8>, sc: Seq<u8>, el: Seq<u8>, rest: Seq<u8>|
            cb == #[trigger] (sl + chunks[0] + el + rest) && #[trigger] lenient_line(sl, sc) && lenient_size(
                sc,
                chunks[0].len(),
            ) && chunks[0].len() >= 1 && lenient_line(el, Seq::empty()) && lenient_chunks(rest, chunks.drop_first());
        let c0 = chunks[0];
        assert(cb + ll =~= sl + (c0 + (el + (rest + ll))));
        lemma_pfx_split(sl, c0 + (el + (rest + ll)), u);
        lemma_line_det(sl, sc, h, u);
        lemma_size_full(sc, c0.len());
        let n1 = sl.len() as int;
        let u1 = skip(u, n1);
        // the data
        lemma_pfx_split(c0, el + (rest + ll), u1);
        assert((h + crlf()).len() == n1);
        assert(q + crlf() + canon_rest =~= q + (crlf() + canon_rest));
        lemma_pfx_split(q, crlf() + canon_rest, u1);
        lemma_pfx_same(c0, q, u1);
        // the CR LF after the data
        let u2 = skip(u1, q.len() as int);
        lemma_pfx_split(el, rest + ll, u2);
        assert(crlf() + canon_rest =~= Seq::<u8>::empty() + crlf() + canon_rest);
        lemma_pfx_split(crlf(), canon_rest, u2);
        assert(Seq::<u8>::empty() + crlf() =~= crlf());
        lemma_no_cr_lf_empty();
        lemma_line_det(el, Seq::empty(), Seq::empty(), u2);
        // the rest
        let u3 = skip(u2, 2);
        lemma_pfx_split(crlf(), canon_rest, u2);
        lemma_pfx_split(rest, ll, u3);
        lemma_chunks_canon(rest_p, rest, chunks.drop_first(), ll, lc, u3);
        assert(cb =~= serialize_chunks(pieces));
        assert(concat(chunks) =~= concat(pieces));
    }
}

} // verus!
