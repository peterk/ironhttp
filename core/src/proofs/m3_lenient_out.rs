//! M3, T4: the lenient recipient reads the proxy's canonical output in exactly one way.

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
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_output::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient::*;

verus! {

/// The contents of the canonical field lines:  name ":" SP value
pub open spec fn field_contents(fs: Seq<Field>) -> Seq<Seq<u8>> {
    Seq::new(fs.len(), |i: int| fs[i].name + seq![COLON, SP] + fs[i].value)
}

/// The canonical request-line.
pub open spec fn canon_rl(h: RequestHead) -> Seq<u8> {
    h.method + seq![SP] + h.target + seq![SP] + http_version_1_1()
}

/// The contents of all lines of the canonical head.
pub open spec fn head_lines(h: RequestHead) -> Seq<Seq<u8>> {
    seq![canon_rl(h)] + field_contents(h.fields)
}

pub proof fn lemma_canon_sf(fs: Seq<Field>)
    ensures
        canon(field_contents(fs)) == serialize_fields(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_canon_sf(fs.drop_first());
        assert(field_contents(fs).drop_first() =~= field_contents(fs.drop_first()));
        assert(canon(field_contents(fs)) =~= serialize_fields(fs));
    }
}

pub proof fn lemma_head_lines(h: RequestHead)
    requires
        valid_request_head(h),
    ensures
        serialize_request_head(h) == canon(head_lines(h)) + crlf(),
        canon_lines(head_lines(h)),
        head_lines(h).drop_first() == field_contents(h.fields),
        field_contents(h.fields).len() == h.fields.len(),
        forall|i: int| 0 <= i < h.fields.len() ==> #[trigger] wire_field_line(field_contents(h.fields)[i], h.fields[i]),
{
    let ls = head_lines(h);
    let fc = field_contents(h.fields);
    lemma_canon_sf(h.fields);
    assert(ls[0] == canon_rl(h));
    assert(ls.drop_first() =~= fc);
    assert(serialize_request_head(h) =~= canon(ls) + crlf());
    assert(wire_request_line(canon_rl(h), h));
    lemma_request_line_facts(canon_rl(h), h);
    assert forall|i: int| 0 <= i < h.fields.len() implies #[trigger] wire_field_line(fc[i], h.fields[i]) by {
        let f = h.fields[i];
        assert(valid_field(f));
        let ows1 = seq![SP];
        let ows2 = Seq::<u8>::empty();
        assert(is_ows(ows1) && is_ows(ows2));
        assert(fc[i] =~= f.name + seq![COLON] + ows1 + f.value + ows2);
    }
    assert forall|i: int| 0 <= i < ls.len() implies (#[trigger] ls[i]).len() >= 1 && no_cr_lf(ls[i]) by {
        if i == 0 {
        } else {
            assert(ls[i] == fc[i - 1]);
            assert(wire_field_line(fc[i - 1], h.fields[i - 1]));
            lemma_field_line_facts(fc[i - 1], h.fields[i - 1]);
        }
    }
}

/// The lenient head read from the proxy's output is the canonical head.
pub proof fn lemma_head_read(h: RequestHead, hb: Seq<u8>, lines: Seq<Seq<u8>>, u: Seq<u8>)
    requires
        valid_request_head(h),
        lenient_head(hb, lines),
        pfx(hb, u),
        pfx(serialize_request_head(h), u),
    ensures
        hb == serialize_request_head(h),
        lines == head_lines(h),
{
    lemma_head_lines(h);
    let ls = head_lines(h);
    let (pre, empties, mid, end) = choose|pre: Seq<u8>, empties: Seq<Seq<u8>>, mid: Seq<u8>, end: Seq<u8>|
        hb == pre + mid + end && #[trigger] lenient_lines(pre, empties) && (forall|i: int|
            0 <= i < empties.len() ==> (#[trigger] empties[i]).len() == 0) && #[trigger] lenient_lines(mid, lines)
            && lines.len() >= 1 && (forall|i: int| 0 <= i < lines.len() ==> (#[trigger] lines[i]).len() >= 1)
            && #[trigger] lenient_line(end, Seq::empty());
    assert(hb =~= pre + (mid + end));
    lemma_pfx_split(pre, mid + end, u);
    assert(canon(ls) + crlf() =~= ls[0] + crlf() + (canon(ls.drop_first()) + crlf()));
    lemma_pfx_split(ls[0] + crlf(), canon(ls.drop_first()) + crlf(), u);
    assert(ls[0].len() >= 1 && no_cr_lf(ls[0]));
    lemma_no_empties(pre, empties, ls[0], u);
    assert(hb =~= mid + end);
    lemma_lines_canon(ls, lines, mid, end, u);
}

/// One emitted message: every lenient reading of a prefix of a stream that starts with it
/// is exactly it, with the forwarded content.
pub proof fn lemma_emit_canon_at(
    cfg: ProxyConfigView,
    xin: Seq<u8>,
    r: Request,
    o: Request,
    pieces: Seq<Seq<u8>>,
    x: Seq<u8>,
    d: Seq<u8>,
    u: Seq<u8>,
)
    requires
        proxy_config_wf(cfg),
        wire_request(xin, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
        lenient_request(x, d),
        pfx(x, u),
        pfx(emit_request(o, pieces, cfg.body_limits), u),
    ensures
        x == emit_request(o, pieces, cfg.body_limits),
        d == o.body,
{
    let bl = cfg.body_limits;
    lemma_forwarded(cfg, xin, r, o, pieces);
    let fr = request_framing(o.head, bl);
    let hh = serialize_request_head(o.head);
    let bo = serialize_body(fr, pieces, o.trailers);
    let e = emit_request(o, pieces, bl);
    assert(e == hh + bo);
    let (hb, bb, lines, f) = choose|hb: Seq<u8>, bb: Seq<u8>, lines: Seq<Seq<u8>>, f: Framing|
        x == hb + bb && #[trigger] lenient_head(hb, lines) && #[trigger] lenient_framing(lines.drop_first(), f)
            && #[trigger] lenient_body(f, bb, d);
    lemma_pfx_split(hb, bb, u);
    lemma_pfx_split(hh, bo, u);
    lemma_head_read(o.head, hb, lines, u);
    lemma_head_lines(o.head);
    lemma_lenient_framing_iff(field_contents(o.head.fields), o.head, bl, f);
    assert(f == fr);
    let u1 = skip(u, hh.len() as int);
    assert(pfx(bb, u1));
    assert(pfx(bo, u1));
    match fr {
        Framing::NoBody => {
            assert(bb.len() == 0 && d.len() == 0);
            assert(bo =~= bb);
            assert(concat(pieces).len() == 0);
            assert(d =~= o.body);
        },
        Framing::ContentLength(n) => {
            assert(bb.len() == n && d == bb);
            assert(bo == concat(pieces));
            assert(concat(pieces).len() == n);
            lemma_pfx_same(bb, bo, u1);
        },
        Framing::Chunked => {
            let (chunks, cb, ll, lc, tb, tls, end) = choose|
                chunks: Seq<Seq<u8>>,
                cb: Seq<u8>,
                ll: Seq<u8>,
                lc: Seq<u8>,
                tb: Seq<u8>,
                tls: Seq<Seq<u8>>,
                end: Seq<u8>,
            |
                bb == cb + ll + tb + end && #[trigger] lenient_chunks(cb, chunks) && d == concat(chunks)
                    && #[trigger] lenient_line(ll, lc) && lenient_size(lc, 0) && #[trigger] lenient_lines(tb, tls)
                    && (forall|i: int| 0 <= i < tls.len() ==> (#[trigger] tls[i]).len() >= 1) && #[trigger] lenient_line(
                    end,
                    Seq::empty(),
                );
            let sc = serialize_chunks(pieces);
            assert(o.trailers =~= Seq::<Field>::empty());
            assert(serialize_fields(o.trailers) =~= Seq::<u8>::empty());
            assert(bo =~= (sc + last_chunk()) + crlf());
            assert(bb =~= (cb + ll) + (tb + end));
            lemma_pfx_split(cb + ll, tb + end, u1);
            lemma_pfx_split(sc + last_chunk(), crlf(), u1);
            lemma_chunks_canon(pieces, cb, chunks, ll, lc, u1);
            let u2 = skip(u1, (cb + ll).len() as int);
            assert((cb + ll).len() == (sc + last_chunk()).len());
            lemma_pfx_split(tb, end, u2);
            lemma_no_lines_at_crlf(tb, tls, u2);
            assert(skip(u2, tb.len() as int) =~= u2);
            lemma_no_cr_lf_empty();
            assert(Seq::<u8>::empty() + crlf() =~= crlf());
            lemma_line_det(end, Seq::empty(), Seq::empty(), u2);
            assert(bb =~= bo);
        },
        Framing::Invalid => {},
    }
    assert(x =~= e);
}

/// `e` is read, by the lenient recipient, only as itself with content `body`.
pub open spec fn canon_msg(e: Seq<u8>, body: Seq<u8>) -> bool {
    &&& e.len() >= 1
    &&& forall|x: Seq<u8>, d: Seq<u8>, u: Seq<u8>|
        #![trigger lenient_request(x, d), pfx(x, u)]
        lenient_request(x, d) && pfx(x, u) && pfx(e, u) ==> x == e && d == body
}

pub proof fn lemma_emit_canon(cfg: ProxyConfigView, xin: Seq<u8>, r: Request, o: Request, pieces: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        wire_request(xin, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
    ensures
        canon_msg(emit_request(o, pieces, cfg.body_limits), o.body),
{
    let e = emit_request(o, pieces, cfg.body_limits);
    lemma_forwarded(cfg, xin, r, o, pieces);
    lemma_head_lines(o.head);
    assert(e.len() >= 1);
    assert forall|x: Seq<u8>, d: Seq<u8>, u: Seq<u8>|
        #![trigger lenient_request(x, d), pfx(x, u)]
        lenient_request(x, d) && pfx(x, u) && pfx(e, u) implies x == e && d == o.body by {
        lemma_emit_canon_at(cfg, xin, r, o, pieces, x, d, u);
    }
}

pub proof fn lemma_lenient_nonempty(x: Seq<u8>, d: Seq<u8>)
    requires
        lenient_request(x, d),
    ensures
        x.len() >= 1,
{
    let (hb, bb, lines, f) = choose|hb: Seq<u8>, bb: Seq<u8>, lines: Seq<Seq<u8>>, f: Framing|
        x == hb + bb && #[trigger] lenient_head(hb, lines) && #[trigger] lenient_framing(lines.drop_first(), f)
            && #[trigger] lenient_body(f, bb, d);
    let (pre, empties, mid, end) = choose|pre: Seq<u8>, empties: Seq<Seq<u8>>, mid: Seq<u8>, end: Seq<u8>|
        hb == pre + mid + end && #[trigger] lenient_lines(pre, empties) && (forall|i: int|
            0 <= i < empties.len() ==> (#[trigger] empties[i]).len() == 0) && #[trigger] lenient_lines(mid, lines)
            && lines.len() >= 1 && (forall|i: int| 0 <= i < lines.len() ==> (#[trigger] lines[i]).len() >= 1)
            && #[trigger] lenient_line(end, Seq::empty());
}

pub proof fn lemma_pfx_concat(a: Seq<u8>, b: Seq<u8>)
    ensures
        pfx(a, a + b),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == (a + b)[i] by {}
}

/// A stream of canonical messages has exactly one lenient reading.
pub proof fn lemma_lenient_stream(
    es: Seq<Seq<u8>>,
    bodies: Seq<Seq<u8>>,
    bs2: Seq<Seq<u8>>,
    bodies2: Seq<Seq<u8>>,
)
    requires
        es.len() == bodies.len(),
        forall|i: int| 0 <= i < es.len() ==> #[trigger] canon_msg(es[i], bodies[i]),
        lenient_messages(concat(es), bs2, bodies2),
    ensures
        bs2 == es,
        bodies2 == bodies,
    decreases es.len(),
{
    if es.len() == 0 {
        if bs2.len() > 0 {
            lemma_lenient_nonempty(bs2[0], bodies2[0]);
            crate::proofs::m3_stream::lemma_concat_cons(bs2);
            assert(false);
        }
        assert(bs2 =~= es);
        assert(bodies2 =~= bodies);
    } else {
        let s = concat(es);
        assert(canon_msg(es[0], bodies[0]));
        crate::proofs::m3_stream::lemma_concat_cons(es);
        if bs2.len() == 0 {
            assert(false);
        }
        crate::proofs::m3_stream::lemma_concat_cons(bs2);
        lemma_pfx_concat(es[0], concat(es.drop_first()));
        lemma_pfx_concat(bs2[0], concat(bs2.drop_first()));
        assert(lenient_request(bs2[0], bodies2[0]));
        assert(bs2[0] == es[0] && bodies2[0] == bodies[0]);
        let n = es[0].len() as int;
        assert(concat(es.drop_first()) =~= s.subrange(n, s.len() as int));
        assert(concat(bs2.drop_first()) =~= s.subrange(n, s.len() as int));
        let es2 = es.drop_first();
        let bd = bodies.drop_first();
        let b2 = bs2.drop_first();
        let bd2 = bodies2.drop_first();
        assert forall|i: int| 0 <= i < es2.len() implies #[trigger] canon_msg(es2[i], bd[i]) by {
            assert(es2[i] == es[i + 1]);
            assert(bd[i] == bodies[i + 1]);
        }
        assert forall|i: int| 0 <= i < b2.len() implies #[trigger] lenient_request(b2[i], bd2[i]) by {
            assert(b2[i] == bs2[i + 1]);
            assert(bd2[i] == bodies2[i + 1]);
        }
        lemma_lenient_stream(es2, bd, b2, bd2);
        assert(bs2 =~= es) by {
            assert forall|i: int| 0 <= i < bs2.len() implies bs2[i] == es[i] by {
                if i > 0 {
                    assert(bs2[i] == b2[i - 1]);
                    assert(es[i] == es2[i - 1]);
                }
            }
        }
        assert(bodies2 =~= bodies) by {
            assert forall|i: int| 0 <= i < bodies2.len() implies bodies2[i] == bodies[i] by {
                if i > 0 {
                    assert(bodies2[i] == bd2[i - 1]);
                    assert(bodies[i] == bd[i - 1]);
                }
            }
        }
    }
}

} // verus!
