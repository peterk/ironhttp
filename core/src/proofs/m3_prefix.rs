//! M3, T5: what the running proxy has written is a prefix of its output for any accepted
//! continuation of what it has consumed.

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
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m3_output::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_out::*;

verus! {

pub proof fn lemma_concat_append(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    ensures
        concat(a + b) == concat(a) + concat(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(concat(a) + concat(b) =~= concat(b));
    } else {
        lemma_concat_append(a.drop_first(), b);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        assert(concat(a + b) =~= concat(a) + concat(b));
    }
}

pub proof fn lemma_concat_one(b: Seq<u8>)
    ensures
        concat(seq![b]) == b,
{
    assert(seq![b][0] == b);
    assert(seq![b].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(seq![b].drop_first()) =~= Seq::<u8>::empty());
    assert(concat(seq![b]) =~= b);
}

pub proof fn lemma_serialize_chunks_push(ps: Seq<Seq<u8>>, q: Seq<u8>)
    ensures
        serialize_chunks(ps.push(q)) == serialize_chunks(ps) + serialize_chunk(q),
    decreases ps.len(),
{
    let ps2 = ps.push(q);
    if ps.len() == 0 {
        assert(ps2[0] == q);
        assert(ps2.drop_first() =~= Seq::<Seq<u8>>::empty());
        assert(serialize_chunks(ps2.drop_first()) =~= Seq::<u8>::empty());
        assert(serialize_chunks(ps) =~= Seq::<u8>::empty());
        assert(serialize_chunks(ps2) =~= serialize_chunks(ps) + serialize_chunk(q));
    } else {
        lemma_serialize_chunks_push(ps.drop_first(), q);
        assert(ps2[0] == ps[0]);
        assert(ps2.drop_first() =~= ps.drop_first().push(q));
        assert(serialize_chunks(ps2) =~= serialize_chunks(ps) + serialize_chunk(q));
    }
}

pub proof fn lemma_pfx_of_is_prefix(a: Seq<u8>, b: Seq<u8>)
    requires
        a.is_prefix_of(b),
    ensures
        pfx(a, b),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        assert(b.subrange(0, a.len() as int)[i] == b[i]);
    }
}

pub proof fn lemma_is_prefix_of_pfx(a: Seq<u8>, b: Seq<u8>)
    requires
        pfx(a, b),
    ensures
        a.is_prefix_of(b),
{
    assert(b.subrange(0, a.len() as int) =~= a);
}

/// Content-Length body in progress.
pub proof fn lemma_partial_cl(cfg: ProxyConfigView, r: Request, o: Request, y: Seq<u8>, bb: Seq<u8>, pb: Seq<u8>, bb2: Seq<u8>, u1: Seq<u8>) -> (ps: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        wire_request(y, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        request_framing(r.head, cfg.body_limits) is ContentLength,
        body_in_progress(request_framing(r.head, cfg.body_limits), cfg.body_limits, bb, pb),
        wire_body(request_framing(r.head, cfg.body_limits), cfg.body_limits, bb2, r.body, r.trailers),
        pfx(bb, u1),
        pfx(bb2, u1),
    ensures
        concat(ps) == r.body,
        pfx(serialize_request_head(o.head) + pb, emit_request(o, ps, cfg.body_limits)),
{
    let bl = cfg.body_limits;
    let f = request_framing(r.head, bl);
    let n = f->ContentLength_0;
    let ps0 = seq![r.body];
    lemma_concat_one(r.body);
    lemma_forwarded(cfg, y, r, o, ps0);
    let hh = serialize_request_head(o.head);
    assert(pb == bb && bb.len() < n);
    assert(bb2.len() == n && r.body == bb2);
    assert(serialize_body(f, ps0, o.trailers) == bb2);
    assert(pfx(bb, bb2)) by {
        assert forall|i: int| 0 <= i < bb.len() implies #[trigger] bb[i] == bb2[i] by {
            assert(bb[i] == u1[i]);
            assert(bb2[i] == u1[i]);
        }
    }
    assert(emit_request(o, ps0, bl) == hh + bb2);
    lemma_pfx_concat(hh, bb2);
    assert(skip(hh + bb2, hh.len() as int) =~= bb2);
    lemma_pfx_join(hh, pb, hh + bb2);
    ps0
}

/// Chunked body in progress.
/// (Own solver instance: the proof is sensitive to the module-level solver state.)
#[verifier::spinoff_prover]
pub proof fn lemma_partial_chunked(cfg: ProxyConfigView, r: Request, o: Request, y: Seq<u8>, bb: Seq<u8>, pb: Seq<u8>, bb2: Seq<u8>, u1: Seq<u8>) -> (ps: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        wire_request(y, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        request_framing(r.head, cfg.body_limits) is Chunked,
        body_in_progress(request_framing(r.head, cfg.body_limits), cfg.body_limits, bb, pb),
        wire_body(request_framing(r.head, cfg.body_limits), cfg.body_limits, bb2, r.body, r.trailers),
        pfx(bb, u1),
        pfx(bb2, u1),
    ensures
        concat(ps) == r.body,
        pfx(serialize_request_head(o.head) + pb, emit_request(o, ps, cfg.body_limits)),
{
    let bl = cfg.body_limits;
    let f = request_framing(r.head, bl);
    let ps = choose|ps: Seq<Seq<u8>>|
        pb == #[trigger] serialize_chunks(ps) && !has_complete_body_prefix(f, bl, bb) && can_still_complete(
            f,
            bl,
            bb,
        ) && data_is_committed(f, bl, BodyProgress { consumed: bb, data: concat(ps) });
    if bb2.len() <= bb.len() {
        assert(bb.subrange(0, bb2.len() as int) =~= bb2) by {
            assert forall|i: int| 0 <= i < bb2.len() implies bb.subrange(0, bb2.len() as int)[i] == #[trigger] bb2[i] by {
                assert(bb[i] == u1[i]);
                assert(bb2[i] == u1[i]);
            }
        }
        assert(wire_body(f, bl, bb.subrange(0, bb2.len() as int), r.body, r.trailers));
        assert(has_complete_body_prefix(f, bl, bb));
        assert(false);
    }
    let ext = bb2.subrange(bb.len() as int, bb2.len() as int);
    assert(bb + ext =~= bb2) by {
        assert forall|i: int| 0 <= i < bb.len() implies bb[i] == bb2[i] by {
            assert(bb[i] == u1[i]);
            assert(bb2[i] == u1[i]);
        }
    }
    assert(wire_body(f, bl, BodyProgress { consumed: bb, data: concat(ps) }.consumed + ext, r.body, r.trailers));
    let d0 = concat(ps);
    assert(d0.is_prefix_of(r.body));
    let rest = r.body.subrange(d0.len() as int, r.body.len() as int);
    assert(r.body.subrange(0, d0.len() as int) == d0);
    assert(d0 + rest =~= r.body);
    let ps2 = ps.push(rest);
    lemma_concat_push(ps, rest);
    lemma_serialize_chunks_push(ps, rest);
    lemma_forwarded(cfg, y, r, o, ps2);
    let hh = serialize_request_head(o.head);
    let tl = serialize_chunk(rest) + serialize_last_chunk(o.trailers);
    let bo = serialize_body(f, ps2, o.trailers);
    assert(bo == serialize_chunks(ps2) + serialize_last_chunk(o.trailers));
    assert(bo =~= pb + tl);
    assert(emit_request(o, ps2, bl) == hh + bo);
    assert(hh + bo =~= (hh + pb) + tl);
    lemma_pfx_concat(hh + pb, tl);
    ps2
}

/// The request in progress: some cutting of the content of its completion `r` makes the
/// octets already written a prefix of the forwarded spelling of `r`.
pub proof fn lemma_partial(cfg: ProxyConfigView, tail: Seq<u8>, partial: Seq<u8>, rr: Seq<u8>, y: Seq<u8>, r: Request, o: Request) -> (ps: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        partial_ok(tail, partial, cfg),
        wire_request(y, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        pfx(y, rr),
        pfx(tail, rr),
    ensures
        concat(ps) == r.body,
        pfx(partial, emit_request(o, ps, cfg.body_limits)),
{
    let bl = cfg.body_limits;
    let hl = cfg.head_limits;
    if tail.len() == 0 && partial.len() == 0 {
        lemma_concat_one(r.body);
        seq![r.body]
    } else {
        let (hb, bb, head, pb) = choose|hb: Seq<u8>, bb: Seq<u8>, head: RequestHead, pb: Seq<u8>|
            tail == hb + bb && #[trigger] accepts(hb, head, hl) && #[trigger] body_in_progress(
                request_framing(head, bl),
                bl,
                bb,
                pb,
            ) && (transform_request_head(head, cfg) matches Some(h2) && partial == serialize_request_head(h2) + pb);
        let (hb2, bb2) = choose|hb2: Seq<u8>, bb2: Seq<u8>|
            y == hb2 + bb2 && #[trigger] accepts(hb2, r.head, hl) && #[trigger] wire_body(
                request_framing(r.head, bl),
                bl,
                bb2,
                r.body,
                r.trailers,
            );
        lemma_pfx_split(hb, bb, rr);
        lemma_pfx_split(hb2, bb2, rr);
        lemma_same_head(hb, head, hb2, r.head, rr);
        let u1 = skip(rr, hb.len() as int);
        assert(pfx(bb, u1));
        assert(pfx(bb2, u1));
        let f = request_framing(head, bl);
        if f is ContentLength {
            lemma_partial_cl(cfg, r, o, y, bb, pb, bb2, u1)
        } else {
            lemma_partial_chunked(cfg, r, o, y, bb, pb, bb2, u1)
        }
    }
}

/// Two accepted heads read at the start of one stream are the same.
pub proof fn lemma_same_head(hb: Seq<u8>, m1: RequestHead, hb2: Seq<u8>, m2: RequestHead, rr: Seq<u8>)
    requires
        wire_request_head(hb, m1),
        wire_request_head(hb2, m2),
        pfx(hb, rr),
        pfx(hb2, rr),
    ensures
        hb == hb2,
        m1 == m2,
{
    crate::theorems::prove_thm_prefix_free();
    if hb.len() <= hb2.len() {
        assert(hb =~= hb2.subrange(0, hb.len() as int)) by {
            assert forall|k: int| 0 <= k < hb.len() implies hb[k] == hb2[k] by {
                assert(hb[k] == rr[k]);
                assert(hb2[k] == rr[k]);
            }
        }
        assert(hb.is_prefix_of(hb2));
    } else {
        assert(hb2 =~= hb.subrange(0, hb2.len() as int)) by {
            assert forall|k: int| 0 <= k < hb2.len() implies hb2[k] == hb[k] by {
                assert(hb[k] == rr[k]);
                assert(hb2[k] == rr[k]);
            }
        }
        assert(hb2.is_prefix_of(hb));
    }
    assert(hb == hb2);
    lemma_head_unique(hb, m1, m2);
}

/// T5, step 1: the complete requests consumed so far are the first requests of the stream.
pub proof fn lemma_t5_split(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    tail: Seq<u8>,
    ext: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
    outs2: Seq<Request>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        wire_messages(concat(bs) + tail + ext, bs2, reqs2, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs2, outs2, cfg),
    ensures
        bs.len() <= bs2.len(),
        concat(bs2.subrange(bs.len() as int, bs2.len() as int)) == tail + ext,
        forall|i: int| 0 <= i < bs.len() ==> reqs2[i] == reqs[i] && outs2[i] == outs[i],
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let s2 = a + tail + ext;
    let rr = tail + ext;
    assert(s2 =~= a + rr);
    lemma_wire_messages_loose(a, bs, reqs, hl, bl);
    lemma_wire_messages_loose(s2, bs2, reqs2, hl, bl);
    assert(a.is_prefix_of(s2)) by {
        assert(s2.subrange(0, a.len() as int) =~= a);
    }
    lemma_stream_prefix2(a, bs, reqs, bl, s2, bs2, reqs2, bl);
    let k = bs.len() as int;
    let n2 = bs2.len() as int;
    let bsb = bs2.subrange(k, n2);
    assert(bs2 =~= bs + bsb);
    lemma_concat_append(bs, bsb);
    assert(concat(bsb) =~= s2.subrange(a.len() as int, s2.len() as int));
    assert(concat(bsb) =~= rr);
    assert forall|i: int| 0 <= i < k implies reqs2[i] == reqs[i] && outs2[i] == outs[i] by {
        assert(reqs[i] == reqs2.subrange(0, k)[i]);
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
        assert(proxy_request(reqs2[i], cfg) == Some(outs2[i]));
    }
}

/// T5, step 2: the cutting of the request in progress.
pub proof fn lemma_t5_psk(
    cfg: ProxyConfigView,
    tail: Seq<u8>,
    partial: Seq<u8>,
    ext: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
    outs2: Seq<Request>,
    k: int,
) -> (psk: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        partial_ok(tail, partial, cfg),
        0 <= k <= bs2.len(),
        concat(bs2.subrange(k, bs2.len() as int)) == tail + ext,
        wire_messages(concat(bs2), bs2, reqs2, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs2, outs2, cfg),
    ensures
        k < bs2.len() ==> concat(psk) == reqs2[k].body && pfx(partial, emit_request(outs2[k], psk, cfg.body_limits)),
        k == bs2.len() ==> partial.len() == 0,
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let n2 = bs2.len() as int;
    let bsb = bs2.subrange(k, n2);
    if tail.len() == 0 && partial.len() == 0 {
        if k < n2 {
            lemma_concat_one(reqs2[k].body);
            seq![reqs2[k].body]
        } else {
            Seq::empty()
        }
    } else {
        let (hb, bb, head, pb) = choose|hb: Seq<u8>, bb: Seq<u8>, head: RequestHead, pb: Seq<u8>|
            tail == hb + bb && #[trigger] accepts(hb, head, hl) && #[trigger] body_in_progress(
                request_framing(head, bl),
                bl,
                bb,
                pb,
            ) && (transform_request_head(head, cfg) matches Some(h2) && partial == serialize_request_head(h2) + pb);
        lemma_head_shape(hb, head);
        if k >= n2 {
            assert(bsb =~= Seq::<Seq<u8>>::empty());
            assert(false);
        }
        lemma_concat_cons(bsb);
        assert(bsb[0] == bs2[k]);
        lemma_pfx_concat(bs2[k], concat(bsb.drop_first()));
        lemma_pfx_concat(tail, ext);
        assert(wire_request(bs2[k], reqs2[k], hl, bl));
        assert(proxy_request(reqs2[k], cfg) == Some(outs2[k]));
        lemma_partial(cfg, tail, partial, tail + ext, bs2[k], reqs2[k], outs2[k])
    }
}

/// T5, step 3: the pieces for the whole continuation.
pub proof fn lemma_t5_assemble(
    cfg: ProxyConfigView,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
    partial: Seq<u8>,
    reqs2: Seq<Request>,
    outs2: Seq<Request>,
    psk: Seq<Seq<u8>>,
) -> (pieces2: Seq<Seq<Seq<u8>>>)
    requires
        reqs.len() <= reqs2.len(),
        outs.len() == reqs.len(),
        outs2.len() == reqs2.len(),
        pieces_fit(reqs, pieces),
        forall|i: int| 0 <= i < reqs.len() ==> reqs2[i] == reqs[i] && outs2[i] == outs[i],
        reqs.len() < reqs2.len() ==> concat(psk) == reqs2[reqs.len() as int].body && pfx(
            partial,
            emit_request(outs2[reqs.len() as int], psk, cfg.body_limits),
        ),
        reqs.len() == reqs2.len() ==> partial.len() == 0,
    ensures
        pieces_fit(reqs2, pieces2),
        (concat(emits(outs, pieces, cfg.body_limits)) + partial).is_prefix_of(
            concat(emits(outs2, pieces2, cfg.body_limits)),
        ),
{
    let bl = cfg.body_limits;
    let k = reqs.len() as int;
    let n2 = reqs2.len() as int;
    let pieces2 = Seq::new(
        n2 as nat,
        |i: int|
            if i < k {
                pieces[i]
            } else if i == k {
                psk
            } else {
                seq![reqs2[i].body]
            },
    );
    assert forall|i: int| 0 <= i < reqs2.len() implies concat(#[trigger] pieces2[i]) == reqs2[i].body by {
        if i < k {
            assert(concat(pieces[i]) == reqs[i].body);
        } else if i > k {
            lemma_concat_one(reqs2[i].body);
        }
    }
    let e1 = emits(outs, pieces, bl);
    let e2 = emits(outs2, pieces2, bl);
    let e2b = e2.subrange(k, n2);
    assert(e2 =~= e1 + e2b) by {
        assert forall|i: int| 0 <= i < k implies e2[i] == e1[i] by {
            assert(outs2[i] == outs[i]);
            assert(pieces2[i] == pieces[i]);
        }
    }
    lemma_concat_append(e1, e2b);
    let ce1 = concat(e1);
    let cb = concat(e2b);
    assert(pfx(partial, cb)) by {
        if k < n2 {
            lemma_concat_cons(e2b);
            assert(e2b[0] == e2[k]);
            assert(e2[k] == emit_request(outs2[k], psk, bl));
            assert forall|i: int| 0 <= i < partial.len() implies #[trigger] partial[i] == cb[i] by {
                assert(partial[i] == e2b[0][i]);
                assert(cb[i] == e2b[0][i]);
            }
        }
    }
    lemma_pfx_concat(ce1, cb);
    assert(skip(ce1 + cb, ce1.len() as int) =~= cb);
    lemma_pfx_join(ce1, partial, ce1 + cb);
    lemma_is_prefix_of_pfx(ce1 + partial, concat(e2));
    pieces2
}

/// T5.
pub proof fn lemma_emitted_is_prefix(
    cfg: ProxyConfigView,
    consumed: Seq<u8>,
    emitted: Seq<u8>,
    ext: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
    outs2: Seq<Request>,
) -> (pieces2: Seq<Seq<Seq<u8>>>)
    requires
        proxy_config_wf(cfg),
        proxy_inv(consumed, emitted, cfg),
        wire_messages(consumed + ext, bs2, reqs2, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs2, outs2, cfg),
    ensures
        pieces_fit(reqs2, pieces2),
        emitted.is_prefix_of(concat(emits(outs2, pieces2, cfg.body_limits))),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let (bs, reqs, outs, pieces, tail, partial) = choose|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
        pieces: Seq<Seq<Seq<u8>>>, tail: Seq<u8>, partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, hl, bl) && #[trigger] proxy_maps(reqs, outs, cfg)
            && #[trigger] pieces_fit(reqs, pieces) && #[trigger] partial_ok(tail, partial, cfg) && consumed == concat(
            bs,
        ) + tail && emitted == concat(emits(outs, pieces, bl)) + partial && close_only_last(reqs) && (reqs.len()
            >= 1 && has_close(reqs.last().head) ==> tail.len() == 0);
    assert(consumed + ext =~= concat(bs) + tail + ext);
    lemma_t5_split(cfg, bs, reqs, outs, tail, ext, bs2, reqs2, outs2);
    let k = bs.len() as int;
    let psk = lemma_t5_psk(cfg, tail, partial, ext, bs2, reqs2, outs2, k);
    lemma_t5_assemble(cfg, reqs, outs, pieces, partial, reqs2, outs2, psk)
}

} // verus!
