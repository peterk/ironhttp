//! M3 exec support: lemmas used by the request-side proxy state machine
//! (`proxy::machine`): growing the stream of complete requests, the start of a chunked body,
//! "Rejected is justified" (`nothing_more_accepted`), "not ended by close", and the
//! amplification bound.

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
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m3_prefix::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_lines::*;

verus! {

// ------------------------------------------------------------------ growing the stream

pub proof fn lemma_emits_push(outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>, o: Request, ps: Seq<Seq<u8>>, bl: BodyLimits)
    requires
        outs.len() == pieces.len(),
    ensures
        concat(emits(outs.push(o), pieces.push(ps), bl)) == concat(emits(outs, pieces, bl)) + emit_request(o, ps, bl),
{
    assert(emits(outs.push(o), pieces.push(ps), bl) =~= emits(outs, pieces, bl).push(emit_request(o, ps, bl)));
    lemma_concat_push(emits(outs, pieces, bl), emit_request(o, ps, bl));
}

/// One more complete, forwarded request.
pub proof fn lemma_append_request(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
    b: Seq<u8>,
    r: Request,
    o: Request,
    ps: Seq<Seq<u8>>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        pieces_fit(reqs, pieces),
        wire_request(b, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(ps) == r.body,
    ensures
        wire_messages(concat(bs.push(b)), bs.push(b), reqs.push(r), cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs.push(r), outs.push(o), cfg),
        pieces_fit(reqs.push(r), pieces.push(ps)),
        concat(bs.push(b)) == concat(bs) + b,
        concat(emits(outs.push(o), pieces.push(ps), cfg.body_limits)) == concat(emits(outs, pieces, cfg.body_limits))
            + emit_request(o, ps, cfg.body_limits),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    lemma_concat_push(bs, b);
    let bs2 = bs.push(b);
    let reqs2 = reqs.push(r);
    let outs2 = outs.push(o);
    let pieces2 = pieces.push(ps);
    assert forall|i: int| 0 <= i < bs2.len() implies #[trigger] wire_request(bs2[i], reqs2[i], hl, bl) by {
        if i < bs.len() {
            assert(bs2[i] == bs[i]);
            assert(reqs2[i] == reqs[i]);
        }
    }
    assert forall|i: int| 0 <= i < reqs2.len() implies #[trigger] proxy_request(reqs2[i], cfg) == Some(outs2[i]) by {
        if i < reqs.len() {
            assert(reqs2[i] == reqs[i]);
            assert(outs2[i] == outs[i]);
        }
    }
    assert forall|i: int| 0 <= i < reqs2.len() implies concat(#[trigger] pieces2[i]) == reqs2[i].body by {
        if i < reqs.len() {
            assert(reqs2[i] == reqs[i]);
            assert(pieces2[i] == pieces[i]);
        }
    }
    lemma_emits_push(outs, pieces, o, ps, bl);
}

pub proof fn lemma_wire_request_intro(hb: Seq<u8>, bb: Seq<u8>, r: Request, hl: Limits, bl: BodyLimits)
    requires
        accepts(hb, r.head, hl),
        wire_body(request_framing(r.head, bl), bl, bb, r.body, r.trailers),
    ensures
        wire_request(hb + bb, r, hl, bl),
{
}

// ------------------------------------------------------------------ bodies

/// A fresh chunked body: nothing consumed is not yet a body, can still become one, and the
/// (empty) content handed out is committed.
pub proof fn lemma_chunked_start(bl: BodyLimits)
    requires
        body_limits_wf(bl),
    ensures
        !has_complete_body_prefix(Framing::Chunked, bl, Seq::<u8>::empty()),
        can_still_complete(Framing::Chunked, bl, Seq::<u8>::empty()),
        data_is_committed(
            Framing::Chunked,
            bl,
            BodyProgress { consumed: Seq::<u8>::empty(), data: Seq::<u8>::empty() },
        ),
{
    let e = Seq::<u8>::empty();
    assert forall|n: int, body: Seq<u8>, trailers: Seq<Field>|
        0 <= n <= e.len() implies !#[trigger] wire_body(Framing::Chunked, bl, e.subrange(0, n), body, trailers) by {
        if wire_body(Framing::Chunked, bl, e.subrange(0, n), body, trailers) {
            let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
                e.subrange(0, n) == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks)
                    && #[trigger] wire_field_lines(tb, trailers) && body == concat(chunks) && body.len()
                    <= bl.max_content_length && tb.len() + 2 <= bl.max_trailer_len && trailers.len()
                    <= bl.max_trailer_fields;
            assert((cb + last_chunk() + tb + crlf()).len() >= 3);
        }
    }
    let ext = last_chunk() + crlf();
    let ch = Seq::<Seq<u8>>::empty();
    let ft = Seq::<Field>::empty();
    assert(ext =~= e + last_chunk() + e + crlf());
    assert(concat(ch) =~= e);
    assert(wire_chunks(e, ch));
    assert(wire_field_lines(e, ft));
    assert(wire_chunked_body(ext, e, ft, bl));
    assert((e + ext).subrange(0, 5) =~= ext);
    assert(wire_body(Framing::Chunked, bl, (e + ext).subrange(0, 5), e, ft));
    assert(has_complete_body_prefix(Framing::Chunked, bl, e + ext));
    assert forall|x: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>|
        #[trigger] wire_body(Framing::Chunked, bl, e + x, body, trailers) implies e.is_prefix_of(body) by {
        assert(body.subrange(0, 0) =~= e);
    }
}

/// A Content-Length body shorter than its length has no complete prefix.
pub proof fn lemma_cl_incomplete(n: nat, bl: BodyLimits, bb: Seq<u8>)
    requires
        bb.len() < n,
    ensures
        !has_complete_body_prefix(Framing::ContentLength(n), bl, bb),
{
}

pub proof fn lemma_wire_chunks_len(cb: Seq<u8>, chunks: Seq<Seq<u8>>)
    requires
        wire_chunks(cb, chunks),
    ensures
        cb.len() >= concat(chunks).len(),
    decreases chunks.len(),
{
    if chunks.len() > 0 {
        let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
            cb == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
        lemma_wire_chunks_len(rest, chunks.drop_first());
    }
}

/// A chunked body is at least 5 octets longer than its content.
pub proof fn lemma_chunked_body_len(bb: Seq<u8>, d: Seq<u8>, t: Seq<Field>, bl: BodyLimits)
    requires
        wire_body(Framing::Chunked, bl, bb, d, t),
    ensures
        bb.len() >= d.len() + 5,
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        bb == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && d.len() <= bl.max_content_length && tb.len() + 2 <= bl.max_trailer_len
            && t.len() <= bl.max_trailer_fields;
    lemma_wire_chunks_len(cb, chunks);
}

// ------------------------------------------------------------------ amplification

pub proof fn lemma_hex_len(n: nat)
    requires
        n >= 1,
    ensures
        hex_digits(n).len() <= n,
    decreases n,
{
    if n >= 16 {
        lemma_hex_len(n / 16);
    }
}

/// One canonical chunk is at most 6 octets per content octet.
pub proof fn lemma_chunk_len(d: Seq<u8>)
    ensures
        serialize_chunk(d).len() <= 6 * d.len(),
{
    if d.len() > 0 {
        lemma_hex_len(d.len());
    }
}

pub proof fn lemma_sf_min(fs: Seq<Field>)
    ensures
        serialize_fields(fs).len() >= 4 * fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_sf_min(fs.drop_first());
    }
}

/// The forwarded head is at most 8 + pseudonym-length octets per received head octet.
pub proof fn lemma_head_amp(cfg: ProxyConfigView, hb: Seq<u8>, h: RequestHead, h2: RequestHead)
    requires
        proxy_config_wf(cfg),
        accepts(hb, h, cfg.head_limits),
        transform_request_head(h, cfg) == Some(h2),
    ensures
        serialize_request_head(h2).len() <= (8 + cfg.pseudonym.len()) * hb.len(),
        hb.len() >= 14,
{
    let bl = cfg.body_limits;
    let p = cfg.pseudonym.len() as int;
    lemma_in_head(hb, h, cfg.head_limits);
    lemma_sf_min(h.fields);
    lemma_origin_target(h.target);
    lemma_name_lengths();
    lemma_version_literal();
    let all = h.fields;
    let k = kept_fields(all, all);
    let fr = request_framing(h, bl);
    let frs = framing_fields(fr);
    let via = via_field(cfg);
    assert(h2.fields == k + frs + seq![via]);
    lemma_sf_append(k + frs, seq![via]);
    lemma_sf_append(k, frs);
    lemma_sf_one(via);
    lemma_sf_kept_len(all, all);
    assert(via.value.len() == 4 + p);
    match fr {
        Framing::ContentLength(n) => {
            lemma_pow10_20();
            lemma_decimal_digits_len(n, 20);
            lemma_sf_one(Field { name: name_content_length(), value: decimal_digits(n) });
        },
        Framing::Chunked => {
            lemma_sf_one(Field { name: name_transfer_encoding(), value: coding_chunked() });
        },
        _ => {
            assert(serialize_fields(frs).len() == 0);
        },
    }
    assert(serialize_fields(frs).len() <= 38);
    let ob = serialize_request_head(h2);
    assert(ob.len() == h.method.len() + origin_target(h.target).len() + 14 + serialize_fields(h2.fields).len());
    let hbl = hb.len() as int;
    assert(ob.len() <= 2 * hbl + 49 + p);
    assert(hbl >= 14);
    assert((8 + p) * hbl >= 2 * hbl + 49 + p) by (nonlinear_arith)
        requires
            hbl >= 14,
            p >= 0,
    ;
}

pub proof fn lemma_amp_add(k: int, a: int, b: int, ea: int, eb: int)
    requires
        ea <= k * a,
        eb <= k * b,
    ensures
        ea + eb <= k * (a + b),
{
    assert(k * (a + b) == k * a + k * b) by (nonlinear_arith);
}

pub proof fn lemma_amp_le(k: int, a: int, c: int)
    requires
        k >= c,
        a >= 0,
    ensures
        c * a <= k * a,
{
    assert(c * a <= k * a) by (nonlinear_arith)
        requires
            k >= c,
            a >= 0,
    ;
}

// ------------------------------------------------------------------ prefixes

pub proof fn lemma_pfx_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        pfx(a, b),
        pfx(b, c),
    ensures
        pfx(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == c[i] by {
        assert(a[i] == b[i]);
        assert(b[i] == c[i]);
    }
}

/// The extension of `seen` that `p` agrees with, when one is a prefix of the other.
pub open spec fn ext_of(seen: Seq<u8>, p: Seq<u8>) -> Seq<u8> {
    if p.len() > seen.len() {
        p.subrange(seen.len() as int, p.len() as int)
    } else {
        Seq::<u8>::empty()
    }
}

pub proof fn lemma_ext_of(seen: Seq<u8>, p: Seq<u8>)
    requires
        p.is_prefix_of(seen) || seen.is_prefix_of(p),
    ensures
        pfx(p, seen + ext_of(seen, p)),
{
    let u = seen + ext_of(seen, p);
    if p.len() > seen.len() {
        lemma_pfx_of_is_prefix(seen, p);
        assert(u =~= p);
    } else {
        if seen.is_prefix_of(p) {
            assert(p =~= seen);
        }
        lemma_pfx_of_is_prefix(p, seen);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == u[i] by {
            assert(p[i] == seen[i]);
        }
    }
}

/// The next request of a longer stream starts right after the complete requests `bs`.
pub proof fn lemma_next_request(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    p: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        wire_messages(p, bs2, reqs2, cfg.head_limits, cfg.body_limits),
        pfx(concat(bs), p),
        p.len() > concat(bs).len(),
    ensures
        bs.len() < bs2.len(),
        wire_request(bs2[bs.len() as int], reqs2[bs.len() as int], cfg.head_limits, cfg.body_limits),
        pfx(bs2[bs.len() as int], skip(p, concat(bs).len() as int)),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    lemma_wire_messages_loose(a, bs, reqs, hl, bl);
    lemma_wire_messages_loose(p, bs2, reqs2, hl, bl);
    lemma_is_prefix_of_pfx(a, p);
    lemma_stream_prefix2(a, bs, reqs, bl, p, bs2, reqs2, bl);
    let k = bs.len() as int;
    let rest = bs2.subrange(k, bs2.len() as int);
    assert(bs2 =~= bs + rest);
    lemma_concat_append(bs, rest);
    assert(concat(rest) =~= skip(p, a.len() as int));
    if rest.len() == 0 {
        assert(concat(rest) =~= Seq::<u8>::empty());
        assert(false);
    }
    lemma_concat_cons(rest);
    assert(rest[0] == bs2[k]);
    assert(pfx(rest[0], concat(rest))) by {
        assert forall|i: int| 0 <= i < rest[0].len() implies #[trigger] rest[0][i] == concat(rest)[i] by {}
    }
}

/// A request read where an accepted head `hb` starts has that head, and its body is a
/// complete body at the start of what follows the head.
pub proof fn lemma_req_at(hl: Limits, bl: BodyLimits, hb: Seq<u8>, head: RequestHead, y: Seq<u8>, r: Request, u: Seq<u8>)
    requires
        accepts(hb, head, hl),
        wire_request(y, r, hl, bl),
        pfx(hb, u),
        pfx(y, u),
    ensures
        r.head == head,
        has_complete_body_prefix(request_framing(head, bl), bl, skip(u, hb.len() as int)),
{
    let (hb2, bb2) = choose|hb2: Seq<u8>, bb2: Seq<u8>|
        y == hb2 + bb2 && #[trigger] accepts(hb2, r.head, hl) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb2,
            r.body,
            r.trailers,
        );
    lemma_pfx_split(hb2, bb2, u);
    lemma_same_head(hb, head, hb2, r.head, u);
    let w = skip(u, hb.len() as int);
    let n = bb2.len() as int;
    assert(w.subrange(0, n) =~= bb2) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] w.subrange(0, n)[i] == bb2[i] by {
            assert(bb2[i] == w[i]);
        }
    }
    assert(wire_body(request_framing(head, bl), bl, w.subrange(0, n), r.body, r.trailers));
}

// ------------------------------------------------------------------ Rejected is justified

/// Parser Reject at the start of a request.
pub proof fn lemma_reject_head(cfg: ProxyConfigView, bs: Seq<Seq<u8>>, reqs: Seq<Request>, input: Seq<u8>)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(input + ext, cfg.head_limits),
    ensures
        nothing_more_accepted(concat(bs) + input, concat(bs).len(), cfg),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let seen = a + input;
    let k0 = a.len() as int;
    assert forall|p: Seq<u8>, bs2: Seq<Seq<u8>>, reqs2: Seq<Request>, outs2: Seq<Request>|
        #[trigger] wire_messages(p, bs2, reqs2, hl, bl) && #[trigger] proxy_maps(reqs2, outs2, cfg) && (
        p.is_prefix_of(seen) || seen.is_prefix_of(p)) implies p.len() <= k0 by {
        if p.len() > k0 {
            let ext = ext_of(seen, p);
            lemma_ext_of(seen, p);
            let u = seen + ext;
            assert(pfx(a, p)) by {
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == p[i] by {
                    assert(a[i] == u[i]);
                }
            }
            lemma_next_request(cfg, bs, reqs, p, bs2, reqs2);
            let k = bs.len() as int;
            let y = bs2[k];
            let r = reqs2[k];
            lemma_pfx_skip(p, u, k0);
            assert(skip(u, k0) =~= input + ext);
            lemma_pfx_trans(y, skip(p, k0), input + ext);
            let (hb2, bb2) = choose|hb2: Seq<u8>, bb2: Seq<u8>|
                y == hb2 + bb2 && #[trigger] accepts(hb2, r.head, hl) && #[trigger] wire_body(
                    request_framing(r.head, bl),
                    bl,
                    bb2,
                    r.body,
                    r.trailers,
                );
            lemma_pfx_split(hb2, bb2, input + ext);
            let w = input + ext;
            assert(w.subrange(0, hb2.len() as int) =~= hb2) by {
                assert forall|i: int| 0 <= i < hb2.len() implies #[trigger] w.subrange(0, hb2.len() as int)[i]
                    == hb2[i] by {
                    assert(hb2[i] == w[i]);
                }
            }
            assert(accepts(w.subrange(0, hb2.len() as int), r.head, hl));
            assert(has_accepted_prefix(w, hl));
        }
    }
}

/// A complete, accepted head that the proxy does not forward.
pub proof fn lemma_reject_transform(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    input: Seq<u8>,
    hb: Seq<u8>,
    head: RequestHead,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        accepts(hb, head, cfg.head_limits),
        pfx(hb, input),
        transform_request_head(head, cfg) is None,
    ensures
        nothing_more_accepted(concat(bs) + input, concat(bs).len(), cfg),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let seen = a + input;
    let k0 = a.len() as int;
    assert forall|p: Seq<u8>, bs2: Seq<Seq<u8>>, reqs2: Seq<Request>, outs2: Seq<Request>|
        #[trigger] wire_messages(p, bs2, reqs2, hl, bl) && #[trigger] proxy_maps(reqs2, outs2, cfg) && (
        p.is_prefix_of(seen) || seen.is_prefix_of(p)) implies p.len() <= k0 by {
        if p.len() > k0 {
            let ext = ext_of(seen, p);
            lemma_ext_of(seen, p);
            let u = seen + ext;
            assert(pfx(a, p)) by {
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == p[i] by {
                    assert(a[i] == u[i]);
                }
            }
            lemma_next_request(cfg, bs, reqs, p, bs2, reqs2);
            let k = bs.len() as int;
            let y = bs2[k];
            let r = reqs2[k];
            lemma_pfx_skip(p, u, k0);
            let w = input + ext;
            assert(skip(u, k0) =~= w);
            lemma_pfx_trans(y, skip(p, k0), w);
            assert(pfx(hb, w)) by {
                assert forall|i: int| 0 <= i < hb.len() implies #[trigger] hb[i] == w[i] by {
                    assert(hb[i] == input[i]);
                }
            }
            lemma_req_at(hl, bl, hb, head, y, r, w);
            assert(proxy_request(reqs2[k], cfg) == Some(outs2[k]));
        }
    }
}

/// The body decoder rejected what follows an accepted head `hb` and body octets `bb`.
pub proof fn lemma_reject_body(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    hb: Seq<u8>,
    bb: Seq<u8>,
    head: RequestHead,
    input: Seq<u8>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        accepts(hb, head, cfg.head_limits),
        forall|ext: Seq<u8>|
            !#[trigger] has_complete_body_prefix(
                request_framing(head, cfg.body_limits),
                cfg.body_limits,
                bb + input + ext,
            ),
    ensures
        nothing_more_accepted(concat(bs) + (hb + bb) + input, (concat(bs) + (hb + bb)).len(), cfg),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let seen = a + (hb + bb) + input;
    let k0 = a.len() as int;
    assert forall|p: Seq<u8>, bs2: Seq<Seq<u8>>, reqs2: Seq<Request>, outs2: Seq<Request>|
        #[trigger] wire_messages(p, bs2, reqs2, hl, bl) && #[trigger] proxy_maps(reqs2, outs2, cfg) && (
        p.is_prefix_of(seen) || seen.is_prefix_of(p)) implies p.len() <= (a + (hb + bb)).len() by {
        if p.len() > k0 {
            let ext = ext_of(seen, p);
            lemma_ext_of(seen, p);
            let u = seen + ext;
            assert(pfx(a, p)) by {
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == p[i] by {
                    assert(a[i] == u[i]);
                }
            }
            lemma_next_request(cfg, bs, reqs, p, bs2, reqs2);
            let k = bs.len() as int;
            let y = bs2[k];
            let r = reqs2[k];
            lemma_pfx_skip(p, u, k0);
            let w = hb + bb + input + ext;
            assert(skip(u, k0) =~= w);
            lemma_pfx_trans(y, skip(p, k0), w);
            assert(pfx(hb, w)) by {
                assert forall|i: int| 0 <= i < hb.len() implies #[trigger] hb[i] == w[i] by {}
            }
            lemma_req_at(hl, bl, hb, head, y, r, w);
            assert(skip(w, hb.len() as int) =~= bb + input + ext);
        }
    }
}

// ------------------------------------------------------------------ not ended by close

/// Complete requests without "close", then an incomplete request: not `ends_with_close`.
pub proof fn lemma_not_ended(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    tail: Seq<u8>,
    hb: Seq<u8>,
    bb: Seq<u8>,
    head: RequestHead,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        forall|i: int| 0 <= i < reqs.len() ==> !has_close(#[trigger] reqs[i].head),
        tail.len() == 0 || (tail == hb + bb && accepts(hb, head, cfg.head_limits) && !has_complete_body_prefix(
            request_framing(head, cfg.body_limits),
            cfg.body_limits,
            bb,
        )),
    ensures
        !ends_with_close(concat(bs) + tail, cfg),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let s = a + tail;
    if ends_with_close(s, cfg) {
        let (bs2, reqs2) = choose|bs2: Seq<Seq<u8>>, reqs2: Seq<Request>|
            #[trigger] wire_messages(s, bs2, reqs2, hl, bl) && reqs2.len() >= 1 && has_close(reqs2.last().head);
        lemma_wire_messages_loose(a, bs, reqs, hl, bl);
        lemma_wire_messages_loose(s, bs2, reqs2, hl, bl);
        assert(a.is_prefix_of(s)) by {
            assert(s.subrange(0, a.len() as int) =~= a);
        }
        lemma_stream_prefix2(a, bs, reqs, bl, s, bs2, reqs2, bl);
        let k = bs.len() as int;
        if bs2.len() == k {
            assert(reqs2 =~= reqs);
            assert(!has_close(reqs[k - 1].head));
        } else {
            lemma_not_ended_longer(cfg, bs, reqs, tail, hb, bb, head, bs2, reqs2);
        }
    }
}

/// The longer reading of `lemma_not_ended`: a further request would have to be read from the
/// incomplete tail.
proof fn lemma_not_ended_longer(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    tail: Seq<u8>,
    hb: Seq<u8>,
    bb: Seq<u8>,
    head: RequestHead,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        tail.len() == 0 || (tail == hb + bb && accepts(hb, head, cfg.head_limits) && !has_complete_body_prefix(
            request_framing(head, cfg.body_limits),
            cfg.body_limits,
            bb,
        )),
        wire_messages(concat(bs) + tail, bs2, reqs2, cfg.head_limits, cfg.body_limits),
        loose_messages(concat(bs) + tail, bs2, reqs2, cfg.body_limits),
        bs2.len() > bs.len(),
        bs2.subrange(0, bs.len() as int) == bs,
    ensures
        false,
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let s = a + tail;
    let k = bs.len() as int;
    let rest = bs2.subrange(k, bs2.len() as int);
    assert(bs2 =~= bs + rest);
    lemma_concat_append(bs, rest);
    lemma_concat_cons(rest);
    assert(rest[0] == bs2[k]);
    assert(loose_request(bs2[k], reqs2[k], bl));
    lemma_loose_nonempty(bs2[k], reqs2[k], bl);
    assert(concat(rest) == rest[0] + concat(rest.drop_first()));
    assert(concat(rest).len() >= 1);
    assert(s == a + concat(rest));
    assert(concat(rest) =~= s.subrange(a.len() as int, s.len() as int));
    assert(tail =~= s.subrange(a.len() as int, s.len() as int));
    assert(tail.len() > 0);
    assert(pfx(a, s)) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == s[i] by {}
    }
    lemma_next_request(cfg, bs, reqs, s, bs2, reqs2);
    assert(skip(s, a.len() as int) =~= tail);
    assert(pfx(hb, tail)) by {
        assert forall|i: int| 0 <= i < hb.len() implies #[trigger] hb[i] == tail[i] by {}
    }
    lemma_req_at(hl, bl, hb, head, bs2[k], reqs2[k], tail);
    assert(skip(tail, hb.len() as int) =~= bb);
}

// ------------------------------------------------------------------ message boundaries

/// Complete requests, then an accepted head and an incomplete body: no reading of these
/// octets as complete requests exists.
pub proof fn lemma_no_parse_incomplete(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    hb: Seq<u8>,
    bb: Seq<u8>,
    head: RequestHead,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        accepts(hb, head, cfg.head_limits),
        !has_complete_body_prefix(request_framing(head, cfg.body_limits), cfg.body_limits, bb),
    ensures
        !wire_messages(concat(bs) + (hb + bb), bs2, reqs2, cfg.head_limits, cfg.body_limits),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let tail = hb + bb;
    let s = a + tail;
    if wire_messages(s, bs2, reqs2, hl, bl) {
        lemma_head_shape(hb, head);
        assert(pfx(a, s)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == s[i] by {}
        }
        lemma_next_request(cfg, bs, reqs, s, bs2, reqs2);
        let k = bs.len() as int;
        assert(skip(s, a.len() as int) =~= tail);
        assert(pfx(hb, tail)) by {
            assert forall|i: int| 0 <= i < hb.len() implies #[trigger] hb[i] == tail[i] by {}
        }
        lemma_req_at(hl, bl, hb, head, bs2[k], reqs2[k], tail);
        assert(skip(tail, hb.len() as int) =~= bb);
    }
}

/// Complete requests, then an accepted head and an incomplete body: not `at_boundary`.
pub proof fn lemma_not_boundary(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    hb: Seq<u8>,
    bb: Seq<u8>,
    head: RequestHead,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        accepts(hb, head, cfg.head_limits),
        !has_complete_body_prefix(request_framing(head, cfg.body_limits), cfg.body_limits, bb),
    ensures
        !at_boundary(concat(bs) + (hb + bb), cfg),
{
    if at_boundary(concat(bs) + (hb + bb), cfg) {
        let (bs2, reqs2, outs2) = choose|bs2: Seq<Seq<u8>>, reqs2: Seq<Request>, outs2: Seq<Request>|
            #[trigger] wire_messages(concat(bs) + (hb + bb), bs2, reqs2, cfg.head_limits, cfg.body_limits)
                && #[trigger] proxy_maps(reqs2, outs2, cfg);
        lemma_no_parse_incomplete(cfg, bs, reqs, hb, bb, head, bs2, reqs2);
    }
}

} // verus!
