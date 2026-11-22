//! M3: what the proxy writes for one accepted request is that request, forwarded.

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
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::theorems::*;
#[allow(unused_imports)]
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;

verus! {

/// Facts about one forwarded request.
pub proof fn lemma_forwarded(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, pieces: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
    ensures
        request_acceptable(r.head, cfg),
        o.head == transform_request_head(r.head, cfg)->Some_0,
        o.head.fields == out_fields(r.head, cfg),
        o.head.method == r.head.method,
        o.head.target == origin_target(r.head.target),
        o.body == r.body,
        o.trailers.len() == 0,
        valid_request_head(o.head),
        request_framing(o.head, cfg.body_limits) == request_framing(r.head, cfg.body_limits),
        !(request_framing(r.head, cfg.body_limits) is Invalid),
        body_parts_fit(request_framing(r.head, cfg.body_limits), cfg.body_limits, pieces, o.trailers),
        wire_body(
            request_framing(o.head, cfg.body_limits),
            cfg.body_limits,
            serialize_body(request_framing(o.head, cfg.body_limits), pieces, o.trailers),
            o.body,
            o.trailers,
        ),
{
    let bl = cfg.body_limits;
    assert(request_acceptable(r.head, cfg));
    let h = transform_request_head(r.head, cfg)->Some_0;
    assert(o == Request { head: h, body: r.body, trailers: Seq::<Field>::empty() });
    crate::theorems_m3::prove_thm_transform_valid();
    assert(transform_request_head(r.head, cfg) == Some(h));
    lemma_out_framing(r.head, cfg, h, bl);
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] accepts(hb, r.head, cfg.head_limits) && #[trigger] wire_body(
            request_framing(r.head, bl),
            bl,
            bb,
            r.body,
            r.trailers,
        );
    let f = request_framing(r.head, bl);
    if f is Chunked {
        let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
            bb == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
                tb,
                r.trailers,
            ) && r.body == concat(chunks) && r.body.len() <= bl.max_content_length && tb.len() + 2
                <= bl.max_trailer_len && r.trailers.len() <= bl.max_trailer_fields;
        assert(serialize_fields(o.trailers) =~= Seq::<u8>::empty());
        assert(trailers_fit(o.trailers, bl));
    }
    assert(body_parts_fit(f, bl, pieces, o.trailers));
    crate::theorems_m2::prove_thm_serialize_body_correct();
}

/// What the proxy writes for one forwarded request is that request (no head limits).
pub proof fn lemma_emit_loose(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, pieces: Seq<Seq<u8>>)
    requires
        proxy_config_wf(cfg),
        wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o),
        concat(pieces) == r.body,
    ensures
        loose_request(emit_request(o, pieces, cfg.body_limits), o, cfg.body_limits),
{
    lemma_forwarded(cfg, x, r, o, pieces);
    crate::theorems::prove_thm_serialize_correct();
    let hb = serialize_request_head(o.head);
    let bb = serialize_body(request_framing(o.head, cfg.body_limits), pieces, o.trailers);
    assert(wire_request_head(hb, o.head));
    assert(emit_request(o, pieces, cfg.body_limits) == hb + bb);
}

/// The proxy's output for a stream of accepted requests is a stream of exactly the forwarded
/// requests (no head limits).
pub proof fn lemma_output_loose(
    cfg: ProxyConfigView,
    s: Seq<u8>,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
)
    requires
        proxy_config_wf(cfg),
        wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        pieces_fit(reqs, pieces),
    ensures
        loose_messages(concat(emits(outs, pieces, cfg.body_limits)), emits(outs, pieces, cfg.body_limits), outs, cfg.body_limits),
{
    let e = emits(outs, pieces, cfg.body_limits);
    assert forall|i: int| 0 <= i < e.len() implies #[trigger] loose_request(e[i], outs[i], cfg.body_limits) by {
        assert(wire_request(bs[i], reqs[i], cfg.head_limits, cfg.body_limits));
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
        assert(concat(pieces[i]) == reqs[i].body);
        lemma_emit_loose(cfg, bs[i], reqs[i], outs[i], pieces[i]);
    }
}

} // verus!
