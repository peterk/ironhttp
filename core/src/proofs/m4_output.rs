//! M4: what the proxy writes for an answer is read by the client as the forwarded answer, under
//! the limits of `client_limits_ok`.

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
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;
#[allow(unused_imports)]
use crate::proofs::m4_answer::*;

verus! {

// ------------------------------------------------------------------ numbers

/// A digit string without leading zero is at least 10^(len-1).
pub proof fn lemma_dec_lower(v: Seq<u8>)
    requires
        v.len() >= 1,
        forall|i: int| 0 <= i < v.len() ==> is_digit(#[trigger] v[i]),
        v[0] != 0x30,
    ensures
        decimal_value(v) >= pow10((v.len() - 1) as nat),
    decreases v.len(),
{
    let w = v.drop_last();
    if v.len() == 1 {
        assert(w.len() == 0);
        assert(decimal_value(w) == 0);
        assert(decimal_value(v) == 10 * decimal_value(w) + digit_value(v.last()));
        assert(v.last() == v[0]);
        assert(pow10(0) == 1);
    } else {
        assert forall|i: int| 0 <= i < w.len() implies is_digit(#[trigger] w[i]) by {
            assert(w[i] == v[i]);
        }
        assert(w[0] == v[0]);
        lemma_dec_lower(w);
        assert(decimal_value(v) == 10 * decimal_value(w) + digit_value(v.last()));
        assert(pow10((v.len() - 1) as nat) == 10 * pow10((w.len() - 1) as nat));
    }
}

/// A canonical Content-Length value of at most u64 max has at most 20 digits.
pub proof fn lemma_cl_value_len(v: Seq<u8>)
    requires
        is_content_length_value(v),
        decimal_value(v) <= 0xffff_ffff_ffff_ffffu64,
    ensures
        v.len() <= 20,
{
    if v.len() > 20 {
        lemma_dec_lower(v);
        lemma_pow10_20();
        lemma_pow10_mono(20, (v.len() - 1) as nat);
    }
}

pub proof fn lemma_pow10_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow10(a) <= pow10(b),
    decreases b,
{
    if a < b {
        lemma_pow10_mono(a, (b - 1) as nat);
        assert(pow10(b) == 10 * pow10((b - 1) as nat));
    }
}

// ------------------------------------------------------------------ heads

/// What an accepted response head says about its own size.
pub proof fn lemma_resp_in_head(hb: Seq<u8>, h: ResponseHead, l: Limits)
    requires
        resp_accepts(hb, h, l),
    ensures
        hb.len() <= l.max_head_len,
        h.fields.len() <= l.max_fields,
        13 + h.reason.len() <= l.max_line_len,
        13 + h.reason.len() + 4 + serialize_fields(h.fields).len() <= hb.len() + h.fields.len(),
        forall|i: int|
            0 <= i < h.fields.len() ==> (#[trigger] h.fields[i]).name.len() + 1 + h.fields[i].value.len()
                <= l.max_line_len,
{
    let max = l.max_line_len as int;
    let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
        hb == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(
            fl,
            h.fields,
        );
    assert(fields_only(h.fields).fields == h.fields);
    assert(sw(hb, max));
    lemma_status_line_facts(sl, h);
    let r = sl.len() as int;
    assert(hb.subrange(0, r) =~= sl);
    lemma_line_like_no_cr_lf(sl);
    assert(no_cr_lf(hb.subrange(0, r)));
    assert(fl =~= hb.subrange(r + 2, r + 2 + fl.len()));
    lemma_sw_sub(hb, max, r + 2, r + 2 + fl.len());
    lemma_wire_fl_bounds(fl, h.fields, max);
}

/// The forwarded head of an accepted response head is accepted by the client.
pub proof fn lemma_fwd_accepts(
    req: RequestHead,
    h: ResponseHead,
    hb: Seq<u8>,
    cfg: ConnConfigView,
    ohl: Limits,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        resp_accepts(hb, h, cfg.resp_head_limits),
        client_limits_ok(cfg, ohl, obl),
    ensures
        resp_accepts(serialize_response_head(forward_response_head(req, h, cfg)), forward_response_head(req, h, cfg), ohl),
{
    let inl = cfg.resp_head_limits;
    let g = forward_response_head(req, h, cfg);
    let p = cfg.proxy.pseudonym.len() as int;
    let max = ohl.max_line_len as int;
    let all = h.fields;
    let k = kept_fields(all, all);
    let rf = fwd_rf(req, h, cfg);
    let cs = fwd_close(req, h, cfg);
    let via = via_field(cfg.proxy);
    let fs = g.fields;
    let f = response_framing(req.method, h, cfg.resp_body_limits);
    lemma_resp_in_head(hb, h, inl);
    lemma_fwd_fields(req, h, cfg);
    lemma_rf_facts(req, h, cfg);
    lemma_kept(all, all);
    lemma_name_lengths();
    assert(n_connection().len() == 10 && n_close().len() == 5 && n_via().len() == 3);
    assert(fs == k + rf + cs + seq![via]);
    // the framing field has at most 20 value octets
    assert forall|j: int| 0 <= j < rf.len() implies (#[trigger] rf[j]).name.len() + rf[j].value.len() <= 34 by {
        if rf[j] != te_chunked_field() {
            match f {
                RespFraming::ContentLength(n) => {
                    lemma_pow10_20();
                    lemma_decimal_digits_len(n, 20);
                    assert(rf[j] == Field { name: name_content_length(), value: decimal_digits(n) });
                },
                RespFraming::NoBody => {
                    lemma_cl_value_len(rf[j].value);
                },
                _ => {},
            }
        }
    }
    // validity
    assert forall|i: int| 0 <= i < fs.len() implies valid_field(#[trigger] fs[i]) by {
        lemma_fwd_field(req, h, cfg, i);
    }
    // every forwarded line fits
    assert forall|i: int| 0 <= i < fs.len() implies (#[trigger] fs[i]).name.len() + 2 + fs[i].value.len() <= max by {
        if i < k.len() {
            assert(fs[i] == k[i]);
            let j = choose|j: int| 0 <= j < all.len() && all[j] == k[i];
            assert(all[j].name.len() + 1 + all[j].value.len() <= inl.max_line_len);
        } else if i < k.len() + rf.len() {
            assert(fs[i] == rf[i - k.len()]);
        } else if i < k.len() + rf.len() + cs.len() {
            assert(fs[i] == close_field());
        } else {
            assert(fs[i] == via);
            assert(via.value.len() == 4 + p);
        }
    }
    // the number of fields
    assert(fs.len() <= all.len() + 3);
    // the length
    lemma_sf_append(k + rf + cs, seq![via]);
    lemma_sf_append(k + rf, cs);
    lemma_sf_append(k, rf);
    lemma_sf_one(via);
    lemma_sf_kept_len(all, all);
    assert(via.value.len() == 4 + p);
    if rf.len() == 1 {
        assert(rf == seq![rf[0]]);
        lemma_sf_one(rf[0]);
    } else {
        assert(rf.len() == 0);
        assert(serialize_fields(rf).len() == 0);
    }
    assert(serialize_fields(rf).len() <= 38);
    if cs.len() == 1 {
        assert(cs == seq![close_field()]);
        lemma_sf_one(close_field());
    } else {
        assert(serialize_fields(cs).len() == 0);
    }
    assert(serialize_fields(cs).len() <= 19);
    assert(serialize_response_head(g).len() == 13 + g.reason.len() + 4 + serialize_fields(fs).len());
    assert(serialize_response_head(g).len() <= ohl.max_head_len);
    lemma_resp_ser_accepts(g, ohl);
}

// ------------------------------------------------------------------ answers

/// The forwarded interim heads, canonically, are read as the forwarded interims.
pub proof fn lemma_emit_interims_wire(
    req: RequestHead,
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    cfg: ConnConfigView,
    ohl: Limits,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        client_limits_ok(cfg, ohl, obl),
        wire_interims(ib, hs, cfg.resp_head_limits),
        interims_ok(req.method, hs, cfg),
    ensures
        wire_interims(
            emit_interims(req, hs, cfg),
            Seq::new(hs.len(), |k: int| forward_response_head(req, hs[k], cfg)),
            ohl,
        ),
{
    let rhl = cfg.resp_head_limits;
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], rhl) && is_interim_status(hs[k].status);
    let gs = Seq::new(hs.len(), |k: int| forward_response_head(req, hs[k], cfg));
    let obs = Seq::new(hs.len(), |k: int| serialize_response_head(forward_response_head(req, hs[k], cfg)));
    assert forall|k: int| 0 <= k < gs.len() implies #[trigger] resp_accepts(obs[k], gs[k], ohl) && is_interim_status(
        gs[k].status,
    ) by {
        assert(resp_accepts(ibs[k], hs[k], rhl));
        assert(response_acceptable(req.method, hs[k], cfg));
        lemma_fwd_accepts(req, hs[k], ibs[k], cfg, ohl, obl);
        lemma_fwd_fields(req, hs[k], cfg);
    }
    assert(emit_interims(req, hs, cfg) == concat(obs));
}

/// The body the proxy writes for an accepted response is read as the content, no trailers.
pub proof fn lemma_emit_body(
    req: RequestHead,
    h: ResponseHead,
    bb: Seq<u8>,
    body: Seq<u8>,
    trailers: Seq<Field>,
    ended: bool,
    pieces: Seq<Seq<u8>>,
    cfg: ConnConfigView,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        wire_resp_body(response_framing(req.method, h, cfg.resp_body_limits), cfg.resp_body_limits, bb, body, trailers, ended),
        concat(pieces) == body,
        obl.max_content_length >= cfg.resp_body_limits.max_content_length,
        body_limits_wf(obl),
    ensures
        wire_resp_body(
            response_framing(req.method, forward_response_head(req, h, cfg), obl),
            obl,
            serialize_body(
                emitted_framing(response_framing(req.method, h, cfg.resp_body_limits)),
                pieces,
                Seq::<Field>::empty(),
            ),
            body,
            Seq::<Field>::empty(),
            false,
        ),
{
    let rbl = cfg.resp_body_limits;
    let g = forward_response_head(req, h, cfg);
    crate::theorems_m4::lemma_forward_framing(req, h, cfg, obl);
    let f = response_framing(req.method, h, rbl);
    let ef = emitted_framing(f);
    let ob = serialize_body(ef, pieces, Seq::<Field>::empty());
    let e = Seq::<Field>::empty();
    match f {
        RespFraming::NoBody => {
            assert(ob =~= Seq::<u8>::empty());
        },
        RespFraming::ContentLength(n) => {
            assert(ob == concat(pieces));
        },
        RespFraming::Chunked => {
            let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
                bb == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
                    tb,
                    trailers,
                ) && body == concat(chunks) && body.len() <= rbl.max_content_length
                    && tb.len() + 2 <= rbl.max_trailer_len && trailers.len() <= rbl.max_trailer_fields;
            assert(serialize_fields(e).len() == 0);
            assert(trailers_fit(e, obl));
            assert(body_parts_fit(Framing::Chunked, obl, pieces, e));
            crate::theorems_m2::prove_thm_serialize_body_correct();
            assert(wire_body(Framing::Chunked, obl, ob, concat(pieces), e));
        },
        RespFraming::UntilClose => {
            assert(serialize_fields(e).len() == 0);
            assert(trailers_fit(e, obl));
            assert(body_parts_fit(Framing::Chunked, obl, pieces, e));
            crate::theorems_m2::prove_thm_serialize_body_correct();
            assert(wire_body(Framing::Chunked, obl, ob, concat(pieces), e));
        },
        RespFraming::Invalid => {},
    }
}

/// The octets the proxy writes for an accepted answer are read as the forwarded answer.
pub proof fn lemma_emit_answer_wire(
    req: RequestHead,
    ub: Seq<u8>,
    a: Answer,
    ended: bool,
    pieces: Seq<Seq<u8>>,
    cfg: ConnConfigView,
    ohl: Limits,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        client_limits_ok(cfg, ohl, obl),
        wire_answer(ub, req.method, a, cfg.resp_head_limits, cfg.resp_body_limits, ended),
        answer_ok(req.method, a, cfg),
        concat(pieces) == a.response.body,
    ensures
        wire_answer(emit_answer(req, a, pieces, cfg), req.method, forward_answer(req, a, cfg), ohl, obl, false),
{
    let rhl = cfg.resp_head_limits;
    let rbl = cfg.resp_body_limits;
    let (ib, hb, bb) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        ub == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, rhl) && resp_accepts(hb, a.response.head, rhl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(req.method, a.response.head, rbl),
            rbl,
            bb,
            a.response.body,
            a.response.trailers,
            ended,
        );
    let h = a.response.head;
    let g = forward_response_head(req, h, cfg);
    let fa = forward_answer(req, a, cfg);
    lemma_emit_interims_wire(req, ib, a.interim, cfg, ohl, obl);
    lemma_fwd_accepts(req, h, hb, cfg, ohl, obl);
    lemma_fwd_fields(req, h, cfg);
    lemma_emit_body(req, h, bb, a.response.body, a.response.trailers, ended, pieces, cfg, obl);
    let f = response_framing(req.method, h, rbl);
    let ob = serialize_body(emitted_framing(f), pieces, Seq::<Field>::empty());
    let oi = emit_interims(req, a.interim, cfg);
    let oh = serialize_response_head(g);
    assert(emit_answer(req, a, pieces, cfg) == oi + oh + ob);
    assert(fa.interim == Seq::new(a.interim.len(), |k: int| forward_response_head(req, a.interim[k], cfg)));
    assert(fa.response.head == g);
    assert(g.status == h.status);
}

/// The same without head limits (no client limits needed).
pub proof fn lemma_emit_answer_loose(
    req: RequestHead,
    ub: Seq<u8>,
    a: Answer,
    ended: bool,
    pieces: Seq<Seq<u8>>,
    cfg: ConnConfigView,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        wire_answer(ub, req.method, a, cfg.resp_head_limits, cfg.resp_body_limits, ended),
        answer_ok(req.method, a, cfg),
        concat(pieces) == a.response.body,
        obl.max_content_length >= cfg.resp_body_limits.max_content_length,
        body_limits_wf(obl),
    ensures
        loose_answer(emit_answer(req, a, pieces, cfg), req.method, forward_answer(req, a, cfg), obl, false),
{
    let rhl = cfg.resp_head_limits;
    let rbl = cfg.resp_body_limits;
    let (ib, hb, bb) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        ub == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, rhl) && resp_accepts(hb, a.response.head, rhl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(req.method, a.response.head, rbl),
            rbl,
            bb,
            a.response.body,
            a.response.trailers,
            ended,
        );
    let h = a.response.head;
    let g = forward_response_head(req, h, cfg);
    let fa = forward_answer(req, a, cfg);
    lemma_emit_interims_loose(req, ib, a.interim, cfg);
    crate::theorems_m4::lemma_forward_valid(req, h, cfg);
    lemma_resp_serialize_wire(g);
    lemma_fwd_fields(req, h, cfg);
    lemma_emit_body(req, h, bb, a.response.body, a.response.trailers, ended, pieces, cfg, obl);
    let f = response_framing(req.method, h, rbl);
    let ob = serialize_body(emitted_framing(f), pieces, Seq::<Field>::empty());
    let oi = emit_interims(req, a.interim, cfg);
    let oh = serialize_response_head(g);
    assert(emit_answer(req, a, pieces, cfg) == oi + oh + ob);
    assert(fa.interim == Seq::new(a.interim.len(), |k: int| forward_response_head(req, a.interim[k], cfg)));
    assert(fa.response.head == g);
    assert(g.status == h.status);
}

/// The forwarded interim heads, canonically, are interim heads (no limits).
pub proof fn lemma_emit_interims_loose(req: RequestHead, ib: Seq<u8>, hs: Seq<ResponseHead>, cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
        interims_ok(req.method, hs, cfg),
        wire_interims(ib, hs, cfg.resp_head_limits),
    ensures
        loose_interims(emit_interims(req, hs, cfg), Seq::new(hs.len(), |k: int| forward_response_head(req, hs[k], cfg))),
{
    let rhl = cfg.resp_head_limits;
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], rhl) && is_interim_status(hs[k].status);
    let gs = Seq::new(hs.len(), |k: int| forward_response_head(req, hs[k], cfg));
    let obs = Seq::new(hs.len(), |k: int| serialize_response_head(forward_response_head(req, hs[k], cfg)));
    assert forall|k: int| 0 <= k < gs.len() implies #[trigger] wire_response_head(obs[k], gs[k]) && is_interim_status(
        gs[k].status,
    ) by {
        assert(response_acceptable(req.method, hs[k], cfg));
        assert(resp_accepts(ibs[k], hs[k], rhl));
        crate::theorems_m4::lemma_forward_valid(req, hs[k], cfg);
        lemma_resp_serialize_wire(gs[k]);
        lemma_fwd_fields(req, hs[k], cfg);
    }
    assert(emit_interims(req, hs, cfg) == concat(obs));
}

} // verus!
