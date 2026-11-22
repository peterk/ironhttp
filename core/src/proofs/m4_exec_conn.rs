//! Bookkeeping lemmas for the exec connection core (`conn/machine.rs`): the complete answers
//! under growth of the started requests and of the answers, interim heads pushed one at a time,
//! the end-of-stream flag, and the output bound of a forwarded head.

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
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_prefix::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_machine::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;
#[allow(unused_imports)]
use crate::proofs::m4_output::*;

verus! {

/// An answer read without the end of the stream is also one with it.
pub proof fn lemma_wire_answer_eos(b: Seq<u8>, m: Seq<u8>, a: Answer, hl: Limits, bl: BodyLimits)
    requires
        wire_answer(b, m, a, hl, bl, false),
    ensures
        wire_answer(b, m, a, hl, bl, true),
{
    let (ib, hb, bb) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        b == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, hl) && resp_accepts(hb, a.response.head, hl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl),
            bl,
            bb,
            a.response.body,
            a.response.trailers,
            false,
        );
    assert(wire_resp_body(response_framing(m, a.response.head, bl), bl, bb, a.response.body, a.response.trailers, true));
}

pub proof fn lemma_answers_read_end(ubs: Seq<Seq<u8>>, heads: Seq<RequestHead>, as_: Seq<Answer>, e: bool, cfg: ConnConfigView)
    requires
        answers_read(ubs, heads, as_, false, cfg),
    ensures
        answers_read(ubs, heads, as_, e, cfg),
{
    assert forall|i: int| 0 <= i < as_.len() implies wire_answer(
        #[trigger] ubs[i],
        heads[i].method,
        as_[i],
        cfg.resp_head_limits,
        cfg.resp_body_limits,
        e && i == as_.len() - 1,
    ) && answer_ok(heads[i].method, as_[i], cfg) by {
        assert(wire_answer(ubs[i], heads[i].method, as_[i], cfg.resp_head_limits, cfg.resp_body_limits, false));
        if e && i == as_.len() - 1 {
            lemma_wire_answer_eos(ubs[i], heads[i].method, as_[i], cfg.resp_head_limits, cfg.resp_body_limits);
        }
    }
}

/// The answers only look at the first `as_.len()` started heads.
pub proof fn lemma_answers_heads(
    ubs: Seq<Seq<u8>>,
    heads: Seq<RequestHead>,
    heads2: Seq<RequestHead>,
    as_: Seq<Answer>,
    aps: Seq<Seq<Seq<u8>>>,
    e: bool,
    cfg: ConnConfigView,
)
    requires
        as_.len() <= heads.len(),
        as_.len() <= heads2.len(),
        forall|i: int| 0 <= i < as_.len() ==> heads2[i] == heads[i],
        answers_read(ubs, heads, as_, e, cfg),
    ensures
        answers_read(ubs, heads2, as_, e, cfg),
        emit_answers(heads2, as_, aps, cfg) == emit_answers(heads, as_, aps, cfg),
{
    assert forall|i: int| 0 <= i < as_.len() implies wire_answer(
        #[trigger] ubs[i],
        heads2[i].method,
        as_[i],
        cfg.resp_head_limits,
        cfg.resp_body_limits,
        e && i == as_.len() - 1,
    ) && answer_ok(heads2[i].method, as_[i], cfg) by {
        assert(heads2[i] == heads[i]);
        let ee = e && i == as_.len() - 1;
        assert(wire_answer(ubs[i], heads[i].method, as_[i], cfg.resp_head_limits, cfg.resp_body_limits, ee));
        assert(answer_ok(heads[i].method, as_[i], cfg));
    }
    assert(emit_answers(heads2, as_, aps, cfg) =~= emit_answers(heads, as_, aps, cfg)) by {
        assert forall|i: int| 0 <= i < as_.len() implies emit_answers(heads2, as_, aps, cfg)[i] == emit_answers(
            heads,
            as_,
            aps,
            cfg,
        )[i] by {
            assert(heads2[i] == heads[i]);
        }
    }
}

/// One more complete answer, to `heads[k]`.
pub proof fn lemma_answer_push(
    ubs: Seq<Seq<u8>>,
    heads: Seq<RequestHead>,
    as_: Seq<Answer>,
    aps: Seq<Seq<Seq<u8>>>,
    u: Seq<u8>,
    a: Answer,
    ps: Seq<Seq<u8>>,
    e: bool,
    cfg: ConnConfigView,
)
    requires
        answers_read(ubs, heads, as_, false, cfg),
        pieces_fit_answers(as_, aps),
        as_.len() < heads.len(),
        wire_answer(u, heads[as_.len() as int].method, a, cfg.resp_head_limits, cfg.resp_body_limits, e),
        answer_ok(heads[as_.len() as int].method, a, cfg),
        concat(ps) == a.response.body,
    ensures
        answers_read(ubs.push(u), heads, as_.push(a), e, cfg),
        pieces_fit_answers(as_.push(a), aps.push(ps)),
        concat(ubs.push(u)) == concat(ubs) + u,
        concat(emit_answers(heads, as_.push(a), aps.push(ps), cfg)) == concat(emit_answers(heads, as_, aps, cfg))
            + emit_answer(heads[as_.len() as int], a, ps, cfg),
{
    let k = as_.len() as int;
    let ubs2 = ubs.push(u);
    let as2 = as_.push(a);
    let aps2 = aps.push(ps);
    assert forall|i: int| 0 <= i < as2.len() implies wire_answer(
        #[trigger] ubs2[i],
        heads[i].method,
        as2[i],
        cfg.resp_head_limits,
        cfg.resp_body_limits,
        e && i == as2.len() - 1,
    ) && answer_ok(heads[i].method, as2[i], cfg) by {
        if i < k {
            assert(ubs2[i] == ubs[i]);
            assert(as2[i] == as_[i]);
            assert(wire_answer(ubs[i], heads[i].method, as_[i], cfg.resp_head_limits, cfg.resp_body_limits, false));
        } else {
            assert(ubs2[i] == u);
            assert(as2[i] == a);
        }
    }
    assert forall|i: int| 0 <= i < as2.len() implies concat(#[trigger] aps2[i]) == as2[i].response.body by {
        if i < k {
            assert(aps2[i] == aps[i]);
            assert(as2[i] == as_[i]);
        }
    }
    lemma_concat_push(ubs, u);
    let e0 = emit_answers(heads, as_, aps, cfg);
    let e1 = emit_answers(heads, as2, aps2, cfg);
    assert(e1 =~= e0.push(emit_answer(heads[k], a, ps, cfg))) by {
        assert forall|i: int| 0 <= i < e1.len() implies e1[i] == e0.push(emit_answer(heads[k], a, ps, cfg))[i] by {
            if i < k {
                assert(as2[i] == as_[i]);
                assert(aps2[i] == aps[i]);
            }
        }
    }
    lemma_concat_push(e0, emit_answer(heads[k], a, ps, cfg));
}

/// One more interim head.
pub proof fn lemma_interim_push(
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    hb: Seq<u8>,
    g: ResponseHead,
    req: RequestHead,
    cfg: ConnConfigView,
)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        resp_accepts(hb, g, cfg.resp_head_limits),
        is_interim_status(g.status),
        interims_ok(req.method, hs, cfg),
        response_acceptable(req.method, g, cfg),
        hs.len() + 1 <= cfg.max_interim,
    ensures
        wire_interims(ib + hb, hs.push(g), cfg.resp_head_limits),
        interims_ok(req.method, hs.push(g), cfg),
        emit_interims(req, hs.push(g), cfg) == emit_interims(req, hs, cfg) + serialize_response_head(
            forward_response_head(req, g, cfg),
        ),
{
    let hl = cfg.resp_head_limits;
    let ibs = choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], hl) && is_interim_status(hs[k].status);
    let ibs2 = ibs.push(hb);
    let hs2 = hs.push(g);
    lemma_concat_push(ibs, hb);
    assert forall|k: int| 0 <= k < hs2.len() implies #[trigger] resp_accepts(ibs2[k], hs2[k], hl) && is_interim_status(
        hs2[k].status,
    ) by {
        if k < hs.len() {
            assert(ibs2[k] == ibs[k]);
            assert(hs2[k] == hs[k]);
            assert(resp_accepts(ibs[k], hs[k], hl));
        }
    }
    assert(ibs2.len() == hs2.len() && ib + hb == concat(ibs2));
    assert forall|k: int| 0 <= k < hs2.len() implies response_acceptable(req.method, #[trigger] hs2[k], cfg) by {
        if k < hs.len() {
            assert(hs2[k] == hs[k]);
        }
    }
    let s0 = Seq::new(hs.len(), |k: int| serialize_response_head(forward_response_head(req, hs[k], cfg)));
    let s1 = Seq::new(hs2.len(), |k: int| serialize_response_head(forward_response_head(req, hs2[k], cfg)));
    let x = serialize_response_head(forward_response_head(req, g, cfg));
    assert(s1 =~= s0.push(x)) by {
        assert forall|k: int| 0 <= k < s1.len() implies s1[k] == s0.push(x)[k] by {
            if k < hs.len() {
                assert(hs2[k] == hs[k]);
            }
        }
    }
    lemma_concat_push(s0, x);
}

/// A forwarded head is at most `8 + p` octets per received octet.
pub proof fn lemma_fwd_len(req: RequestHead, h: ResponseHead, hb: Seq<u8>, cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        resp_accepts(hb, h, cfg.resp_head_limits),
    ensures
        serialize_response_head(forward_response_head(req, h, cfg)).len() <= (8 + cfg.proxy.pseudonym.len()) * hb.len(),
{
    let inl = cfg.resp_head_limits;
    let g = forward_response_head(req, h, cfg);
    let p = cfg.proxy.pseudonym.len() as int;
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
    lemma_name_lengths();
    assert(n_connection().len() == 10 && n_close().len() == 5 && n_via().len() == 3);
    assert(fs == k + rf + cs + seq![via]);
    lemma_sf_append(k + rf + cs, seq![via]);
    lemma_sf_append(k + rf, cs);
    lemma_sf_append(k, rf);
    lemma_sf_one(via);
    lemma_sf_kept_len(all, all);
    assert(via.value.len() == 4 + p);
    if rf.len() == 1 {
        assert(rf == seq![rf[0]]);
        lemma_sf_one(rf[0]);
        assert(rf[0].name.len() + rf[0].value.len() <= 34) by {
            if rf[0] != te_chunked_field() {
                match f {
                    RespFraming::ContentLength(n) => {
                        lemma_pow10_20();
                        lemma_decimal_digits_len(n, 20);
                    },
                    RespFraming::NoBody => {
                        lemma_cl_value_len(rf[0].value);
                    },
                    _ => {},
                }
            }
        }
    } else {
        assert(rf.len() == 0);
        assert(serialize_fields(rf).len() == 0);
    }
    if cs.len() == 1 {
        assert(cs == seq![close_field()]);
        lemma_sf_one(close_field());
    } else {
        assert(serialize_fields(cs).len() == 0);
    }
    lemma_sf_min(all);
    let n = hb.len() as int;
    assert(serialize_response_head(g).len() == 13 + g.reason.len() + 4 + serialize_fields(fs).len());
    assert(serialize_response_head(g).len() <= n + all.len() + 68 + p);
    assert(all.len() <= n);
    assert(n >= 17) by {
        assert(13 + h.reason.len() + 4 <= n + all.len());
        assert(serialize_fields(all).len() >= 4 * all.len());
    }
    assert((8 + p) * n == 8 * n + p * n) by (nonlinear_arith);
    assert(p * n >= p) by (nonlinear_arith)
        requires
            p >= 0,
            n >= 1,
    ;
}

} // verus!
