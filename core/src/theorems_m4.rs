//! Proofs of the M4 theorem statements of `spec/theorems_m4.rs`.
//! For every `thm_xxx` there is a `prove_thm_xxx()` with `ensures thm_xxx()` and no
//! precondition.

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
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::spec::theorems_m4::*;
#[allow(unused_imports)]
use crate::theorems_m2::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m4_error::*;
#[allow(unused_imports)]
use crate::proofs::m4_answer::*;
#[allow(unused_imports)]
use crate::proofs::m4_output::*;
#[allow(unused_imports)]
use crate::proofs::m4_incomplete::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;

verus! {

// ====================================================================== the response head

pub proof fn prove_thm_response_head_unique()
    ensures
        thm_response_head_unique(),
{
    assert forall|b: Seq<u8>, h1: ResponseHead, h2: ResponseHead|
        #[trigger] wire_response_head(b, h1) && #[trigger] wire_response_head(b, h2) implies h1 == h2 by {
        lemma_resp_head_unique(b, h1, h2);
    }
}

pub proof fn prove_thm_response_head_prefix_free()
    ensures
        thm_response_head_prefix_free(),
{
    assert forall|b1: Seq<u8>, h1: ResponseHead, b2: Seq<u8>, h2: ResponseHead|
        #[trigger] wire_response_head(b1, h1) && #[trigger] wire_response_head(b2, h2) && b1.is_prefix_of(b2)
            implies b1 == b2 by {
        lemma_resp_prefix_free(b1, h1, b2, h2);
    }
}

pub proof fn prove_thm_response_head_valid()
    ensures
        thm_response_head_valid(),
{
    assert forall|b: Seq<u8>, h: ResponseHead| #[trigger] wire_response_head(b, h) implies valid_response_head(h) by {
        lemma_resp_head_valid(b, h);
    }
}

pub proof fn prove_thm_serialize_response_correct()
    ensures
        thm_serialize_response_correct(),
{
    assert forall|h: ResponseHead| valid_response_head(h) implies wire_response_head(
        #[trigger] serialize_response_head(h),
        h,
    ) by {
        lemma_resp_serialize_wire(h);
    }
}

// ====================================================================== framing

pub proof fn prove_thm_resp_framing_bodiless()
    ensures
        thm_resp_framing_bodiless(),
{
}

pub proof fn prove_thm_resp_framing_1xx_204()
    ensures
        thm_resp_framing_1xx_204(),
{
    prove_thm_framing_no_body_iff();
    prove_thm_framing_content_length_iff();
    assert forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits| {
        &&& is_interim_status(h.status) ==> (#[trigger] response_framing(m, h, bl) is NoBody
            <==> no_framing_field(h.fields) && !has_framing_lookalike(h.fields))
        &&& h.status == 204 ==> (response_framing(m, h, bl) is NoBody <==> (no_framing_field(h.fields)
            || framed_by_content_length(h.fields, 0, bl)) && !has_framing_lookalike(h.fields))
        &&& is_interim_status(h.status) || h.status == 204 ==> (response_framing(m, h, bl) is NoBody
            || response_framing(m, h, bl) is Invalid)
    } by {
        let fo = fields_only(h.fields);
        assert(fo.fields == h.fields);
        let g = request_framing(fo, bl);
        assert(g is NoBody <==> no_framing_field(h.fields) && !has_framing_lookalike(h.fields));
        if g == Framing::ContentLength(0) {
            assert(framed_by_content_length(h.fields, 0, bl) && !has_framing_lookalike(h.fields));
        }
        if framed_by_content_length(h.fields, 0, bl) && !has_framing_lookalike(h.fields) {
            assert(g == Framing::ContentLength(0));
        }
    }
}

pub proof fn prove_thm_resp_framing_pinned()
    ensures
        thm_resp_framing_pinned(),
{
    prove_thm_framing_no_body_iff();
    prove_thm_framing_chunked_iff();
    prove_thm_framing_content_length_iff();
    assert forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits| {
        let f = #[trigger] response_framing(m, h, bl);
        &&& f matches RespFraming::ContentLength(n) ==> framed_by_content_length(h.fields, n, bl)
        &&& f is Chunked ==> framed_by_chunked(h.fields)
        &&& f is UntilClose ==> no_framing_field(h.fields)
        &&& !(f is NoBody || f is Invalid) ==> !bodiless_response(m, h.status) && !has_framing_lookalike(h.fields)
    } by {
        let g = request_framing(fields_only(h.fields), bl);
        assert(fields_only(h.fields).fields == h.fields);
        if g is NoBody {
        } else if g is Chunked {
        } else if g is Invalid {
        } else {
        }
    }
}

pub proof fn prove_thm_resp_framing_attacks()
    ensures
        thm_resp_framing_attacks(),
{
    prove_thm_framing_te_and_cl_invalid();
    prove_thm_framing_duplicate_cl_invalid();
    prove_thm_framing_duplicate_te_invalid();
    prove_thm_framing_te_not_chunked_invalid();
    prove_thm_framing_bad_cl_invalid();
    prove_thm_framing_lookalike_invalid();
    assert forall|m: Seq<u8>, h: ResponseHead, bl: BodyLimits, i: int, j: int|
        0 <= i < h.fields.len() && 0 <= j < h.fields.len() && (
            (is_te_field(#[trigger] h.fields[i]) && is_cl_field(#[trigger] h.fields[j]))
            || (i < j && is_cl_field(h.fields[i]) && is_cl_field(h.fields[j]))
            || (i < j && is_te_field(h.fields[i]) && is_te_field(h.fields[j]))
            || (is_te_field(h.fields[i]) && !eq_ignore_case(h.fields[i].value, coding_chunked()))
            || (is_cl_field(h.fields[i]) && !is_content_length_value(h.fields[i].value))
            || is_framing_lookalike(h.fields[i])
        ) implies (#[trigger] response_framing(m, h, bl)) is Invalid by {
        let hd = fields_only(h.fields);
        assert(hd.fields == h.fields);
        assert(hd.fields[i] == h.fields[i] && hd.fields[j] == h.fields[j]);
        assert(request_framing(hd, bl) is Invalid);
        assert(request_framing(hd, any_length(bl)) is Invalid);
    }
}

// ====================================================================== the forwarded head

pub proof fn lemma_forward_valid(req: RequestHead, h: ResponseHead, cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
    ensures
        valid_response_head(forward_response_head(req, h, cfg)),
{
    let g = forward_response_head(req, h, cfg);
    assert forall|i: int| 0 <= i < g.fields.len() implies valid_field(#[trigger] g.fields[i]) by {
        lemma_fwd_field(req, h, cfg, i);
    }
}

pub proof fn prove_thm_forward_response_valid()
    ensures
        thm_forward_response_valid(),
{
    assert forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) implies valid_response_head(
            #[trigger] forward_response_head(req, h, cfg),
        ) by {
        lemma_forward_valid(req, h, cfg);
    }
}

pub proof fn lemma_forward_framing(req: RequestHead, h: ResponseHead, cfg: ConnConfigView, obl: BodyLimits)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        obl.max_content_length >= cfg.resp_body_limits.max_content_length,
    ensures
        ({
            let f = response_framing(req.method, h, cfg.resp_body_limits);
            &&& response_framing(req.method, forward_response_head(req, h, cfg), obl) == if f is UntilClose {
                RespFraming::Chunked
            } else {
                f
            }
            &&& !(f is Invalid)
        }),
{
    let f = response_framing(req.method, h, cfg.resp_body_limits);
    let g = forward_response_head(req, h, cfg);
    let rf = fwd_rf(req, h, cfg);
    lemma_fwd_fields(req, h, cfg);
    lemma_rf_facts(req, h, cfg);
    lemma_fwd_fv(req, h, cfg, name_content_length());
    lemma_fwd_fv(req, h, cfg, name_transfer_encoding());
    lemma_name_lengths();
    let go = fields_only(g.fields);
    assert(go.fields == g.fields);
    let te = field_values(g.fields, name_transfer_encoding());
    let cl = field_values(g.fields, name_content_length());
    if rf.len() == 0 {
        assert(field_values(rf, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
        assert(field_values(rf, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    } else {
        assert(rf == seq![rf[0]]);
        lemma_fv_one_field(rf[0], name_transfer_encoding());
        lemma_fv_one_field(rf[0], name_content_length());
        lemma_eq_ic_refl(name_content_length());
        lemma_eq_ic_refl(name_transfer_encoding());
        lemma_eq_ic_refl(coding_chunked());
    }
    match f {
        RespFraming::ContentLength(n) => {
            lemma_decimal_digits(n);
            assert(cl == seq![decimal_digits(n)]);
            assert(cl[0] == decimal_digits(n));
            assert(te.len() == 0);
            assert(is_content_length_value(decimal_digits(n)));
            assert(request_framing(go, obl) == Framing::ContentLength(n));
        },
        RespFraming::NoBody => {
            if rf.len() == 1 {
                assert(cl == seq![rf[0].value]);
                assert(te.len() == 0);
            }
            assert(!(request_framing(go, any_length(obl)) is Invalid));
        },
        RespFraming::Chunked => {
            assert(te == seq![coding_chunked()]);
            assert(request_framing(go, obl) == Framing::Chunked);
        },
        RespFraming::UntilClose => {
            assert(te == seq![coding_chunked()]);
            assert(request_framing(go, obl) == Framing::Chunked);
        },
        _ => {},
    }
}

pub proof fn prove_thm_forward_response_framing()
    ensures
        thm_forward_response_framing(),
{
    assert forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView, obl: BodyLimits|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) && obl.max_content_length
            >= cfg.resp_body_limits.max_content_length implies {
            let f = response_framing(req.method, h, cfg.resp_body_limits);
            &&& #[trigger] response_framing(req.method, forward_response_head(req, h, cfg), obl) == if f is UntilClose {
                RespFraming::Chunked
            } else {
                f
            }
            &&& !(f is Invalid)
        } by {
        lemma_forward_framing(req, h, cfg, obl);
    }
}

pub proof fn lemma_forward_clean(req: RequestHead, h: ResponseHead, cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
    ensures
        ({
            let g = forward_response_head(req, h, cfg);
            &&& forall|i: int|
                0 <= i < g.fields.len() && is_hop_by_hop_name(#[trigger] g.fields[i].name) ==> g.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                } || g.fields[i] == close_field()
            &&& forall|i: int|
                0 <= i < g.fields.len() ==> !nominated(h.fields, #[trigger] g.fields[i].name) || g.fields[i] == close_field()
            &&& !has_framing_lookalike(g.fields)
            &&& (exists|i: int| 0 <= i < g.fields.len() && #[trigger] g.fields[i] == close_field()) <==> (
            is_final_status(h.status) && closes_after(req, h, cfg))
        }),
{
    let g = forward_response_head(req, h, cfg);
    lemma_fwd_fields(req, h, cfg);
    lemma_fwd_fv(req, h, cfg, name_content_length());
    assert forall|i: int|
        0 <= i < g.fields.len() && is_hop_by_hop_name(#[trigger] g.fields[i].name) implies g.fields[i] == Field {
            name: name_transfer_encoding(),
            value: coding_chunked(),
        } || g.fields[i] == close_field() by {
        lemma_fwd_field(req, h, cfg, i);
    }
    assert forall|i: int| 0 <= i < g.fields.len() implies !nominated(h.fields, #[trigger] g.fields[i].name)
        || g.fields[i] == close_field() by {
        lemma_fwd_field(req, h, cfg, i);
    }
    if exists|i: int| 0 <= i < g.fields.len() && #[trigger] g.fields[i] == close_field() {
        let i = choose|i: int| 0 <= i < g.fields.len() && #[trigger] g.fields[i] == close_field();
        lemma_fwd_field(req, h, cfg, i);
    }
    if is_final_status(h.status) && closes_after(req, h, cfg) {
        let k = kept_fields(h.fields, h.fields);
        let rf = fwd_rf(req, h, cfg);
        let i = (k.len() + rf.len()) as int;
        assert(g.fields[i] == close_field());
    }
}

pub proof fn prove_thm_forward_response_clean()
    ensures
        thm_forward_response_clean(),
{
    assert forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) implies {
            let g = #[trigger] forward_response_head(req, h, cfg);
            &&& forall|i: int|
                0 <= i < g.fields.len() && is_hop_by_hop_name(#[trigger] g.fields[i].name) ==> g.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                } || g.fields[i] == close_field()
            &&& forall|i: int|
                0 <= i < g.fields.len() ==> !nominated(h.fields, #[trigger] g.fields[i].name) || g.fields[i] == close_field()
            &&& !has_framing_lookalike(g.fields)
            &&& (exists|i: int| 0 <= i < g.fields.len() && #[trigger] g.fields[i] == close_field()) <==> (
            is_final_status(h.status) && closes_after(req, h, cfg))
        } by {
        lemma_forward_clean(req, h, cfg);
    }
}

/// The forwarded fields of an accepted 1xx/204 head: no framing line (D-106).
proof fn lemma_forward_1xx_204(req: RequestHead, h: ResponseHead, cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        is_interim_status(h.status) || h.status == 204,
    ensures
        no_framing_field(forward_response_head(req, h, cfg).fields),
{
    let k = kept_fields(h.fields, h.fields);
    let rf = fwd_rf(req, h, cfg);
    let cs = fwd_close(req, h, cfg);
    let v = seq![via_field(cfg.proxy)];
    lemma_fwd_fields(req, h, cfg);
    lemma_rf_facts(req, h, cfg);
    lemma_kept(h.fields, h.fields);
    lemma_name_lengths();
    assert(n_connection().len() == 10);
    let f = response_framing(req.method, h, cfg.resp_body_limits);
    assert(f is NoBody);
    assert(rf.len() == 0);
    let gs = forward_response_head(req, h, cfg).fields;
    assert(gs == k + rf + cs + v);
    assert forall|j: int| 0 <= j < gs.len() implies !is_te_field(#[trigger] gs[j]) && !is_cl_field(gs[j]) by {
        if j < k.len() {
            assert(gs[j] == k[j]);
            assert(!dropped_field(k[j], h.fields));
        } else if j < k.len() + cs.len() {
            assert(cs == seq![close_field()]);
            assert(gs[j] == close_field());
        } else {
            assert(gs[j] == via_field(cfg.proxy));
        }
    }
}

pub proof fn prove_thm_forward_1xx_204_no_framing()
    ensures
        thm_forward_1xx_204_no_framing(),
{
    assert forall|req: RequestHead, h: ResponseHead, cfg: ConnConfigView|
        conn_config_wf(cfg) && response_acceptable(req.method, h, cfg) && (is_interim_status(h.status) || h.status
            == 204) implies no_framing_field(#[trigger] forward_response_head(req, h, cfg).fields) by {
        lemma_forward_1xx_204(req, h, cfg);
    }
}

// ====================================================================== proxy-generated responses

pub proof fn prove_thm_error_responses()
    ensures
        thm_error_responses(),
{
    assert forall|s: nat, m: Seq<u8>, ohl: Limits, obl: BodyLimits, eos: bool|
        is_error_status(s) && ohl.max_line_len >= 31 && ohl.max_fields >= 2 && ohl.max_head_len >= 73 implies
            valid_response_head(error_head(s)) && error_response(s).len() <= 73
            && #[trigger] wire_answer(error_response(s), m, error_answer(s), ohl, obl, eos) by {
        lemma_error_head(s, ohl);
        lemma_error_answer(s, m, ohl, obl, eos);
    }
    assert forall|s: nat| is_error_status(s) implies #[trigger] error_response(s).len() <= 73 by {
        crate::spec::sanity_m4::pos_error_heads(s);
    }
    assert(thm_error_responses());
}

// ====================================================================== P-1: reading answers

pub proof fn prove_thm_answer_boundary()
    ensures
        thm_answer_boundary(),
{
    assert forall|b1: Seq<u8>, a1: Answer, b2: Seq<u8>, a2: Answer, m: Seq<u8>, hl: Limits, bl: BodyLimits, eos: bool|
        #[trigger] wire_answer(b1, m, a1, hl, bl, false) && #[trigger] wire_answer(b2, m, a2, hl, bl, eos)
            && b1.is_prefix_of(b2) implies b1 == b2 && a1 == a2 by {
        lemma_answer_prefix(b1, m, a1, hl, bl, false, b2, a2, hl, bl, eos);
    }
}

pub proof fn prove_thm_answers_unique()
    ensures
        thm_answers_unique(),
{
    assert forall|s: Seq<u8>, ms: Seq<Seq<u8>>, bs1: Seq<Seq<u8>>, a1: Seq<Answer>, hl1: Limits, bl1: BodyLimits, eos1: bool,
           bs2: Seq<Seq<u8>>, a2: Seq<Answer>, hl2: Limits, bl2: BodyLimits, eos2: bool|
        #[trigger] wire_answers(s, bs1, ms, a1, hl1, bl1, eos1) && #[trigger] wire_answers(s, bs2, ms, a2, hl2, bl2, eos2)
            implies bs1 == bs2 && a1 == a2 by {
        lemma_answers_unique(s, ms, bs1, a1, hl1, bl1, eos1, bs2, a2, hl2, bl2, eos2);
    }
}

// ====================================================================== the running connection

pub proof fn lemma_conn_proxy_inv(h: ConnHist, v: ConnView, cfg: ConnConfigView)
    requires
        conn_inv(h, v, cfg),
    ensures
        proxy_inv(h.ci, h.uo, cfg.proxy),
{
    let pcfg = cfg.proxy;
    let (bs, outs, pieces, tail, partial) = choose|bs: Seq<Seq<u8>>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>,
        tail: Seq<u8>, partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, v.reqs, pcfg.head_limits, pcfg.body_limits)
        && #[trigger] proxy_maps(v.reqs, outs, pcfg)
        && #[trigger] pieces_fit(v.reqs, pieces)
        && #[trigger] tail_ok(tail, partial, v.cur, pcfg)
        && h.ci == concat(bs) + tail
        && h.uo == concat(emits(outs, pieces, pcfg.body_limits)) + partial
        && close_only_last(v.reqs)
        && (v.reqs.len() >= 1 && has_close(v.reqs.last().head) ==> tail.len() == 0);
    match v.cur {
        None => {
            assert(partial_ok(tail, partial, pcfg));
        },
        Some(hd) => {
            let (hb, bb, pb) = choose|hb: Seq<u8>, bb: Seq<u8>, pb: Seq<u8>|
                tail == hb + bb
                && #[trigger] accepts(hb, hd, pcfg.head_limits)
                && #[trigger] body_in_progress(request_framing(hd, pcfg.body_limits), pcfg.body_limits, bb, pb)
                && (transform_request_head(hd, pcfg) matches Some(h2) && partial == serialize_request_head(h2) + pb);
            assert(partial_ok(tail, partial, pcfg));
        },
    }
}

pub proof fn prove_thm_conn_proxy_inv()
    ensures
        thm_conn_proxy_inv(),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView| #[trigger] conn_inv(h, v, cfg) implies proxy_inv(
        h.ci,
        h.uo,
        cfg.proxy,
    ) by {
        lemma_conn_proxy_inv(h, v, cfg);
    }
}

// ====================================================================== the pairing theorem

/// The complete answers, as written, are read by the client as the forwarded answers.
pub proof fn lemma_emitted_answers(
    heads: Seq<RequestHead>,
    as_: Seq<Answer>,
    ubs: Seq<Seq<u8>>,
    ended: bool,
    aps: Seq<Seq<Seq<u8>>>,
    cfg: ConnConfigView,
    ohl: Limits,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        client_limits_ok(cfg, ohl, obl),
        answers_read(ubs, heads, as_, ended, cfg),
        pieces_fit_answers(as_, aps),
    ensures
        ({
            let e = emit_answers(heads, as_, aps, cfg);
            let ms = methods_of(heads, as_.len());
            let fwd = forward_answers(heads, as_, cfg);
            &&& wire_answers(concat(e), e, ms, fwd, ohl, obl, false)
            &&& client_reading_unique(e, ms, fwd)
        }),
{
    let e = emit_answers(heads, as_, aps, cfg);
    let ms = methods_of(heads, as_.len());
    let fwd = forward_answers(heads, as_, cfg);
    assert forall|i: int| 0 <= i < fwd.len() implies wire_answer(#[trigger] e[i], ms[i], fwd[i], ohl, obl, false && i
        == fwd.len() - 1) by {
        assert(wire_answer(ubs[i], heads[i].method, as_[i], cfg.resp_head_limits, cfg.resp_body_limits, ended && i
            == as_.len() - 1) && answer_ok(heads[i].method, as_[i], cfg));
        assert(concat(aps[i]) == as_[i].response.body);
        lemma_emit_answer_wire(heads[i], ubs[i], as_[i], ended && i == as_.len() - 1, aps[i], cfg, ohl, obl);
    }
    assert(wire_answers(concat(e), e, ms, fwd, ohl, obl, false));
    assert forall|bs2: Seq<Seq<u8>>, as2: Seq<Answer>, hl2: Limits, bl2: BodyLimits, eos: bool|
        #[trigger] wire_answers(concat(e), bs2, ms, as2, hl2, bl2, eos) implies bs2 == e && as2 == fwd by {
        lemma_answers_unique(concat(e), ms, e, fwd, ohl, obl, false, bs2, as2, hl2, bl2, eos);
    }
}

pub proof fn lemma_left_prefix_of(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        c == a + b,
    ensures
        a.is_prefix_of(c),
{
    lemma_left_prefix(a, b);
}

pub proof fn prove_thm_pairing()
    ensures
        thm_pairing(),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, ohl: Limits, obl: BodyLimits|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && #[trigger] client_limits_ok(cfg, ohl, obl)
            implies exists|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>| {
            let heads = started_heads(v);
            let k = v.answers.len();
            let e = emit_answers(heads, v.answers, aps, cfg);
            let ms = methods_of(heads, k);
            let fwd = forward_answers(heads, v.answers, cfg);
            &&& #[trigger] answers_read(ubs, started_heads(v), v.answers, upstream_ended(h, v), cfg)
            &&& concat(ubs).is_prefix_of(h.ui)
            &&& #[trigger] pieces_fit_answers(v.answers, aps)
            &&& concat(e).is_prefix_of(h.co)
            &&& wire_answers(concat(e), e, ms, fwd, ohl, obl, false)
            &&& client_reading_unique(e, ms, fwd)
        } by {
        let heads = started_heads(v);
        let (ubs, aps, cb) = choose|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
            #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
            && #[trigger] pieces_fit_answers(v.answers, aps)
            && #[trigger] rest_ok(v, heads, cb, cfg)
            && h.ui == concat(ubs) + v.ub
            && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb;
        let e = emit_answers(heads, v.answers, aps, cfg);
        lemma_left_prefix_of(concat(ubs), v.ub, h.ui);
        lemma_left_prefix_of(concat(e), cb, h.co);
        lemma_emitted_answers(heads, v.answers, ubs, upstream_ended(h, v), aps, cfg, ohl, obl);
    }
}

// ====================================================================== P-3: generated responses

/// The answer in progress closed by a generated response is one answer.
pub proof fn lemma_error_last(
    req: RequestHead,
    hs: Seq<ResponseHead>,
    ib: Seq<u8>,
    s: nat,
    m: Seq<u8>,
    cfg: ConnConfigView,
    ohl: Limits,
    obl: BodyLimits,
)
    requires
        conn_config_wf(cfg),
        client_limits_ok(cfg, ohl, obl),
        wire_interims(ib, hs, cfg.resp_head_limits),
        interims_ok(req.method, hs, cfg),
        is_error_status(s),
    ensures
        wire_answer(
            emit_interims(req, hs, cfg) + error_response(s),
            m,
            Answer {
                interim: Seq::new(hs.len(), |j: int| forward_response_head(req, hs[j], cfg)),
                response: error_answer(s).response,
            },
            ohl,
            obl,
            false,
        ),
{
    let a = Answer {
        interim: Seq::new(hs.len(), |j: int| forward_response_head(req, hs[j], cfg)),
        response: error_answer(s).response,
    };
    lemma_emit_interims_wire(req, ib, hs, cfg, ohl, obl);
    lemma_error_head(s, ohl);
    lemma_error_answer(s, m, ohl, obl, false);
    let oi = emit_interims(req, hs, cfg);
    let e = Seq::<u8>::empty();
    assert(oi + error_response(s) == oi + error_response(s) + e);
    let f = response_framing(m, error_head(s), obl);
    assert(f is NoBody || f == RespFraming::ContentLength(0));
    assert(wire_resp_body(f, obl, e, a.response.body, a.response.trailers, false));
}

pub proof fn lemma_concat_push(bs: Seq<Seq<u8>>, x: Seq<u8>)
    ensures
        concat(bs.push(x)) == concat(bs) + x,
{
    crate::proofs::m3_prefix::lemma_concat_append(bs, seq![x]);
    crate::proofs::m3_prefix::lemma_concat_one(x);
    assert(bs.push(x) =~= bs + seq![x]);
}

pub proof fn lemma_error_paired(h: ConnHist, v: ConnView, cfg: ConnConfigView, ohl: Limits, obl: BodyLimits)
    requires
        conn_config_wf(cfg),
        conn_inv(h, v, cfg),
        client_limits_ok(cfg, ohl, obl),
        v.error is Some,
    ensures
        exists|aps: Seq<Seq<Seq<u8>>>|
            #[trigger] pieces_fit_answers(v.answers, aps) && forall|m: Seq<u8>|
                (outstanding(v) ==> m == cur_req(v).method) ==> #[trigger] error_reading(h, v, cfg, aps, ohl, obl, m),
{
    let heads = started_heads(v);
    let k = v.answers.len();
    let (ubs, aps, cb) = choose|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
        #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
        && #[trigger] pieces_fit_answers(v.answers, aps)
        && #[trigger] rest_ok(v, heads, cb, cfg)
        && h.ui == concat(ubs) + v.ub
        && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb;
    let e = emit_answers(heads, v.answers, aps, cfg);
    let ms = methods_of(heads, k);
    let fwd = forward_answers(heads, v.answers, cfg);
    let s = match v.error { Some(s) => s, None => 0 };
    lemma_emitted_answers(heads, v.answers, ubs, upstream_ended(h, v), aps, cfg, ohl, obl);
    assert(h.co.subrange(concat(e).len() as int, h.co.len() as int) =~= cb);
    lemma_concat_push(e, cb);
    assert forall|m: Seq<u8>| (outstanding(v) ==> m == cur_req(v).method) implies #[trigger] error_reading(
        h,
        v,
        cfg,
        aps,
        ohl,
        obl,
        m,
    ) by {
        let hs = if outstanding(v) { v.interim } else { Seq::<ResponseHead>::empty() };
        let last = Answer {
            interim: Seq::new(hs.len(), |j: int| forward_response_head(cur_req(v), hs[j], cfg)),
            response: error_answer(s).response,
        };
        if outstanding(v) {
            let req = heads[k as int];
            assert(cur_req(v) == req);
            assert(current_ok(v, req, cb, cfg));
            let (ib, hb) = choose|ib: Seq<u8>, hb: Seq<u8>|
                v.ub == #[trigger] (ib + hb + v.bb)
                && wire_interims(ib, v.interim, cfg.resp_head_limits)
                && interims_ok(req.method, v.interim, cfg)
                && match v.fin {
                    None => hb.len() == 0 && v.bb.len() == 0 && cb == emit_interims(req, v.interim, cfg) + error_octets(v.error),
                    Some(f) => v.error is None
                        && resp_accepts(hb, f, cfg.resp_head_limits)
                        && is_final_status(f.status)
                        && response_acceptable(req.method, f, cfg)
                        && exists|pb: Seq<u8>|
                            #[trigger] resp_body_in_progress(response_framing(req.method, f, cfg.resp_body_limits), cfg.resp_body_limits, v.bb, pb)
                            && cb == emit_interims(req, v.interim, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
                };
            assert(v.fin is None);
            assert(cb == emit_interims(req, v.interim, cfg) + error_response(s));
            lemma_error_last(req, v.interim, ib, s, m, cfg, ohl, obl);
            assert(wire_answer(cb, m, last, ohl, obl, false));
        } else {
            assert(cb == error_response(s));
            assert(is_error_status(s));
            lemma_error_answer(s, m, ohl, obl, false);
            assert(last.interim =~= Seq::<ResponseHead>::empty());
            assert(last == error_answer(s));
            assert(wire_answer(cb, m, last, ohl, obl, false));
        }
        let e2 = e.push(cb);
        let ms2 = ms.push(m);
        let fwd2 = fwd.push(last);
        assert forall|i: int| 0 <= i < fwd2.len() implies wire_answer(#[trigger] e2[i], ms2[i], fwd2[i], ohl, obl, false
            && i == fwd2.len() - 1) by {
            if i < k {
                assert(e2[i] == e[i] && ms2[i] == ms[i] && fwd2[i] == fwd[i]);
                assert(wire_answer(e[i], ms[i], fwd[i], ohl, obl, false && i == fwd.len() - 1));
            } else {
                assert(e2[i] == cb && ms2[i] == m && fwd2[i] == last);
            }
        }
        assert(wire_answers(h.co, e2, ms2, fwd2, ohl, obl, false));
    }
}

pub proof fn prove_thm_error_paired()
    ensures
        thm_error_paired(),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, ohl: Limits, obl: BodyLimits|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && #[trigger] client_limits_ok(cfg, ohl, obl)
            && v.error is Some implies exists|aps: Seq<Seq<Seq<u8>>>|
            #[trigger] pieces_fit_answers(v.answers, aps) && forall|m: Seq<u8>|
                (outstanding(v) ==> m == cur_req(v).method) ==> #[trigger] error_reading(h, v, cfg, aps, ohl, obl, m) by {
        lemma_error_paired(h, v, cfg, ohl, obl);
    }
}

// ====================================================================== non-vacuity (D-097)

/// The client limits that read every forwarded head: each bound of `client_limits_ok` taken
/// exactly (the line limit the largest of its three lower bounds), and the proxy's own response
/// body limits.
pub open spec fn witness_client_head_limits(cfg: ConnConfigView) -> Limits {
    let inl = cfg.resp_head_limits;
    let p = cfg.proxy.pseudonym.len();
    let l1 = (inl.max_line_len + 1) as nat;
    let l2 = if l1 >= 36 { l1 } else { 36nat };
    let l3 = if l2 >= 9 + p { l2 } else { (9 + p) as nat };
    Limits {
        max_head_len: (inl.max_head_len + inl.max_fields + 68 + p) as usize,
        max_fields: (inl.max_fields + 3) as usize,
        max_line_len: l3 as usize,
    }
}

pub proof fn lemma_client_limits_exist(cfg: ConnConfigView)
    requires
        conn_config_wf(cfg),
    ensures
        client_limits_ok(cfg, witness_client_head_limits(cfg), cfg.resp_body_limits),
{
    let inl = cfg.resp_head_limits;
    let p = cfg.proxy.pseudonym.len();
    assert(9 + p <= usize::MAX);
    assert(36 <= usize::MAX);
}

pub proof fn prove_thm_client_limits_exist()
    ensures
        thm_client_limits_exist(),
{
    assert forall|cfg: ConnConfigView| #[trigger] conn_config_wf(cfg) implies exists|ohl: Limits, obl: BodyLimits|
        client_limits_ok(cfg, ohl, obl) by {
        lemma_client_limits_exist(cfg);
    }
}

// ====================================================================== truncation

/// Interim heads alone are not one answer.
pub proof fn lemma_cur_not_answer_none(
    req: RequestHead,
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    cfg: ConnConfigView,
    a: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        wire_interims(ib, hs, cfg.resp_head_limits),
        interims_ok(req.method, hs, cfg),
        wire_answer(emit_interims(req, hs, cfg), req.method, a, hl2, bl2, eos),
    ensures
        false,
{
    let cb = emit_interims(req, hs, cfg);
    let fis = Seq::new(hs.len(), |j: int| forward_response_head(req, hs[j], cfg));
    lemma_emit_interims_loose(req, ib, hs, cfg);
    lemma_answer_loose(cb, req.method, a, hl2, bl2, eos);
    let (ib2, hb2, bb2) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        cb == #[trigger] (ib + hb + bb) && loose_interims(ib, a.interim) && wire_response_head(hb, a.response.head)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(req.method, a.response.head, bl2),
            bl2,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        );
    assert(cb =~= ib2 + (hb2 + bb2));
    lemma_interims_not_answer(cb, fis, ib2, a.interim, hb2, a.response.head, bb2);
}

/// Loose interim heads `oi` (spelling `fis`), a final head `oh` spelling `g`, then `pb`, read as
/// one answer: its interim and final heads are those, and its body is read from exactly `pb`.
pub proof fn lemma_body_after_heads(
    oi: Seq<u8>,
    fis: Seq<ResponseHead>,
    oh: Seq<u8>,
    g: ResponseHead,
    pb: Seq<u8>,
    m: Seq<u8>,
    a: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        loose_interims(oi, fis),
        wire_response_head(oh, g),
        is_final_status(g.status),
        wire_answer(oi + oh + pb, m, a, hl2, bl2, eos),
    ensures
        wire_resp_body(response_framing(m, g, bl2), bl2, pb, a.response.body, a.response.trailers, eos),
{
    let cb = oi + oh + pb;
    lemma_answer_loose(cb, m, a, hl2, bl2, eos);
    let (ib2, hb2, bb2) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        cb == #[trigger] (ib + hb + bb) && loose_interims(ib, a.interim) && wire_response_head(hb, a.response.head)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl2),
            bl2,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        );
    assert(cb =~= ib2 + (hb2 + bb2));
    assert(cb =~= oi + (oh + pb));
    lemma_heads_prefix(oi, fis, oh, g, pb, ib2, a.interim, hb2, a.response.head, bb2);
    assert(cb =~= (oi + oh) + bb2);
    lemma_cancel(oi + oh, pb, bb2);
}

/// Interim heads and a final head written for `f`, then octets `pb`, read as one answer: its
/// body is read from exactly `pb`, under the framing of the forwarded head.
pub proof fn lemma_cur_body_reading(
    req: RequestHead,
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    f: ResponseHead,
    pb: Seq<u8>,
    cfg: ConnConfigView,
    a: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        wire_interims(ib, hs, cfg.resp_head_limits),
        interims_ok(req.method, hs, cfg),
        response_acceptable(req.method, f, cfg),
        is_final_status(f.status),
        wire_answer(
            emit_interims(req, hs, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
            req.method,
            a,
            hl2,
            bl2,
            eos,
        ),
    ensures
        wire_resp_body(
            response_framing(req.method, forward_response_head(req, f, cfg), bl2),
            bl2,
            pb,
            a.response.body,
            a.response.trailers,
            eos,
        ),
{
    let g = forward_response_head(req, f, cfg);
    let fis = Seq::new(hs.len(), |j: int| forward_response_head(req, hs[j], cfg));
    lemma_emit_interims_loose(req, ib, hs, cfg);
    lemma_forward_valid(req, f, cfg);
    lemma_resp_serialize_wire(g);
    lemma_fwd_fields(req, f, cfg);
    lemma_body_after_heads(emit_interims(req, hs, cfg), fis, serialize_response_head(g), g, pb, req.method, a, hl2, bl2, eos);
}

/// Interim heads, a final head and a body in progress are not one answer.
pub proof fn lemma_cur_not_answer_some(
    req: RequestHead,
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    f: ResponseHead,
    bb: Seq<u8>,
    pb: Seq<u8>,
    cfg: ConnConfigView,
    a: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        wire_interims(ib, hs, cfg.resp_head_limits),
        interims_ok(req.method, hs, cfg),
        response_acceptable(req.method, f, cfg),
        is_final_status(f.status),
        resp_body_in_progress(response_framing(req.method, f, cfg.resp_body_limits), cfg.resp_body_limits, bb, pb),
        wire_answer(
            emit_interims(req, hs, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
            req.method,
            a,
            hl2,
            bl2,
            eos,
        ),
    ensures
        false,
{
    lemma_cur_body_reading(req, ib, hs, f, pb, cfg, a, hl2, bl2, eos);
    lemma_progress_not_body(req, f, cfg, bb, pb, bl2, a.response.body, a.response.trailers, eos);
}

/// The answer in progress, as written so far, is not one answer.
pub proof fn lemma_cur_not_answer(
    v: ConnView,
    req: RequestHead,
    cb: Seq<u8>,
    cfg: ConnConfigView,
    a: Answer,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        current_ok(v, req, cb, cfg),
        v.error is None,
        wire_answer(cb, req.method, a, hl2, bl2, eos),
    ensures
        false,
{
    let rhl = cfg.resp_head_limits;
    let rbl = cfg.resp_body_limits;
    let (ib, hb) = choose|ib: Seq<u8>, hb: Seq<u8>|
        v.ub == #[trigger] (ib + hb + v.bb)
        && wire_interims(ib, v.interim, rhl)
        && interims_ok(req.method, v.interim, cfg)
        && match v.fin {
            None => hb.len() == 0 && v.bb.len() == 0 && cb == emit_interims(req, v.interim, cfg) + error_octets(v.error),
            Some(f) => v.error is None
                && resp_accepts(hb, f, rhl)
                && is_final_status(f.status)
                && response_acceptable(req.method, f, cfg)
                && exists|pb: Seq<u8>|
                    #[trigger] resp_body_in_progress(response_framing(req.method, f, rbl), rbl, v.bb, pb)
                    && cb == emit_interims(req, v.interim, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
        };
    match v.fin {
        None => {
            assert(cb =~= emit_interims(req, v.interim, cfg));
            lemma_cur_not_answer_none(req, ib, v.interim, cfg, a, hl2, bl2, eos);
        },
        Some(f) => {
            let pb = choose|pb: Seq<u8>|
                #[trigger] resp_body_in_progress(response_framing(req.method, f, rbl), rbl, v.bb, pb)
                && cb == emit_interims(req, v.interim, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb;
            lemma_cur_not_answer_some(req, ib, v.interim, f, v.bb, pb, cfg, a, hl2, bl2, eos);
        },
    }
}

pub proof fn lemma_incomplete(
    h: ConnHist,
    v: ConnView,
    cfg: ConnConfigView,
    bs2: Seq<Seq<u8>>,
    as2: Seq<Answer>,
    hl2: Limits,
    bl2: BodyLimits,
    eos: bool,
)
    requires
        conn_config_wf(cfg),
        conn_inv(h, v, cfg),
        outstanding(v),
        v.error is None,
        wire_answers(h.co, bs2, methods_of(started_heads(v), v.answers.len() + 1), as2, hl2, bl2, eos),
    ensures
        false,
{
    let heads = started_heads(v);
    let k = v.answers.len();
    let (ubs, aps, cb) = choose|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
        #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
        && #[trigger] pieces_fit_answers(v.answers, aps)
        && #[trigger] rest_ok(v, heads, cb, cfg)
        && h.ui == concat(ubs) + v.ub
        && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb;
    let e = emit_answers(heads, v.answers, aps, cfg);
    let ms = methods_of(heads, k);
    let ms2 = methods_of(heads, k + 1);
    let fwd = forward_answers(heads, v.answers, cfg);
    let ended = upstream_ended(h, v);
    assert forall|i: int| 0 <= i < e.len() implies loose_answer(#[trigger] e[i], ms[i], fwd[i], big_bl(), false) by {
        assert(wire_answer(ubs[i], heads[i].method, v.answers[i], cfg.resp_head_limits, cfg.resp_body_limits, ended
            && i == v.answers.len() - 1) && answer_ok(heads[i].method, v.answers[i], cfg));
        assert(concat(aps[i]) == v.answers[i].response.body);
        lemma_emit_answer_loose(heads[i], ubs[i], v.answers[i], ended && i == v.answers.len() - 1, aps[i], cfg, big_bl());
    }
    assert forall|i: int| 0 <= i < ms.len() implies #[trigger] ms2[i] == ms[i] by {}
    lemma_stream_prefix_loose(e, ms, fwd, big_bl(), cb, bs2, ms2, as2, hl2, bl2, eos);
    let bs3 = bs2.subrange(k as int, bs2.len() as int);
    let ms3 = ms2.subrange(k as int, ms2.len() as int);
    let as3 = as2.subrange(k as int, as2.len() as int);
    assert(bs3.len() == 1);
    assert(wire_answer(bs3[0], ms3[0], as3[0], hl2, bl2, eos && 0 == as3.len() - 1));
    assert(bs3.drop_first().len() == 0);
    assert(cb == concat(bs3));
    assert(concat(bs3) == bs3[0] + concat(bs3.drop_first()));
    assert(concat(bs3.drop_first()) =~= Seq::<u8>::empty());
    assert(cb =~= bs3[0]);
    let req = heads[k as int];
    assert(ms3[0] == req.method);
    assert(current_ok(v, req, cb, cfg));
    lemma_cur_not_answer(v, req, cb, cfg, as3[0], hl2, bl2, eos && 0 == as3.len() - 1);
}

pub proof fn prove_thm_incomplete_never_read()
    ensures
        thm_incomplete_never_read(),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView, bs2: Seq<Seq<u8>>, as2: Seq<Answer>, hl2: Limits,
           bl2: BodyLimits, eos: bool|
        conn_config_wf(cfg) && #[trigger] conn_inv(h, v, cfg) && outstanding(v) && v.error is None
            implies !#[trigger] wire_answers(h.co, bs2, methods_of(started_heads(v), v.answers.len() + 1), as2, hl2, bl2, eos) by {
        if wire_answers(h.co, bs2, methods_of(started_heads(v), v.answers.len() + 1), as2, hl2, bl2, eos) {
            lemma_incomplete(h, v, cfg, bs2, as2, hl2, bl2, eos);
        }
    }
}

pub proof fn prove_thm_get_delete_content_last()
    ensures
        thm_get_delete_content_last(),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView| #[trigger] conn_inv(h, v, cfg) implies {
        let heads = started_heads(v);
        &&& forall|i: int|
            0 <= i < heads.len() - 1 ==> !content_on_get_delete(#[trigger] heads[i], cfg.proxy.body_limits)
        &&& heads.len() >= 1 && heads.len() == v.answers.len() && content_on_get_delete(heads.last(), cfg.proxy.body_limits)
            ==> exchange_closes(v, cfg)
    } by {
        let heads = started_heads(v);
        if heads.len() >= 1 && heads.len() == v.answers.len() && content_on_get_delete(heads.last(), cfg.proxy.body_limits) {
            assert(closes_after(heads.last(), v.answers.last().response.head, cfg));
        }
    }
}

} // verus!
