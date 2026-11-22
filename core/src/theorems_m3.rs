//! Proofs of the M3 theorem statements of `spec/theorems_m3.rs`.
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
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::theorems_m3::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m3_output::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_out::*;
#[allow(unused_imports)]
use crate::proofs::m3_prefix::*;
#[allow(unused_imports)]
use crate::proofs::m3_boundary::*;

verus! {

pub proof fn prove_thm_decimal_digits_correct()
    ensures
        thm_decimal_digits_correct(),
{
    assert forall|n: nat|
        is_content_length_value(#[trigger] decimal_digits(n)) && decimal_value(decimal_digits(n)) == n && (n
            <= 0xffff_ffff_ffff_ffff ==> decimal_digits(n).len() <= 20) by {
        lemma_decimal_digits(n);
        if n <= 0xffff_ffff_ffff_ffff {
            lemma_pow10_20();
            lemma_decimal_digits_len(n, 20);
        }
    }
}


proof fn lemma_transform_valid(head: RequestHead, cfg: ProxyConfigView)
    requires
        proxy_config_wf(cfg),
        request_acceptable(head, cfg),
    ensures
        transform_request_head(head, cfg) matches Some(h) && valid_request_head(h) && is_origin_form(h.target),
{
    let h = transform_request_head(head, cfg)->Some_0;
    assert(h.fields == out_fields(head, cfg));
    lemma_origin_target(head.target);
    assert forall|i: int| 0 <= i < h.fields.len() implies valid_field(#[trigger] h.fields[i]) by {
        lemma_out_fields_facts(head, cfg, i);
    }
}

pub proof fn prove_thm_transform_valid()
    ensures
        thm_transform_valid(),
{
    assert forall|head: RequestHead, cfg: ProxyConfigView|
        proxy_config_wf(cfg) implies (#[trigger] transform_request_head(head, cfg) matches Some(h)
            ==> valid_request_head(h) && is_origin_form(h.target)) by {
        if request_acceptable(head, cfg) {
            lemma_transform_valid(head, cfg);
        }
    }
}

pub proof fn prove_thm_transform_framing()
    ensures
        thm_transform_framing(),
{
    assert forall|head: RequestHead, cfg: ProxyConfigView, h: RequestHead, bl: BodyLimits|
        #![trigger transform_request_head(head, cfg), request_framing(h, bl)]
        transform_request_head(head, cfg) == Some(h) && bl.max_content_length >= cfg.body_limits.max_content_length
            implies request_framing(h, bl) == request_framing(head, cfg.body_limits) && !(request_framing(
            head,
            cfg.body_limits,
        ) is Invalid) by {
        assert(request_acceptable(head, cfg));
        assert(h.fields == out_fields(head, cfg));
        lemma_out_framing(head, cfg, h, bl);
    }
}

pub proof fn prove_thm_bodiless_methods()
    ensures
        thm_bodiless_methods(),
{
    assert forall|head: RequestHead, cfg: ProxyConfigView|
        is_bodiless_method(head.method) implies (#[trigger] transform_request_head(head, cfg) matches Some(h) ==> {
            &&& h.method == head.method
            &&& head.method == m_get() || head.method == m_head() || head.method == m_delete()
            &&& head.method == m_head() ==> framing_is_empty(request_framing(head, cfg.body_limits))
                && framing_is_empty(request_framing(h, cfg.body_limits))
            &&& !(request_framing(head, cfg.body_limits) is Chunked)
            &&& !(request_framing(h, cfg.body_limits) is Chunked)
            &&& request_framing(h, cfg.body_limits) == request_framing(head, cfg.body_limits)
        }) by {
        if let Some(h) = transform_request_head(head, cfg) {
            assert(request_acceptable(head, cfg));
            assert(h.fields == out_fields(head, cfg));
            lemma_out_framing(head, cfg, h, cfg.body_limits);
            if head.method == m_head() {
                lemma_eq_ic_refl(m_head());
            }
        }
    }
}

proof fn lemma_transform_clean(head: RequestHead, cfg: ProxyConfigView)
    requires
        request_acceptable(head, cfg),
    ensures
        transform_request_head(head, cfg) matches Some(h) ==> {
            &&& forall|i: int|
                0 <= i < h.fields.len() && is_hop_by_hop_name(#[trigger] h.fields[i].name) ==> h.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                }
            &&& expect_value_ok(h.fields)
            &&& has_expect(h.fields) ==> !framing_is_empty(request_framing(h, cfg.body_limits))
            &&& forall|i: int| 0 <= i < h.fields.len() ==> !nominated(head.fields, #[trigger] h.fields[i].name)
            &&& field_values(h.fields, n_host()) == field_values(head.fields, n_host())
            &&& field_values(h.fields, n_host()).len() == 1
            &&& !has_framing_lookalike(h.fields)
        },
{
    let h = transform_request_head(head, cfg)->Some_0;
    assert(h.fields == out_fields(head, cfg));
    lemma_out_fv(head, cfg);
    lemma_out_fv_expect(head, cfg);
    lemma_out_framing(head, cfg, h, cfg.body_limits);
    assert forall|i: int| 0 <= i < h.fields.len() implies {
        &&& (is_hop_by_hop_name(#[trigger] h.fields[i].name) ==> h.fields[i] == Field {
            name: name_transfer_encoding(),
            value: coding_chunked(),
        })
        &&& !nominated(head.fields, h.fields[i].name)
    } by {
        lemma_out_fields_facts(head, cfg, i);
    }
}

pub proof fn prove_thm_transform_clean()
    ensures
        thm_transform_clean(),
{
    assert forall|head: RequestHead, cfg: ProxyConfigView|
        (#[trigger] transform_request_head(head, cfg) matches Some(h) ==> {
            &&& forall|i: int|
                0 <= i < h.fields.len() && is_hop_by_hop_name(#[trigger] h.fields[i].name) ==> h.fields[i] == Field {
                    name: name_transfer_encoding(),
                    value: coding_chunked(),
                }
            &&& expect_value_ok(h.fields)
            &&& has_expect(h.fields) ==> !framing_is_empty(request_framing(h, cfg.body_limits))
            &&& forall|i: int| 0 <= i < h.fields.len() ==> !nominated(head.fields, #[trigger] h.fields[i].name)
            &&& field_values(h.fields, n_host()) == field_values(head.fields, n_host())
            &&& field_values(h.fields, n_host()).len() == 1
            &&& !has_framing_lookalike(h.fields)
        }) by {
        if request_acceptable(head, cfg) {
            lemma_transform_clean(head, cfg);
        }
    }
}


// ====================================================================== T1

pub proof fn prove_thm_stream_unique()
    ensures
        thm_stream_unique(),
{
    assert forall|s: Seq<u8>, bs1: Seq<Seq<u8>>, a: Seq<Request>, bs2: Seq<Seq<u8>>, b: Seq<Request>, hl: Limits, bl: BodyLimits|
        #[trigger] wire_messages(s, bs1, a, hl, bl) && #[trigger] wire_messages(s, bs2, b, hl, bl) implies bs1 == bs2
            && a == b by {
        lemma_wire_messages_loose(s, bs1, a, hl, bl);
        lemma_wire_messages_loose(s, bs2, b, hl, bl);
        lemma_stream_unique2(s, bs1, a, bl, bs2, b, bl);
    }
}

pub proof fn prove_thm_stream_prefix()
    ensures
        thm_stream_prefix(),
{
    assert forall|s1: Seq<u8>, bs1: Seq<Seq<u8>>, a: Seq<Request>, s2: Seq<u8>, bs2: Seq<Seq<u8>>, b: Seq<Request>, hl: Limits, bl: BodyLimits|
        #[trigger] wire_messages(s1, bs1, a, hl, bl) && #[trigger] wire_messages(s2, bs2, b, hl, bl)
            && s1.is_prefix_of(s2) implies bs1.is_prefix_of(bs2) && a.is_prefix_of(b) by {
        lemma_wire_messages_loose(s1, bs1, a, hl, bl);
        lemma_wire_messages_loose(s2, bs2, b, hl, bl);
        lemma_stream_prefix2(s1, bs1, a, bl, s2, bs2, b, bl);
    }
}


// ====================================================================== T3

proof fn lemma_no_smuggling_strict(
    cfg: ProxyConfigView,
    s: Seq<u8>,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
    bs2: Seq<Seq<u8>>,
    parsed: Seq<Request>,
    hl2: Limits,
    bl2: BodyLimits,
)
    requires
        proxy_config_wf(cfg),
        wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        pieces_fit(reqs, pieces),
        wire_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, parsed, hl2, bl2),
    ensures
        bs2 == emits(outs, pieces, cfg.body_limits),
        parsed == outs,
        forall|i: int| 0 <= i < parsed.len() ==>
            (#[trigger] parsed[i]).body == reqs[i].body && proxy_request(reqs[i], cfg) == Some(parsed[i]),
{
    let e = emits(outs, pieces, cfg.body_limits);
    lemma_output_loose(cfg, s, bs, reqs, outs, pieces);
    lemma_wire_messages_loose(concat(e), bs2, parsed, hl2, bl2);
    lemma_stream_unique2(concat(e), e, outs, cfg.body_limits, bs2, parsed, bl2);
    assert forall|i: int| 0 <= i < parsed.len() implies
        (#[trigger] parsed[i]).body == reqs[i].body && proxy_request(reqs[i], cfg) == Some(parsed[i]) by {
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
    }
}

pub proof fn prove_thm_no_smuggling_strict()
    ensures
        thm_no_smuggling_strict(),
{
    assert forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        proxy_config_wf(cfg)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] wire_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, parsed, hl2, bl2)
        implies {
            &&& bs2 == emits(outs, pieces, cfg.body_limits)
            &&& parsed == outs
            &&& forall|i: int| 0 <= i < parsed.len() ==>
                    (#[trigger] parsed[i]).body == reqs[i].body && proxy_request(reqs[i], cfg) == Some(parsed[i])
        } by {
        lemma_no_smuggling_strict(cfg, s, bs, reqs, outs, pieces, bs2, parsed, hl2, bl2);
    }
}


// ====================================================================== T2

proof fn lemma_output_wellformed(
    cfg: ProxyConfigView,
    s: Seq<u8>,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
    out_hl: Limits,
)
    requires
        proxy_config_wf(cfg),
        out_limits_ok(cfg, out_hl),
        wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        pieces_fit(reqs, pieces),
    ensures
        wire_messages(
            concat(emits(outs, pieces, cfg.body_limits)),
            emits(outs, pieces, cfg.body_limits),
            outs,
            out_hl,
            cfg.body_limits,
        ),
{
    let e = emits(outs, pieces, cfg.body_limits);
    assert forall|i: int| 0 <= i < e.len() implies #[trigger] wire_request(e[i], outs[i], out_hl, cfg.body_limits) by {
        assert(wire_request(bs[i], reqs[i], cfg.head_limits, cfg.body_limits));
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
        assert(concat(pieces[i]) == reqs[i].body);
        lemma_emit_wire(cfg, bs[i], reqs[i], outs[i], pieces[i], out_hl);
    }
}

pub proof fn prove_thm_output_wellformed()
    ensures
        thm_output_wellformed(),
{
    assert forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, out_hl: Limits|
        proxy_config_wf(cfg)
        && #[trigger] out_limits_ok(cfg, out_hl)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        implies wire_messages(
            concat(emits(outs, pieces, cfg.body_limits)),
            emits(outs, pieces, cfg.body_limits),
            outs,
            out_hl,
            cfg.body_limits,
        ) by {
        lemma_output_wellformed(cfg, s, bs, reqs, outs, pieces, out_hl);
    }
}


// ====================================================================== lenient recipient

pub proof fn prove_thm_lenient_superset()
    ensures
        thm_lenient_superset(),
{
    assert forall|b: Seq<u8>, r: Request, hl: Limits, bl: BodyLimits|
        #[trigger] wire_request(b, r, hl, bl) implies lenient_request(b, r.body) by {
        lemma_lenient_superset(b, r, hl, bl);
    }
}


proof fn lemma_no_smuggling_lenient(
    cfg: ProxyConfigView,
    s: Seq<u8>,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    outs: Seq<Request>,
    pieces: Seq<Seq<Seq<u8>>>,
    bs2: Seq<Seq<u8>>,
    bodies2: Seq<Seq<u8>>,
)
    requires
        proxy_config_wf(cfg),
        wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits),
        proxy_maps(reqs, outs, cfg),
        pieces_fit(reqs, pieces),
        lenient_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, bodies2),
    ensures
        bs2 == emits(outs, pieces, cfg.body_limits),
        forall|i: int| 0 <= i < bodies2.len() ==> #[trigger] bodies2[i] == reqs[i].body,
{
    let e = emits(outs, pieces, cfg.body_limits);
    let bodies = Seq::new(outs.len(), |i: int| outs[i].body);
    assert forall|i: int| 0 <= i < e.len() implies #[trigger] canon_msg(e[i], bodies[i]) by {
        assert(wire_request(bs[i], reqs[i], cfg.head_limits, cfg.body_limits));
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
        assert(concat(pieces[i]) == reqs[i].body);
        lemma_emit_canon(cfg, bs[i], reqs[i], outs[i], pieces[i]);
    }
    lemma_lenient_stream(e, bodies, bs2, bodies2);
    assert forall|i: int| 0 <= i < bodies2.len() implies #[trigger] bodies2[i] == reqs[i].body by {
        assert(proxy_request(reqs[i], cfg) == Some(outs[i]));
        assert(bodies2[i] == bodies[i]);
    }
}

pub proof fn prove_thm_no_smuggling_lenient()
    ensures
        thm_no_smuggling_lenient(),
{
    assert forall|cfg: ProxyConfigView, s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>,
           pieces: Seq<Seq<Seq<u8>>>, bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
        proxy_config_wf(cfg)
        && #[trigger] wire_messages(s, bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] lenient_messages(concat(emits(outs, pieces, cfg.body_limits)), bs2, bodies2)
        implies {
            &&& bs2 == emits(outs, pieces, cfg.body_limits)
            &&& forall|i: int| 0 <= i < bodies2.len() ==> #[trigger] bodies2[i] == reqs[i].body
        } by {
        lemma_no_smuggling_lenient(cfg, s, bs, reqs, outs, pieces, bs2, bodies2);
    }
}


// ====================================================================== head then body

pub proof fn prove_thm_head_then_body()
    ensures
        thm_head_then_body(),
{
    assert forall|hb: Seq<u8>, head: RequestHead, pre: BodyProgress, input: Seq<u8>, out: StepOutcome, hl: Limits, bl: BodyLimits|
        #[trigger] accepts(hb, head, hl) && #[trigger] decode_step_contract(
            request_framing(head, bl),
            bl,
            pre,
            input,
            out,
        ) implies (out.status matches StepStatusView::Done { trailers } ==> wire_request(
            hb + advance(pre, input, out).consumed,
            Request { head: head, body: advance(pre, input, out).data, trailers: trailers },
            hl,
            bl,
        )) by {
        if out.status is Done {
            let trailers = out.status->Done_trailers;
            let post = advance(pre, input, out);
            let r = Request { head: head, body: post.data, trailers: trailers };
            assert(wire_body(request_framing(r.head, bl), bl, post.consumed, r.body, r.trailers));
            assert(wire_request(hb + post.consumed, r, hl, bl));
        }
    }
}


// ====================================================================== T5

pub proof fn prove_thm_emitted_is_prefix()
    ensures
        thm_emitted_is_prefix(),
{
    assert forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>, ext: Seq<u8>, bs2: Seq<Seq<u8>>,
           reqs2: Seq<Request>, outs2: Seq<Request>|
        proxy_config_wf(cfg)
        && #[trigger] proxy_inv(consumed, emitted, cfg)
        && #[trigger] wire_messages(consumed + ext, bs2, reqs2, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs2, outs2, cfg)
        implies exists|pieces2: Seq<Seq<Seq<u8>>>|
            #[trigger] pieces_fit(reqs2, pieces2)
            && emitted.is_prefix_of(concat(emits(outs2, pieces2, cfg.body_limits))) by {
        let pieces2 = lemma_emitted_is_prefix(cfg, consumed, emitted, ext, bs2, reqs2, outs2);
        assert(pieces_fit(reqs2, pieces2));
    }
}

// ====================================================================== boundaries, close

/// The witnesses of `proxy_inv`.
proof fn lemma_inv_parts(consumed: Seq<u8>, emitted: Seq<u8>, cfg: ProxyConfigView) -> (r: (
    Seq<Seq<u8>>,
    Seq<Request>,
    Seq<Request>,
    Seq<Seq<Seq<u8>>>,
    Seq<u8>,
    Seq<u8>,
))
    requires
        proxy_inv(consumed, emitted, cfg),
    ensures
        wire_messages(concat(r.0), r.0, r.1, cfg.head_limits, cfg.body_limits),
        proxy_maps(r.1, r.2, cfg),
        pieces_fit(r.1, r.3),
        partial_ok(r.4, r.5, cfg),
        consumed == concat(r.0) + r.4,
        emitted == concat(emits(r.2, r.3, cfg.body_limits)) + r.5,
        close_only_last(r.1),
        r.1.len() >= 1 && has_close(r.1.last().head) ==> r.4.len() == 0,
{
    choose|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>, tail: Seq<u8>,
           partial: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits)
        && #[trigger] proxy_maps(reqs, outs, cfg)
        && #[trigger] pieces_fit(reqs, pieces)
        && #[trigger] partial_ok(tail, partial, cfg)
        && consumed == concat(bs) + tail
        && emitted == concat(emits(outs, pieces, cfg.body_limits)) + partial
        && close_only_last(reqs)
        && (reqs.len() >= 1 && has_close(reqs.last().head) ==> tail.len() == 0)
}

pub proof fn prove_thm_boundary_output()
    ensures
        thm_boundary_output(),
{
    assert forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>|
        proxy_config_wf(cfg) && #[trigger] proxy_inv(consumed, emitted, cfg) && #[trigger] at_boundary(consumed, cfg)
            implies exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>|
            #[trigger] wire_messages(consumed, bs, reqs, cfg.head_limits, cfg.body_limits)
            && #[trigger] proxy_maps(reqs, outs, cfg)
            && #[trigger] pieces_fit(reqs, pieces)
            && emitted == concat(emits(outs, pieces, cfg.body_limits)) by {
        let (bs, reqs, outs, pieces, tail, partial) = lemma_inv_parts(consumed, emitted, cfg);
        let (bs2, reqs2, outs2) = choose|bs2: Seq<Seq<u8>>, reqs2: Seq<Request>, outs2: Seq<Request>|
            #[trigger] wire_messages(consumed, bs2, reqs2, cfg.head_limits, cfg.body_limits) && #[trigger] proxy_maps(
                reqs2,
                outs2,
                cfg,
            );
        assert(consumed.is_prefix_of(concat(bs) + tail)) by {
            assert(consumed.subrange(0, consumed.len() as int) =~= consumed);
        }
        lemma_no_request_in_tail(cfg, bs, reqs, tail, partial, consumed, bs2, reqs2);
        lemma_partial_empty(tail, partial, cfg);
        assert(consumed =~= concat(bs));
        assert(emitted =~= concat(emits(outs, pieces, cfg.body_limits)));
        assert(wire_messages(consumed, bs, reqs, cfg.head_limits, cfg.body_limits));
        assert(proxy_maps(reqs, outs, cfg));
        assert(pieces_fit(reqs, pieces));
    }
}

pub proof fn prove_thm_close_is_final()
    ensures
        thm_close_is_final(),
{
    assert forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>, c2: Seq<u8>, bs2: Seq<Seq<u8>>,
           reqs2: Seq<Request>|
        proxy_config_wf(cfg)
        && #[trigger] proxy_inv(consumed, emitted, cfg)
        && #[trigger] wire_messages(c2, bs2, reqs2, cfg.head_limits, cfg.body_limits)
        && c2.is_prefix_of(consumed)
        && reqs2.len() >= 1
        && has_close(reqs2.last().head)
        implies consumed == c2 && exists|outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>|
            #[trigger] proxy_maps(reqs2, outs, cfg)
            && #[trigger] pieces_fit(reqs2, pieces)
            && emitted == concat(emits(outs, pieces, cfg.body_limits)) by {
        let hl = cfg.head_limits;
        let bl = cfg.body_limits;
        let (bs, reqs, outs, pieces, tail, partial) = lemma_inv_parts(consumed, emitted, cfg);
        let a = concat(bs);
        lemma_no_request_in_tail(cfg, bs, reqs, tail, partial, c2, bs2, reqs2);
        assert(c2.is_prefix_of(a)) by {
            assert(a.subrange(0, c2.len() as int) =~= c2) by {
                assert forall|i: int| 0 <= i < c2.len() implies #[trigger] a.subrange(0, c2.len() as int)[i] == c2[i] by {
                    assert(c2[i] == consumed.subrange(0, c2.len() as int)[i]);
                    assert(consumed[i] == a[i]);
                }
            }
        }
        lemma_wire_messages_loose(c2, bs2, reqs2, hl, bl);
        lemma_wire_messages_loose(a, bs, reqs, hl, bl);
        lemma_stream_prefix2(c2, bs2, reqs2, bl, a, bs, reqs, bl);
        let k2 = bs2.len() as int;
        assert(reqs2.last() == reqs[k2 - 1]);
        if k2 < reqs.len() {
            assert(!has_close(reqs[k2 - 1].head));
        }
        assert(bs2 =~= bs);
        assert(reqs2 =~= reqs);
        lemma_partial_empty(tail, partial, cfg);
        assert(consumed =~= a);
        assert(emitted =~= concat(emits(outs, pieces, bl)));
        assert(proxy_maps(reqs2, outs, cfg));
        assert(pieces_fit(reqs2, pieces));
    }
}

// ====================================================================== the headline

pub proof fn lemma_end_to_end(cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>)
    requires
        proxy_config_wf(cfg),
        proxy_inv(consumed, emitted, cfg),
    ensures
        end_to_end(consumed, emitted, cfg),
{
    let (bs, reqs, outs, pieces, tail, partial) = lemma_inv_parts(consumed, emitted, cfg);
    let e = emits(outs, pieces, cfg.body_limits);
    prove_thm_no_smuggling_strict();
    prove_thm_no_smuggling_lenient();
    assert forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        #[trigger] wire_messages(concat(e), bs2, parsed, hl2, bl2) implies bs2 == e && parsed == outs && forall|i: int|
            0 <= i < parsed.len() ==> (#[trigger] parsed[i]).body == reqs[i].body by {
        assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits));
        assert(proxy_maps(reqs, outs, cfg));
        assert(pieces_fit(reqs, pieces));
    }
    assert forall|bs2: Seq<Seq<u8>>, bodies2: Seq<Seq<u8>>|
        #[trigger] lenient_messages(concat(e), bs2, bodies2) implies bs2 == e && forall|i: int|
            0 <= i < bodies2.len() ==> #[trigger] bodies2[i] == reqs[i].body by {
        assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits));
        assert(proxy_maps(reqs, outs, cfg));
        assert(pieces_fit(reqs, pieces));
    }
    assert(strict_reading_unique(e, outs, reqs));
    assert(lenient_reading_unique(e, reqs));
    assert(partial_ok(tail, partial, cfg));
}

pub proof fn prove_thm_end_to_end()
    ensures
        thm_end_to_end(),
{
    assert forall|cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>|
        proxy_config_wf(cfg) && #[trigger] proxy_inv(consumed, emitted, cfg) implies end_to_end(consumed, emitted, cfg) by {
        lemma_end_to_end(cfg, consumed, emitted);
    }
}

} // verus!
