//! M4: the forwarded response head: its fields, their validity, framing and cleanliness.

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
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;

verus! {

/// The fixed fields the proxy may add, by part.
pub open spec fn fwd_close(req: RequestHead, h: ResponseHead, cfg: ConnConfigView) -> Seq<Field> {
    if is_final_status(h.status) && closes_after(req, h, cfg) {
        seq![close_field()]
    } else {
        Seq::<Field>::empty()
    }
}

pub open spec fn fwd_rf(req: RequestHead, h: ResponseHead, cfg: ConnConfigView) -> Seq<Field> {
    resp_framing_fields(h, response_framing(req.method, h, cfg.resp_body_limits))
}

pub open spec fn te_chunked_field() -> Field {
    Field { name: name_transfer_encoding(), value: coding_chunked() }
}

pub proof fn lemma_fwd_fields(req: RequestHead, h: ResponseHead, cfg: ConnConfigView)
    ensures
        forward_response_head(req, h, cfg).fields == kept_fields(h.fields, h.fields) + fwd_rf(req, h, cfg) + fwd_close(
            req,
            h,
            cfg,
        ) + seq![via_field(cfg.proxy)],
        forward_response_head(req, h, cfg).status == h.status,
        forward_response_head(req, h, cfg).reason == h.reason,
{
}

/// Facts about the framing of an acceptable head and the framing field the proxy writes.
pub proof fn lemma_rf_facts(req: RequestHead, h: ResponseHead, cfg: ConnConfigView)
    requires
        response_acceptable(req.method, h, cfg),
    ensures
        ({
            let f = response_framing(req.method, h, cfg.resp_body_limits);
            let rf = fwd_rf(req, h, cfg);
            &&& !(f is Invalid)
            &&& !has_framing_lookalike(h.fields)
            &&& rf.len() <= 1
            &&& forall|j: int|
                0 <= j < rf.len() ==> #[trigger] rf[j] == te_chunked_field() || (rf[j].name == name_content_length()
                    && is_content_length_value(rf[j].value))
            &&& f is NoBody ==> forall|j: int| 0 <= j < rf.len() ==> (#[trigger] rf[j]).name == name_content_length()
                && decimal_value(rf[j].value) <= 0xffff_ffff_ffff_ffffu64
            &&& f is NoBody && (is_interim_status(h.status) || h.status == 204) ==> rf.len() == 0
            &&& f matches RespFraming::ContentLength(n) ==> rf == seq![Field { name: name_content_length(), value: decimal_digits(n) }]
                && n <= cfg.resp_body_limits.max_content_length
            &&& (f is Chunked || f is UntilClose) ==> rf == seq![te_chunked_field()]
        }),
{
    let f = response_framing(req.method, h, cfg.resp_body_limits);
    let bl = cfg.resp_body_limits;
    let fo = fields_only(h.fields);
    assert(fo.fields == h.fields);
    let cl = field_values(h.fields, name_content_length());
    match f {
        RespFraming::NoBody => {
            if is_interim_status(h.status) || h.status == 204 {
                assert(fwd_rf(req, h, cfg) =~= Seq::<Field>::empty());
            } else {
                assert(!(request_framing(fo, any_length(bl)) is Invalid));
                if cl.len() == 1 {
                    assert(is_content_length_value(cl[0]));
                    let rf = fwd_rf(req, h, cfg);
                    assert(rf == seq![Field { name: name_content_length(), value: cl[0] }]);
                }
            }
        },
        RespFraming::ContentLength(n) => {
            lemma_decimal_digits(n);
            let d = decimal_digits(n);
            assert(is_content_length_value(d));
        },
        _ => {},
    }
}

/// Facts about each field of the forwarded head.
pub proof fn lemma_fwd_field(req: RequestHead, h: ResponseHead, cfg: ConnConfigView, i: int)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        0 <= i < forward_response_head(req, h, cfg).fields.len(),
    ensures
        ({
            let g = forward_response_head(req, h, cfg).fields[i];
            &&& valid_field(g)
            &&& is_hop_by_hop_name(g.name) ==> g == te_chunked_field() || g == close_field()
            &&& !nominated(h.fields, g.name) || g == close_field()
            &&& !is_framing_lookalike(g)
            &&& g == close_field() ==> is_final_status(h.status) && closes_after(req, h, cfg)
            &&& !is_te_field(g) || g == te_chunked_field()
            &&& !is_cl_field(g) || g.name == name_content_length()
        }),
{
    let k = kept_fields(h.fields, h.fields);
    let rf = fwd_rf(req, h, cfg);
    let cs = fwd_close(req, h, cfg);
    let v = seq![via_field(cfg.proxy)];
    lemma_fwd_fields(req, h, cfg);
    let gs = forward_response_head(req, h, cfg).fields;
    let g = gs[i];
    lemma_name_lengths();
    lemma_rf_facts(req, h, cfg);
    lemma_kept(h.fields, h.fields);
    assert(n_connection().len() == 10 && n_close().len() == 5);
    if i < k.len() {
        assert(g == k[i]);
        assert(!dropped_field(g, h.fields));
        let j = choose|j: int| 0 <= j < h.fields.len() && h.fields[j] == g;
        assert(valid_field(h.fields[j]));
        assert(!is_framing_lookalike(h.fields[j]));
        if g == close_field() {
            assert(eq_ignore_case(g.name, n_connection()));
            assert(false);
        }
        if g == te_chunked_field() {
            assert(eq_ignore_case(g.name, name_transfer_encoding()));
        }
        assert(!is_te_field(g));
    } else if i < k.len() + rf.len() {
        let r = rf[i - k.len()];
        assert(g == r);
        assert(r == te_chunked_field() || (r.name == name_content_length() && is_content_length_value(r.value)));
        if r == te_chunked_field() {
            assert(is_token(name_transfer_encoding()));
            assert(is_field_value(coding_chunked()));
            lemma_eq_ic_folded(g.name, name_transfer_encoding());
            lemma_not_nominated(h.fields, g.name);
            assert(!eq_folded(g.name, name_content_length()));
        } else {
            assert(is_token(name_content_length()));
            assert forall|q: int| 0 <= q < r.value.len() implies is_ows_byte(#[trigger] r.value[q])
                || is_field_vchar(r.value[q]) by {
                assert(is_digit(r.value[q]));
            }
            assert(is_digit(r.value[0]));
            assert(is_digit(r.value[r.value.len() - 1]));
            assert(is_field_value(r.value));
            lemma_eq_ic_refl(name_content_length());
            lemma_eq_ic_folded(g.name, name_content_length());
            lemma_not_nominated(h.fields, g.name);
            assert(!eq_folded(g.name, name_transfer_encoding()));
        }
    } else if i < k.len() + rf.len() + cs.len() {
        assert(cs.len() == 1);
        assert(g == close_field());
        assert(is_token(n_connection()));
        assert(is_field_value(n_close()));
    } else {
        assert(g == via_field(cfg.proxy));
        lemma_valid_via(cfg.proxy);
        lemma_eq_ic_folded(g.name, n_via());
        lemma_not_nominated(h.fields, g.name);
    }
}

/// Values of one-field sequences.
pub proof fn lemma_fv_one_field(f: Field, name: Seq<u8>)
    ensures
        field_values(seq![f], name) == (if eq_ignore_case(f.name, name) {
            seq![f.value]
        } else {
            Seq::<Seq<u8>>::empty()
        }),
{
    let s = seq![f];
    assert(s.drop_first() =~= Seq::<Field>::empty());
    assert(s[0] == f);
    assert(field_values(s.drop_first(), name) == Seq::<Seq<u8>>::empty());
    if eq_ignore_case(f.name, name) {
        assert(field_values(s, name) == seq![f.value] + field_values(s.drop_first(), name));
        assert(field_values(s, name) =~= seq![f.value]);
    } else {
        assert(field_values(s, name) == field_values(s.drop_first(), name));
    }
}

/// The framing field values of the forwarded head are those of the proxy's framing field.
pub proof fn lemma_fwd_fv(req: RequestHead, h: ResponseHead, cfg: ConnConfigView, name: Seq<u8>)
    requires
        conn_config_wf(cfg),
        response_acceptable(req.method, h, cfg),
        name == name_content_length() || name == name_transfer_encoding(),
    ensures
        field_values(forward_response_head(req, h, cfg).fields, name) == field_values(fwd_rf(req, h, cfg), name),
        !has_framing_lookalike(forward_response_head(req, h, cfg).fields),
{
    let all = h.fields;
    let k = kept_fields(all, all);
    let rf = fwd_rf(req, h, cfg);
    let cs = fwd_close(req, h, cfg);
    let v = seq![via_field(cfg.proxy)];
    lemma_fwd_fields(req, h, cfg);
    lemma_name_lengths();
    lemma_kept(all, all);
    assert(n_connection().len() == 10);
    assert forall|j: int| 0 <= j < k.len() implies !named(#[trigger] k[j], name) by {
        assert(!dropped_field(k[j], all));
    }
    lemma_fv_none(k, name);
    lemma_fv_append(k, rf, name);
    lemma_fv_append(k + rf, cs, name);
    lemma_fv_append(k + rf + cs, v, name);
    lemma_fv_one_field(via_field(cfg.proxy), name);
    if cs.len() == 1 {
        lemma_fv_one_field(close_field(), name);
    } else {
        assert(field_values(cs, name) =~= Seq::<Seq<u8>>::empty());
    }
    assert(field_values(k, name) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(forward_response_head(req, h, cfg).fields, name) =~= field_values(rf, name));
    let gs = forward_response_head(req, h, cfg).fields;
    if has_framing_lookalike(gs) {
        let i = choose|i: int| 0 <= i < gs.len() && is_framing_lookalike(#[trigger] gs[i]);
        lemma_fwd_field(req, h, cfg, i);
    }
}

} // verus!
