//! M3: lemmas about the head transformation (`transform_request_head`).

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;

verus! {

// ------------------------------------------------------------------ names

pub proof fn lemma_name_lengths()
    ensures
        n_host().len() == 4,
        n_connection().len() == 10,
        n_keep_alive().len() == 10,
        n_proxy_connection().len() == 16,
        n_te().len() == 2,
        n_upgrade().len() == 7,
        n_proxy_authenticate().len() == 18,
        n_proxy_authorization().len() == 19,
        n_trailer().len() == 7,
        n_expect().len() == 6,
        n_max_forwards().len() == 12,
        n_via().len() == 3,
        name_content_length().len() == 14,
        name_transfer_encoding().len() == 17,
        coding_chunked().len() == 7,
{
}

pub proof fn lemma_eq_ic_folded(a: Seq<u8>, b: Seq<u8>)
    requires
        eq_ignore_case(a, b),
    ensures
        eq_folded(a, b),
{
    assert forall|i: int| 0 <= i < a.len() implies fold_name_octet(#[trigger] a[i]) == fold_name_octet(b[i]) by {
        assert(ascii_lower(a[i]) == ascii_lower(b[i]));
    }
}

pub proof fn lemma_eq_folded_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        eq_folded(a, b),
        eq_folded(b, c),
    ensures
        eq_folded(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies fold_name_octet(#[trigger] a[i]) == fold_name_octet(c[i]) by {
        assert(fold_name_octet(a[i]) == fold_name_octet(b[i]));
        assert(fold_name_octet(b[i]) == fold_name_octet(c[i]));
    }
}

pub proof fn lemma_eq_ic_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        eq_ignore_case(a, b),
        eq_ignore_case(b, c),
    ensures
        eq_ignore_case(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies ascii_lower(#[trigger] a[i]) == ascii_lower(c[i]) by {
        assert(ascii_lower(a[i]) == ascii_lower(b[i]));
        assert(ascii_lower(b[i]) == ascii_lower(c[i]));
    }
}

pub proof fn lemma_eq_ic_refl(a: Seq<u8>)
    ensures
        eq_ignore_case(a, a),
{
}

/// A name that folds to a refused name is never nominated by an acceptable Connection list.
pub proof fn lemma_not_nominated(fields: Seq<Field>, x: Seq<u8>)
    requires
        connection_ok(fields),
        eq_folded(x, name_content_length()) || eq_folded(x, name_transfer_encoding()) || eq_folded(x, n_host())
            || eq_folded(x, n_via()),
    ensures
        !nominated(fields, x),
{
    if nominated(fields, x) {
        let i = choose|i: int|
            0 <= i < conn_options(fields).len() && eq_ignore_case(#[trigger] conn_options(fields)[i], x);
        let o = conn_options(fields)[i];
        lemma_eq_ic_folded(o, x);
        if eq_folded(x, name_content_length()) {
            lemma_eq_folded_trans(o, x, name_content_length());
        }
        if eq_folded(x, name_transfer_encoding()) {
            lemma_eq_folded_trans(o, x, name_transfer_encoding());
        }
        if eq_folded(x, n_host()) {
            lemma_eq_folded_trans(o, x, n_host());
        }
        if eq_folded(x, n_via()) {
            lemma_eq_folded_trans(o, x, n_via());
        }
        assert(refused_option(o));
    }
}

// ------------------------------------------------------------------ kept fields

pub proof fn lemma_kept(fs: Seq<Field>, all: Seq<Field>)
    ensures
        kept_fields(fs, all).len() <= fs.len(),
        forall|j: int|
            0 <= j < kept_fields(fs, all).len() ==> !dropped_field(#[trigger] kept_fields(fs, all)[j], all)
                && fs.contains(kept_fields(fs, all)[j]),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let rest = fs.drop_first();
        lemma_kept(rest, all);
        let kr = kept_fields(rest, all);
        let k = kept_fields(fs, all);
        assert forall|j: int| 0 <= j < k.len() implies !dropped_field(#[trigger] k[j], all) && fs.contains(k[j]) by {
            if dropped_field(fs[0], all) {
                assert(k[j] == kr[j]);
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == kr[j];
                assert(fs[i + 1] == rest[i]);
            } else {
                if j == 0 {
                    assert(k[0] == fs[0]);
                    assert(fs[0] == k[j]);
                } else {
                    assert(k[j] == kr[j - 1]);
                    let i = choose|i: int| 0 <= i < rest.len() && rest[i] == kr[j - 1];
                    assert(fs[i + 1] == rest[i]);
                }
            }
        }
    }
}

pub proof fn lemma_fv_append(a: Seq<Field>, b: Seq<Field>, name: Seq<u8>)
    ensures
        field_values(a + b, name) == field_values(a, name) + field_values(b, name),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(field_values(a, name) + field_values(b, name) =~= field_values(b, name));
    } else {
        lemma_fv_append(a.drop_first(), b, name);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        if eq_ignore_case(a[0].name, name) {
            assert(field_values(a + b, name) =~= field_values(a, name) + field_values(b, name));
        }
    }
}

/// Fields named `name` are never dropped: `kept_fields` keeps all their values.
pub proof fn lemma_fv_kept_same(fs: Seq<Field>, all: Seq<Field>, name: Seq<u8>)
    requires
        forall|i: int| 0 <= i < fs.len() && eq_ignore_case(#[trigger] fs[i].name, name) ==> !dropped_field(fs[i], all),
    ensures
        field_values(kept_fields(fs, all), name) == field_values(fs, name),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let rest = fs.drop_first();
        assert forall|i: int| 0 <= i < rest.len() && eq_ignore_case(#[trigger] rest[i].name, name) implies !dropped_field(
            rest[i],
            all,
        ) by {
            assert(rest[i] == fs[i + 1]);
        }
        lemma_fv_kept_same(rest, all, name);
        if !dropped_field(fs[0], all) {
            let k = kept_fields(fs, all);
            assert(k == seq![fs[0]] + kept_fields(rest, all));
            assert(k[0] == fs[0]);
            assert(k.drop_first() =~= kept_fields(rest, all));
        }
    }
}

// ------------------------------------------------------------------ the forwarded fields

/// The fields of the forwarded head.
pub open spec fn out_fields(head: RequestHead, cfg: ProxyConfigView) -> Seq<Field> {
    kept_fields(head.fields, head.fields) + framing_fields(request_framing(head, cfg.body_limits)) + seq![
        via_field(cfg),
    ]
}

/// Where each forwarded field comes from: a kept field, the framing field, or Via.
pub proof fn lemma_out_field(head: RequestHead, cfg: ProxyConfigView, i: int)
    requires
        0 <= i < out_fields(head, cfg).len(),
    ensures
        ({
            let k = kept_fields(head.fields, head.fields);
            let fr = framing_fields(request_framing(head, cfg.body_limits));
            &&& i < k.len() ==> out_fields(head, cfg)[i] == k[i] && !dropped_field(k[i], head.fields)
                && head.fields.contains(k[i])
            &&& k.len() <= i < k.len() + fr.len() ==> out_fields(head, cfg)[i] == fr[i - k.len()]
            &&& i == k.len() + fr.len() ==> out_fields(head, cfg)[i] == via_field(cfg)
            &&& i <= k.len() + fr.len()
        }),
{
    let k = kept_fields(head.fields, head.fields);
    let fr = framing_fields(request_framing(head, cfg.body_limits));
    lemma_kept(head.fields, head.fields);
    if i < k.len() {
        assert(k[i] == kept_fields(head.fields, head.fields)[i]);
    }
}

pub proof fn lemma_valid_framing_fields(f: Framing)
    ensures
        forall|i: int| 0 <= i < framing_fields(f).len() ==> valid_field(#[trigger] framing_fields(f)[i]),
{
    lemma_name_lengths();
    match f {
        Framing::ContentLength(n) => {
            lemma_decimal_digits(n);
            let d = decimal_digits(n);
            assert(is_token(name_content_length()));
            assert forall|i: int| 0 <= i < d.len() implies is_ows_byte(#[trigger] d[i]) || is_field_vchar(d[i]) by {
                assert(is_digit(d[i]));
            }
            assert(is_digit(d[0]));
            assert(is_digit(d[d.len() - 1]));
            assert(is_field_value(d));
            assert(framing_fields(f)[0] == Field { name: name_content_length(), value: d });
        },
        Framing::Chunked => {
            assert(is_token(name_transfer_encoding()));
            assert(is_field_value(coding_chunked()));
        },
        _ => {},
    }
}

pub proof fn lemma_valid_via(cfg: ProxyConfigView)
    requires
        is_token(cfg.pseudonym),
    ensures
        valid_field(via_field(cfg)),
{
    let p = cfg.pseudonym;
    let v = seq![b'1', b'.', b'1', SP] + p;
    assert(is_token(n_via()));
    assert forall|i: int| 0 <= i < v.len() implies is_ows_byte(#[trigger] v[i]) || is_field_vchar(v[i]) by {
        if i >= 4 {
            assert(v[i] == p[i - 4]);
            assert(is_tchar(p[i - 4]));
        }
    }
    assert(v[v.len() - 1] == p[p.len() - 1]);
    assert(is_tchar(p[p.len() - 1]));
    assert(via_field(cfg).value == v);
}

// ------------------------------------------------------------------ targets

pub proof fn lemma_authority_len(u: Seq<u8>)
    ensures
        authority_len(u) <= u.len(),
    decreases u.len(),
{
    if !(u.len() == 0 || u[0] == 0x2F || u[0] == 0x3F || u[0] == 0x23) {
        lemma_authority_len(u.drop_first());
    }
}

pub proof fn lemma_pq_octet_vchar(b: u8)
    requires
        is_path_query_octet(b),
    ensures
        is_vchar(b),
{
}

/// The forwarded target is origin-form and not longer than the received one.
pub proof fn lemma_origin_target(t: Seq<u8>)
    requires
        is_origin_form(t) || is_absolute_form(t),
    ensures
        is_origin_form(origin_target(t)),
        is_request_target(origin_target(t)),
        origin_target(t).len() <= t.len(),
{
    let o = origin_target(t);
    if !is_origin_form(t) {
        let u = after_scheme(t);
        lemma_authority_len(u);
        let al = authority_len(u);
        let apq = abs_path_query(t);
        assert(apq.len() == u.len() - al);
        assert(abs_authority(t).len() == al);
        assert(al >= 1);
        if !(apq.len() >= 1 && apq[0] == 0x2F) {
            assert(o == seq![0x2Fu8] + apq);
            assert forall|i: int| 0 <= i < o.len() implies is_path_query_octet(#[trigger] o[i]) by {
                if i >= 1 {
                    assert(o[i] == apq[i - 1]);
                }
            }
            assert forall|i: int| 0 <= i < o.len() && o[i] == 0x25 implies #[trigger] pct_encoded_at(o, i) by {
                assert(i >= 1);
                assert(o[i] == apq[i - 1]);
                assert(pct_encoded_at(apq, i - 1));
                assert(o[i + 1] == apq[i]);
                assert(o[i + 2] == apq[i + 1]);
            }
        }
    }
    assert forall|i: int| 0 <= i < o.len() implies is_vchar(#[trigger] o[i]) by {
        lemma_pq_octet_vchar(o[i]);
    }
}

// ------------------------------------------------------------------ the transformation

/// Facts about the forwarded fields of an acceptable head.
pub proof fn lemma_out_fields_facts(head: RequestHead, cfg: ProxyConfigView, i: int)
    requires
        request_acceptable(head, cfg),
        0 <= i < out_fields(head, cfg).len(),
    ensures
        ({
            let f = out_fields(head, cfg)[i];
            let fr = request_framing(head, cfg.body_limits);
            &&& is_token(cfg.pseudonym) ==> valid_field(f)
            &&& is_hop_by_hop_name(f.name) ==> f == Field { name: name_transfer_encoding(), value: coding_chunked() }
            &&& !nominated(head.fields, f.name)
            &&& !is_framing_lookalike(f)
            &&& is_te_field(f) ==> fr is Chunked && f == Field { name: name_transfer_encoding(), value: coding_chunked() }
            &&& is_cl_field(f) ==> fr is ContentLength && f == Field {
                name: name_content_length(),
                value: decimal_digits(fr->ContentLength_0),
            }
            &&& !eq_ignore_case(f.name, n_host()) || head.fields.contains(f)
        }),
{
    let k = kept_fields(head.fields, head.fields);
    let fr = request_framing(head, cfg.body_limits);
    let frs = framing_fields(fr);
    let f = out_fields(head, cfg)[i];
    lemma_out_field(head, cfg, i);
    lemma_name_lengths();
    lemma_valid_framing_fields(fr);
    if is_token(cfg.pseudonym) {
        lemma_valid_via(cfg);
    }
    assert(!has_framing_lookalike(head.fields));
    if i < k.len() {
        let j = choose|j: int| 0 <= j < head.fields.len() && head.fields[j] == f;
        assert(valid_field(head.fields[j]));
        assert(!is_framing_lookalike(head.fields[j]));
    } else if i < k.len() + frs.len() {
        assert(f == frs[i - k.len()]);
        match fr {
            Framing::ContentLength(n) => {
                assert(f == Field { name: name_content_length(), value: decimal_digits(n) });
                lemma_eq_ic_folded(f.name, name_content_length());
                lemma_not_nominated(head.fields, f.name);
                assert(!eq_folded(f.name, name_transfer_encoding()));
            },
            Framing::Chunked => {
                assert(f == Field { name: name_transfer_encoding(), value: coding_chunked() });
                lemma_eq_ic_folded(f.name, name_transfer_encoding());
                lemma_not_nominated(head.fields, f.name);
                assert(!eq_folded(f.name, name_content_length()));
            },
            _ => {},
        }
    } else {
        assert(f == via_field(cfg));
        lemma_eq_ic_folded(f.name, n_via());
        lemma_not_nominated(head.fields, f.name);
    }
}

/// The values of the forwarded fields for the framing names and Host.
pub proof fn lemma_out_fv(head: RequestHead, cfg: ProxyConfigView)
    requires
        request_acceptable(head, cfg),
    ensures
        field_values(out_fields(head, cfg), n_host()) == field_values(head.fields, n_host()),
        field_values(out_fields(head, cfg), name_transfer_encoding()) == (if request_framing(head, cfg.body_limits) is Chunked {
            seq![coding_chunked()]
        } else {
            Seq::<Seq<u8>>::empty()
        }),
        field_values(out_fields(head, cfg), name_content_length()) == (match request_framing(head, cfg.body_limits) {
            Framing::ContentLength(n) => seq![decimal_digits(n)],
            _ => Seq::<Seq<u8>>::empty(),
        }),
        !has_framing_lookalike(out_fields(head, cfg)),
{
    let all = head.fields;
    let k = kept_fields(all, all);
    let fr = request_framing(head, cfg.body_limits);
    let frs = framing_fields(fr);
    let v = seq![via_field(cfg)];
    lemma_name_lengths();
    lemma_kept(all, all);
    assert(out_fields(head, cfg) == (k + frs) + v);
    // Host
    assert forall|i: int| 0 <= i < all.len() && eq_ignore_case(#[trigger] all[i].name, n_host()) implies !dropped_field(
        all[i],
        all,
    ) by {
        lemma_eq_ic_folded(all[i].name, n_host());
        lemma_not_nominated(all, all[i].name);
    }
    lemma_fv_kept_same(all, all, n_host());
    // framing names: no kept field has them
    assert forall|j: int| 0 <= j < k.len() implies !named(#[trigger] k[j], name_transfer_encoding()) && !named(
        k[j],
        name_content_length(),
    ) by {
        assert(!dropped_field(k[j], all));
    }
    lemma_fv_none(k, name_transfer_encoding());
    lemma_fv_none(k, name_content_length());
    lemma_fv_append(k + frs, v, n_host());
    lemma_fv_append(k, frs, n_host());
    lemma_fv_append(k + frs, v, name_transfer_encoding());
    lemma_fv_append(k, frs, name_transfer_encoding());
    lemma_fv_append(k + frs, v, name_content_length());
    lemma_fv_append(k, frs, name_content_length());
    assert(v.drop_first() =~= Seq::<Field>::empty());
    assert(v[0] == via_field(cfg));
    assert(via_field(cfg).name == n_via());
    assert(field_values(v.drop_first(), n_host()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v.drop_first(), name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v.drop_first(), name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v, n_host()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    match fr {
        Framing::ContentLength(n) => {
            assert(frs.drop_first() =~= Seq::<Field>::empty());
            assert(field_values(frs, n_host()) =~= Seq::<Seq<u8>>::empty());
            assert(field_values(frs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
            assert(field_values(frs, name_content_length()) =~= seq![decimal_digits(n)]);
        },
        Framing::Chunked => {
            assert(frs.drop_first() =~= Seq::<Field>::empty());
            assert(field_values(frs, n_host()) =~= Seq::<Seq<u8>>::empty());
            assert(field_values(frs, name_transfer_encoding()) =~= seq![coding_chunked()]);
            assert(field_values(frs, name_content_length()) =~= Seq::<Seq<u8>>::empty());
        },
        _ => {
            assert(field_values(frs, n_host()) =~= Seq::<Seq<u8>>::empty());
            assert(field_values(frs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
            assert(field_values(frs, name_content_length()) =~= Seq::<Seq<u8>>::empty());
        },
    }
    assert(field_values(out_fields(head, cfg), n_host()) =~= field_values(head.fields, n_host()));
    if has_framing_lookalike(out_fields(head, cfg)) {
        let i = choose|i: int| 0 <= i < out_fields(head, cfg).len() && is_framing_lookalike(#[trigger] out_fields(head, cfg)[i]);
        lemma_out_fields_facts(head, cfg, i);
    }
}

/// The Expect lines of the forwarded head: those of the received head, or none (when the
/// received Connection nominates "expect", D-105).
pub proof fn lemma_out_fv_expect(head: RequestHead, cfg: ProxyConfigView)
    requires
        request_acceptable(head, cfg),
    ensures
        field_values(out_fields(head, cfg), n_expect()) == field_values(head.fields, n_expect())
            || field_values(out_fields(head, cfg), n_expect()).len() == 0,
{
    let all = head.fields;
    let k = kept_fields(all, all);
    let fr = request_framing(head, cfg.body_limits);
    let frs = framing_fields(fr);
    let v = seq![via_field(cfg)];
    let e = n_expect();
    lemma_name_lengths();
    lemma_kept(all, all);
    assert(out_fields(head, cfg) == (k + frs) + v);
    lemma_fv_append(k + frs, v, e);
    lemma_fv_append(k, frs, e);
    assert(v[0] == via_field(cfg));
    assert(via_field(cfg).name == n_via());
    assert(field_values(v.drop_first(), e) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(v, e) =~= Seq::<Seq<u8>>::empty());
    if frs.len() > 0 {
        assert(frs.len() == 1);
        assert(frs[0].name.len() != e.len());
        assert(!eq_ignore_case(frs[0].name, e));
        assert(frs.drop_first() =~= Seq::<Field>::empty());
        assert(field_values(frs.drop_first(), e) =~= Seq::<Seq<u8>>::empty());
    }
    assert(field_values(frs, e) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(out_fields(head, cfg), e) =~= field_values(k, e));
    if nominated(all, e) {
        let o = choose|i: int| 0 <= i < conn_options(all).len() && eq_ignore_case(#[trigger] conn_options(all)[i], e);
        assert forall|j: int| 0 <= j < k.len() implies !named(#[trigger] k[j], e) by {
            assert(!dropped_field(k[j], all));
            if named(k[j], e) {
                lemma_eq_ic_sym(k[j].name, e);
                lemma_eq_ic_trans(conn_options(all)[o], e, k[j].name);
                assert(nominated(all, k[j].name));
            }
        }
        lemma_fv_none(k, e);
    } else {
        assert forall|i: int| 0 <= i < all.len() && eq_ignore_case(#[trigger] all[i].name, e) implies !dropped_field(
            all[i],
            all,
        ) by {
            if nominated(all, all[i].name) {
                let o = choose|q: int|
                    0 <= q < conn_options(all).len() && eq_ignore_case(#[trigger] conn_options(all)[q], all[i].name);
                lemma_eq_ic_trans(conn_options(all)[o], all[i].name, e);
            }
        }
        lemma_fv_kept_same(all, all, e);
    }
}

pub proof fn lemma_eq_ic_sym(a: Seq<u8>, b: Seq<u8>)
    requires
        eq_ignore_case(a, b),
    ensures
        eq_ignore_case(b, a),
{
    assert forall|i: int| 0 <= i < b.len() implies ascii_lower(#[trigger] b[i]) == ascii_lower(a[i]) by {
        assert(ascii_lower(a[i]) == ascii_lower(b[i]));
    }
}

/// The forwarded head announces the same framing.
pub proof fn lemma_out_framing(head: RequestHead, cfg: ProxyConfigView, h: RequestHead, bl: BodyLimits)
    requires
        request_acceptable(head, cfg),
        h.fields == out_fields(head, cfg),
        bl.max_content_length >= cfg.body_limits.max_content_length,
    ensures
        request_framing(h, bl) == request_framing(head, cfg.body_limits),
{
    lemma_out_fv(head, cfg);
    lemma_name_lengths();
    match request_framing(head, cfg.body_limits) {
        Framing::ContentLength(n) => {
            lemma_decimal_digits(n);
            let d = decimal_digits(n);
            assert(seq![d][0] == d);
            assert(is_content_length_value(d));
        },
        Framing::Chunked => {
            assert(seq![coding_chunked()][0] == coding_chunked());
            lemma_eq_ic_refl(coding_chunked());
        },
        _ => {},
    }
}

} // verus!
