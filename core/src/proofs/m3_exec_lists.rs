//! M3 exec support: lemmas that link the exec scanning of list values (comma positions,
//! OWS trimming), of field lines and of authorities to the spec functions of
//! `spec/transform.rs` and `spec/target.rs`.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient::*;

verus! {

// ------------------------------------------------------------------ queries on list elements

/// The question asked about one connection option `e`: with `bad`, "is `e` not allowed"
/// (neither empty nor a token, or refused); otherwise "is `e` the name `name` up to case".
pub open spec fn qholds(bad: bool, name: Seq<u8>, e: Seq<u8>) -> bool {
    if bad {
        !((e.len() == 0 || is_token(e)) && !refused_option(e))
    } else {
        eq_ignore_case(e, name)
    }
}

/// Some element of `xs` answers the question with yes.
pub open spec fn any_q(xs: Seq<Seq<u8>>, bad: bool, name: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < xs.len() && qholds(bad, name, #[trigger] xs[i])
}

pub proof fn lemma_any_append(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, bad: bool, name: Seq<u8>)
    ensures
        any_q(a + b, bad, name) == (any_q(a, bad, name) || any_q(b, bad, name)),
{
    let c = a + b;
    if any_q(c, bad, name) {
        let i = choose|i: int| 0 <= i < c.len() && qholds(bad, name, #[trigger] c[i]);
        if i < a.len() {
            assert(c[i] == a[i]);
        } else {
            assert(c[i] == b[i - a.len()]);
        }
    }
    if any_q(a, bad, name) {
        let i = choose|i: int| 0 <= i < a.len() && qholds(bad, name, #[trigger] a[i]);
        assert(c[i] == a[i]);
    }
    if any_q(b, bad, name) {
        let i = choose|i: int| 0 <= i < b.len() && qholds(bad, name, #[trigger] b[i]);
        assert(c[i + a.len()] == b[i]);
    }
}

pub proof fn lemma_any_one(x: Seq<u8>, bad: bool, name: Seq<u8>)
    ensures
        any_q(seq![x], bad, name) == qholds(bad, name, x),
{
    assert(seq![x][0] == x);
}

pub proof fn lemma_any_empty(bad: bool, name: Seq<u8>)
    ensures
        !any_q(Seq::<Seq<u8>>::empty(), bad, name),
{
}

/// `connection_ok` and `nominated` are questions about the connection options.
pub proof fn lemma_conn_queries(fields: Seq<Field>, name: Seq<u8>)
    ensures
        connection_ok(fields) == !any_q(conn_options(fields), true, name),
        nominated(fields, name) == any_q(conn_options(fields), false, name),
{
    let xs = conn_options(fields);
    if any_q(xs, true, name) {
        let i = choose|i: int| 0 <= i < xs.len() && qholds(true, name, #[trigger] xs[i]);
        assert(!((xs[i].len() == 0 || is_token(xs[i])) && !refused_option(xs[i])));
    }
    if !connection_ok(fields) {
        let i = choose|i: int|
            0 <= i < xs.len() && !((xs[i].len() == 0 || is_token(xs[i])) && !refused_option(#[trigger] xs[i]));
        assert(qholds(true, name, xs[i]));
    }
    if any_q(xs, false, name) {
        let i = choose|i: int| 0 <= i < xs.len() && qholds(false, name, #[trigger] xs[i]);
        assert(eq_ignore_case(xs[i], name));
    }
    if nominated(fields, name) {
        let i = choose|i: int| 0 <= i < xs.len() && eq_ignore_case(#[trigger] xs[i], name);
        assert(qholds(false, name, xs[i]));
    }
}

// ------------------------------------------------------------------ elements_of, list_elements

pub proof fn lemma_elements_of_push(vals: Seq<Seq<u8>>, v: Seq<u8>)
    ensures
        elements_of(vals.push(v)) == elements_of(vals) + list_elements(v),
    decreases vals.len(),
{
    let w = vals.push(v);
    if vals.len() == 0 {
        assert(w[0] == v);
        assert(w.drop_first() =~= Seq::<Seq<u8>>::empty());
        assert(elements_of(w.drop_first()) =~= Seq::<Seq<u8>>::empty());
        assert(elements_of(w) =~= elements_of(vals) + list_elements(v));
    } else {
        lemma_elements_of_push(vals.drop_first(), v);
        assert(w[0] == vals[0]);
        assert(w.drop_first() =~= vals.drop_first().push(v));
        assert(elements_of(w) =~= elements_of(vals) + list_elements(v));
    }
}

/// `comma_pos` found by a scan.
pub proof fn lemma_comma_pos_at(r: Seq<u8>, k: int)
    requires
        0 <= k <= r.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] r[j] != 0x2C,
        k == r.len() || r[k] == 0x2C,
    ensures
        comma_pos(r) == k,
    decreases k,
{
    if k > 0 {
        let d = r.drop_first();
        assert forall|j: int| 0 <= j < k - 1 implies #[trigger] d[j] != 0x2C by {
            assert(d[j] == r[j + 1]);
        }
        if k < r.len() {
            assert(d[k - 1] == r[k]);
        }
        assert(r[0] != 0x2C);
        lemma_comma_pos_at(d, k - 1);
    }
}

/// One step of the list scan: the first item of `r` ends at its first comma `k`.
pub proof fn lemma_list_step(r: Seq<u8>, k: int)
    requires
        0 <= k <= r.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] r[j] != 0x2C,
        k == r.len() || r[k] == 0x2C,
    ensures
        k < r.len() ==> list_elements(r) == seq![trim_ows(r.subrange(0, k))] + list_elements(
            r.subrange(k + 1, r.len() as int),
        ),
        k == r.len() ==> list_elements(r) == seq![trim_ows(r)],
{
    lemma_comma_pos_at(r, k);
    let f = |x: Seq<u8>| trim_ows(x);
    if k < r.len() {
        let rest = r.subrange(k + 1, r.len() as int);
        assert(list_items(r) == seq![r.subrange(0, k)] + list_items(rest));
        assert((seq![r.subrange(0, k)] + list_items(rest)).map_values(f) =~= seq![trim_ows(r.subrange(0, k))]
            + list_items(rest).map_values(f));
    } else {
        assert(list_items(r) == seq![r]);
        assert(seq![r].map_values(f) =~= seq![trim_ows(r)]);
    }
}

/// OWS trimming found by a scan: `a` skips leading OWS, `b` drops trailing OWS.
pub proof fn lemma_trim_at(s: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
        forall|j: int| 0 <= j < a ==> is_ows_byte(#[trigger] s[j]),
        forall|j: int| b <= j < s.len() ==> is_ows_byte(#[trigger] s[j]),
        a < b ==> !is_ows_byte(s[a]) && !is_ows_byte(s[b - 1]),
    ensures
        trim_ows(s) == s.subrange(a, b),
{
    let o1 = s.subrange(0, a);
    let v = s.subrange(a, b);
    let o2 = s.subrange(b, s.len() as int);
    assert forall|j: int| 0 <= j < o1.len() implies is_ows_byte(#[trigger] o1[j]) by {
        assert(o1[j] == s[j]);
    }
    assert forall|j: int| 0 <= j < o2.len() implies is_ows_byte(#[trigger] o2[j]) by {
        assert(o2[j] == s[b + j]);
    }
    if v.len() >= 1 {
        assert(v[0] == s[a]);
        assert(v.last() == s[b - 1]);
    }
    lemma_trim(o1, v, o2);
    assert(o1 + v + o2 =~= s);
}

// ------------------------------------------------------------------ authority_len

pub proof fn lemma_authority_len_at(u: Seq<u8>, k: int)
    requires
        0 <= k <= u.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] u[j] != 0x2F && u[j] != 0x3F && u[j] != 0x23,
        k == u.len() || u[k] == 0x2F || u[k] == 0x3F || u[k] == 0x23,
    ensures
        authority_len(u) == k,
    decreases k,
{
    if k > 0 {
        let d = u.drop_first();
        assert forall|j: int| 0 <= j < k - 1 implies #[trigger] d[j] != 0x2F && d[j] != 0x3F && d[j] != 0x23 by {
            assert(d[j] == u[j + 1]);
        }
        if k < u.len() {
            assert(d[k - 1] == u[k]);
        }
        assert(u[0] != 0x2F && u[0] != 0x3F && u[0] != 0x23);
        lemma_authority_len_at(d, k - 1);
    }
}

// ------------------------------------------------------------------ field values and lists

/// Connection options of a prefix of the fields, one more field.
pub proof fn lemma_conn_push(fs: Seq<Field>, f: Field)
    ensures
        elements_of(field_values(fs.push(f), n_connection())) == if named(f, n_connection()) {
            elements_of(field_values(fs, n_connection())) + list_elements(f.value)
        } else {
            elements_of(field_values(fs, n_connection()))
        },
{
    lemma_fv_push(fs, f, n_connection());
    if named(f, n_connection()) {
        lemma_elements_of_push(field_values(fs, n_connection()), f.value);
    }
}

/// `kept_fields` of a prefix, one more field.
pub proof fn lemma_kept_push(fs: Seq<Field>, f: Field, all: Seq<Field>)
    ensures
        kept_fields(fs.push(f), all) == if dropped_field(f, all) {
            kept_fields(fs, all)
        } else {
            kept_fields(fs, all).push(f)
        },
    decreases fs.len(),
{
    let w = fs.push(f);
    if fs.len() == 0 {
        assert(w[0] == f);
        assert(w.drop_first() =~= Seq::<Field>::empty());
        assert(kept_fields(w.drop_first(), all) =~= Seq::<Field>::empty());
        if dropped_field(f, all) {
            assert(kept_fields(w, all) =~= kept_fields(fs, all));
        } else {
            assert(kept_fields(w, all) =~= kept_fields(fs, all).push(f));
        }
    } else {
        lemma_kept_push(fs.drop_first(), f, all);
        assert(w[0] == fs[0]);
        assert(w.drop_first() =~= fs.drop_first().push(f));
        if dropped_field(f, all) {
            assert(kept_fields(w, all) =~= kept_fields(fs, all));
        } else {
            assert(kept_fields(w, all) =~= kept_fields(fs, all).push(f));
        }
    }
}

} // verus!
