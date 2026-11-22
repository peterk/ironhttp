//! Verified concrete examples for M3: evidence that the transformation is neither vacuous (it
//! forwards ordinary requests, and forwards them as intended) nor lax (it refuses the M3
//! attack shapes). Not part of the spec proper; nothing else depends on this file.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::target::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::stream::*;
#[allow(unused_imports)]
use super::recipient::*;
#[allow(unused_imports)]
use super::proxy_contract::*;
#[allow(unused_imports)]
use super::sanity::*;
#[allow(unused_imports)]
use super::sanity_m2::*;

verus! {

// ---------------------------------------------------------------- concrete values

pub open spec fn cfg() -> ProxyConfigView {
    ProxyConfigView {
        pseudonym: seq![b'p'],
        head_limits: Limits { max_head_len: 1000, max_fields: 20, max_line_len: 200 },
        body_limits: BodyLimits { max_content_length: 1000, max_trailer_len: 100, max_trailer_fields: 10 },
    }
}

pub open spec fn s_get() -> Seq<u8> { seq![b'G', b'E', b'T'] }
pub open spec fn s_post() -> Seq<u8> { seq![b'P', b'O', b'S', b'T'] }
pub open spec fn s_slash() -> Seq<u8> { seq![b'/'] }
pub open spec fn s_a() -> Seq<u8> { seq![b'a'] }

/// "Host: <v>"
pub open spec fn f_host(v: Seq<u8>) -> Field { Field { name: seq![b'H', b'o', b's', b't'], value: v } }
/// "Content-Length: <v>"
pub open spec fn f_cl(v: Seq<u8>) -> Field {
    Field { name: seq![b'C', b'o', b'n', b't', b'e', b'n', b't', b'-', b'L', b'e', b'n', b'g', b't', b'h'], value: v }
}
/// "Transfer-Encoding: chunked"
pub open spec fn f_te() -> Field {
    Field {
        name: seq![b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g'],
        value: coding_chunked(),
    }
}
/// "Connection: <v>"
pub open spec fn f_conn(v: Seq<u8>) -> Field {
    Field { name: seq![b'C', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'], value: v }
}
/// "X-Foo: 1"
pub open spec fn f_xfoo() -> Field { Field { name: seq![b'X', b'-', b'F', b'o', b'o'], value: seq![b'1'] } }
/// "X-Bar: 2"
pub open spec fn f_xbar() -> Field { Field { name: seq![b'X', b'-', b'B', b'a', b'r'], value: seq![b'2'] } }

/// The proxy's Via field for `cfg()`: "via: 1.1 p"
pub open spec fn f_via() -> Field { via_field(cfg()) }

/// One field, if `f` is named `name`.
pub open spec fn pick(f: Field, name: Seq<u8>) -> Seq<Seq<u8>> {
    if eq_ignore_case(f.name, name) { seq![f.value] } else { Seq::<Seq<u8>>::empty() }
}

/// One field, if it is kept.
pub open spec fn keep(f: Field, all: Seq<Field>) -> Seq<Field> {
    if dropped_field(f, all) { Seq::<Field>::empty() } else { seq![f] }
}

// ---------------------------------------------------------------- helper lemmas

pub proof fn lemma_fv_cons(fs: Seq<Field>, name: Seq<u8>)
    requires
        fs.len() >= 1,
    ensures
        field_values(fs, name) == pick(fs[0], name) + field_values(fs.drop_first(), name),
{
    assert(field_values(fs, name) =~= pick(fs[0], name) + field_values(fs.drop_first(), name));
}

pub proof fn lemma_kept_cons(fs: Seq<Field>, all: Seq<Field>)
    requires
        fs.len() >= 1,
    ensures
        kept_fields(fs, all) == keep(fs[0], all) + kept_fields(fs.drop_first(), all),
{
    assert(kept_fields(fs, all) =~= keep(fs[0], all) + kept_fields(fs.drop_first(), all));
}

/// field_values and kept_fields of a list of one to four fields, element by element.
pub proof fn lemma_fields4(a: Field, b: Field, c: Field, d: Field, name: Seq<u8>, all: Seq<Field>)
    ensures
        field_values(seq![a], name) == pick(a, name),
        field_values(seq![a, b], name) == pick(a, name) + pick(b, name),
        field_values(seq![a, b, c], name) == pick(a, name) + pick(b, name) + pick(c, name),
        field_values(seq![a, b, c, d], name) == pick(a, name) + pick(b, name) + pick(c, name) + pick(d, name),
        kept_fields(seq![a], all) == keep(a, all),
        kept_fields(seq![a, b], all) == keep(a, all) + keep(b, all),
        kept_fields(seq![a, b, c], all) == keep(a, all) + keep(b, all) + keep(c, all),
        kept_fields(seq![a, b, c, d], all) == keep(a, all) + keep(b, all) + keep(c, all) + keep(d, all),
{
    let e = Seq::<Field>::empty();
    assert(seq![a].drop_first() =~= e);
    assert(seq![a, b].drop_first() =~= seq![b]);
    assert(seq![b].drop_first() =~= e);
    assert(seq![a, b, c].drop_first() =~= seq![b, c]);
    assert(seq![b, c].drop_first() =~= seq![c]);
    assert(seq![c].drop_first() =~= e);
    assert(seq![a, b, c, d].drop_first() =~= seq![b, c, d]);
    assert(seq![b, c, d].drop_first() =~= seq![c, d]);
    assert(seq![c, d].drop_first() =~= seq![d]);
    assert(seq![d].drop_first() =~= e);
    assert(field_values(e, name) =~= Seq::<Seq<u8>>::empty());
    assert(kept_fields(e, all) =~= e);
    lemma_fv_cons(seq![a], name);
    lemma_fv_cons(seq![b], name);
    lemma_fv_cons(seq![c], name);
    lemma_fv_cons(seq![d], name);
    lemma_fv_cons(seq![a, b], name);
    lemma_fv_cons(seq![b, c], name);
    lemma_fv_cons(seq![c, d], name);
    lemma_fv_cons(seq![a, b, c], name);
    lemma_fv_cons(seq![b, c, d], name);
    lemma_fv_cons(seq![a, b, c, d], name);
    lemma_kept_cons(seq![a], all);
    lemma_kept_cons(seq![b], all);
    lemma_kept_cons(seq![c], all);
    lemma_kept_cons(seq![d], all);
    lemma_kept_cons(seq![a, b], all);
    lemma_kept_cons(seq![b, c], all);
    lemma_kept_cons(seq![c, d], all);
    lemma_kept_cons(seq![a, b, c], all);
    lemma_kept_cons(seq![b, c, d], all);
    lemma_kept_cons(seq![a, b, c, d], all);
    assert(pick(d, name) =~= pick(d, name) + Seq::<Seq<u8>>::empty());
    assert(keep(d, all) =~= keep(d, all) + e);
    assert(pick(a, name) + (pick(b, name) + pick(c, name)) =~= pick(a, name) + pick(b, name) + pick(c, name));
    assert(pick(a, name) + (pick(b, name) + pick(c, name) + pick(d, name)) =~= pick(a, name) + pick(b, name) + pick(
        c,
        name,
    ) + pick(d, name));
    assert(pick(b, name) + (pick(c, name) + pick(d, name)) =~= pick(b, name) + pick(c, name) + pick(d, name));
    assert(keep(a, all) + (keep(b, all) + keep(c, all)) =~= keep(a, all) + keep(b, all) + keep(c, all));
    assert(keep(a, all) + (keep(b, all) + keep(c, all) + keep(d, all)) =~= keep(a, all) + keep(b, all) + keep(c, all)
        + keep(d, all));
    assert(keep(b, all) + (keep(c, all) + keep(d, all)) =~= keep(b, all) + keep(c, all) + keep(d, all));
}

/// No Connection field: there are no connection options, and nothing is nominated.
pub proof fn lemma_no_connection(fs: Seq<Field>)
    requires
        field_values(fs, n_connection()).len() == 0,
    ensures
        conn_options(fs).len() == 0,
        connection_ok(fs),
        forall|n: Seq<u8>| !#[trigger] nominated(fs, n),
        !has_close(RequestHead { method: s_get(), target: s_slash(), fields: fs }),
{
    assert(field_values(fs, n_connection()) =~= Seq::<Seq<u8>>::empty());
    assert(elements_of(Seq::<Seq<u8>>::empty()) =~= Seq::<Seq<u8>>::empty());
}

/// A string without "," is one list item.
pub proof fn lemma_no_comma(s: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0x2C,
    ensures
        comma_pos(s) == s.len(),
        list_items(s) == seq![s],
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_first();
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] != 0x2C by {
            assert(t[i] == s[i + 1]);
        }
        lemma_no_comma(t);
    }
}

/// The first "," of `s` is at `k`.
pub proof fn lemma_comma_at(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
        s[k] == 0x2C,
        forall|i: int| 0 <= i < k ==> #[trigger] s[i] != 0x2C,
    ensures
        comma_pos(s) == k,
    decreases k,
{
    if k > 0 {
        let t = s.drop_first();
        assert(t[k - 1] == s[k]);
        assert forall|i: int| 0 <= i < k - 1 implies #[trigger] t[i] != 0x2C by {
            assert(t[i] == s[i + 1]);
        }
        lemma_comma_at(t, k - 1);
    }
}

/// The authority of `u` ends at `k`: `u[k]` is "/", "?" or "#" (or k is the end), and no
/// earlier octet is.
pub proof fn lemma_authority_at(u: Seq<u8>, k: int)
    requires
        0 <= k <= u.len(),
        k < u.len() ==> u[k] == 0x2F || u[k] == 0x3F || u[k] == 0x23,
        forall|i: int| 0 <= i < k ==> #[trigger] u[i] != 0x2F && u[i] != 0x3F && u[i] != 0x23,
    ensures
        authority_len(u) == k,
    decreases k,
{
    if k > 0 {
        let t = u.drop_first();
        assert(k - 1 < t.len() ==> t[k - 1] == u[k]);
        assert forall|i: int| 0 <= i < k - 1 implies #[trigger] t[i] != 0x2F && t[i] != 0x3F && t[i] != 0x23 by {
            assert(t[i] == u[i + 1]);
        }
        lemma_authority_at(t, k - 1);
    }
}

/// The names used below are told apart as the RFC requires.
pub proof fn lemma_names()
    ensures
        eq_ignore_case(f_host(s_a()).name, n_host()),
        eq_ignore_case(f_cl(s_a()).name, name_content_length()),
        eq_ignore_case(f_te().name, name_transfer_encoding()),
        eq_ignore_case(f_conn(s_a()).name, n_connection()),
        is_cl_field(f_cl(s_a())),
        is_te_field(f_te()),
        !is_hop_by_hop_name(f_host(s_a()).name),
        !is_hop_by_hop_name(f_cl(s_a()).name),
        is_hop_by_hop_name(f_te().name),
        is_hop_by_hop_name(f_conn(s_a()).name),
        !is_hop_by_hop_name(f_xfoo().name),
        !is_hop_by_hop_name(f_xbar().name),
        !is_framing_lookalike(f_host(s_a())),
        !is_framing_lookalike(f_cl(s_a())),
        !is_framing_lookalike(f_te()),
        !is_framing_lookalike(f_conn(s_a())),
        !is_framing_lookalike(f_xfoo()),
        !is_framing_lookalike(f_xbar()),
{
}

/// `n` contains no "_".
pub open spec fn no_underscore(n: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < n.len() ==> #[trigger] n[j] != 0x5F
}

/// Without "_" on either side, "_"-folding is just case folding.
pub proof fn lemma_folded_plain(n: Seq<u8>, s: Seq<u8>)
    requires
        no_underscore(n),
        no_underscore(s),
        eq_folded(n, s),
    ensures
        eq_ignore_case(n, s),
{
    assert forall|j: int| 0 <= j < n.len() implies ascii_lower(#[trigger] n[j]) == ascii_lower(s[j]) by {
        assert(fold_name_octet(n[j]) == fold_name_octet(s[j]));
    }
}

/// No special name contains "_".
pub proof fn lemma_special_plain(s: Seq<u8>)
    requires
        is_special_name(s),
    ensures
        no_underscore(s),
{
    assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j] != 0x5F by {
        if s == n_host() {
        } else if s == n_connection() {
        } else if s == n_keep_alive() {
        } else if s == n_proxy_connection() {
        } else if s == n_te() {
        } else if s == name_transfer_encoding() {
        } else if s == n_upgrade() {
        } else if s == n_proxy_authenticate() {
        } else if s == n_proxy_authorization() {
        } else if s == n_trailer() {
        } else if s == n_expect() {
        } else if s == n_max_forwards() {
        } else if s == n_via() {
        } else {
        }
    }
}

/// Field names without "_" are never special look-alikes (D-067).
pub proof fn lemma_no_special_lookalike(fs: Seq<Field>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> no_underscore(#[trigger] fs[i].name),
    ensures
        !has_special_lookalike(fs),
{
    if has_special_lookalike(fs) {
        let (i, s) = choose|i: int, s: Seq<u8>|
            0 <= i < fs.len() && is_special_name(s) && #[trigger] eq_folded(fs[i].name, s) && !eq_ignore_case(
                fs[i].name,
                s,
            );
        lemma_special_plain(s);
        lemma_folded_plain(fs[i].name, s);
    }
}

/// The names used in the examples contain no "_"; GET is a bodiless method, POST is not.
pub proof fn lemma_plain_names()
    ensures
        no_underscore(f_host(s_a()).name),
        no_underscore(f_cl(s_a()).name),
        no_underscore(f_te().name),
        no_underscore(f_conn(s_a()).name),
        no_underscore(f_xfoo().name),
        no_underscore(f_xbar().name),
        is_bodiless_method(s_get()),
        !is_bodiless_method(s_post()),
{
    assert(ascii_lower(s_post()[0]) != ascii_lower(m_head()[0]));
}

// ---------------------------------------------------------------- positive examples

/// P1: "GET / HTTP/1.1" + "Host: a" is forwarded as "GET / HTTP/1.1" + "Host: a" +
/// "via: 1.1 p": nothing removed, no framing field (NoBody), the proxy's Via appended.
pub proof fn pos_get_host()
    ensures
        transform_request_head(RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a())] }, cfg())
            == Some(RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_via()] }),
{
    let fs = seq![f_host(s_a())];
    let head = RequestHead { method: s_get(), target: s_slash(), fields: fs };
    lemma_names();
    let x = f_host(s_a());
    lemma_fields4(x, x, x, x, n_host(), fs);
    lemma_fields4(x, x, x, x, n_connection(), fs);
    lemma_fields4(x, x, x, x, n_expect(), fs);
    lemma_fields4(x, x, x, x, n_max_forwards(), fs);
    lemma_fields4(x, x, x, x, name_content_length(), fs);
    lemma_fields4(x, x, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(head, cfg().body_limits) == Framing::NoBody);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::NoBody) + seq![f_via()] =~= seq![x, f_via()]);
}

/// P2: POST with "Content-Length: 5": the received Content-Length line is replaced by the
/// canonical "content-length: 5", placed after the kept fields and before Via.
pub proof fn pos_post_content_length()
    ensures
        transform_request_head(RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'5'])] }, cfg())
            == Some(RequestHead {
                method: s_post(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()],
            }),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let fs = seq![x, c];
    let head = RequestHead { method: s_post(), target: s_slash(), fields: fs };
    lemma_names();
    assert(!is_framing_lookalike(c));
    assert(!is_hop_by_hop_name(c.name));
    lemma_fields4(x, c, x, x, n_host(), fs);
    lemma_fields4(x, c, x, x, n_connection(), fs);
    lemma_fields4(x, c, x, x, n_expect(), fs);
    lemma_fields4(x, c, x, x, n_max_forwards(), fs);
    lemma_fields4(x, c, x, x, name_content_length(), fs);
    lemma_fields4(x, c, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![b'5']) == 5);
    assert(is_content_length_value(seq![b'5']));
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'5']]);
    assert(request_framing(head, cfg().body_limits) == Framing::ContentLength(5));
    assert(decimal_digits(5) =~= seq![b'5']);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::ContentLength(5)) + seq![f_via()] =~= seq![
        x,
        Field { name: name_content_length(), value: seq![b'5'] },
        f_via(),
    ]);
}

/// P3: POST with "Transfer-Encoding: chunked": the received line is replaced by the canonical
/// "transfer-encoding: chunked".
pub proof fn pos_post_chunked()
    ensures
        transform_request_head(RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_te()] }, cfg())
            == Some(RequestHead {
                method: s_post(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_transfer_encoding(), value: coding_chunked() }, f_via()],
            }),
{
    let x = f_host(s_a());
    let t = f_te();
    let fs = seq![x, t];
    let head = RequestHead { method: s_post(), target: s_slash(), fields: fs };
    lemma_names();
    lemma_fields4(x, t, x, x, n_host(), fs);
    lemma_fields4(x, t, x, x, n_connection(), fs);
    lemma_fields4(x, t, x, x, n_expect(), fs);
    lemma_fields4(x, t, x, x, n_max_forwards(), fs);
    lemma_fields4(x, t, x, x, name_content_length(), fs);
    lemma_fields4(x, t, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(field_values(fs, name_transfer_encoding()) =~= seq![coding_chunked()]);
    assert(eq_ignore_case(coding_chunked(), coding_chunked()));
    assert(request_framing(head, cfg().body_limits) == Framing::Chunked);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::Chunked) + seq![f_via()] =~= seq![
        x,
        Field { name: name_transfer_encoding(), value: coding_chunked() },
        f_via(),
    ]);
}

/// "http://a/x"
pub open spec fn s_abs_a_x() -> Seq<u8> { seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'a', b'/', b'x'] }

/// The parts of "http://a/x": authority "a", path "/x"; it is absolute-form, not origin-form.
pub proof fn lemma_abs_a_x()
    ensures
        abs_authority(s_abs_a_x()) == s_a(),
        abs_path_query(s_abs_a_x()) == seq![b'/', b'x'],
        is_absolute_form(s_abs_a_x()),
        !is_origin_form(s_abs_a_x()),
        origin_target(s_abs_a_x()) == seq![b'/', b'x'],
        is_request_target(s_abs_a_x()),
{
    let t = s_abs_a_x();
    let u = after_scheme(t);
    assert(u =~= seq![b'a', b'/', b'x']);
    lemma_authority_at(u, 1);
    assert(abs_authority(t) =~= s_a());
    assert(abs_path_query(t) =~= seq![b'/', b'x']);
    assert(t.subrange(0, 7) =~= http_prefix());
    assert(is_path_query(seq![b'/', b'x']));
}

/// P4 (absolute-form): "GET http://a/x" with "Host: a" is forwarded as "GET /x" with the same
/// Host line.
pub proof fn pos_absolute_form()
    ensures
        transform_request_head(RequestHead { method: s_get(), target: s_abs_a_x(), fields: seq![f_host(s_a())] }, cfg())
            == Some(RequestHead { method: s_get(), target: seq![b'/', b'x'], fields: seq![f_host(s_a()), f_via()] }),
{
    let fs = seq![f_host(s_a())];
    let head = RequestHead { method: s_get(), target: s_abs_a_x(), fields: fs };
    lemma_names();
    lemma_abs_a_x();
    let x = f_host(s_a());
    lemma_fields4(x, x, x, x, n_host(), fs);
    lemma_fields4(x, x, x, x, n_connection(), fs);
    lemma_fields4(x, x, x, x, n_expect(), fs);
    lemma_fields4(x, x, x, x, n_max_forwards(), fs);
    lemma_fields4(x, x, x, x, name_content_length(), fs);
    lemma_fields4(x, x, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(head, cfg().body_limits) == Framing::NoBody);
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::NoBody) + seq![f_via()] =~= seq![x, f_via()]);
}

/// "close, X-Foo"
pub open spec fn s_close_xfoo() -> Seq<u8> {
    seq![b'c', b'l', b'o', b's', b'e', b',', b' ', b'X', b'-', b'F', b'o', b'o']
}

/// The connection options of "Connection: close, X-Foo" are "close" and "X-Foo".
pub proof fn lemma_close_xfoo(fs: Seq<Field>)
    requires
        field_values(fs, n_connection()) == seq![s_close_xfoo()],
    ensures
        conn_options(fs) == seq![seq![b'c', b'l', b'o', b's', b'e'], seq![b'X', b'-', b'F', b'o', b'o']],
{
    let v = s_close_xfoo();
    lemma_comma_at(v, 5);
    let r = v.subrange(6, 12);
    assert(r =~= seq![b' ', b'X', b'-', b'F', b'o', b'o']);
    lemma_no_comma(r);
    assert(list_items(v) =~= seq![v.subrange(0, 5), r]);
    let c = seq![b'c', b'l', b'o', b's', b'e'];
    let xf = seq![b'X', b'-', b'F', b'o', b'o'];
    assert(v.subrange(0, 5) =~= c);
    assert(trim_ows(c) == c);
    assert(r.drop_first() =~= xf);
    assert(trim_ows(xf) == xf);
    assert(trim_ows(r) == xf);
    assert(list_elements(v) =~= seq![c, xf]);
    let vs = seq![v];
    assert(vs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(elements_of(vs) =~= list_elements(v) + elements_of(Seq::<Seq<u8>>::empty()));
    assert(elements_of(vs) =~= seq![c, xf]);
}

/// P5 (hop-by-hop): "Connection: close, X-Foo" removes the Connection line and the X-Foo line;
/// X-Bar is forwarded; the request carries "close".
pub proof fn pos_connection_nominates()
    ensures
        transform_request_head(
            RequestHead {
                method: s_get(),
                target: s_slash(),
                fields: seq![f_host(s_a()), f_conn(s_close_xfoo()), f_xfoo(), f_xbar()],
            },
            cfg(),
        ) == Some(RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_xbar(), f_via()] }),
        has_close(
            RequestHead {
                method: s_get(),
                target: s_slash(),
                fields: seq![f_host(s_a()), f_conn(s_close_xfoo()), f_xfoo(), f_xbar()],
            },
        ),
{
    let x = f_host(s_a());
    let k = f_conn(s_close_xfoo());
    let fo = f_xfoo();
    let fb = f_xbar();
    let fs = seq![x, k, fo, fb];
    let head = RequestHead { method: s_get(), target: s_slash(), fields: fs };
    lemma_names();
    assert(!is_framing_lookalike(k));
    lemma_fields4(x, k, fo, fb, n_host(), fs);
    lemma_fields4(x, k, fo, fb, n_connection(), fs);
    lemma_fields4(x, k, fo, fb, n_expect(), fs);
    lemma_fields4(x, k, fo, fb, n_max_forwards(), fs);
    lemma_fields4(x, k, fo, fb, name_content_length(), fs);
    lemma_fields4(x, k, fo, fb, name_transfer_encoding(), fs);
    assert(field_values(fs, n_connection()) =~= seq![s_close_xfoo()]);
    lemma_close_xfoo(fs);
    let opts = conn_options(fs);
    assert(opts[0] == seq![b'c', b'l', b'o', b's', b'e']);
    assert(opts[1] == seq![b'X', b'-', b'F', b'o', b'o']);
    assert(connection_ok(fs));
    assert(eq_ignore_case(opts[1], fo.name));
    assert(nominated(fs, fo.name));
    assert(eq_ignore_case(opts[0], n_close()));
    assert(has_close(head));
    assert(!nominated(fs, x.name));
    assert(!nominated(fs, fb.name));
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(request_framing(head, cfg().body_limits) == Framing::NoBody);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_field(k));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(keep(x, fs) =~= seq![x]);
    assert(keep(k, fs) =~= Seq::<Field>::empty());
    assert(keep(fo, fs) =~= Seq::<Field>::empty());
    assert(keep(fb, fs) =~= seq![fb]);
    assert(kept_fields(fs, fs) =~= seq![x, fb]);
    assert(seq![x, fb] + framing_fields(Framing::NoBody) + seq![f_via()] =~= seq![x, fb, f_via()]);
}

/// "GET / HTTP/1.1\r\n\r\n" -- 18 octets that look like a request.
pub open spec fn s_inner() -> Seq<u8> {
    seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', 13u8, 10u8, 13u8, 10u8]
}

/// P6 (A17): a POST with "Content-Length: 18" whose body is itself a request. The proxy
/// forwards ONE request: the head announces "content-length: 18", the content is the 18
/// octets unchanged, and the octets written are the canonical head followed by exactly those
/// 18 octets (T3 then says every recipient reads one message there). The same request with
/// GET is rejected (D-066, `neg_get_with_body`).
pub proof fn pos_a17_post_with_body()
    ensures
        ({
            let head = RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'1', b'8'])] };
            let out = RequestHead {
                method: s_post(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'1', b'8'] }, f_via()],
            };
            let o = Request { head: out, body: s_inner(), trailers: Seq::empty() };
            &&& request_framing(head, cfg().body_limits) == Framing::ContentLength(18)
            &&& proxy_request(Request { head: head, body: s_inner(), trailers: Seq::empty() }, cfg()) == Some(o)
            &&& request_framing(out, cfg().body_limits) == Framing::ContentLength(18)
            &&& emit_request(o, seq![s_inner()], cfg().body_limits) == serialize_request_head(out) + s_inner()
        }),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'1', b'8']);
    let fs = seq![x, c];
    let head = RequestHead { method: s_post(), target: s_slash(), fields: fs };
    let cc = Field { name: name_content_length(), value: seq![b'1', b'8'] };
    let ofs = seq![x, cc, f_via()];
    let out = RequestHead { method: s_post(), target: s_slash(), fields: ofs };
    lemma_names();
    assert(!is_framing_lookalike(c));
    assert(!is_hop_by_hop_name(c.name));
    lemma_fields4(x, c, x, x, n_host(), fs);
    lemma_fields4(x, c, x, x, n_connection(), fs);
    lemma_fields4(x, c, x, x, n_expect(), fs);
    lemma_fields4(x, c, x, x, n_max_forwards(), fs);
    lemma_fields4(x, c, x, x, name_content_length(), fs);
    lemma_fields4(x, c, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    reveal_with_fuel(decimal_value, 3);
    assert(seq![b'1', b'8'].drop_last() =~= seq![b'1']);
    assert(seq![b'1'].drop_last() =~= Seq::<u8>::empty());
    assert(decimal_value(seq![b'1', b'8']) == 18);
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'1', b'8']]);
    assert(request_framing(head, cfg().body_limits) == Framing::ContentLength(18));
    reveal_with_fuel(decimal_digits, 2);
    assert(decimal_digits(18) =~= seq![b'1', b'8']);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::ContentLength(18)) + seq![f_via()] =~= ofs);
    // The framing of the forwarded head.
    let v = f_via();
    assert(!is_framing_lookalike(cc));
    assert(!is_framing_lookalike(v));
    assert(is_cl_field(cc));
    assert(!is_cl_field(v) && !is_te_field(v));
    lemma_fields4(x, cc, v, v, name_content_length(), ofs);
    lemma_fields4(x, cc, v, v, name_transfer_encoding(), ofs);
    assert forall|i: int| 0 <= i < ofs.len() implies !is_framing_lookalike(#[trigger] ofs[i]) by {
        if i == 0 {} else if i == 1 {} else {}
    }
    assert(!has_framing_lookalike(ofs));
    assert(field_values(ofs, name_content_length()) =~= seq![seq![b'1', b'8']]);
    assert(field_values(ofs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(request_framing(out, cfg().body_limits) == Framing::ContentLength(18));
    let ps = seq![s_inner()];
    assert(ps.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(ps) =~= s_inner() + concat(Seq::<Seq<u8>>::empty()));
    assert(concat(ps) =~= s_inner());
}

/// P7: the proxy invariant holds at the start (nothing consumed, nothing written), so the
/// step contract is not vacuous.
pub proof fn pos_proxy_inv_start()
    ensures
        proxy_inv(Seq::empty(), Seq::empty(), cfg()),
{
    let e = Seq::<u8>::empty();
    let bs = Seq::<Seq<u8>>::empty();
    let rs = Seq::<Request>::empty();
    let ps = Seq::<Seq<Seq<u8>>>::empty();
    assert(concat(bs) =~= e);
    assert(wire_messages(concat(bs), bs, rs, cfg().head_limits, cfg().body_limits));
    assert(proxy_maps(rs, rs, cfg()));
    assert(pieces_fit(rs, ps));
    assert(partial_ok(e, e, cfg()));
    assert(emits(rs, ps, cfg().body_limits) =~= bs);
    assert(e =~= concat(bs) + e);
}

/// P8 (lenient recipient): a bare LF ends a line, and so does CR LF; the line content is the
/// same. A canonical chunk-size line "1a" CR LF has size 26 for the lenient reader too, and
/// "01a;x" (leading zero, extension) also reads as 26.
pub proof fn pos_lenient_lines()
    ensures
        lenient_line(seq![b'a', LF], seq![b'a']),
        lenient_line(seq![b'a', CR, LF], seq![b'a']),
        lenient_size(seq![b'1', b'a'], 26),
        lenient_size(seq![b'0', b'1', b'a', b';', b'x'], 26),
{
    assert(seq![b'a', LF] =~= seq![b'a'] + seq![LF]);
    assert(seq![b'a', CR, LF] =~= seq![b'a'] + crlf());
    reveal_with_fuel(hex_value, 4);
    let d = seq![b'1', b'a'];
    assert(d.subrange(0, 2) =~= d);
    assert(d.drop_last() =~= seq![b'1']);
    assert(seq![b'1'].drop_last() =~= Seq::<u8>::empty());
    assert(hex_value(d) == 26);
    assert(all_hexdig(d.subrange(0, 2)));
    let e = seq![b'0', b'1', b'a', b';', b'x'];
    let ed = seq![b'0', b'1', b'a'];
    assert(e.subrange(0, 3) =~= ed);
    assert(ed.drop_last() =~= seq![b'0', b'1']);
    assert(seq![b'0', b'1'].drop_last() =~= seq![b'0']);
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    assert(hex_value(ed) == 26);
    assert(all_hexdig(e.subrange(0, 3)));
}

/// P9 (non-vacuity of T2 to T5): the premises of the stream theorems hold for a concrete,
/// non-empty client stream: "GET / HTTP/1.1\r\nHost: a\r\n\r\n" is one accepted request (M2
/// sanity `pos_no_body`) that the proxy accepts, under a well-formed configuration whose output
/// limits satisfy `out_limits_ok`.
pub proof fn pos_stream_premises()
    ensures
        ({
            let c = ProxyConfigView {
                pseudonym: seq![b'p'],
                head_limits: Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
                body_limits: lim(),
            };
            let r = Request { head: m_get_host(), body: Seq::empty(), trailers: Seq::empty() };
            let o = Request {
                head: RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_via()] },
                body: Seq::empty(),
                trailers: Seq::empty(),
            };
            &&& proxy_config_wf(c)
            &&& out_limits_ok(c, Limits { max_head_len: 200, max_fields: 12, max_line_len: 51 })
            &&& wire_messages(b_get_host(), seq![b_get_host()], seq![r], c.head_limits, c.body_limits)
            &&& proxy_maps(seq![r], seq![o], c)
            &&& pieces_fit(seq![r], seq![Seq::<Seq<u8>>::empty()])
        }),
{
    let c = ProxyConfigView {
        pseudonym: seq![b'p'],
        head_limits: Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
        body_limits: lim(),
    };
    let r = Request { head: m_get_host(), body: Seq::empty(), trailers: Seq::empty() };
    pos_no_body();
    pos_get_host();
    assert(m_get_host() == RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a())] });
    assert(c.body_limits == cfg().body_limits && c.pseudonym == cfg().pseudonym);
    assert(request_acceptable(m_get_host(), cfg()));
    assert(request_acceptable(m_get_host(), c));
    assert(via_field(c) == f_via());
    let bs = seq![b_get_host()];
    assert(bs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(bs) =~= b_get_host() + concat(Seq::<Seq<u8>>::empty()));
    assert(concat(bs) =~= b_get_host());
    assert(wire_request(bs[0], seq![r][0], c.head_limits, c.body_limits));
    let ps = Seq::<Seq<u8>>::empty();
    assert(concat(ps) =~= Seq::<u8>::empty());
    assert(seq![ps][0] == ps);
}


// ---------------------------------------------------------------- negative examples

/// A Connection value without "," and without surrounding OWS is the one option `v`.
pub proof fn lemma_single_option(fs: Seq<Field>, v: Seq<u8>)
    requires
        field_values(fs, n_connection()) == seq![v],
        v.len() >= 1,
        !is_ows_byte(v[0]),
        !is_ows_byte(v.last()),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] != 0x2C,
    ensures
        conn_options(fs) == seq![v],
{
    lemma_no_comma(v);
    assert(trim_ows(v) == v);
    assert(list_elements(v) =~= seq![v]);
    let vs = seq![v];
    assert(vs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(elements_of(vs) =~= list_elements(v) + elements_of(Seq::<Seq<u8>>::empty()));
    assert(elements_of(vs) =~= seq![v]);
}

/// A head GET / with fields `fs`.
pub open spec fn get_with(fs: Seq<Field>) -> RequestHead {
    RequestHead { method: s_get(), target: s_slash(), fields: fs }
}

/// N1: no Host field (RFC 9112 §3.2: "lacks a Host header field" -> 400).
pub proof fn neg_no_host()
    ensures
        transform_request_head(get_with(seq![f_xfoo()]), cfg()) == None::<RequestHead>,
{
    let y = f_xfoo();
    lemma_fields4(y, y, y, y, n_host(), seq![y]);
    assert(field_values(seq![y], n_host()).len() == 0);
}

/// N2: two Host field lines, even with equal values (RFC 9112 §3.2: "more than one Host header
/// field line" -> 400).
pub proof fn neg_two_hosts()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_host(s_a())]), cfg()) == None::<RequestHead>,
{
    let x = f_host(s_a());
    lemma_names();
    lemma_fields4(x, x, x, x, n_host(), seq![x, x]);
    assert(field_values(seq![x, x], n_host()).len() == 2);
}

/// N3: a Host value that is not an accepted authority: "a@b" (userinfo-like) and "a:" (empty
/// port) and "" (empty).
pub proof fn neg_bad_host_value()
    ensures
        transform_request_head(get_with(seq![f_host(seq![b'a', b'@', b'b'])]), cfg()) == None::<RequestHead>,
        transform_request_head(get_with(seq![f_host(seq![b'a', b':'])]), cfg()) == None::<RequestHead>,
        transform_request_head(get_with(seq![f_host(Seq::empty())]), cfg()) == None::<RequestHead>,
{
    let v1 = seq![b'a', b'@', b'b'];
    let v2 = seq![b'a', b':'];
    let v3 = Seq::<u8>::empty();
    let x1 = f_host(v1);
    let x2 = f_host(v2);
    let x3 = f_host(v3);
    lemma_fields4(x1, x1, x1, x1, n_host(), seq![x1]);
    lemma_fields4(x2, x2, x2, x2, n_host(), seq![x2]);
    lemma_fields4(x3, x3, x3, x3, n_host(), seq![x3]);
    assert(eq_ignore_case(x1.name, n_host()));
    assert(field_values(seq![x1], n_host()) =~= seq![v1]);
    assert(field_values(seq![x2], n_host()) =~= seq![v2]);
    assert(field_values(seq![x3], n_host()) =~= seq![v3]);
    assert(!is_authority(v1));
    assert(!is_authority(v2));
    assert(!is_authority(v3));
}

/// "http://a/"
pub open spec fn s_abs_a() -> Seq<u8> { seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'a', b'/'] }

/// N4 (A16): "GET http://a/" with "Host: b": the absolute-form authority and Host disagree.
/// (RFC 9112 §3.2.2 tells a proxy to ignore Host; the proxy rejects instead, D-051.)
/// Also refused: an "https://" target, a target with userinfo "http://u@a/", and a target with a
/// fragment "/#x".
pub proof fn neg_a16_host_mismatch()
    ensures
        transform_request_head(
            RequestHead { method: s_get(), target: s_abs_a(), fields: seq![f_host(seq![b'b'])] },
            cfg(),
        ) == None::<RequestHead>,
        !is_absolute_form(seq![b'h', b't', b't', b'p', b's', b':', b'/', b'/', b'a', b'/']),
        !is_absolute_form(seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'u', b'@', b'a', b'/']),
        !is_origin_form(seq![b'/', b'#', b'x']),
{
    let t = s_abs_a();
    let u = after_scheme(t);
    assert(u =~= seq![b'a', b'/']);
    lemma_authority_at(u, 1);
    assert(abs_authority(t) =~= s_a());
    assert(!is_origin_form(t));
    let x = f_host(seq![b'b']);
    lemma_fields4(x, x, x, x, n_host(), seq![x]);
    assert(eq_ignore_case(x.name, n_host()));
    assert(field_values(seq![x], n_host()) =~= seq![seq![b'b']]);
    assert(ascii_lower(s_a()[0]) != ascii_lower(seq![b'b'][0]));
    assert(!eq_ignore_case(s_a(), seq![b'b']));
    let ts = seq![b'h', b't', b't', b'p', b's', b':', b'/', b'/', b'a', b'/'];
    assert(ts.subrange(0, 7)[4] != http_prefix()[4]);
    let tu = seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'u', b'@', b'a', b'/'];
    let uu = after_scheme(tu);
    assert(uu =~= seq![b'u', b'@', b'a', b'/']);
    lemma_authority_at(uu, 3);
    assert(abs_authority(tu) =~= seq![b'u', b'@', b'a']);
    assert(abs_authority(tu)[1] == 0x40);
    let tf = seq![b'/', b'#', b'x'];
    assert(!is_path_query_octet(tf[1]));
}

/// "Transfer-Encoding"
pub open spec fn s_te_name() -> Seq<u8> {
    seq![b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// "transfer_encoding"
pub open spec fn s_te_underscore() -> Seq<u8> {
    seq![b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'_', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// "Content-Length"
pub open spec fn s_cl_name() -> Seq<u8> {
    seq![b'C', b'o', b'n', b't', b'e', b'n', b't', b'-', b'L', b'e', b'n', b'g', b't', b'h']
}

/// A head with "Host: a" and "Connection: <v>" is refused when <v> is a refused option.
pub proof fn lemma_refused_connection(v: Seq<u8>)
    requires
        v.len() >= 1,
        !is_ows_byte(v[0]),
        !is_ows_byte(v.last()),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] != 0x2C,
        refused_option(v),
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_conn(v)]), cfg()) == None::<RequestHead>,
{
    let x = f_host(s_a());
    let k = f_conn(v);
    let fs = seq![x, k];
    lemma_names();
    lemma_fields4(x, k, x, x, n_connection(), fs);
    assert(eq_ignore_case(k.name, n_connection()));
    assert(field_values(fs, n_connection()) =~= seq![v]);
    lemma_single_option(fs, v);
    assert(conn_options(fs)[0] == v);
    assert(!connection_ok(fs));
}

/// N5 (D-039 obligation, D-053): "Connection: Transfer-Encoding" -- a conforming next hop would
/// delete the framing field.
pub proof fn neg_connection_te()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_conn(s_te_name())]), cfg()) == None::<RequestHead>,
{
    assert(eq_folded(s_te_name(), name_transfer_encoding()));
    lemma_refused_connection(s_te_name());
}

/// N6: "Connection: Content-Length".
pub proof fn neg_connection_cl()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_conn(s_cl_name())]), cfg()) == None::<RequestHead>,
{
    assert(eq_folded(s_cl_name(), name_content_length()));
    lemma_refused_connection(s_cl_name());
}

/// N7: "Connection: Host" (routing field).
pub proof fn neg_connection_host()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_conn(seq![b'H', b'o', b's', b't'])]), cfg())
            == None::<RequestHead>,
{
    assert(eq_folded(seq![b'H', b'o', b's', b't'], n_host()));
    lemma_refused_connection(seq![b'H', b'o', b's', b't']);
}

/// N8: "Connection: transfer_encoding" (look-alike, D-039).
pub proof fn neg_connection_te_lookalike()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_conn(s_te_underscore())]), cfg()) == None::<RequestHead>,
{
    assert(eq_folded(s_te_underscore(), name_transfer_encoding()));
    lemma_refused_connection(s_te_underscore());
}

/// N9 (D-046, D-058): CONNECT a:80 (authority-form) is refused, whatever else.
pub proof fn neg_connect()
    ensures
        transform_request_head(
            RequestHead { method: m_connect(), target: seq![b'a', b':', b'8', b'0'], fields: seq![f_host(s_a())] },
            cfg(),
        ) == None::<RequestHead>,
        !is_origin_form(seq![b'a', b':', b'8', b'0']) && !is_absolute_form(seq![b'a', b':', b'8', b'0']),
{
    assert(eq_ignore_case(m_connect(), m_connect()));
}

/// N10 (D-049): OPTIONS * (asterisk-form) is refused.
pub proof fn neg_asterisk()
    ensures
        transform_request_head(
            RequestHead { method: m_options(), target: seq![b'*'], fields: seq![f_host(s_a())] },
            cfg(),
        ) == None::<RequestHead>,
{
    assert(!is_origin_form(seq![b'*']));
    assert(!is_absolute_form(seq![b'*']));
}

/// "Expect: <v>"
pub open spec fn f_expect(v: Seq<u8>) -> Field { Field { name: seq![b'E', b'x', b'p', b'e', b'c', b't'], value: v } }

/// "foo"
pub open spec fn s_foo() -> Seq<u8> { seq![b'f', b'o', b'o'] }

/// The Expect field is told apart from the other names, and is not dropped.
pub proof fn lemma_expect_name(v: Seq<u8>, all: Seq<Field>)
    requires
        field_values(all, n_connection()).len() == 0,
    ensures
        eq_ignore_case(f_expect(v).name, n_expect()),
        !is_hop_by_hop_name(f_expect(v).name),
        !is_cl_field(f_expect(v)),
        !is_te_field(f_expect(v)),
        !is_framing_lookalike(f_expect(v)),
        no_underscore(f_expect(v).name),
        !eq_ignore_case(f_expect(v).name, n_host()),
        !eq_ignore_case(f_expect(v).name, n_connection()),
        !eq_ignore_case(f_expect(v).name, n_max_forwards()),
        keep(f_expect(v), all) == seq![f_expect(v)],
{
    lemma_no_connection(all);
}

/// N11 (D-059 as amended by D-105): "Expect: foo" is refused (on a POST with content; the
/// connection then answers 417, sanity_m4 `pos_expect_foo_417`), and so is "Expect:
/// 100-continue" on a GET without content (RFC 9110 §10.1.1: "A client MUST NOT generate a
/// 100-continue expectation in a request that does not include content"; answered 400).
pub proof fn neg_expect()
    ensures
        transform_request_head(
            RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'5']), f_expect(s_foo())] },
            cfg(),
        ) == None::<RequestHead>,
        !expect_value_ok(seq![f_host(s_a()), f_cl(seq![b'5']), f_expect(s_foo())]),
        transform_request_head(get_with(seq![f_host(s_a()), f_expect(v_100_continue())]), cfg()) == None::<RequestHead>,
        expect_value_ok(seq![f_host(s_a()), f_expect(v_100_continue())]),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let e1 = f_expect(s_foo());
    let fs1 = seq![x, c, e1];
    lemma_names();
    lemma_fields4(x, c, e1, x, n_connection(), fs1);
    assert(field_values(fs1, n_connection()) =~= Seq::<Seq<u8>>::empty());
    lemma_expect_name(s_foo(), fs1);
    lemma_fields4(x, c, e1, x, n_expect(), fs1);
    assert(field_values(fs1, n_expect()) =~= seq![s_foo()]);
    assert(!eq_ignore_case(s_foo(), v_100_continue()));
    assert(!expect_value_ok(fs1));
    let e2 = f_expect(v_100_continue());
    let fs2 = seq![x, e2];
    lemma_fields4(x, e2, x, x, n_connection(), fs2);
    assert(field_values(fs2, n_connection()) =~= Seq::<Seq<u8>>::empty());
    lemma_expect_name(v_100_continue(), fs2);
    lemma_fields4(x, e2, x, x, n_expect(), fs2);
    lemma_fields4(x, e2, x, x, name_content_length(), fs2);
    lemma_fields4(x, e2, x, x, name_transfer_encoding(), fs2);
    assert(field_values(fs2, n_expect()) =~= seq![v_100_continue()]);
    assert(expect_value_ok(fs2));
    assert(has_expect(fs2));
    assert(field_values(fs2, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(fs2, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert forall|i: int| 0 <= i < fs2.len() implies !is_framing_lookalike(#[trigger] fs2[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs2));
    assert(request_framing(get_with(fs2), cfg().body_limits) == Framing::NoBody);
}

/// N12 (D-058): TRACE is refused.
pub proof fn neg_trace()
    ensures
        transform_request_head(
            RequestHead { method: m_trace(), target: s_slash(), fields: seq![f_host(s_a())] },
            cfg(),
        ) == None::<RequestHead>,
{
    assert(eq_ignore_case(m_trace(), m_trace()));
}

/// N13: a request whose framing is Invalid (Content-Length and Transfer-Encoding, A01) is
/// refused, so nothing of it is forwarded (D-041, D-047).
pub proof fn neg_invalid_framing()
    ensures
        transform_request_head(
            RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'5']), f_te()] },
            cfg(),
        ) == None::<RequestHead>,
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let t = f_te();
    let fs = seq![x, c, t];
    lemma_names();
    assert(!is_framing_lookalike(c));
    lemma_fields4(x, c, t, x, name_content_length(), fs);
    lemma_fields4(x, c, t, x, name_transfer_encoding(), fs);
    assert(is_cl_field(c));
    assert(field_values(fs, name_content_length()).len() == 1);
    assert(field_values(fs, name_transfer_encoding()).len() == 1);
    assert(request_framing(RequestHead { method: s_post(), target: s_slash(), fields: fs }, cfg().body_limits)
        is Invalid);
}

// ---------------------------------------------------------------- D-066: GET / HEAD / DELETE

/// P10 (D-066): GET with "Content-Length: 0" is accepted; the forwarded head announces
/// "content-length: 0".
pub proof fn pos_get_content_length_zero()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_cl(seq![b'0'])]), cfg()) == Some(
            RequestHead {
                method: s_get(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'0'] }, f_via()],
            },
        ),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'0']);
    let fs = seq![x, c];
    let head = get_with(fs);
    lemma_names();
    lemma_plain_names();
    assert(!is_framing_lookalike(c));
    assert(!is_hop_by_hop_name(c.name));
    lemma_fields4(x, c, x, x, n_host(), fs);
    lemma_fields4(x, c, x, x, n_connection(), fs);
    lemma_fields4(x, c, x, x, n_expect(), fs);
    lemma_fields4(x, c, x, x, n_max_forwards(), fs);
    lemma_fields4(x, c, x, x, name_content_length(), fs);
    lemma_fields4(x, c, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![b'0']) == 0);
    assert(is_content_length_value(seq![b'0']));
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'0']]);
    assert(request_framing(head, cfg().body_limits) == Framing::ContentLength(0));
    assert(framing_is_empty(request_framing(head, cfg().body_limits)));
    assert(decimal_digits(0) =~= seq![b'0']);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::ContentLength(0)) + seq![f_via()] =~= seq![
        x,
        Field { name: name_content_length(), value: seq![b'0'] },
        f_via(),
    ]);
}

/// N14 (D-066 as amended by D-104): GET with "Transfer-Encoding: chunked" is refused (chunked
/// content on GET/DELETE stays refused), and so is "get" with "Content-Length: 18" (lower case,
/// a different method by RFC 9110 §9.1, refused as a case variant, D-095). (Before D-104 GET with
/// "Content-Length: 18" was refused too; it is now accepted, P14 `pos_get_with_content`.)
pub proof fn neg_get_with_body()
    ensures
        transform_request_head(
            RequestHead { method: seq![b'g', b'e', b't'], target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'1', b'8'])] },
            cfg(),
        ) == None::<RequestHead>,
        transform_request_head(get_with(seq![f_host(s_a()), f_te()]), cfg()) == None::<RequestHead>,
{
    let x = f_host(s_a());
    lemma_names();
    lemma_plain_names();
    let lg = seq![b'g', b'e', b't'];
    assert(eq_ignore_case(lg, m_get()));
    assert(lg[0] != m_get()[0]);
    assert(lg.len() != m_head().len() && lg.len() != m_delete().len());
    assert(is_bodiless_case_variant(lg));
    let t = f_te();
    let ft = seq![x, t];
    lemma_fields4(x, t, x, x, name_content_length(), ft);
    lemma_fields4(x, t, x, x, name_transfer_encoding(), ft);
    assert forall|i: int| 0 <= i < ft.len() implies !is_framing_lookalike(#[trigger] ft[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(ft));
    assert(field_values(ft, name_transfer_encoding()) =~= seq![coding_chunked()]);
    assert(eq_ignore_case(coding_chunked(), coding_chunked()));
    assert(request_framing(get_with(ft), cfg().body_limits) == Framing::Chunked);
    assert(is_bodiless_method(s_get()));
}

// ---------------------------------------------------------------- D-095: case variants of GET/HEAD/DELETE

/// P11 (D-095, non-vacuity): "HEAD / HTTP/1.1" + "Host: a" (the exact token) is still accepted
/// and forwarded as "HEAD / HTTP/1.1" + "Host: a" + "via: 1.1 p".
pub proof fn pos_head_exact()
    ensures
        transform_request_head(RequestHead { method: m_head(), target: s_slash(), fields: seq![f_host(s_a())] }, cfg())
            == Some(RequestHead { method: m_head(), target: s_slash(), fields: seq![f_host(s_a()), f_via()] }),
        !is_bodiless_case_variant(m_head()) && !is_bodiless_case_variant(m_get()) && !is_bodiless_case_variant(m_delete()),
        !is_bodiless_case_variant(s_post()),
{
    let fs = seq![f_host(s_a())];
    let head = RequestHead { method: m_head(), target: s_slash(), fields: fs };
    lemma_names();
    let x = f_host(s_a());
    lemma_fields4(x, x, x, x, n_host(), fs);
    lemma_fields4(x, x, x, x, n_connection(), fs);
    lemma_fields4(x, x, x, x, n_expect(), fs);
    lemma_fields4(x, x, x, x, n_max_forwards(), fs);
    lemma_fields4(x, x, x, x, name_content_length(), fs);
    lemma_fields4(x, x, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(head, cfg().body_limits) == Framing::NoBody);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::NoBody) + seq![f_via()] =~= seq![x, f_via()]);
}

/// N16 (D-095, M4 review F2): "head", "Head" and "get" are refused, even without content.
pub proof fn neg_case_variant_methods()
    ensures
        transform_request_head(RequestHead { method: seq![b'h', b'e', b'a', b'd'], target: s_slash(), fields: seq![f_host(s_a())] }, cfg())
            == None::<RequestHead>,
        transform_request_head(RequestHead { method: seq![b'H', b'e', b'a', b'd'], target: s_slash(), fields: seq![f_host(s_a())] }, cfg())
            == None::<RequestHead>,
        transform_request_head(RequestHead { method: seq![b'g', b'e', b't'], target: s_slash(), fields: seq![f_host(s_a())] }, cfg())
            == None::<RequestHead>,
{
    let l1 = seq![b'h', b'e', b'a', b'd'];
    let l2 = seq![b'H', b'e', b'a', b'd'];
    let l3 = seq![b'g', b'e', b't'];
    assert(eq_ignore_case(l1, m_head()));
    assert(eq_ignore_case(l2, m_head()));
    assert(eq_ignore_case(l3, m_get()));
    assert(l1[0] != m_head()[0] && l2[1] != m_head()[1] && l3[0] != m_get()[0]);
    assert(l1.len() != m_get().len() && l1.len() != m_delete().len());
    assert(l3.len() != m_head().len() && l3.len() != m_delete().len());
    assert(is_bodiless_case_variant(l1));
    assert(is_bodiless_case_variant(l2));
    assert(is_bodiless_case_variant(l3));
}

// ---------------------------------------------------------------- D-067: "_" look-alikes

/// A request with "Host: a" and a field `f` whose name is the special name `s` with a "-" at
/// position `k` written "_" is refused (D-067), whatever the method.
pub proof fn lemma_lookalike_refused(m: Seq<u8>, f: Field, s: Seq<u8>, k: int)
    requires
        is_special_name(s),
        eq_folded(f.name, s),
        0 <= k < s.len(),
        f.name[k] == 0x5F,
        s[k] == 0x2D,
    ensures
        transform_request_head(RequestHead { method: m, target: s_slash(), fields: seq![f_host(s_a()), f] }, cfg())
            == None::<RequestHead>,
{
    let fs = seq![f_host(s_a()), f];
    assert(ascii_lower(f.name[k]) != ascii_lower(s[k]));
    assert(!eq_ignore_case(f.name, s));
    assert(fs[1] == f);
    assert(eq_folded(fs[1].name, s));
    assert(has_special_lookalike(fs));
}

/// N15 (D-067, review m-1): "Proxy_Authorization", "Keep_Alive", "Proxy_Connection" (GET) and
/// "Max_Forwards" (OPTIONS) are refused: a CGI-style back-end would read them as the
/// hop-by-hop / Max-Forwards fields the proxy removes or checks.
pub proof fn neg_special_lookalikes()
    ensures
        transform_request_head(
            get_with(
                seq![
                    f_host(s_a()),
                    Field {
                        name: seq![b'P', b'r', b'o', b'x', b'y', b'_', b'A', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n'],
                        value: seq![b'x'],
                    },
                ],
            ),
            cfg(),
        ) == None::<RequestHead>,
        transform_request_head(
            get_with(
                seq![
                    f_host(s_a()),
                    Field { name: seq![b'K', b'e', b'e', b'p', b'_', b'A', b'l', b'i', b'v', b'e'], value: seq![b'x'] },
                ],
            ),
            cfg(),
        ) == None::<RequestHead>,
        transform_request_head(
            get_with(
                seq![
                    f_host(s_a()),
                    Field {
                        name: seq![b'P', b'r', b'o', b'x', b'y', b'_', b'C', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'],
                        value: seq![b'x'],
                    },
                ],
            ),
            cfg(),
        ) == None::<RequestHead>,
        transform_request_head(
            RequestHead {
                method: m_options(),
                target: s_slash(),
                fields: seq![
                    f_host(s_a()),
                    Field { name: seq![b'M', b'a', b'x', b'_', b'F', b'o', b'r', b'w', b'a', b'r', b'd', b's'], value: seq![b'0'] },
                ],
            },
            cfg(),
        ) == None::<RequestHead>,
{
    let pa = Field {
        name: seq![b'P', b'r', b'o', b'x', b'y', b'_', b'A', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n'],
        value: seq![b'x'],
    };
    assert(eq_folded(pa.name, n_proxy_authorization()));
    lemma_lookalike_refused(s_get(), pa, n_proxy_authorization(), 5);
    let ka = Field { name: seq![b'K', b'e', b'e', b'p', b'_', b'A', b'l', b'i', b'v', b'e'], value: seq![b'x'] };
    assert(eq_folded(ka.name, n_keep_alive()));
    lemma_lookalike_refused(s_get(), ka, n_keep_alive(), 4);
    let pc = Field {
        name: seq![b'P', b'r', b'o', b'x', b'y', b'_', b'C', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'],
        value: seq![b'x'],
    };
    assert(eq_folded(pc.name, n_proxy_connection()));
    lemma_lookalike_refused(s_get(), pc, n_proxy_connection(), 5);
    let mf = Field { name: seq![b'M', b'a', b'x', b'_', b'F', b'o', b'r', b'w', b'a', b'r', b'd', b's'], value: seq![b'0'] };
    assert(eq_folded(mf.name, n_max_forwards()));
    lemma_lookalike_refused(m_options(), mf, n_max_forwards(), 3);
}

// ---------------------------------------------------------------- 2026-11-20: client compatibility

/// P12 (D-105): a curl-style "POST / HTTP/1.1" + "Host: a" + "Content-Length: 5" +
/// "Expect: 100-continue" is accepted; the Expect line is forwarded unchanged, at its received
/// position (the received Content-Length is replaced by the canonical one after the kept
/// fields, D-055).
pub proof fn pos_post_expect_continue()
    ensures
        transform_request_head(
            RequestHead { method: s_post(), target: s_slash(), fields: seq![f_host(s_a()), f_cl(seq![b'5']), f_expect(v_100_continue())] },
            cfg(),
        ) == Some(
            RequestHead {
                method: s_post(),
                target: s_slash(),
                fields: seq![f_host(s_a()), f_expect(v_100_continue()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()],
            },
        ),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let e = f_expect(v_100_continue());
    let fs = seq![x, c, e];
    let head = RequestHead { method: s_post(), target: s_slash(), fields: fs };
    lemma_names();
    lemma_plain_names();
    lemma_fields4(x, c, e, x, n_connection(), fs);
    assert(field_values(fs, n_connection()) =~= Seq::<Seq<u8>>::empty());
    lemma_expect_name(v_100_continue(), fs);
    assert(!is_framing_lookalike(c));
    assert(!is_hop_by_hop_name(c.name));
    lemma_fields4(x, c, e, x, n_host(), fs);
    lemma_fields4(x, c, e, x, n_expect(), fs);
    lemma_fields4(x, c, e, x, n_max_forwards(), fs);
    lemma_fields4(x, c, e, x, name_content_length(), fs);
    lemma_fields4(x, c, e, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else if i == 1 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(field_values(fs, n_host()) =~= seq![s_a()]);
    assert(field_values(fs, n_expect()) =~= seq![v_100_continue()]);
    assert(expect_value_ok(fs));
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![b'5']) == 5);
    assert(is_content_length_value(seq![b'5']));
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'5']]);
    assert(field_values(fs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(request_framing(head, cfg().body_limits) == Framing::ContentLength(5));
    assert(!framing_is_empty(request_framing(head, cfg().body_limits)));
    assert(decimal_digits(5) =~= seq![b'5']);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(is_field_value(v_100_continue()));
    assert(valid_field(e));
    assert(valid_field(x));
    assert(valid_field(c));
    assert(valid_request_head(head));
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else if i == 1 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(!is_bodiless_method(s_post()));
    assert(!eq_ignore_case(s_post(), m_head()));
    assert(!eq_ignore_case(s_post(), m_connect()) && !eq_ignore_case(s_post(), m_trace()));
    assert(!eq_ignore_case(s_post(), m_options()));
    assert(request_acceptable(head, cfg()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= seq![x, e]);
    assert(seq![x, e] + framing_fields(Framing::ContentLength(5)) + seq![f_via()] =~= seq![
        x,
        e,
        Field { name: name_content_length(), value: seq![b'5'] },
        f_via(),
    ]);
}

/// "/?a[]=1&b={x}"
pub open spec fn s_brackets() -> Seq<u8> {
    seq![b'/', b'?', b'a', b'[', b']', b'=', b'1', b'&', b'b', b'=', b'{', b'x', b'}']
}

/// P13 (D-103): the target "/?a[]=1&b={x}" (not RFC 3986: "[", "]", "{", "}" are not pchar) is
/// accepted as origin-form, and "GET /?a[]=1&b={x}" + "Host: a" is forwarded with the target
/// unchanged. So are "|", "^", "`", DQUOTE, "<", ">", "\" and "%41".
pub proof fn pos_target_brackets()
    ensures
        is_origin_form(s_brackets()),
        transform_request_head(RequestHead { method: s_get(), target: s_brackets(), fields: seq![f_host(s_a())] }, cfg())
            == Some(RequestHead { method: s_get(), target: s_brackets(), fields: seq![f_host(s_a()), f_via()] }),
        is_origin_form(seq![b'/', b'|', b'^', b'`', 0x22u8, b'<', b'>', 0x5Cu8, b'%', b'4', b'1']),
{
    let t = s_brackets();
    assert(is_path_query(t));
    let t2 = seq![b'/', b'|', b'^', b'`', 0x22u8, b'<', b'>', 0x5Cu8, b'%', b'4', b'1'];
    assert(pct_encoded_at(t2, 8));
    assert(is_path_query(t2));
    let fs = seq![f_host(s_a())];
    let head = RequestHead { method: s_get(), target: t, fields: fs };
    lemma_names();
    let x = f_host(s_a());
    lemma_fields4(x, x, x, x, n_host(), fs);
    lemma_fields4(x, x, x, x, n_connection(), fs);
    lemma_fields4(x, x, x, x, n_expect(), fs);
    lemma_fields4(x, x, x, x, n_max_forwards(), fs);
    lemma_fields4(x, x, x, x, name_content_length(), fs);
    lemma_fields4(x, x, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(head, cfg().body_limits) == Framing::NoBody);
    assert(is_authority(s_a()));
    assert(is_request_target(t));
    assert(valid_request_head(head));
    lemma_plain_names();
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {}
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(origin_target(t) == t);
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::NoBody) + seq![f_via()] =~= seq![x, f_via()]);
}

/// N17 (D-103): still refused in a target: "#" ("/?a#b"), a bare "%" ("/%" and "/%zz"),
/// obs-text ("/\xFF"), DEL ("/\x7F"), SP, HTAB.
pub proof fn neg_target_chars()
    ensures
        !is_origin_form(seq![b'/', b'?', b'a', b'#', b'b']),
        !is_origin_form(seq![b'/', b'%']),
        !is_origin_form(seq![b'/', b'%', b'z', b'z']),
        !is_origin_form(seq![b'/', 0xFFu8]),
        !is_origin_form(seq![b'/', 0x7Fu8]),
        !is_origin_form(seq![b'/', 0x20u8]),
        !is_origin_form(seq![b'/', 0x09u8]),
        !is_absolute_form(seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'a', b'/', b'#']),
{
    let t1 = seq![b'/', b'?', b'a', b'#', b'b'];
    assert(!is_path_query_octet(t1[3]));
    let t2 = seq![b'/', b'%'];
    assert(t2[1] == 0x25 && !pct_encoded_at(t2, 1));
    let t3 = seq![b'/', b'%', b'z', b'z'];
    assert(t3[1] == 0x25 && !is_hexdig(t3[2]));
    assert(!pct_encoded_at(t3, 1));
    assert(!is_path_query_octet(seq![b'/', 0xFFu8][1]));
    assert(!is_path_query_octet(seq![b'/', 0x7Fu8][1]));
    assert(!is_path_query_octet(seq![b'/', 0x20u8][1]));
    assert(!is_path_query_octet(seq![b'/', 0x09u8][1]));
    let ta = seq![b'h', b't', b't', b'p', b':', b'/', b'/', b'a', b'/', b'#'];
    let u = after_scheme(ta);
    assert(u =~= seq![b'a', b'/', b'#']);
    lemma_authority_at(u, 1);
    assert(abs_path_query(ta) =~= seq![b'/', b'#']);
    assert(!is_path_query_octet(abs_path_query(ta)[1]));
}

/// P14 (D-104): "GET / HTTP/1.1" + "Host: a" + "Content-Length: 5" is accepted and forwarded with
/// "content-length: 5"; it is a GET with content (`content_on_get_delete`), so its exchange
/// closes the connection (M4 `closes_after`, sanity_m4 `pos_get_content_closes`).
pub proof fn pos_get_with_content()
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), cfg()) == Some(
            RequestHead {
                method: s_get(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()],
            },
        ),
        content_on_get_delete(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), cfg().body_limits),
        !content_on_get_delete(get_with(seq![f_host(s_a()), f_cl(seq![b'0'])]), cfg().body_limits),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let fs = seq![x, c];
    let head = get_with(fs);
    lemma_names();
    lemma_plain_names();
    assert(!is_framing_lookalike(c));
    assert(!is_hop_by_hop_name(c.name));
    lemma_fields4(x, c, x, x, n_host(), fs);
    lemma_fields4(x, c, x, x, n_connection(), fs);
    lemma_fields4(x, c, x, x, n_expect(), fs);
    lemma_fields4(x, c, x, x, n_max_forwards(), fs);
    lemma_fields4(x, c, x, x, name_content_length(), fs);
    lemma_fields4(x, c, x, x, name_transfer_encoding(), fs);
    lemma_no_connection(fs);
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![b'5']) == 5);
    assert(is_content_length_value(seq![b'5']));
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'5']]);
    assert(request_framing(head, cfg().body_limits) == Framing::ContentLength(5));
    assert(field_values(fs, n_expect()) =~= Seq::<Seq<u8>>::empty());
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(decimal_digits(5) =~= seq![b'5']);
    assert(is_origin_form(s_slash()));
    assert(is_authority(s_a()));
    assert(valid_request_head(head));
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {
        if i == 0 {} else {}
    }
    lemma_no_special_lookalike(fs);
    assert(request_acceptable(head, cfg()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(seq![x] + framing_fields(Framing::ContentLength(5)) + seq![f_via()] =~= seq![
        x,
        Field { name: name_content_length(), value: seq![b'5'] },
        f_via(),
    ]);
    pos_get_content_length_zero();
    let c0 = f_cl(seq![b'0']);
    let fs0 = seq![x, c0];
    lemma_fields4(x, c0, x, x, name_content_length(), fs0);
    lemma_fields4(x, c0, x, x, name_transfer_encoding(), fs0);
    assert(!is_framing_lookalike(c0));
    assert forall|i: int| 0 <= i < fs0.len() implies !is_framing_lookalike(#[trigger] fs0[i]) by {
        if i == 0 {} else {}
    }
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    assert(decimal_value(seq![b'0']) == 0);
    assert(field_values(fs0, name_content_length()) =~= seq![seq![b'0']]);
    assert(request_framing(get_with(fs0), cfg().body_limits) == Framing::ContentLength(0));
}

} // verus!
