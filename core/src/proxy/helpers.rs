//! Exec helpers of the head transformation (M3). Each is proven equal to the spec function
//! it computes. None of them allocates: they read spans of the caller's buffer, and the
//! `push_*` / `emit_*` functions only append to `out`.

use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_lists::*;
use crate::parse::types::*;
use crate::parse::line::{is_tchar_exec, is_ows_exec};
use crate::framing::{eq_ignore_case_exec, eq_folded_exec};
use crate::body::decoder::hex_val;

verus! {

// ------------------------------------------------------------------ literals

pub fn lit_host() -> (r: [u8; 4])
    ensures
        r@ == n_host(),
{
    let r = [b'h', b'o', b's', b't'];
    assert(r@ =~= n_host());
    r
}

pub fn lit_connection() -> (r: [u8; 10])
    ensures
        r@ == n_connection(),
{
    let r = [b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'];
    assert(r@ =~= n_connection());
    r
}

pub fn lit_keep_alive() -> (r: [u8; 10])
    ensures
        r@ == n_keep_alive(),
{
    let r = [b'k', b'e', b'e', b'p', b'-', b'a', b'l', b'i', b'v', b'e'];
    assert(r@ =~= n_keep_alive());
    r
}

pub fn lit_proxy_connection() -> (r: [u8; 16])
    ensures
        r@ == n_proxy_connection(),
{
    let r = [b'p', b'r', b'o', b'x', b'y', b'-', b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n'];
    assert(r@ =~= n_proxy_connection());
    r
}

pub fn lit_te() -> (r: [u8; 2])
    ensures
        r@ == n_te(),
{
    let r = [b't', b'e'];
    assert(r@ =~= n_te());
    r
}

pub fn lit_transfer_encoding() -> (r: [u8; 17])
    ensures
        r@ == name_transfer_encoding(),
{
    let r = [b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g'];
    assert(r@ =~= name_transfer_encoding());
    r
}

pub fn lit_content_length() -> (r: [u8; 14])
    ensures
        r@ == name_content_length(),
{
    let r = [b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h'];
    assert(r@ =~= name_content_length());
    r
}

pub fn lit_upgrade() -> (r: [u8; 7])
    ensures
        r@ == n_upgrade(),
{
    let r = [b'u', b'p', b'g', b'r', b'a', b'd', b'e'];
    assert(r@ =~= n_upgrade());
    r
}

pub fn lit_proxy_authenticate() -> (r: [u8; 18])
    ensures
        r@ == n_proxy_authenticate(),
{
    let r = [
        b'p', b'r', b'o', b'x', b'y', b'-', b'a', b'u', b't', b'h', b'e', b'n', b't', b'i', b'c', b'a', b't', b'e',
    ];
    assert(r@ =~= n_proxy_authenticate());
    r
}

pub fn lit_proxy_authorization() -> (r: [u8; 19])
    ensures
        r@ == n_proxy_authorization(),
{
    let r = [
        b'p', b'r', b'o', b'x', b'y', b'-', b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o',
        b'n',
    ];
    assert(r@ =~= n_proxy_authorization());
    r
}

pub fn lit_trailer() -> (r: [u8; 7])
    ensures
        r@ == n_trailer(),
{
    let r = [b't', b'r', b'a', b'i', b'l', b'e', b'r'];
    assert(r@ =~= n_trailer());
    r
}

pub fn lit_expect() -> (r: [u8; 6])
    ensures
        r@ == n_expect(),
{
    let r = [b'e', b'x', b'p', b'e', b'c', b't'];
    assert(r@ =~= n_expect());
    r
}

/// "100-continue"
pub fn lit_100_continue() -> (r: [u8; 12])
    ensures
        r@ == v_100_continue(),
{
    let r = [b'1', b'0', b'0', b'-', b'c', b'o', b'n', b't', b'i', b'n', b'u', b'e'];
    assert(r@ =~= v_100_continue());
    r
}

pub fn lit_max_forwards() -> (r: [u8; 12])
    ensures
        r@ == n_max_forwards(),
{
    let r = [b'm', b'a', b'x', b'-', b'f', b'o', b'r', b'w', b'a', b'r', b'd', b's'];
    assert(r@ =~= n_max_forwards());
    r
}

pub fn lit_via() -> (r: [u8; 3])
    ensures
        r@ == n_via(),
{
    let r = [b'v', b'i', b'a'];
    assert(r@ =~= n_via());
    r
}

pub fn lit_close() -> (r: [u8; 5])
    ensures
        r@ == n_close(),
{
    let r = [b'c', b'l', b'o', b's', b'e'];
    assert(r@ =~= n_close());
    r
}

pub fn lit_connect() -> (r: [u8; 7])
    ensures
        r@ == m_connect(),
{
    let r = [b'C', b'O', b'N', b'N', b'E', b'C', b'T'];
    assert(r@ =~= m_connect());
    r
}

pub fn lit_options() -> (r: [u8; 7])
    ensures
        r@ == m_options(),
{
    let r = [b'O', b'P', b'T', b'I', b'O', b'N', b'S'];
    assert(r@ =~= m_options());
    r
}

pub fn lit_trace() -> (r: [u8; 5])
    ensures
        r@ == m_trace(),
{
    let r = [b'T', b'R', b'A', b'C', b'E'];
    assert(r@ =~= m_trace());
    r
}

pub fn lit_get() -> (r: [u8; 3])
    ensures
        r@ == m_get(),
{
    let r = [b'G', b'E', b'T'];
    assert(r@ =~= m_get());
    r
}

pub fn lit_head() -> (r: [u8; 4])
    ensures
        r@ == m_head(),
{
    let r = [b'H', b'E', b'A', b'D'];
    assert(r@ =~= m_head());
    r
}

pub fn lit_delete() -> (r: [u8; 6])
    ensures
        r@ == m_delete(),
{
    let r = [b'D', b'E', b'L', b'E', b'T', b'E'];
    assert(r@ =~= m_delete());
    r
}

// ------------------------------------------------------------------ output

/// Appends all of `lit` to `out`.
pub fn push_lit(lit: &[u8], out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + lit@,
{
    let ghost out0 = out@;
    let mut i: usize = 0;
    while i < lit.len()
        invariant
            i <= lit@.len(),
            out@ == out0 + lit@.subrange(0, i as int),
        decreases lit@.len() - i,
    {
        out.push(lit[i]);
        proof {
            assert(lit@.subrange(0, i + 1) =~= lit@.subrange(0, i as int).push(lit@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(lit@.subrange(0, lit@.len() as int) =~= lit@);
    }
}

/// Appends the canonical decimal spelling of `n` (no leading zero) to `out`.
/// Recursion depth is the number of digits: at most 20.
pub fn emit_decimal(n: u64, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + decimal_digits(n as nat),
    decreases n,
{
    if n < 10 {
        out.push(0x30 + n as u8);
        assert(out@ =~= old(out)@ + decimal_digits(n as nat));
    } else {
        emit_decimal(n / 10, out);
        out.push(0x30 + (n % 10) as u8);
        assert(out@ =~= old(out)@ + decimal_digits(n as nat));
    }
}

// ------------------------------------------------------------------ octet classes on spans

/// RFC 9110 §5.6.2 token, on a span.
pub fn is_token_span(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == is_token(s.view(buf@)),
{
    let ghost v = s.view(buf@);
    if s.start == s.end {
        return false;
    }
    let mut i: usize = s.start;
    while i < s.end
        invariant
            s.wf(buf@.len()),
            v == s.view(buf@),
            s.start <= i <= s.end,
            forall|k: int| 0 <= k < i - s.start ==> is_tchar(#[trigger] v[k]),
        decreases s.end - i,
    {
        assert(v[i - s.start] == buf@[i as int]);
        if !is_tchar_exec(buf[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Path and query octets (D-103: VCHAR except "#") with pct-encoding, on a span (`is_path_query`).
pub fn is_path_query_span(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == is_path_query(s.view(buf@)),
{
    let ghost v = s.view(buf@);
    let n = s.end - s.start;
    let mut i: usize = 0;
    while i < n
        invariant
            s.wf(buf@.len()),
            v == s.view(buf@),
            n == s.end - s.start,
            i <= n,
            forall|k: int| 0 <= k < i ==> is_path_query_octet(#[trigger] v[k]),
            forall|k: int| 0 <= k < i && v[k] == 0x25 ==> #[trigger] pct_encoded_at(v, k),
        decreases n - i,
    {
        let b = buf[s.start + i];
        assert(v[i as int] == b);
        // D-103: every VCHAR except "#".
        let ok = 0x21 <= b && b <= 0x7E && b != 0x23;
        if !ok {
            assert(!is_path_query_octet(v[i as int]));
            return false;
        }
        if b == 0x25 {
            if n - i <= 2 {
                assert(!pct_encoded_at(v, i as int));
                return false;
            }
            let h1 = hex_val(buf[s.start + i + 1]);
            let h2 = hex_val(buf[s.start + i + 2]);
            assert(v[i + 1] == buf@[s.start + i + 1]);
            assert(v[i + 2] == buf@[s.start + i + 2]);
            if h1.is_none() || h2.is_none() {
                assert(!pct_encoded_at(v, i as int));
                return false;
            }
            assert(pct_encoded_at(v, i as int));
        }
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < v.len() implies is_path_query_octet(#[trigger] v[k]) by {}
        assert forall|k: int| 0 <= k < v.len() && v[k] == 0x25 implies #[trigger] pct_encoded_at(v, k) by {}
    }
    true
}

/// The authority grammar of D-050 (`is_authority`), on a span.
pub fn is_authority_span(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == is_authority(s.view(buf@)),
{
    let ghost v = s.view(buf@);
    let n = s.end - s.start;
    if n == 0 {
        return false;
    }
    assert(v[0] == buf@[s.start as int]);
    assert(v[n - 1] == buf@[s.end - 1]);
    if buf[s.start] == 0x3A || buf[s.end - 1] == 0x3A {
        return false;
    }
    let mut seen = false;
    let mut i: usize = 0;
    while i < n
        invariant
            s.wf(buf@.len()),
            v == s.view(buf@),
            n == s.end - s.start,
            i <= n,
            forall|k: int|
                0 <= k < i ==> is_alpha(#[trigger] v[k]) || is_digit(v[k]) || v[k] == 0x2D || v[k] == 0x2E || v[k]
                    == 0x3A,
            seen <==> exists|k: int| 0 <= k < i && #[trigger] v[k] == 0x3A,
            forall|k: int, j: int| 0 <= k < j < i && (#[trigger] v[k]) == 0x3A ==> is_digit(#[trigger] v[j]),
        decreases n - i,
    {
        let b = buf[s.start + i];
        assert(v[i as int] == b);
        let cls = (0x41 <= b && b <= 0x5A) || (0x61 <= b && b <= 0x7A) || (0x30 <= b && b <= 0x39) || b == 0x2D
            || b == 0x2E || b == 0x3A;
        if !cls {
            return false;
        }
        let dig = 0x30 <= b && b <= 0x39;
        if seen && !dig {
            let ghost k = choose|k: int| 0 <= k < i && #[trigger] v[k] == 0x3A;
            assert(!is_digit(v[i as int]));
            return false;
        }
        proof {
            assert forall|k: int, j: int| 0 <= k < j < i + 1 && (#[trigger] v[k]) == 0x3A implies is_digit(
                #[trigger] v[j],
            ) by {
                if j == i {
                    assert(seen);
                }
            }
        }
        if b == 0x3A {
            seen = true;
        }
        i += 1;
    }
    true
}

/// Two spans of `buf` are equal up to ASCII letter case.
pub fn eq_ic_spans(buf: &[u8], a: &Span, b: &Span) -> (r: bool)
    requires
        a.wf(buf@.len()),
        b.wf(buf@.len()),
    ensures
        r == eq_ignore_case(a.view(buf@), b.view(buf@)),
{
    let lit = slice_subrange(buf, b.start, b.end);
    eq_ignore_case_exec(buf, a, lit)
}

// ------------------------------------------------------------------ fields by name

/// Counts the field lines named `lit` (up to 2) and finds the first one:
/// `n` is the number of entries of `field_values`, capped at 2.
pub fn count_named(head: &HeadSpans, buf: &[u8], lit: &[u8]) -> (r: (usize, usize))
    requires
        head.wf(buf@.len()),
    ensures
        r.0 <= 2,
        r.0 == 0 <==> field_values(head.view(buf@).fields, lit@).len() == 0,
        r.0 == 1 <==> field_values(head.view(buf@).fields, lit@).len() == 1,
        r.0 >= 1 ==> r.1 < head.fields@.len() && field_values(head.view(buf@).fields, lit@)[0]
            == head.fields@[r.1 as int].value.view(buf@),
{
    let ghost fields = head.view(buf@).fields;
    let ghost name = lit@;
    let mut n: usize = 0;
    let mut idx: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(fields.take(0) =~= Seq::<Field>::empty());
    }
    while i < head.fields.len()
        invariant
            head.wf(buf@.len()),
            fields == head.view(buf@).fields,
            fields.len() == head.fields@.len(),
            name == lit@,
            i <= head.fields@.len(),
            n <= 2,
            n == (if field_values(fields.take(i as int), name).len() >= 2 {
                2
            } else {
                field_values(fields.take(i as int), name).len()
            }),
            n >= 1 ==> idx < i && field_values(fields.take(i as int), name)[0] == fields[idx as int].value,
        decreases head.fields@.len() - i,
    {
        let f = &head.fields[i];
        proof {
            let fv = fields[i as int];
            assert(fv == f.view(buf@));
            assert(fields.take(i + 1) =~= fields.take(i as int).push(fv));
            lemma_fv_push(fields.take(i as int), fv, name);
        }
        if eq_ignore_case_exec(buf, &f.name, lit) {
            if n == 0 {
                idx = i;
            }
            if n < 2 {
                n += 1;
            }
        }
        i += 1;
    }
    proof {
        assert(fields.take(i as int) =~= fields);
    }
    (n, idx)
}

// ------------------------------------------------------------------ lists

/// The OWS-trimmed part of `buf[p..q]`.
pub fn trim_span(buf: &[u8], p: usize, q: usize) -> (r: Span)
    requires
        p <= q <= buf@.len(),
    ensures
        p <= r.start <= r.end <= q,
        r.view(buf@) == trim_ows(buf@.subrange(p as int, q as int)),
{
    let ghost s = buf@.subrange(p as int, q as int);
    let mut a = p;
    while a < q && is_ows_exec(buf[a])
        invariant
            p <= a <= q <= buf@.len(),
            s == buf@.subrange(p as int, q as int),
            forall|j: int| 0 <= j < a - p ==> is_ows_byte(#[trigger] s[j]),
        decreases q - a,
    {
        assert(s[a - p] == buf@[a as int]);
        a += 1;
    }
    let mut b = q;
    while b > a && is_ows_exec(buf[b - 1])
        invariant
            p <= a <= b <= q <= buf@.len(),
            s == buf@.subrange(p as int, q as int),
            forall|j: int| b - p <= j < q - p ==> is_ows_byte(#[trigger] s[j]),
        decreases b - a,
    {
        assert(s[b - 1 - p] == buf@[b - 1]);
        b -= 1;
    }
    proof {
        if a < b {
            assert(s[a - p] == buf@[a as int]);
            assert(s[b - 1 - p] == buf@[b - 1]);
        }
        lemma_trim_at(s, a - p, b - p);
        assert(s.subrange(a - p, b - p) =~= buf@.subrange(a as int, b as int));
    }
    Span { start: a, end: b }
}

/// The question `qholds` about one connection option.
pub fn elem_query(buf: &[u8], e: &Span, bad: bool, name: &[u8]) -> (r: bool)
    requires
        e.wf(buf@.len()),
    ensures
        r == qholds(bad, name@, e.view(buf@)),
{
    if bad {
        let ok_shape = e.start == e.end || is_token_span(buf, e);
        let l1 = lit_content_length();
        let l2 = lit_transfer_encoding();
        let l3 = lit_host();
        let l4 = lit_via();
        let refused = eq_folded_exec(buf, e, l1.as_slice()) || eq_folded_exec(buf, e, l2.as_slice())
            || eq_folded_exec(buf, e, l3.as_slice()) || eq_folded_exec(buf, e, l4.as_slice());
        !(ok_shape && !refused)
    } else {
        eq_ignore_case_exec(buf, e, name)
    }
}

/// The question about every element of one list value (`list_elements`).
pub fn value_query(buf: &[u8], v: &Span, bad: bool, name: &[u8]) -> (r: bool)
    requires
        v.wf(buf@.len()),
    ensures
        r == any_q(list_elements(v.view(buf@)), bad, name@),
{
    let mut p = v.start;
    let mut found = false;
    let mut more = true;
    while more
        invariant
            v.wf(buf@.len()),
            v.start <= p <= v.end,
            more ==> any_q(list_elements(v.view(buf@)), bad, name@) == (found || any_q(
                list_elements(buf@.subrange(p as int, v.end as int)),
                bad,
                name@,
            )),
            !more ==> any_q(list_elements(v.view(buf@)), bad, name@) == found,
        decreases 2 * (v.end - p) + (if more {
            1int
        } else {
            0int
        }),
    {
        let ghost r = buf@.subrange(p as int, v.end as int);
        let mut q = p;
        while q < v.end && buf[q] != 0x2C
            invariant
                v.wf(buf@.len()),
                p <= q <= v.end,
                r == buf@.subrange(p as int, v.end as int),
                forall|j: int| 0 <= j < q - p ==> #[trigger] r[j] != 0x2C,
            decreases v.end - q,
        {
            assert(r[q - p] == buf@[q as int]);
            q += 1;
        }
        proof {
            if q < v.end {
                assert(r[q - p] == buf@[q as int]);
            }
            lemma_list_step(r, q - p);
            assert(r.subrange(0, q - p) =~= buf@.subrange(p as int, q as int));
        }
        let e = trim_span(buf, p, q);
        let h = elem_query(buf, &e, bad, name);
        proof {
            lemma_any_one(e.view(buf@), bad, name@);
            if q < v.end {
                assert(r.subrange(q - p + 1, r.len() as int) =~= buf@.subrange(q + 1, v.end as int));
                lemma_any_append(
                    seq![e.view(buf@)],
                    list_elements(buf@.subrange(q + 1, v.end as int)),
                    bad,
                    name@,
                );
            } else {
                assert(r.subrange(0, q - p) =~= r);
            }
        }
        found = found || h;
        if q < v.end {
            p = q + 1;
        } else {
            more = false;
        }
    }
    found
}

/// The question about every connection option of the head (`conn_options`).
pub fn conn_query(head: &HeadSpans, buf: &[u8], bad: bool, name: &[u8]) -> (r: bool)
    requires
        head.wf(buf@.len()),
    ensures
        r == any_q(conn_options(head.view(buf@).fields), bad, name@),
{
    let ghost fields = head.view(buf@).fields;
    let lc = lit_connection();
    let mut found = false;
    let mut i: usize = 0;
    proof {
        assert(fields.take(0) =~= Seq::<Field>::empty());
        assert(field_values(fields.take(0), n_connection()) =~= Seq::<Seq<u8>>::empty());
        assert(elements_of(Seq::<Seq<u8>>::empty()) =~= Seq::<Seq<u8>>::empty());
        lemma_any_empty(bad, name@);
    }
    while i < head.fields.len()
        invariant
            head.wf(buf@.len()),
            fields == head.view(buf@).fields,
            fields.len() == head.fields@.len(),
            lc@ == n_connection(),
            i <= head.fields@.len(),
            found == any_q(elements_of(field_values(fields.take(i as int), n_connection())), bad, name@),
        decreases head.fields@.len() - i,
    {
        let f = &head.fields[i];
        proof {
            let fv = fields[i as int];
            assert(fv == f.view(buf@));
            assert(fields.take(i + 1) =~= fields.take(i as int).push(fv));
            lemma_conn_push(fields.take(i as int), fv);
        }
        if eq_ignore_case_exec(buf, &f.name, lc.as_slice()) {
            let h = value_query(buf, &f.value, bad, name);
            proof {
                lemma_any_append(
                    elements_of(field_values(fields.take(i as int), n_connection())),
                    list_elements(f.value.view(buf@)),
                    bad,
                    name@,
                );
            }
            found = found || h;
        }
        i += 1;
    }
    proof {
        assert(fields.take(i as int) =~= fields);
    }
    found
}

} // verus!
