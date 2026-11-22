//! The exec head transformation (M3): `ProxyTransform` implements the frozen trait
//! `spec::proxy_contract::HeadTransform`.
//!
//! All decisions are taken first, on spans of the caller's buffer, without writing anything;
//! only then is the forwarded head appended to `out`. The only allocation is the growth of
//! `out` (no other Vec is created).

use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
use crate::spec::body_contract::*;
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_lists::*;
use crate::parse::types::*;
use crate::serialize::push_span;
use crate::framing::{eq_folded_exec, eq_ignore_case_exec, is_cl_name, RequestFraming};
use crate::proxy::helpers::*;

verus! {

/// The two parts of an accepted absolute-form target: authority and path-and-query.
pub fn absolute_parts(buf: &[u8], t: &Span) -> (r: Option<(Span, Span)>)
    requires
        t.wf(buf@.len()),
    ensures
        r is Some <==> is_absolute_form(t.view(buf@)),
        r matches Some(p) ==> p.0.wf(buf@.len()) && p.1.wf(buf@.len()) && p.0.view(buf@) == abs_authority(
            t.view(buf@),
        ) && p.1.view(buf@) == abs_path_query(t.view(buf@)),
{
    let ghost tv = t.view(buf@);
    let n = t.end - t.start;
    if n < 7 {
        return None;
    }
    let s0 = t.start;
    proof {
        assert forall|j: int| 0 <= j < 7 implies #[trigger] tv.subrange(0, 7)[j] == buf@[s0 + j] by {}
    }
    if !(buf[s0] == 0x68 && buf[s0 + 1] == 0x74 && buf[s0 + 2] == 0x74 && buf[s0 + 3] == 0x70 && buf[s0 + 4]
        == 0x3A && buf[s0 + 5] == 0x2F && buf[s0 + 6] == 0x2F) {
        proof {
            if tv.subrange(0, 7) == http_prefix() {
                assert(tv.subrange(0, 7)[0] == http_prefix()[0]);
                assert(tv.subrange(0, 7)[1] == http_prefix()[1]);
                assert(tv.subrange(0, 7)[2] == http_prefix()[2]);
                assert(tv.subrange(0, 7)[3] == http_prefix()[3]);
                assert(tv.subrange(0, 7)[4] == http_prefix()[4]);
                assert(tv.subrange(0, 7)[5] == http_prefix()[5]);
                assert(tv.subrange(0, 7)[6] == http_prefix()[6]);
            }
        }
        return None;
    }
    proof {
        assert(tv.subrange(0, 7) =~= http_prefix());
    }
    let a0 = s0 + 7;
    let ghost u = after_scheme(tv);
    proof {
        assert(u =~= buf@.subrange(a0 as int, t.end as int));
    }
    let mut k = a0;
    while k < t.end && buf[k] != 0x2F && buf[k] != 0x3F && buf[k] != 0x23
        invariant
            t.wf(buf@.len()),
            a0 <= k <= t.end,
            u == buf@.subrange(a0 as int, t.end as int),
            forall|j: int| 0 <= j < k - a0 ==> #[trigger] u[j] != 0x2F && u[j] != 0x3F && u[j] != 0x23,
        decreases t.end - k,
    {
        assert(u[k - a0] == buf@[k as int]);
        k += 1;
    }
    proof {
        if k < t.end {
            assert(u[k - a0] == buf@[k as int]);
        }
        lemma_authority_len_at(u, k - a0);
        assert(abs_authority(tv) =~= buf@.subrange(a0 as int, k as int));
        assert(abs_path_query(tv) =~= buf@.subrange(k as int, t.end as int));
    }
    let a = Span { start: a0, end: k };
    let q = Span { start: k, end: t.end };
    if is_authority_span(buf, &a) && is_path_query_span(buf, &q) {
        Some((a, q))
    } else {
        None
    }
}

/// The field name in span `s` is a hop-by-hop name (`is_hop_by_hop_name`).
pub fn is_hop_by_hop_span(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == is_hop_by_hop_name(s.view(buf@)),
{
    let l1 = lit_connection();
    let l2 = lit_keep_alive();
    let l3 = lit_proxy_connection();
    let l4 = lit_te();
    let l5 = lit_transfer_encoding();
    let l6 = lit_upgrade();
    let l7 = lit_proxy_authenticate();
    let l8 = lit_proxy_authorization();
    let l9 = lit_trailer();
    eq_ignore_case_exec(buf, s, l1.as_slice()) || eq_ignore_case_exec(buf, s, l2.as_slice()) || eq_ignore_case_exec(
        buf,
        s,
        l3.as_slice(),
    ) || eq_ignore_case_exec(buf, s, l4.as_slice()) || eq_ignore_case_exec(buf, s, l5.as_slice())
        || eq_ignore_case_exec(buf, s, l6.as_slice()) || eq_ignore_case_exec(buf, s, l7.as_slice())
        || eq_ignore_case_exec(buf, s, l8.as_slice()) || eq_ignore_case_exec(buf, s, l9.as_slice())
}

/// The method in span `m` is GET, HEAD or DELETE, ignoring case (`is_bodiless_method`, D-066).
pub fn is_bodiless_span(buf: &[u8], m: &Span) -> (r: bool)
    requires
        m.wf(buf@.len()),
    ensures
        r == is_bodiless_method(m.view(buf@)),
{
    let l1 = lit_get();
    let l2 = lit_head();
    let l3 = lit_delete();
    eq_ignore_case_exec(buf, m, l1.as_slice()) || eq_ignore_case_exec(buf, m, l2.as_slice())
        || eq_ignore_case_exec(buf, m, l3.as_slice())
}

/// The span `s` of `buf` is exactly `lit` (octet for octet).
pub fn eq_exact_span(buf: &[u8], s: &Span, lit: &[u8]) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == (s.view(buf@) == lit@),
{
    let n = s.end - s.start;
    let ghost v = s.view(buf@);
    if n != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            s.wf(buf@.len()),
            n == s.end - s.start,
            n == lit@.len(),
            v == s.view(buf@),
            i <= n,
            forall|k: int| 0 <= k < i ==> #[trigger] v[k] == lit@[k],
        decreases n - i,
    {
        if buf[s.start + i] != lit[i] {
            assert(v[i as int] == buf@[s.start + i]);
            return false;
        }
        i += 1;
    }
    assert(v =~= lit@);
    true
}

/// The method in span `m` is a case variant of GET, HEAD or DELETE that is not the exact token
/// (`is_bodiless_case_variant`, D-095).
pub fn is_bodiless_case_variant_span(buf: &[u8], m: &Span) -> (r: bool)
    requires
        m.wf(buf@.len()),
    ensures
        r == is_bodiless_case_variant(m.view(buf@)),
{
    if !is_bodiless_span(buf, m) {
        return false;
    }
    let l1 = lit_get();
    let l2 = lit_head();
    let l3 = lit_delete();
    !(eq_exact_span(buf, m, l1.as_slice()) || eq_exact_span(buf, m, l2.as_slice()) || eq_exact_span(
        buf,
        m,
        l3.as_slice(),
    ))
}

/// `framing_is_empty` on the exec framing.
pub fn framing_is_empty_exec(f: FramingExec) -> (r: bool)
    ensures
        r == framing_is_empty(f.view()),
{
    match f {
        FramingExec::NoBody => true,
        FramingExec::ContentLength(n) => n == 0,
        _ => false,
    }
}

/// The Expect lines are not acceptable (`!expect_value_ok`, D-105).
pub fn expect_bad_exec(head: &HeadSpans, buf: &[u8]) -> (r: bool)
    requires
        head.wf(buf@.len()),
    ensures
        r == !expect_value_ok(head.view(buf@).fields),
{
    let lexp = lit_expect();
    let (en, ex) = count_named(head, buf, lexp.as_slice());
    if en >= 2 {
        return true;
    }
    if en == 0 {
        return false;
    }
    let ev = head.fields[ex].value;
    assert(head.fields@[ex as int].wf(buf@.len()));
    let l100 = lit_100_continue();
    !eq_ignore_case_exec(buf, &ev, l100.as_slice())
}

/// The exec framing is Chunked.
pub fn framing_is_chunked_exec(f: FramingExec) -> (r: bool)
    ensures
        r == (f.view() is Chunked),
{
    match f {
        FramingExec::Chunked => true,
        _ => false,
    }
}

/// The name `n` is a "_" look-alike of a special name (one field of `has_special_lookalike`).
pub open spec fn lookalike_of_special(n: Seq<u8>) -> bool {
    exists|s: Seq<u8>| is_special_name(s) && #[trigger] eq_folded(n, s) && !eq_ignore_case(n, s)
}

/// `has_special_lookalike` is "some field name is `lookalike_of_special`".
pub proof fn lemma_special_lookalike_at(fields: Seq<Field>, i: int)
    requires
        0 <= i < fields.len(),
        lookalike_of_special(fields[i].name),
    ensures
        has_special_lookalike(fields),
{
    let s = choose|s: Seq<u8>| is_special_name(s) && #[trigger] eq_folded(fields[i].name, s) && !eq_ignore_case(
        fields[i].name,
        s,
    );
    assert(is_special_name(s) && eq_folded(fields[i].name, s) && !eq_ignore_case(fields[i].name, s));
}

/// The name in span `s` folds to the special name `lit` without being it.
fn lookalike_of(buf: &[u8], s: &Span, lit: &[u8]) -> (r: bool)
    requires
        s.wf(buf@.len()),
        is_special_name(lit@),
    ensures
        r ==> lookalike_of_special(s.view(buf@)),
        !r ==> !(eq_folded(s.view(buf@), lit@) && !eq_ignore_case(s.view(buf@), lit@)),
{
    let r = eq_folded_exec(buf, s, lit) && !eq_ignore_case_exec(buf, s, lit);
    proof {
        if r {
            assert(eq_folded(s.view(buf@), lit@));
        }
    }
    r
}

/// The name in span `s` is `lookalike_of_special`.
pub fn special_lookalike_span(buf: &[u8], s: &Span) -> (r: bool)
    requires
        s.wf(buf@.len()),
    ensures
        r == lookalike_of_special(s.view(buf@)),
{
    let ghost v = s.view(buf@);
    let l1 = lit_host();
    let l2 = lit_connection();
    let l3 = lit_keep_alive();
    let l4 = lit_proxy_connection();
    let l5 = lit_te();
    let l6 = lit_transfer_encoding();
    let l7 = lit_upgrade();
    let l8 = lit_proxy_authenticate();
    let l9 = lit_proxy_authorization();
    let l10 = lit_trailer();
    let l11 = lit_expect();
    let l12 = lit_max_forwards();
    let l13 = lit_via();
    let l14 = lit_content_length();
    let r = lookalike_of(buf, s, l1.as_slice()) || lookalike_of(buf, s, l2.as_slice()) || lookalike_of(
        buf,
        s,
        l3.as_slice(),
    ) || lookalike_of(buf, s, l4.as_slice()) || lookalike_of(buf, s, l5.as_slice()) || lookalike_of(
        buf,
        s,
        l6.as_slice(),
    ) || lookalike_of(buf, s, l7.as_slice()) || lookalike_of(buf, s, l8.as_slice()) || lookalike_of(
        buf,
        s,
        l9.as_slice(),
    ) || lookalike_of(buf, s, l10.as_slice()) || lookalike_of(buf, s, l11.as_slice()) || lookalike_of(
        buf,
        s,
        l12.as_slice(),
    ) || lookalike_of(buf, s, l13.as_slice()) || lookalike_of(buf, s, l14.as_slice());
    proof {
        if !r {
            assert forall|t: Seq<u8>| is_special_name(t) implies !(#[trigger] eq_folded(v, t) && !eq_ignore_case(
                v,
                t,
            )) by {}
        }
    }
    r
}

/// `has_special_lookalike` of the head's fields (D-067).
pub fn has_special_lookalike_exec(head: &HeadSpans, buf: &[u8]) -> (r: bool)
    requires
        head.wf(buf@.len()),
    ensures
        r == has_special_lookalike(head.view(buf@).fields),
{
    let ghost fields = head.view(buf@).fields;
    let mut i: usize = 0;
    while i < head.fields.len()
        invariant
            head.wf(buf@.len()),
            fields == head.view(buf@).fields,
            fields.len() == head.fields@.len(),
            i <= head.fields@.len(),
            forall|j: int| 0 <= j < i ==> !lookalike_of_special(#[trigger] fields[j].name),
        decreases head.fields@.len() - i,
    {
        let f = &head.fields[i];
        assert(fields[i as int] == f.view(buf@));
        assert(head.fields@[i as int].wf(buf@.len()));
        if special_lookalike_span(buf, &f.name) {
            proof {
                lemma_special_lookalike_at(fields, i as int);
            }
            return true;
        }
        i += 1;
    }
    proof {
        if has_special_lookalike(fields) {
            let (j, t) = choose|j: int, t: Seq<u8>|
                0 <= j < fields.len() && is_special_name(t) && #[trigger] eq_folded(fields[j].name, t)
                    && !eq_ignore_case(fields[j].name, t);
            assert(lookalike_of_special(fields[j].name));
        }
    }
    false
}

/// Appends the canonical spelling of the kept fields (`kept_fields(fields, fields)`).
pub fn emit_kept(head: &HeadSpans, buf: &[u8], out: &mut Vec<u8>)
    requires
        head.wf(buf@.len()),
    ensures
        final(out)@ == old(out)@ + serialize_fields(kept_fields(head.view(buf@).fields, head.view(buf@).fields)),
{
    let ghost all = head.view(buf@).fields;
    let ghost out0 = out@;
    let mut i: usize = 0;
    proof {
        assert(all.take(0) =~= Seq::<Field>::empty());
        assert(out@ =~= out0 + serialize_fields(kept_fields(all.take(0), all)));
    }
    while i < head.fields.len()
        invariant
            head.wf(buf@.len()),
            all == head.view(buf@).fields,
            all.len() == head.fields@.len(),
            i <= head.fields@.len(),
            out@ == out0 + serialize_fields(kept_fields(all.take(i as int), all)),
        decreases head.fields@.len() - i,
    {
        let f = &head.fields[i];
        let ghost fv = all[i as int];
        proof {
            assert(fv == f.view(buf@));
            assert(all.take(i + 1) =~= all.take(i as int).push(fv));
            lemma_kept_push(all.take(i as int), fv, all);
            lemma_conn_queries(all, fv.name);
        }
        let name = slice_subrange(buf, f.name.start, f.name.end);
        let dropped = is_hop_by_hop_span(buf, &f.name) || is_cl_name(buf, &f.name) || conn_query(
            head,
            buf,
            false,
            name,
        );
        assert(dropped == dropped_field(fv, all));
        if !dropped {
            let ghost before = out@;
            push_span(buf, &f.name, out);
            out.push(0x3A);
            out.push(0x20);
            push_span(buf, &f.value, out);
            out.push(0x0D);
            out.push(0x0A);
            proof {
                assert(out@ =~= before + serialize_field(fv));
                lemma_serialize_fields_push(kept_fields(all.take(i as int), all), fv);
            }
        }
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
    }
}

pub proof fn lemma_sf_single(f: Field)
    ensures
        serialize_fields(seq![f]) == serialize_field(f),
{
    lemma_serialize_fields_push(Seq::<Field>::empty(), f);
    assert(Seq::<Field>::empty().push(f) =~= seq![f]);
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(Seq::<u8>::empty() + serialize_field(f) =~= serialize_field(f));
}

/// Appends the canonical spelling of `framing_fields(f)`.
pub fn emit_framing_field(framing: FramingExec, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + serialize_fields(framing_fields(framing.view())),
{
    match framing {
        FramingExec::ContentLength(n) => {
            let ghost f = Field { name: name_content_length(), value: decimal_digits(n as nat) };
            let ghost out0 = out@;
            let l = lit_content_length();
            push_lit(l.as_slice(), out);
            out.push(0x3A);
            out.push(0x20);
            emit_decimal(n, out);
            out.push(0x0D);
            out.push(0x0A);
            proof {
                lemma_sf_single(f);
                assert(framing_fields(framing.view()) == seq![f]);
                assert(out@ =~= out0 + serialize_field(f));
            }
        },
        FramingExec::Chunked => {
            let ghost f = Field { name: name_transfer_encoding(), value: coding_chunked() };
            let ghost out0 = out@;
            let l = lit_transfer_encoding();
            push_lit(l.as_slice(), out);
            out.push(0x3A);
            out.push(0x20);
            let c: [u8; 7] = [b'c', b'h', b'u', b'n', b'k', b'e', b'd'];
            assert(c@ =~= coding_chunked());
            push_lit(c.as_slice(), out);
            out.push(0x0D);
            out.push(0x0A);
            proof {
                lemma_sf_single(f);
                assert(framing_fields(framing.view()) == seq![f]);
                assert(out@ =~= out0 + serialize_field(f));
            }
        },
        _ => {
            assert(framing_fields(framing.view()) =~= Seq::<Field>::empty());
            assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
            assert(out@ =~= old(out)@ + serialize_fields(framing_fields(framing.view())));
        },
    }
}

/// Appends the canonical spelling of the Via field line.
pub fn emit_via(cfg: &ProxyConfig, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + serialize_fields(seq![via_field(cfg.view())]),
{
    let ghost f = via_field(cfg.view());
    let ghost out0 = out@;
    let l = lit_via();
    push_lit(l.as_slice(), out);
    out.push(0x3A);
    out.push(0x20);
    out.push(0x31);
    out.push(0x2E);
    out.push(0x31);
    out.push(0x20);
    push_lit(cfg.via_pseudonym.as_slice(), out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        lemma_sf_single(f);
        assert(out@ =~= out0 + serialize_field(f));
    }
}

/// The forwarded head, as built by the exec code (equal to `transform_request_head` of an
/// acceptable head).
pub open spec fn built_head(h: RequestHead, c: ProxyConfigView, f: Framing) -> RequestHead {
    RequestHead {
        method: h.method,
        target: origin_target(h.target),
        fields: kept_fields(h.fields, h.fields) + framing_fields(f) + seq![via_field(c)],
    }
}

/// Appends the request-line of the forwarded head and its CRLF.
pub fn emit_request_line(head: &HeadSpans, buf: &[u8], origin: bool, pq: Span, out: &mut Vec<u8>)
    requires
        head.wf(buf@.len()),
        origin == is_origin_form(head.view(buf@).target),
        !origin ==> pq.wf(buf@.len()) && pq.view(buf@) == abs_path_query(head.view(buf@).target),
    ensures
        final(out)@ == old(out)@ + head.view(buf@).method + seq![SP] + origin_target(head.view(buf@).target)
            + seq![SP] + http_version_1_1() + crlf(),
{
    hide(is_path_query);
    let ghost h = head.view(buf@);
    let ghost out0 = out@;
    push_span(buf, &head.method, out);
    out.push(0x20);
    if origin {
        push_span(buf, &head.target, out);
    } else if pq.end - pq.start >= 1 && buf[pq.start] == 0x2F {
        assert(pq.view(buf@)[0] == buf@[pq.start as int]);
        push_span(buf, &pq, out);
    } else {
        proof {
            if pq.view(buf@).len() >= 1 {
                assert(pq.view(buf@)[0] == buf@[pq.start as int]);
            }
        }
        out.push(0x2F);
        let ghost mid = out@;
        push_span(buf, &pq, out);
        assert(out@ =~= mid + pq.view(buf@));
    }
    proof {
        assert(out@ =~= out0 + h.method + seq![SP] + origin_target(h.target));
    }
    let ghost mid2 = out@;
    out.push(0x20);
    out.push(0x48);
    out.push(0x54);
    out.push(0x54);
    out.push(0x50);
    out.push(0x2F);
    out.push(0x31);
    out.push(0x2E);
    out.push(0x31);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        lemma_version_literal();
        assert(out@ =~= mid2 + seq![SP] + http_version_1_1() + crlf());
        assert(out@ =~= out0 + h.method + seq![SP] + origin_target(h.target) + seq![SP] + http_version_1_1()
            + crlf());
    }
}

/// Appends the canonical spelling of the forwarded head.
pub fn emit_transformed(
    head: &HeadSpans,
    buf: &[u8],
    cfg: &ProxyConfig,
    framing: FramingExec,
    origin: bool,
    pq: Span,
    out: &mut Vec<u8>,
)
    requires
        head.wf(buf@.len()),
        origin == is_origin_form(head.view(buf@).target),
        !origin ==> pq.wf(buf@.len()) && pq.view(buf@) == abs_path_query(head.view(buf@).target),
    ensures
        final(out)@ == old(out)@ + serialize_request_head(built_head(head.view(buf@), cfg.view(), framing.view())),
{
    let ghost h = head.view(buf@);
    let ghost c = cfg.view();
    let ghost h2 = built_head(h, c, framing.view());
    let ghost out0 = out@;
    emit_request_line(head, buf, origin, pq, out);
    let ghost rl = h.method + seq![SP] + origin_target(h.target) + seq![SP] + http_version_1_1() + crlf();
    let ghost k = kept_fields(h.fields, h.fields);
    let ghost fr = framing_fields(framing.view());
    let ghost via = seq![via_field(c)];
    emit_kept(head, buf, out);
    emit_framing_field(framing, out);
    emit_via(cfg, out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(h2.fields == k + fr + via);
        lemma_sf_append(k + fr, via);
        lemma_sf_append(k, fr);
        assert(out@ =~= out0 + serialize_request_head(h2));
    }
}

/// The exec head transformation.
pub struct ProxyTransform;

impl HeadTransform for ProxyTransform {
    fn transform_head_exec(head: &HeadSpans, buf: &[u8], cfg: &ProxyConfig, out: &mut Vec<u8>) -> (r: Option<
        HeadVerdict,
    >) {
        let ghost h = head.view(buf@);
        let ghost c = cfg.view();
        let framing = RequestFraming::request_framing_exec(head, buf, &cfg.body_limits);
        if let FramingExec::Invalid = framing {
            return None;
        }
        // D-066 as amended by D-104: HEAD carries no content; GET/HEAD/DELETE never chunked.
        let lhead = lit_head();
        if eq_ignore_case_exec(buf, &head.method, lhead.as_slice()) && !framing_is_empty_exec(framing) {
            return None;
        }
        if is_bodiless_span(buf, &head.method) && framing_is_chunked_exec(framing) {
            return None;
        }
        // D-095: "head", "Get", ... are refused (RFC 9110 §9.1: the method is case-sensitive).
        if is_bodiless_case_variant_span(buf, &head.method) {
            return None;
        }
        let lconnect = lit_connect();
        let ltrace = lit_trace();
        if eq_ignore_case_exec(buf, &head.method, lconnect.as_slice()) || eq_ignore_case_exec(
            buf,
            &head.method,
            ltrace.as_slice(),
        ) {
            return None;
        }
        let lhost = lit_host();
        let (hn, hidx) = count_named(head, buf, lhost.as_slice());
        if hn != 1 {
            return None;
        }
        let hostv = head.fields[hidx].value;
        assert(head.fields@[hidx as int].wf(buf@.len()));
        if !is_authority_span(buf, &hostv) {
            return None;
        }
        let lopt = lit_options();
        let is_options = eq_ignore_case_exec(buf, &head.method, lopt.as_slice());
        let t = head.target;
        let ghost tv = h.target;
        let origin = t.end - t.start >= 1 && buf[t.start] == 0x2F && is_path_query_span(buf, &t);
        proof {
            if t.end - t.start >= 1 {
                assert(tv[0] == buf@[t.start as int]);
            }
            assert(origin == is_origin_form(tv));
        }
        let mut pq = t;
        if !origin {
            match absolute_parts(buf, &t) {
                None => {
                    return None;
                },
                Some(parts) => {
                    let (a, q) = parts;
                    if !eq_ic_spans(buf, &a, &hostv) {
                        return None;
                    }
                    let slash = q.end - q.start >= 1 && buf[q.start] == 0x2F;
                    proof {
                        if q.end - q.start >= 1 {
                            assert(q.view(buf@)[0] == buf@[q.start as int]);
                        }
                    }
                    if is_options && !slash {
                        return None;
                    }
                    pq = q;
                },
            }
        }
        let empty: [u8; 0] = [];
        let bad = conn_query(head, buf, true, empty.as_slice());
        proof {
            lemma_conn_queries(h.fields, empty@);
        }
        if bad {
            return None;
        }
        let lexp = lit_expect();
        let (en, _ex) = count_named(head, buf, lexp.as_slice());
        // D-105: no Expect, or exactly one "100-continue" (any case) on a request with content.
        if expect_bad_exec(head, buf) {
            return None;
        }
        if en != 0 && framing_is_empty_exec(framing) {
            return None;
        }
        if is_options {
            let lmf = lit_max_forwards();
            let (mn, _y) = count_named(head, buf, lmf.as_slice());
            if mn != 0 {
                return None;
            }
        }
        if has_special_lookalike_exec(head, buf) {
            return None;
        }
        proof {
            assert(request_acceptable(h, c));
        }
        let lclose = lit_close();
        let close = conn_query(head, buf, false, lclose.as_slice());
        proof {
            lemma_conn_queries(h.fields, n_close());
        }
        proof {
            assert(transform_request_head(h, c) == Some(built_head(h, c, framing.view())));
        }
        emit_transformed(head, buf, cfg, framing, origin, pq, out);
        Some(HeadVerdict { framing, close })
    }
}

} // verus!
