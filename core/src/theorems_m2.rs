//! Proofs of the M2 theorem statements of `spec/theorems_m2.rs`.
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
use crate::spec::theorems_m2::*;
#[allow(unused_imports)]
use crate::proofs::framing::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::numbers::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;

verus! {

// ====================================================================== framing

/// `no_framing_field` in terms of the two names.
proof fn lemma_no_framing_field(fields: Seq<Field>)
    ensures
        no_framing_field(fields) <==> none_named(fields, name_transfer_encoding()) && none_named(
            fields,
            name_content_length(),
        ),
{
    let te = name_transfer_encoding();
    let cl = name_content_length();
    if no_framing_field(fields) {
        assert forall|j: int| 0 <= j < fields.len() implies !named(#[trigger] fields[j], te) by {
            assert(!is_te_field(fields[j]));
        }
        assert forall|j: int| 0 <= j < fields.len() implies !named(#[trigger] fields[j], cl) by {
            assert(!is_cl_field(fields[j]));
        }
    }
    if none_named(fields, te) && none_named(fields, cl) {
        assert forall|j: int| 0 <= j < fields.len() implies !is_te_field(#[trigger] fields[j]) && !is_cl_field(
            fields[j],
        ) by {
            assert(!named(fields[j], te));
            assert(!named(fields[j], cl));
        }
    }
}

/// `only_framing_field_at` with a Transfer-Encoding at `i`, in terms of the two names.
proof fn lemma_only_te_at(fields: Seq<Field>, i: int)
    requires
        0 <= i < fields.len(),
        is_te_field(fields[i]),
    ensures
        only_framing_field_at(fields, i) <==> only_named_at(fields, name_transfer_encoding(), i) && none_named(
            fields,
            name_content_length(),
        ),
{
    let te = name_transfer_encoding();
    let cl = name_content_length();
    lemma_te_cl_disjoint(fields[i]);
    if only_framing_field_at(fields, i) {
        assert forall|j: int| 0 <= j < fields.len() && j != i implies !named(#[trigger] fields[j], te) by {
            assert(!is_te_field(fields[j]));
        }
        assert forall|j: int| 0 <= j < fields.len() implies !named(#[trigger] fields[j], cl) by {
            if j != i {
                assert(!is_cl_field(fields[j]));
            }
        }
    }
    if only_named_at(fields, te, i) && none_named(fields, cl) {
        assert forall|j: int| 0 <= j < fields.len() && j != i implies !is_te_field(#[trigger] fields[j])
            && !is_cl_field(fields[j]) by {
            assert(!named(fields[j], te));
            assert(!named(fields[j], cl));
        }
    }
}

/// `only_framing_field_at` with a Content-Length at `i`, in terms of the two names.
proof fn lemma_only_cl_at(fields: Seq<Field>, i: int)
    requires
        0 <= i < fields.len(),
        is_cl_field(fields[i]),
    ensures
        only_framing_field_at(fields, i) <==> only_named_at(fields, name_content_length(), i) && none_named(
            fields,
            name_transfer_encoding(),
        ),
{
    let te = name_transfer_encoding();
    let cl = name_content_length();
    lemma_te_cl_disjoint(fields[i]);
    if only_framing_field_at(fields, i) {
        assert forall|j: int| 0 <= j < fields.len() && j != i implies !named(#[trigger] fields[j], cl) by {
            assert(!is_cl_field(fields[j]));
        }
        assert forall|j: int| 0 <= j < fields.len() implies !named(#[trigger] fields[j], te) by {
            if j != i {
                assert(!is_te_field(fields[j]));
            }
        }
    }
    if only_named_at(fields, cl, i) && none_named(fields, te) {
        assert forall|j: int| 0 <= j < fields.len() && j != i implies !is_te_field(#[trigger] fields[j])
            && !is_cl_field(fields[j]) by {
            assert(!named(fields[j], te));
            assert(!named(fields[j], cl));
        }
    }
}

pub proof fn prove_thm_framing_no_body_iff()
    ensures
        thm_framing_no_body_iff(),
{
    assert forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) is NoBody <==> no_framing_field(head.fields)
            && !has_framing_lookalike(head.fields) by {
        lemma_fv_none(head.fields, name_transfer_encoding());
        lemma_fv_none(head.fields, name_content_length());
        lemma_no_framing_field(head.fields);
    }
}

proof fn lemma_framing_chunked_iff(head: RequestHead, limits: BodyLimits)
    requires
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) is Chunked <==> framed_by_chunked(head.fields),
{
    let fields = head.fields;
    let te = name_transfer_encoding();
    let cl = name_content_length();
    let tev = field_values(fields, te);
    let clv = field_values(fields, cl);
    lemma_fv_none(fields, cl);
    if request_framing(head, limits) is Chunked {
        assert(tev.len() == 1 && clv.len() == 0 && eq_ignore_case(tev[0], coding_chunked()));
        let i = lemma_fv_one(fields, te);
        assert(is_te_field(fields[i]));
        lemma_only_te_at(fields, i);
        assert(only_framing_field_at(fields, i));
    }
    if framed_by_chunked(fields) {
        let i = choose|i: int|
            #[trigger] only_framing_field_at(fields, i) && is_te_field(fields[i]) && eq_ignore_case(
                fields[i].value,
                coding_chunked(),
            );
        lemma_only_te_at(fields, i);
        lemma_fv_single(fields, te, i);
    }
}

pub proof fn prove_thm_framing_chunked_iff()
    ensures
        thm_framing_chunked_iff(),
{
    assert forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) is Chunked <==> framed_by_chunked(head.fields)
            && !has_framing_lookalike(head.fields) by {
        if !has_framing_lookalike(head.fields) {
            lemma_framing_chunked_iff(head, limits);
        }
    }
}

proof fn lemma_framing_content_length_iff(head: RequestHead, limits: BodyLimits, n: nat)
    requires
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) == Framing::ContentLength(n) <==> framed_by_content_length(
            head.fields,
            n,
            limits,
        ),
{
    let fields = head.fields;
    let te = name_transfer_encoding();
    let cl = name_content_length();
    let tev = field_values(fields, te);
    let clv = field_values(fields, cl);
    lemma_fv_none(fields, te);
    if request_framing(head, limits) == Framing::ContentLength(n) {
        assert(tev.len() == 0 && clv.len() == 1 && is_content_length_value(clv[0]) && decimal_value(clv[0]) == n);
        let i = lemma_fv_one(fields, cl);
        assert(is_cl_field(fields[i]));
        lemma_only_cl_at(fields, i);
        assert(only_framing_field_at(fields, i));
    }
    if framed_by_content_length(fields, n, limits) {
        let i = choose|i: int|
            #[trigger] only_framing_field_at(fields, i) && is_cl_field(fields[i]) && is_content_length_value(
                fields[i].value,
            ) && decimal_value(fields[i].value) == n && n <= limits.max_content_length;
        lemma_only_cl_at(fields, i);
        lemma_fv_single(fields, cl, i);
    }
}

pub proof fn prove_thm_framing_content_length_iff()
    ensures
        thm_framing_content_length_iff(),
{
    assert forall|head: RequestHead, limits: BodyLimits|
        (#[trigger] request_framing(head, limits)) matches Framing::ContentLength(n) ==> framed_by_content_length(
            head.fields,
            n,
            limits,
        ) && !has_framing_lookalike(head.fields) by {
        if let Framing::ContentLength(n) = request_framing(head, limits) {
            lemma_framing_content_length_iff(head, limits, n);
        }
    }
    assert forall|head: RequestHead, limits: BodyLimits, n: nat|
        #[trigger] framed_by_content_length(head.fields, n, limits) && !has_framing_lookalike(head.fields)
            implies request_framing(head, limits) == Framing::ContentLength(n) by {
        lemma_framing_content_length_iff(head, limits, n);
    }
}

pub proof fn prove_thm_framing_te_and_cl_invalid()
    ensures
        thm_framing_te_and_cl_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < head.fields.len() && 0 <= j < head.fields.len() && is_te_field(#[trigger] head.fields[i])
            && is_cl_field(#[trigger] head.fields[j]) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_fv_some(head.fields, name_transfer_encoding(), i);
        lemma_fv_some(head.fields, name_content_length(), j);
    }
}

pub proof fn prove_thm_framing_te_not_chunked_invalid()
    ensures
        thm_framing_te_not_chunked_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && !eq_ignore_case(
            head.fields[i].value,
            coding_chunked(),
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        let te = name_transfer_encoding();
        lemma_fv_some(head.fields, te, i);
        if field_values(head.fields, te).len() == 1 {
            lemma_fv_one_is(head.fields, te, i);
        }
    }
}

pub proof fn prove_thm_framing_duplicate_te_invalid()
    ensures
        thm_framing_duplicate_te_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && is_te_field(
            #[trigger] head.fields[j],
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_fv_two(head.fields, name_transfer_encoding(), i, j);
    }
}

pub proof fn prove_thm_framing_duplicate_cl_invalid()
    ensures
        thm_framing_duplicate_cl_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && is_cl_field(
            #[trigger] head.fields[j],
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_fv_two(head.fields, name_content_length(), i, j);
    }
}

pub proof fn prove_thm_framing_bad_cl_invalid()
    ensures
        thm_framing_bad_cl_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && !(is_content_length_value(
            head.fields[i].value,
        ) && decimal_value(head.fields[i].value) <= limits.max_content_length) implies (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid by {
        let cl = name_content_length();
        lemma_fv_some(head.fields, cl, i);
        if field_values(head.fields, cl).len() == 1 {
            lemma_fv_one_is(head.fields, cl, i);
        }
    }
}

pub proof fn prove_thm_framing_lookalike_invalid()
    ensures
        thm_framing_lookalike_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_framing_lookalike(#[trigger] head.fields[i]) implies (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid by {
        assert(has_framing_lookalike(head.fields));
    }
}

// ====================================================================== chunked coding

/// A prefix agrees with the whole on every position.
pub proof fn lemma_prefix_comparable(a: Seq<u8>, b: Seq<u8>)
    requires
        a.is_prefix_of(b),
    ensures
        a.len() <= b.len(),
        comparable(a, b),
{
    assert forall|k: int| 0 <= k < a.len() && k < b.len() implies a[k] == b[k] by {
        assert(b.subrange(0, a.len() as int)[k] == b[k]);
    }
}

/// Chunked bodies: one reading, and prefix-free.
pub proof fn lemma_chunked_unique(
    b1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    b2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
    limits: BodyLimits,
)
    requires
        wire_chunked_body(b1, d1, t1, limits),
        wire_chunked_body(b2, d2, t2, limits),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        d1 == d2,
        t1 == t2,
{
    lemma_prefix_comparable(b1, b2);
    lemma_body_is_rest(b1, d1, t1, limits);
    lemma_body_is_rest(b2, d2, t2, limits);
    lemma_rest_unique(b1, d1, t1, limits, 0, b2, d2, t2, limits, 0);
}

pub proof fn prove_thm_chunked_unambiguous()
    ensures
        thm_chunked_unambiguous(),
{
    assert forall|b: Seq<u8>, d1: Seq<u8>, t1: Seq<Field>, d2: Seq<u8>, t2: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b, d1, t1, limits) && #[trigger] wire_chunked_body(
            b,
            d2,
            t2,
            limits,
        ) implies d1 == d2 && t1 == t2 by {
        assert(b.subrange(0, b.len() as int) =~= b);
        assert(b.is_prefix_of(b));
        lemma_chunked_unique(b, d1, t1, b, d2, t2, limits);
    }
}

pub proof fn prove_thm_chunked_prefix_free()
    ensures
        thm_chunked_prefix_free(),
{
    assert forall|
        b1: Seq<u8>,
        d1: Seq<u8>,
        t1: Seq<Field>,
        b2: Seq<u8>,
        d2: Seq<u8>,
        t2: Seq<Field>,
        limits: BodyLimits,
    |
        #[trigger] wire_chunked_body(b1, d1, t1, limits) && #[trigger] wire_chunked_body(b2, d2, t2, limits)
            && b1.is_prefix_of(b2) implies b1 == b2 by {
        lemma_chunked_unique(b1, d1, t1, b2, d2, t2, limits);
    }
}

/// The step-by-step reading behind `thm_chunked_structure` and `thm_chunk_size_line_strict`.
proof fn lemma_structure(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
    ensures
        starts_with_chunk(s, limits.max_content_length as nat) || (is_chunked_end(s, t) && d == concat(chunks)),
        starts_with_size_line(s, limits.max_content_length as nat),
{
    let b = p + s;
    let max = limits.max_content_length as nat;
    lemma_body_is_rest(b, d, t, limits);
    lemma_chunks_then_rest(p, chunks, b, d, t, limits, 0);
    let cl = concat(chunks).len() as int;
    let d2 = d.subrange(cl, d.len() as int);
    assert(b.subrange(p.len() as int, b.len() as int) =~= s);
    lemma_rest_first(s, d2, t, limits, cl as nat);
    assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
    lemma_hex_take_step(s, 0);
    lemma_hex_empty(s.subrange(0, 0));
    if s[0] == 0x30 {
        lemma_rest_zero(s, d2, t, limits, cl as nat);
        assert(d =~= concat(chunks));
        let tail = s.subrange(3, s.len() as int);
        let tb = tail.subrange(0, tail.len() - 2);
        assert(last_chunk().len() == 3 && last_chunk()[0] == 0x30 && last_chunk()[1] == CR && last_chunk()[2] == LF);
        assert(s =~= last_chunk() + tb + crlf());
        assert(wire_field_lines(tb, t));
        assert(is_chunked_end(s, t));
        let k = 1int;
        assert(s.subrange(0, k)[0] == s[0]);
        assert(all_hexdig(s.subrange(0, k)));
        assert(s.subrange(k, k + 2) =~= crlf());
        assert(hex_value(s.subrange(0, k)) == 0);
        assert(starts_with_size_line(s, max));
    } else {
        let (q, n) = lemma_rest_chunk(s, d2, t, limits, cl as nat);
        lemma_chunk_build(s, q, n);
        lemma_chunk_cat_def(s.subrange(0, q), chunk_data(s, q, n), chunk_rest(s, q, n));
        lemma_chunk_hexdigs(s, q, n);
        let size = s.subrange(0, q);
        let data = chunk_data(s, q, n);
        let rest = chunk_rest(s, q, n);
        assert(s == size + crlf() + data + crlf() + rest);
        assert(n <= max);
        assert(starts_with_chunk(s, max));
        lemma_hex_len_bound(size);
        assert(s.subrange(q, q + 2) =~= crlf());
        assert(all_hexdig(s.subrange(0, q)));
        assert(starts_with_size_line(s, max));
    }
}

pub proof fn prove_thm_chunked_structure()
    ensures
        thm_chunked_structure(),
{
    assert forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(p + s, d, t, limits) implies starts_with_chunk(
        s,
        limits.max_content_length as nat,
    ) || (is_chunked_end(s, t) && d == concat(chunks)) by {
        lemma_structure(p, chunks, s, d, t, limits);
    }
}

pub proof fn prove_thm_chunk_size_line_strict()
    ensures
        thm_chunk_size_line_strict(),
{
    assert forall|p: Seq<u8>, chunks: Seq<Seq<u8>>, s: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunks(p, chunks) && #[trigger] wire_chunked_body(
            p + s,
            d,
            t,
            limits,
        ) implies starts_with_size_line(s, limits.max_content_length as nat) by {
        lemma_structure(p, chunks, s, d, t, limits);
    }
}

proof fn lemma_trailers_valid(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunked_body(b, d, t, limits),
    ensures
        all_valid_fields(t),
        t.len() <= limits.max_trailer_fields,
        exists|tb: Seq<u8>|
            #[trigger] wire_field_lines(tb, t) && tb.len() + 2 <= limits.max_trailer_len && tb.len() + 2 <= b.len()
                && b.subrange(b.len() - tb.len() - 2, b.len() as int) == tb + crlf(),
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && d.len() <= limits.max_content_length && tb.len() + 2
            <= limits.max_trailer_len && t.len() <= limits.max_trailer_fields;
    lemma_field_lines_valid(tb, t);
    assert forall|i: int| 0 <= i < t.len() implies valid_field(#[trigger] t[i]) by {}
    let k = cb.len() + 3;
    assert(b.len() == k + tb.len() + 2);
    assert(b.subrange(b.len() - tb.len() - 2, b.len() as int) =~= tb + crlf()) by {
        assert forall|j: int| 0 <= j < tb.len() + 2 implies #[trigger] b.subrange(
            b.len() - tb.len() - 2,
            b.len() as int,
        )[j] == (tb + crlf())[j] by {
            assert(b[k + j] == (tb + crlf())[j]);
        }
    }
}

pub proof fn prove_thm_trailers_valid()
    ensures
        thm_trailers_valid(),
{
    assert forall|b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        #[trigger] wire_chunked_body(b, d, t, limits) implies all_valid_fields(t) && t.len()
            <= limits.max_trailer_fields && exists|tb: Seq<u8>|
            #[trigger] wire_field_lines(tb, t) && tb.len() + 2 <= limits.max_trailer_len && tb.len() + 2 <= b.len()
                && b.subrange(b.len() - tb.len() - 2, b.len() as int) == tb + crlf() by {
        lemma_trailers_valid(b, d, t, limits);
    }
}

// ====================================================================== whole request

/// Bodies of one framing: one reading, and prefix-free.
pub proof fn lemma_wire_body_unique(
    framing: Framing,
    limits: BodyLimits,
    b1: Seq<u8>,
    d1: Seq<u8>,
    t1: Seq<Field>,
    b2: Seq<u8>,
    d2: Seq<u8>,
    t2: Seq<Field>,
)
    requires
        wire_body(framing, limits, b1, d1, t1),
        wire_body(framing, limits, b2, d2, t2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        d1 == d2,
        t1 == t2,
{
    match framing {
        Framing::NoBody => {
            assert(b1 =~= b2);
            assert(d1 =~= d2);
            assert(t1 =~= t2);
        },
        Framing::ContentLength(n) => {
            assert(b1 =~= b2);
            assert(t1 =~= t2);
        },
        Framing::Chunked => {
            lemma_chunked_unique(b1, d1, t1, b2, d2, t2, limits);
        },
        Framing::Invalid => {},
    }
}

proof fn lemma_request_boundary(
    b1: Seq<u8>,
    r1: Request,
    b2: Seq<u8>,
    r2: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        wire_request(b1, r1, head_limits, limits),
        wire_request(b2, r2, head_limits, limits),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
        r1 == r2,
{
    let (hb1, bb1) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b1 == hb + bb && #[trigger] accepts(hb, r1.head, head_limits) && #[trigger] wire_body(
            request_framing(r1.head, limits),
            limits,
            bb,
            r1.body,
            r1.trailers,
        );
    let (hb2, bb2) = choose|hb: Seq<u8>, bb: Seq<u8>|
        b2 == hb + bb && #[trigger] accepts(hb, r2.head, head_limits) && #[trigger] wire_body(
            request_framing(r2.head, limits),
            limits,
            bb,
            r2.body,
            r2.trailers,
        );
    // Both heads are prefixes of b2, so one is a prefix of the other; heads are prefix-free.
    assert forall|k: int| 0 <= k < b1.len() implies b1[k] == b2[k] by {
        assert(b2.subrange(0, b1.len() as int)[k] == b2[k]);
    }
    crate::theorems::prove_thm_prefix_free();
    if hb1.len() <= hb2.len() {
        assert(hb1 =~= hb2.subrange(0, hb1.len() as int)) by {
            assert forall|k: int| 0 <= k < hb1.len() implies hb1[k] == hb2[k] by {
                assert(hb1[k] == b1[k]);
                assert(hb2[k] == b2[k]);
            }
        }
        assert(hb1.is_prefix_of(hb2));
        assert(wire_request_head(hb1, r1.head) && wire_request_head(hb2, r2.head));
    } else {
        assert(hb2 =~= hb1.subrange(0, hb2.len() as int)) by {
            assert forall|k: int| 0 <= k < hb2.len() implies hb2[k] == hb1[k] by {
                assert(hb1[k] == b1[k]);
                assert(hb2[k] == b2[k]);
            }
        }
        assert(hb2.is_prefix_of(hb1));
        assert(wire_request_head(hb2, r2.head) && wire_request_head(hb1, r1.head));
    }
    assert(hb1 == hb2);
    lemma_head_unique(hb1, r1.head, r2.head);
    // Same head, hence the same framing; the bodies are prefix-free and unambiguous.
    let h = hb1.len() as int;
    assert(bb1 =~= bb2.subrange(0, bb1.len() as int)) by {
        assert forall|k: int| 0 <= k < bb1.len() implies bb1[k] == bb2[k] by {
            assert(bb1[k] == b1[h + k]);
            assert(bb2[k] == b2[h + k]);
        }
    }
    assert(bb1.is_prefix_of(bb2));
    lemma_wire_body_unique(
        request_framing(r1.head, limits),
        limits,
        bb1,
        r1.body,
        r1.trailers,
        bb2,
        r2.body,
        r2.trailers,
    );
}

pub proof fn prove_thm_request_boundary()
    ensures
        thm_request_boundary(),
{
    assert forall|b1: Seq<u8>, r1: Request, b2: Seq<u8>, r2: Request, head_limits: Limits, limits: BodyLimits|
        #[trigger] wire_request(b1, r1, head_limits, limits) && #[trigger] wire_request(b2, r2, head_limits, limits)
            && b1.is_prefix_of(b2) implies b1 == b2 && r1 == r2 by {
        lemma_request_boundary(b1, r1, b2, r2, head_limits, limits);
    }
}

/// Two accepted heads that are both prefixes of one stream are the same octets and the
/// same head.
proof fn lemma_heads_of_one_stream(
    s: Seq<u8>,
    h1: Seq<u8>,
    m1: RequestHead,
    h2: Seq<u8>,
    m2: RequestHead,
    head_limits: Limits,
)
    requires
        accepts(h1, m1, head_limits),
        accepts(h2, m2, head_limits),
        h1.is_prefix_of(s),
        h2.is_prefix_of(s),
    ensures
        h1 == h2,
        m1 == m2,
{
    crate::theorems::prove_thm_prefix_free();
    assert(wire_request_head(h1, m1) && wire_request_head(h2, m2));
    if h1.len() <= h2.len() {
        assert(h1 =~= h2.subrange(0, h1.len() as int)) by {
            assert forall|k: int| 0 <= k < h1.len() implies h1[k] == h2[k] by {
                assert(h1[k] == s[k]);
                assert(h2[k] == s[k]);
            }
        }
        assert(h1.is_prefix_of(h2));
    } else {
        assert(h2 =~= h1.subrange(0, h2.len() as int)) by {
            assert forall|k: int| 0 <= k < h2.len() implies h2[k] == h1[k] by {
                assert(h1[k] == s[k]);
                assert(h2[k] == s[k]);
            }
        }
        assert(h2.is_prefix_of(h1));
    }
    assert(h1 == h2);
    lemma_head_unique(h1, m1, m2);
}

proof fn lemma_first_request_unique(
    s: Seq<u8>,
    n1: int,
    r1: Request,
    n2: int,
    r2: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        0 <= n1 <= s.len(),
        0 <= n2 <= s.len(),
        wire_request(s.subrange(0, n1), r1, head_limits, limits),
        wire_request(s.subrange(0, n2), r2, head_limits, limits),
    ensures
        n1 == n2,
        r1 == r2,
{
    let a = s.subrange(0, n1);
    let c = s.subrange(0, n2);
    if n1 <= n2 {
        assert(a =~= c.subrange(0, n1));
        lemma_request_boundary(a, r1, c, r2, head_limits, limits);
    } else {
        assert(c =~= a.subrange(0, n2));
        lemma_request_boundary(c, r2, a, r1, head_limits, limits);
    }
}

pub proof fn prove_thm_first_request_unique()
    ensures
        thm_first_request_unique(),
{
    assert forall|s: Seq<u8>, n1: int, r1: Request, n2: int, r2: Request, head_limits: Limits, limits: BodyLimits|
        0 <= n1 <= s.len() && 0 <= n2 <= s.len() && #[trigger] wire_request(
            s.subrange(0, n1),
            r1,
            head_limits,
            limits,
        ) && #[trigger] wire_request(s.subrange(0, n2), r2, head_limits, limits) implies n1 == n2 && r1 == r2 by {
        lemma_first_request_unique(s, n1, r1, n2, r2, head_limits, limits);
    }
}

proof fn lemma_a17_request_end(
    hb: Seq<u8>,
    head: RequestHead,
    b: Seq<u8>,
    r: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        accepts(hb, head, head_limits),
        hb.is_prefix_of(b),
        wire_request(b, r, head_limits, limits),
    ensures
        r.head == head,
        request_framing(head, limits) is NoBody ==> b == hb && r.body.len() == 0,
        request_framing(head, limits) matches Framing::ContentLength(n) ==> b.len() == hb.len() + n
            && r.body == b.subrange(hb.len() as int, b.len() as int) && r.trailers.len() == 0,
{
    let (hb1, bb1) = choose|hb1: Seq<u8>, bb1: Seq<u8>|
        b == hb1 + bb1 && #[trigger] accepts(hb1, r.head, head_limits) && #[trigger] wire_body(
            request_framing(r.head, limits),
            limits,
            bb1,
            r.body,
            r.trailers,
        );
    assert(hb1 =~= b.subrange(0, hb1.len() as int));
    lemma_heads_of_one_stream(b, hb1, r.head, hb, head, head_limits);
    let k0 = hb.len() as int;
    assert(bb1 =~= b.subrange(k0, b.len() as int));
    if request_framing(head, limits) is NoBody {
        assert(b =~= hb);
    }
}

pub proof fn prove_thm_a17_request_end()
    ensures
        thm_a17_request_end(),
{
    assert forall|hb: Seq<u8>, head: RequestHead, b: Seq<u8>, r: Request, head_limits: Limits, limits: BodyLimits|
        #[trigger] accepts(hb, head, head_limits) && hb.is_prefix_of(b) && #[trigger] wire_request(
            b,
            r,
            head_limits,
            limits,
        ) implies {
            &&& r.head == head
            &&& request_framing(head, limits) is NoBody ==> b == hb && r.body.len() == 0
            &&& request_framing(head, limits) matches Framing::ContentLength(n) ==> b.len() == hb.len() + n
                && r.body == b.subrange(hb.len() as int, b.len() as int) && r.trailers.len() == 0
        } by {
        lemma_a17_request_end(hb, head, b, r, head_limits, limits);
    }
}

// ====================================================================== canonical serializer

pub proof fn prove_thm_hex_digits_correct()
    ensures
        thm_hex_digits_correct(),
{
    assert forall|n: nat| n >= 1 implies is_chunk_size(#[trigger] hex_digits(n)) && hex_value(hex_digits(n)) == n by {
        lemma_hex_digits(n);
    }
}

/// The non-empty pieces, in order: the chunks that `serialize_chunks` emits.
pub open spec fn nonempty_pieces(pieces: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::<Seq<u8>>::empty()
    } else if pieces[0].len() == 0 {
        nonempty_pieces(pieces.drop_first())
    } else {
        seq![pieces[0]] + nonempty_pieces(pieces.drop_first())
    }
}

/// The canonical chunks of any pieces are strict chunks, one per non-empty piece.
pub proof fn lemma_serialize_chunks(pieces: Seq<Seq<u8>>)
    ensures
        wire_chunks(serialize_chunks(pieces), nonempty_pieces(pieces)),
        concat(nonempty_pieces(pieces)) == concat(pieces),
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        let p0 = pieces[0];
        let rest = pieces.drop_first();
        lemma_serialize_chunks(rest);
        if p0.len() == 0 {
            assert(serialize_chunks(pieces) =~= serialize_chunks(rest));
            assert(concat(pieces) =~= concat(rest));
        } else {
            let size = hex_digits(p0.len());
            lemma_hex_digits(p0.len());
            lemma_chunks_cons(size, p0, serialize_chunks(rest), nonempty_pieces(rest));
            lemma_chunk_cat_def(size, p0, serialize_chunks(rest));
            assert(serialize_chunks(pieces) =~= chunk_cat(size, p0, serialize_chunks(rest)));
        }
    }
}

proof fn lemma_serialize_chunked(pieces: Seq<Seq<u8>>, trailers: Seq<Field>, limits: BodyLimits)
    requires
        concat(pieces).len() <= limits.max_content_length,
        trailers_fit(trailers, limits),
    ensures
        wire_chunked_body(
            serialize_chunks(pieces) + serialize_last_chunk(trailers),
            concat(pieces),
            trailers,
            limits,
        ),
{
    lemma_serialize_chunks(pieces);
    lemma_serialize_fields_wire(trailers);
    let cb = serialize_chunks(pieces);
    let tb = serialize_fields(trailers);
    let b = serialize_chunks(pieces) + serialize_last_chunk(trailers);
    assert(b =~= cb + last_chunk() + tb + crlf());
    assert(wire_chunks(cb, nonempty_pieces(pieces)) && wire_field_lines(tb, trailers));
}

pub proof fn prove_thm_serialize_chunked_correct()
    ensures
        thm_serialize_chunked_correct(),
{
    assert forall|pieces: Seq<Seq<u8>>, trailers: Seq<Field>, limits: BodyLimits|
        concat(pieces).len() <= limits.max_content_length && trailers_fit(
            trailers,
            limits,
        ) implies #[trigger] wire_chunked_body(
        serialize_chunks(pieces) + serialize_last_chunk(trailers),
        concat(pieces),
        trailers,
        limits,
    ) by {
        lemma_serialize_chunked(pieces, trailers, limits);
    }
}

proof fn lemma_serialize_body_roundtrip(
    framing: Framing,
    limits: BodyLimits,
    b: Seq<u8>,
    body: Seq<u8>,
    trailers: Seq<Field>,
    pieces: Seq<Seq<u8>>,
)
    requires
        wire_body(framing, limits, b, body, trailers),
        concat(pieces) == body,
        framing is Chunked ==> trailers_fit(trailers, limits),
    ensures
        wire_body(framing, limits, serialize_body(framing, pieces, trailers), body, trailers),
{
    match framing {
        Framing::NoBody => {},
        Framing::ContentLength(n) => {},
        Framing::Chunked => {
            let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
                b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks)
                    && #[trigger] wire_field_lines(tb, trailers) && body == concat(chunks) && body.len()
                    <= limits.max_content_length;
            lemma_serialize_chunked(pieces, trailers, limits);
        },
        Framing::Invalid => {},
    }
}

pub proof fn prove_thm_serialize_body_roundtrip()
    ensures
        thm_serialize_body_roundtrip(),
{
    assert forall|
        framing: Framing,
        limits: BodyLimits,
        b: Seq<u8>,
        body: Seq<u8>,
        trailers: Seq<Field>,
        pieces: Seq<Seq<u8>>,
    |
        #[trigger] wire_body(framing, limits, b, body, trailers) && #[trigger] concat(pieces) == body && (framing
            is Chunked ==> trailers_fit(trailers, limits)) implies wire_body(framing, limits, serialize_body(framing, pieces, trailers), body, trailers) by {
        lemma_serialize_body_roundtrip(framing, limits, b, body, trailers, pieces);
    }
}

proof fn lemma_serialize_body_correct(
    framing: Framing,
    limits: BodyLimits,
    pieces: Seq<Seq<u8>>,
    trailers: Seq<Field>,
)
    requires
        body_parts_fit(framing, limits, pieces, trailers),
    ensures
        wire_body(framing, limits, serialize_body(framing, pieces, trailers), concat(pieces), trailers),
{
    match framing {
        Framing::NoBody => {},
        Framing::ContentLength(n) => {},
        Framing::Chunked => {
            lemma_serialize_chunked(pieces, trailers, limits);
        },
        Framing::Invalid => {},
    }
}

pub proof fn prove_thm_serialize_body_correct()
    ensures
        thm_serialize_body_correct(),
{
    assert forall|framing: Framing, limits: BodyLimits, pieces: Seq<Seq<u8>>, trailers: Seq<Field>|
        #[trigger] body_parts_fit(framing, limits, pieces, trailers) implies wire_body(
            framing,
            limits,
            serialize_body(framing, pieces, trailers),
            concat(pieces),
            trailers,
        ) by {
        lemma_serialize_body_correct(framing, limits, pieces, trailers);
    }
}

// ====================================================================== decoder contract

proof fn lemma_decode_done_unique(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    o1: StepOutcome,
    o2: StepOutcome,
)
    requires
        decode_step_contract(framing, limits, pre, input, o1),
        decode_step_contract(framing, limits, pre, input, o2),
        o1.status is Done,
    ensures
        !(o2.status is Reject),
        o2.status is Done ==> o1 == o2,
{
    let post1 = advance(pre, input, o1);
    let c1 = o1.consumed as int;
    let t1 = o1.status->Done_trailers;
    assert(wire_body(framing, limits, post1.consumed, post1.data, t1));
    if o2.status is Reject {
        let ext = Seq::<u8>::empty();
        let x = pre.consumed + input + ext;
        let n = pre.consumed.len() + c1;
        assert(x.subrange(0, n) =~= post1.consumed);
        assert(wire_body(framing, limits, x.subrange(0, n), post1.data, t1));
        assert(has_complete_body_prefix(framing, limits, x));
        assert(false);
    }
    if o2.status is Done {
        let post2 = advance(pre, input, o2);
        let c2 = o2.consumed as int;
        let t2 = o2.status->Done_trailers;
        assert(wire_body(framing, limits, post2.consumed, post2.data, t2));
        let pl = pre.consumed.len() as int;
        if c1 <= c2 {
            assert(post1.consumed =~= post2.consumed.subrange(0, pl + c1));
            assert(post1.consumed.is_prefix_of(post2.consumed));
            lemma_wire_body_unique(framing, limits, post1.consumed, post1.data, t1, post2.consumed, post2.data, t2);
        } else {
            assert(post2.consumed =~= post1.consumed.subrange(0, pl + c2));
            assert(post2.consumed.is_prefix_of(post1.consumed));
            lemma_wire_body_unique(framing, limits, post2.consumed, post2.data, t2, post1.consumed, post1.data, t1);
        }
        assert(post1.consumed.len() == pl + c1);
        assert(post2.consumed.len() == pl + c2);
        assert(c1 == c2);
        let dl = pre.data.len() as int;
        assert(o1.data =~= o2.data) by {
            assert(post1.data.len() == dl + o1.data.len());
            assert(post2.data.len() == dl + o2.data.len());
            assert forall|k: int| 0 <= k < o1.data.len() implies o1.data[k] == o2.data[k] by {
                assert(post1.data[dl + k] == o1.data[k]);
                assert(post2.data[dl + k] == o2.data[k]);
            }
        }
        assert(o1.status == o2.status);
    }
}

pub proof fn prove_thm_decode_done_unique()
    ensures
        thm_decode_done_unique(),
{
    assert forall|
        framing: Framing,
        limits: BodyLimits,
        pre: BodyProgress,
        input: Seq<u8>,
        o1: StepOutcome,
        o2: StepOutcome,
    |
        #[trigger] decode_step_contract(framing, limits, pre, input, o1) && #[trigger] decode_step_contract(
            framing,
            limits,
            pre,
            input,
            o2,
        ) && o1.status is Done implies !(o2.status is Reject) && (o2.status is Done ==> o1 == o2) by {
        lemma_decode_done_unique(framing, limits, pre, input, o1, o2);
    }
}

} // verus!
