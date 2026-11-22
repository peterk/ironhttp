//! Adversarial review of the M2 spec, part 1: the framing decision (`spec/framing.rs`).
//! Attack classes A01 to A08, the audit of name / value matching, and the statements of
//! `spec/theorems_m2.rs` about framing, proved from the definitions only.
//! Proof obligations only; no statement of `spec/theorems_m2.rs` is used as a fact.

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
use crate::spec::theorems_m2::*;

verus! {

// =================================================================== 1. field_values

/// No field line named `name`: no value.
pub proof fn lemma_fv_none(fields: Seq<Field>, name: Seq<u8>)
    requires
        forall|j: int| 0 <= j < fields.len() ==> !eq_ignore_case((#[trigger] fields[j]).name, name),
    ensures
        field_values(fields, name).len() == 0,
    decreases fields.len(),
{
    if fields.len() > 0 {
        let rest = fields.drop_first();
        assert(!eq_ignore_case(fields[0].name, name));
        assert forall|j: int| 0 <= j < rest.len() implies !eq_ignore_case((#[trigger] rest[j]).name, name) by {
            assert(rest[j] == fields[j + 1]);
        }
        lemma_fv_none(rest, name);
    }
}

/// A field line named `name` at `i`: at least one value.
pub proof fn lemma_fv_ge1(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        0 <= i < fields.len(),
        eq_ignore_case(fields[i].name, name),
    ensures
        field_values(fields, name).len() >= 1,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    if i > 0 {
        assert(rest[i - 1] == fields[i]);
        lemma_fv_ge1(rest, name, i - 1);
    }
}

/// Two field lines named `name`: at least two values.
pub proof fn lemma_fv_ge2(fields: Seq<Field>, name: Seq<u8>, i: int, j: int)
    requires
        0 <= i < j < fields.len(),
        eq_ignore_case(fields[i].name, name),
        eq_ignore_case(fields[j].name, name),
    ensures
        field_values(fields, name).len() >= 2,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    assert(rest[j - 1] == fields[j]);
    if i == 0 {
        lemma_fv_ge1(rest, name, j - 1);
    } else {
        assert(rest[i - 1] == fields[i]);
        lemma_fv_ge2(rest, name, i - 1, j - 1);
    }
}

/// Exactly one value, and a field line named `name` at `i`: the value is that line's.
pub proof fn lemma_fv_single(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        0 <= i < fields.len(),
        eq_ignore_case(fields[i].name, name),
        field_values(fields, name).len() == 1,
    ensures
        field_values(fields, name)[0] == fields[i].value,
    decreases fields.len(),
{
    let rest = fields.drop_first();
    if i > 0 {
        assert(rest[i - 1] == fields[i]);
        lemma_fv_ge1(rest, name, i - 1);
        if eq_ignore_case(fields[0].name, name) {
            assert(field_values(fields, name).len() == 1 + field_values(rest, name).len());
        } else {
            lemma_fv_single(rest, name, i - 1);
        }
    } else {
        assert((seq![fields[0].value] + field_values(rest, name))[0] == fields[0].value);
    }
}

/// Some value: some field line named `name`.
pub proof fn lemma_fv_witness(fields: Seq<Field>, name: Seq<u8>) -> (i: int)
    requires
        field_values(fields, name).len() >= 1,
    ensures
        0 <= i < fields.len(),
        eq_ignore_case(fields[i].name, name),
{
    if forall|j: int| 0 <= j < fields.len() ==> !eq_ignore_case((#[trigger] fields[j]).name, name) {
        lemma_fv_none(fields, name);
    }
    choose|j: int| 0 <= j < fields.len() && eq_ignore_case((#[trigger] fields[j]).name, name)
}

/// The only field line named `name` is line `i`: exactly its value.
pub proof fn lemma_fv_only(fields: Seq<Field>, name: Seq<u8>, i: int)
    requires
        0 <= i < fields.len(),
        eq_ignore_case(fields[i].name, name),
        forall|j: int| 0 <= j < fields.len() && j != i ==> !eq_ignore_case((#[trigger] fields[j]).name, name),
    ensures
        field_values(fields, name) =~= seq![fields[i].value],
    decreases fields.len(),
{
    let rest = fields.drop_first();
    if i == 0 {
        assert forall|j: int| 0 <= j < rest.len() implies !eq_ignore_case((#[trigger] rest[j]).name, name) by {
            assert(rest[j] == fields[j + 1]);
        }
        lemma_fv_none(rest, name);
    } else {
        assert(rest[i - 1] == fields[i]);
        assert forall|j: int| 0 <= j < rest.len() && j != i - 1 implies !eq_ignore_case(
            (#[trigger] rest[j]).name,
            name,
        ) by {
            assert(rest[j] == fields[j + 1]);
        }
        assert(!eq_ignore_case(fields[0].name, name));
        lemma_fv_only(rest, name, i - 1);
    }
}

// =================================================================== 2. attack classes, general

/// A01, A02 (CL.TE / TE.CL): a Transfer-Encoding line and a Content-Length line, in any
/// order, with any spelling of the names, any values, any number of either: Invalid.
pub proof fn lemma_a01_a02_te_and_cl_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < head.fields.len(),
        0 <= j < head.fields.len(),
        is_te_field(head.fields[i]),
        is_cl_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,
{
    lemma_fv_ge1(head.fields, name_transfer_encoding(), i);
    lemma_fv_ge1(head.fields, name_content_length(), j);
}

/// A03 (positive part): the only framing field is a Transfer-Encoding line whose value is
/// `chunked` in any ASCII letter case: Chunked.
pub proof fn lemma_a03_chunked_any_case(head: RequestHead, limits: BodyLimits, i: int)
    requires
        only_framing_field_at(head.fields, i),
        is_te_field(head.fields[i]),
        eq_ignore_case(head.fields[i].value, coding_chunked()),
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) is Chunked,
{
    lemma_fv_only(head.fields, name_transfer_encoding(), i);
    if field_values(head.fields, name_content_length()).len() >= 1 {
        let j = lemma_fv_witness(head.fields, name_content_length());
        lemma_names_disjoint(head.fields[j].name);
    }
}

/// A04 (look-alike names, closes M-1 / D-039): a field whose name becomes Content-Length or
/// Transfer-Encoding when "_" is read as "-" (but is not one of them) makes the head
/// Invalid, whatever else the head contains.
pub proof fn lemma_a04_lookalike_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_framing_lookalike(head.fields[i]),
    ensures
        request_framing(head, limits) is Invalid,
{
}

/// No name is both Content-Length and Transfer-Encoding (they differ in length).
pub proof fn lemma_names_disjoint(name: Seq<u8>)
    ensures
        !(eq_ignore_case(name, name_content_length()) && eq_ignore_case(name, name_transfer_encoding())),
{
    assert(name_content_length().len() == 14);
    assert(name_transfer_encoding().len() == 17);
}

/// A03 (near misses), A04 (inner whitespace), A06 (lists): a Transfer-Encoding line whose
/// value is anything but `chunked` (any ASCII letter case): Invalid, whatever else is there.
pub proof fn lemma_a03_te_not_chunked_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_te_field(head.fields[i]),
        !eq_ignore_case(head.fields[i].value, coding_chunked()),
    ensures
        request_framing(head, limits) is Invalid,
{
    lemma_fv_ge1(head.fields, name_transfer_encoding(), i);
    if field_values(head.fields, name_transfer_encoding()).len() == 1 {
        lemma_fv_single(head.fields, name_transfer_encoding(), i);
    }
}

/// A05: two Transfer-Encoding lines, identical or not: Invalid.
pub proof fn lemma_a05_duplicate_te_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < j < head.fields.len(),
        is_te_field(head.fields[i]),
        is_te_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,
{
    lemma_fv_ge2(head.fields, name_transfer_encoding(), i, j);
}

/// A07: two Content-Length lines, equal values or not: Invalid.
pub proof fn lemma_a07_duplicate_cl_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < j < head.fields.len(),
        is_cl_field(head.fields[i]),
        is_cl_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,
{
    lemma_fv_ge2(head.fields, name_content_length(), i, j);
}

/// A07 (list), A08: a Content-Length line whose value is not a canonical decimal number
/// within the limit: Invalid, whatever else is there.
pub proof fn lemma_a08_bad_cl_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_cl_field(head.fields[i]),
        !(is_content_length_value(head.fields[i].value) && decimal_value(head.fields[i].value)
            <= limits.max_content_length),
    ensures
        request_framing(head, limits) is Invalid,
{
    lemma_fv_ge1(head.fields, name_content_length(), i);
    if field_values(head.fields, name_content_length()).len() == 1 {
        lemma_fv_single(head.fields, name_content_length(), i);
    }
}

/// A08 (positive part): the only framing field is a Content-Length line with a canonical
/// decimal value within the limit: ContentLength of exactly that value.
pub proof fn lemma_a08_good_cl(head: RequestHead, limits: BodyLimits, i: int)
    requires
        only_framing_field_at(head.fields, i),
        is_cl_field(head.fields[i]),
        is_content_length_value(head.fields[i].value),
        decimal_value(head.fields[i].value) <= limits.max_content_length,
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) == Framing::ContentLength(decimal_value(head.fields[i].value)),
{
    lemma_fv_only(head.fields, name_content_length(), i);
    if field_values(head.fields, name_transfer_encoding()).len() >= 1 {
        let j = lemma_fv_witness(head.fields, name_transfer_encoding());
        lemma_names_disjoint(head.fields[j].name);
    }
}

/// No framing field at all: NoBody (rule 7).
pub proof fn lemma_no_framing_field_no_body(head: RequestHead, limits: BodyLimits)
    requires
        no_framing_field(head.fields),
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) is NoBody,
{
    lemma_fv_none(head.fields, name_transfer_encoding());
    lemma_fv_none(head.fields, name_content_length());
}

// =================================================================== 3. value shapes

/// 10 to the power n.
pub open spec fn pow10(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * pow10((n - 1) as nat)
    }
}

pub proof fn lemma_pow10_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow10(a) <= pow10(b),
    decreases b,
{
    if a < b {
        lemma_pow10_mono(a, (b - 1) as nat);
    }
}

/// A canonical decimal number of k digits (k >= 2, or one non-zero digit) is at least 10^(k-1).
pub proof fn lemma_decimal_lower(s: Seq<u8>)
    requires
        s.len() >= 1,
        forall|i: int| 0 <= i < s.len() ==> is_digit(#[trigger] s[i]),
        s[0] != 0x30,
    ensures
        decimal_value(s) >= pow10((s.len() - 1) as nat),
    decreases s.len(),
{
    let t = s.drop_last();
    if s.len() == 1 {
        assert(t.len() == 0);
        assert(decimal_value(t) == 0);
        assert(digit_value(s.last()) >= 1);
    } else {
        assert(t[0] == s[0]);
        assert forall|i: int| 0 <= i < t.len() implies is_digit(#[trigger] t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_decimal_lower(t);
    }
}

/// A08 (overflow): a Content-Length value of 21 or more digits is above every limit a
/// `BodyLimits` can express (it is at least 10^20 > 2^64), so it is Invalid under any
/// limits. The number is a `nat`: nothing wraps.
pub proof fn lemma_a08_long_cl_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_cl_field(head.fields[i]),
        head.fields[i].value.len() >= 21,
    ensures
        request_framing(head, limits) is Invalid,
{
    let v = head.fields[i].value;
    if is_content_length_value(v) {
        lemma_decimal_lower(v);
        lemma_pow10_mono(20, (v.len() - 1) as nat);
        assert(pow10(20) == 100000000000000000000) by (compute_only);
    }
    lemma_a08_bad_cl_invalid(head, limits, i);
}

/// What `is_content_length_value` refuses, by the shape of the value: empty; any octet
/// that is not a DIGIT anywhere (sign, SP, HTAB, comma, "x", ".", "e", obs-text, ...);
/// a leading zero in front of anything.
pub proof fn lemma_a08_bad_cl_shapes(v: Seq<u8>)
    ensures
        v.len() == 0 ==> !is_content_length_value(v),
        (exists|k: int| 0 <= k < v.len() && !is_digit(#[trigger] v[k])) ==> !is_content_length_value(v),
        v.len() >= 2 && v[0] == 0x30 ==> !is_content_length_value(v),
{
}

/// `eq_ignore_case` against a pattern without upper-case letters is exact: each octet is
/// the pattern octet itself or, where the pattern octet is a lower-case ASCII letter, its
/// upper-case form. Nothing else folds: not "_" to "-", no octet >= 0x80 (so no Unicode
/// case folding, e.g. U+212A KELVIN SIGN), no control octet, no whitespace.
pub proof fn audit_eq_ignore_case_exact(a: Seq<u8>, pat: Seq<u8>)
    requires
        eq_ignore_case(a, pat),
        forall|i: int| 0 <= i < pat.len() ==> !(0x41 <= #[trigger] pat[i] <= 0x5A),
    ensures
        a.len() == pat.len(),
        forall|i: int|
            0 <= i < a.len() ==> #[trigger] a[i] == pat[i] || (0x61 <= pat[i] <= 0x7A && a[i] == pat[i] - 0x20),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == pat[i] || (0x61 <= pat[i] <= 0x7A && a[i]
        == pat[i] - 0x20) by {
        assert(ascii_lower(a[i]) == ascii_lower(pat[i]));
    }
}

/// The three patterns of the framing decision have no upper-case letter, so the lemma
/// above applies to them: a Content-Length name is 14 octets, each a letter of
/// "content-length" in either case or the "-" itself; likewise for the other two.
pub proof fn audit_framing_names_exact(a: Seq<u8>)
    ensures
        eq_ignore_case(a, name_content_length()) ==> a.len() == 14 && a[7] == 0x2D && forall|i: int|
            0 <= i < 14 && i != 7 ==> is_alpha(#[trigger] a[i]),
        eq_ignore_case(a, name_transfer_encoding()) ==> a.len() == 17 && a[8] == 0x2D && forall|i: int|
            0 <= i < 17 && i != 8 ==> is_alpha(#[trigger] a[i]),
        eq_ignore_case(a, coding_chunked()) ==> a.len() == 7 && forall|i: int|
            0 <= i < 7 ==> is_alpha(#[trigger] a[i]),
{
    if eq_ignore_case(a, name_content_length()) {
        audit_eq_ignore_case_exact(a, name_content_length());
        assert(name_content_length()[7] == 0x2D);
        assert forall|i: int| 0 <= i < 14 && i != 7 implies is_alpha(#[trigger] a[i]) by {
            assert(0x61 <= name_content_length()[i] <= 0x7A);
        }
    }
    if eq_ignore_case(a, name_transfer_encoding()) {
        audit_eq_ignore_case_exact(a, name_transfer_encoding());
        assert(name_transfer_encoding()[8] == 0x2D);
        assert forall|i: int| 0 <= i < 17 && i != 8 implies is_alpha(#[trigger] a[i]) by {
            assert(0x61 <= name_transfer_encoding()[i] <= 0x7A);
        }
    }
    if eq_ignore_case(a, coding_chunked()) {
        audit_eq_ignore_case_exact(a, coding_chunked());
        assert forall|i: int| 0 <= i < 7 implies is_alpha(#[trigger] a[i]) by {
            assert(0x61 <= coding_chunked()[i] <= 0x7A);
        }
    }
}

/// A03, A04, A06 by the shape of the value: a Transfer-Encoding value that is not exactly
/// seven octets, or that has any octet that is not an ASCII letter (SP, HTAB, comma,
/// semicolon, quote, NBSP and every other obs-text octet, digits), is not `chunked`.
pub proof fn lemma_te_value_shapes(v: Seq<u8>)
    ensures
        v.len() != 7 ==> !eq_ignore_case(v, coding_chunked()),
        (exists|k: int| 0 <= k < v.len() && !is_alpha(#[trigger] v[k])) ==> !eq_ignore_case(v, coding_chunked()),
{
    audit_framing_names_exact(v);
}

// =================================================================== 4. theorem statements

/// The six "... is Invalid" framing statements (five unchanged, plus the new
/// `thm_framing_lookalike_invalid`) of `spec/theorems_m2.rs` are provable from
/// the definitions, unchanged by the amendment D-039 (a look-alike only makes more heads
/// Invalid). The three `*_iff` statements and `thm_framing_method_independent` were reshaped
/// or removed by the amendment and are proven by the implementer (`theorems_m2.rs`); the
/// positive directions are cross-checked by `lemma_a03_chunked_any_case`, `lemma_a08_good_cl`
/// and `lemma_no_framing_field_no_body` under the hypothesis `!has_framing_lookalike`.
pub proof fn audit_framing_theorems_provable()
    ensures
        thm_framing_te_and_cl_invalid(),
        thm_framing_te_not_chunked_invalid(),
        thm_framing_duplicate_te_invalid(),
        thm_framing_duplicate_cl_invalid(),
        thm_framing_bad_cl_invalid(),
        thm_framing_lookalike_invalid(),
{
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_framing_lookalike(#[trigger] head.fields[i]) implies (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid by {
        lemma_a04_lookalike_invalid(head, limits, i);
    }
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < head.fields.len() && 0 <= j < head.fields.len() && is_te_field(#[trigger] head.fields[i])
            && is_cl_field(#[trigger] head.fields[j]) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_a01_a02_te_and_cl_invalid(head, limits, i, j);
    }
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && !eq_ignore_case(
            head.fields[i].value,
            coding_chunked(),
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_a03_te_not_chunked_invalid(head, limits, i);
    }
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_te_field(#[trigger] head.fields[i]) && is_te_field(
            #[trigger] head.fields[j],
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_a05_duplicate_te_invalid(head, limits, i, j);
    }
    assert forall|head: RequestHead, limits: BodyLimits, i: int, j: int|
        0 <= i < j < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && is_cl_field(
            #[trigger] head.fields[j],
        ) implies (#[trigger] request_framing(head, limits)) is Invalid by {
        lemma_a07_duplicate_cl_invalid(head, limits, i, j);
    }
    assert forall|head: RequestHead, limits: BodyLimits, i: int|
        0 <= i < head.fields.len() && is_cl_field(#[trigger] head.fields[i]) && !(is_content_length_value(
            head.fields[i].value,
        ) && decimal_value(head.fields[i].value) <= limits.max_content_length) implies (#[trigger] request_framing(
            head,
            limits,
        )) is Invalid by {
        lemma_a08_bad_cl_invalid(head, limits, i);
    }
}

} // verus!
