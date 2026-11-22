//! M1 attack obligations at the level of the whole head (`wire_request_head`), quantified
//! over all octet strings `b` and all abstract heads `m`.
//!
//! Reading guide: "line start" means index 0 or an index just after an LF. Every lemma
//! depends only on core/src/spec (through m1_structure.rs).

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
use super::m1_structure::*;

verus! {

// ------------------------------------------------------------------ A09

/// A09 (general). In a head, take any line after the request-line (it starts at `i`, just
/// after an LF) and its first colon `c`. Then the octets `i..c` are a non-empty run of
/// tchar. In particular the octet before the colon is not SP or HTAB, the name is not
/// empty, and the name holds no CTL, no DEL, no delimiter, no obs-text.
pub proof fn lemma_a09_name_runs_to_first_colon(b: Seq<u8>, m: RequestHead, i: int, c: int)
    requires
        wire_request_head(b, m),
        0 < i <= c < b.len(),
        b[i - 1] == LF,
        b[c] == COLON,
        forall|k: int| i <= k < c ==> #[trigger] b[k] != COLON,
    ensures
        i < c,
        forall|k: int| i <= k < c ==> is_tchar(#[trigger] b[k]),
        !is_ows_byte(b[c - 1]),
{
    lemma_head_anatomy(b, m);
    assert(is_line_start(b, i));
    if i + 2 == b.len() {
        assert(head_pos_ok(b, i));
        assert(head_pos_ok(b, i + 1));
        assert(false);
    }
    let c0 = choose|c0: int| name_at(b, i, c0);
    if c0 < c {
        assert(b[c0] != COLON);
    }
    if c0 > c {
        assert(is_tchar(b[c]));
    }
    assert(c0 == c);
    assert(is_tchar(b[c - 1]));
}

/// A09 (general, second form). In a head, no line after the request-line has an SP or
/// HTAB anywhere at or before its first colon: if `j` is in the line starting at `i`,
/// no colon occurs in `i..j`, then `b[j]` is not SP / HTAB.
pub proof fn lemma_a09_no_ws_before_colon(b: Seq<u8>, m: RequestHead, i: int, j: int)
    requires
        wire_request_head(b, m),
        0 < i <= j < b.len(),
        b[i - 1] == LF,
        forall|k: int| i <= k < j ==> #[trigger] b[k] != COLON,
    ensures
        !is_ows_byte(b[j]),
{
    lemma_head_anatomy(b, m);
    assert(is_line_start(b, i));
    if is_ows_byte(b[j]) {
        if i + 2 == b.len() {
            assert(head_pos_ok(b, i));
            assert(head_pos_ok(b, i + 1));
            assert(false);
        }
        let c0 = choose|c0: int| name_at(b, i, c0);
        if c0 < j {
            assert(b[c0] != COLON);
        }
        if c0 > j {
            assert(is_tchar(b[j]));
        }
        assert(false);
    }
}

/// A09 / colon-less line / empty name (general). Every line after the request-line, other
/// than the final empty line, begins with a non-empty tchar run directly followed by a
/// colon. So there is no line without a colon, no line with an empty name (":v"), and no
/// line whose name contains a non-tchar octet (SP, HTAB, VT, NUL, "(", "@", obs-text...).
pub proof fn lemma_every_field_line_has_name(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 < i < b.len(),
        b[i - 1] == LF,
        i + 2 != b.len(),
    ensures
        has_name_at(b, i),
        is_tchar(b[i]),
{
    lemma_head_anatomy(b, m);
    assert(is_line_start(b, i));
    let c0 = choose|c0: int| name_at(b, i, c0);
    assert(is_tchar(b[i]));
}

/// Field-name octets (general). In a line after the request-line, every octet at or before
/// which no colon has occurred (and which is not the CR / LF of the final empty line) is a
/// tchar. Rules out VT, NUL, DEL, "(", "@", obs-text ... inside or after a field name.
pub proof fn lemma_name_octets_are_tchar(b: Seq<u8>, m: RequestHead, i: int, j: int)
    requires
        wire_request_head(b, m),
        0 < i <= j < b.len(),
        b[i - 1] == LF,
        forall|k: int| i <= k <= j ==> #[trigger] b[k] != COLON,
        b[j] != CR && b[j] != LF,
    ensures
        is_tchar(b[j]),
{
    lemma_head_anatomy(b, m);
    assert(is_line_start(b, i));
    if i + 2 == b.len() {
        assert(head_pos_ok(b, i));
        assert(head_pos_ok(b, i + 1));
        assert(false);
    }
    let c0 = choose|c0: int| name_at(b, i, c0);
    if c0 <= j {
        assert(b[c0] != COLON);
    }
    assert(is_tchar(b[j]));
}

/// A line that reaches its CR without a colon does not exist: if the line starting at `i`
/// has its CR at `e` and no colon in `i..e`, it is the final empty line.
pub proof fn lemma_no_colonless_line(b: Seq<u8>, m: RequestHead, i: int, e: int)
    requires
        wire_request_head(b, m),
        0 < i <= e < b.len(),
        b[i - 1] == LF,
        b[e] == CR,
        forall|k: int| i <= k < e ==> #[trigger] b[k] != COLON,
    ensures
        e == i,
        i + 2 == b.len(),
{
    lemma_head_anatomy(b, m);
    assert(is_line_start(b, i));
    if i + 2 != b.len() {
        let c0 = choose|c0: int| name_at(b, i, c0);
        if c0 < e {
            assert(b[c0] != COLON);
        }
        if c0 > e {
            assert(is_tchar(b[e]));
        }
        assert(false);
    }
    assert(head_pos_ok(b, i));
    assert(head_pos_ok(b, i + 1));
    assert(head_pos_ok(b, i - 1));
}

/// A09 on the abstract side (this is `thm_wire_implies_valid`, proved independently):
/// every field name of a parsed head is a token, so it holds no SP / HTAB / CTL.
pub proof fn lemma_fields_valid(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
    ensures
        forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i]),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_fields_valid(rest, fields.drop_first());
        assert forall|i: int| 0 <= i < fields.len() implies valid_field(#[trigger] fields[i]) by {
            if i > 0 {
                assert(fields[i] == fields.drop_first()[i - 1]);
            }
        }
    }
}

pub proof fn lemma_wire_implies_valid(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        valid_request_head(m),
{
    lemma_head_layout(b, m);
    let e = (m.method.len() + m.target.len() + 10) as int;
    lemma_fields_valid(b.subrange(e + 2, b.len() - 2), m.fields);
}

// ------------------------------------------------------------------ A10

/// A10 (general). No accepted head contains CR LF followed by SP or HTAB (obs-fold, or a
/// whitespace-preceded line after the request-line).
pub proof fn lemma_a10_no_obs_fold(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 <= i,
        i + 2 < b.len(),
        b[i] == CR,
        b[i + 1] == LF,
    ensures
        !is_ows_byte(b[i + 2]),
{
    lemma_head_anatomy(b, m);
    assert(head_pos_ok(b, i + 1));
}

/// A10 (stronger). What follows any LF of a head: nothing (end of head), a tchar (first
/// octet of a field name), or the final CR LF.
pub proof fn lemma_after_lf(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 <= i < b.len(),
        b[i] == LF,
    ensures
        i + 1 == b.len() || is_tchar(b[i + 1]) || (i + 3 == b.len() && b[i + 1] == CR && b[i + 2] == LF),
{
    lemma_head_anatomy(b, m);
    assert(head_pos_ok(b, i));
}

// ------------------------------------------------------------------ A11

/// A11 (general). In a head every CR is immediately followed by LF and every LF is
/// immediately preceded by CR.
pub proof fn lemma_a11_no_bare_cr_lf(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 <= i < b.len(),
    ensures
        b[i] == CR ==> i + 1 < b.len() && b[i + 1] == LF,
        b[i] == LF ==> i >= 1 && b[i - 1] == CR,
{
    lemma_head_anatomy(b, m);
    assert(head_pos_ok(b, i));
}

// ------------------------------------------------------------------ A12

/// A12 (general). Every octet of a head is >= 0x20 and not DEL, or is HTAB, CR or LF.
/// So there is no NUL and no other CTL anywhere (method, target, names, values, OWS).
pub proof fn lemma_a12_no_ctl(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 <= i < b.len(),
    ensures
        byte_ok(b[i]),
        b[i] != 0x00,
        b[i] != 0x7F,
        b[i] != 0x0B,
        b[i] != 0x0C,
{
    lemma_head_anatomy(b, m);
    assert(head_pos_ok(b, i));
}

/// A12 for the request-line (general): before the first CR of a head there is no CTL at
/// all (not even HTAB), no DEL and no octet >= 0x80: only VCHAR and SP.
pub proof fn lemma_a12_request_line_bytes(b: Seq<u8>, m: RequestHead, e: int, k: int)
    requires
        wire_request_head(b, m),
        first_cr(b, e),
        0 <= k < e,
    ensures
        is_vchar(b[k]) || b[k] == SP,
{
    lemma_head_anatomy(b, m);
    lemma_first_cr(b, m, e);
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    if k < p {
        assert(is_tchar(b[k]));
    } else if k == p {
    } else if k < q {
        assert(is_vchar(b[k]));
    } else if k == q {
    } else {
        assert(b[k] == b.subrange(q + 1, e)[k - q - 1]);
    }
}

// ------------------------------------------------------------------ request-line

/// No leading CRLF, whitespace or CTL: the first octet of a head is a tchar.
pub proof fn lemma_head_starts_with_tchar(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        b.len() >= 16,
        is_tchar(b[0]),
        b[0] != CR && b[0] != LF && b[0] != SP && b[0] != HTAB,
{
    lemma_head_anatomy(b, m);
}

/// Version (general, independent of `m`): let `e` be the first CR of a head. Then the
/// eight octets before it are exactly "HTTP/1.1" and the octet before those is SP.
/// So "HTTP/1.0", "http/1.1", "HTTP/1.10", "HTTP/2", and a missing version are refused.
pub proof fn lemma_version_is_http_1_1(b: Seq<u8>, m: RequestHead, e: int)
    requires
        wire_request_head(b, m),
        first_cr(b, e),
    ensures
        e >= 12,
        b.subrange(e - 8, e) == http_version_1_1(),
        b[e - 9] == SP,
        b[e - 8] == 0x48 && b[e - 7] == 0x54 && b[e - 6] == 0x54 && b[e - 5] == 0x50 && b[e - 4] == 0x2F && b[e
            - 3] == 0x31 && b[e - 2] == 0x2E && b[e - 1] == 0x31,
        b[e + 1] == LF,
{
    lemma_head_anatomy(b, m);
    lemma_first_cr(b, m, e);
    let v = b.subrange(e - 8, e);
    assert(v == http_version_1_1());
    assert(v[0] == b[e - 8] && v[1] == b[e - 7] && v[2] == b[e - 6] && v[3] == b[e - 5]);
    assert(v[4] == b[e - 4] && v[5] == b[e - 3] && v[6] == b[e - 2] && v[7] == b[e - 1]);
}

/// Request-line separators (general, independent of `m`): before the first CR of a head
/// there are exactly two SP, at positions `p < q` with `0 < p`, `p + 1 < q`, `q + 9 == e`;
/// no HTAB; the octets before `p` are tchar (method, non-empty) and the octets strictly
/// between `p` and `q` are VCHAR (target, non-empty, no SP / HTAB / CTL).
pub proof fn lemma_request_line_two_sp(b: Seq<u8>, m: RequestHead, e: int)
    requires
        wire_request_head(b, m),
        first_cr(b, e),
    ensures
        exists|p: int, q: int|
            {
                &&& 0 < p && p + 1 < q && q + 9 == e
                &&& #[trigger] b[p] == SP && #[trigger] b[q] == SP
                &&& forall|k: int| 0 <= k < e && #[trigger] b[k] == SP ==> k == p || k == q
                &&& forall|k: int| 0 <= k < p ==> is_tchar(#[trigger] b[k])
                &&& forall|k: int| p < k < q ==> is_vchar(#[trigger] b[k])
                &&& forall|k: int| 0 <= k < e ==> #[trigger] b[k] != HTAB
                &&& b.subrange(0, p) == m.method && b.subrange(p + 1, q) == m.target
            },
{
    lemma_head_anatomy(b, m);
    lemma_first_cr(b, m, e);
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    assert(b[p] == SP && b[q] == SP);
}

/// No three SP in the request-line, and no two adjacent SP (general).
pub proof fn lemma_request_line_no_extra_sp(b: Seq<u8>, m: RequestHead, e: int, k1: int, k2: int, k3: int)
    requires
        wire_request_head(b, m),
        first_cr(b, e),
        0 <= k1 < k2 < e,
        k2 < k3 < e,
    ensures
        !(b[k1] == SP && b[k2] == SP && b[k3] == SP),
        !(b[k1] == SP && b[k1 + 1] == SP),
        b[0] != SP,
        b[e - 1] != SP,
{
    lemma_head_anatomy(b, m);
    lemma_first_cr(b, m, e);
    lemma_version_is_http_1_1(b, m, e);
}

// ------------------------------------------------------------------ head boundary

/// The four octets CR LF CR LF occur in a head only as its last four octets.
pub proof fn lemma_crlfcrlf_only_at_end(b: Seq<u8>, m: RequestHead, i: int)
    requires
        wire_request_head(b, m),
        0 <= i,
        i + 4 <= b.len(),
        b[i] == CR && b[i + 1] == LF && b[i + 2] == CR && b[i + 3] == LF,
    ensures
        i + 4 == b.len(),
{
    lemma_head_anatomy(b, m);
    assert(head_pos_ok(b, i + 1));
}

/// Every head ends with CR LF CR LF.
pub proof fn lemma_head_ends_crlfcrlf(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        b.len() >= 16,
        b[b.len() - 4] == CR && b[b.len() - 3] == LF && b[b.len() - 2] == CR && b[b.len() - 1] == LF,
{
    lemma_head_anatomy(b, m);
}

/// A head contains no shorter head ending before its own end: if the slice `i..j` of a
/// head is itself a head, then `j` is the end. (NOT true for the start: a proper suffix of
/// a head can be a head, see m1_audit::witness_suffix_of_head_is_head.)
pub proof fn lemma_no_inner_head_end(b: Seq<u8>, m: RequestHead, i: int, j: int, m2: RequestHead)
    requires
        wire_request_head(b, m),
        0 <= i <= j <= b.len(),
        wire_request_head(b.subrange(i, j), m2),
    ensures
        j == b.len(),
{
    let s = b.subrange(i, j);
    lemma_head_ends_crlfcrlf(s, m2);
    let n = s.len() as int;
    assert(s[n - 4] == b[j - 4] && s[n - 3] == b[j - 3] && s[n - 2] == b[j - 2] && s[n - 1] == b[j - 1]);
    lemma_crlfcrlf_only_at_end(b, m, j - 4);
}

/// Prefix-freeness (the body of `thm_prefix_free`, proved independently).
pub proof fn lemma_prefix_free(b1: Seq<u8>, m1: RequestHead, b2: Seq<u8>, m2: RequestHead)
    requires
        wire_request_head(b1, m1),
        wire_request_head(b2, m2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
{
    assert(b2.subrange(0, b1.len() as int) =~= b1);
    lemma_no_inner_head_end(b2, m2, 0, b1.len() as int, m1);
    assert(b1 =~= b2);
}

/// In a stream, the end of the first head is unique.
pub proof fn lemma_stream_boundary_unique(buf: Seq<u8>, n1: int, m1: RequestHead, n2: int, m2: RequestHead)
    requires
        0 <= n1 <= n2 <= buf.len(),
        wire_request_head(buf.subrange(0, n1), m1),
        wire_request_head(buf.subrange(0, n2), m2),
    ensures
        n1 == n2,
{
    assert(buf.subrange(0, n2).subrange(0, n1) =~= buf.subrange(0, n1));
    lemma_no_inner_head_end(buf.subrange(0, n2), m2, 0, n1, m1);
}

// ------------------------------------------------------------------ A15

/// Number of occurrences of octet `x` in `s`. Computable.
pub open spec fn count_byte(s: Seq<u8>, x: u8) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_byte(s.drop_last(), x) + if s.last() == x {
            1nat
        } else {
            0nat
        }
    }
}

pub proof fn lemma_count_add(a: Seq<u8>, b: Seq<u8>, x: u8)
    ensures
        count_byte(a + b, x) == count_byte(a, x) + count_byte(b, x),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_count_add(a, b.drop_last(), x);
    }
}

pub proof fn lemma_count_zero(s: Seq<u8>, x: u8)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != x,
    ensures
        count_byte(s, x) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert forall|k: int| 0 <= k < s.drop_last().len() implies #[trigger] s.drop_last()[k] != x by {
            assert(s.drop_last()[k] == s[k]);
        }
        lemma_count_zero(s.drop_last(), x);
    }
}

pub proof fn lemma_count_crlf()
    ensures
        count_byte(crlf(), LF) == 1,
{
    let c = crlf();
    assert(c.last() == LF);
    assert(c.drop_last() =~= seq![CR]);
    assert(seq![CR].last() == CR);
    assert(seq![CR].drop_last() =~= Seq::<u8>::empty());
    assert(count_byte(Seq::<u8>::empty(), LF) == 0);
    assert(count_byte(seq![CR], LF) == 0);
}

/// A field block has exactly one LF per field.
pub proof fn lemma_fl_lf_count(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
    ensures
        count_byte(fl, LF) == fields.len(),
    decreases fields.len(),
{
    if fields.len() == 0 {
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_field_line_bytes(line, fields[0]);
        lemma_fl_lf_count(rest, fields.drop_first());
        assert forall|k: int| 0 <= k < line.len() implies #[trigger] line[k] != LF by {
            assert(line_byte(line[k]));
        }
        lemma_count_zero(line, LF);
        lemma_count_crlf();
        lemma_count_add(line, crlf(), LF);
        lemma_count_add(line + crlf(), rest, LF);
    }
}

/// A15 (field count, general, independent of how `m` was obtained): the number of fields
/// of a parsed head is its number of LF octets minus two.
pub proof fn lemma_field_count_is_lf_count(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        count_byte(b, LF) == m.fields.len() + 2,
{
    lemma_head_anatomy(b, m);
    let e = (m.method.len() + m.target.len() + 10) as int;
    let rl = b.subrange(0, e);
    let fl = b.subrange(e + 2, b.len() - 2);
    assert(b =~= rl + crlf() + fl + crlf());
    assert forall|k: int| 0 <= k < rl.len() implies #[trigger] rl[k] != LF by {
        assert(rl[k] == b[k]);
    }
    lemma_count_zero(rl, LF);
    lemma_count_crlf();
    lemma_fl_lf_count(fl, m.fields);
    lemma_count_add(rl, crlf(), LF);
    lemma_count_add(rl + crlf(), fl, LF);
    lemma_count_add(rl + crlf() + fl, crlf(), LF);
}

/// A15 (general): an octet string longer than `max_head_len` is not accepted.
pub proof fn lemma_a15_head_too_long(b: Seq<u8>, m: RequestHead, limits: Limits)
    requires
        b.len() > limits.max_head_len,
    ensures
        !accepts(b, m, limits),
{
}

/// A15 (general): an octet string with more than `max_fields + 2` LF octets (that is, more
/// than `max_fields` field lines) is not accepted, whatever `m` is.
pub proof fn lemma_a15_too_many_fields(b: Seq<u8>, m: RequestHead, limits: Limits)
    requires
        count_byte(b, LF) > limits.max_fields + 2,
    ensures
        !accepts(b, m, limits),
{
    if wire_request_head(b, m) {
        lemma_field_count_is_lf_count(b, m);
    }
}

/// A15 (general): an octet string holding a CR/LF-free stretch longer than `max_line_len`
/// is not accepted.
pub proof fn lemma_a15_line_too_long(b: Seq<u8>, m: RequestHead, limits: Limits, i: int, j: int)
    requires
        0 <= i <= j <= b.len(),
        forall|k: int| i <= k < j ==> #[trigger] b[k] != CR && b[k] != LF,
        j - i > limits.max_line_len,
    ensures
        !accepts(b, m, limits),
{
    let s = b.subrange(i, j);
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] != CR && s[k] != LF by {
        assert(s[k] == b[i + k]);
    }
    assert(no_cr_lf(s));
}

/// A15 (general): an accepted head has its first CR at an index <= `max_line_len`.
pub proof fn lemma_a15_request_line_bounded(b: Seq<u8>, m: RequestHead, limits: Limits)
    requires
        accepts(b, m, limits),
    ensures
        m.method.len() + m.target.len() + 10 <= limits.max_line_len,
        b.len() <= limits.max_head_len,
        m.fields.len() <= limits.max_fields,
        limits.max_line_len >= 12,
        limits.max_head_len >= 16,
{
    lemma_head_anatomy(b, m);
    let e = (m.method.len() + m.target.len() + 10) as int;
    let s = b.subrange(0, e);
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] != CR && s[k] != LF by {
        assert(s[k] == b[k]);
    }
    assert(no_cr_lf(s));
}

/// A15 (streaming, general): once the buffer holds `max_line_len + 1` octets without a CR,
/// Reject satisfies the contract: no continuation can ever be accepted. (Over-long
/// method, over-long target, missing terminator.)
pub proof fn lemma_a15_long_first_line_is_rejectable(buf: Seq<u8>, limits: Limits)
    requires
        buf.len() > limits.max_line_len,
        forall|k: int| 0 <= k <= limits.max_line_len ==> #[trigger] buf[k] != CR,
    ensures
        parse_request_head_contract(buf, limits, ParseOutcome::Reject),
{
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
        if has_accepted_prefix(buf + ext, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
            let p = (buf + ext).subrange(0, n);
            lemma_a15_request_line_bounded(p, m, limits);
            lemma_head_anatomy(p, m);
            let e = (m.method.len() + m.target.len() + 10) as int;
            assert(p[e] == CR);
            assert(p[e] == buf[e]);
            assert(false);
        }
    }
}

/// A15 (streaming, general): a buffer of `max_head_len` or more octets with no accepted
/// prefix satisfies Reject, and Reject is the ONLY outcome the contract allows for it.
/// So a conforming parser cannot answer Incomplete forever.
pub proof fn lemma_a15_full_buffer_must_reject(buf: Seq<u8>, limits: Limits, out: ParseOutcome)
    requires
        buf.len() >= limits.max_head_len,
        !has_accepted_prefix(buf, limits),
    ensures
        parse_request_head_contract(buf, limits, ParseOutcome::Reject),
        parse_request_head_contract(buf, limits, out) ==> out == ParseOutcome::Reject,
{
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
        if has_accepted_prefix(buf + ext, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
            assert((buf + ext).subrange(0, n) =~= buf.subrange(0, n));
            assert(accepts(buf.subrange(0, n), m, limits));
            assert(false);
        }
    }
    if parse_request_head_contract(buf, limits, out) {
        match out {
            ParseOutcome::Complete { head, consumed } => {
                assert(accepts(buf.subrange(0, consumed as int), head, limits));
                assert(false);
            },
            ParseOutcome::Incomplete => {},
            ParseOutcome::Reject => {},
        }
    }
}

/// A15 (streaming, general): the contract never allows Incomplete at or above the head limit.
pub proof fn lemma_a15_incomplete_is_bounded(buf: Seq<u8>, limits: Limits)
    requires
        parse_request_head_contract(buf, limits, ParseOutcome::Incomplete),
    ensures
        buf.len() < limits.max_head_len,
{
}

} // verus!
