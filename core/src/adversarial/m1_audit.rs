//! Audit of the M1 spec for weakness, vacuity and unfaithfulness: machine-checked witnesses.
//!
//!   1. octet classes against independently written tables (RFC 5234 B.1, RFC 9110 5.6.2)
//!   2. `is_field_value` against a literal transcription of the RFC 9110 5.5 ABNF
//!   3. `within_limits` clause 3 against "every line is at most max_line_len"
//!   4. the streaming contract: which degenerate parsers it excludes and which it allows
//!   5. non-vacuity witnesses, and the serializer
//!   6. independent proofs of some statements of spec/theorems.rs (a cross-check that the
//!      statements are provable from the definitions; the prover's own proofs are separate)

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
use crate::spec::theorems::*;
#[allow(unused_imports)]
use crate::spec::sanity::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;

verus! {

// =================================================================== 1. octet classes

/// RFC 9110 5.6.2, written out octet by octet (77 octets):
///   "!" "#" "$" "%" "&" "'" "*" "+" "-" "." "^" "_" "`" "|" "~"  DIGIT  ALPHA
pub open spec fn rfc_tchar_table() -> Seq<u8> {
    seq![b'!', b'#', b'$', b'%', b'&', b'\'', b'*', b'+', b'-', b'.', b'^', b'_', b'`', b'|', b'~']
        + seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9']
        + seq![b'A', b'B', b'C', b'D', b'E', b'F', b'G', b'H', b'I', b'J', b'K', b'L', b'M']
        + seq![b'N', b'O', b'P', b'Q', b'R', b'S', b'T', b'U', b'V', b'W', b'X', b'Y', b'Z']
        + seq![b'a', b'b', b'c', b'd', b'e', b'f', b'g', b'h', b'i', b'j', b'k', b'l', b'm']
        + seq![b'n', b'o', b'p', b'q', b'r', b's', b't', b'u', b'v', b'w', b'x', b'y', b'z']
}

pub open spec fn in_tchar_table(x: u8) -> bool {
    find_byte(rfc_tchar_table(), x, 0) < rfc_tchar_table().len()
}

/// `is_tchar` and the table agree on every octet value in `lo..hi`. Computable.
pub open spec fn tchar_agree(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        true
    } else if hi == lo + 1 {
        is_tchar(lo as u8) == in_tchar_table(lo as u8)
    } else {
        let mid = lo + (hi - lo) / 2;
        tchar_agree(lo, mid) && tchar_agree(mid, hi)
    }
}

proof fn lemma_tchar_agree_at(lo: int, hi: int, k: int)
    requires
        tchar_agree(lo, hi),
        lo <= k < hi,
    ensures
        is_tchar(k as u8) == in_tchar_table(k as u8),
    decreases hi - lo,
{
    if hi > lo + 1 {
        let mid = lo + (hi - lo) / 2;
        if k < mid {
            lemma_tchar_agree_at(lo, mid, k);
        } else {
            lemma_tchar_agree_at(mid, hi, k);
        }
    }
}

/// AUDIT 1a. `is_tchar` equals the RFC 9110 5.6.2 table, checked for all 256 octet values
/// by evaluation, and the table membership test means "occurs in the table".
pub proof fn audit_tchar_matches_table()
    ensures
        forall|x: u8| is_tchar(x) <==> in_tchar_table(x),
        forall|x: u8| #[trigger] in_tchar_table(x) <==> rfc_tchar_table().contains(x),
        rfc_tchar_table().len() == 77,
{
    assert(tchar_agree(0, 256)) by (compute_only);
    assert forall|x: u8| is_tchar(x) <==> in_tchar_table(x) by {
        lemma_tchar_agree_at(0, 256, x as int);
        assert((x as int) as u8 == x);
    }
    let t = rfc_tchar_table();
    assert(t.len() == 77);
    assert forall|x: u8| #[trigger] in_tchar_table(x) <==> t.contains(x) by {
        lemma_find_byte(t, x, 0);
        let r = find_byte(t, x, 0);
        if r < t.len() {
            assert(t[r] == x);
        } else if t.contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            assert(t[i] != x);
        }
    }
}

/// AUDIT 1b. Second, independent characterisation from the RFC 9110 5.6.2 prose: tchar is
/// "any VCHAR, except delimiters", the delimiters being DQUOTE and "(),/:;<=>?@[\]{}".
pub proof fn audit_tchar_is_vchar_minus_delimiters()
    ensures
        forall|x: u8|
            is_tchar(x) <==> (is_vchar(x) && x != 0x22 && x != 0x28 && x != 0x29 && x != 0x2C && x != 0x2F && x
                != 0x3A && x != 0x3B && x != 0x3C && x != 0x3D && x != 0x3E && x != 0x3F && x != 0x40 && x != 0x5B
                && x != 0x5C && x != 0x5D && x != 0x7B && x != 0x7D),
{
}

/// AUDIT 1c (for every octet `x`). The classes partition the octets as RFC 5234 B.1 / RFC 9110 5.5 say:
/// CTL (%x00-1F / %x7F), SP, VCHAR (%x21-7E), obs-text (%x80-FF) are pairwise disjoint and
/// cover everything; OWS octets are SP and HTAB; field-vchar is "not CTL, not SP"; the
/// separators of the grammar (SP, HTAB, CR, LF, ":") are not tchar; CR / LF are in no
/// class that a line may contain; the constants have their ASCII values.
pub proof fn audit_octet_classes(x: u8)
    ensures
        ({
            let ctl = x <= 0x1F || x == 0x7F;
            &&& (ctl || x == SP || is_vchar(x) || is_obs_text(x))
            &&& !(ctl && x == SP) && !(ctl && is_vchar(x)) && !(ctl && is_obs_text(x))
            &&& !(x == SP && is_vchar(x)) && !(x == SP && is_obs_text(x)) && !(is_vchar(x) && is_obs_text(x))
            &&& (is_field_vchar(x) <==> !ctl && x != SP)
            &&& (is_ows_byte(x) <==> x == 0x20 || x == 0x09)
            &&& (is_tchar(x) ==> is_vchar(x))
            &&& (is_digit(x) <==> x == b'0' || x == b'1' || x == b'2' || x == b'3' || x == b'4' || x == b'5' || x
                == b'6' || x == b'7' || x == b'8' || x == b'9')
            &&& (is_alpha(x) <==> (b'A' <= x <= b'Z') || (b'a' <= x <= b'z'))
        }),
        !is_tchar(SP) && !is_tchar(HTAB) && !is_tchar(CR) && !is_tchar(LF) && !is_tchar(COLON),
        !is_field_vchar(CR) && !is_field_vchar(LF) && !is_ows_byte(CR) && !is_ows_byte(LF),
        !is_vchar(SP) && !is_vchar(HTAB) && !is_vchar(CR) && !is_vchar(LF),
        HTAB == 9 && LF == 10 && CR == 13 && SP == 32 && COLON == b':',
        crlf() =~= seq![13u8, 10u8],
        http_version_1_1() =~= seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'],
{
}

// =================================================================== 2. field-value ABNF

/// RFC 9110 5.5, literally:  ( SP / HTAB / field-vchar )
pub open spec fn abnf_sp_htab_fvchar(x: u8) -> bool {
    x == SP || x == HTAB || is_field_vchar(x)
}

/// RFC 9110 5.5, literally:
///   field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]
/// Either one field-vchar, or field-vchar, one or more inner octets, field-vchar.
pub open spec fn abnf_field_content(s: Seq<u8>) -> bool {
    &&& s.len() >= 1
    &&& is_field_vchar(s[0])
    &&& s.len() == 1 || {
        &&& s.len() >= 3
        &&& is_field_vchar(s[s.len() - 1])
        &&& forall|k: int| 1 <= k < s.len() - 1 ==> abnf_sp_htab_fvchar(#[trigger] s[k])
    }
}

/// RFC 9110 5.5, literally:  field-value = *field-content
/// `s` is empty, or a field-content followed by a field-value.
pub open spec fn abnf_field_value(s: Seq<u8>) -> bool
    decreases s.len(),
{
    s.len() == 0 || exists|k: int|
        1 <= k <= s.len() && abnf_field_content(#[trigger] s.subrange(0, k)) && abnf_field_value(
            s.subrange(k, s.len() as int),
        )
}

pub proof fn lemma_abnf_implies_spec(s: Seq<u8>)
    requires
        abnf_field_value(s),
    ensures
        is_field_value(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let k = choose|k: int|
            1 <= k <= s.len() && abnf_field_content(#[trigger] s.subrange(0, k)) && abnf_field_value(
                s.subrange(k, s.len() as int),
            );
        let c = s.subrange(0, k);
        let r = s.subrange(k, s.len() as int);
        lemma_abnf_implies_spec(r);
        assert(c[0] == s[0]);
        assert(c[k - 1] == s[k - 1]);
        assert forall|i: int| 0 <= i < s.len() implies is_ows_byte(#[trigger] s[i]) || is_field_vchar(s[i]) by {
            if i < k {
                assert(c[i] == s[i]);
                if 1 <= i < k - 1 {
                    assert(abnf_sp_htab_fvchar(c[i]));
                }
            } else {
                assert(r[i - k] == s[i]);
            }
        }
        if r.len() > 0 {
            assert(r[r.len() - 1] == s[s.len() - 1]);
        }
    }
}

pub proof fn lemma_spec_implies_abnf(s: Seq<u8>)
    requires
        is_field_value(s),
    ensures
        abnf_field_value(s),
    decreases s.len(),
{
    let n = s.len() as int;
    if n == 0 {
    } else if n == 2 {
        // two one-octet field-contents
        let c = s.subrange(0, 1);
        let r = s.subrange(1, 2);
        assert(c[0] == s[0]);
        assert(r[0] == s[1]);
        assert(is_field_value(r));
        lemma_spec_implies_abnf(r);
        assert(abnf_field_content(c));
    } else {
        // one field-content: the whole string
        let c = s.subrange(0, n);
        let r = s.subrange(n, n);
        assert(c =~= s);
        assert(abnf_field_content(c)) by {
            assert forall|k: int| 1 <= k < c.len() - 1 implies abnf_sp_htab_fvchar(#[trigger] c[k]) by {
                assert(is_ows_byte(s[k]) || is_field_vchar(s[k]));
            }
        }
        assert(abnf_field_value(r));
    }
}

/// AUDIT 2 (answers UNSURE U1 / D-012). `is_field_value` is exactly the RFC 9110 5.5 ABNF
/// `field-value = *field-content`.
pub proof fn audit_field_value_equals_abnf()
    ensures
        forall|s: Seq<u8>| is_field_value(s) <==> abnf_field_value(s),
{
    assert forall|s: Seq<u8>| is_field_value(s) <==> abnf_field_value(s) by {
        if is_field_value(s) {
            lemma_spec_implies_abnf(s);
        }
        if abnf_field_value(s) {
            lemma_abnf_implies_spec(s);
        }
    }
}

/// AUDIT 2, examples through the literal ABNF: "", "a", "ab", "a b", "a  b", "a<HT>b" and
/// "<FF>" are field values; " a", "a ", "<HT>", "a<NUL>b", "a<VT>b", "a<DEL>" are not.
pub proof fn audit_field_value_examples()
    ensures
        abnf_field_value(Seq::<u8>::empty()),
        abnf_field_value(seq![b'a']),
        abnf_field_value(seq![b'a', b'b']),
        abnf_field_value(seq![b'a', b' ', b'b']),
        abnf_field_value(seq![b'a', b' ', b' ', b'b']),
        abnf_field_value(seq![b'a', 9u8, b'b']),
        abnf_field_value(seq![0xFFu8]),
        !abnf_field_value(seq![b' ', b'a']),
        !abnf_field_value(seq![b'a', b' ']),
        !abnf_field_value(seq![9u8]),
        !abnf_field_value(seq![b'a', 0u8, b'b']),
        !abnf_field_value(seq![b'a', 0x0Bu8, b'b']),
        !abnf_field_value(seq![b'a', 0x7Fu8]),
{
    audit_field_value_equals_abnf();
    assert(is_field_value(Seq::<u8>::empty()));
    assert(is_field_value(seq![b'a']));
    assert(is_field_value(seq![b'a', b'b']));
    assert(is_field_value(seq![b'a', b' ', b'b']));
    assert(is_field_value(seq![b'a', b' ', b' ', b'b']));
    assert(is_field_value(seq![b'a', 9u8, b'b']));
    assert(is_field_value(seq![0xFFu8]));
    assert(seq![b' ', b'a'][0] == b' ');
    assert(seq![b'a', b' '][1] == b' ');
    assert(seq![9u8][0] == 9u8);
    assert(seq![b'a', 0u8, b'b'][1] == 0u8);
    assert(seq![b'a', 0x0Bu8, b'b'][1] == 0x0Bu8);
    assert(seq![b'a', 0x7Fu8][1] == 0x7Fu8);
}

// =================================================================== 3. line limit

/// `s..e` is a line of `b`: it starts at 0 or after an LF, and `e` is its first CR.
pub open spec fn is_line(b: Seq<u8>, s: int, e: int) -> bool {
    &&& 0 <= s <= e < b.len()
    &&& s == 0 || b[s - 1] == LF
    &&& b[e] == CR
    &&& forall|k: int| s <= k < e ==> #[trigger] b[k] != CR
}

/// "Every line (request-line, field lines, the final empty line) is at most `max` octets,
/// CRLF not counted."
pub open spec fn lines_within(b: Seq<u8>, max: int) -> bool {
    forall|s: int, e: int| #[trigger] is_line(b, s, e) ==> e - s <= max
}

/// Clause 3 of `within_limits`, verbatim.
pub open spec fn stretches_within(b: Seq<u8>, max: int) -> bool {
    forall|i: int, j: int| 0 <= i <= j <= b.len() && #[trigger] no_cr_lf(b.subrange(i, j)) ==> j - i <= max
}

proof fn lemma_line_start_before(b: Seq<u8>, i: int) -> (s: int)
    requires
        0 <= i < b.len(),
    ensures
        0 <= s <= i,
        s == 0 || b[s - 1] == LF,
        forall|k: int| s <= k < i ==> #[trigger] b[k] != LF,
    decreases i,
{
    if i == 0 || b[i - 1] == LF {
        i
    } else {
        lemma_line_start_before(b, i - 1)
    }
}

/// AUDIT 3 (answers UNSURE U3). For a head, clause 3 of `within_limits` (every CR/LF-free
/// stretch is at most `max`) says exactly that every line is at most `max` octets.
pub proof fn audit_line_limit_equivalence(b: Seq<u8>, m: RequestHead, max: int)
    requires
        wire_request_head(b, m),
    ensures
        stretches_within(b, max) <==> lines_within(b, max),
{
    lemma_head_anatomy(b, m);
    if stretches_within(b, max) {
        assert forall|s: int, e: int| #[trigger] is_line(b, s, e) implies e - s <= max by {
            let t = b.subrange(s, e);
            assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] != CR && t[k] != LF by {
                let kk = s + k;
                assert(t[k] == b[kk]);
                assert(b[kk] != CR);
                if b[kk] == LF {
                    assert(head_pos_ok(b, kk));
                    if kk > s {
                        assert(b[kk - 1] != CR);
                    }
                    assert(false);
                }
            }
            assert(no_cr_lf(t));
        }
    }
    if lines_within(b, max) {
        let e0 = (m.method.len() + m.target.len() + 10) as int;
        assert(is_line(b, 0, e0));
        assert forall|i: int, j: int| 0 <= i <= j <= b.len() && #[trigger] no_cr_lf(b.subrange(i, j)) implies j - i
            <= max by {
            if i < j {
                let t = b.subrange(i, j);
                assert forall|k: int| i <= k < j implies b[k] != CR && b[k] != LF by {
                    assert(t[k - i] == b[k]);
                }
                if j > b.len() - 2 {
                    assert(b[j - 1] != CR && b[j - 1] != LF);
                    assert(false);
                }
                let s = lemma_line_start_before(b, i);
                lemma_find_byte(b, CR, j);
                let e = find_byte(b, CR, j);
                if e >= b.len() {
                    assert(b[b.len() - 2] != CR);
                    assert(false);
                }
                assert forall|k: int| s <= k < e implies #[trigger] b[k] != CR by {
                    if k < i && b[k] == CR {
                        assert(head_pos_ok(b, k));
                        assert(b[k + 1] == LF);
                        assert(false);
                    }
                }
                assert(is_line(b, s, e));
            }
        }
    }
}

/// AUDIT 3, restated for `accepts`.
pub proof fn audit_accepts_iff_line_limits(b: Seq<u8>, m: RequestHead, limits: Limits)
    requires
        wire_request_head(b, m),
    ensures
        accepts(b, m, limits) <==> b.len() <= limits.max_head_len && m.fields.len() <= limits.max_fields
            && lines_within(b, limits.max_line_len as int),
{
    audit_line_limit_equivalence(b, m, limits.max_line_len as int);
}

// =================================================================== 4. the contract

/// "X / HTTP/1.1": the shortest request-line.
pub open spec fn min_request_line() -> Seq<u8> {
    seq![b'X', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1']
}

/// "X / HTTP/1.1 CR LF CR LF": a shortest head (16 octets).
pub open spec fn min_head() -> Seq<u8> {
    min_request_line() + crlf() + crlf()
}

pub open spec fn min_head_model() -> RequestHead {
    RequestHead { method: seq![b'X'], target: seq![b'/'], fields: Seq::empty() }
}

pub proof fn lemma_min_head_is_head()
    ensures
        wire_request_head(min_head(), min_head_model()),
        min_head().len() == 16,
{
    let m = min_head_model();
    assert(min_request_line() =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(wire_request_line(min_request_line(), m));
    assert(wire_field_lines(Seq::<u8>::empty(), m.fields));
    assert(min_head() =~= min_request_line() + crlf() + Seq::<u8>::empty() + crlf());
}

/// AUDIT 4a (non-vacuity for all sensible limits): under `limits_wf`, something is accepted.
pub proof fn audit_wf_limits_accept_min_head(limits: Limits)
    requires
        limits_wf(limits),
    ensures
        accepts(min_head(), min_head_model(), limits),
{
    lemma_min_head_is_head();
    let b = min_head();
    assert(b[12] == CR);
    assert forall|i: int, j: int| 0 <= i <= j <= b.len() && #[trigger] no_cr_lf(b.subrange(i, j)) implies j - i
        <= limits.max_line_len by {
        if j - i > 12 {
            assert(b.subrange(i, j)[12 - i] == b[12]);
        }
    }
}

/// AUDIT 4b (exactness of `limits_wf`): if `max_line_len < 12` or `max_head_len < 16`,
/// nothing at all is accepted, and Reject satisfies the contract on every buffer. For such
/// limits the "always Reject" parser is a correct implementation of the contract.
pub proof fn audit_degenerate_limits_reject_everything(buf: Seq<u8>, limits: Limits)
    requires
        limits.max_line_len < 12 || limits.max_head_len < 16,
    ensures
        forall|b: Seq<u8>, m: RequestHead| !accepts(b, m, limits),
        parse_request_head_contract(buf, limits, ParseOutcome::Reject),
{
    assert forall|b: Seq<u8>, m: RequestHead| !accepts(b, m, limits) by {
        if accepts(b, m, limits) {
            lemma_a15_request_line_bounded(b, m, limits);
        }
    }
}

/// AUDIT 4c: under `limits_wf` the "always Reject" parser violates the contract (already on
/// the empty buffer, where Incomplete is the only correct answer).
pub proof fn audit_always_reject_excluded(limits: Limits)
    requires
        limits_wf(limits),
    ensures
        !parse_request_head_contract(Seq::<u8>::empty(), limits, ParseOutcome::Reject),
        parse_request_head_contract(Seq::<u8>::empty(), limits, ParseOutcome::Incomplete),
        forall|head: RequestHead, consumed: nat|
            !#[trigger] parse_request_head_contract(
                Seq::<u8>::empty(),
                limits,
                ParseOutcome::Complete { head, consumed },
            ),
{
    audit_wf_limits_accept_min_head(limits);
    let e = Seq::<u8>::empty();
    let ext = min_head();
    assert((e + ext).subrange(0, 16) =~= min_head());
    assert(accepts((e + ext).subrange(0, 16), min_head_model(), limits));
    assert(has_accepted_prefix(e + ext, limits));
    assert forall|n: int, m: RequestHead| 0 <= n <= e.len() implies !#[trigger] accepts(e.subrange(0, n), m, limits) by {
        if accepts(e.subrange(0, n), m, limits) {
            lemma_head_anatomy(e.subrange(0, n), m);
        }
    }
    assert forall|head: RequestHead, consumed: nat|
        !#[trigger] parse_request_head_contract(e, limits, ParseOutcome::Complete { head, consumed }) by {
        if parse_request_head_contract(e, limits, ParseOutcome::Complete { head, consumed }) {
            assert(accepts(e.subrange(0, consumed as int), head, limits));
        }
    }
}

/// AUDIT 4d: the "always Incomplete" and "never Complete" parsers violate the contract: on a
/// buffer with an accepted prefix, neither Incomplete nor Reject is allowed.
pub proof fn audit_must_complete(buf: Seq<u8>, limits: Limits)
    requires
        has_accepted_prefix(buf, limits),
    ensures
        !parse_request_head_contract(buf, limits, ParseOutcome::Incomplete),
        !parse_request_head_contract(buf, limits, ParseOutcome::Reject),
{
    assert(buf + Seq::<u8>::empty() =~= buf);
}

/// AUDIT 4e ("Complete with a wrong `consumed`" is excluded): two Complete answers for the
/// same buffer consume the same number of octets. (That they also carry the same head is
/// `thm_unambiguous`; see audit_complete_head_unique below.)
pub proof fn audit_complete_consumed_unique(
    buf: Seq<u8>,
    limits: Limits,
    h1: RequestHead,
    c1: nat,
    h2: RequestHead,
    c2: nat,
)
    requires
        parse_request_head_contract(buf, limits, ParseOutcome::Complete { head: h1, consumed: c1 }),
        parse_request_head_contract(buf, limits, ParseOutcome::Complete { head: h2, consumed: c2 }),
    ensures
        c1 == c2,
{
    if c1 <= c2 {
        lemma_stream_boundary_unique(buf, c1 as int, h1, c2 as int, h2);
    } else {
        lemma_stream_boundary_unique(buf, c2 as int, h2, c1 as int, h1);
    }
}

/// AUDIT 4f (what D-017 permits): on input that is already doomed (first octet is not a
/// tchar, e.g. NUL) and shorter than `max_head_len`, BOTH Incomplete and Reject satisfy the
/// contract. A conforming parser may therefore keep buffering garbage up to
/// `max_head_len - 1` octets before it rejects; the contract has no promptness clause.
pub proof fn audit_d017_lazy_parser_allowed(buf: Seq<u8>, limits: Limits)
    requires
        0 < buf.len() < limits.max_head_len,
        !is_tchar(buf[0]),
    ensures
        parse_request_head_contract(buf, limits, ParseOutcome::Incomplete),
        parse_request_head_contract(buf, limits, ParseOutcome::Reject),
{
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
        if has_accepted_prefix(buf + ext, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
            let p = (buf + ext).subrange(0, n);
            lemma_head_anatomy(p, m);
            assert(p[0] == buf[0]);
        }
    }
    assert(buf + Seq::<u8>::empty() =~= buf);
}

/// AUDIT 4g (the body of `thm_contract_exhaustive`, proved independently): for every
/// buffer and all limits, wf or not, some outcome satisfies the contract.
pub proof fn audit_contract_exhaustive(buf: Seq<u8>, limits: Limits)
    ensures
        contract_satisfiable(buf, limits),
{
    if has_accepted_prefix(buf, limits) {
        let (n, m) = choose|n: int, m: RequestHead|
            0 <= n <= buf.len() && #[trigger] accepts(buf.subrange(0, n), m, limits);
        assert(parse_request_head_contract(buf, limits, ParseOutcome::Complete { head: m, consumed: n as nat }));
    } else if buf.len() < limits.max_head_len {
        assert(parse_request_head_contract(buf, limits, ParseOutcome::Incomplete));
    } else {
        lemma_a15_full_buffer_must_reject(buf, limits, ParseOutcome::Reject);
        assert(parse_request_head_contract(buf, limits, ParseOutcome::Reject));
    }
}

/// AUDIT 4h (the body of `thm_contract_stable`, proved independently).
pub proof fn audit_contract_stable(buf: Seq<u8>, ext: Seq<u8>, limits: Limits, out: ParseOutcome)
    requires
        parse_request_head_contract(buf, limits, out),
        out != ParseOutcome::Incomplete,
    ensures
        parse_request_head_contract(buf + ext, limits, out),
{
    match out {
        ParseOutcome::Complete { head, consumed } => {
            assert((buf + ext).subrange(0, consumed as int) =~= buf.subrange(0, consumed as int));
        },
        ParseOutcome::Incomplete => {},
        ParseOutcome::Reject => {
            assert forall|e2: Seq<u8>| !#[trigger] has_accepted_prefix((buf + ext) + e2, limits) by {
                assert((buf + ext) + e2 =~= buf + (ext + e2));
            }
        },
    }
}

/// AUDIT 4i: once Reject is a correct answer, Complete is never a correct answer for any
/// continuation of the buffer (a rejected connection cannot be "revived" by more octets).
pub proof fn audit_reject_is_final(buf: Seq<u8>, ext: Seq<u8>, limits: Limits, head: RequestHead, consumed: nat)
    requires
        parse_request_head_contract(buf, limits, ParseOutcome::Reject),
    ensures
        !parse_request_head_contract(buf + ext, limits, ParseOutcome::Complete { head, consumed }),
{
    if parse_request_head_contract(buf + ext, limits, ParseOutcome::Complete { head, consumed }) {
        assert(accepts((buf + ext).subrange(0, consumed as int), head, limits));
        assert(has_accepted_prefix(buf + ext, limits));
    }
}

// =================================================================== 5. witnesses, serializer

pub proof fn lemma_field_line_intro(name: Seq<u8>, ows1: Seq<u8>, value: Seq<u8>, ows2: Seq<u8>)
    requires
        is_token(name),
        is_field_value(value),
        is_ows(ows1),
        is_ows(ows2),
    ensures
        wire_field_line(name + seq![COLON] + ows1 + value + ows2, Field { name, value }),
{
}

pub proof fn lemma_field_lines_cons(line: Seq<u8>, f: Field, rest: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_line(line, f),
        wire_field_lines(rest, fields),
    ensures
        wire_field_lines(line + crlf() + rest, seq![f] + fields),
{
    let fs = seq![f] + fields;
    assert(fs[0] == f);
    assert(fs.drop_first() =~= fields);
    let bytes = line + crlf() + rest;
    assert(bytes == line + crlf() + rest && wire_field_line(line, fs[0]) && wire_field_lines(rest, fs.drop_first()));
}

/// "Host"
pub open spec fn w_host() -> Seq<u8> {
    seq![b'H', b'o', b's', b't']
}

/// The field block  "Host:<HT><SP>a<SP><HT><CR><LF>X:<CR><LF>"
pub open spec fn w_ows_fields_bytes() -> Seq<u8> {
    (w_host() + seq![COLON] + seq![HTAB, SP] + seq![b'a'] + seq![SP, HTAB]) + crlf() + ((seq![b'X'] + seq![COLON]
        + Seq::<u8>::empty() + Seq::<u8>::empty() + Seq::<u8>::empty()) + crlf() + Seq::<u8>::empty())
}

pub open spec fn w_ows_model() -> RequestHead {
    RequestHead {
        method: s_get(),
        target: s_slash(),
        fields: seq![Field { name: w_host(), value: seq![b'a'] }] + (seq![
            Field { name: seq![b'X'], value: Seq::<u8>::empty() },
        ] + Seq::<Field>::empty()),
    }
}

/// AUDIT 5a (non-vacuity, whole head, OWS variants, two fields, empty value):
///   "GET / HTTP/1.1<CR><LF>Host:<HT><SP>a<SP><HT><CR><LF>X:<CR><LF><CR><LF>"
/// is a head spelling { GET, /, [(Host, "a"), (X, "")] }; it is 34 octets long.
pub proof fn witness_head_with_ows_variants()
    ensures
        wire_request_head(s_request_line() + crlf() + w_ows_fields_bytes() + crlf(), w_ows_model()),
        w_ows_model().fields.len() == 2,
        w_ows_model().fields[0].value == seq![b'a'],
        w_ows_model().fields[1].value.len() == 0,
        (s_request_line() + crlf() + w_ows_fields_bytes() + crlf()).len() == 34,
{
    let m = w_ows_model();
    let e = Seq::<u8>::empty();
    assert(is_token(w_host()));
    assert(is_token(seq![b'X']));
    assert(is_field_value(seq![b'a']));
    assert(is_field_value(e));
    assert(is_ows(seq![HTAB, SP]) && is_ows(seq![SP, HTAB]) && is_ows(e));
    lemma_field_line_intro(w_host(), seq![HTAB, SP], seq![b'a'], seq![SP, HTAB]);
    lemma_field_line_intro(seq![b'X'], e, e, e);
    let l1 = w_host() + seq![COLON] + seq![HTAB, SP] + seq![b'a'] + seq![SP, HTAB];
    let l2 = seq![b'X'] + seq![COLON] + e + e + e;
    let f1 = Field { name: w_host(), value: seq![b'a'] };
    let f2 = Field { name: seq![b'X'], value: e };
    assert(wire_field_lines(e, Seq::<Field>::empty()));
    lemma_field_lines_cons(l2, f2, e, Seq::<Field>::empty());
    lemma_field_lines_cons(l1, f1, l2 + crlf() + e, seq![f2] + Seq::<Field>::empty());
    assert(s_request_line() =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(wire_request_line(s_request_line(), m));
    assert(wire_field_lines(w_ows_fields_bytes(), m.fields));
}

/// "GET / HTTP/1.1" as a field value.
pub open spec fn w_inner_model() -> RequestHead {
    RequestHead {
        method: s_get(),
        target: s_slash(),
        fields: seq![Field { name: seq![b'X'], value: s_request_line() }] + Seq::<Field>::empty(),
    }
}

/// "GET / HTTP/1.1<CR><LF>X: GET / HTTP/1.1<CR><LF><CR><LF>"
pub open spec fn w_inner_bytes() -> Seq<u8> {
    s_request_line() + crlf() + ((seq![b'X'] + seq![COLON] + seq![SP] + s_request_line() + Seq::<u8>::empty())
        + crlf() + Seq::<u8>::empty()) + crlf()
}

/// AUDIT 5b (limit of the "no head inside a head" property). A head CAN contain another
/// head as a proper suffix:  "GET / HTTP/1.1 CRLF X: GET / HTTP/1.1 CRLF CRLF"  is a head,
/// and so are its last 18 octets  "GET / HTTP/1.1 CRLF CRLF". Harmless for a parser that
/// always starts at the first unconsumed octet; fatal for anything that would resynchronise
/// by scanning forward for something that looks like a request.
pub proof fn witness_suffix_of_head_is_head()
    ensures
        wire_request_head(w_inner_bytes(), w_inner_model()),
        w_inner_bytes().len() == 37,
        wire_request_head(
            w_inner_bytes().subrange(19, 37),
            RequestHead { method: s_get(), target: s_slash(), fields: Seq::empty() },
        ),
{
    let m = w_inner_model();
    let e = Seq::<u8>::empty();
    let v = s_request_line();
    assert(is_token(seq![b'X']));
    assert(is_field_value(v));
    assert(is_ows(seq![SP]) && is_ows(e));
    lemma_field_line_intro(seq![b'X'], seq![SP], v, e);
    let l1 = seq![b'X'] + seq![COLON] + seq![SP] + v + e;
    let f1 = Field { name: seq![b'X'], value: v };
    assert(wire_field_lines(e, Seq::<Field>::empty()));
    lemma_field_lines_cons(l1, f1, e, Seq::<Field>::empty());
    assert(s_request_line() =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(wire_request_line(s_request_line(), m));
    let fl = l1 + crlf() + e;
    assert(wire_field_lines(fl, m.fields));
    assert(w_inner_bytes() == s_request_line() + crlf() + fl + crlf());
    assert(wire_request_head(w_inner_bytes(), m));
    pos_no_fields();
    assert(w_inner_bytes().len() == 37);
    assert(w_inner_bytes().subrange(19, 37) =~= s_request_line() + crlf() + crlf());
}

/// AUDIT 5c (D-009: what the lexical request-target can carry). The target may itself
/// look like a version or contain "#", "?", "@", "//": e.g.
///   "GET /HTTP/1.1 HTTP/1.1 CRLF CRLF"  and  "GET #?@// HTTP/1.1 CRLF CRLF"  are heads.
/// (The head boundary is not affected: see lemma_request_line_two_sp.)
pub proof fn witness_odd_targets_accepted()
    ensures
        wire_request_head(
            seq![b'G', b'E', b'T', b' ', b'/', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', b' ']
                + http_version_1_1() + crlf() + crlf(),
            RequestHead {
                method: s_get(),
                target: seq![b'/', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'],
                fields: Seq::empty(),
            },
        ),
        wire_request_head(
            seq![b'G', b'E', b'T', b' ', b'#', b'?', b'@', b'/', b'/', b' '] + http_version_1_1() + crlf() + crlf(),
            RequestHead { method: s_get(), target: seq![b'#', b'?', b'@', b'/', b'/'], fields: Seq::empty() },
        ),
{
    let e = Seq::<u8>::empty();
    let t1 = seq![b'/', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'];
    let m1 = RequestHead { method: s_get(), target: t1, fields: Seq::<Field>::empty() };
    let r1 = seq![b'G', b'E', b'T', b' ', b'/', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', b' ']
        + http_version_1_1();
    assert(r1 =~= m1.method + seq![SP] + m1.target + seq![SP] + http_version_1_1());
    assert(is_request_target(t1));
    assert(wire_request_line(r1, m1));
    assert(wire_field_lines(e, m1.fields));
    assert(r1 + crlf() + crlf() =~= r1 + crlf() + e + crlf());
    let t2 = seq![b'#', b'?', b'@', b'/', b'/'];
    let m2 = RequestHead { method: s_get(), target: t2, fields: Seq::<Field>::empty() };
    let r2 = seq![b'G', b'E', b'T', b' ', b'#', b'?', b'@', b'/', b'/', b' '] + http_version_1_1();
    assert(r2 =~= m2.method + seq![SP] + m2.target + seq![SP] + http_version_1_1());
    assert(is_request_target(t2));
    assert(wire_request_line(r2, m2));
    assert(wire_field_lines(e, m2.fields));
    assert(r2 + crlf() + crlf() =~= r2 + crlf() + e + crlf());
}

pub proof fn lemma_serialize_fields_wire(fields: Seq<Field>)
    requires
        forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i]),
    ensures
        wire_field_lines(serialize_fields(fields), fields),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let f = fields[0];
        let e = Seq::<u8>::empty();
        let rest = serialize_fields(fields.drop_first());
        assert forall|i: int| 0 <= i < fields.drop_first().len() implies valid_field(
            #[trigger] fields.drop_first()[i],
        ) by {
            assert(fields.drop_first()[i] == fields[i + 1]);
        }
        lemma_serialize_fields_wire(fields.drop_first());
        assert(is_ows(seq![SP]) && is_ows(e));
        lemma_field_line_intro(f.name, seq![SP], f.value, e);
        let line = f.name + seq![COLON] + seq![SP] + f.value + e;
        assert(serialize_field(f) =~= line + crlf());
        let bytes = serialize_fields(fields);
        assert(bytes =~= line + crlf() + rest);
        assert(bytes == line + crlf() + rest && wire_field_line(line, fields[0]) && wire_field_lines(
            rest,
            fields.drop_first(),
        ));
    }
}

/// AUDIT 5d (the body of `thm_serialize_correct`, proved independently).
pub proof fn audit_serialize_correct(m: RequestHead)
    requires
        valid_request_head(m),
    ensures
        wire_request_head(serialize_request_head(m), m),
{
    lemma_serialize_fields_wire(m.fields);
    let rl = m.method + seq![SP] + m.target + seq![SP] + http_version_1_1();
    assert(wire_request_line(rl, m));
    assert(serialize_request_head(m) == rl + crlf() + serialize_fields(m.fields) + crlf());
}

/// AUDIT 5e (what a downstream parser, strict or lenient, sees). The emitted head of any
/// well-formed `m` obeys the full line discipline: only CRLF line ends (no bare CR, no
/// bare LF), no CTL but HTAB, no DEL, exactly two SP and no HTAB in the request-line, every
/// later line starts with a tchar run directly followed by ":", so no obs-fold, no
/// whitespace-preceded line, no whitespace before a colon; CR LF CR LF only at the end.
/// A recipient that also accepts bare LF, bare CR, obs-fold or "name :" has nothing to
/// apply that leniency to.
pub proof fn audit_serialized_head_discipline(m: RequestHead)
    requires
        valid_request_head(m),
    ensures
        head_props(serialize_request_head(m)),
        request_line_at(serialize_request_head(m), m),
        forall|i: int|
            0 <= i && i + 4 < serialize_request_head(m).len() ==> !(#[trigger] serialize_request_head(m)[i] == CR
                && serialize_request_head(m)[i + 1] == LF && serialize_request_head(m)[i + 2] == CR
                && serialize_request_head(m)[i + 3] == LF),
{
    audit_serialize_correct(m);
    let b = serialize_request_head(m);
    lemma_head_anatomy(b, m);
    assert forall|i: int| 0 <= i && i + 4 < b.len() implies !(#[trigger] b[i] == CR && b[i + 1] == LF && b[i + 2]
        == CR && b[i + 3] == LF) by {
        if b[i] == CR && b[i + 1] == LF && b[i + 2] == CR && b[i + 3] == LF {
            lemma_crlfcrlf_only_at_end(b, m, i);
        }
    }
}

/// AUDIT 5f (D-014): the canonical spelling of an empty-valued field is  name ":" SP CRLF,
/// i.e. it ends with a space before the CRLF.
pub proof fn audit_empty_value_spelling(name: Seq<u8>)
    ensures
        serialize_field(Field { name, value: Seq::empty() }) =~= name + seq![COLON, SP, CR, LF],
{
}

/// { GET, /, [(X, "a<CR><LF>Y: b")] }: NOT well-formed (CR LF inside a value).
pub open spec fn w_inject_bad() -> RequestHead {
    RequestHead {
        method: s_get(),
        target: s_slash(),
        fields: seq![Field { name: seq![b'X'], value: seq![b'a', 13u8, 10u8, b'Y', b':', b' ', b'b'] }],
    }
}

/// { GET, /, [(X, "a"), (Y, "b")] }: well-formed.
pub open spec fn w_inject_good() -> RequestHead {
    RequestHead {
        method: s_get(),
        target: s_slash(),
        fields: seq![Field { name: seq![b'X'], value: seq![b'a'] }, Field { name: seq![b'Y'], value: seq![b'b'] }],
    }
}

/// AUDIT 5g (the serializer is only safe on well-formed heads). `serialize_request_head` is
/// total: fed an abstract head that is not `valid_request_head`, it emits octets all the
/// same, and those octets can be a perfectly good head of a DIFFERENT message. Here a
/// one-field head whose value contains CR LF serializes to exactly the octets of a
/// two-field head (header injection). Every exec caller of the serializer must therefore
/// establish `valid_request_head` of what it passes; the spec function gives no protection.
pub proof fn witness_serialize_of_invalid_head_injects_a_field()
    ensures
        !valid_request_head(w_inject_bad()),
        valid_request_head(w_inject_good()),
        w_inject_bad().fields.len() == 1 && w_inject_good().fields.len() == 2,
        serialize_request_head(w_inject_bad()) == serialize_request_head(w_inject_good()),
        wire_request_head(serialize_request_head(w_inject_bad()), w_inject_good()),
{
    let bad = w_inject_bad();
    let good = w_inject_good();
    let e = Seq::<Field>::empty();
    assert(bad.fields[0].value[1] == 13u8);
    assert(!is_field_value(bad.fields[0].value));
    assert(!valid_field(bad.fields[0]));
    assert(is_token(seq![b'X']) && is_token(seq![b'Y']));
    assert(is_field_value(seq![b'a']) && is_field_value(seq![b'b']));
    assert(is_token(s_get()) && is_request_target(s_slash()));
    assert(valid_request_head(good));
    assert(bad.fields.drop_first() =~= e);
    assert(serialize_fields(e) =~= Seq::<u8>::empty());
    assert(serialize_fields(bad.fields) =~= serialize_field(bad.fields[0]));
    let g1 = good.fields.drop_first();
    assert(g1 =~= seq![good.fields[1]]);
    assert(g1.drop_first() =~= e);
    assert(serialize_fields(g1) =~= serialize_field(good.fields[1]));
    assert(serialize_fields(good.fields) =~= serialize_field(good.fields[0]) + serialize_field(good.fields[1]));
    assert(serialize_field(bad.fields[0]) =~= serialize_field(good.fields[0]) + serialize_field(good.fields[1]));
    assert(serialize_fields(bad.fields) =~= serialize_fields(good.fields));
    audit_serialize_correct(good);
}

// =================================================================== 6. theorem statements

/// Independent proofs of seven statements of spec/theorems.rs. NOT proved here:
/// thm_unambiguous, thm_parse_of_serialize, thm_serialize_fixed_point,
/// thm_serialize_injective, thm_contract_deterministic (all need uniqueness of the parse).
pub proof fn audit_theorem_statements_provable()
    ensures
        thm_wire_implies_valid(),
        thm_prefix_free(),
        thm_serialize_correct(),
        thm_roundtrip(),
        thm_no_ctl_bytes(),
        thm_no_bare_cr_lf(),
        thm_contract_exhaustive(),
        thm_contract_stable(),
{
    assert forall|b: Seq<u8>, m: RequestHead| #[trigger] wire_request_head(b, m) implies valid_request_head(m) by {
        lemma_wire_implies_valid(b, m);
    }
    assert forall|b1: Seq<u8>, m1: RequestHead, b2: Seq<u8>, m2: RequestHead|
        #[trigger] wire_request_head(b1, m1) && #[trigger] wire_request_head(b2, m2) && b1.is_prefix_of(
            b2,
        ) implies b1 == b2 by {
        lemma_prefix_free(b1, m1, b2, m2);
    }
    assert forall|m: RequestHead| valid_request_head(m) implies wire_request_head(
        #[trigger] serialize_request_head(m),
        m,
    ) by {
        audit_serialize_correct(m);
    }
    assert forall|b: Seq<u8>, m: RequestHead| #[trigger] wire_request_head(b, m) implies wire_request_head(
        serialize_request_head(m),
        m,
    ) by {
        lemma_wire_implies_valid(b, m);
        audit_serialize_correct(m);
    }
    assert forall|b: Seq<u8>, m: RequestHead, i: int| #[trigger]
        wire_request_head(b, m) && 0 <= i < b.len() implies ((#[trigger] b[i]) >= 0x20 && b[i] != 0x7F) || b[i]
        == HTAB || b[i] == CR || b[i] == LF by {
        lemma_a12_no_ctl(b, m, i);
    }
    assert forall|b: Seq<u8>, m: RequestHead, i: int| #[trigger]
        wire_request_head(b, m) && 0 <= i < b.len() implies {
        &&& (#[trigger] b[i]) == CR ==> i + 1 < b.len() && b[i + 1] == LF
        &&& b[i] == LF ==> i >= 1 && b[i - 1] == CR
    } by {
        lemma_a11_no_bare_cr_lf(b, m, i);
    }
    assert forall|buf: Seq<u8>, limits: Limits| #[trigger] contract_satisfiable(buf, limits) by {
        audit_contract_exhaustive(buf, limits);
    }
    assert forall|buf: Seq<u8>, ext: Seq<u8>, limits: Limits, out: ParseOutcome| #[trigger]
        parse_request_head_contract(buf, limits, out) && out != ParseOutcome::Incomplete implies #[trigger]
        parse_request_head_contract(buf + ext, limits, out) by {
        audit_contract_stable(buf, ext, limits, out);
    }
}

} // verus!
