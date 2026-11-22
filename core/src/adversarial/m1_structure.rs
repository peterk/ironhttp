//! Byte-level anatomy of every octet string accepted by `wire_request_head`.
//!
//! Everything here is derived from core/src/spec only (grammar.rs, chars.rs, message.rs).
//! The central result is `lemma_head_anatomy`: a head has the request-line shape
//! `request_line_at` and the line discipline `head_props`. The attack lemmas in
//! m1_attacks.rs and the audit lemmas in m1_audit.rs are corollaries.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;

verus! {

/// The octets that may occur anywhere in a head: no CTL except HTAB, CR, LF; no DEL.
pub open spec fn byte_ok(x: u8) -> bool {
    (x >= 0x20 && x != 0x7F) || x == HTAB || x == CR || x == LF
}

/// The octets that may occur inside a line: as `byte_ok`, minus CR and LF.
pub open spec fn line_byte(x: u8) -> bool {
    (x >= 0x20 && x != 0x7F) || x == HTAB
}

/// Position `i` is the first octet of a line: the start of the string or just after an LF.
pub open spec fn is_line_start(s: Seq<u8>, i: int) -> bool {
    0 <= i < s.len() && (i == 0 || s[i - 1] == LF)
}

/// Octets `i..c` of `s` are one or more tchar and octet `c` is a colon.
pub open spec fn name_at(s: Seq<u8>, i: int, c: int) -> bool {
    0 <= i < c < s.len() && s[c] == COLON && forall|k: int| i <= k < c ==> is_tchar(#[trigger] s[k])
}

/// A non-empty token directly followed by a colon starts at position `i`.
pub open spec fn has_name_at(s: Seq<u8>, i: int) -> bool {
    exists|c: int| name_at(s, i, c)
}

/// Local rules at position `i` of a `*( field-line CRLF )` block: the octet is allowed;
/// a CR is followed by LF; an LF is preceded by CR and followed by the end or a tchar.
pub open spec fn fl_pos_ok(s: Seq<u8>, i: int) -> bool {
    &&& byte_ok(s[i])
    &&& s[i] == CR ==> i + 1 < s.len() && s[i + 1] == LF
    &&& s[i] == LF ==> i >= 1 && s[i - 1] == CR && (i + 1 == s.len() || is_tchar(s[i + 1]))
}

/// Line discipline of a `*( field-line CRLF )` block.
pub open spec fn fl_props(s: Seq<u8>) -> bool {
    &&& s.len() == 0 || (s.len() >= 4 && is_tchar(s[0]) && s[s.len() - 2] == CR && s[s.len() - 1] == LF)
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] fl_pos_ok(s, i)
    &&& forall|i: int| #[trigger] is_line_start(s, i) ==> has_name_at(s, i)
}

/// Local rules at position `i` of a head: the octet is allowed (no CTL but HTAB/CR/LF, no
/// DEL); a CR is followed by LF; an LF is preceded by CR and followed by the end of the
/// head, by a tchar (start of a field line), or by the final CR LF.
pub open spec fn head_pos_ok(b: Seq<u8>, i: int) -> bool {
    &&& byte_ok(b[i])
    &&& b[i] == CR ==> i + 1 < b.len() && b[i + 1] == LF
    &&& b[i] == LF ==> i >= 1 && b[i - 1] == CR && (i + 1 == b.len() || is_tchar(b[i + 1]) || (i + 3 == b.len()
        && b[i + 1] == CR))
}

/// Line discipline of a whole head.
pub open spec fn head_props(b: Seq<u8>) -> bool {
    &&& b.len() >= 16
    &&& is_tchar(b[0])
    &&& b[b.len() - 4] == CR && b[b.len() - 3] == LF && b[b.len() - 2] == CR && b[b.len() - 1] == LF
    &&& forall|i: int| 0 <= i < b.len() ==> #[trigger] head_pos_ok(b, i)
    &&& forall|i: int| #[trigger] is_line_start(b, i) && i > 0 ==> i + 2 == b.len() || has_name_at(b, i)
}

/// Shape of the first line of a head spelling `m`, and where the field block sits.
/// p = index of the first SP, q = index of the second SP, e = index of the first CR.
pub open spec fn request_line_at(b: Seq<u8>, m: RequestHead) -> bool {
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    let e = q + 9;
    &&& p >= 1
    &&& q >= p + 2
    &&& b.len() >= e + 4
    &&& b.subrange(0, p) == m.method
    &&& b[p] == SP
    &&& b.subrange(p + 1, q) == m.target
    &&& b[q] == SP
    &&& b.subrange(q + 1, e) == http_version_1_1()
    &&& b[e] == CR
    &&& b[e + 1] == LF
    &&& forall|k: int| 0 <= k < p ==> is_tchar(#[trigger] b[k])
    &&& forall|k: int| p < k < q ==> is_vchar(#[trigger] b[k])
    &&& forall|k: int|
        0 <= k < e ==> (#[trigger] b[k]) != CR && b[k] != LF && b[k] != HTAB && line_byte(b[k]) && (b[k] == SP ==> k
            == p || k == q)
    &&& wire_field_lines(b.subrange(e + 2, b.len() - 2), m.fields)
    &&& (m.fields.len() == 0 <==> b.len() == e + 4)
}

/// One field line: the name is a prefix, the colon follows it directly, and no octet of
/// the line is CR, LF, a CTL other than HTAB, or DEL.
pub proof fn lemma_field_line_bytes(line: Seq<u8>, f: Field)
    requires
        wire_field_line(line, f),
    ensures
        f.name.len() >= 1,
        line.len() >= f.name.len() + 1,
        line.subrange(0, f.name.len() as int) == f.name,
        name_at(line + crlf(), 0, f.name.len() as int),
        forall|k: int| 0 <= k < line.len() ==> line_byte(#[trigger] line[k]),
{
    let (o1, o2) = choose|o1: Seq<u8>, o2: Seq<u8>|
        #[trigger] is_ows(o1) && #[trigger] is_ows(o2) && line == f.name + seq![COLON] + o1 + f.value + o2;
    let n = f.name.len() as int;
    let a = n + 1 + o1.len();
    let c = a + f.value.len();
    assert(line.len() == c + o2.len());
    assert forall|k: int| 0 <= k < line.len() implies line_byte(#[trigger] line[k]) by {
        if k < n {
            assert(line[k] == f.name[k]);
        } else if k == n {
            assert(line[k] == COLON);
        } else if k < a {
            assert(line[k] == o1[k - n - 1]);
        } else if k < c {
            assert(line[k] == f.value[k - a]);
        } else {
            assert(line[k] == o2[k - c]);
        }
    }
    assert(line[n] == COLON);
    assert forall|k: int| 0 <= k < n implies #[trigger] line[k] == f.name[k] by {}
    assert(line.subrange(0, n) =~= f.name);
    let s = line + crlf();
    assert(s[n] == line[n]);
    assert forall|k: int| 0 <= k < n implies is_tchar(#[trigger] s[k]) by {
        assert(s[k] == f.name[k]);
    }
}

/// `name_at` survives embedding `s` into `b` at offset `off`.
pub proof fn lemma_name_at_shift(s: Seq<u8>, i: int, c: int, b: Seq<u8>, off: int)
    requires
        name_at(s, i, c),
        off >= 0,
        b.len() >= s.len() + off,
        forall|k: int| 0 <= k < s.len() ==> b[k + off] == #[trigger] s[k],
    ensures
        name_at(b, i + off, c + off),
{
    assert(b[c + off] == s[c]);
    assert forall|k: int| i + off <= k < c + off implies is_tchar(#[trigger] b[k]) by {
        assert(b[(k - off) + off] == s[k - off]);
    }
}

/// Every `*( field-line CRLF )` block obeys `fl_props`.
pub proof fn lemma_field_lines_props(fl: Seq<u8>, fields: Seq<Field>)
    requires
        wire_field_lines(fl, fields),
    ensures
        fl_props(fl),
        fields.len() == 0 <==> fl.len() == 0,
    decreases fields.len(),
{
    if fields.len() == 0 {
        assert forall|i: int| #[trigger] is_line_start(fl, i) implies has_name_at(fl, i) by {}
    } else {
        let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fields[0]) && wire_field_lines(
                rest,
                fields.drop_first(),
            );
        lemma_field_line_bytes(line, fields[0]);
        lemma_field_lines_props(rest, fields.drop_first());
        let n = fields[0].name.len() as int;
        let ll = line.len() as int;
        let off = ll + 2;
        assert(fl.len() == off + rest.len());
        assert forall|k: int| 0 <= k < ll implies fl[k] == line[k] by {}
        assert(fl[ll] == CR);
        assert(fl[ll + 1] == LF);
        assert forall|k: int| 0 <= k < rest.len() implies fl[k + off] == #[trigger] rest[k] by {}
        assert(line.subrange(0, n)[0] == line[0]);
        assert(is_tchar(fl[0]));
        if rest.len() > 0 {
            assert(fl[fl.len() - 2] == rest[rest.len() - 2]);
            assert(fl[fl.len() - 1] == rest[rest.len() - 1]);
        }
        assert forall|i: int| 0 <= i < fl.len() implies #[trigger] fl_pos_ok(fl, i) by {
            if i < ll {
                assert(line_byte(line[i]));
            } else if i == ll {
            } else if i == ll + 1 {
                if rest.len() > 0 {
                    assert(fl[0 + off] == rest[0]);
                }
            } else {
                let j = i - off;
                assert(fl_pos_ok(rest, j));
                assert(fl[j + off] == rest[j]);
                if j >= 1 {
                    assert(fl[(j - 1) + off] == rest[j - 1]);
                }
                if j + 1 < rest.len() {
                    assert(fl[(j + 1) + off] == rest[j + 1]);
                }
            }
        }
        assert forall|i: int| #[trigger] is_line_start(fl, i) implies has_name_at(fl, i) by {
            if i == 0 {
                let s = line + crlf();
                assert(name_at(s, 0, n));
                assert forall|k: int| 0 <= k < s.len() implies fl[k + 0] == #[trigger] s[k] by {}
                lemma_name_at_shift(s, 0, n, fl, 0);
                assert(name_at(fl, 0, n));
            } else if i < off {
                if i - 1 < ll {
                    assert(line_byte(line[i - 1]));
                }
            } else {
                let j = i - off;
                if j > 0 {
                    assert(fl[(j - 1) + off] == rest[j - 1]);
                }
                assert(is_line_start(rest, j));
                let c = choose|c: int| name_at(rest, j, c);
                lemma_name_at_shift(rest, j, c, fl, off);
                assert(name_at(fl, i, c + off));
            }
        }
    }
}

/// Raw layout of a head spelling `m`: where each grammar element sits in `b`.
pub open spec fn head_layout(b: Seq<u8>, m: RequestHead) -> bool {
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    let e = q + 9;
    let ver = http_version_1_1();
    &&& is_token(m.method)
    &&& is_request_target(m.target)
    &&& b.len() >= e + 4
    &&& forall|k: int| 0 <= k < p ==> #[trigger] b[k] == m.method[k]
    &&& b[p] == SP
    &&& forall|k: int| p < k < q ==> #[trigger] b[k] == m.target[k - p - 1]
    &&& b[q] == SP
    &&& forall|k: int| q < k < e ==> #[trigger] b[k] == ver[k - q - 1]
    &&& b[e] == CR
    &&& b[e + 1] == LF
    &&& b[b.len() - 2] == CR
    &&& b[b.len() - 1] == LF
    &&& wire_field_lines(b.subrange(e + 2, b.len() - 2), m.fields)
}

pub proof fn lemma_head_layout(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        head_layout(b, m),
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m) && #[trigger] wire_field_lines(
            fl,
            m.fields,
        );
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    let e = q + 9;
    let ver = http_version_1_1();
    assert(ver.len() == 8);
    assert(rl.len() == e);
    assert(b.len() == e + 4 + fl.len());
    assert(b.subrange(0, e) =~= rl);
    assert(b.subrange(e + 2, b.len() - 2) =~= fl);
    assert(b[e] == CR);
    assert(b[e + 1] == LF);
    assert(b[b.len() - 2] == CR);
    assert(b[b.len() - 1] == LF);
    assert forall|k: int| 0 <= k < p implies #[trigger] b[k] == m.method[k] by {
        assert(b[k] == rl[k]);
    }
    assert(b[p] == rl[p]);
    assert forall|k: int| p < k < q implies #[trigger] b[k] == m.target[k - p - 1] by {
        assert(b[k] == rl[k]);
    }
    assert(b[q] == rl[q]);
    assert forall|k: int| q < k < e implies #[trigger] b[k] == ver[k - q - 1] by {
        assert(b[k] == rl[k]);
    }
}

pub proof fn lemma_layout_request_line(b: Seq<u8>, m: RequestHead)
    requires
        head_layout(b, m),
    ensures
        request_line_at(b, m),
{
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    let e = q + 9;
    let ver = http_version_1_1();
    assert(ver.len() == 8);
    assert(b.subrange(0, p) =~= m.method);
    assert(b.subrange(p + 1, q) =~= m.target);
    assert(b.subrange(q + 1, e) =~= ver);
    assert forall|k: int| 0 <= k < p implies is_tchar(#[trigger] b[k]) by {
        assert(b[k] == m.method[k]);
    }
    assert forall|k: int| p < k < q implies is_vchar(#[trigger] b[k]) by {
        assert(b[k] == m.target[k - p - 1]);
    }
    assert forall|k: int| 0 <= k < e implies (#[trigger] b[k]) != CR && b[k] != LF && b[k] != HTAB && line_byte(
        b[k],
    ) && (b[k] == SP ==> k == p || k == q) by {
        if k < p {
            assert(b[k] == m.method[k]);
        } else if k == p {
        } else if k < q {
            assert(b[k] == m.target[k - p - 1]);
        } else if k == q {
        } else {
            assert(b[k] == ver[k - q - 1]);
        }
    }
    lemma_field_lines_props(b.subrange(e + 2, b.len() - 2), m.fields);
}

pub proof fn lemma_layout_head_props(b: Seq<u8>, m: RequestHead)
    requires
        head_layout(b, m),
        request_line_at(b, m),
    ensures
        head_props(b),
{
    let p = m.method.len() as int;
    let q = p + 1 + m.target.len();
    let e = q + 9;
    let off = e + 2;
    let fl = b.subrange(off, b.len() - 2);
    let ff = fl.len() as int;
    lemma_field_lines_props(fl, m.fields);
    assert(b.len() == e + 4 + ff);
    assert(is_tchar(b[0]));
    assert(b.len() >= 16);
    if ff > 0 {
        assert(fl[ff - 2] == b[ff - 2 + off]);
        assert(fl[ff - 1] == b[ff - 1 + off]);
    }
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] head_pos_ok(b, i) by {
        if i < e {
            assert(line_byte(b[i]));
        } else if i == e {
        } else if i == e + 1 {
            if ff > 0 {
                assert(fl[0] == b[0 + off]);
            }
        } else if i < off + ff {
            let j = i - off;
            assert(fl_pos_ok(fl, j));
            assert(fl[j] == b[j + off]);
            if j >= 1 {
                assert(fl[j - 1] == b[j - 1 + off]);
            }
            if j + 1 < ff {
                assert(fl[j + 1] == b[j + 1 + off]);
            }
        } else {
        }
    }
    assert forall|i: int| #[trigger] is_line_start(b, i) && i > 0 implies i + 2 == b.len() || has_name_at(b, i) by {
        if i - 1 < e {
            assert(line_byte(b[i - 1]));
        } else if i < off {
        } else if i < off + ff {
            let j = i - off;
            if j > 0 {
                assert(fl[j - 1] == b[j - 1 + off]);
            }
            assert(is_line_start(fl, j));
            let c = choose|c: int| name_at(fl, j, c);
            assert forall|k: int| 0 <= k < fl.len() implies b[k + off] == #[trigger] fl[k] by {}
            lemma_name_at_shift(fl, j, c, b, off);
            assert(name_at(b, i, c + off));
        } else {
        }
    }
}

/// THE STRUCTURE LEMMA. Every head has the request-line shape and the line discipline.
pub proof fn lemma_head_anatomy(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        request_line_at(b, m),
        head_props(b),
{
    lemma_head_layout(b, m);
    lemma_layout_request_line(b, m);
    lemma_layout_head_props(b, m);
}

/// First index in `lo..hi` holding octet `x`, or `hi` if there is none. Computable; written
/// as divide-and-conquer so that evaluating it on a literal needs only logarithmic depth.
pub open spec fn find_byte_in(s: Seq<u8>, x: u8, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo {
        hi
    } else if hi == lo + 1 {
        if s[lo] == x {
            lo
        } else {
            hi
        }
    } else {
        let mid = lo + (hi - lo) / 2;
        let r = find_byte_in(s, x, lo, mid);
        if r < mid {
            r
        } else {
            find_byte_in(s, x, mid, hi)
        }
    }
}

/// First index >= i holding octet `x`, or `s.len()` if there is none.
pub open spec fn find_byte(s: Seq<u8>, x: u8, i: int) -> int {
    find_byte_in(s, x, i, s.len() as int)
}

pub proof fn lemma_find_byte_in(s: Seq<u8>, x: u8, lo: int, hi: int)
    requires
        0 <= lo <= hi <= s.len(),
    ensures
        lo <= find_byte_in(s, x, lo, hi) <= hi,
        find_byte_in(s, x, lo, hi) < hi ==> s[find_byte_in(s, x, lo, hi)] == x,
        forall|k: int| lo <= k < find_byte_in(s, x, lo, hi) ==> s[k] != x,
    decreases hi - lo,
{
    if hi > lo + 1 {
        let mid = lo + (hi - lo) / 2;
        lemma_find_byte_in(s, x, lo, mid);
        lemma_find_byte_in(s, x, mid, hi);
    }
}

pub proof fn lemma_find_byte(s: Seq<u8>, x: u8, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= find_byte(s, x, i) <= s.len(),
        find_byte(s, x, i) < s.len() ==> s[find_byte(s, x, i)] == x,
        forall|k: int| i <= k < find_byte(s, x, i) ==> s[k] != x,
{
    lemma_find_byte_in(s, x, i, s.len() as int);
}

/// `e` is the index of the first CR of `b`.
pub open spec fn first_cr(b: Seq<u8>, e: int) -> bool {
    0 <= e < b.len() && b[e] == CR && forall|k: int| 0 <= k < e ==> b[k] != CR
}

/// The first CR of a head is the end of its request-line.
pub proof fn lemma_first_cr(b: Seq<u8>, m: RequestHead, e: int)
    requires
        wire_request_head(b, m),
        first_cr(b, e),
    ensures
        e == m.method.len() + m.target.len() + 10,
{
    lemma_head_anatomy(b, m);
    let e0 = m.method.len() + m.target.len() + 10;
    if e < e0 {
        assert(b[e] != CR);
    }
}

} // verus!
