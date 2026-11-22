//! Lemmas about a single line (request-line or field-line) of the wire grammar.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;

verus! {

/// An octet that may occur inside a line: no control octet except HTAB, no DEL.
/// In particular neither CR nor LF.
pub open spec fn line_byte(b: u8) -> bool {
    (b >= 0x20 && b != 0x7F) || b == HTAB
}

/// Shape shared by every request-line and field-line: non-empty, starts with a tchar,
/// consists of line octets only.
pub open spec fn line_like(s: Seq<u8>) -> bool {
    &&& s.len() >= 1
    &&& is_tchar(s[0])
    &&& forall|k: int| 0 <= k < s.len() ==> line_byte(#[trigger] s[k])
}

/// Positional description of a request-line whose method is `a` octets long.
pub open spec fn request_line_at(line: Seq<u8>, a: int) -> bool {
    &&& 1 <= a
    &&& a + 11 <= line.len()
    &&& forall|k: int| 0 <= k < a ==> is_tchar(#[trigger] line[k])
    &&& line[a] == SP
    &&& forall|k: int| a < k < line.len() - 9 ==> is_vchar(#[trigger] line[k])
    &&& line[line.len() - 9] == SP
    &&& line[line.len() - 8] == 0x48
    &&& line[line.len() - 7] == 0x54
    &&& line[line.len() - 6] == 0x54
    &&& line[line.len() - 5] == 0x50
    &&& line[line.len() - 4] == 0x2F
    &&& line[line.len() - 3] == 0x31
    &&& line[line.len() - 2] == 0x2E
    &&& line[line.len() - 1] == 0x31
}

pub proof fn lemma_version_literal()
    ensures
        http_version_1_1().len() == 8,
        http_version_1_1()[0] == 0x48,
        http_version_1_1()[1] == 0x54,
        http_version_1_1()[2] == 0x54,
        http_version_1_1()[3] == 0x50,
        http_version_1_1()[4] == 0x2F,
        http_version_1_1()[5] == 0x31,
        http_version_1_1()[6] == 0x2E,
        http_version_1_1()[7] == 0x31,
{
}

/// A request-line, read positionally.
pub proof fn lemma_request_line_facts(line: Seq<u8>, m: RequestHead)
    requires
        wire_request_line(line, m),
    ensures
        request_line_at(line, m.method.len() as int),
        line.len() == m.method.len() + m.target.len() + 10,
        m.method == line.subrange(0, m.method.len() as int),
        m.target == line.subrange(m.method.len() as int + 1, line.len() - 9),
        line_like(line),
{
    lemma_version_literal();
    let a = m.method.len() as int;
    let t = m.target.len() as int;
    let v = http_version_1_1();
    assert(line.len() == a + t + 10);
    assert forall|k: int| 0 <= k < line.len() implies #[trigger] line[k] == (if k < a {
        m.method[k]
    } else if k == a {
        SP
    } else if k < a + 1 + t {
        m.target[k - a - 1]
    } else if k == a + 1 + t {
        SP
    } else {
        v[k - a - t - 2]
    }) by {}
    assert(m.method =~= line.subrange(0, a));
    assert(m.target =~= line.subrange(a + 1, line.len() - 9));
    assert forall|k: int| 0 <= k < a implies is_tchar(#[trigger] line[k]) by {
        assert(line[k] == m.method[k]);
    }
    assert forall|k: int| a < k < line.len() - 9 implies is_vchar(#[trigger] line[k]) by {
        assert(line[k] == m.target[k - a - 1]);
    }
    assert(line[0] == m.method[0]);
    assert forall|k: int| 0 <= k < line.len() implies line_byte(#[trigger] line[k]) by {
        if k < a {
            assert(is_tchar(m.method[k]));
        } else if k == a {
        } else if k < a + 1 + t {
            assert(is_vchar(m.target[k - a - 1]));
        } else if k == a + 1 + t {
        } else {
            let j = k - a - t - 2;
            assert(0 <= j < 8);
            assert(line[k] == v[j]);
        }
    }
}

/// A line has at most one reading as a request-line.
pub proof fn lemma_request_line_unique(line: Seq<u8>, m1: RequestHead, m2: RequestHead)
    requires
        wire_request_line(line, m1),
        wire_request_line(line, m2),
    ensures
        m1.method == m2.method,
        m1.target == m2.target,
{
    lemma_request_line_facts(line, m1);
    lemma_request_line_facts(line, m2);
    let a1 = m1.method.len() as int;
    let a2 = m2.method.len() as int;
    if a1 < a2 {
        assert(is_tchar(line[a1]));
        assert(false);
    }
    if a2 < a1 {
        assert(is_tchar(line[a2]));
        assert(false);
    }
}

/// Building a request-line from its positional description.
pub proof fn lemma_request_line_build(line: Seq<u8>, a: int, m: RequestHead)
    requires
        request_line_at(line, a),
        m.method == line.subrange(0, a),
        m.target == line.subrange(a + 1, line.len() - 9),
    ensures
        wire_request_line(line, m),
{
    lemma_version_literal();
    let v = http_version_1_1();
    assert(is_token(m.method)) by {
        assert forall|i: int| 0 <= i < m.method.len() implies is_tchar(#[trigger] m.method[i]) by {
            assert(m.method[i] == line[i]);
        }
    }
    assert(is_request_target(m.target)) by {
        assert forall|i: int| 0 <= i < m.target.len() implies is_vchar(#[trigger] m.target[i]) by {
            assert(m.target[i] == line[a + 1 + i]);
        }
    }
    let r = m.method + seq![SP] + m.target + seq![SP] + v;
    assert(r.len() == line.len());
    assert forall|k: int| 0 <= k < line.len() implies #[trigger] line[k] == r[k] by {
        let t = m.target.len() as int;
        if k < a {
        } else if k == a {
        } else if k < a + 1 + t {
        } else if k == a + 1 + t {
        } else {
            let j = k - a - t - 2;
            assert(0 <= j < 8);
            assert(r[k] == v[j]);
        }
    }
    assert(line =~= r);
}

/// Positional description of a field-line: name is `line[0..n)`, then ":", then OWS up to
/// `o`, the value `line[o..e)`, then OWS to the end.
pub open spec fn field_line_at(line: Seq<u8>, n: int, o: int, e: int) -> bool {
    &&& 1 <= n < line.len()
    &&& n + 1 <= o <= e <= line.len()
    &&& forall|k: int| 0 <= k < n ==> is_tchar(#[trigger] line[k])
    &&& line[n] == COLON
    &&& forall|k: int| n < k < o ==> is_ows_byte(#[trigger] line[k])
    &&& forall|k: int| o <= k < e ==> is_ows_byte(#[trigger] line[k]) || is_field_vchar(line[k])
    &&& o < e ==> is_field_vchar(line[o]) && is_field_vchar(line[e - 1])
    &&& forall|k: int| e <= k < line.len() ==> is_ows_byte(#[trigger] line[k])
}

/// A field-line, read positionally. Returns the value's offsets `(o, e)`.
pub proof fn lemma_field_line_split(line: Seq<u8>, f: Field) -> (r: (int, int))
    requires
        wire_field_line(line, f),
    ensures
        field_line_at(line, f.name.len() as int, r.0, r.1),
        f.name == line.subrange(0, f.name.len() as int),
        f.value == line.subrange(r.0, r.1),
{
    let (ows1, ows2) = choose|ows1: Seq<u8>, ows2: Seq<u8>|
        #[trigger] is_ows(ows1) && #[trigger] is_ows(ows2) && line == f.name + seq![COLON] + ows1 + f.value
            + ows2;
    let n = f.name.len() as int;
    let o = n + 1 + ows1.len();
    let e = o + f.value.len();
    assert(line.len() == e + ows2.len());
    assert forall|k: int| 0 <= k < line.len() implies #[trigger] line[k] == (if k < n {
        f.name[k]
    } else if k == n {
        COLON
    } else if k < o {
        ows1[k - n - 1]
    } else if k < e {
        f.value[k - o]
    } else {
        ows2[k - e]
    }) by {}
    assert(f.name =~= line.subrange(0, n));
    assert(f.value =~= line.subrange(o, e));
    assert forall|k: int| 0 <= k < n implies is_tchar(#[trigger] line[k]) by {
        assert(line[k] == f.name[k]);
    }
    assert forall|k: int| n < k < o implies is_ows_byte(#[trigger] line[k]) by {
        assert(line[k] == ows1[k - n - 1]);
    }
    assert forall|k: int| o <= k < e implies is_ows_byte(#[trigger] line[k]) || is_field_vchar(line[k]) by {
        assert(line[k] == f.value[k - o]);
    }
    assert forall|k: int| e <= k < line.len() implies is_ows_byte(#[trigger] line[k]) by {
        assert(line[k] == ows2[k - e]);
    }
    if o < e {
        assert(line[o] == f.value[0]);
        assert(line[e - 1] == f.value[f.value.len() - 1]);
    }
    (o, e)
}

/// Consequences of the positional description that do not mention the value offsets.
pub proof fn lemma_field_line_facts(line: Seq<u8>, f: Field)
    requires
        wire_field_line(line, f),
    ensures
        1 <= f.name.len() < line.len(),
        forall|k: int| 0 <= k < f.name.len() ==> is_tchar(#[trigger] line[k]),
        line[f.name.len() as int] == COLON,
        forall|k: int| f.name.len() < k < line.len() ==> is_ows_byte(#[trigger] line[k]) || is_field_vchar(line[k]),
        line_like(line),
        line.len() >= 2,
{
    let (o, e) = lemma_field_line_split(line, f);
    let n = f.name.len() as int;
    assert forall|k: int| n < k < line.len() implies is_ows_byte(#[trigger] line[k]) || is_field_vchar(line[k]) by {
        if k < o {
        } else if k < e {
        } else {
        }
    }
    assert forall|k: int| 0 <= k < line.len() implies line_byte(#[trigger] line[k]) by {
        if k < n {
            assert(is_tchar(line[k]));
        } else if k == n {
        } else {
            assert(is_ows_byte(line[k]) || is_field_vchar(line[k]));
        }
    }
}

/// Building a field-line from its positional description.
pub proof fn lemma_field_line_build(line: Seq<u8>, n: int, o: int, e: int, f: Field)
    requires
        field_line_at(line, n, o, e),
        f.name == line.subrange(0, n),
        f.value == line.subrange(o, e),
    ensures
        wire_field_line(line, f),
{
    let ows1 = line.subrange(n + 1, o);
    let ows2 = line.subrange(e, line.len() as int);
    assert(is_token(f.name)) by {
        assert forall|i: int| 0 <= i < f.name.len() implies is_tchar(#[trigger] f.name[i]) by {
            assert(f.name[i] == line[i]);
        }
    }
    assert(is_field_value(f.value)) by {
        assert forall|i: int| 0 <= i < f.value.len() implies is_ows_byte(#[trigger] f.value[i]) || is_field_vchar(
            f.value[i],
        ) by {
            assert(f.value[i] == line[o + i]);
        }
        if f.value.len() >= 1 {
            assert(f.value[0] == line[o]);
            assert(f.value[f.value.len() - 1] == line[e - 1]);
        }
    }
    assert(is_ows(ows1)) by {
        assert forall|i: int| 0 <= i < ows1.len() implies is_ows_byte(#[trigger] ows1[i]) by {
            assert(ows1[i] == line[n + 1 + i]);
        }
    }
    assert(is_ows(ows2)) by {
        assert forall|i: int| 0 <= i < ows2.len() implies is_ows_byte(#[trigger] ows2[i]) by {
            assert(ows2[i] == line[e + i]);
        }
    }
    assert(line =~= f.name + seq![COLON] + ows1 + f.value + ows2);
}

/// Two positional readings of one line agree on the name length and denote the same
/// value octets. Stated on `field_line_at` only (no concatenations, no existentials), so
/// the proof is plain index reasoning: a tchar is not ":", and a field-vchar is not OWS.
pub proof fn lemma_field_line_at_unique(line: Seq<u8>, n1: int, o1: int, e1: int, n2: int, o2: int, e2: int)
    requires
        field_line_at(line, n1, o1, e1),
        field_line_at(line, n2, o2, e2),
    ensures
        n1 == n2,
        line.subrange(o1, e1) == line.subrange(o2, e2),
{
    if n1 < n2 {
        assert(is_tchar(line[n1]));
        assert(false);
    }
    if n2 < n1 {
        assert(is_tchar(line[n2]));
        assert(false);
    }
    if o1 < e1 && o2 < e2 {
        // both values non-empty: they start at the first and end at the last non-OWS octet
        if o1 < o2 {
            assert(is_ows_byte(line[o1]));
            assert(false);
        }
        if o2 < o1 {
            assert(is_ows_byte(line[o2]));
            assert(false);
        }
        if e1 < e2 {
            assert(is_ows_byte(line[e2 - 1]));
            assert(false);
        }
        if e2 < e1 {
            assert(is_ows_byte(line[e1 - 1]));
            assert(false);
        }
    } else if o1 < e1 {
        // value 2 empty: everything after the colon is OWS, but value 1 has a field-vchar
        assert(is_ows_byte(line[o1]));
        assert(false);
    } else if o2 < e2 {
        assert(is_ows_byte(line[o2]));
        assert(false);
    } else {
        assert(line.subrange(o1, e1) =~= line.subrange(o2, e2));
    }
}

/// The positional reading of a field-line, with the grammar relation hidden: the result
/// mentions `wire_field_line` only in the precondition.
pub proof fn lemma_field_line_split_ex(line: Seq<u8>, f: Field)
    requires
        wire_field_line(line, f),
    ensures
        exists|o: int, e: int| #[trigger]
            field_line_at(line, f.name.len() as int, o, e) && f.name == line.subrange(0, f.name.len() as int)
                && f.value == line.subrange(o, e),
{
    let (o, e) = lemma_field_line_split(line, f);
    assert(field_line_at(line, f.name.len() as int, o, e));
}

/// A line has at most one reading as a field-line.
/// (Hardened in M2: the body sees only the positional readings; the definition of
/// `wire_field_line`, with its existential over concatenations, stays out of the context.)
pub proof fn lemma_field_line_unique(line: Seq<u8>, f1: Field, f2: Field)
    requires
        wire_field_line(line, f1),
        wire_field_line(line, f2),
    ensures
        f1 == f2,
{
    hide(wire_field_line);
    lemma_field_line_split_ex(line, f1);
    lemma_field_line_split_ex(line, f2);
    let n1 = f1.name.len() as int;
    let n2 = f2.name.len() as int;
    let (o1, e1) = choose|o: int, e: int| #[trigger]
        field_line_at(line, n1, o, e) && f1.name == line.subrange(0, n1) && f1.value == line.subrange(o, e);
    let (o2, e2) = choose|o: int, e: int| #[trigger]
        field_line_at(line, n2, o, e) && f2.name == line.subrange(0, n2) && f2.value == line.subrange(o, e);
    lemma_field_line_at_unique(line, n1, o1, e1, n2, o2, e2);
}

} // verus!
