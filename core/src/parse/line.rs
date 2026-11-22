//! Exec parsers for a single line: the request-line and one field-line.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::proofs::lines::*;
use super::types::*;

verus! {

/// RFC 9110 §5.6.2 tchar.
pub fn is_tchar_exec(b: u8) -> (r: bool)
    ensures
        r == is_tchar(b),
{
    b == 0x21 || b == 0x23 || b == 0x24 || b == 0x25 || b == 0x26 || b == 0x27 || b == 0x2A || b == 0x2B || b
        == 0x2D || b == 0x2E || b == 0x5E || b == 0x5F || b == 0x60 || b == 0x7C || b == 0x7E || (0x30 <= b && b
        <= 0x39) || (0x41 <= b && b <= 0x5A) || (0x61 <= b && b <= 0x7A)
}

/// SP / HTAB.
pub fn is_ows_exec(b: u8) -> (r: bool)
    ensures
        r == is_ows_byte(b),
{
    b == 0x20 || b == 0x09
}

/// The method of a request-line is its maximal leading run of tchars.
pub proof fn lemma_request_line_method_len(line: Seq<u8>, m: RequestHead, a: int)
    requires
        wire_request_line(line, m),
        0 <= a <= line.len(),
        forall|k: int| 0 <= k < a ==> is_tchar(#[trigger] line[k]),
        a < line.len() ==> !is_tchar(line[a]),
    ensures
        m.method.len() == a,
        request_line_at(line, a),
{
    lemma_request_line_facts(line, m);
    let am = m.method.len() as int;
    if am < a {
        assert(is_tchar(line[am]));
        assert(false);
    }
    if a < am {
        assert(is_tchar(line[a]));
        assert(false);
    }
}

/// The name of a field-line is its maximal leading run of tchars.
pub proof fn lemma_field_line_name_len(line: Seq<u8>, f: Field, c: int)
    requires
        wire_field_line(line, f),
        0 <= c <= line.len(),
        forall|k: int| 0 <= k < c ==> is_tchar(#[trigger] line[k]),
        c < line.len() ==> !is_tchar(line[c]),
    ensures
        f.name.len() == c,
        1 <= c < line.len(),
        line[c] == COLON,
        forall|k: int| c < k < line.len() ==> is_ows_byte(#[trigger] line[k]) || is_field_vchar(line[k]),
{
    lemma_field_line_facts(line, f);
    let n = f.name.len() as int;
    if n < c {
        assert(is_tchar(line[n]));
        assert(false);
    }
    if c < n {
        assert(is_tchar(line[c]));
        assert(false);
    }
}

/// Parses `h[0..q)` as a request-line. Returns the method and target spans.
#[verifier::loop_isolation(false)]
pub fn parse_request_line(h: &[u8], q: usize) -> (r: Option<(Span, Span)>)
    requires
        q <= h@.len(),
    ensures
        match r {
            Some((ms, ts)) => {
                &&& ms.start == 0
                &&& ts.start == ms.end + 1
                &&& ts.end + 9 == q
                &&& request_line_at(h@.subrange(0, q as int), ms.end as int)
            },
            None => forall|m: RequestHead| !wire_request_line(h@.subrange(0, q as int), m),
        },
{
    let ghost line = h@.subrange(0, q as int);
    let mut a: usize = 0;
    while a < q && is_tchar_exec(h[a])
        invariant
            a <= q <= h@.len(),
            line == h@.subrange(0, q as int),
            forall|k: int| 0 <= k < a ==> is_tchar(#[trigger] line[k]),
        decreases q - a,
    {
        a += 1;
    }
    assert(a < line.len() ==> !is_tchar(line[a as int]));
    if a == 0 || q - a < 11 {
        proof {
            assert forall|m: RequestHead| !wire_request_line(line, m) by {
                if wire_request_line(line, m) {
                    lemma_request_line_method_len(line, m, a as int);
                }
            }
        }
        return None;
    }
    if h[a] != 0x20 || h[q - 9] != 0x20 || h[q - 8] != 0x48 || h[q - 7] != 0x54 || h[q - 6] != 0x54 || h[q - 5]
        != 0x50 || h[q - 4] != 0x2F || h[q - 3] != 0x31 || h[q - 2] != 0x2E || h[q - 1] != 0x31 {
        proof {
            assert forall|m: RequestHead| !wire_request_line(line, m) by {
                if wire_request_line(line, m) {
                    lemma_request_line_method_len(line, m, a as int);
                    assert(line[a as int] == h@[a as int]);
                    assert(line[q - 9] == h@[q - 9]);
                    assert(line[q - 8] == h@[q - 8]);
                    assert(line[q - 7] == h@[q - 7]);
                    assert(line[q - 6] == h@[q - 6]);
                    assert(line[q - 5] == h@[q - 5]);
                    assert(line[q - 4] == h@[q - 4]);
                    assert(line[q - 3] == h@[q - 3]);
                    assert(line[q - 2] == h@[q - 2]);
                    assert(line[q - 1] == h@[q - 1]);
                }
            }
        }
        return None;
    }
    let mut k: usize = a + 1;
    while k < q - 9
        invariant
            1 <= a,
            a + 11 <= q <= h@.len(),
            a + 1 <= k <= q - 9,
            line == h@.subrange(0, q as int),
            forall|j: int| 0 <= j < a ==> is_tchar(#[trigger] line[j]),
            !is_tchar(line[a as int]),
            forall|j: int| a < j < k ==> is_vchar(#[trigger] line[j]),
        decreases q - k,
    {
        let b = h[k];
        if !(0x21 <= b && b <= 0x7E) {
            proof {
                assert forall|m: RequestHead| !wire_request_line(line, m) by {
                    if wire_request_line(line, m) {
                        lemma_request_line_method_len(line, m, a as int);
                        assert(is_vchar(line[k as int]));
                    }
                }
            }
            return None;
        }
        k += 1;
    }
    Some((Span { start: 0, end: a }, Span { start: a + 1, end: q - 9 }))
}

/// Parses `h[p..q)` as a field-line.
#[verifier::loop_isolation(false)]
pub fn parse_field_line(h: &[u8], p: usize, q: usize) -> (r: Option<FieldSpans>)
    requires
        p <= q <= h@.len(),
    ensures
        match r {
            Some(fsp) => {
                &&& p == fsp.name.start
                &&& fsp.name.start < fsp.name.end
                &&& fsp.name.end < fsp.value.start
                &&& fsp.value.start <= fsp.value.end
                &&& fsp.value.end <= q
                &&& wire_field_line(h@.subrange(p as int, q as int), fsp.view(h@))
            },
            None => forall|f: Field| !wire_field_line(h@.subrange(p as int, q as int), f),
        },
{
    let ghost line = h@.subrange(p as int, q as int);
    // field-name: the leading run of tchars, then ":"
    let mut c: usize = p;
    while c < q && is_tchar_exec(h[c])
        invariant
            p <= c <= q <= h@.len(),
            line == h@.subrange(p as int, q as int),
            forall|k: int| 0 <= k < c - p ==> is_tchar(#[trigger] line[k]),
        decreases q - c,
    {
        c += 1;
    }
    assert(c < q ==> !is_tchar(line[c - p]));
    if c == p || c == q || h[c] != 0x3A {
        proof {
            assert forall|f: Field| !wire_field_line(line, f) by {
                if wire_field_line(line, f) {
                    lemma_field_line_name_len(line, f, c - p);
                    assert(line[c - p] == h@[c as int]);
                }
            }
        }
        return None;
    }
    // OWS before the value
    let mut vs: usize = c + 1;
    while vs < q && is_ows_exec(h[vs])
        invariant
            c < vs <= q <= h@.len(),
            p <= c,
            line == h@.subrange(p as int, q as int),
            forall|k: int| c - p < k < vs - p ==> is_ows_byte(#[trigger] line[k]),
        decreases q - vs,
    {
        vs += 1;
    }
    // OWS after the value
    let mut ve: usize = q;
    while ve > vs && is_ows_exec(h[ve - 1])
        invariant
            p <= vs <= ve <= q <= h@.len(),
            line == h@.subrange(p as int, q as int),
            forall|k: int| ve - p <= k < q - p ==> is_ows_byte(#[trigger] line[k]),
        decreases ve,
    {
        ve -= 1;
    }
    assert(vs < ve ==> !is_ows_byte(line[vs - p]) && !is_ows_byte(line[ve - 1 - p]));
    // the value: SP / HTAB / field-vchar only
    let mut k: usize = vs;
    while k < ve
        invariant
            p < c < vs <= k <= ve <= q <= h@.len(),
            line == h@.subrange(p as int, q as int),
            forall|j: int| 0 <= j < c - p ==> is_tchar(#[trigger] line[j]),
            !is_tchar(line[c - p]),
            forall|j: int| vs - p <= j < k - p ==> is_ows_byte(#[trigger] line[j]) || is_field_vchar(line[j]),
        decreases ve - k,
    {
        let b = h[k];
        if !(b == 0x09 || (b >= 0x20 && b != 0x7F)) {
            proof {
                assert forall|f: Field| !wire_field_line(line, f) by {
                    if wire_field_line(line, f) {
                        lemma_field_line_name_len(line, f, c - p);
                        assert(is_ows_byte(line[k - p]) || is_field_vchar(line[k - p]));
                    }
                }
            }
            return None;
        }
        k += 1;
    }
    let fsp = FieldSpans { name: Span { start: p, end: c }, value: Span { start: vs, end: ve } };
    proof {
        let f = fsp.view(h@);
        assert(line[c - p] == h@[c as int]);
        assert(field_line_at(line, c - p, vs - p, ve - p));
        assert(f.name =~= line.subrange(0, c - p));
        assert(f.value =~= line.subrange(vs - p, ve - p));
        lemma_field_line_build(line, c - p, vs - p, ve - p, f);
    }
    Some(fsp)
}

} // verus!
