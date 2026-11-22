//! Independent proof that a head has at most one parse (`thm_unambiguous`), and of the
//! statements of spec/theorems.rs that rest on it. A cross-check by the reviewer that the
//! statements follow from the definitions; it does not replace the prover's own proofs.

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
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;
#[allow(unused_imports)]
use super::m1_audit::*;

verus! {

/// Where the parts of a field line sit: name in 0..n, colon at n, OWS in n+1..a, value in
/// a..c, OWS in c..len.
pub open spec fn field_line_layout(line: Seq<u8>, f: Field, a: int, c: int) -> bool {
    let n = f.name.len() as int;
    &&& is_token(f.name)
    &&& is_field_value(f.value)
    &&& n + 1 <= a
    &&& c == a + f.value.len()
    &&& c <= line.len()
    &&& forall|k: int| 0 <= k < n ==> #[trigger] line[k] == f.name[k]
    &&& line[n] == COLON
    &&& forall|k: int| n < k < a ==> is_ows_byte(#[trigger] line[k])
    &&& forall|k: int| a <= k < c ==> #[trigger] line[k] == f.value[k - a]
    &&& forall|k: int| c <= k < line.len() ==> is_ows_byte(#[trigger] line[k])
}

pub proof fn lemma_field_line_layout(line: Seq<u8>, f: Field) -> (r: (int, int))
    requires
        wire_field_line(line, f),
    ensures
        field_line_layout(line, f, r.0, r.1),
{
    let (o1, o2) = choose|o1: Seq<u8>, o2: Seq<u8>|
        #[trigger] is_ows(o1) && #[trigger] is_ows(o2) && line == f.name + seq![COLON] + o1 + f.value + o2;
    let n = f.name.len() as int;
    let a = n + 1 + o1.len();
    let c = a + f.value.len();
    assert(line.len() == c + o2.len());
    assert forall|k: int| 0 <= k < n implies #[trigger] line[k] == f.name[k] by {}
    assert(line[n] == COLON);
    assert forall|k: int| n < k < a implies is_ows_byte(#[trigger] line[k]) by {
        assert(line[k] == o1[k - n - 1]);
    }
    assert forall|k: int| a <= k < c implies #[trigger] line[k] == f.value[k - a] by {}
    assert forall|k: int| c <= k < line.len() implies is_ows_byte(#[trigger] line[k]) by {
        assert(line[k] == o2[k - c]);
    }
    (a, c)
}

proof fn lemma_layout_unique(line: Seq<u8>, f1: Field, a1: int, c1: int, f2: Field, a2: int, c2: int)
    requires
        field_line_layout(line, f1, a1, c1),
        field_line_layout(line, f2, a2, c2),
    ensures
        f1 == f2,
{
    let n1 = f1.name.len() as int;
    let n2 = f2.name.len() as int;
    if n1 < n2 {
        assert(line[n1] == f2.name[n1]);
        assert(is_tchar(f2.name[n1]));
        assert(false);
    }
    if n2 < n1 {
        assert(line[n2] == f1.name[n2]);
        assert(is_tchar(f1.name[n2]));
        assert(false);
    }
    assert forall|k: int| 0 <= k < n1 implies f1.name[k] == f2.name[k] by {
        assert(line[k] == f1.name[k]);
        assert(line[k] == f2.name[k]);
    }
    assert(f1.name =~= f2.name);
    let v1 = f1.value;
    let v2 = f2.value;
    if v1.len() > 0 && v2.len() == 0 {
        // v1[0] is a field-vchar sitting in f2's whitespace
        assert(line[a1] == v1[0]);
        assert(is_ows_byte(line[a1]));
        assert(false);
    }
    if v2.len() > 0 && v1.len() == 0 {
        assert(line[a2] == v2[0]);
        assert(is_ows_byte(line[a2]));
        assert(false);
    }
    if v1.len() > 0 && v2.len() > 0 {
        assert(line[a1] == v1[0]);
        assert(line[a2] == v2[0]);
        if a1 < a2 {
            assert(is_ows_byte(line[a1]));
            assert(false);
        }
        if a2 < a1 {
            assert(is_ows_byte(line[a2]));
            assert(false);
        }
        assert(line[c1 - 1] == v1[c1 - 1 - a1]);
        assert(line[c2 - 1] == v2[c2 - 1 - a2]);
        if c1 < c2 {
            assert(is_ows_byte(line[c2 - 1]));
            assert(false);
        }
        if c2 < c1 {
            assert(is_ows_byte(line[c1 - 1]));
            assert(false);
        }
        assert forall|k: int| 0 <= k < v1.len() implies v1[k] == v2[k] by {
            assert(line[a1 + k] == v1[a1 + k - a1]);
            assert(line[a2 + k] == v2[a2 + k - a2]);
        }
    }
    assert(v1 =~= v2);
}

/// One line spells at most one field.
pub proof fn lemma_field_line_unique(line: Seq<u8>, f1: Field, f2: Field)
    requires
        wire_field_line(line, f1),
        wire_field_line(line, f2),
    ensures
        f1 == f2,
{
    let r1 = lemma_field_line_layout(line, f1);
    let r2 = lemma_field_line_layout(line, f2);
    lemma_layout_unique(line, f1, r1.0, r1.1, f2, r2.0, r2.1);
}

/// One field block spells at most one field sequence.
pub proof fn lemma_field_lines_unique(fl: Seq<u8>, fs1: Seq<Field>, fs2: Seq<Field>)
    requires
        wire_field_lines(fl, fs1),
        wire_field_lines(fl, fs2),
    ensures
        fs1 == fs2,
    decreases fs1.len(),
{
    lemma_field_lines_props(fl, fs1);
    lemma_field_lines_props(fl, fs2);
    if fs1.len() == 0 {
        assert(fs1 =~= fs2);
    } else {
        let (l1, r1) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fs1[0]) && wire_field_lines(
                rest,
                fs1.drop_first(),
            );
        let (l2, r2) = choose|line: Seq<u8>, rest: Seq<u8>|
            fl == #[trigger] (line + crlf() + rest) && wire_field_line(line, fs2[0]) && wire_field_lines(
                rest,
                fs2.drop_first(),
            );
        lemma_field_line_bytes(l1, fs1[0]);
        lemma_field_line_bytes(l2, fs2[0]);
        let n1 = l1.len() as int;
        let n2 = l2.len() as int;
        let x = l1 + crlf() + r1;
        let y = l2 + crlf() + r2;
        assert(x[n1] == CR);
        assert(y[n2] == CR);
        if n1 < n2 {
            assert(y[n1] == l2[n1]);
            assert(line_byte(l2[n1]));
            assert(false);
        }
        if n2 < n1 {
            assert(x[n2] == l1[n2]);
            assert(line_byte(l1[n2]));
            assert(false);
        }
        assert(l1 =~= x.subrange(0, n1));
        assert(l2 =~= y.subrange(0, n1));
        assert(r1 =~= x.subrange(n1 + 2, x.len() as int));
        assert(r2 =~= y.subrange(n1 + 2, y.len() as int));
        lemma_field_line_unique(l1, fs1[0], fs2[0]);
        lemma_field_lines_unique(r1, fs1.drop_first(), fs2.drop_first());
        assert(fs1.len() == fs2.len()) by {
            assert(fs1.drop_first().len() == fs1.len() - 1);
            assert(fs2.drop_first().len() == fs2.len() - 1);
        }
        assert forall|i: int| 0 <= i < fs1.len() implies fs1[i] == fs2[i] by {
            if i > 0 {
                assert(fs1[i] == fs1.drop_first()[i - 1]);
                assert(fs2[i] == fs2.drop_first()[i - 1]);
            }
        }
        assert(fs1 =~= fs2);
    }
}

/// The body of `thm_unambiguous`: an octet string has at most one parse.
pub proof fn lemma_unambiguous(b: Seq<u8>, m1: RequestHead, m2: RequestHead)
    requires
        wire_request_head(b, m1),
        wire_request_head(b, m2),
    ensures
        m1 == m2,
{
    lemma_head_anatomy(b, m1);
    lemma_head_anatomy(b, m2);
    let p1 = m1.method.len() as int;
    let p2 = m2.method.len() as int;
    if p1 < p2 {
        assert(is_tchar(b[p1]));
        assert(false);
    }
    if p2 < p1 {
        assert(is_tchar(b[p2]));
        assert(false);
    }
    let q1 = p1 + 1 + m1.target.len();
    let q2 = p2 + 1 + m2.target.len();
    if q1 < q2 {
        assert(is_vchar(b[q1]));
        assert(false);
    }
    if q2 < q1 {
        assert(is_vchar(b[q2]));
        assert(false);
    }
    let e = q1 + 9;
    lemma_field_lines_unique(b.subrange(e + 2, b.len() - 2), m1.fields, m2.fields);
}

/// Complete-with-a-wrong-head is excluded: a Complete answer is fully determined.
pub proof fn audit_complete_head_unique(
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
        h1 == h2,
{
    audit_complete_consumed_unique(buf, limits, h1, c1, h2, c2);
    lemma_unambiguous(buf.subrange(0, c1 as int), h1, h2);
}

/// Independent proofs of the remaining five statements of spec/theorems.rs.
pub proof fn audit_theorem_statements_provable_2()
    ensures
        thm_unambiguous(),
        thm_parse_of_serialize(),
        thm_serialize_fixed_point(),
        thm_serialize_injective(),
        thm_contract_deterministic(),
{
    assert forall|b: Seq<u8>, m1: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m1) && #[trigger] wire_request_head(b, m2) implies m1 == m2 by {
        lemma_unambiguous(b, m1, m2);
    }
    assert forall|m: RequestHead, m2: RequestHead|
        valid_request_head(m) && #[trigger] wire_request_head(serialize_request_head(m), m2) implies m2 == m by {
        audit_serialize_correct(m);
        lemma_unambiguous(serialize_request_head(m), m, m2);
    }
    assert forall|b: Seq<u8>, m: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m) && #[trigger] wire_request_head(serialize_request_head(m), m2) implies
        serialize_request_head(m2) == serialize_request_head(m) by {
        lemma_wire_implies_valid(b, m);
        audit_serialize_correct(m);
        lemma_unambiguous(serialize_request_head(m), m, m2);
    }
    assert forall|m1: RequestHead, m2: RequestHead|
        valid_request_head(m1) && valid_request_head(m2) && #[trigger] serialize_request_head(m1)
            == #[trigger] serialize_request_head(m2) implies m1 == m2 by {
        audit_serialize_correct(m1);
        audit_serialize_correct(m2);
        lemma_unambiguous(serialize_request_head(m1), m1, m2);
    }
    assert forall|buf: Seq<u8>, limits: Limits, o1: ParseOutcome, o2: ParseOutcome|
        #[trigger] parse_request_head_contract(buf, limits, o1) && #[trigger] parse_request_head_contract(
            buf,
            limits,
            o2,
        ) && o1 is Complete implies o1 == o2 by {
        match o1 {
            ParseOutcome::Complete { head: h1, consumed: c1 } => {
                assert(accepts(buf.subrange(0, c1 as int), h1, limits));
                assert(has_accepted_prefix(buf, limits));
                audit_must_complete(buf, limits);
                match o2 {
                    ParseOutcome::Complete { head: h2, consumed: c2 } => {
                        audit_complete_head_unique(buf, limits, h1, c1, h2, c2);
                    },
                    ParseOutcome::Incomplete => {},
                    ParseOutcome::Reject => {},
                }
            },
            ParseOutcome::Incomplete => {},
            ParseOutcome::Reject => {},
        }
    }
}

} // verus!
