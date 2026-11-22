//! Proofs of the M1 theorems stated in `spec/theorems.rs`. One `prove_thm_xxx` per
//! `thm_xxx`, each with the frozen statement as its only postcondition and no precondition.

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
use crate::proofs::lines::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::contract::*;

verus! {

/// wire_request_head(b, m) ==> valid_request_head(m), as a lemma.
pub proof fn lemma_wire_implies_valid(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        valid_request_head(m),
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m) && #[trigger] wire_field_lines(
            fl,
            m.fields,
        );
    lemma_field_lines_valid(fl, m.fields);
}

/// No head is a proper prefix of another head, as a lemma.
pub proof fn lemma_prefix_free(b1: Seq<u8>, m1: RequestHead, b2: Seq<u8>, m2: RequestHead)
    requires
        wire_request_head(b1, m1),
        wire_request_head(b2, m2),
        b1.is_prefix_of(b2),
    ensures
        b1 == b2,
{
    lemma_head_shape(b1, m1);
    lemma_head_shape(b2, m2);
    let i = b1.len() - 4;
    assert(b1[i] == b2[i] && b1[i + 1] == b2[i + 1] && b1[i + 2] == b2[i + 2] && b1[i + 3] == b2[i + 3]);
    assert(dcrlf_at(b2, i));
    assert(b1.len() == b2.len());
    assert(b1 =~= b2);
}

pub proof fn prove_thm_wire_implies_valid()
    ensures
        thm_wire_implies_valid(),
{
    assert forall|b: Seq<u8>, m: RequestHead| #[trigger] wire_request_head(b, m) implies valid_request_head(
        m,
    ) by {
        lemma_wire_implies_valid(b, m);
    }
}

pub proof fn prove_thm_unambiguous()
    ensures
        thm_unambiguous(),
{
    assert forall|b: Seq<u8>, m1: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m1) && #[trigger] wire_request_head(b, m2) implies m1 == m2 by {
        lemma_head_unique(b, m1, m2);
    }
}

pub proof fn prove_thm_prefix_free()
    ensures
        thm_prefix_free(),
{
    assert forall|b1: Seq<u8>, m1: RequestHead, b2: Seq<u8>, m2: RequestHead|
        #[trigger] wire_request_head(b1, m1) && #[trigger] wire_request_head(b2, m2) && b1.is_prefix_of(
            b2,
        ) implies b1 == b2 by {
        lemma_prefix_free(b1, m1, b2, m2);
    }
}

pub proof fn prove_thm_serialize_correct()
    ensures
        thm_serialize_correct(),
{
    assert forall|m: RequestHead| valid_request_head(m) implies wire_request_head(
        #[trigger] serialize_request_head(m),
        m,
    ) by {
        lemma_serialize_wire(m);
    }
}

pub proof fn prove_thm_parse_of_serialize()
    ensures
        thm_parse_of_serialize(),
{
    assert forall|m: RequestHead, m2: RequestHead|
        valid_request_head(m) && #[trigger] wire_request_head(serialize_request_head(m), m2) implies m2
        == m by {
        lemma_serialize_wire(m);
        lemma_head_unique(serialize_request_head(m), m, m2);
    }
}

pub proof fn prove_thm_roundtrip()
    ensures
        thm_roundtrip(),
{
    assert forall|b: Seq<u8>, m: RequestHead| #[trigger] wire_request_head(b, m) implies wire_request_head(
        serialize_request_head(m),
        m,
    ) by {
        lemma_wire_implies_valid(b, m);
        lemma_serialize_wire(m);
    }
}

pub proof fn prove_thm_serialize_fixed_point()
    ensures
        thm_serialize_fixed_point(),
{
    assert forall|b: Seq<u8>, m: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m) && #[trigger] wire_request_head(
            serialize_request_head(m),
            m2,
        ) implies serialize_request_head(m2) == serialize_request_head(m) by {
        lemma_wire_implies_valid(b, m);
        lemma_serialize_wire(m);
        lemma_head_unique(serialize_request_head(m), m, m2);
    }
}

pub proof fn prove_thm_serialize_injective()
    ensures
        thm_serialize_injective(),
{
    assert forall|m1: RequestHead, m2: RequestHead|
        valid_request_head(m1) && valid_request_head(m2) && #[trigger] serialize_request_head(m1)
            == #[trigger] serialize_request_head(m2) implies m1 == m2 by {
        lemma_serialize_wire(m1);
        lemma_serialize_wire(m2);
        lemma_head_unique(serialize_request_head(m1), m1, m2);
    }
}

pub proof fn prove_thm_no_ctl_bytes()
    ensures
        thm_no_ctl_bytes(),
{
    assert forall|b: Seq<u8>, m: RequestHead, i: int|
        #[trigger] wire_request_head(b, m) && 0 <= i < b.len() implies ((#[trigger] b[i]) >= 0x20 && b[i] != 0x7F)
        || b[i] == HTAB || b[i] == CR || b[i] == LF by {
        lemma_head_shape(b, m);
        assert(line_byte(b[i]) || b[i] == CR || b[i] == LF);
    }
}

pub proof fn prove_thm_no_bare_cr_lf()
    ensures
        thm_no_bare_cr_lf(),
{
    assert forall|b: Seq<u8>, m: RequestHead, i: int|
        #[trigger] wire_request_head(b, m) && 0 <= i < b.len() implies {
        &&& (#[trigger] b[i]) == CR ==> i + 1 < b.len() && b[i + 1] == LF
        &&& b[i] == LF ==> i >= 1 && b[i - 1] == CR
    } by {
        lemma_head_shape(b, m);
    }
}

pub proof fn prove_thm_contract_exhaustive()
    ensures
        thm_contract_exhaustive(),
{
    assert forall|buf: Seq<u8>, limits: Limits| #[trigger] contract_satisfiable(buf, limits) by {
        if has_accepted_prefix(buf, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= buf.len() && #[trigger] accepts(buf.subrange(0, n), m, limits);
            let out = ParseOutcome::Complete { head: m, consumed: n as nat };
            assert(parse_request_head_contract(buf, limits, out));
        } else if buf.len() < limits.max_head_len {
            assert(parse_request_head_contract(buf, limits, ParseOutcome::Incomplete));
        } else {
            assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
                if has_accepted_prefix(buf + ext, limits) {
                    let (n, m) = choose|n: int, m: RequestHead|
                        0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
                    // an accepted head is no longer than max_head_len <= buf.len()
                    assert((buf + ext).subrange(0, n) =~= buf.subrange(0, n));
                    assert(accepts(buf.subrange(0, n), m, limits));
                }
            }
            assert(parse_request_head_contract(buf, limits, ParseOutcome::Reject));
        }
    }
}

pub proof fn prove_thm_contract_deterministic()
    ensures
        thm_contract_deterministic(),
{
    assert forall|buf: Seq<u8>, limits: Limits, o1: ParseOutcome, o2: ParseOutcome|
        #[trigger] parse_request_head_contract(buf, limits, o1) && #[trigger] parse_request_head_contract(
            buf,
            limits,
            o2,
        ) && o1 is Complete implies o1 == o2 by {
        let h1 = o1->head;
        let c1 = o1->consumed;
        let b1 = buf.subrange(0, c1 as int);
        assert(accepts(b1, h1, limits));
        assert(has_accepted_prefix(buf, limits));
        match o2 {
            ParseOutcome::Complete { head: h2, consumed: c2 } => {
                let b2 = buf.subrange(0, c2 as int);
                if c1 <= c2 {
                    assert(b1.is_prefix_of(b2));
                    lemma_prefix_free(b1, h1, b2, h2);
                } else {
                    assert(b2.is_prefix_of(b1));
                    lemma_prefix_free(b2, h2, b1, h1);
                }
                assert(b1.len() == b2.len());
                assert(c1 == c2);
                lemma_head_unique(b1, h1, h2);
            },
            ParseOutcome::Incomplete => {},
            ParseOutcome::Reject => {
                let e = Seq::<u8>::empty();
                assert(buf + e =~= buf);
                assert(!has_accepted_prefix(buf + e, limits));
            },
        }
    }
}

pub proof fn prove_thm_contract_stable()
    ensures
        thm_contract_stable(),
{
    assert forall|buf: Seq<u8>, ext: Seq<u8>, limits: Limits, out: ParseOutcome|
        #[trigger] parse_request_head_contract(buf, limits, out) && out
            != ParseOutcome::Incomplete implies #[trigger] parse_request_head_contract(buf + ext, limits, out) by {
        match out {
            ParseOutcome::Complete { head, consumed } => {
                assert((buf + ext).subrange(0, consumed as int) =~= buf.subrange(0, consumed as int));
            },
            ParseOutcome::Incomplete => {},
            ParseOutcome::Reject => {
                assert forall|ext2: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext + ext2, limits) by {
                    assert(buf + ext + ext2 =~= buf + (ext + ext2));
                    assert(!has_accepted_prefix(buf + (ext + ext2), limits));
                }
            },
        }
    }
}

} // verus!
