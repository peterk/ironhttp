//! Theorem statements. Each is a closed proposition `thm_xxx() -> bool`; the prover
//! supplies, outside spec/, a `proof fn ... ensures thm_xxx()`. Nothing here is a proof.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::contract::*;

verus! {

/// Only well-formed heads have a wire spelling.
pub open spec fn thm_wire_implies_valid() -> bool {
    forall|b: Seq<u8>, m: RequestHead| #[trigger] wire_request_head(b, m) ==> valid_request_head(m)
}

/// Unambiguity: an octet string has at most one parse.
pub open spec fn thm_unambiguous() -> bool {
    forall|b: Seq<u8>, m1: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m1) && #[trigger] wire_request_head(b, m2) ==> m1 == m2
}

/// Prefix-freeness: no head is a proper prefix of another head, so the place where a head
/// ends in an octet stream is unambiguous.
pub open spec fn thm_prefix_free() -> bool {
    forall|b1: Seq<u8>, m1: RequestHead, b2: Seq<u8>, m2: RequestHead|
        #[trigger] wire_request_head(b1, m1) && #[trigger] wire_request_head(b2, m2)
            && b1.is_prefix_of(b2) ==> b1 == b2
}

/// Serializer correctness: the canonical spelling of a well-formed head is a wire
/// spelling of that same head.
pub open spec fn thm_serialize_correct() -> bool {
    forall|m: RequestHead|
        valid_request_head(m) ==> wire_request_head(#[trigger] serialize_request_head(m), m)
}

/// parse(serialize(m)) == m: the only parse of the canonical spelling of m is m itself.
pub open spec fn thm_parse_of_serialize() -> bool {
    forall|m: RequestHead, m2: RequestHead|
        valid_request_head(m) && #[trigger] wire_request_head(serialize_request_head(m), m2)
            ==> m2 == m
}

/// Canonical round trip: whatever was parsed can be re-emitted canonically, and the
/// canonical spelling means the same head as the original octets.
pub open spec fn thm_roundtrip() -> bool {
    forall|b: Seq<u8>, m: RequestHead|
        #[trigger] wire_request_head(b, m) ==> wire_request_head(serialize_request_head(m), m)
}

/// Canonical spellings are fixed points: parsing a canonical spelling and serializing
/// again gives back the same octets (serialize(parse(serialize(parse(b)))) == serialize(parse(b))).
pub open spec fn thm_serialize_fixed_point() -> bool {
    forall|b: Seq<u8>, m: RequestHead, m2: RequestHead|
        #[trigger] wire_request_head(b, m) && #[trigger] wire_request_head(serialize_request_head(m), m2)
            ==> serialize_request_head(m2) == serialize_request_head(m)
}

/// Different well-formed heads have different canonical spellings.
pub open spec fn thm_serialize_injective() -> bool {
    forall|m1: RequestHead, m2: RequestHead|
        valid_request_head(m1) && valid_request_head(m2)
            && #[trigger] serialize_request_head(m1) == #[trigger] serialize_request_head(m2)
            ==> m1 == m2
}

/// Strictness (A12, RFC 9110 §5.5): a head contains no control octet other than HTAB and
/// the CR and LF of its line terminators. In particular no NUL (0x00) and no DEL (0x7F).
pub open spec fn thm_no_ctl_bytes() -> bool {
    forall|b: Seq<u8>, m: RequestHead, i: int|
        #[trigger] wire_request_head(b, m) && 0 <= i < b.len()
            ==> ((#[trigger] b[i]) >= 0x20 && b[i] != 0x7F) || b[i] == HTAB || b[i] == CR || b[i] == LF
}

/// Strictness (A11, RFC 9112 §2.2): CR and LF occur in a head only together, as CRLF.
/// Every CR is immediately followed by LF and every LF is immediately preceded by CR.
pub open spec fn thm_no_bare_cr_lf() -> bool {
    forall|b: Seq<u8>, m: RequestHead, i: int|
        #[trigger] wire_request_head(b, m) && 0 <= i < b.len() ==> {
            &&& (#[trigger] b[i]) == CR ==> i + 1 < b.len() && b[i + 1] == LF
            &&& b[i] == LF ==> i >= 1 && b[i - 1] == CR
        }
}

/// Some outcome satisfies the contract for this buffer and these limits.
pub open spec fn contract_satisfiable(buf: Seq<u8>, limits: Limits) -> bool {
    exists|out: ParseOutcome| #[trigger] parse_request_head_contract(buf, limits, out)
}

/// Contract, exhaustive: for every buffer and limits, some outcome satisfies the contract.
pub open spec fn thm_contract_exhaustive() -> bool {
    forall|buf: Seq<u8>, limits: Limits| #[trigger] contract_satisfiable(buf, limits)
}

/// Contract, deterministic where it matters: a Complete answer is the only possible
/// answer. If Complete satisfies the contract, then no other outcome does (same head, same
/// number of consumed octets; neither Incomplete nor Reject). Incomplete and Reject may
/// overlap on doomed input that is still shorter than the head limit (D-017).
pub open spec fn thm_contract_deterministic() -> bool {
    forall|buf: Seq<u8>, limits: Limits, o1: ParseOutcome, o2: ParseOutcome|
        #[trigger] parse_request_head_contract(buf, limits, o1)
            && #[trigger] parse_request_head_contract(buf, limits, o2)
            && o1 is Complete ==> o1 == o2
}

/// Contract, stable under more input: once the answer is Complete or Reject, receiving
/// further octets does not change it.
pub open spec fn thm_contract_stable() -> bool {
    forall|buf: Seq<u8>, ext: Seq<u8>, limits: Limits, out: ParseOutcome|
        #[trigger] parse_request_head_contract(buf, limits, out) && out != ParseOutcome::Incomplete
            ==> #[trigger] parse_request_head_contract(buf + ext, limits, out)
}

} // verus!
