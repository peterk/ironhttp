//! ironhttp-core: the verified, pure, synchronous, sans-IO core of the proxy.
//!
//! Everything in this crate is verified with Verus (see scripts/check.sh).
//! Layout convention (enforced by review, relied on by scripts/check.sh):
//!   core/src/spec/   -- spec fns and ghost types only. Human-audited. Frozen per milestone.
//!   core/src/...     -- exec code and proofs against the spec.
#![forbid(unsafe_code)]

use vstd::prelude::*;

pub mod spec;
pub mod proofs;
pub mod theorems;
pub mod parse;
pub mod serialize;
pub mod theorems_m2;
pub mod theorems_m3;
pub mod theorems_m4;
pub mod framing;
pub mod body;
pub mod adversarial;
pub mod proxy;
pub mod conn;

verus! {

/// M0 smoke test: a trivial verified function proving the toolchain works end to end.
pub fn m0_smoke(a: u8, b: u8) -> (r: u16)
    ensures
        r == a as int + b as int,
{
    a as u16 + b as u16
}

} // verus!
