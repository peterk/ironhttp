//! Fuzz target for the verified request-head parser. UNVERIFIED TEST CODE.
//!
//! Every input is checked against the invariants I1-I4 of `difftest::invariants` (I5, no
//! panic, is implicit), twice: under the test limits and under tiny limits, so that short
//! inputs reach the limit paths (D-015). The first two input bytes choose the split points
//! for the streaming check I3.
//!
//!   I1  ironhttp Complete ==> httparse accepts the identical head, same consumed length
//!   I2  ironhttp == policy model, except Incomplete where the model rejects (D-017)
//!   I3  a prefix parses to Incomplete or to the final answer; Reject is permanent
//!   I4  serialize(parse(x)) re-parses to the same head and is a byte-level fixed point
#![no_main]

use std::sync::OnceLock;

use difftest::invariants::{Checker, Stats};
use difftest::ironhttp::{TEST_LIMITS, TINY_LIMITS};
use libfuzzer_sys::fuzz_target;

fn checkers() -> &'static [Checker; 2] {
    static C: OnceLock<[Checker; 2]> = OnceLock::new();
    C.get_or_init(|| [Checker::new(TEST_LIMITS), Checker::new(TINY_LIMITS)])
}

fuzz_target!(|data: &[u8]| {
    let seed = data.iter().take(2).fold(0u64, |a, b| a << 8 | *b as u64);
    let mut stats = Stats::default();
    for checker in checkers() {
        if let Err(e) = checker.check(data, seed, &mut stats) {
            panic!("{}", e);
        }
    }
});
