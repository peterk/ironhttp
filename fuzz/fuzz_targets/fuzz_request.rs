//! Fuzz target for the whole-request pipeline (M2): verified head parser + framing decision +
//! body decoder, driven by `difftest::request`. UNVERIFIED TEST CODE.
//!
//! Every input is checked against R1-R6 of `difftest::req_invariants`, twice: under the test
//! limits (head TEST_LIMITS, body TEST_BODY_LIMITS) and under tiny limits (TINY_LIMITS,
//! TINY_BODY_LIMITS) so that short inputs reach the body-limit paths. The first two input
//! bytes choose the fragmentation cuts (R2) and the garbage appended (R3); every 8th seed
//! also drives the input byte by byte.
//!
//!   R1  ironhttp == policy model (verdict, stage, consumed, body, trailers), except the
//!       permitted "still waiting" answers (D-017 head, D-040 body) under their conditions
//!   R2  any fragmentation gives the same answer (and satisfies R1)
//!   R3  Done is exact: truncating to / appending garbage after `consumed` changes nothing
//!   R4  chunked re-serialization decodes back identically and is a fixed point
//!   R5  no panic
//!   R6  bounded buffering, content never above max_content_length, well-formed steps
#![no_main]

use std::sync::OnceLock;

use difftest::ironhttp::{TEST_LIMITS, TINY_LIMITS};
use difftest::req_invariants::{ReqChecker, ReqStats};
use difftest::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
use libfuzzer_sys::fuzz_target;

fn checkers() -> &'static [ReqChecker; 2] {
    static C: OnceLock<[ReqChecker; 2]> = OnceLock::new();
    C.get_or_init(|| [ReqChecker::new(TEST_LIMITS, TEST_BODY_LIMITS), ReqChecker::new(TINY_LIMITS, TINY_BODY_LIMITS)])
}

fuzz_target!(|data: &[u8]| {
    let seed = data.iter().take(2).fold(0u64, |a, b| a << 8 | *b as u64);
    let mut stats = ReqStats::default();
    for checker in checkers() {
        if let Err(e) = checker.check(data, seed, &mut stats) {
            panic!("{}", e);
        }
    }
});
