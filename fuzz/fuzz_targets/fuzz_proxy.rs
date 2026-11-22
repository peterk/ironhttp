//! Fuzz target for the request-side proxy state machine (M3), driven by `difftest::proxy`.
//! UNVERIFIED TEST CODE.
//!
//! Every input is a client stream, checked against P1-P7 of `difftest::proxy_invariants`
//! (hyper and nginx are not used here: P2 re-reads the output with ironhttp's own strict
//! request reader and with httparse + a simple CL/chunked framer), under the test limits and
//! under the tiny limits. The first two input bytes choose the fragmentation cuts (P3); every
//! 8th seed also drives the input byte by byte (inputs up to 400 octets).
//!
//!   P1  proxy == independent model (output octets, status, consumed)
//!   P2  the output re-read by two readers: exactly the forwarded requests, same bodies
//!   P3  fragmentation independence      P4  a second proxy forwards the same requests
//!   P5  nothing after Rejected/Closed; idle() exactly at request boundaries
//!   P6  output <= (8 + pseudonym) x consumed      P7  no panic, no unjustified waiting
#![no_main]

use std::sync::OnceLock;

use difftest::ironhttp::{TEST_LIMITS, TINY_LIMITS};
use difftest::proxy_invariants::{ProxyChecker, ProxyStats};
use difftest::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
use libfuzzer_sys::fuzz_target;

fn checkers() -> &'static [ProxyChecker; 2] {
    static C: OnceLock<[ProxyChecker; 2]> = OnceLock::new();
    C.get_or_init(|| [ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS), ProxyChecker::new(TINY_LIMITS, TINY_BODY_LIMITS)])
}

fuzz_target!(|data: &[u8]| {
    let seed = data.iter().take(2).fold(0u64, |a, b| a << 8 | *b as u64);
    let mut stats = ProxyStats::default();
    for checker in checkers() {
        if let Err(e) = checker.check(data, seed, &mut stats, None, None) {
            panic!("{}", e);
        }
    }
});
