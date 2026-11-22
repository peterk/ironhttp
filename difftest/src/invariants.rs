//! The invariants every input must satisfy for the wired ironhttp parser. One implementation,
//! used by the tests, by the bulk runner and by the fuzz target.
//!
//!   I1  ironhttp Complete  ==>  httparse accepts the identical head (method, target, field
//!       names with their case and order, OWS-trimmed values) with the same consumed length.
//!   I2  ironhttp and the policy model (with the same limits) agree exactly - verdict, head
//!       and consumed length - except that ironhttp may say Incomplete where the model
//!       already rejects (D-017; counted) - and only if the contract's conditions for
//!       Incomplete hold: buffer shorter than max_head_len and no CRLF CRLF in it. An
//!       Incomplete answer outside those conditions is a violation.
//!   I3  streaming consistency: for a prefix `p` of the input, parse(p) is Incomplete or equal
//!       to parse(input); a Reject on a prefix stays a Reject; a prefix that contains the
//!       whole accepted head gives the same Complete.
//!   I4  serialize(parse(x)) re-parses to the same head, consuming all of it, and is a
//!       byte-level fixed point of parse-then-serialize.
//!   I5  nothing panics (a panic is a test failure / fuzz crash by itself).
//!
//! A finding that is not an invariant violation but is counted: the canonical spelling of an
//! accepted head can exceed the limits the head itself was accepted under (D-014 adds one SP
//! after the colon), see `Stats::canonical_over_limit`.

use crate::gen::Rng;
use crate::httparse_ref::Httparse;
use crate::ironhttp::{Ironhttp, NO_LIMITS};
use crate::model::{diagnose_limited, incomplete_permitted, ModelLimits, R_LIMIT};
use crate::{esc_max, Verdict};

#[derive(Default, Debug, Clone)]
pub struct Stats {
    pub inputs: u64,
    pub complete: u64,
    pub reject: u64,
    pub incomplete: u64,
    /// I2's permitted difference: ironhttp Incomplete, model Reject (D-017).
    pub d017_incomplete_where_model_rejects: u64,
    /// Prefixes parsed for I3.
    pub prefixes: u64,
    /// Accepted heads whose canonical spelling is rejected under the same limits.
    pub canonical_over_limit: u64,
}

pub struct Checker {
    pub limits: ModelLimits,
    iron: Ironhttp,
    iron_unlimited: Ironhttp,
    httparse: Httparse,
}

impl Checker {
    pub fn new(limits: ModelLimits) -> Self {
        Checker {
            limits,
            iron: Ironhttp::new(limits),
            iron_unlimited: Ironhttp::new(NO_LIMITS),
            // One more than ironhttp can accept, so httparse's own bound never interferes.
            httparse: Httparse { max_headers: limits.max_fields.min(1 << 16) + 1 },
        }
    }

    /// Check I1-I4 on `buf`. `seed` picks the random split points of I3.
    pub fn check(&self, buf: &[u8], seed: u64, stats: &mut Stats) -> Result<(), String> {
        let fail = |what: &str, detail: String| {
            Err(format!("{} VIOLATED (limits {:?}): {}\n  input ({} bytes): {}", what, self.limits, detail, buf.len(), esc_max(buf, 600)))
        };
        stats.inputs += 1;
        let (iv, ic) = self.iron.parse_full(buf);
        let model = diagnose_limited(buf, &self.limits);

        // Any Incomplete must satisfy the contract's own conditions, whatever the model says:
        // buffer below max_head_len and no CRLF CRLF in it.
        if iv == Verdict::Incomplete && !incomplete_permitted(buf, &self.limits) {
            return fail("I2", format!("ironhttp Incomplete on a buffer that is terminated (CRLF CRLF) or has reached max_head_len; model: {:?} ({})", model.verdict.kind(), model.reason));
        }

        // I2
        match (&iv, &model.verdict) {
            // D-017 - only reachable when incomplete_permitted held above.
            (Verdict::Incomplete, Verdict::Reject) => stats.d017_incomplete_where_model_rejects += 1,
            (a, b) if a == b && ic == model.consumed => {}
            (a, b) => {
                return fail("I2", format!("ironhttp {:?} consumed {} vs model {:?} consumed {} ({})", a, ic, b, model.consumed, model.reason))
            }
        }
        match iv {
            Verdict::Accept { .. } => stats.complete += 1,
            Verdict::Reject => stats.reject += 1,
            _ => stats.incomplete += 1,
        }

        // I1
        if iv.is_accept() {
            let (hv, hl) = self.httparse.parse_with_len(buf);
            if hv != iv || hl != ic {
                return fail("I1", format!("ironhttp {:?} consumed {} vs httparse {:?} consumed {}", iv, ic, hv, hl));
            }
        }

        // I3
        let mut rng = Rng::new(seed ^ 0x5bd1_e995_9d2c_4f1b);
        let mut cuts = vec![0, buf.len() / 2, buf.len().saturating_sub(1)];
        if iv.is_accept() {
            cuts.extend([ic - 1, ic]);
        }
        for _ in 0..3 {
            cuts.push(rng.below(buf.len() + 1));
        }
        for cut in cuts {
            if cut >= buf.len() {
                continue; // the whole input is the final answer itself
            }
            stats.prefixes += 1;
            let (pv, pc) = self.iron.parse_full(&buf[..cut]);
            let ok = match &pv {
                Verdict::Incomplete => !(iv.is_accept() && cut >= ic),
                Verdict::Reject => iv == Verdict::Reject,
                _ => pv == iv && pc == ic,
            };
            if !ok {
                return fail("I3", format!("prefix of {} bytes gives {:?} (consumed {}), whole input gives {:?} (consumed {})", cut, pv, pc, iv, ic));
            }
        }

        // I4
        if iv.is_accept() {
            let canon = self.iron.canonical(buf).expect("canonical of an accepted head");
            let (yv, yc) = self.iron_unlimited.parse_full(&canon);
            if yv != iv || yc != canon.len() {
                return fail("I4", format!("canonical {} re-parses to {:?} consuming {} of {}", esc_max(&canon, 300), yv, yc, canon.len()));
            }
            if self.iron_unlimited.canonical(&canon).as_deref() != Some(&canon[..]) {
                return fail("I4", format!("canonical spelling is not a fixed point: {}", esc_max(&canon, 300)));
            }
            // Under the original limits the canonical spelling is either the same head again
            // or rejected for size - nothing else.
            let (lv, _) = self.iron.parse_full(&canon);
            if lv != iv {
                let why = diagnose_limited(&canon, &self.limits);
                if lv == Verdict::Reject && why.reason == R_LIMIT {
                    stats.canonical_over_limit += 1;
                } else {
                    return fail("I4", format!("canonical spelling gives {:?} under the original limits", lv));
                }
            }
        }
        Ok(())
    }
}
