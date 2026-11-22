//! Adapter for the parser under test: `ironhttp_core`'s verified request-head parser
//! (`ironhttp_core::parse::head::parse_request_head`) and serializer
//! (`ironhttp_core::serialize::serialize_request_head`).
//!
//! This file is unverified glue: it copies the spans the verified parser returns out of the
//! buffer. difftest depends on core - never the other way round.

use ironhttp_core::parse::head::parse_request_head;
use ironhttp_core::parse::types::{ParseResult, Span};
use ironhttp_core::serialize::serialize_request_head;
use ironhttp_core::spec::limits::Limits;

use crate::model::ModelLimits;
use crate::{HeadParser, Verdict};

/// `true`: [`Ironhttp`] calls the real parser.
pub const WIRED: bool = true;

/// The limits (D-015) all differential tests use unless they say otherwise. The spec leaves
/// the values to configuration; these are the lead's suggestion for testing. Corpus class
/// A15 has boundary samples at exactly these values.
pub const TEST_LIMITS: ModelLimits = ModelLimits { max_head_len: 65536, max_fields: 128, max_line_len: 16384 };

/// Tiny limits, so that short generated / fuzzed inputs hit every limit path.
pub const TINY_LIMITS: ModelLimits = ModelLimits { max_head_len: 96, max_fields: 3, max_line_len: 40 };

/// Effectively no limits (still `limits_wf`): used to re-parse serializer output.
pub const NO_LIMITS: ModelLimits =
    ModelLimits { max_head_len: usize::MAX, max_fields: usize::MAX, max_line_len: usize::MAX - 4 };

pub struct Ironhttp {
    pub limits: ModelLimits,
}

impl Default for Ironhttp {
    fn default() -> Self {
        Ironhttp::new(TEST_LIMITS)
    }
}

fn bytes(buf: &[u8], s: &Span) -> Vec<u8> {
    buf[s.start..s.end].to_vec()
}

impl Ironhttp {
    pub fn new(limits: ModelLimits) -> Self {
        // `limits_wf`, the precondition of parse_request_head (checked here because a plain
        // build erases Verus preconditions).
        assert!(limits.max_line_len >= 12 && limits.max_line_len.checked_add(4).is_some_and(|v| v <= limits.max_head_len));
        Ironhttp { limits }
    }

    fn core_limits(&self) -> Limits {
        Limits {
            max_head_len: self.limits.max_head_len,
            max_fields: self.limits.max_fields,
            max_line_len: self.limits.max_line_len,
        }
    }

    /// The verdict and, for `Accept`, the number of octets the head occupies (`consumed`).
    pub fn parse_full(&self, buf: &[u8]) -> (Verdict, usize) {
        match parse_request_head(buf, &self.core_limits()) {
            ParseResult::Complete { head, consumed } => (
                Verdict::Accept {
                    method: bytes(buf, &head.method),
                    target: bytes(buf, &head.target),
                    headers: head.fields.iter().map(|f| (bytes(buf, &f.name), bytes(buf, &f.value))).collect(),
                },
                consumed,
            ),
            ParseResult::Incomplete => (Verdict::Incomplete, 0),
            ParseResult::Reject => (Verdict::Reject, 0),
        }
    }

    /// The verified serializer applied to the parse of `buf`: the canonical spelling (D-014)
    /// of the accepted head, or `None` if no head was accepted.
    pub fn canonical(&self, buf: &[u8]) -> Option<Vec<u8>> {
        match parse_request_head(buf, &self.core_limits()) {
            ParseResult::Complete { head, .. } => {
                let mut out = Vec::new();
                serialize_request_head(&head, buf, &mut out);
                Some(out)
            }
            _ => None,
        }
    }
}

impl HeadParser for Ironhttp {
    fn name(&self) -> &'static str {
        "ironhttp"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        self.parse_full(buf).0
    }
}

/// Kani harness on the verified parser itself (bounded model checking of the *compiled* exec
/// code, as a cross-check of the erasure of ghost code; `cargo kani -p difftest`).
#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// For every buffer of up to 6 octets and small well-formed limits: no panic, no
    /// out-of-bounds access, never Complete (the shortest head has 16 octets), and Reject
    /// exactly when the buffer is CRLF CRLF-terminated at offset <= 2 or has reached max_head_len.
    #[kani::proof]
    #[kani::unwind(8)]
    fn parse_request_head_short_inputs() {
        let buf: [u8; 6] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let limits = Limits { max_head_len: 16, max_fields: 2, max_line_len: 12 };
        let b = &buf[..len];
        let has_end = len >= 4 && (0..=len - 4).any(|i| b[i] == 13 && b[i + 1] == 10 && b[i + 2] == 13 && b[i + 3] == 10);
        match parse_request_head(b, &limits) {
            ParseResult::Complete { .. } => assert!(false),
            ParseResult::Reject => assert!(has_end),
            ParseResult::Incomplete => assert!(!has_end),
        }
    }
}
