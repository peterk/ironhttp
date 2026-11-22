//! What the streaming exec parser must guarantee.
//!
//! The parser is called on a growing buffer `buf` (all octets received so far that have
//! not been consumed by an earlier head). It answers one of three things.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;

verus! {

/// Spec-level result of one call of the head parser.
pub ghost enum ParseOutcome {
    /// The first `consumed` octets of the buffer are a request head, spelling `head`.
    Complete { head: RequestHead, consumed: nat },
    /// No head yet; more octets are needed.
    Incomplete,
    /// No head, and no further octets can ever produce one.
    Reject,
}

/// `bytes` is an acceptable head spelling `m`: grammatical (RFC 9112 §2.1) and within limits.
pub open spec fn accepts(bytes: Seq<u8>, m: RequestHead, limits: Limits) -> bool {
    wire_request_head(bytes, m) && within_limits(bytes, m, limits)
}

/// Some prefix of `buf` is an acceptable head.
pub open spec fn has_accepted_prefix(buf: Seq<u8>, limits: Limits) -> bool {
    exists|n: int, m: RequestHead|
        0 <= n <= buf.len() && #[trigger] accepts(buf.subrange(0, n), m, limits)
}

/// The contract. The exec parser, given buffer contents `buf`, must return a result whose
/// spec-level meaning `out` satisfies this predicate.
///
/// - Complete:   the first `consumed` octets are an acceptable head spelling `head`.
/// - Incomplete: no prefix of `buf` is an acceptable head, and `buf` is still shorter than
///               `max_head_len` (so the parser never buffers more than the limit). The
///               parser is NOT required to detect doomed input at the earliest octet; it
///               may wait, but only below the head limit (D-017).
/// - Reject:     however `buf` is extended, no prefix will ever be an acceptable head.
///               (`ext` may be empty, so this covers `buf` itself.)
pub open spec fn parse_request_head_contract(buf: Seq<u8>, limits: Limits, out: ParseOutcome) -> bool {
    match out {
        ParseOutcome::Complete { head, consumed } => {
            consumed <= buf.len() && accepts(buf.subrange(0, consumed as int), head, limits)
        },
        ParseOutcome::Incomplete => {
            &&& !has_accepted_prefix(buf, limits)
            &&& buf.len() < limits.max_head_len
        },
        ParseOutcome::Reject => {
            forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits)
        },
    }
}

} // verus!
