//! Size limits on a request body. RFC 9110 §8.6 and RFC 9112 §7.1 set no limits; both tell
//! recipients to "anticipate potentially large" numerals. Limits are part of acceptance
//! (D-015, D-033): a body that exceeds them is rejected.

use vstd::prelude::*;

verus! {

/// Limits on one request body. Plain data, usable from exec code.
pub struct BodyLimits {
    /// Max octets of content: the Content-Length value, or the total of all chunk-data of a
    /// chunked body. (So every chunk-size is at most this, and fits in a u64.)
    pub max_content_length: u64,
    /// Max octets of the trailer section of a chunked body together with the CRLF that ends
    /// the body, i.e. everything after the last-chunk line "0 CRLF".
    pub max_trailer_len: usize,
    /// Max number of trailer field lines.
    pub max_trailer_fields: usize,
}

/// Sensible limits: the shortest end of a chunked body (no trailer fields, just the final
/// CRLF, 2 octets) fits.
pub open spec fn body_limits_wf(limits: BodyLimits) -> bool {
    2 <= limits.max_trailer_len
}

} // verus!
