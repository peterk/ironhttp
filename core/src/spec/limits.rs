//! Size limits. RFC 9112 §3 and RFC 9110 §5.4: HTTP sets no limits itself; a server that
//! receives more than it wishes to process must answer with a 4xx. Limits are part of
//! acceptance here: a head that exceeds them is rejected (D-015).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;

verus! {

/// Limits on one request head. Plain data, usable from exec code.
pub struct Limits {
    /// Max octets of the whole head, from the first octet of the method up to and
    /// including the final CRLF CRLF.
    pub max_head_len: usize,
    /// Max number of field lines.
    pub max_fields: usize,
    /// Max octets of any single line (request-line or field-line), its CRLF not counted.
    pub max_line_len: usize,
}

/// Sensible limits: the shortest request-line ("X / HTTP/1.1", 12 octets) fits in a line,
/// and a head consisting of one maximal line plus CRLF CRLF fits in the head limit.
pub open spec fn limits_wf(limits: Limits) -> bool {
    12 <= limits.max_line_len && limits.max_line_len + 4 <= limits.max_head_len
}

/// `s` contains no line-break octet.
pub open spec fn no_cr_lf(s: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != CR && s[k] != LF
}

/// The head `bytes` (a wire spelling of `m`) respects `limits`.
/// The third clause says: every stretch of `bytes` free of CR and LF is at most
/// `max_line_len` long. In a valid head these stretches are exactly the pieces of lines.
pub open spec fn within_limits(bytes: Seq<u8>, m: RequestHead, limits: Limits) -> bool {
    &&& bytes.len() <= limits.max_head_len
    &&& m.fields.len() <= limits.max_fields
    &&& forall|i: int, j: int|
        0 <= i <= j <= bytes.len() && #[trigger] no_cr_lf(bytes.subrange(i, j))
            ==> j - i <= limits.max_line_len
}

} // verus!
