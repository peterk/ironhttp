//! Helpers for proving that a concrete octet string has no head as a prefix.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::limits::*;
#[allow(unused_imports)]
use crate::spec::contract::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;

verus! {

/// No prefix of `s` (including `s` itself) is a head, for any abstract head.
pub open spec fn no_head_prefix(s: Seq<u8>) -> bool {
    forall|n: int, m: RequestHead| 0 <= n <= s.len() ==> !#[trigger] wire_request_head(s.subrange(0, n), m)
}

/// CR LF CR LF sits at `k..k+4`.
pub open spec fn crlfcrlf_at(s: Seq<u8>, k: int) -> bool {
    0 <= k && k + 4 <= s.len() && s[k] == CR && s[k + 1] == LF && s[k + 2] == CR && s[k + 3] == LF
}

/// End index (k + 4) of the first CR LF CR LF starting at some k in `lo..hi`, or -1.
/// Computable; divide-and-conquer for logarithmic evaluation depth.
pub open spec fn find_end_in(s: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo {
        -1
    } else if hi == lo + 1 {
        if crlfcrlf_at(s, lo) {
            lo + 4
        } else {
            -1
        }
    } else {
        let mid = lo + (hi - lo) / 2;
        let r = find_end_in(s, lo, mid);
        if r >= 0 {
            r
        } else {
            find_end_in(s, mid, hi)
        }
    }
}

/// End index of the first CR LF CR LF of `s` at or after `k`, or -1.
pub open spec fn find_end(s: Seq<u8>, k: int) -> int {
    find_end_in(s, k, s.len() as int)
}

pub proof fn lemma_find_end_in(s: Seq<u8>, lo: int, hi: int)
    requires
        0 <= lo <= hi,
    ensures
        find_end_in(s, lo, hi) == -1 ==> forall|k: int| lo <= k < hi ==> !crlfcrlf_at(s, k),
        find_end_in(s, lo, hi) != -1 ==> lo <= find_end_in(s, lo, hi) - 4 < hi && crlfcrlf_at(
            s,
            find_end_in(s, lo, hi) - 4,
        ) && forall|k: int| lo <= k < find_end_in(s, lo, hi) - 4 ==> !crlfcrlf_at(s, k),
    decreases hi - lo,
{
    if hi > lo + 1 {
        let mid = lo + (hi - lo) / 2;
        lemma_find_end_in(s, lo, mid);
        lemma_find_end_in(s, mid, hi);
    }
}

/// If a prefix of `s` is a head, it ends exactly at the first CR LF CR LF of `s`.
pub proof fn lemma_head_end_is_find_end(s: Seq<u8>, n: int, m: RequestHead)
    requires
        0 <= n <= s.len(),
        wire_request_head(s.subrange(0, n), m),
    ensures
        find_end(s, 0) == n,
        n >= 16,
{
    let p = s.subrange(0, n);
    lemma_head_ends_crlfcrlf(p, m);
    assert(p[n - 4] == s[n - 4] && p[n - 3] == s[n - 3] && p[n - 2] == s[n - 2] && p[n - 1] == s[n - 1]);
    assert(crlfcrlf_at(s, n - 4));
    lemma_find_end_in(s, 0, s.len() as int);
    let r = find_end(s, 0);
    if r != n {
        assert(r != -1);
        assert(r - 4 < n - 4);
        let k = r - 4;
        assert(p[k] == s[k] && p[k + 1] == s[k + 1] && p[k + 2] == s[k + 2] && p[k + 3] == s[k + 3]);
        lemma_crlfcrlf_only_at_end(p, m, k);
    }
}

pub proof fn lemma_no_head_prefix_whole(s: Seq<u8>)
    requires
        no_head_prefix(s),
    ensures
        forall|m: RequestHead| !wire_request_head(s, m),
        forall|limits: Limits| !has_accepted_prefix(s, limits),
{
    assert(s.subrange(0, s.len() as int) =~= s);
    assert forall|limits: Limits| !has_accepted_prefix(s, limits) by {
        if has_accepted_prefix(s, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= s.len() && #[trigger] accepts(s.subrange(0, n), m, limits);
            assert(wire_request_head(s.subrange(0, n), m));
        }
    }
}

/// From a computed `find_byte(s, COLON, i) >= j`: no colon in `i..j` of the prefix.
pub proof fn lemma_no_colon_in_prefix(s: Seq<u8>, n: int, i: int, j: int)
    requires
        0 <= i <= j <= n <= s.len(),
        find_byte(s, COLON, i) >= j,
    ensures
        forall|k: int| i <= k < j ==> #[trigger] s.subrange(0, n)[k] != COLON,
{
    lemma_find_byte(s, COLON, i);
    assert forall|k: int| i <= k < j implies #[trigger] s.subrange(0, n)[k] != COLON by {
        assert(s.subrange(0, n)[k] == s[k]);
    }
}

/// From a computed `find_byte(s, CR, 0) == e`: `e` is the first CR of the prefix.
pub proof fn lemma_first_cr_of_prefix(s: Seq<u8>, n: int, e: int)
    requires
        0 <= e < n <= s.len(),
        find_byte(s, CR, 0) == e,
    ensures
        first_cr(s.subrange(0, n), e),
{
    lemma_find_byte(s, CR, 0);
    let p = s.subrange(0, n);
    assert(p[e] == s[e]);
    assert forall|k: int| 0 <= k < e implies p[k] != CR by {
        assert(p[k] == s[k]);
    }
}

} // verus!
