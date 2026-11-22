//! Lemmas about the numerals of M2: `hex_value`, `hex_digits`, `decimal_value`.
//! Everything here is linear arithmetic (multiplication and division by the literals 10
//! and 16 only); no nonlinear reasoning is used.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;

verus! {

/// Appending one hex digit.
pub proof fn lemma_hex_push(s: Seq<u8>, c: u8)
    ensures
        hex_value(s.push(c)) == 16 * hex_value(s) + hexdig_value(c),
{
    assert(s.push(c).drop_last() =~= s);
    assert(s.push(c).last() == c);
}

/// One more digit of a prefix.
pub proof fn lemma_hex_take_step(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        hex_value(s.subrange(0, k + 1)) == 16 * hex_value(s.subrange(0, k)) + hexdig_value(s[k]),
{
    let a = s.subrange(0, k + 1);
    assert(a.drop_last() =~= s.subrange(0, k));
    assert(a.last() == s[k]);
}

pub proof fn lemma_hex_empty(s: Seq<u8>)
    requires
        s.len() == 0,
    ensures
        hex_value(s) == 0,
{
}

/// The value of a prefix is at most the value of the whole.
pub proof fn lemma_hex_prefix_le(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        hex_value(s.subrange(0, k)) <= hex_value(s),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);
    } else {
        lemma_hex_take_step(s, k);
        lemma_hex_prefix_le(s, k + 1);
    }
}

/// A hex digit other than "0" has a value of at least 1; every hex digit is below 16.
pub proof fn lemma_hexdig_range(b: u8)
    ensures
        hexdig_value(b) <= 15,
        is_hexdig(b) && b != 0x30 ==> hexdig_value(b) >= 1,
{
}

/// A strict chunk-size is at least 1.
pub proof fn lemma_hex_pos(s: Seq<u8>)
    requires
        is_chunk_size(s),
    ensures
        hex_value(s) >= 1,
{
    lemma_hex_take_step(s, 0);
    lemma_hex_empty(s.subrange(0, 0));
    assert(is_hexdig(s[0]));
    lemma_hexdig_range(s[0]);
    lemma_hex_prefix_le(s, 1);
}

/// 16 to the power k.
pub open spec fn pow16(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        16 * pow16((k - 1) as nat)
    }
}

/// With no leading zero, k digits denote at least 16^(k-1).
pub proof fn lemma_hex_lower(s: Seq<u8>, k: int)
    requires
        is_chunk_size(s),
        1 <= k <= s.len(),
    ensures
        hex_value(s.subrange(0, k)) >= pow16((k - 1) as nat),
    decreases k,
{
    lemma_hex_take_step(s, k - 1);
    if k == 1 {
        lemma_hex_empty(s.subrange(0, 0));
        assert(is_hexdig(s[0]));
        lemma_hexdig_range(s[0]);
    } else {
        lemma_hex_lower(s, k - 1);
    }
}

pub proof fn lemma_pow16_16()
    ensures
        pow16(16) == 0x1_0000_0000_0000_0000,
{
    assert(pow16(0) == 1);
    assert(pow16(1) == 0x10);
    assert(pow16(2) == 0x100);
    assert(pow16(3) == 0x1000);
    assert(pow16(4) == 0x1_0000);
    assert(pow16(5) == 0x10_0000);
    assert(pow16(6) == 0x100_0000);
    assert(pow16(7) == 0x1000_0000);
    assert(pow16(8) == 0x1_0000_0000);
    assert(pow16(9) == 0x10_0000_0000);
    assert(pow16(10) == 0x100_0000_0000);
    assert(pow16(11) == 0x1000_0000_0000);
    assert(pow16(12) == 0x1_0000_0000_0000);
    assert(pow16(13) == 0x10_0000_0000_0000);
    assert(pow16(14) == 0x100_0000_0000_0000);
    assert(pow16(15) == 0x1000_0000_0000_0000);
}

/// A strict chunk-size whose value fits a u64 has at most 16 digits.
pub proof fn lemma_hex_len_bound(s: Seq<u8>)
    requires
        is_chunk_size(s),
        hex_value(s) <= u64::MAX,
    ensures
        s.len() <= 16,
{
    if s.len() >= 17 {
        lemma_hex_lower(s, 17);
        lemma_pow16_16();
        lemma_hex_prefix_le(s, 17);
        assert(false);
    }
}

/// The canonical hex spelling of n >= 1 is a strict chunk-size of value n; of 0 it is "0".
pub proof fn lemma_hex_digits(n: nat)
    ensures
        hex_digits(n).len() >= 1,
        all_hexdig(hex_digits(n)),
        hex_value(hex_digits(n)) == n,
        n >= 1 ==> hex_digits(n)[0] != 0x30,
    decreases n,
{
    if n < 16 {
        let s = seq![hexdig_of(n)];
        assert(hex_digits(n) == s);
        assert(s =~= Seq::<u8>::empty().push(hexdig_of(n)));
        lemma_hex_push(Seq::<u8>::empty(), hexdig_of(n));
        assert(hexdig_value(hexdig_of(n)) == n);
        assert(is_hexdig(s[0]));
    } else {
        let hi = n / 16;
        let lo = n % 16;
        lemma_hex_digits(hi);
        let a = hex_digits(hi);
        let c = hexdig_of(lo);
        assert(hex_digits(n) =~= a.push(c));
        lemma_hex_push(a, c);
        assert(hexdig_value(c) == lo);
        assert(is_hexdig(c));
        assert(n == 16 * hi + lo);
        assert(a.push(c)[0] == a[0]);
        assert forall|i: int| 0 <= i < a.push(c).len() implies is_hexdig(#[trigger] a.push(c)[i]) by {
            if i < a.len() {
                assert(is_hexdig(a[i]));
            }
        }
    }
}

/// One more digit of a prefix of a decimal numeral.
pub proof fn lemma_dec_take_step(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        decimal_value(s.subrange(0, k + 1)) == 10 * decimal_value(s.subrange(0, k)) + digit_value(s[k]),
{
    let a = s.subrange(0, k + 1);
    assert(a.drop_last() =~= s.subrange(0, k));
    assert(a.last() == s[k]);
}

/// The value of a prefix is at most the value of the whole.
pub proof fn lemma_dec_prefix_le(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        decimal_value(s.subrange(0, k)) <= decimal_value(s),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);
    } else {
        lemma_dec_take_step(s, k);
        lemma_dec_prefix_le(s, k + 1);
    }
}

} // verus!
