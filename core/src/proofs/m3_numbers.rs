//! M3: the canonical decimal spelling of a Content-Length value.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::transform::*;

verus! {

/// 10^k.
pub open spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        10 * pow10((k - 1) as nat)
    }
}

/// The canonical decimal spelling of n: digits, value n, no leading zero.
pub proof fn lemma_decimal_digits(n: nat)
    ensures
        decimal_digits(n).len() >= 1,
        forall|i: int| 0 <= i < decimal_digits(n).len() ==> is_digit(#[trigger] decimal_digits(n)[i]),
        decimal_value(decimal_digits(n)) == n,
        n >= 1 ==> decimal_digits(n)[0] != 0x30,
        decimal_digits(n).len() >= 2 ==> n >= 10,
    decreases n,
{
    if n < 10 {
        let s = seq![(0x30 + n) as u8];
        assert(decimal_digits(n) == s);
        assert(s.drop_last() =~= Seq::<u8>::empty());
        assert(decimal_value(s) == 10 * decimal_value(s.drop_last()) + digit_value(s.last()));
    } else {
        let hi = n / 10;
        let lo = n % 10;
        lemma_decimal_digits(hi);
        let a = decimal_digits(hi);
        let c = (0x30 + lo) as u8;
        let s = a + seq![c];
        assert(decimal_digits(n) == s);
        assert(s.drop_last() =~= a);
        assert(s.last() == c);
        assert(digit_value(c) == lo);
        assert(n == 10 * hi + lo);
        assert(s[0] == a[0]);
        assert forall|i: int| 0 <= i < s.len() implies is_digit(#[trigger] s[i]) by {
            if i < a.len() {
                assert(s[i] == a[i]);
            }
        }
    }
}

/// n < 10^k (k >= 1) has at most k canonical digits.
pub proof fn lemma_decimal_digits_len(n: nat, k: nat)
    requires
        k >= 1,
        n < pow10(k),
    ensures
        decimal_digits(n).len() <= k,
    decreases n,
{
    if n >= 10 {
        let hi = n / 10;
        if k == 1 {
            assert(pow10(1) == 10 * pow10(0));
            assert(false);
        }
        let k1 = (k - 1) as nat;
        assert(pow10(k) == 10 * pow10(k1));
        assert(hi < pow10(k1)) by (nonlinear_arith)
            requires
                hi == n / 10,
                n < 10 * pow10(k1),
        ;
        lemma_decimal_digits_len(hi, k1);
        assert(decimal_digits(n) == decimal_digits(hi) + seq![(0x30 + n % 10) as u8]);
    }
}

pub proof fn lemma_pow10_20()
    ensures
        0xffff_ffff_ffff_ffffnat < pow10(20),
{
    reveal_with_fuel(pow10, 21);
    assert(pow10(20) == 100000000000000000000nat);
}

} // verus!
