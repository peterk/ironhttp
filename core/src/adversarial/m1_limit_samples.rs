//! Concrete A15 samples: octet strings that are (or start like) well-formed heads but
//! exceed a limit, proved to have no accepted prefix under that limit, for every abstract
//! head `m`.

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
use crate::spec::sanity::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;
#[allow(unused_imports)]
use super::m1_sample_tools::*;

verus! {

/// A15 sample 1 (head too long, modelled on corpus/attacks/A15-oversized/06-big-block):
/// the valid 27-octet head "GET / HTTP/1.1 CRLF Host: a CRLF CRLF" (sanity::pos_get_host)
/// has no accepted prefix when `max_head_len` is 26, whatever `m` is.
pub proof fn reject_a15_head_too_long(limits: Limits)
    requires
        limits.max_head_len == 26,
    ensures
        wire_request_head(b_get_host(), m_get_host()),
        !has_accepted_prefix(b_get_host(), limits),
        forall|m: RequestHead| !accepts(b_get_host(), m, limits),
{
    pos_get_host();
    let s = b_get_host();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] accepts(s.subrange(0, n), m, limits) by {
        if accepts(s.subrange(0, n), m, limits) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(b_get_host(), 0) == 27) by (compute_only);
        }
    }
    assert(s.subrange(0, s.len() as int) =~= s);
}

/// A15 sample 2 (too many fields, modelled on A15-oversized/05-many-headers): the same
/// head, which has one field line, has no accepted prefix when `max_fields` is 0.
pub proof fn reject_a15_too_many_fields(limits: Limits)
    requires
        limits.max_fields == 0,
    ensures
        !has_accepted_prefix(b_get_host(), limits),
        forall|m: RequestHead| !accepts(b_get_host(), m, limits),
{
    let s = b_get_host();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] accepts(s.subrange(0, n), m, limits) by {
        if accepts(s.subrange(0, n), m, limits) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(b_get_host(), 0) == 27) by (compute_only);
            assert(s.subrange(0, 27) =~= s);
            assert(count_byte(b_get_host(), LF) == 3) by (compute_only);
            lemma_a15_too_many_fields(s, m, limits);
        }
    }
    assert(s.subrange(0, s.len() as int) =~= s);
}

/// A15 sample 3 (request-line too long, modelled on A15-oversized/01-long-target and
/// 04-long-method): the same head, whose request-line is 14 octets, has no accepted
/// prefix when `max_line_len` is 13.
pub proof fn reject_a15_request_line_too_long(limits: Limits)
    requires
        limits.max_line_len == 13,
    ensures
        !has_accepted_prefix(b_get_host(), limits),
        forall|m: RequestHead| !accepts(b_get_host(), m, limits),
{
    let s = b_get_host();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] accepts(s.subrange(0, n), m, limits) by {
        if accepts(s.subrange(0, n), m, limits) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(b_get_host(), 0) == 27) by (compute_only);
            let p = s.subrange(0, 27);
            assert(find_byte(b_get_host(), CR, 0) == 14) by (compute_only);
            lemma_first_cr_of_prefix(s, 27, 14);
            lemma_first_cr(p, m, 14);
            lemma_a15_request_line_bounded(p, m, limits);
        }
    }
    assert(s.subrange(0, s.len() as int) =~= s);
}

/// "GET / HTTP/1.1 CRLF A: bbbbbbbbbbbbbbbbbbbbbbbb CRLF CRLF" (47 octets; the field line
/// is 27 octets).
pub open spec fn a15_long_value() -> Seq<u8> {
    seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', 13u8, 10u8]
        + seq![b'A', b':', b' ', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b']
        + seq![b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', b'b', 13u8, 10u8, 13u8, 10u8]
}

/// A15 sample 4 (field line too long, modelled on A15-oversized/02-long-value, 03-long-name,
/// 07-long-ows): no accepted prefix when `max_line_len` is 20.
pub proof fn reject_a15_field_line_too_long(limits: Limits)
    requires
        limits.max_line_len == 20,
    ensures
        !has_accepted_prefix(a15_long_value(), limits),
        forall|m: RequestHead| !accepts(a15_long_value(), m, limits),
{
    let s = a15_long_value();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] accepts(s.subrange(0, n), m, limits) by {
        if accepts(s.subrange(0, n), m, limits) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a15_long_value(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(find_byte(a15_long_value(), CR, 16) == 43) by (compute_only);
            assert(find_byte(a15_long_value(), LF, 16) == 44) by (compute_only);
            lemma_find_byte(s, CR, 16);
            lemma_find_byte(s, LF, 16);
            assert forall|k: int| 16 <= k < 43 implies #[trigger] p[k] != CR && p[k] != LF by {
                assert(p[k] == s[k]);
            }
            lemma_a15_line_too_long(p, m, limits, 16, 43);
        }
    }
    assert(s.subrange(0, s.len() as int) =~= s);
}

/// "GET /aaaaaaaaaaaaaaaaaaaaaaaaaaa" (32 octets, no line end yet).
pub open spec fn a15_no_terminator() -> Seq<u8> {
    seq![b'G', b'E', b'T', b' ', b'/', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a']
        + seq![b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a', b'a']
}

/// A15 sample 5 (streaming, modelled on A15-oversized/08-no-terminator): with
/// `max_line_len` 20, Reject is a correct answer on this buffer: however the stream
/// continues, no prefix will be accepted.
pub proof fn reject_a15_no_terminator(limits: Limits, ext: Seq<u8>)
    requires
        limits.max_line_len == 20,
    ensures
        parse_request_head_contract(a15_no_terminator(), limits, ParseOutcome::Reject),
        !has_accepted_prefix(a15_no_terminator() + ext, limits),
{
    let s = a15_no_terminator();
    assert(find_byte(a15_no_terminator(), CR, 0) == 32) by (compute_only);
    lemma_find_byte(s, CR, 0);
    lemma_a15_long_first_line_is_rejectable(s, limits);
}

} // verus!
