//! Concrete octet samples of the M1 attack classes, each proved to be refused: no prefix of
//! the sample is a head (so the whole sample is not a head either, and a streaming parser
//! can never answer Complete on it).
//!
//! GENERATED from corpus/attacks by the reviewer's script; octets are the raw file contents.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use super::m1_structure::*;
#[allow(unused_imports)]
use super::m1_attacks::*;
#[allow(unused_imports)]
use super::m1_sample_tools::*;

verus! {

/// A09 sample `a09_cl_space` (corpus/attacks/A09-space-before-colon/01-cl-space.http, 61 octets):
///   POST / HTTP/1.1<CR><LF>Host: localhost<CR><LF>Content-Length : 5<CR><LF><CR><LF>hello
pub open spec fn a09_cl_space() -> Seq<u8> {
    seq![80u8, 79u8, 83u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 67u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 76u8, 101u8, 110u8, 103u8, 116u8, 104u8]
        + seq![32u8, 58u8, 32u8, 53u8, 13u8, 10u8, 13u8, 10u8, 104u8, 101u8, 108u8, 108u8, 111u8]
}

/// No prefix of `a09_cl_space` (in particular not the whole of it) is a head: the line starting at 34 has SP at 48, before its first colon.
pub proof fn reject_a09_cl_space()
    ensures
        no_head_prefix(a09_cl_space()),
        forall|m: RequestHead| !wire_request_head(a09_cl_space(), m),
{
    let s = a09_cl_space();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_cl_space(), 0) == 56) by (compute_only);
            let p = s.subrange(0, 56);
            assert(find_byte(a09_cl_space(), COLON, 34) == 49) by (compute_only);
            lemma_no_colon_in_prefix(s, 56, 34, 48);
            assert(p[33] == 10u8 && p[48] == 32u8);
            lemma_a09_no_ws_before_colon(p, m, 34, 48);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_cl_tab` (corpus/attacks/A09-space-before-colon/02-cl-tab.http, 61 octets):
///   POST / HTTP/1.1<CR><LF>Host: localhost<CR><LF>Content-Length<HT>: 5<CR><LF><CR><LF>hello
pub open spec fn a09_cl_tab() -> Seq<u8> {
    seq![80u8, 79u8, 83u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 67u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 76u8, 101u8, 110u8, 103u8, 116u8, 104u8]
        + seq![9u8, 58u8, 32u8, 53u8, 13u8, 10u8, 13u8, 10u8, 104u8, 101u8, 108u8, 108u8, 111u8]
}

/// No prefix of `a09_cl_tab` (in particular not the whole of it) is a head: the line starting at 34 has HTAB at 48, before its first colon.
pub proof fn reject_a09_cl_tab()
    ensures
        no_head_prefix(a09_cl_tab()),
        forall|m: RequestHead| !wire_request_head(a09_cl_tab(), m),
{
    let s = a09_cl_tab();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_cl_tab(), 0) == 56) by (compute_only);
            let p = s.subrange(0, 56);
            assert(find_byte(a09_cl_tab(), COLON, 34) == 49) by (compute_only);
            lemma_no_colon_in_prefix(s, 56, 34, 48);
            assert(p[33] == 10u8 && p[48] == 9u8);
            lemma_a09_no_ws_before_colon(p, m, 34, 48);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_host_space` (corpus/attacks/A09-space-before-colon/05-host-space.http, 36 octets):
///   GET / HTTP/1.1<CR><LF>Host : localhost<CR><LF><CR><LF>
pub open spec fn a09_host_space() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 32u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a09_host_space` (in particular not the whole of it) is a head: the line starting at 16 has SP at 20, before its first colon.
pub proof fn reject_a09_host_space()
    ensures
        no_head_prefix(a09_host_space()),
        forall|m: RequestHead| !wire_request_head(a09_host_space(), m),
{
    let s = a09_host_space();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_host_space(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(find_byte(a09_host_space(), COLON, 16) == 21) by (compute_only);
            lemma_no_colon_in_prefix(s, 36, 16, 20);
            assert(p[15] == 10u8 && p[20] == 32u8);
            lemma_a09_no_ws_before_colon(p, m, 16, 20);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_x_tab` (corpus/attacks/A09-space-before-colon/06-x-tab.http, 48 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-Foo<HT>: bar<CR><LF><CR><LF>
pub open spec fn a09_x_tab() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 111u8, 111u8, 9u8, 58u8, 32u8, 98u8, 97u8, 114u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a09_x_tab` (in particular not the whole of it) is a head: the line starting at 33 has HTAB at 38, before its first colon.
pub proof fn reject_a09_x_tab()
    ensures
        no_head_prefix(a09_x_tab()),
        forall|m: RequestHead| !wire_request_head(a09_x_tab(), m),
{
    let s = a09_x_tab();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_x_tab(), 0) == 48) by (compute_only);
            let p = s.subrange(0, 48);
            assert(find_byte(a09_x_tab(), COLON, 33) == 39) by (compute_only);
            lemma_no_colon_in_prefix(s, 48, 33, 38);
            assert(p[32] == 10u8 && p[38] == 9u8);
            lemma_a09_no_ws_before_colon(p, m, 33, 38);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_space_in_name` (corpus/attacks/A09-space-before-colon/08-space-in-name.http, 49 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>Foo bar: baz<CR><LF><CR><LF>
pub open spec fn a09_space_in_name() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 70u8, 111u8, 111u8, 32u8, 98u8, 97u8, 114u8, 58u8, 32u8, 98u8, 97u8, 122u8, 13u8, 10u8, 13u8]
        + seq![10u8]
}

/// No prefix of `a09_space_in_name` (in particular not the whole of it) is a head: the line starting at 33 has SP at 36, before its first colon.
pub proof fn reject_a09_space_in_name()
    ensures
        no_head_prefix(a09_space_in_name()),
        forall|m: RequestHead| !wire_request_head(a09_space_in_name(), m),
{
    let s = a09_space_in_name();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_space_in_name(), 0) == 49) by (compute_only);
            let p = s.subrange(0, 49);
            assert(find_byte(a09_space_in_name(), COLON, 33) == 40) by (compute_only);
            lemma_no_colon_in_prefix(s, 49, 33, 36);
            assert(p[32] == 10u8 && p[36] == 32u8);
            lemma_a09_no_ws_before_colon(p, m, 33, 36);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_no_colon` (corpus/attacks/A09-space-before-colon/09-no-colon.http, 40 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>Foo<CR><LF><CR><LF>
pub open spec fn a09_no_colon() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 70u8, 111u8, 111u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a09_no_colon` (in particular not the whole of it) is a head: the line 33..36 has no colon.
pub proof fn reject_a09_no_colon()
    ensures
        no_head_prefix(a09_no_colon()),
        forall|m: RequestHead| !wire_request_head(a09_no_colon(), m),
{
    let s = a09_no_colon();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_no_colon(), 0) == 40) by (compute_only);
            let p = s.subrange(0, 40);
            assert(find_byte(a09_no_colon(), COLON, 33) == 40) by (compute_only);
            lemma_no_colon_in_prefix(s, 40, 33, 36);
            assert(p[32] == 10u8 && p[36] == 13u8);
            lemma_no_colonless_line(p, m, 33, 36);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A09 sample `a09_empty_name` (corpus/attacks/A09-space-before-colon/10-empty-name.http, 44 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>: value<CR><LF><CR><LF>
pub open spec fn a09_empty_name() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 58u8, 32u8, 118u8, 97u8, 108u8, 117u8, 101u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a09_empty_name` (in particular not the whole of it) is a head: the line starting at 33 begins with the non-tchar octet 0x3A.
pub proof fn reject_a09_empty_name()
    ensures
        no_head_prefix(a09_empty_name()),
        forall|m: RequestHead| !wire_request_head(a09_empty_name(), m),
{
    let s = a09_empty_name();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a09_empty_name(), 0) == 44) by (compute_only);
            let p = s.subrange(0, 44);
            assert(p[32] == 10u8 && p[33] == 58u8);
            lemma_every_field_line_has_name(p, m, 33);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A10 sample `a10_simple` (corpus/attacks/A10-obs-fold/01-simple.http, 53 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-Foo: bar<CR><LF> baz<CR><LF><CR><LF>
pub open spec fn a10_simple() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 111u8, 111u8, 58u8, 32u8, 98u8, 97u8, 114u8, 13u8, 10u8, 32u8, 98u8, 97u8]
        + seq![122u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a10_simple` (in particular not the whole of it) is a head: CR LF at 43 is followed by SP.
pub proof fn reject_a10_simple()
    ensures
        no_head_prefix(a10_simple()),
        forall|m: RequestHead| !wire_request_head(a10_simple(), m),
{
    let s = a10_simple();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a10_simple(), 0) == 53) by (compute_only);
            let p = s.subrange(0, 53);
            assert(p[43] == 13u8 && p[44] == 10u8 && p[45] == 32u8);
            lemma_a10_no_obs_fold(p, m, 43);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A10 sample `a10_tab` (corpus/attacks/A10-obs-fold/02-tab.http, 53 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-Foo: bar<CR><LF><HT>baz<CR><LF><CR><LF>
pub open spec fn a10_tab() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 111u8, 111u8, 58u8, 32u8, 98u8, 97u8, 114u8, 13u8, 10u8, 9u8, 98u8, 97u8]
        + seq![122u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a10_tab` (in particular not the whole of it) is a head: CR LF at 43 is followed by HTAB.
pub proof fn reject_a10_tab()
    ensures
        no_head_prefix(a10_tab()),
        forall|m: RequestHead| !wire_request_head(a10_tab(), m),
{
    let s = a10_tab();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a10_tab(), 0) == 53) by (compute_only);
            let p = s.subrange(0, 53);
            assert(p[43] == 13u8 && p[44] == 10u8 && p[45] == 9u8);
            lemma_a10_no_obs_fold(p, m, 43);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A10 sample `a10_cl_folded` (corpus/attacks/A10-obs-fold/04-cl-folded-value.http, 62 octets):
///   POST / HTTP/1.1<CR><LF>Host: localhost<CR><LF>Content-Length:<CR><LF> 5<CR><LF><CR><LF>hel
///   lo
pub open spec fn a10_cl_folded() -> Seq<u8> {
    seq![80u8, 79u8, 83u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 67u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 76u8, 101u8, 110u8, 103u8, 116u8, 104u8]
        + seq![58u8, 13u8, 10u8, 32u8, 53u8, 13u8, 10u8, 13u8, 10u8, 104u8, 101u8, 108u8, 108u8, 111u8]
}

/// No prefix of `a10_cl_folded` (in particular not the whole of it) is a head: CR LF at 49 is followed by SP.
pub proof fn reject_a10_cl_folded()
    ensures
        no_head_prefix(a10_cl_folded()),
        forall|m: RequestHead| !wire_request_head(a10_cl_folded(), m),
{
    let s = a10_cl_folded();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a10_cl_folded(), 0) == 57) by (compute_only);
            let p = s.subrange(0, 57);
            assert(p[49] == 13u8 && p[50] == 10u8 && p[51] == 32u8);
            lemma_a10_no_obs_fold(p, m, 49);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A10 sample `a10_after_request_line` (corpus/attacks/A10-obs-fold/06-after-request-line.http, 36 octets):
///   GET / HTTP/1.1<CR><LF> Host: localhost<CR><LF><CR><LF>
pub open spec fn a10_after_request_line() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![32u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a10_after_request_line` (in particular not the whole of it) is a head: CR LF at 14 is followed by SP.
pub proof fn reject_a10_after_request_line()
    ensures
        no_head_prefix(a10_after_request_line()),
        forall|m: RequestHead| !wire_request_head(a10_after_request_line(), m),
{
    let s = a10_after_request_line();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a10_after_request_line(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(p[14] == 13u8 && p[15] == 10u8 && p[16] == 32u8);
            lemma_a10_no_obs_fold(p, m, 14);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_all_lf` (corpus/attacks/A11-bare-lf-cr/01-all-lf.http, 32 octets):
///   GET / HTTP/1.1<LF>Host: localhost<LF><LF>
pub open spec fn a11_all_lf() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 10u8, 72u8]
        + seq![111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 10u8, 10u8]
}

/// No prefix of `a11_all_lf` (in particular not the whole of it) is a head: it contains no CR LF CR LF at all.
pub proof fn reject_a11_all_lf()
    ensures
        no_head_prefix(a11_all_lf()),
        forall|m: RequestHead| !wire_request_head(a11_all_lf(), m),
{
    let s = a11_all_lf();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_all_lf(), 0) == -1) by (compute_only);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_lf_request_line` (corpus/attacks/A11-bare-lf-cr/02-lf-request-line.http, 34 octets):
///   GET / HTTP/1.1<LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a11_lf_request_line() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 10u8, 72u8]
        + seq![111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8, 10u8]
        + seq![13u8, 10u8]
}

/// No prefix of `a11_lf_request_line` (in particular not the whole of it) is a head: octet 14 is a bare LF.
pub proof fn reject_a11_lf_request_line()
    ensures
        no_head_prefix(a11_lf_request_line()),
        forall|m: RequestHead| !wire_request_head(a11_lf_request_line(), m),
{
    let s = a11_lf_request_line();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_lf_request_line(), 0) == 34) by (compute_only);
            let p = s.subrange(0, 34);
            assert(p[14] == 10u8);
            assert(p[13] == 49u8);
            lemma_a11_no_bare_cr_lf(p, m, 14);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_lf_final` (corpus/attacks/A11-bare-lf-cr/04-lf-final.http, 34 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF><LF>
pub open spec fn a11_lf_final() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 10u8]
}

/// No prefix of `a11_lf_final` (in particular not the whole of it) is a head: it contains no CR LF CR LF at all.
pub proof fn reject_a11_lf_final()
    ensures
        no_head_prefix(a11_lf_final()),
        forall|m: RequestHead| !wire_request_head(a11_lf_final(), m),
{
    let s = a11_lf_final();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_lf_final(), 0) == -1) by (compute_only);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_all_cr` (corpus/attacks/A11-bare-lf-cr/07-all-cr.http, 32 octets):
///   GET / HTTP/1.1<CR>Host: localhost<CR><CR>
pub open spec fn a11_all_cr() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 72u8]
        + seq![111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8, 13u8]
}

/// No prefix of `a11_all_cr` (in particular not the whole of it) is a head: it contains no CR LF CR LF at all.
pub proof fn reject_a11_all_cr()
    ensures
        no_head_prefix(a11_all_cr()),
        forall|m: RequestHead| !wire_request_head(a11_all_cr(), m),
{
    let s = a11_all_cr();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_all_cr(), 0) == -1) by (compute_only);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_cr_in_target` (corpus/attacks/A11-bare-lf-cr/08-cr-in-target.http, 38 octets):
///   GET /a<CR>b HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a11_cr_in_target() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 97u8, 13u8, 98u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8]
        + seq![49u8, 13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8]
        + seq![115u8, 116u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a11_cr_in_target` (in particular not the whole of it) is a head: octet 6 is a bare CR.
pub proof fn reject_a11_cr_in_target()
    ensures
        no_head_prefix(a11_cr_in_target()),
        forall|m: RequestHead| !wire_request_head(a11_cr_in_target(), m),
{
    let s = a11_cr_in_target();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_cr_in_target(), 0) == 38) by (compute_only);
            let p = s.subrange(0, 38);
            assert(p[6] == 13u8);
            assert(p[7] == 98u8);
            lemma_a11_no_bare_cr_lf(p, m, 6);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_crcrlf` (corpus/attacks/A11-bare-lf-cr/11-crcrlf.http, 38 octets):
///   GET / HTTP/1.1<CR><CR><LF>Host: localhost<CR><CR><LF><CR><CR><LF>
pub open spec fn a11_crcrlf() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 13u8, 10u8, 13u8, 13u8, 10u8]
}

/// No prefix of `a11_crcrlf` (in particular not the whole of it) is a head: it contains no CR LF CR LF at all.
pub proof fn reject_a11_crcrlf()
    ensures
        no_head_prefix(a11_crcrlf()),
        forall|m: RequestHead| !wire_request_head(a11_crcrlf(), m),
{
    let s = a11_crcrlf();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_crcrlf(), 0) == -1) by (compute_only);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_leading_crlf` (corpus/attacks/A11-bare-lf-cr/12-leading-crlf.http, 37 octets):
///   <CR><LF>GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a11_leading_crlf() -> Seq<u8> {
    seq![13u8, 10u8, 71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8]
        + seq![13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8]
        + seq![116u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a11_leading_crlf` (in particular not the whole of it) is a head: its first octet 0x0D is not a tchar.
pub proof fn reject_a11_leading_crlf()
    ensures
        no_head_prefix(a11_leading_crlf()),
        forall|m: RequestHead| !wire_request_head(a11_leading_crlf(), m),
{
    let s = a11_leading_crlf();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_leading_crlf(), 0) == 37) by (compute_only);
            let p = s.subrange(0, 37);
            assert(p[0] == 13u8);
            lemma_head_starts_with_tchar(p, m);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `a11_leading_lf` (corpus/attacks/A11-bare-lf-cr/13-leading-lf.http, 36 octets):
///   <LF>GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a11_leading_lf() -> Seq<u8> {
    seq![10u8, 71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a11_leading_lf` (in particular not the whole of it) is a head: its first octet 0x0A is not a tchar.
pub proof fn reject_a11_leading_lf()
    ensures
        no_head_prefix(a11_leading_lf()),
        forall|m: RequestHead| !wire_request_head(a11_leading_lf(), m),
{
    let s = a11_leading_lf();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a11_leading_lf(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(p[0] == 10u8);
            lemma_head_starts_with_tchar(p, m);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_nul_in_value` (corpus/attacks/A12-nul-ctl/01-nul-in-value.http, 47 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-Foo: a<00>b<CR><LF><CR><LF>
pub open spec fn a12_nul_in_value() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 111u8, 111u8, 58u8, 32u8, 97u8, 0u8, 98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_nul_in_value` (in particular not the whole of it) is a head: octet 41 is 0x00.
pub proof fn reject_a12_nul_in_value()
    ensures
        no_head_prefix(a12_nul_in_value()),
        forall|m: RequestHead| !wire_request_head(a12_nul_in_value(), m),
{
    let s = a12_nul_in_value();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_nul_in_value(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(p[41] == 0u8);
            lemma_a12_no_ctl(p, m, 41);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_nul_in_name` (corpus/attacks/A12-nul-ctl/02-nul-in-name.http, 47 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-F<00>oo: ab<CR><LF><CR><LF>
pub open spec fn a12_nul_in_name() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 0u8, 111u8, 111u8, 58u8, 32u8, 97u8, 98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_nul_in_name` (in particular not the whole of it) is a head: octet 36 is 0x00.
pub proof fn reject_a12_nul_in_name()
    ensures
        no_head_prefix(a12_nul_in_name()),
        forall|m: RequestHead| !wire_request_head(a12_nul_in_name(), m),
{
    let s = a12_nul_in_name();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_nul_in_name(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(p[36] == 0u8);
            lemma_a12_no_ctl(p, m, 36);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_nul_in_target` (corpus/attacks/A12-nul-ctl/03-nul-in-target.http, 38 octets):
///   GET /a<00>b HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_nul_in_target() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 97u8, 0u8, 98u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8]
        + seq![49u8, 13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8]
        + seq![115u8, 116u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_nul_in_target` (in particular not the whole of it) is a head: octet 6 is 0x00.
pub proof fn reject_a12_nul_in_target()
    ensures
        no_head_prefix(a12_nul_in_target()),
        forall|m: RequestHead| !wire_request_head(a12_nul_in_target(), m),
{
    let s = a12_nul_in_target();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_nul_in_target(), 0) == 38) by (compute_only);
            let p = s.subrange(0, 38);
            assert(p[6] == 0u8);
            lemma_a12_no_ctl(p, m, 6);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_nul_in_method` (corpus/attacks/A12-nul-ctl/04-nul-in-method.http, 36 octets):
///   G<00>ET / HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_nul_in_method() -> Seq<u8> {
    seq![71u8, 0u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_nul_in_method` (in particular not the whole of it) is a head: octet 1 is 0x00.
pub proof fn reject_a12_nul_in_method()
    ensures
        no_head_prefix(a12_nul_in_method()),
        forall|m: RequestHead| !wire_request_head(a12_nul_in_method(), m),
{
    let s = a12_nul_in_method();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_nul_in_method(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(p[1] == 0u8);
            lemma_a12_no_ctl(p, m, 1);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_del_in_value` (corpus/attacks/A12-nul-ctl/08-del-in-value.http, 47 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-Foo: a<7F>b<CR><LF><CR><LF>
pub open spec fn a12_del_in_value() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 111u8, 111u8, 58u8, 32u8, 97u8, 127u8, 98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_del_in_value` (in particular not the whole of it) is a head: octet 41 is 0x7F.
pub proof fn reject_a12_del_in_value()
    ensures
        no_head_prefix(a12_del_in_value()),
        forall|m: RequestHead| !wire_request_head(a12_del_in_value(), m),
{
    let s = a12_del_in_value();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_del_in_value(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(p[41] == 127u8);
            lemma_a12_no_ctl(p, m, 41);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_vt_in_name` (corpus/attacks/A12-nul-ctl/12-vt-in-name.http, 48 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-<0B>Foo: bar<CR><LF><CR><LF>
pub open spec fn a12_vt_in_name() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 11u8, 70u8, 111u8, 111u8, 58u8, 32u8, 98u8, 97u8, 114u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_vt_in_name` (in particular not the whole of it) is a head: octet 35 is 0x0B.
pub proof fn reject_a12_vt_in_name()
    ensures
        no_head_prefix(a12_vt_in_name()),
        forall|m: RequestHead| !wire_request_head(a12_vt_in_name(), m),
{
    let s = a12_vt_in_name();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_vt_in_name(), 0) == 48) by (compute_only);
            let p = s.subrange(0, 48);
            assert(p[35] == 11u8);
            lemma_a12_no_ctl(p, m, 35);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_del_in_target` (corpus/attacks/A12-nul-ctl/13-del-in-target.http, 36 octets):
///   GET /<7F> HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_del_in_target() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 127u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_del_in_target` (in particular not the whole of it) is a head: octet 5 is 0x7F.
pub proof fn reject_a12_del_in_target()
    ensures
        no_head_prefix(a12_del_in_target()),
        forall|m: RequestHead| !wire_request_head(a12_del_in_target(), m),
{
    let s = a12_del_in_target();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_del_in_target(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(p[5] == 127u8);
            lemma_a12_no_ctl(p, m, 5);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_obs_text_in_name` (corpus/attacks/A12-nul-ctl/14-obs-text-in-name.http, 47 octets):
///   GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF>X-F<F6><F6>: bar<CR><LF><CR><LF>
pub open spec fn a12_obs_text_in_name() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8, 13u8]
        + seq![10u8, 88u8, 45u8, 70u8, 246u8, 246u8, 58u8, 32u8, 98u8, 97u8, 114u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_obs_text_in_name` (in particular not the whole of it) is a head: the line starting at 33 has the non-tchar octet 0xF6 at 36, before its first colon.
pub proof fn reject_a12_obs_text_in_name()
    ensures
        no_head_prefix(a12_obs_text_in_name()),
        forall|m: RequestHead| !wire_request_head(a12_obs_text_in_name(), m),
{
    let s = a12_obs_text_in_name();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_obs_text_in_name(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(find_byte(a12_obs_text_in_name(), COLON, 33) == 38) by (compute_only);
            lemma_no_colon_in_prefix(s, 47, 33, 37);
            assert(p[32] == 10u8 && p[36] == 246u8);
            lemma_name_octets_are_tchar(p, m, 33, 36);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_obs_text_in_target` (corpus/attacks/A12-nul-ctl/15-obs-text-in-target.http, 40 octets):
///   GET /caf<C3><A9> HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_obs_text_in_target() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 99u8, 97u8, 102u8, 195u8, 169u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8]
        + seq![49u8, 46u8, 49u8, 13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8]
        + seq![104u8, 111u8, 115u8, 116u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_obs_text_in_target` (in particular not the whole of it) is a head: octet 8 of the request-line is 0xC3, neither VCHAR nor SP.
pub proof fn reject_a12_obs_text_in_target()
    ensures
        no_head_prefix(a12_obs_text_in_target()),
        forall|m: RequestHead| !wire_request_head(a12_obs_text_in_target(), m),
{
    let s = a12_obs_text_in_target();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_obs_text_in_target(), 0) == 40) by (compute_only);
            let p = s.subrange(0, 40);
            assert(find_byte(a12_obs_text_in_target(), CR, 0) == 19) by (compute_only);
            lemma_first_cr_of_prefix(s, 40, 19);
            assert(p[8] == 195u8);
            lemma_a12_request_line_bytes(p, m, 19, 8);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_tab_in_target` (corpus/attacks/A12-nul-ctl/16-tab-in-target.http, 38 octets):
///   GET /a<HT>b HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_tab_in_target() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 97u8, 9u8, 98u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8]
        + seq![49u8, 13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8]
        + seq![115u8, 116u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_tab_in_target` (in particular not the whole of it) is a head: octet 6 of the request-line is 0x09, neither VCHAR nor SP.
pub proof fn reject_a12_tab_in_target()
    ensures
        no_head_prefix(a12_tab_in_target()),
        forall|m: RequestHead| !wire_request_head(a12_tab_in_target(), m),
{
    let s = a12_tab_in_target();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_tab_in_target(), 0) == 38) by (compute_only);
            let p = s.subrange(0, 38);
            assert(find_byte(a12_tab_in_target(), CR, 0) == 17) by (compute_only);
            lemma_first_cr_of_prefix(s, 38, 17);
            assert(p[6] == 9u8);
            lemma_a12_request_line_bytes(p, m, 17, 6);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A12 sample `a12_nul_before_request` (corpus/attacks/A12-nul-ctl/17-nul-before-request.http, 36 octets):
///   <00>GET / HTTP/1.1<CR><LF>Host: localhost<CR><LF><CR><LF>
pub open spec fn a12_nul_before_request() -> Seq<u8> {
    seq![0u8, 71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 108u8, 111u8, 99u8, 97u8, 108u8, 104u8, 111u8, 115u8, 116u8]
        + seq![13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `a12_nul_before_request` (in particular not the whole of it) is a head: its first octet 0x00 is not a tchar.
pub proof fn reject_a12_nul_before_request()
    ensures
        no_head_prefix(a12_nul_before_request()),
        forall|m: RequestHead| !wire_request_head(a12_nul_before_request(), m),
{
    let s = a12_nul_before_request();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(a12_nul_before_request(), 0) == 36) by (compute_only);
            let p = s.subrange(0, 36);
            assert(p[0] == 0u8);
            lemma_head_starts_with_tchar(p, m);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_http_1_0` (reviewer's own, 18 octets):
///   GET / HTTP/1.0<CR><LF><CR><LF>
pub open spec fn rl_http_1_0() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 48u8, 13u8, 10u8]
        + seq![13u8, 10u8]
}

/// No prefix of `rl_http_1_0` (in particular not the whole of it) is a head: the octets before the first CR (index 14) are not SP "HTTP/1.1".
pub proof fn reject_rl_http_1_0()
    ensures
        no_head_prefix(rl_http_1_0()),
        forall|m: RequestHead| !wire_request_head(rl_http_1_0(), m),
{
    let s = rl_http_1_0();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_http_1_0(), 0) == 18) by (compute_only);
            let p = s.subrange(0, 18);
            assert(find_byte(rl_http_1_0(), CR, 0) == 14) by (compute_only);
            lemma_first_cr_of_prefix(s, 18, 14);
            assert(p[5] == 32u8 && p[6] == 72u8 && p[7] == 84u8 && p[8] == 84u8 && p[9] == 80u8 && p[10] == 47u8 && p[11] == 49u8 && p[12] == 46u8 && p[13] == 48u8);
            lemma_version_is_http_1_1(p, m, 14);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_http_lowercase` (reviewer's own, 18 octets):
///   GET / http/1.1<CR><LF><CR><LF>
pub open spec fn rl_http_lowercase() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 104u8, 116u8, 116u8, 112u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![13u8, 10u8]
}

/// No prefix of `rl_http_lowercase` (in particular not the whole of it) is a head: the octets before the first CR (index 14) are not SP "HTTP/1.1".
pub proof fn reject_rl_http_lowercase()
    ensures
        no_head_prefix(rl_http_lowercase()),
        forall|m: RequestHead| !wire_request_head(rl_http_lowercase(), m),
{
    let s = rl_http_lowercase();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_http_lowercase(), 0) == 18) by (compute_only);
            let p = s.subrange(0, 18);
            assert(find_byte(rl_http_lowercase(), CR, 0) == 14) by (compute_only);
            lemma_first_cr_of_prefix(s, 18, 14);
            assert(p[5] == 32u8 && p[6] == 104u8 && p[7] == 116u8 && p[8] == 116u8 && p[9] == 112u8 && p[10] == 47u8 && p[11] == 49u8 && p[12] == 46u8 && p[13] == 49u8);
            lemma_version_is_http_1_1(p, m, 14);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_http_1_10` (reviewer's own, 19 octets):
///   GET / HTTP/1.10<CR><LF><CR><LF>
pub open spec fn rl_http_1_10() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 48u8, 13u8]
        + seq![10u8, 13u8, 10u8]
}

/// No prefix of `rl_http_1_10` (in particular not the whole of it) is a head: the octets before the first CR (index 15) are not SP "HTTP/1.1".
pub proof fn reject_rl_http_1_10()
    ensures
        no_head_prefix(rl_http_1_10()),
        forall|m: RequestHead| !wire_request_head(rl_http_1_10(), m),
{
    let s = rl_http_1_10();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_http_1_10(), 0) == 19) by (compute_only);
            let p = s.subrange(0, 19);
            assert(find_byte(rl_http_1_10(), CR, 0) == 15) by (compute_only);
            lemma_first_cr_of_prefix(s, 19, 15);
            assert(p[6] == 72u8 && p[7] == 84u8 && p[8] == 84u8 && p[9] == 80u8 && p[10] == 47u8 && p[11] == 49u8 && p[12] == 46u8 && p[13] == 49u8 && p[14] == 48u8);
            lemma_version_is_http_1_1(p, m, 15);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_http_2` (reviewer's own, 21 octets):
///   GET / HTTP/2<CR><LF>A:b<CR><LF><CR><LF>
pub open spec fn rl_http_2() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 50u8, 13u8, 10u8, 65u8, 58u8]
        + seq![98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `rl_http_2` (in particular not the whole of it) is a head: the octets before the first CR (index 12) are not SP "HTTP/1.1".
pub proof fn reject_rl_http_2()
    ensures
        no_head_prefix(rl_http_2()),
        forall|m: RequestHead| !wire_request_head(rl_http_2(), m),
{
    let s = rl_http_2();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_http_2(), 0) == 21) by (compute_only);
            let p = s.subrange(0, 21);
            assert(find_byte(rl_http_2(), CR, 0) == 12) by (compute_only);
            lemma_first_cr_of_prefix(s, 21, 12);
            assert(p[3] == 32u8 && p[4] == 47u8 && p[5] == 32u8 && p[6] == 72u8 && p[7] == 84u8 && p[8] == 84u8 && p[9] == 80u8 && p[10] == 47u8 && p[11] == 50u8);
            lemma_version_is_http_1_1(p, m, 12);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_no_version` (reviewer's own, 18 octets):
///   GET /<CR><LF>Host: a<CR><LF><CR><LF>
pub open spec fn rl_no_version() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 13u8, 10u8, 72u8, 111u8, 115u8, 116u8, 58u8, 32u8, 97u8, 13u8, 10u8]
        + seq![13u8, 10u8]
}

/// No prefix of `rl_no_version` (in particular not the whole of it) is a head: the octets before the first CR (index 5) are not SP "HTTP/1.1".
pub proof fn reject_rl_no_version()
    ensures
        no_head_prefix(rl_no_version()),
        forall|m: RequestHead| !wire_request_head(rl_no_version(), m),
{
    let s = rl_no_version();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_no_version(), 0) == 18) by (compute_only);
            let p = s.subrange(0, 18);
            assert(find_byte(rl_no_version(), CR, 0) == 5) by (compute_only);
            lemma_first_cr_of_prefix(s, 18, 5);
            lemma_version_is_http_1_1(p, m, 5);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_double_sp` (reviewer's own, 19 octets):
///   GET  / HTTP/1.1<CR><LF><CR><LF>
pub open spec fn rl_double_sp() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 13u8, 10u8]
}

/// No prefix of `rl_double_sp` (in particular not the whole of it) is a head: its request-line has two adjacent SP.
pub proof fn reject_rl_double_sp()
    ensures
        no_head_prefix(rl_double_sp()),
        forall|m: RequestHead| !wire_request_head(rl_double_sp(), m),
{
    let s = rl_double_sp();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_double_sp(), 0) == 19) by (compute_only);
            let p = s.subrange(0, 19);
            assert(find_byte(rl_double_sp(), CR, 0) == 15) by (compute_only);
            lemma_first_cr_of_prefix(s, 19, 15);
            assert(p[3] == 32u8 && p[4] == 32u8 && p[4] == 32u8 && p[6] == 32u8);
            lemma_request_line_no_extra_sp(p, m, 15, 3, 4, 6);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_three_words` (reviewer's own, 21 octets):
///   GET /a b HTTP/1.1<CR><LF><CR><LF>
pub open spec fn rl_three_words() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 97u8, 32u8, 98u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8]
        + seq![49u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `rl_three_words` (in particular not the whole of it) is a head: its request-line has three SP.
pub proof fn reject_rl_three_words()
    ensures
        no_head_prefix(rl_three_words()),
        forall|m: RequestHead| !wire_request_head(rl_three_words(), m),
{
    let s = rl_three_words();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_three_words(), 0) == 21) by (compute_only);
            let p = s.subrange(0, 21);
            assert(find_byte(rl_three_words(), CR, 0) == 17) by (compute_only);
            lemma_first_cr_of_prefix(s, 21, 17);
            assert(p[3] == 32u8 && p[4] == 47u8 && p[6] == 32u8 && p[8] == 32u8);
            lemma_request_line_no_extra_sp(p, m, 17, 3, 6, 8);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_htab_separator` (reviewer's own, 18 octets):
///   GET<HT>/ HTTP/1.1<CR><LF><CR><LF>
pub open spec fn rl_htab_separator() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 9u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![13u8, 10u8]
}

/// No prefix of `rl_htab_separator` (in particular not the whole of it) is a head: octet 3 of the request-line is 0x09, neither VCHAR nor SP.
pub proof fn reject_rl_htab_separator()
    ensures
        no_head_prefix(rl_htab_separator()),
        forall|m: RequestHead| !wire_request_head(rl_htab_separator(), m),
{
    let s = rl_htab_separator();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_htab_separator(), 0) == 18) by (compute_only);
            let p = s.subrange(0, 18);
            assert(find_byte(rl_htab_separator(), CR, 0) == 14) by (compute_only);
            lemma_first_cr_of_prefix(s, 18, 14);
            assert(p[3] == 9u8);
            lemma_a12_request_line_bytes(p, m, 14, 3);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_leading_sp` (reviewer's own, 19 octets):
///    GET / HTTP/1.1<CR><LF><CR><LF>
pub open spec fn rl_leading_sp() -> Seq<u8> {
    seq![32u8, 71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8]
        + seq![10u8, 13u8, 10u8]
}

/// No prefix of `rl_leading_sp` (in particular not the whole of it) is a head: its first octet 0x20 is not a tchar.
pub proof fn reject_rl_leading_sp()
    ensures
        no_head_prefix(rl_leading_sp()),
        forall|m: RequestHead| !wire_request_head(rl_leading_sp(), m),
{
    let s = rl_leading_sp();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_leading_sp(), 0) == 19) by (compute_only);
            let p = s.subrange(0, 19);
            assert(p[0] == 32u8);
            lemma_head_starts_with_tchar(p, m);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_empty_method` (reviewer's own, 17 octets):
///    / HTTP/1.1<CR><LF><CR><LF><CR><LF>
pub open spec fn rl_empty_method() -> Seq<u8> {
    seq![32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8, 13u8, 10u8, 13u8]
        + seq![10u8]
}

/// No prefix of `rl_empty_method` (in particular not the whole of it) is a head: its first octet 0x20 is not a tchar.
pub proof fn reject_rl_empty_method()
    ensures
        no_head_prefix(rl_empty_method()),
        forall|m: RequestHead| !wire_request_head(rl_empty_method(), m),
{
    let s = rl_empty_method();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_empty_method(), 0) == 15) by (compute_only);
            let p = s.subrange(0, 15);
            assert(p[0] == 32u8);
            lemma_head_starts_with_tchar(p, m);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// request-line sample `rl_trailing_sp` (reviewer's own, 19 octets):
///   GET / HTTP/1.1 <CR><LF><CR><LF>
pub open spec fn rl_trailing_sp() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 32u8, 13u8]
        + seq![10u8, 13u8, 10u8]
}

/// No prefix of `rl_trailing_sp` (in particular not the whole of it) is a head: the octets before the first CR (index 15) are not SP "HTTP/1.1".
pub proof fn reject_rl_trailing_sp()
    ensures
        no_head_prefix(rl_trailing_sp()),
        forall|m: RequestHead| !wire_request_head(rl_trailing_sp(), m),
{
    let s = rl_trailing_sp();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(rl_trailing_sp(), 0) == 19) by (compute_only);
            let p = s.subrange(0, 19);
            assert(find_byte(rl_trailing_sp(), CR, 0) == 15) by (compute_only);
            lemma_first_cr_of_prefix(s, 19, 15);
            assert(p[6] == 72u8 && p[7] == 84u8 && p[8] == 84u8 && p[9] == 80u8 && p[10] == 47u8 && p[11] == 49u8 && p[12] == 46u8 && p[13] == 49u8 && p[14] == 32u8);
            lemma_version_is_http_1_1(p, m, 15);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// field-name sample `name_vt_after_te` (reviewer's own, 47 octets):
///   GET / HTTP/1.1<CR><LF>Transfer-Encoding<0B>: chunked<CR><LF><CR><LF>
pub open spec fn name_vt_after_te() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![84u8, 114u8, 97u8, 110u8, 115u8, 102u8, 101u8, 114u8, 45u8, 69u8, 110u8, 99u8, 111u8, 100u8, 105u8, 110u8]
        + seq![103u8, 11u8, 58u8, 32u8, 99u8, 104u8, 117u8, 110u8, 107u8, 101u8, 100u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `name_vt_after_te` (in particular not the whole of it) is a head: octet 33 is 0x0B.
pub proof fn reject_name_vt_after_te()
    ensures
        no_head_prefix(name_vt_after_te()),
        forall|m: RequestHead| !wire_request_head(name_vt_after_te(), m),
{
    let s = name_vt_after_te();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(name_vt_after_te(), 0) == 47) by (compute_only);
            let p = s.subrange(0, 47);
            assert(p[33] == 11u8);
            lemma_a12_no_ctl(p, m, 33);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// field-name sample `name_nul_after_cl` (reviewer's own, 38 octets):
///   GET / HTTP/1.1<CR><LF>Content-Length<00>: 5<CR><LF><CR><LF>
pub open spec fn name_nul_after_cl() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![67u8, 111u8, 110u8, 116u8, 101u8, 110u8, 116u8, 45u8, 76u8, 101u8, 110u8, 103u8, 116u8, 104u8, 0u8, 58u8]
        + seq![32u8, 53u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `name_nul_after_cl` (in particular not the whole of it) is a head: octet 30 is 0x00.
pub proof fn reject_name_nul_after_cl()
    ensures
        no_head_prefix(name_nul_after_cl()),
        forall|m: RequestHead| !wire_request_head(name_nul_after_cl(), m),
{
    let s = name_nul_after_cl();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(name_nul_after_cl(), 0) == 38) by (compute_only);
            let p = s.subrange(0, 38);
            assert(p[30] == 0u8);
            lemma_a12_no_ctl(p, m, 30);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// field-name sample `name_paren` (reviewer's own, 27 octets):
///   GET / HTTP/1.1<CR><LF>X(a): b<CR><LF><CR><LF>
pub open spec fn name_paren() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![88u8, 40u8, 97u8, 41u8, 58u8, 32u8, 98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `name_paren` (in particular not the whole of it) is a head: the line starting at 16 has the non-tchar octet 0x28 at 17, before its first colon.
pub proof fn reject_name_paren()
    ensures
        no_head_prefix(name_paren()),
        forall|m: RequestHead| !wire_request_head(name_paren(), m),
{
    let s = name_paren();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(name_paren(), 0) == 27) by (compute_only);
            let p = s.subrange(0, 27);
            assert(find_byte(name_paren(), COLON, 16) == 20) by (compute_only);
            lemma_no_colon_in_prefix(s, 27, 16, 18);
            assert(p[15] == 10u8 && p[17] == 40u8);
            lemma_name_octets_are_tchar(p, m, 16, 17);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// field-name sample `name_at_sign` (reviewer's own, 26 octets):
///   GET / HTTP/1.1<CR><LF>X@a: b<CR><LF><CR><LF>
pub open spec fn name_at_sign() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![88u8, 64u8, 97u8, 58u8, 32u8, 98u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `name_at_sign` (in particular not the whole of it) is a head: the line starting at 16 has the non-tchar octet 0x40 at 17, before its first colon.
pub proof fn reject_name_at_sign()
    ensures
        no_head_prefix(name_at_sign()),
        forall|m: RequestHead| !wire_request_head(name_at_sign(), m),
{
    let s = name_at_sign();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(name_at_sign(), 0) == 26) by (compute_only);
            let p = s.subrange(0, 26);
            assert(find_byte(name_at_sign(), COLON, 16) == 19) by (compute_only);
            lemma_no_colon_in_prefix(s, 26, 16, 18);
            assert(p[15] == 10u8 && p[17] == 64u8);
            lemma_name_octets_are_tchar(p, m, 16, 17);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

/// A11 sample `value_bare_cr` (reviewer's own, 26 octets):
///   GET / HTTP/1.1<CR><LF>A: b<CR>c<CR><LF><CR><LF>
pub open spec fn value_bare_cr() -> Seq<u8> {
    seq![71u8, 69u8, 84u8, 32u8, 47u8, 32u8, 72u8, 84u8, 84u8, 80u8, 47u8, 49u8, 46u8, 49u8, 13u8, 10u8]
        + seq![65u8, 58u8, 32u8, 98u8, 13u8, 99u8, 13u8, 10u8, 13u8, 10u8]
}

/// No prefix of `value_bare_cr` (in particular not the whole of it) is a head: octet 20 is a bare CR.
pub proof fn reject_value_bare_cr()
    ensures
        no_head_prefix(value_bare_cr()),
        forall|m: RequestHead| !wire_request_head(value_bare_cr(), m),
{
    let s = value_bare_cr();
    assert forall|n: int, m: RequestHead| 0 <= n <= s.len() implies !#[trigger] wire_request_head(s.subrange(0, n), m) by {
        if wire_request_head(s.subrange(0, n), m) {
            lemma_head_end_is_find_end(s, n, m);
            assert(find_end(value_bare_cr(), 0) == 26) by (compute_only);
            let p = s.subrange(0, 26);
            assert(p[20] == 13u8);
            assert(p[21] == 99u8);
            lemma_a11_no_bare_cr_lf(p, m, 20);
            assert(false);
        }
    }
    lemma_no_head_prefix_whole(s);
}

} // verus!
