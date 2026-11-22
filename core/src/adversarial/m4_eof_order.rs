//! Adversarial review of M4, finding F3: the end of a close-delimited answer is wherever the
//! shell reports `UpstreamEof`; nothing in the octets fixes it.
//! - `witness_until_close_any_cut`: for the close-delimited "200 OK" + "X-Foo: 1", the head
//!   followed by ANY content d (within the limit) is a complete, accepted answer with `eos`.
//!   So the head alone and the head + "BBBB" are both complete answers, one a proper prefix
//!   of the other. If the shell reports `UpstreamEof` while "BBBB" is still in its buffer
//!   (e.g. after a step that consumed only the head, which is what the exec does), the contract
//!   (iv) forces the proxy to complete the answer with empty content: the client reads a
//!   complete, truncated response (`thm_incomplete_never_read` does not apply: it is complete).
//! Proof obligations only.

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
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::sanity_m4::*;

verus! {

/// "HTTP/1.1 200 OK" + "X-Foo: 1": no framing field, so delimited by the upstream closing.
pub open spec fn h_uc() -> ResponseHead {
    rh(200, s_ok(), seq![crate::spec::sanity_m3::f_xfoo()])
}

/// The answer with content `d`.
pub open spec fn ans_uc(d: Seq<u8>) -> Answer {
    Answer { interim: Seq::empty(), response: Response { head: h_uc(), body: d, trailers: Seq::empty() } }
}

/// The head is accepted under the example response-head limits.
pub proof fn lemma_h_uc_accepted()
    ensures
        resp_accepts(serialize_response_head(h_uc()), h_uc(), rhl()),
        response_framing(s_get(), h_uc(), crate::spec::sanity_m2::lim()) == RespFraming::UntilClose,
        answer_ok(s_get(), ans_uc(Seq::empty()), rc()),
{
    pos_until_close_reframed();
    lemma_fields_plain();
    let x = crate::spec::sanity_m3::f_xfoo();
    assert(valid_field(x)) by {
        assert(valid_response_head(h_uc()));
        assert(h_uc().fields[0] == x);
    }
    lemma_ser_fields(seq![x]);
    assert(seq![x].drop_first() =~= Seq::<Field>::empty());
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(serialize_fields(seq![x]) =~= serialize_field(x) + serialize_fields(Seq::<Field>::empty()));
    assert(serialize_field(x).len() == 10);
    assert(status_digits(200) =~= seq![b'2', b'0', b'0']);
    assert(serialize_response_head(h_uc()).len() == 29);
    lemma_ser_head(h_uc(), rhl());
    assert(interims_ok(s_get(), Seq::<ResponseHead>::empty(), rc()));
}

/// WITNESS (F3). Every content d within the limit makes head + d a complete accepted answer
/// that ends at the end of the stream; in particular the head alone and the head + "BBBB".
pub proof fn witness_until_close_any_cut(d: Seq<u8>)
    requires
        d.len() <= crate::spec::sanity_m2::lim().max_content_length,
    ensures
        wire_answer(serialize_response_head(h_uc()) + d, s_get(), ans_uc(d), rhl(), crate::spec::sanity_m2::lim(), true),
        answer_ok(s_get(), ans_uc(d), rc()),
        !wire_answer(serialize_response_head(h_uc()) + d, s_get(), ans_uc(d), rhl(), crate::spec::sanity_m2::lim(), false),
{
    lemma_h_uc_accepted();
    let e = Seq::<u8>::empty();
    let hb = serialize_response_head(h_uc());
    let ibs = Seq::<Seq<u8>>::empty();
    assert(concat(ibs) =~= e);
    assert(wire_interims(e, Seq::<ResponseHead>::empty(), rhl()));
    assert(hb + d =~= e + hb + d);
    assert(wire_resp_body(RespFraming::UntilClose, crate::spec::sanity_m2::lim(), d, d, Seq::empty(), true));
    assert(wire_answer(hb + d, s_get(), ans_uc(d), rhl(), crate::spec::sanity_m2::lim(), true));
    assert(answer_ok(s_get(), ans_uc(d), rc()));
}

/// The two cuts named in the finding.
pub proof fn witness_two_cuts()
    ensures
        wire_answer(serialize_response_head(h_uc()), s_get(), ans_uc(Seq::empty()), rhl(), crate::spec::sanity_m2::lim(), true),
        wire_answer(
            serialize_response_head(h_uc()) + seq![b'B', b'B', b'B', b'B'],
            s_get(),
            ans_uc(seq![b'B', b'B', b'B', b'B']),
            rhl(),
            crate::spec::sanity_m2::lim(),
            true,
        ),
        serialize_response_head(h_uc()).is_prefix_of(serialize_response_head(h_uc()) + seq![b'B', b'B', b'B', b'B']),
        ans_uc(Seq::empty()) != ans_uc(seq![b'B', b'B', b'B', b'B']),
{
    witness_until_close_any_cut(Seq::empty());
    witness_until_close_any_cut(seq![b'B', b'B', b'B', b'B']);
    assert(serialize_response_head(h_uc()) + Seq::<u8>::empty() =~= serialize_response_head(h_uc()));
    assert(ans_uc(Seq::empty()).response.body.len() != ans_uc(seq![b'B', b'B', b'B', b'B']).response.body.len());
}

} // verus!
