//! M4: the proxy-generated responses 400, 417, 502.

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
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;

verus! {

pub open spec fn cl0_field() -> Field {
    Field { name: name_content_length(), value: seq![0x30u8] }
}

/// The fields of a generated response and their framing: ContentLength(0) under any limits.
pub proof fn lemma_error_framing(s: nat, bl: BodyLimits)
    ensures
        error_head(s).fields == seq![cl0_field(), close_field()],
        request_framing(fields_only(error_head(s).fields), bl) == Framing::ContentLength(0),
{
    let z = cl0_field();
    let k = close_field();
    let fs = seq![z, k];
    assert(error_head(s).fields =~= fs);
    lemma_name_lengths();
    assert(n_connection().len() == 10);
    assert(!is_framing_lookalike(z));
    assert(!is_framing_lookalike(k));
    assert(!has_framing_lookalike(fs));
    assert(fs =~= seq![z] + seq![k]);
    lemma_fv_append(seq![z], seq![k], name_content_length());
    lemma_fv_append(seq![z], seq![k], name_transfer_encoding());
    lemma_fv_one_field(z, name_content_length());
    lemma_fv_one_field(z, name_transfer_encoding());
    lemma_fv_one_field(k, name_content_length());
    lemma_fv_one_field(k, name_transfer_encoding());
    lemma_eq_ic_refl(name_content_length());
    assert(field_values(fs, name_content_length()) =~= seq![seq![0x30u8]]);
    assert(field_values(fs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(seq![0x30u8].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![0x30u8]) == 0);
    assert(is_content_length_value(seq![0x30u8]));
    assert(fields_only(fs).fields == fs);
}

/// A generated response is well-formed, at most 73 octets, and accepted under small limits.
pub proof fn lemma_error_head(s: nat, l: Limits)
    requires
        is_error_status(s),
        l.max_line_len >= 31,
        l.max_fields >= 2,
        l.max_head_len >= 73,
    ensures
        valid_response_head(error_head(s)),
        error_response(s).len() <= 73,
        resp_accepts(error_response(s), error_head(s), l),
{
    crate::spec::sanity_m4::pos_error_heads(s);
    let h = error_head(s);
    lemma_error_framing(s, BodyLimits { max_content_length: 0, max_trailer_len: 0, max_trailer_fields: 0 });
    lemma_name_lengths();
    assert(n_connection().len() == 10 && n_close().len() == 5);
    assert(h.fields[0] == cl0_field());
    assert(h.fields[1] == close_field());
    lemma_resp_ser_accepts(h, l);
}

/// A generated response is one complete answer to a request with any method.
pub proof fn lemma_error_answer(s: nat, m: Seq<u8>, l: Limits, bl: BodyLimits, eos: bool)
    requires
        is_error_status(s),
        l.max_line_len >= 31,
        l.max_fields >= 2,
        l.max_head_len >= 73,
    ensures
        wire_answer(error_response(s), m, error_answer(s), l, bl, eos),
        response_framing(m, error_head(s), bl) is NoBody || response_framing(m, error_head(s), bl)
            == RespFraming::ContentLength(0),
{
    lemma_error_head(s, l);
    lemma_error_framing(s, bl);
    lemma_error_framing(s, any_length(bl));
    let e = Seq::<u8>::empty();
    let b = error_response(s);
    let ibs = Seq::<Seq<u8>>::empty();
    assert(concat(ibs) =~= e);
    assert(wire_interims(e, Seq::<ResponseHead>::empty(), l));
    assert(b =~= e + b + e);
    let f = response_framing(m, error_head(s), bl);
    assert(f is NoBody || f == RespFraming::ContentLength(0));
    assert(wire_resp_body(f, bl, e, e, Seq::<Field>::empty(), eos));
}

} // verus!
