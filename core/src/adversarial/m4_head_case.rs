//! Adversarial review of M4, finding F2: the proxy and an RFC-conformant client disagree on the
//! framing of the response to a request whose method is "head" (lower case).
//! Before the amendment, `witness_lower_head_desync` showed: the request "head / HTTP/1.1" +
//! "Host: a" was accepted and forwarded with its method unchanged; the response "200 OK" +
//! "Content-Length: 5" was framed by the proxy as NoBody (D-079: HEAD ignoring case) and
//! forwarded with "content-length: 5"; but a recipient for which "head" is not HEAD (RFC 9110
//! §9.1: methods are case-sensitive) frames that forwarded head as ContentLength(5).
//! After the amendment (D-095, `request_acceptable` refuses `is_bodiless_case_variant`) the
//! attack is CLOSED:
//! - `closed_lower_head_refused`: "head" is refused (not forwarded);
//! - `closed_forwarded_head_is_exact`: every forwarded method equal to HEAD ignoring case is
//!   exactly "HEAD" (and is the client's method);
//! - `closed_lower_head_desync`: the response-side disagreement still exists in isolation, but
//!   its request is never forwarded.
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
use crate::spec::request::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::sanity_m4::*;

verus! {

/// "head"
pub open spec fn s_head_lower() -> Seq<u8> { seq![b'h', b'e', b'a', b'd'] }

/// "head / HTTP/1.1" + "Host: a"
pub open spec fn req_lower_head() -> RequestHead {
    RequestHead { method: s_head_lower(), target: s_slash(), fields: seq![crate::spec::sanity_m3::f_host(crate::spec::sanity_m3::s_a())] }
}

/// "HTTP/1.1 200 OK" + "Content-Length: 5"
pub open spec fn resp_cl5() -> ResponseHead {
    rh(200, s_ok(), seq![crate::spec::sanity_m3::f_cl(seq![b'5'])])
}

/// CLOSURE (F2, D-095): "head" is a case variant of HEAD, so the request is no longer
/// acceptable and is not forwarded (the proxy answers 400).
pub proof fn closed_lower_head_refused()
    ensures
        is_bodiless_case_variant(s_head_lower()),
        !request_acceptable(req_lower_head(), pc()),
        transform_request_head(req_lower_head(), pc()) is None,
        eq_ignore_case(s_head_lower(), m_head()),
        s_head_lower() != m_head(),
{
    assert(eq_ignore_case(s_head_lower(), m_head()));
    assert(s_head_lower()[0] != m_head()[0]);
    assert(s_head_lower()[0] != m_get()[0]);
    assert(s_head_lower().len() != m_delete().len());
    assert(is_bodiless_method(s_head_lower()));
    assert(is_bodiless_case_variant(s_head_lower()));
}

/// The request carries no Connection field (so no "close").
pub proof fn lemma_lower_head_no_close()
    ensures
        !has_close(req_lower_head()),
{
    let fs = seq![crate::spec::sanity_m3::f_host(crate::spec::sanity_m3::s_a())];
    crate::spec::sanity_m3::lemma_names();
    let x = crate::spec::sanity_m3::f_host(crate::spec::sanity_m3::s_a());
    crate::spec::sanity_m3::lemma_fields4(x, x, x, x, n_connection(), fs);
    assert(field_values(fs, n_connection()) =~= Seq::<Seq<u8>>::empty());
}

/// CLOSURE (F2), in general: every forwarded request whose method is HEAD ignoring case has
/// exactly the method "HEAD", so the case-insensitive HEAD test of `response_framing` (D-079)
/// and an RFC 9110 §9.1 case-sensitive client agree on every forwarded request.
pub proof fn closed_forwarded_head_is_exact()
    ensures
        forall|head: RequestHead, cfg: ProxyConfigView|
            #[trigger] transform_request_head(head, cfg) is Some && eq_ignore_case(
                transform_request_head(head, cfg)->Some_0.method,
                m_head(),
            ) ==> transform_request_head(head, cfg)->Some_0.method == m_head()
                && transform_request_head(head, cfg)->Some_0.method == head.method,
{
    assert forall|head: RequestHead, cfg: ProxyConfigView|
        #[trigger] transform_request_head(head, cfg) is Some && eq_ignore_case(
            transform_request_head(head, cfg)->Some_0.method,
            m_head(),
        ) implies transform_request_head(head, cfg)->Some_0.method == m_head()
            && transform_request_head(head, cfg)->Some_0.method == head.method by {
        let m = head.method;
        assert(request_acceptable(head, cfg));
        assert(is_bodiless_method(m));
        assert(!is_bodiless_case_variant(m));
        assert(m.len() == 4);
    }
}

/// CLOSURE (F2, formerly `witness_lower_head_desync`). The response-side facts of the attack
/// still hold -- the proxy frames "200" + "Content-Length: 5" for method "head" as NoBody, a
/// recipient that does not read "head" as HEAD frames the forwarded head as ContentLength(5) --
/// but the request with method "head" is refused, so no such response is ever read or forwarded.
pub proof fn closed_lower_head_desync()
    ensures
        response_framing(s_head_lower(), resp_cl5(), crate::spec::sanity_m2::lim()) == RespFraming::NoBody,
        response_acceptable(s_head_lower(), resp_cl5(), rc()),
        forward_response_head(req_lower_head(), resp_cl5(), rc()) == rh(200, s_ok(), seq![f_cl_out(seq![b'5']), f_via_p()]),
        response_framing(s_get(), forward_response_head(req_lower_head(), resp_cl5(), rc()), crate::spec::sanity_m2::lim())
            == RespFraming::ContentLength(5),
        transform_request_head(req_lower_head(), pc()) is None,
{
    closed_lower_head_refused();
    lemma_lower_head_no_close();
    let c = crate::spec::sanity_m3::f_cl(seq![b'5']);
    let fs = seq![c];
    lemma_fields_plain();
    lemma_two(c, c, fs, seq![c, c]);
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 3);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), any_length(crate::spec::sanity_m2::lim())) == Framing::ContentLength(5));
    let h = resp_cl5();
    assert(response_framing(s_head_lower(), h, crate::spec::sanity_m2::lim()) == RespFraming::NoBody);
    lemma_no_lookalikes(fs);
    assert(valid_response_head(h));
    assert(response_acceptable(s_head_lower(), h, rc()));
    assert(!closes_after(req_lower_head(), h, rc()));
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(kept_cl(fs) =~= seq![f_cl_out(seq![b'5'])]);
    let g = forward_response_head(req_lower_head(), h, rc());
    assert(g.fields =~= seq![f_cl_out(seq![b'5']), f_via_p()]);
    assert(g == rh(200, s_ok(), seq![f_cl_out(seq![b'5']), f_via_p()]));
    // the same forwarded head, read by a recipient for which the method is not HEAD,
    // computed directly on the forwarded fields [content-length: 5, via: 1.1 p]
    let a = f_cl_out(seq![b'5']);
    let y = f_via_p();
    let gf = seq![a, y];
    crate::spec::sanity_m3::lemma_names();
    lemma_fields_plain();
    crate::spec::sanity_m3::lemma_fields4(a, y, a, a, name_content_length(), gf);
    crate::spec::sanity_m3::lemma_fields4(a, y, a, a, name_transfer_encoding(), gf);
    assert(!is_framing_lookalike(a));
    assert(!is_framing_lookalike(y));
    assert(!has_framing_lookalike(gf));
    assert(field_values(gf, name_content_length()) =~= seq![seq![b'5']]);
    assert(field_values(gf, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(request_framing(fields_only(gf), crate::spec::sanity_m2::lim()) == Framing::ContentLength(5));
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
}

} // verus!
