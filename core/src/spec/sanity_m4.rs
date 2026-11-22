//! Verified concrete examples for M4: evidence that the response side is neither vacuous (it
//! frames, forwards and pairs ordinary responses as intended) nor lax (it refuses the
//! response-splitting shapes). Not part of the spec proper; nothing else depends on this file.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::contract::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::transform::*;
#[allow(unused_imports)]
use super::stream::*;
#[allow(unused_imports)]
use super::proxy_contract::*;
#[allow(unused_imports)]
use super::response::*;
#[allow(unused_imports)]
use super::response_framing::*;
#[allow(unused_imports)]
use super::response_transform::*;
#[allow(unused_imports)]
use super::connection::*;
#[allow(unused_imports)]
use super::sanity::*;
#[allow(unused_imports)]
use super::sanity_m2::*;
#[allow(unused_imports)]
use super::sanity_m3::*;

verus! {

// ---------------------------------------------------------------- concrete values

/// The request-side configuration of M3 sanity P9.
pub open spec fn pc() -> ProxyConfigView {
    ProxyConfigView {
        pseudonym: seq![b'p'],
        head_limits: Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
        body_limits: lim(),
    }
}

/// Response limits for the examples.
pub open spec fn rhl() -> Limits {
    Limits { max_head_len: 1000, max_fields: 20, max_line_len: 200 }
}

/// The connection configuration of the examples: at most two interim responses.
pub open spec fn rc() -> ConnConfigView {
    ConnConfigView { proxy: pc(), resp_head_limits: rhl(), resp_body_limits: lim(), max_interim: 2 }
}

/// "GET" (the same octets as in sanity.rs and sanity_m3.rs; defined here to avoid an ambiguous
/// glob import)
pub open spec fn s_get() -> Seq<u8> { seq![b'G', b'E', b'T'] }

/// "/"
pub open spec fn s_slash() -> Seq<u8> { seq![b'/'] }

/// "OK"
pub open spec fn s_ok() -> Seq<u8> { seq![b'O', b'K'] }

/// A response head.
pub open spec fn rh(status: nat, reason: Seq<u8>, fields: Seq<Field>) -> ResponseHead {
    ResponseHead { status: status, reason: reason, fields: fields }
}

/// The proxy's "content-length: <v>" line.
pub open spec fn f_cl_out(v: Seq<u8>) -> Field { Field { name: name_content_length(), value: v } }

/// The proxy's "transfer-encoding: chunked" line.
pub open spec fn f_te_out() -> Field { Field { name: name_transfer_encoding(), value: coding_chunked() } }

/// "via: 1.1 p"
pub open spec fn f_via_p() -> Field { via_field(pc()) }

// ---------------------------------------------------------------- helper lemmas

/// The configuration is well-formed.
pub proof fn lemma_rc_wf()
    ensures
        conn_config_wf(rc()),
{
    assert(is_token(seq![b'p']));
}

/// The fields used below: names are told apart, none is a look-alike, none contains "_".
pub proof fn lemma_fields_plain()
    ensures
        is_cl_field(f_cl(seq![b'5'])),
        is_te_field(f_te()),
        !is_cl_field(f_te()) && !is_te_field(f_cl(seq![b'5'])),
        !is_cl_field(f_xfoo()) && !is_te_field(f_xfoo()),
        !is_framing_lookalike(f_cl(seq![b'5'])) && !is_framing_lookalike(f_cl(seq![b'6']))
            && !is_framing_lookalike(f_cl(seq![b'0'])),
        !is_framing_lookalike(f_te()),
        !is_framing_lookalike(f_xfoo()),
        no_underscore(f_cl(seq![b'5']).name) && no_underscore(f_te().name) && no_underscore(f_xfoo().name),
        is_hop_by_hop_name(f_te().name),
        !is_hop_by_hop_name(f_xfoo().name),
{
    super::sanity_m3::lemma_names();
    lemma_plain_names();
    assert(f_cl(seq![b'6']).name == f_cl(seq![b'5']).name);
    assert(f_cl(seq![b'0']).name == f_cl(seq![b'5']).name);
}

/// The values and kept fields of the field lists `one` = [a] and `two` = [a, b], with no
/// Connection field.
pub proof fn lemma_two(a: Field, b: Field, one: Seq<Field>, two: Seq<Field>)
    requires
        one == seq![a],
        two == seq![a, b],
        !eq_ignore_case(a.name, n_connection()),
        !eq_ignore_case(b.name, n_connection()),
    ensures
        forall|n: Seq<u8>| #[trigger] field_values(one, n) == pick(a, n),
        forall|n: Seq<u8>| #[trigger] field_values(two, n) == pick(a, n) + pick(b, n),
        kept_fields(one, one) == keep(a, one),
        kept_fields(two, two) == keep(a, two) + keep(b, two),
        connection_ok(one) && connection_ok(two),
        forall|n: Seq<u8>| !#[trigger] nominated(one, n),
        forall|n: Seq<u8>| !#[trigger] nominated(two, n),
{
    assert forall|n: Seq<u8>| #[trigger] field_values(one, n) == pick(a, n) by {
        lemma_fields4(a, b, a, a, n, one);
    }
    assert forall|n: Seq<u8>| #[trigger] field_values(two, n) == pick(a, n) + pick(b, n) by {
        lemma_fields4(a, b, a, a, n, two);
    }
    lemma_fields4(a, b, a, a, n_connection(), one);
    lemma_fields4(a, b, a, a, n_connection(), two);
    assert(field_values(one, n_connection()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(two, n_connection()) =~= Seq::<Seq<u8>>::empty());
    lemma_no_connection(one);
    lemma_no_connection(two);
}

/// The request "GET / HTTP/1.1" + "Host: a" carries no "close" and no content (so it is not a
/// GET with content, D-104).
pub proof fn lemma_get_no_close()
    ensures
        !has_close(m_get_host()),
        m_get_host().method == s_get(),
        request_framing(m_get_host(), lim()) == Framing::NoBody,
        !content_on_get_delete(m_get_host(), pc().body_limits),
{
    let x = f_host(s_a());
    assert(m_get_host().fields =~= seq![x]);
    super::sanity_m3::lemma_names();
    lemma_fields4(x, x, x, x, n_connection(), seq![x]);
    lemma_fields4(x, x, x, x, name_content_length(), seq![x]);
    lemma_fields4(x, x, x, x, name_transfer_encoding(), seq![x]);
    lemma_no_connection(seq![x]);
    assert(!has_framing_lookalike(m_get_host().fields));
}

/// No field and no special look-alike in a list of plain names.
pub proof fn lemma_no_lookalikes(fs: Seq<Field>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> no_underscore(#[trigger] fs[i].name),
        forall|i: int| 0 <= i < fs.len() ==> !is_framing_lookalike(#[trigger] fs[i]),
    ensures
        !has_special_lookalike(fs),
        !has_framing_lookalike(fs),
{
    lemma_no_special_lookalike(fs);
}

/// The canonical spelling of valid fields is a wire spelling of them (as the M1 proof).
pub proof fn lemma_ser_fields(fields: Seq<Field>)
    requires
        forall|i: int| 0 <= i < fields.len() ==> valid_field(#[trigger] fields[i]),
    ensures
        wire_field_lines(serialize_fields(fields), fields),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let f = fields[0];
        assert(valid_field(f));
        let ows1 = seq![SP];
        let ows2 = Seq::<u8>::empty();
        let line = f.name + seq![COLON] + ows1 + f.value + ows2;
        assert(is_ows(ows1) && is_ows(ows2));
        assert(wire_field_line(line, f));
        assert forall|i: int| 0 <= i < fields.drop_first().len() implies valid_field(
            #[trigger] fields.drop_first()[i],
        ) by {
            assert(fields.drop_first()[i] == fields[i + 1]);
        }
        lemma_ser_fields(fields.drop_first());
        let rest = serialize_fields(fields.drop_first());
        assert(serialize_fields(fields) =~= line + crlf() + rest);
    }
}

/// The canonical spelling of a valid head is a wire spelling of it, and is accepted under limits
/// whose line length bounds the whole spelling.
pub proof fn lemma_ser_head(h: ResponseHead, l: Limits)
    requires
        valid_response_head(h),
        serialize_response_head(h).len() <= l.max_line_len,
        serialize_response_head(h).len() <= l.max_head_len,
        h.fields.len() <= l.max_fields,
    ensures
        wire_response_head(serialize_response_head(h), h),
        resp_accepts(serialize_response_head(h), h, l),
{
    lemma_ser_fields(h.fields);
    let sl = http_version_1_1() + seq![SP] + status_digits(h.status) + seq![SP] + h.reason;
    assert(wire_status_line(sl, h));
    assert(serialize_response_head(h) =~= sl + crlf() + serialize_fields(h.fields) + crlf());
}

// ---------------------------------------------------------------- positive examples

/// P1: "200 OK" with "Content-Length: 5" to GET: framing ContentLength(5); accepted; forwarded
/// as "200 OK" + "content-length: 5" + "via: 1.1 p" (the received line replaced by the
/// canonical one, D-055).
pub proof fn pos_200_content_length()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![f_cl(seq![b'5'])]), lim()) == RespFraming::ContentLength(5),
        response_acceptable(s_get(), rh(200, s_ok(), seq![f_cl(seq![b'5'])]), rc()),
        forward_response_head(m_get_host(), rh(200, s_ok(), seq![f_cl(seq![b'5'])]), rc()) == rh(
            200,
            s_ok(),
            seq![f_cl_out(seq![b'5']), f_via_p()],
        ),
{
    let c = f_cl(seq![b'5']);
    let fs = seq![c];
    let h = rh(200, s_ok(), fs);
    lemma_fields_plain();
    lemma_two(c, c, fs, seq![c, c]);
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 3);
    assert(decimal_value(seq![b'5']) == 5);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), lim()) == Framing::ContentLength(5));
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    assert(response_framing(s_get(), h, lim()) == RespFraming::ContentLength(5));
    lemma_no_lookalikes(fs);
    assert(valid_response_head(h));
    assert(response_acceptable(s_get(), h, rc()));
    lemma_get_no_close();
    assert(!closes_after(m_get_host(), h, rc()));
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(decimal_digits(5) =~= seq![b'5']);
    assert(forward_response_head(m_get_host(), h, rc()).fields =~= seq![f_cl_out(seq![b'5']), f_via_p()]);
}

/// P2: "200 OK" with "Transfer-Encoding: chunked": framing Chunked; forwarded with the proxy's
/// own "transfer-encoding: chunked" (the received one is hop-by-hop and dropped).
pub proof fn pos_200_chunked()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![f_te()]), lim()) == RespFraming::Chunked,
        response_acceptable(s_get(), rh(200, s_ok(), seq![f_te()]), rc()),
        forward_response_head(m_get_host(), rh(200, s_ok(), seq![f_te()]), rc()) == rh(200, s_ok(), seq![f_te_out(), f_via_p()]),
{
    let t = f_te();
    let fs = seq![t];
    let h = rh(200, s_ok(), fs);
    lemma_fields_plain();
    lemma_two(t, t, fs, seq![t, t]);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), lim()) == Framing::Chunked);
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    lemma_no_lookalikes(fs);
    assert(response_acceptable(s_get(), h, rc()));
    lemma_get_no_close();
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(forward_response_head(m_get_host(), h, rc()).fields =~= seq![f_te_out(), f_via_p()]);
}

/// P3: "204 " (empty reason, the SP kept) with no fields: NoBody; forwarded with Via only.
pub proof fn pos_204()
    ensures
        response_framing(s_get(), rh(204, Seq::empty(), Seq::empty()), lim()) == RespFraming::NoBody,
        response_acceptable(s_get(), rh(204, Seq::empty(), Seq::empty()), rc()),
        forward_response_head(m_get_host(), rh(204, Seq::empty(), Seq::empty()), rc()) == rh(204, Seq::empty(), seq![f_via_p()]),
{
    let fs = Seq::<Field>::empty();
    let h = rh(204, Seq::empty(), fs);
    assert(field_values(fs, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(fs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(!has_framing_lookalike(fs));
    lemma_no_connection(fs);
    lemma_no_lookalikes(fs);
    assert(response_acceptable(s_get(), h, rc()));
    lemma_get_no_close();
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(kept_cl(fs) =~= Seq::<Field>::empty());
    assert(forward_response_head(m_get_host(), h, rc()).fields =~= seq![f_via_p()]);
}

/// P4: "304" with "Content-Length: 5" to GET, and P5: "200 OK" with "Content-Length: 5" to
/// HEAD: NoBody (no body follows), and the Content-Length is forwarded as
/// "content-length: 5" (RFC 9110 §8.6).
pub proof fn pos_304_and_head_with_cl()
    ensures
        response_framing(s_get(), rh(304, Seq::empty(), seq![f_cl(seq![b'5'])]), lim()) == RespFraming::NoBody,
        response_acceptable(s_get(), rh(304, Seq::empty(), seq![f_cl(seq![b'5'])]), rc()),
        forward_response_head(m_get_host(), rh(304, Seq::empty(), seq![f_cl(seq![b'5'])]), rc()) == rh(
            304,
            Seq::empty(),
            seq![f_cl_out(seq![b'5']), f_via_p()],
        ),
        response_framing(m_head(), rh(200, s_ok(), seq![f_cl(seq![b'5'])]), lim()) == RespFraming::NoBody,
        response_acceptable(m_head(), rh(200, s_ok(), seq![f_cl(seq![b'5'])]), rc()),
        wire_resp_body(RespFraming::NoBody, lim(), Seq::empty(), Seq::empty(), Seq::empty(), false),
        !wire_resp_body(RespFraming::NoBody, lim(), seq![b'h'], seq![b'h'], Seq::empty(), false),
{
    let c = f_cl(seq![b'5']);
    let fs = seq![c];
    lemma_fields_plain();
    lemma_two(c, c, fs, seq![c, c]);
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 3);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), any_length(lim())) == Framing::ContentLength(5));
    assert(eq_ignore_case(m_head(), m_head()));
    let h3 = rh(304, Seq::empty(), fs);
    let h2 = rh(200, s_ok(), fs);
    assert(response_framing(s_get(), h3, lim()) == RespFraming::NoBody);
    assert(response_framing(m_head(), h2, lim()) == RespFraming::NoBody);
    lemma_no_lookalikes(fs);
    assert(response_acceptable(s_get(), h3, rc()));
    assert(response_acceptable(m_head(), h2, rc()));
    lemma_get_no_close();
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(kept_cl(fs) =~= seq![f_cl_out(seq![b'5'])]);
    assert(forward_response_head(m_get_host(), h3, rc()).fields =~= seq![f_cl_out(seq![b'5']), f_via_p()]);
}

/// P6: "200 OK" with no framing field (and "X-Foo: 1"): delimited by the upstream closing
/// (UntilClose). It is forwarded re-framed as chunked, with "connection: close"; its content
/// "hi" is written as one chunk and the last chunk: "2\r\nhi\r\n0\r\n\r\n". As an upstream body it is
/// complete only at the end of the stream.
pub proof fn pos_until_close_reframed()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![f_xfoo()]), lim()) == RespFraming::UntilClose,
        response_acceptable(s_get(), rh(200, s_ok(), seq![f_xfoo()]), rc()),
        closes_after(m_get_host(), rh(200, s_ok(), seq![f_xfoo()]), rc()),
        forward_response_head(m_get_host(), rh(200, s_ok(), seq![f_xfoo()]), rc()) == rh(
            200,
            s_ok(),
            seq![f_xfoo(), f_te_out(), close_field(), f_via_p()],
        ),
        emitted_framing(RespFraming::UntilClose) == Framing::Chunked,
        serialize_body(Framing::Chunked, seq![seq![b'h', b'i']], Seq::empty()) == seq![
            b'2', CR, LF, b'h', b'i', CR, LF, b'0', CR, LF, CR, LF,
        ],
        wire_resp_body(RespFraming::UntilClose, lim(), seq![b'h', b'i'], seq![b'h', b'i'], Seq::empty(), true),
        !wire_resp_body(RespFraming::UntilClose, lim(), seq![b'h', b'i'], seq![b'h', b'i'], Seq::empty(), false),
{
    let x = f_xfoo();
    let fs = seq![x];
    let h = rh(200, s_ok(), fs);
    lemma_fields_plain();
    super::sanity_m3::lemma_names();
    lemma_two(x, x, fs, seq![x, x]);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), lim()) == Framing::NoBody);
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    lemma_no_lookalikes(fs);
    assert(response_acceptable(s_get(), h, rc()));
    assert(closes_after(m_get_host(), h, rc()));
    assert(kept_fields(fs, fs) =~= seq![x]);
    assert(forward_response_head(m_get_host(), h, rc()).fields =~= seq![x, f_te_out(), close_field(), f_via_p()]);
    let p = seq![seq![b'h', b'i']];
    assert(p.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(hex_digits(2) =~= seq![b'2']);
    assert(serialize_chunk(seq![b'h', b'i']) =~= seq![b'2', CR, LF, b'h', b'i', CR, LF]);
    assert(serialize_chunks(p) =~= serialize_chunk(seq![b'h', b'i']) + serialize_chunks(Seq::<Seq<u8>>::empty()));
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(serialize_body(Framing::Chunked, p, Seq::empty()) =~= seq![
        b'2', CR, LF, b'h', b'i', CR, LF, b'0', CR, LF, CR, LF,
    ]);
}

/// "Continue"
pub open spec fn s_continue() -> Seq<u8> { seq![b'C', b'o', b'n', b't', b'i', b'n', b'u', b'e'] }

/// "HTTP/1.1 100 Continue\r\n\r\n"
pub open spec fn h100() -> ResponseHead { rh(100, s_continue(), Seq::empty()) }

/// "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"
pub open spec fn h200_cl0() -> ResponseHead { rh(200, s_ok(), seq![f_cl(seq![b'0'])]) }

/// P7: "100 Continue" then "200 OK" with "Content-Length: 0", one after the other, is one answer to
/// GET: one interim head, then the final response with empty content. The 100 is forwarded as an
/// interim response with Via (RFC 9110 §15.2: "A proxy MUST forward 1xx responses").
pub proof fn pos_100_then_200()
    ensures
        serialize_response_head(h100()) == seq![
            b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'1', b'0', b'0', SP,
            b'C', b'o', b'n', b't', b'i', b'n', b'u', b'e', CR, LF, CR, LF,
        ],
        wire_answer(
            serialize_response_head(h100()) + serialize_response_head(h200_cl0()),
            s_get(),
            Answer { interim: seq![h100()], response: Response { head: h200_cl0(), body: Seq::empty(), trailers: Seq::empty() } },
            rhl(),
            lim(),
            false,
        ),
        answer_ok(
            s_get(),
            Answer { interim: seq![h100()], response: Response { head: h200_cl0(), body: Seq::empty(), trailers: Seq::empty() } },
            rc(),
        ),
        forward_response_head(m_get_host(), h100(), rc()) == rh(100, s_continue(), seq![f_via_p()]),
{
    let i = h100();
    let f = h200_cl0();
    let c = f_cl(seq![b'0']);
    let e = Seq::<Field>::empty();
    lemma_fields_plain();
    // the interim head
    assert(field_values(e, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(e, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(!has_framing_lookalike(e));
    lemma_no_connection(e);
    lemma_no_lookalikes(e);
    assert(response_framing(s_get(), i, lim()) == RespFraming::NoBody);
    assert(valid_response_head(i));
    assert(response_acceptable(s_get(), i, rc()));
    assert(status_digits(100) =~= seq![b'1', b'0', b'0']);
    assert(serialize_fields(e) =~= Seq::<u8>::empty());
    let bi = serialize_response_head(i);
    assert(bi =~= seq![
        b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'1', b'0', b'0', SP,
        b'C', b'o', b'n', b't', b'i', b'n', b'u', b'e', CR, LF, CR, LF,
    ]);
    lemma_ser_head(i, rhl());
    // the final head
    let fs = seq![c];
    lemma_two(c, c, fs, seq![c, c]);
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 3);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), lim()) == Framing::ContentLength(0));
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    assert(response_framing(s_get(), f, lim()) == RespFraming::ContentLength(0));
    lemma_no_lookalikes(fs);
    assert(valid_response_head(f));
    assert(response_acceptable(s_get(), f, rc()));
    assert(status_digits(200) =~= seq![b'2', b'0', b'0']);
    let bf = serialize_response_head(f);
    assert(fs.drop_first() =~= e);
    assert(serialize_fields(fs) =~= serialize_field(c) + serialize_fields(e));
    assert(bf.len() == 38);
    lemma_ser_head(f, rhl());
    // the answer
    let ibs = seq![bi];
    assert(ibs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(Seq::<Seq<u8>>::empty()) =~= Seq::<u8>::empty());
    assert(concat(ibs) =~= ibs[0] + concat(ibs.drop_first()));
    assert(concat(ibs) =~= bi);
    assert(resp_accepts(ibs[0], seq![i][0], rhl()));
    assert(wire_interims(bi, seq![i], rhl()));
    let a = Answer { interim: seq![i], response: Response { head: f, body: Seq::empty(), trailers: Seq::empty() } };
    let eb = Seq::<u8>::empty();
    assert(wire_resp_body(RespFraming::ContentLength(0), lim(), eb, eb, Seq::empty(), false));
    assert(bi + bf =~= bi + bf + eb);
    assert(interims_ok(s_get(), seq![i], rc()));
    lemma_get_no_close();
    assert(kept_fields(e, e) =~= e);
    assert(kept_cl(e) =~= e);
    assert(forward_response_head(m_get_host(), i, rc()).fields =~= seq![f_via_p()]);
}

/// "content-length: 0"
pub open spec fn f_cl0() -> Field { Field { name: name_content_length(), value: seq![0x30u8] } }

/// The two fields of every proxy-generated response, and their framing: ContentLength(0).
pub proof fn lemma_error_fields(s: nat)
    ensures
        error_head(s).fields == seq![f_cl0(), close_field()],
        valid_field(f_cl0()) && valid_field(close_field()),
        request_framing(fields_only(error_head(s).fields), lim()) == Framing::ContentLength(0),
        request_framing(fields_only(error_head(s).fields), any_length(lim())) == Framing::ContentLength(0),
        serialize_fields(error_head(s).fields) == serialize_field(f_cl0()) + serialize_field(close_field()),
{
    let z = f_cl0();
    let k = close_field();
    let fs = seq![z, k];
    assert(error_head(s).fields =~= fs);
    assert(!is_framing_lookalike(z));
    assert(!is_framing_lookalike(k));
    assert(!has_framing_lookalike(fs));
    lemma_fields4(z, k, z, z, name_content_length(), fs);
    lemma_fields4(z, k, z, z, name_transfer_encoding(), fs);
    assert(pick(z, name_content_length()) =~= seq![seq![0x30u8]]);
    assert(pick(k, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(pick(z, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(pick(k, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(fs, name_content_length()) =~= seq![seq![0x30u8]]);
    assert(field_values(fs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(seq![0x30u8].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![0x30u8]) == 0);
    assert(is_content_length_value(seq![0x30u8]));
    assert(fs.drop_first() =~= seq![k]);
    assert(seq![k].drop_first() =~= Seq::<Field>::empty());
    assert(serialize_fields(seq![k]) =~= serialize_field(k) + serialize_fields(Seq::<Field>::empty()));
    assert(serialize_fields(fs) =~= serialize_field(z) + serialize_fields(seq![k]));
}

/// P8: the proxy's 502 is exactly these octets; the 417 (the longest) has 73.
pub proof fn pos_error_octets()
    ensures
        error_response(502) == seq![
            b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'5', b'0', b'2', SP,
            b'B', b'a', b'd', SP, b'G', b'a', b't', b'e', b'w', b'a', b'y', CR, LF,
            b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h', b':', SP, b'0', CR, LF,
            b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n', b':', SP, b'c', b'l', b'o', b's', b'e', CR, LF,
            CR, LF,
        ],
        error_response(417).len() == 73,
{
    lemma_error_fields(502);
    lemma_error_fields(417);
    assert(status_digits(502) =~= seq![b'5', b'0', b'2']);
    assert(error_response(502) =~= seq![
        b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'5', b'0', b'2', SP,
        b'B', b'a', b'd', SP, b'G', b'a', b't', b'e', b'w', b'a', b'y', CR, LF,
        b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h', b':', SP, b'0', CR, LF,
        b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n', b':', SP, b'c', b'l', b'o', b's', b'e', CR, LF,
        CR, LF,
    ]);
}

/// P9: every proxy-generated response is a well-formed head of at most 73 octets.
pub proof fn pos_error_heads(s: nat)
    requires
        is_error_status(s),
    ensures
        valid_response_head(error_head(s)),
        error_response(s).len() <= 73,
{
    lemma_error_fields(s);
    assert(valid_response_head(error_head(s)));
    assert(serialize_field(f_cl0()).len() == 19);
    assert(serialize_field(close_field()).len() == 19);
    assert(error_reason(s).len() <= 18);
}

/// P10: the 502 is one complete answer (no content) to GET, and equally to HEAD.
pub proof fn pos_error_answer(m: Seq<u8>)
    requires
        m == s_get() || m == m_head(),
    ensures
        wire_answer(error_response(502), m, error_answer(502), rhl(), lim(), false),
{
    pos_error_heads(502);
    lemma_error_fields(502);
    lemma_ser_head(error_head(502), rhl());
    assert(eq_ignore_case(m_head(), m_head()));
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    let e = Seq::<u8>::empty();
    let b = error_response(502);
    let ibs = Seq::<Seq<u8>>::empty();
    assert(concat(ibs) =~= e);
    assert(wire_interims(e, Seq::<ResponseHead>::empty(), rhl()));
    assert(b =~= e + b + e);
    if m == s_get() {
        assert(response_framing(m, error_head(502), lim()) == RespFraming::ContentLength(0));
        assert(wire_resp_body(RespFraming::ContentLength(0), lim(), e, e, Seq::empty(), false));
    } else {
        assert(response_framing(m, error_head(502), lim()) == RespFraming::NoBody);
        assert(wire_resp_body(RespFraming::NoBody, lim(), e, e, Seq::empty(), false));
    }
}

// ---------------------------------------------------------------- negative examples

/// "HTTP/1.1"
pub open spec fn s_v11() -> Seq<u8> { seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'] }

/// N1 (D-073): "HTTP/1.0 200 OK" is not a status line: only HTTP/1.1 responses are accepted.
pub proof fn neg_http_1_0()
    ensures
        forall|h: ResponseHead|
            !wire_status_line(seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'0', SP, b'2', b'0', b'0', SP, b'O', b'K'], h),
{
    let line = seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'0', SP, b'2', b'0', b'0', SP, b'O', b'K'];
    assert forall|h: ResponseHead| !wire_status_line(line, h) by {
        if wire_status_line(line, h) {
            assert(line[7] == http_version_1_1()[7]);
        }
    }
}

/// N2 (RFC 9112 §4, status-code = 3DIGIT): "HTTP/1.1 20 OK" (two digits) is not a status line.
pub proof fn neg_two_digit_status()
    ensures
        forall|h: ResponseHead| !wire_status_line(seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'2', b'0', SP, b'O', b'K'], h),
{
    let line = seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'2', b'0', SP, b'O', b'K'];
    assert forall|h: ResponseHead| !wire_status_line(line, h) by {
        if wire_status_line(line, h) {
            let d = status_digits(h.status);
            assert(line[11] == d[2]);
            assert(h.status % 10 < 10);
            assert(d[2] == (0x30 + h.status % 10) as u8);
            assert(false);
        }
    }
}

/// N3 (D-075, RFC 9112 §4: "A server MUST send the space that separates the status-code from
/// the reason-phrase even when the reason-phrase is absent"): "HTTP/1.1 200" CRLF CRLF, without
/// that SP, is not a response head.
pub proof fn neg_missing_sp_after_status()
    ensures
        forall|h: ResponseHead|
            !wire_response_head(seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'2', b'0', b'0', CR, LF, CR, LF], h),
{
    let b = seq![b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', SP, b'2', b'0', b'0', CR, LF, CR, LF];
    assert forall|h: ResponseHead| !wire_response_head(b, h) by {
        if wire_response_head(b, h) {
            let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
                b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(fl, h.fields);
            assert(sl.len() >= 13);
            assert(b[12] == sl[12]);
            assert(sl[12] == SP);
        }
    }
}

/// N4 (D-003 for responses): bare LF line ends: "HTTP/1.1 200 OK" LF LF is not a response head.
pub proof fn neg_bare_lf()
    ensures
        forall|h: ResponseHead| !wire_response_head(s_v11() + seq![SP, b'2', b'0', b'0', SP, b'O', b'K', LF, LF], h),
{
    let b = s_v11() + seq![SP, b'2', b'0', b'0', SP, b'O', b'K', LF, LF];
    assert forall|h: ResponseHead| !wire_response_head(b, h) by {
        if wire_response_head(b, h) {
            let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
                b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(fl, h.fields);
            assert(b[b.len() - 2] == (sl + crlf() + fl + crlf())[b.len() - 2]);
            assert(b[b.len() - 2] == CR);
        }
    }
}

/// N5 (rule 3, RFC 9112 §11.1 response splitting): a response with both Transfer-Encoding and
/// Content-Length is refused, also for HEAD and 304 where no body follows.
pub proof fn neg_te_and_cl()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![f_te(), f_cl(seq![b'5'])]), lim()) is Invalid,
        response_framing(m_head(), rh(200, s_ok(), seq![f_te(), f_cl(seq![b'5'])]), lim()) is Invalid,
        response_framing(s_get(), rh(304, s_ok(), seq![f_te(), f_cl(seq![b'5'])]), lim()) is Invalid,
{
    let t = f_te();
    let c = f_cl(seq![b'5']);
    lemma_fields_plain();
    lemma_two(t, c, seq![t], seq![t, c]);
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    assert(request_framing(fields_only(seq![t, c]), lim()) is Invalid);
    assert(request_framing(fields_only(seq![t, c]), any_length(lim())) is Invalid);
}

/// N6 (rule 5; the classic response-splitting setup): two Content-Length lines with different
/// values are refused, for GET, HEAD and 304 alike.
pub proof fn neg_duplicate_cl()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![f_cl(seq![b'5']), f_cl(seq![b'6'])]), lim()) is Invalid,
        response_framing(m_head(), rh(200, s_ok(), seq![f_cl(seq![b'5']), f_cl(seq![b'6'])]), lim()) is Invalid,
        response_framing(s_get(), rh(304, s_ok(), seq![f_cl(seq![b'5']), f_cl(seq![b'6'])]), lim()) is Invalid,
{
    let c = f_cl(seq![b'5']);
    let d = f_cl(seq![b'6']);
    lemma_fields_plain();
    lemma_two(c, d, seq![c], seq![c, d]);
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    assert(request_framing(fields_only(seq![c, d]), lim()) is Invalid);
    assert(request_framing(fields_only(seq![c, d]), any_length(lim())) is Invalid);
}

/// N7 (D-039): "Transfer_Encoding: chunked" is a look-alike: the response is refused, whatever
/// the status (here 200 and 204).
pub proof fn neg_te_lookalike()
    ensures
        response_framing(s_get(), rh(200, s_ok(), seq![Field { name: super::sanity_m2::s_te_underscore(), value: coding_chunked() }]), lim()) is Invalid,
        response_framing(s_get(), rh(204, s_ok(), seq![Field { name: super::sanity_m2::s_te_underscore(), value: coding_chunked() }]), lim()) is Invalid,
{
    let u = Field { name: super::sanity_m2::s_te_underscore(), value: coding_chunked() };
    assert(ascii_lower(super::sanity_m2::s_te_underscore()[8]) != ascii_lower(name_transfer_encoding()[8]));
    assert(eq_folded(u.name, name_transfer_encoding()));
    assert(is_framing_lookalike(u));
    let one = seq![u];
    assert(one[0] == u);
    assert(has_framing_lookalike(one));
    assert(!eq_ignore_case(s_get(), m_head()));
    assert(!eq_ignore_case(s_get(), m_connect()));
    assert(request_framing(fields_only(one), lim()) is Invalid);
}

/// N8 (D-083): 101 (Switching Protocols) is refused (the proxy answers 502).
pub proof fn neg_101()
    ensures
        !response_acceptable(s_get(), rh(101, s_ok(), Seq::empty()), rc()),
{
}

/// N9 (D-077 as amended by D-106; RFC 9112 §6.1, RFC 9110 §8.6: "A server MUST NOT send" them):
/// Transfer-Encoding on a 204, "Content-Length: 5" on a 204, "Content-Length: 0" on a 100, and
/// Transfer-Encoding on a 100 are refused. ("Content-Length: 0" on a 204 is accepted since
/// D-106, P13 `pos_204_cl0`.)
pub proof fn neg_framing_on_204_and_1xx()
    ensures
        response_framing(s_get(), rh(204, s_ok(), seq![f_te()]), lim()) is Invalid,
        response_framing(s_get(), rh(204, s_ok(), seq![f_cl(seq![b'5'])]), lim()) is Invalid,
        response_framing(s_get(), rh(100, s_ok(), seq![f_cl(seq![b'0'])]), lim()) is Invalid,
        response_framing(s_get(), rh(100, s_ok(), seq![f_te()]), lim()) is Invalid,
{
    let t = f_te();
    let c = f_cl(seq![b'0']);
    let c5 = f_cl(seq![b'5']);
    lemma_fields_plain();
    lemma_two(t, t, seq![t], seq![t, t]);
    lemma_two(c, c, seq![c], seq![c, c]);
    lemma_two(c5, c5, seq![c5], seq![c5, c5]);
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(!has_framing_lookalike(seq![t]));
    assert(!has_framing_lookalike(seq![c]));
    assert(!has_framing_lookalike(seq![c5]));
    assert(request_framing(fields_only(seq![t]), lim()) is Chunked);
    assert(request_framing(fields_only(seq![c]), lim()) == Framing::ContentLength(0));
    assert(request_framing(fields_only(seq![c5]), lim()) == Framing::ContentLength(5));
}

/// N10 (D-074, D-081): status 600 and 099 are not valid; a third interim response is one too
/// many under `max_interim` = 2.
pub proof fn neg_status_range_and_interims()
    ensures
        !valid_response_head(rh(600, s_ok(), Seq::empty())),
        !valid_response_head(rh(99, s_ok(), Seq::empty())),
        !answer_ok(
            s_get(),
            Answer {
                interim: seq![h100(), h100(), h100()],
                response: Response { head: h200_cl0(), body: Seq::empty(), trailers: Seq::empty() },
            },
            rc(),
        ),
{
}

/// N11 (D-053 for responses): "Connection: content-length" in a response is refused (a
/// conforming client would delete the framing field).
pub proof fn neg_connection_cl()
    ensures
        !response_acceptable(s_get(), rh(200, s_ok(), seq![f_conn(name_content_length())]), rc()),
{
    let k = f_conn(name_content_length());
    let fs = seq![k];
    super::sanity_m3::lemma_names();
    lemma_fields4(k, k, k, k, n_connection(), fs);
    assert(eq_ignore_case(k.name, n_connection()));
    assert(field_values(fs, n_connection()) =~= seq![name_content_length()]);
    lemma_single_option(fs, name_content_length());
    assert(conn_options(fs)[0] == name_content_length());
    assert(eq_folded(name_content_length(), name_content_length()));
    assert(refused_option(conn_options(fs)[0]));
    assert(!connection_ok(fs));
}

// ---------------------------------------------------------------- the connection

/// P11 (non-vacuity of `ConnectionCore::new`): the connection invariant holds for the empty
/// connection, under any configuration.
pub proof fn pos_conn_start(cfg: ConnConfigView)
    ensures
        conn_inv(hist_start(), view_start(), cfg),
{
    let e = Seq::<u8>::empty();
    let bs = Seq::<Seq<u8>>::empty();
    let rs = Seq::<Request>::empty();
    let ps = Seq::<Seq<Seq<u8>>>::empty();
    let pcfg = cfg.proxy;
    assert(concat(bs) =~= e);
    assert(wire_messages(concat(bs), bs, rs, pcfg.head_limits, pcfg.body_limits));
    assert(proxy_maps(rs, rs, pcfg));
    assert(pieces_fit(rs, ps));
    assert(tail_ok(e, e, None, pcfg));
    assert(emits(rs, ps, pcfg.body_limits) =~= bs);
    assert(e =~= concat(bs) + e);
    assert(requests_sent(e, e, rs, None, pcfg));
    let v = view_start();
    assert(started_heads(v) =~= Seq::<RequestHead>::empty());
    let as_ = Seq::<Answer>::empty();
    assert(answers_read(bs, started_heads(v), as_, upstream_ended(hist_start(), v), cfg));
    assert(pieces_fit_answers(as_, ps));
    assert(rest_ok(v, started_heads(v), e, cfg));
    assert(emit_answers(started_heads(v), as_, ps, cfg) =~= bs);
}

/// "HTTP/1.1 204 " CRLF CRLF
pub open spec fn h204() -> ResponseHead { rh(204, Seq::empty(), Seq::empty()) }

/// The answer "204" with no fields to a request.
pub open spec fn ans204() -> Answer {
    Answer { interim: Seq::empty(), response: Response { head: h204(), body: Seq::empty(), trailers: Seq::empty() } }
}

/// The client request of the examples, as received and as forwarded.
pub open spec fn r_get() -> Request { Request { head: m_get_host(), body: Seq::empty(), trailers: Seq::empty() } }

pub open spec fn o_get() -> Request {
    Request {
        head: RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_via()] },
        body: Seq::empty(),
        trailers: Seq::empty(),
    }
}

/// The four histories after two complete exchanges "GET / + Host: a" -> "204".
pub open spec fn hist2() -> ConnHist {
    let g = b_get_host();
    let o = serialize_request_head(o_get().head);
    let a = serialize_response_head(h204());
    let c = serialize_response_head(forward_response_head(m_get_host(), h204(), rc()));
    ConnHist { ci: g + g, uo: o + o, ui: a + a, co: c + c, ueof: false, ceof: false }
}

pub open spec fn view2() -> ConnView {
    ConnView {
        reqs: seq![r_get(), r_get()],
        cur: None,
        early: false,
        answers: seq![ans204(), ans204()],
        ub: Seq::empty(),
        interim: Seq::empty(),
        fin: None,
        bb: Seq::empty(),
        error: None,
    }
}

/// The forwarded request has no body framing (so it is written as its head alone).
pub proof fn lemma_o_get_no_body()
    ensures
        request_framing(o_get().head, lim()) == Framing::NoBody,
        emit_request(o_get(), Seq::empty(), lim()) == serialize_request_head(o_get().head),
{
    let x = f_host(s_a());
    let y = f_via();
    let fs = seq![x, y];
    super::sanity_m3::lemma_names();
    lemma_fields4(x, y, x, x, name_content_length(), fs);
    lemma_fields4(x, y, x, x, name_transfer_encoding(), fs);
    assert(!is_framing_lookalike(y));
    assert(!has_framing_lookalike(fs));
    assert(field_values(fs, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(fs, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(serialize_request_head(o_get().head) + Seq::<u8>::empty() =~= serialize_request_head(o_get().head));
}

/// The request side of `hist2`: two complete requests, forwarded.
pub proof fn lemma_requests2()
    ensures
        requests_sent(hist2().ci, hist2().uo, view2().reqs, None, pc()),
{
    pos_stream_premises();
    lemma_o_get_no_body();
    lemma_get_no_close();
    let g = b_get_host();
    let o = serialize_request_head(o_get().head);
    let e = Seq::<u8>::empty();
    let bs = seq![g, g];
    let rs = seq![r_get(), r_get()];
    let os = seq![o_get(), o_get()];
    let ep = Seq::<Seq<u8>>::empty();
    let ps = seq![ep, ep];
    assert(wire_messages(g, seq![g], seq![r_get()], pc().head_limits, pc().body_limits));
    assert(seq![g][0] == g && seq![r_get()][0] == r_get());
    assert(wire_request(g, r_get(), pc().head_limits, pc().body_limits));
    assert(proxy_maps(seq![r_get()], seq![o_get()], pc()));
    assert(proxy_request(seq![r_get()][0], pc()) == Some(seq![o_get()][0]));
    assert(proxy_request(r_get(), pc()) == Some(o_get()));
    assert(bs.drop_first() =~= seq![g]);
    assert(seq![g].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(Seq::<Seq<u8>>::empty()) =~= e);
    assert(concat(seq![g]) =~= g + e);
    assert(concat(bs) =~= g + g);
    assert(wire_messages(concat(bs), bs, rs, pc().head_limits, pc().body_limits));
    assert(proxy_maps(rs, os, pc()));
    assert(concat(ep) =~= e);
    assert(pieces_fit(rs, ps));
    let em = emits(os, ps, pc().body_limits);
    assert(em =~= seq![o, o]);
    assert(seq![o, o].drop_first() =~= seq![o]);
    assert(seq![o].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(seq![o]) =~= o + e);
    assert(concat(em) =~= o + o);
    assert(tail_ok(e, e, None, pc()));
    assert(hist2().ci =~= concat(bs) + e);
    assert(hist2().uo =~= concat(em) + e);
    assert(!has_close(rs[0].head));
    assert(close_only_last(rs));
}

/// P12 (non-vacuity of P-1 .. P-4): after two complete exchanges "GET / + Host: a" -> "204",
/// the connection invariant holds, with both answers read in order and both forwarded in
/// order; together with a well-formed configuration and client limits that satisfy
/// `client_limits_ok`, these are exactly the premises of `thm_pairing`.
pub proof fn pos_two_exchanges()
    ensures
        conn_config_wf(rc()),
        client_limits_ok(rc(), Limits { max_head_len: 2000, max_fields: 30, max_line_len: 300 }, lim()),
        conn_inv(hist2(), view2(), rc()),
        started_heads(view2()).len() == 2 && view2().answers.len() == 2,
{
    lemma_rc_wf();
    lemma_requests2();
    pos_204();
    let v = view2();
    let h = hist2();
    let e = Seq::<u8>::empty();
    let a = serialize_response_head(h204());
    let c = serialize_response_head(forward_response_head(m_get_host(), h204(), rc()));
    // heads
    let heads = started_heads(v);
    assert(heads =~= seq![m_get_host(), m_get_host()]);
    // the upstream side
    assert(valid_response_head(h204()));
    assert(serialize_fields(Seq::<Field>::empty()) =~= e);
    assert(status_digits(204) =~= seq![b'2', b'0', b'4']);
    assert(a.len() == 17);
    lemma_ser_head(h204(), rhl());
    let ibs = Seq::<Seq<u8>>::empty();
    assert(concat(ibs) =~= e);
    assert(wire_interims(e, Seq::<ResponseHead>::empty(), rhl()));
    assert(a =~= e + a + e);
    assert(wire_resp_body(RespFraming::NoBody, lim(), e, e, Seq::empty(), false));
    assert(wire_answer(a, s_get(), ans204(), rhl(), lim(), false));
    assert(interims_ok(s_get(), Seq::<ResponseHead>::empty(), rc()));
    assert(answer_ok(s_get(), ans204(), rc()));
    let ubs = seq![a, a];
    lemma_get_no_close();
    assert(answers_read(ubs, heads, v.answers, upstream_ended(h, v), rc()));
    assert(ubs.drop_first() =~= seq![a]);
    assert(seq![a].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(seq![a]) =~= a + e);
    assert(h.ui =~= concat(ubs) + e);
    // the client side
    let ep = Seq::<Seq<u8>>::empty();
    let aps = seq![ep, ep];
    assert(concat(ep) =~= e);
    assert(pieces_fit_answers(v.answers, aps));
    assert(emit_interims(m_get_host(), Seq::<ResponseHead>::empty(), rc()) =~= e) by {
        assert(Seq::new(0, |k: int| serialize_response_head(forward_response_head(m_get_host(), Seq::<ResponseHead>::empty()[k], rc())))
            =~= Seq::<Seq<u8>>::empty());
    }
    assert(emit_answer(m_get_host(), ans204(), ep, rc()) =~= c);
    let em = emit_answers(heads, v.answers, aps, rc());
    assert(em =~= seq![c, c]);
    assert(seq![c, c].drop_first() =~= seq![c]);
    assert(seq![c].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(seq![c]) =~= c + e);
    assert(h.co =~= concat(em) + e);
    assert(rest_ok(v, heads, e, rc()));
}


// ---------------------------------------------------------------- amendments after the M4 review

/// A1 (D-097, F5): the configuration of the examples still satisfies the amended
/// `conn_config_wf`, and client limits for it exist (the witness of `pos_two_exchanges`).
pub proof fn pos_rc_client_limits_exist()
    ensures
        conn_config_wf(rc()),
        exists|ohl: Limits, obl: BodyLimits| client_limits_ok(rc(), ohl, obl),
{
    lemma_rc_wf();
    let ohl = Limits { max_head_len: 2000, max_fields: 30, max_line_len: 300 };
    assert(client_limits_ok(rc(), ohl, lim()));
}

/// A2 (D-097, F5): the configuration of the review's counterexample (response head limit
/// `usize::MAX`), for which no client limits exist, is no longer well-formed.
pub proof fn neg_huge_resp_head_limit()
    ensures
        !conn_config_wf(ConnConfigView {
            proxy: pc(),
            resp_head_limits: Limits { max_head_len: usize::MAX, max_fields: 20, max_line_len: 200 },
            resp_body_limits: lim(),
            max_interim: 2,
        }),
{
}

/// A3 (D-094, F1): with the outstanding request completely forwarded (`cur` None), no answer in
/// progress carries a proxy-generated 400 or 417; a 502 is still possible.
pub proof fn neg_400_417_after_forwarded(v: ConnView, req: RequestHead, cb: Seq<u8>, cfg: ConnConfigView)
    requires
        v.cur is None,
        v.error == Some(400nat) || v.error == Some(417nat),
    ensures
        !current_ok(v, req, cb, cfg),
{
}

/// A4 (D-096, F4): after two exchanges, the second one marked `early` (its final head was
/// consumed while that request was in progress), the completed exchange requires closing; the
/// same state without the mark does not.
pub proof fn pos_early_closes()
    ensures
        exchange_closes(ConnView { early: true, ..view2() }, rc()),
        !exchange_closes(view2(), rc()),
{
    let v = view2();
    assert(started_heads(v) =~= seq![m_get_host(), m_get_host()]);
    let v2 = ConnView { early: true, ..view2() };
    assert(started_heads(v2) =~= seq![m_get_host(), m_get_host()]);
    lemma_get_no_close();
    pos_204();
}

// ---------------------------------------------------------------- 2026-11-20: client compatibility

/// P13 (D-106): "204" with exactly one "Content-Length: 0" to GET: framing NoBody; accepted; the
/// forwarded head has no Content-Length (only Via).
pub proof fn pos_204_cl0()
    ensures
        response_framing(s_get(), rh(204, Seq::empty(), seq![f_cl(seq![b'0'])]), lim()) == RespFraming::NoBody,
        response_acceptable(s_get(), rh(204, Seq::empty(), seq![f_cl(seq![b'0'])]), rc()),
        forward_response_head(m_get_host(), rh(204, Seq::empty(), seq![f_cl(seq![b'0'])]), rc()) == rh(
            204,
            Seq::empty(),
            seq![f_via_p()],
        ),
{
    let c = f_cl(seq![b'0']);
    let fs = seq![c];
    let h = rh(204, Seq::empty(), fs);
    lemma_fields_plain();
    lemma_two(c, c, fs, seq![c, c]);
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(!has_framing_lookalike(fs));
    assert(request_framing(fields_only(fs), lim()) == Framing::ContentLength(0));
    assert(response_framing(s_get(), h, lim()) == RespFraming::NoBody);
    assert forall|i: int| 0 <= i < fs.len() implies no_underscore(#[trigger] fs[i].name) by {}
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {}
    lemma_no_lookalikes(fs);
    assert(valid_response_head(h));
    assert(response_acceptable(s_get(), h, rc()));
    lemma_get_no_close();
    assert(!closes_after(m_get_host(), h, rc()));
    assert(dropped_field(c, fs));
    assert(kept_fields(fs, fs) =~= Seq::<Field>::empty());
    assert(forward_response_head(m_get_host(), h, rc()).fields =~= seq![f_via_p()]);
}

/// "GET / HTTP/1.1" + "Host: a" + "Expect: foo"
pub open spec fn m_get_expect_foo() -> RequestHead {
    RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_expect(s_foo())] }
}

/// "GET / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\n\r\n" (40 octets)
pub open spec fn b_get_expect_foo() -> Seq<u8> {
    seq![
        b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', 13u8, 10u8,
        b'H', b'o', b's', b't', b':', b' ', b'a', 13u8, 10u8,
        b'E', b'x', b'p', b'e', b'c', b't', b':', b' ', b'f', b'o', b'o', 13u8, 10u8,
        13u8, 10u8,
    ]
}

/// P14 (D-105): the octets "GET / HTTP/1.1" CRLF "Host: a" CRLF "Expect: foo" CRLF CRLF are an
/// M1-accepted head (under the request limits of `pc()`) that the proxy refuses, and whatever
/// follows them they are an `expect_head`: with no request in progress the step that closes on
/// them must write 417 (conn_contract.rs (iv)); 417 is then also justified (`error_justified`
/// needs `expect_head`).
pub proof fn pos_expect_foo_417(rest: Seq<u8>)
    ensures
        accepts(b_get_expect_foo(), m_get_expect_foo(), pc().head_limits),
        transform_request_head(m_get_expect_foo(), pc()) == None::<RequestHead>,
        expect_head(b_get_expect_foo() + rest, pc().head_limits),
{
    let m = m_get_expect_foo();
    let b = b_get_expect_foo();
    let x = f_host(s_a());
    let e = f_expect(s_foo());
    let rl = seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'];
    let l1 = seq![b'H', b'o', b's', b't', b':', b' ', b'a'];
    let l2 = seq![b'E', b'x', b'p', b'e', b'c', b't', b':', b' ', b'f', b'o', b'o'];
    assert(rl =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(is_token(m.method));
    assert(is_request_target(m.target));
    assert(wire_request_line(rl, m));
    assert(is_ows(seq![SP]) && is_ows(Seq::<u8>::empty()));
    assert(l1 =~= x.name + seq![COLON] + seq![SP] + x.value + Seq::<u8>::empty());
    assert(l2 =~= e.name + seq![COLON] + seq![SP] + e.value + Seq::<u8>::empty());
    assert(is_token(x.name) && is_field_value(x.value));
    assert(is_token(e.name) && is_field_value(e.value));
    assert(wire_field_line(l1, x));
    assert(wire_field_line(l2, e));
    let fs = m.fields;
    assert(fs.drop_first() =~= seq![e]);
    assert(seq![e].drop_first() =~= Seq::<Field>::empty());
    assert(wire_field_lines(Seq::<u8>::empty(), Seq::<Field>::empty()));
    let r2 = l2 + crlf();
    assert(r2 =~= l2 + crlf() + Seq::<u8>::empty());
    assert(wire_field_lines(r2, seq![e]));
    let fl = l1 + crlf() + r2;
    assert(wire_field_lines(fl, fs));
    assert(b =~= rl + crlf() + fl + crlf());
    assert(wire_request_head(b, m));
    assert forall|i: int, j: int| 0 <= i <= j <= b.len() && #[trigger] no_cr_lf(b.subrange(i, j)) implies j - i
        <= pc().head_limits.max_line_len by {}
    assert(within_limits(b, m, pc().head_limits));
    assert(accepts(b, m, pc().head_limits));
    super::sanity_m3::lemma_names();
    lemma_fields4(x, e, x, x, n_connection(), fs);
    assert(field_values(fs, n_connection()) =~= Seq::<Seq<u8>>::empty());
    super::sanity_m3::lemma_expect_name(s_foo(), fs);
    lemma_fields4(x, e, x, x, n_expect(), fs);
    assert(field_values(fs, n_expect()) =~= seq![s_foo()]);
    assert(!eq_ignore_case(s_foo(), v_100_continue()));
    assert(!expect_value_ok(fs));
    let input = b + rest;
    assert(input.subrange(0, b.len() as int) =~= b);
    assert(accepts(input.subrange(0, b.len() as int), m, pc().head_limits));
}

/// P15 (D-104): after the complete exchange "GET / + Host: a + Content-Length: 5" (5 content
/// octets) answered by "204", the exchange requires closing (`closes_after`, so also
/// `exchange_closes`), and the forwarded 204 carries "connection: close".
pub proof fn pos_get_content_closes()
    ensures
        closes_after(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), h204(), rc()),
        forward_response_head(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), h204(), rc()) == rh(
            204,
            Seq::empty(),
            seq![close_field(), f_via_p()],
        ),
{
    let x = f_host(s_a());
    let c = f_cl(seq![b'5']);
    let fs = seq![x, c];
    let req = get_with(fs);
    super::sanity_m3::lemma_names();
    lemma_fields4(x, c, x, x, name_content_length(), fs);
    lemma_fields4(x, c, x, x, name_transfer_encoding(), fs);
    assert(!is_framing_lookalike(c));
    assert forall|i: int| 0 <= i < fs.len() implies !is_framing_lookalike(#[trigger] fs[i]) by {
        if i == 0 {} else {}
    }
    assert(!has_framing_lookalike(fs));
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 2);
    assert(decimal_value(seq![b'5']) == 5);
    assert(field_values(fs, name_content_length()) =~= seq![seq![b'5']]);
    assert(request_framing(req, pc().body_limits) == Framing::ContentLength(5));
    assert(req.method == m_get());
    assert(content_on_get_delete(req, rc().proxy.body_limits));
    assert(closes_after(req, h204(), rc()));
    let hf = Seq::<Field>::empty();
    assert(field_values(hf, name_content_length()) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(hf, name_transfer_encoding()) =~= Seq::<Seq<u8>>::empty());
    assert(!has_framing_lookalike(hf));
    assert(response_framing(req.method, h204(), lim()) == RespFraming::NoBody);
    assert(kept_fields(hf, hf) =~= Seq::<Field>::empty());
    assert(is_final_status(204));
    assert(forward_response_head(req, h204(), rc()).fields =~= seq![close_field(), f_via_p()]);
}

} // verus!
