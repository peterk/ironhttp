//! Verified concrete examples: evidence that the spec is neither vacuous (it accepts
//! ordinary requests) nor lax (it refuses the M1 attack shapes). Not part of the spec
//! proper; nothing else depends on this file.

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

verus! {

// ---------------------------------------------------------------- helpers

/// "GET"
pub open spec fn s_get() -> Seq<u8> {
    seq![b'G', b'E', b'T']
}

/// "/"
pub open spec fn s_slash() -> Seq<u8> {
    seq![b'/']
}

/// "Host"
pub open spec fn s_host() -> Seq<u8> {
    seq![b'H', b'o', b's', b't']
}

/// "GET / HTTP/1.1"
pub open spec fn s_request_line() -> Seq<u8> {
    seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1']
}

/// The head { GET, /, [Host: a] }
pub open spec fn m_get_host() -> RequestHead {
    RequestHead { method: s_get(), target: s_slash(), fields: seq![Field { name: s_host(), value: seq![b'a'] }] }
}

/// "GET / HTTP/1.1\r\nHost: a\r\n\r\n"
pub open spec fn b_get_host() -> Seq<u8> {
    seq![
        b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1', 13u8, 10u8,
        b'H', b'o', b's', b't', b':', b' ', b'a', 13u8, 10u8,
        13u8, 10u8,
    ]
}

/// Basic shape of every head: it starts with a tchar and ends with CR LF.
pub proof fn lemma_head_shape(b: Seq<u8>, m: RequestHead)
    requires
        wire_request_head(b, m),
    ensures
        b.len() >= 16,
        is_tchar(b[0]),
        b[b.len() - 2] == CR,
        b[b.len() - 1] == LF,
{
    let (rl, fl) = choose|rl: Seq<u8>, fl: Seq<u8>|
        b == rl + crlf() + fl + crlf() && #[trigger] wire_request_line(rl, m)
            && #[trigger] wire_field_lines(fl, m.fields);
    assert(rl[0] == m.method[0]);
    assert(b[0] == rl[0]);
}

// ---------------------------------------------------------------- positive examples

/// P1: "GET / HTTP/1.1\r\n\r\n" is a head with no fields.
pub proof fn pos_no_fields()
    ensures
        wire_request_head(
            s_request_line() + crlf() + crlf(),
            RequestHead { method: s_get(), target: s_slash(), fields: Seq::empty() },
        ),
{
    let m = RequestHead { method: s_get(), target: s_slash(), fields: Seq::<Field>::empty() };
    let b = s_request_line() + crlf() + crlf();
    assert(s_request_line() =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(wire_request_line(s_request_line(), m));
    assert(wire_field_lines(Seq::<u8>::empty(), m.fields));
    assert(b =~= s_request_line() + crlf() + Seq::<u8>::empty() + crlf());
}

/// P2: "Host: a" spells the field (Host, a); so do "Host:a" and "Host: \t a \t".
pub proof fn pos_field_line_ows_variants()
    ensures
        wire_field_line(seq![b'H', b'o', b's', b't', b':', b' ', b'a'], Field { name: s_host(), value: seq![b'a'] }),
        wire_field_line(seq![b'H', b'o', b's', b't', b':', b'a'], Field { name: s_host(), value: seq![b'a'] }),
        wire_field_line(
            seq![b'H', b'o', b's', b't', b':', b' ', 9u8, b' ', b'a', b' ', 9u8],
            Field { name: s_host(), value: seq![b'a'] },
        ),
{
    let f = Field { name: s_host(), value: seq![b'a'] };
    let e = Seq::<u8>::empty();
    let o1 = seq![SP];
    let o3 = seq![SP, HTAB, SP];
    let o4 = seq![SP, HTAB];
    assert(is_ows(e) && is_ows(o1) && is_ows(o3) && is_ows(o4));
    assert(seq![b'H', b'o', b's', b't', b':', b' ', b'a'] =~= f.name + seq![COLON] + o1 + f.value + e);
    assert(seq![b'H', b'o', b's', b't', b':', b'a'] =~= f.name + seq![COLON] + e + f.value + e);
    assert(seq![b'H', b'o', b's', b't', b':', b' ', 9u8, b' ', b'a', b' ', 9u8] =~= f.name + seq![COLON] + o3
        + f.value + o4);
}

/// P3: an empty field value is allowed ("Host:"), and so is obs-text and inner
/// whitespace in a value ("Host: a \xFF").
pub proof fn pos_field_line_empty_and_obs_text()
    ensures
        wire_field_line(seq![b'H', b'o', b's', b't', b':'], Field { name: s_host(), value: Seq::empty() }),
        wire_field_line(
            seq![b'H', b'o', b's', b't', b':', b' ', b'a', b' ', 0xFFu8],
            Field { name: s_host(), value: seq![b'a', b' ', 0xFFu8] },
        ),
{
    let e = Seq::<u8>::empty();
    let o1 = seq![SP];
    let f0 = Field { name: s_host(), value: Seq::<u8>::empty() };
    let f1 = Field { name: s_host(), value: seq![b'a', b' ', 0xFFu8] };
    assert(is_ows(e) && is_ows(o1));
    assert(seq![b'H', b'o', b's', b't', b':'] =~= f0.name + seq![COLON] + e + f0.value + e);
    assert(seq![b'H', b'o', b's', b't', b':', b' ', b'a', b' ', 0xFFu8] =~= f1.name + seq![COLON] + o1
        + f1.value + e);
}

/// P4: "GET / HTTP/1.1\r\nHost: a\r\n\r\n" is a head spelling { GET, /, [Host: a] }.
pub proof fn pos_get_host()
    ensures
        wire_request_head(b_get_host(), m_get_host()),
{
    let m = m_get_host();
    let line = seq![b'H', b'o', b's', b't', b':', b' ', b'a'];
    let fl = line + crlf();
    pos_field_line_ows_variants();
    assert(s_request_line() =~= m.method + seq![SP] + m.target + seq![SP] + http_version_1_1());
    assert(wire_request_line(s_request_line(), m));
    assert(m.fields.drop_first() =~= Seq::<Field>::empty());
    assert(wire_field_lines(Seq::<u8>::empty(), m.fields.drop_first()));
    assert(fl =~= line + crlf() + Seq::<u8>::empty());
    assert(wire_field_line(line, m.fields[0]));
    let rest = Seq::<u8>::empty();
    assert(fl == line + crlf() + rest && wire_field_line(line, m.fields[0]) && wire_field_lines(
        rest,
        m.fields.drop_first(),
    ));
    assert(wire_field_lines(fl, m.fields));
    assert(b_get_host() =~= s_request_line() + crlf() + fl + crlf());
}

/// P5: the canonical spelling of { GET, /, [Host: a] } is exactly
/// "GET / HTTP/1.1\r\nHost: a\r\n\r\n", and that head is well-formed.
pub proof fn pos_serialize()
    ensures
        valid_request_head(m_get_host()),
        serialize_request_head(m_get_host()) == b_get_host(),
{
    let m = m_get_host();
    assert(m.fields.drop_first() =~= Seq::<Field>::empty());
    assert(serialize_fields(m.fields.drop_first()) =~= Seq::<u8>::empty());
    assert(serialize_fields(m.fields) =~= serialize_field(m.fields[0]));
    assert(serialize_request_head(m) =~= b_get_host());
}

/// P6 (contract, Complete): on the buffer "GET / HTTP/1.1\r\nHost: a\r\n\r\nXY" the
/// outcome Complete { head, consumed: 27 } satisfies the contract; the trailing "XY"
/// is not consumed.
pub proof fn pos_contract_complete()
    ensures
        parse_request_head_contract(
            b_get_host() + seq![b'X', b'Y'],
            Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
            ParseOutcome::Complete { head: m_get_host(), consumed: 27 },
        ),
{
    pos_get_host();
    let buf = b_get_host() + seq![b'X', b'Y'];
    assert(buf.subrange(0, 27) =~= b_get_host());
}

// ---------------------------------------------------------------- negative examples

/// N1 (A09, RFC 9112 §5.1): whitespace between field name and colon. "Host : a" is not
/// a field line, for any field.
pub proof fn neg_space_before_colon()
    ensures
        forall|f: Field| !wire_field_line(seq![b'H', b'o', b's', b't', b' ', b':', b' ', b'a'], f),
{
    let line = seq![b'H', b'o', b's', b't', b' ', b':', b' ', b'a'];
    assert forall|f: Field| !wire_field_line(line, f) by {
        if wire_field_line(line, f) {
            let (o1, o2) = choose|o1: Seq<u8>, o2: Seq<u8>|
                #[trigger] is_ows(o1) && #[trigger] is_ows(o2) && line == f.name + seq![COLON] + o1 + f.value + o2;
            let n = f.name.len() as int;
            assert(line[n] == COLON);
            assert(n == 5);
            assert(line[4] == f.name[4]);
            assert(false);
        }
    }
}

/// N2 (A10, RFC 9112 §5.2): an obs-fold continuation line starts with SP or HTAB. Such a
/// line (" b" or "\tb") is not a field line, for any field; nor is an empty line.
/// (RFC 9112 §2.2 whitespace between start-line and first field is the same shape.)
pub proof fn neg_obs_fold_continuation_line()
    ensures
        forall|f: Field| !wire_field_line(seq![b' ', b'b'], f),
        forall|f: Field| !wire_field_line(seq![9u8, b'b'], f),
        forall|f: Field| !wire_field_line(Seq::empty(), f),
{
    assert forall|f: Field, line: Seq<u8>|
        line.len() == 0 || is_ows_byte(line[0]) implies !#[trigger] wire_field_line(line, f) by {
        if wire_field_line(line, f) {
            let (o1, o2) = choose|o1: Seq<u8>, o2: Seq<u8>|
                #[trigger] is_ows(o1) && #[trigger] is_ows(o2) && line == f.name + seq![COLON] + o1 + f.value + o2;
            assert(line[0] == f.name[0]);
            assert(false);
        }
    }
    assert(seq![b' ', b'b'][0] == SP);
    assert(seq![9u8, b'b'][0] == HTAB);
}

/// N3 (A11, RFC 9112 §2.2): bare LF as line terminator. "GET / HTTP/1.1\n\n" is not a
/// head, for any abstract message.
pub proof fn neg_bare_lf_terminators()
    ensures
        forall|m: RequestHead| !wire_request_head(s_request_line() + seq![LF, LF], m),
{
    let b = s_request_line() + seq![LF, LF];
    assert forall|m: RequestHead| !wire_request_head(b, m) by {
        if wire_request_head(b, m) {
            lemma_head_shape(b, m);
            assert(b[b.len() - 2] == LF);
            assert(false);
        }
    }
}

/// N4 (A11 + A12, RFC 9110 §5.5): CR, LF, NUL, another control octet (0x0B, VT) and DEL
/// cannot occur in a field value; SP cannot start one.
pub proof fn neg_bad_bytes_in_field_value()
    ensures
        !is_field_value(seq![b'a', 13u8, b'b']),
        !is_field_value(seq![b'a', 10u8, b'b']),
        !is_field_value(seq![b'a', 0u8, b'b']),
        !is_field_value(seq![b'a', 0x0Bu8, b'b']),
        !is_field_value(seq![b'a', 0x7Fu8, b'b']),
        !is_field_value(seq![b' ', b'b']),
{
    assert(seq![b'a', 13u8, b'b'][1] == 13u8);
    assert(seq![b'a', 10u8, b'b'][1] == 10u8);
    assert(seq![b'a', 0u8, b'b'][1] == 0u8);
    assert(seq![b'a', 0x0Bu8, b'b'][1] == 0x0Bu8);
    assert(seq![b'a', 0x7Fu8, b'b'][1] == 0x7Fu8);
    assert(seq![b' ', b'b'][0] == b' ');
}

/// N5 (A12): NUL, DEL, SP and ":" are not allowed in a method or field name; NUL, SP and
/// DEL are not allowed in a request-target; an empty method / name / target is not allowed.
pub proof fn neg_bad_bytes_in_token_and_target()
    ensures
        !is_token(seq![b'G', 0u8]),
        !is_token(seq![b'G', 0x7Fu8]),
        !is_token(seq![b'G', b' ']),
        !is_token(seq![b'G', b':']),
        !is_token(Seq::empty()),
        !is_request_target(seq![b'/', 0u8]),
        !is_request_target(seq![b'/', b' ']),
        !is_request_target(seq![b'/', 0x7Fu8]),
        !is_request_target(Seq::empty()),
{
    assert(seq![b'G', 0u8][1] == 0u8);
    assert(seq![b'G', 0x7Fu8][1] == 0x7Fu8);
    assert(seq![b'G', b' '][1] == b' ');
    assert(seq![b'G', b':'][1] == b':');
    assert(seq![b'/', 0u8][1] == 0u8);
    assert(seq![b'/', b' '][1] == b' ');
    assert(seq![b'/', 0x7Fu8][1] == 0x7Fu8);
}

/// N6 (RFC 9112 §3): two SP between method and target. "GET  / HTTP/1.1" is not a
/// request-line, for any abstract message.
pub proof fn neg_double_space_in_request_line()
    ensures
        forall|m: RequestHead|
            !wire_request_line(
                seq![b'G', b'E', b'T', b' ', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'],
                m,
            ),
{
    let line = seq![b'G', b'E', b'T', b' ', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'1'];
    assert forall|m: RequestHead| !wire_request_line(line, m) by {
        if wire_request_line(line, m) {
            let n = m.method.len() as int;
            assert(line[n] == SP);
            if n < 3 {
                assert(line[n] != SP);
            } else if n > 3 {
                assert(line[3] == m.method[3]);
            } else {
                assert(line[4] == m.target[0]);
            }
            assert(false);
        }
    }
}

/// N7 (RFC 9112 §2.3, D-007): "GET / HTTP/1.0" is not a request-line.
pub proof fn neg_http_1_0()
    ensures
        forall|m: RequestHead|
            !wire_request_line(
                seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'0'],
                m,
            ),
{
    let line = seq![b'G', b'E', b'T', b' ', b'/', b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.', b'0'];
    assert forall|m: RequestHead| !wire_request_line(line, m) by {
        if wire_request_line(line, m) {
            let k = (m.method.len() + 1 + m.target.len() + 1) as int;
            assert(line[k + 7] == http_version_1_1()[7]);
            assert(false);
        }
    }
}

/// N8 (RFC 9112 §2.2): an empty line before the request-line. No octet string starting
/// with CR is a head; in the streaming contract such a buffer is rejected at once.
pub proof fn neg_leading_empty_line(rest: Seq<u8>, limits: Limits)
    ensures
        forall|m: RequestHead| !wire_request_head(crlf() + rest, m),
        parse_request_head_contract(crlf() + rest, limits, ParseOutcome::Reject),
{
    let buf = crlf() + rest;
    assert forall|b: Seq<u8>, m: RequestHead| b.len() > 0 && b[0] == CR implies !wire_request_head(b, m) by {
        if wire_request_head(b, m) {
            lemma_head_shape(b, m);
        }
    }
    assert(buf[0] == CR);
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(buf + ext, limits) by {
        if has_accepted_prefix(buf + ext, limits) {
            let (n, m) = choose|n: int, m: RequestHead|
                0 <= n <= (buf + ext).len() && #[trigger] accepts((buf + ext).subrange(0, n), m, limits);
            let p = (buf + ext).subrange(0, n);
            lemma_head_shape(p, m);
            assert(p[0] == CR);
        }
    }
}

/// N9 (A15): limits are part of acceptance. The valid 27-octet head of P4 is not
/// accepted when the head limit is 26, when the field limit is 0, or when the line
/// limit is 13 (its request-line is 14 octets).
pub proof fn neg_over_limits()
    ensures
        !accepts(b_get_host(), m_get_host(), Limits { max_head_len: 26, max_fields: 10, max_line_len: 50 }),
        !accepts(b_get_host(), m_get_host(), Limits { max_head_len: 100, max_fields: 0, max_line_len: 50 }),
        !accepts(b_get_host(), m_get_host(), Limits { max_head_len: 100, max_fields: 10, max_line_len: 13 }),
{
    assert(b_get_host().subrange(0, 14) =~= s_request_line());
    assert(no_cr_lf(b_get_host().subrange(0, 14)));
}

/// P7 (contract, Incomplete): on the buffer "GET" the outcome is Incomplete: no prefix
/// is a head yet, and the buffer is below the head limit.
pub proof fn pos_contract_incomplete()
    ensures
        parse_request_head_contract(
            s_get(),
            Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
            ParseOutcome::Incomplete,
        ),
{
    let limits = Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 };
    let buf = s_get();
    if has_accepted_prefix(buf, limits) {
        let (n, m) = choose|n: int, m: RequestHead|
            0 <= n <= buf.len() && #[trigger] accepts(buf.subrange(0, n), m, limits);
        lemma_head_shape(buf.subrange(0, n), m);
        assert(false);
    }
}

} // verus!
