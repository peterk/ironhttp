//! Verified concrete examples for M2: evidence that the spec is neither vacuous (it accepts
//! ordinary bodies) nor lax (it refuses the M2 attack shapes). Not part of the spec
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
#[allow(unused_imports)]
use super::sanity::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::body_contract::*;
#[allow(unused_imports)]
use super::theorems_m2::*;

verus! {

// ---------------------------------------------------------------- helpers

/// Roomy limits used by the examples.
pub open spec fn lim() -> BodyLimits {
    BodyLimits { max_content_length: 1000, max_trailer_len: 100, max_trailer_fields: 10 }
}

/// The largest limits there are.
pub open spec fn lim_max() -> BodyLimits {
    BodyLimits { max_content_length: u64::MAX, max_trailer_len: usize::MAX, max_trailer_fields: usize::MAX }
}

/// "Content-Length" (the usual spelling)
pub open spec fn s_cl() -> Seq<u8> {
    seq![b'C', b'o', b'n', b't', b'e', b'n', b't', b'-', b'L', b'e', b'n', b'g', b't', b'h']
}

/// "Transfer-Encoding" (the usual spelling)
pub open spec fn s_te() -> Seq<u8> {
    seq![b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// "hello"
pub open spec fn s_hello() -> Seq<u8> {
    seq![b'h', b'e', b'l', b'l', b'o']
}

/// A head { POST, /, fields }
pub open spec fn m_post(fields: Seq<Field>) -> RequestHead {
    RequestHead { method: seq![b'P', b'O', b'S', b'T'], target: s_slash(), fields: fields }
}

/// The usual spellings are recognised; the two names are not confused with each other
/// or with "Host".
pub proof fn lemma_names()
    ensures
        eq_ignore_case(s_cl(), name_content_length()),
        eq_ignore_case(s_te(), name_transfer_encoding()),
        !eq_ignore_case(s_cl(), name_transfer_encoding()),
        !eq_ignore_case(s_te(), name_content_length()),
        !eq_ignore_case(s_host(), name_content_length()),
        !eq_ignore_case(s_host(), name_transfer_encoding()),
        forall|f: Field| f.name == s_cl() ==> !#[trigger] is_framing_lookalike(f),
        forall|f: Field| f.name == s_te() ==> !#[trigger] is_framing_lookalike(f),
        forall|f: Field| f.name == s_host() ==> !#[trigger] is_framing_lookalike(f),
        forall|f: Field| f.name == name_transfer_encoding() ==> !#[trigger] is_framing_lookalike(f),
{
}

/// The framing of a head with one field line, and of a head with two.
pub proof fn lemma_field_values_small(f: Field, g: Field, name: Seq<u8>)
    ensures
        field_values(seq![f], name) == if eq_ignore_case(f.name, name) {
            seq![f.value]
        } else {
            Seq::<Seq<u8>>::empty()
        },
        field_values(seq![f, g], name) == (if eq_ignore_case(f.name, name) {
            seq![f.value]
        } else {
            Seq::<Seq<u8>>::empty()
        }) + (if eq_ignore_case(g.name, name) {
            seq![g.value]
        } else {
            Seq::<Seq<u8>>::empty()
        }),
{
    reveal_with_fuel(field_values, 3);
    assert(seq![f].drop_first() =~= Seq::<Field>::empty());
    assert(seq![f, g].drop_first() =~= seq![g]);
    assert(field_values(seq![f], name) =~= if eq_ignore_case(f.name, name) {
        seq![f.value]
    } else {
        Seq::<Seq<u8>>::empty()
    });
    assert(field_values(seq![f, g], name) =~= (if eq_ignore_case(f.name, name) {
        seq![f.value]
    } else {
        Seq::<Seq<u8>>::empty()
    }) + (if eq_ignore_case(g.name, name) {
        seq![g.value]
    } else {
        Seq::<Seq<u8>>::empty()
    }));
}

/// Appending one digit: the value is 16 times the old value plus the digit.
pub proof fn lemma_hex_push(s: Seq<u8>, x: u8)
    ensures
        hex_value(s.push(x)) == 16 * hex_value(s) + hexdig_value(x),
{
    assert(s.push(x).drop_last() =~= s);
}

/// One chunk followed by more chunks.
pub proof fn lemma_chunk_cons(size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>, chunks: Seq<Seq<u8>>)
    requires
        is_chunk_size(size),
        hex_value(size) == data.len(),
        wire_chunks(rest, chunks),
    ensures
        wire_chunks(size + crlf() + data + crlf() + rest, seq![data] + chunks),
        concat(seq![data] + chunks) == data + concat(chunks),
{
    let cs = seq![data] + chunks;
    assert(cs.drop_first() =~= chunks);
    assert(cs[0] == data);
    let bytes = size + crlf() + cs[0] + crlf() + rest;
    assert(bytes == size + crlf() + cs[0] + crlf() + rest && is_chunk_size(size) && hex_value(size) == cs[0].len()
        && wire_chunks(rest, cs.drop_first()));
}

/// How every chunked body starts: either with "0" and then it is exactly the end
/// "0 CRLF trailer-section CRLF", or with a strict chunk.
pub proof fn lemma_chunked_start(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunked_body(b, d, t, limits),
    ensures
        b.len() >= 5,
        b[0] == 0x30 ==> is_chunked_end(b, t) && d.len() == 0,
        b[0] != 0x30 ==> starts_with_chunk(b, limits.max_content_length as nat),
{
    let (chunks, cb, tb) = choose|chunks: Seq<Seq<u8>>, cb: Seq<u8>, tb: Seq<u8>|
        b == cb + last_chunk() + tb + crlf() && #[trigger] wire_chunks(cb, chunks) && #[trigger] wire_field_lines(
            tb,
            t,
        ) && d == concat(chunks) && d.len() <= limits.max_content_length;
    if chunks.len() == 0 {
        assert(b =~= last_chunk() + tb + crlf());
        assert(b[0] == last_chunk()[0]);
    } else {
        let (size, rest) = choose|size: Seq<u8>, rest: Seq<u8>|
            cb == #[trigger] (size + crlf() + chunks[0] + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                == chunks[0].len() && wire_chunks(rest, chunks.drop_first());
        assert(b[0] == size[0]);
        let rest2 = rest + last_chunk() + tb + crlf();
        assert(b =~= size + crlf() + chunks[0] + crlf() + rest2);
        assert(concat(chunks).len() == chunks[0].len() + concat(chunks.drop_first()).len());
    }
}

/// In a string that starts with a strict chunk, the chunk-size is the run of octets
/// before the first CR.
pub proof fn lemma_size_is(b: Seq<u8>, size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>, k: int)
    requires
        b == size + crlf() + data + crlf() + rest,
        is_chunk_size(size),
        0 <= k < b.len(),
        b[k] == CR,
        forall|j: int| 0 <= j < k ==> #[trigger] b[j] != CR,
    ensures
        size == b.subrange(0, k),
        b.len() >= k + 4 + data.len(),
        data == b.subrange(k + 2, k + 2 + data.len()),
        b[k + 2 + data.len()] == CR,
        b[k + 3 + data.len()] == LF,
{
    let n = size.len() as int;
    assert(b[n] == CR);
    if n > k {
        assert(b[k] == size[k]);
        assert(is_hexdig(size[k]));
    }
    assert(n == k);
    assert(size =~= b.subrange(0, k));
    assert(data =~= b.subrange(k + 2, k + 2 + data.len()));
    assert(b[k + 2 + data.len()] == crlf()[0]);
    assert(b[k + 3 + data.len()] == crlf()[1]);
}

// ---------------------------------------------------------------- positive examples

/// P1: numbers. "3495" is 3495; "1aF" is 0x1af = 431 (either letter case); the canonical
/// spelling of 431 is "1af"; "5" and "1aF" are chunk-sizes.
pub proof fn pos_numbers()
    ensures
        decimal_value(seq![b'3', b'4', b'9', b'5']) == 3495,
        is_content_length_value(seq![b'3', b'4', b'9', b'5']),
        is_content_length_value(seq![b'0']),
        hex_value(seq![b'1', b'a', b'F']) == 431,
        is_chunk_size(seq![b'1', b'a', b'F']),
        hex_digits(431) == seq![b'1', b'a', b'f'],
        hex_digits(5) == seq![b'5'],
{
    let e = Seq::<u8>::empty();
    assert(seq![b'3', b'4', b'9', b'5'].drop_last() =~= seq![b'3', b'4', b'9']);
    assert(seq![b'3', b'4', b'9'].drop_last() =~= seq![b'3', b'4']);
    assert(seq![b'3', b'4'].drop_last() =~= seq![b'3']);
    assert(seq![b'3'].drop_last() =~= e);
    reveal_with_fuel(decimal_value, 6);
    assert(decimal_value(seq![b'3']) == 3);
    assert(decimal_value(seq![b'3', b'4']) == 34);
    assert(decimal_value(seq![b'3', b'4', b'9']) == 349);
    lemma_hex_push(e, b'1');
    lemma_hex_push(e.push(b'1'), b'a');
    lemma_hex_push(e.push(b'1').push(b'a'), b'F');
    assert(e.push(b'1').push(b'a').push(b'F') =~= seq![b'1', b'a', b'F']);
    reveal_with_fuel(hex_digits, 4);
    assert(hex_digits(1) =~= seq![b'1']);
    assert(hex_digits(26) =~= seq![b'1', b'a']);
    assert(hex_digits(431) =~= seq![b'1', b'a', b'f']);
    assert(hex_digits(5) =~= seq![b'5']);
}

/// P2 (no body): the head { GET, /, [Host: a] } has framing NoBody, and its 27 octets
/// are a whole request with empty content. (A17: so is any head without framing fields,
/// whatever the method.)
pub proof fn pos_no_body()
    ensures
        request_framing(m_get_host(), lim()) == Framing::NoBody,
        wire_request(
            b_get_host(),
            Request { head: m_get_host(), body: Seq::empty(), trailers: Seq::empty() },
            Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
            lim(),
        ),
{
    lemma_names();
    let f = Field { name: s_host(), value: seq![b'a'] };
    lemma_field_values_small(f, f, name_content_length());
    lemma_field_values_small(f, f, name_transfer_encoding());
    assert(m_get_host().fields =~= seq![f]);
    pos_get_host();
    let hl = Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 };
    assert(b_get_host().len() == 27);
    assert(within_limits(b_get_host(), m_get_host(), hl));
    assert(accepts(b_get_host(), m_get_host(), hl));
    let e = Seq::<u8>::empty();
    let r = Request { head: m_get_host(), body: e, trailers: Seq::<Field>::empty() };
    assert(request_framing(r.head, lim()) == Framing::NoBody);
    assert(wire_body(request_framing(r.head, lim()), lim(), e, r.body, r.trailers));
    assert(b_get_host() =~= b_get_host() + e);
    assert(b_get_host() == b_get_host() + e && accepts(b_get_host(), r.head, hl) && wire_body(
        request_framing(r.head, lim()),
        lim(),
        e,
        r.body,
        r.trailers,
    ));
}

/// P3 (Content-Length): a head with the one framing field "Content-Length: 5" has framing
/// ContentLength(5), for POST and equally for GET (A17); the body is then exactly five
/// octets, which are the content. "content-length" and "CONTENT-LENGTH" are the same name.
pub proof fn pos_content_length()
    ensures
        request_framing(m_post(seq![Field { name: s_cl(), value: seq![b'5'] }]), lim()) == Framing::ContentLength(5),
        request_framing(
            RequestHead { method: s_get(), target: s_slash(), fields: seq![Field { name: s_cl(), value: seq![b'5'] }] },
            lim(),
        ) == Framing::ContentLength(5),
        wire_body(Framing::ContentLength(5), lim(), s_hello(), s_hello(), Seq::empty()),
        !wire_body(Framing::ContentLength(5), lim(), s_hello() + seq![b'X'], s_hello() + seq![b'X'], Seq::empty()),
        eq_ignore_case(name_content_length(), name_content_length()),
        eq_ignore_case(
            seq![b'C', b'O', b'N', b'T', b'E', b'N', b'T', b'-', b'L', b'E', b'N', b'G', b'T', b'H'],
            name_content_length(),
        ),
{
    lemma_names();
    let f = Field { name: s_cl(), value: seq![b'5'] };
    lemma_field_values_small(f, f, name_content_length());
    lemma_field_values_small(f, f, name_transfer_encoding());
    assert(seq![b'5'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 3);
    assert(decimal_value(seq![b'5']) == 5);
}

/// P4 (chunked): "Transfer-Encoding: chunked" alone gives Chunked, also when spelled
/// "transfer-encoding: CHUNKED" (A03).
pub proof fn pos_chunked_framing()
    ensures
        request_framing(m_post(seq![Field { name: s_te(), value: coding_chunked() }]), lim()) == Framing::Chunked,
        request_framing(
            m_post(
                seq![
                    Field { name: name_transfer_encoding(), value: seq![b'C', b'H', b'U', b'N', b'K', b'E', b'D'] },
                ],
            ),
            lim(),
        ) == Framing::Chunked,
{
    lemma_names();
    let f = Field { name: s_te(), value: coding_chunked() };
    lemma_field_values_small(f, f, name_content_length());
    lemma_field_values_small(f, f, name_transfer_encoding());
    let g = Field { name: name_transfer_encoding(), value: seq![b'C', b'H', b'U', b'N', b'K', b'E', b'D'] };
    lemma_field_values_small(g, g, name_content_length());
    lemma_field_values_small(g, g, name_transfer_encoding());
    assert(eq_ignore_case(g.value, coding_chunked()));
}

/// "5\r\nhello\r\n1\r\n!\r\n"
pub open spec fn b_two_chunks() -> Seq<u8> {
    seq![b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8, b'1', 13u8, 10u8, b'!', 13u8, 10u8]
}

/// The two chunks "hello" and "!".
pub proof fn lemma_two_chunks()
    ensures
        wire_chunks(b_two_chunks(), seq![s_hello(), seq![b'!']]),
        concat(seq![s_hello(), seq![b'!']]) == s_hello() + seq![b'!'],
{
    let e = Seq::<u8>::empty();
    let none = Seq::<Seq<u8>>::empty();
    lemma_hex_push(e, b'5');
    lemma_hex_push(e, b'1');
    assert(e.push(b'5') =~= seq![b'5']);
    assert(e.push(b'1') =~= seq![b'1']);
    assert(wire_chunks(e, none));
    assert(concat(none) =~= e);
    lemma_chunk_cons(seq![b'1'], seq![b'!'], e, none);
    let r = seq![b'1'] + crlf() + seq![b'!'] + crlf() + e;
    lemma_chunk_cons(seq![b'5'], s_hello(), r, seq![seq![b'!']] + none);
    assert(seq![s_hello()] + (seq![seq![b'!']] + none) =~= seq![s_hello(), seq![b'!']]);
    assert(seq![b'5'] + crlf() + s_hello() + crlf() + r =~= b_two_chunks());
    assert(concat(seq![s_hello(), seq![b'!']]) =~= s_hello() + seq![b'!']);
}

/// P5 (chunked, two chunks): "5\r\nhello\r\n1\r\n!\r\n0\r\n\r\n" is a chunked body with
/// content "hello!" and no trailers.
pub proof fn pos_chunked_two_chunks()
    ensures
        wire_chunked_body(
            b_two_chunks() + seq![b'0', 13u8, 10u8, 13u8, 10u8],
            s_hello() + seq![b'!'],
            Seq::empty(),
            lim(),
        ),
{
    lemma_two_chunks();
    let tb = Seq::<u8>::empty();
    let t = Seq::<Field>::empty();
    assert(wire_field_lines(tb, t));
    assert(b_two_chunks() + seq![b'0', 13u8, 10u8, 13u8, 10u8] =~= b_two_chunks() + last_chunk() + tb + crlf());
    assert(wire_chunks(b_two_chunks(), seq![s_hello(), seq![b'!']]) && wire_field_lines(tb, t));
}

/// P6 (chunked, with trailers): "5\r\nhello\r\n1\r\n!\r\n0\r\nHost: a\r\n\r\n" is a
/// chunked body with content "hello!" and the one trailer field (Host, a).
pub proof fn pos_chunked_with_trailers()
    ensures
        wire_chunked_body(
            b_two_chunks() + seq![b'0', 13u8, 10u8, b'H', b'o', b's', b't', b':', b' ', b'a', 13u8, 10u8, 13u8, 10u8],
            s_hello() + seq![b'!'],
            seq![Field { name: s_host(), value: seq![b'a'] }],
            lim(),
        ),
{
    lemma_two_chunks();
    pos_field_line_ows_variants();
    let line = seq![b'H', b'o', b's', b't', b':', b' ', b'a'];
    let t = seq![Field { name: s_host(), value: seq![b'a'] }];
    let e = Seq::<u8>::empty();
    let tb = line + crlf() + e;
    assert(t.drop_first() =~= Seq::<Field>::empty());
    assert(wire_field_lines(e, t.drop_first()));
    assert(tb == line + crlf() + e && wire_field_line(line, t[0]) && wire_field_lines(e, t.drop_first()));
    assert(wire_field_lines(tb, t));
    assert(b_two_chunks() + seq![
        b'0',
        13u8,
        10u8,
        b'H',
        b'o',
        b's',
        b't',
        b':',
        b' ',
        b'a',
        13u8,
        10u8,
        13u8,
        10u8,
    ] =~= b_two_chunks() + last_chunk() + tb + crlf());
    assert(wire_chunks(b_two_chunks(), seq![s_hello(), seq![b'!']]) && wire_field_lines(tb, t));
}

/// P7 (limits are not vacuous): under any well-formed limits the shortest chunked body
/// "0\r\n\r\n" (no content, no trailers) is accepted.
pub proof fn pos_min_chunked_body(limits: BodyLimits)
    requires
        body_limits_wf(limits),
    ensures
        wire_chunked_body(seq![b'0', 13u8, 10u8, 13u8, 10u8], Seq::empty(), Seq::empty(), limits),
{
    let e = Seq::<u8>::empty();
    let none = Seq::<Seq<u8>>::empty();
    let t = Seq::<Field>::empty();
    assert(wire_chunks(e, none));
    assert(wire_field_lines(e, t));
    assert(concat(none) =~= e);
    assert(seq![b'0', 13u8, 10u8, 13u8, 10u8] =~= e + last_chunk() + e + crlf());
    assert(wire_chunks(e, none) && wire_field_lines(e, t));
}

/// P8 (serializer): the canonical chunk for "hello" is "5\r\nhello\r\n"; an empty piece
/// is spelled as nothing; the canonical end without trailers is "0\r\n\r\n".
pub proof fn pos_serialize_chunk()
    ensures
        serialize_chunk(s_hello()) == seq![b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8],
        serialize_chunk(Seq::empty()) == Seq::<u8>::empty(),
        serialize_last_chunk(Seq::empty()) == seq![b'0', 13u8, 10u8, 13u8, 10u8],
{
    pos_numbers();
    assert(serialize_chunk(s_hello()) =~= seq![b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8]);
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(serialize_last_chunk(Seq::<Field>::empty()) =~= seq![b'0', 13u8, 10u8, 13u8, 10u8]);
}

/// P9 (decoder contract, Done): framing ContentLength(5), nothing consumed yet, input
/// "helloXY". The answer "consumed 5, data hello, Done" satisfies the contract; "XY" is
/// not consumed. Consuming 6 or 7 octets and answering Done does not satisfy it.
pub proof fn pos_contract_done()
    ensures
        decode_step_contract(
            Framing::ContentLength(5),
            lim(),
            BodyProgress { consumed: Seq::empty(), data: Seq::empty() },
            s_hello() + seq![b'X', b'Y'],
            StepOutcome { consumed: 5, data: s_hello(), status: StepStatusView::Done { trailers: Seq::empty() } },
        ),
        !decode_step_contract(
            Framing::ContentLength(5),
            lim(),
            BodyProgress { consumed: Seq::empty(), data: Seq::empty() },
            s_hello() + seq![b'X', b'Y'],
            StepOutcome {
                consumed: 6,
                data: s_hello() + seq![b'X'],
                status: StepStatusView::Done { trailers: Seq::empty() },
            },
        ),
{
    let e = Seq::<u8>::empty();
    let input = s_hello() + seq![b'X', b'Y'];
    assert(e + input.subrange(0, 5) =~= s_hello());
    assert(e + s_hello() =~= s_hello());
    assert((e + input.subrange(0, 6)).len() == 6);
}

/// P10 (decoder contract, NeedMore): framing ContentLength(5), nothing consumed yet,
/// input "hel". The answer "consumed 3, data hel, NeedMore" satisfies the contract.
/// Answering Reject does not.
pub proof fn pos_contract_need_more()
    ensures
        decode_step_contract(
            Framing::ContentLength(5),
            lim(),
            BodyProgress { consumed: Seq::empty(), data: Seq::empty() },
            seq![b'h', b'e', b'l'],
            StepOutcome { consumed: 3, data: seq![b'h', b'e', b'l'], status: StepStatusView::NeedMore },
        ),
        !decode_step_contract(
            Framing::ContentLength(5),
            lim(),
            BodyProgress { consumed: Seq::empty(), data: Seq::empty() },
            seq![b'h', b'e', b'l'],
            StepOutcome { consumed: 0, data: Seq::empty(), status: StepStatusView::Reject },
        ),
{
    let e = Seq::<u8>::empty();
    let f = Framing::ContentLength(5);
    let hel = seq![b'h', b'e', b'l'];
    let post = BodyProgress { consumed: e + hel.subrange(0, 3), data: e + hel };
    assert(post.consumed =~= hel);
    assert(post.data =~= hel);
    assert forall|ext: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>| #[trigger]
        wire_body(f, lim(), post.consumed + ext, body, trailers) implies post.data.is_prefix_of(body) by {
        assert(post.data =~= body.subrange(0, 3));
    }
    // "hel" + "lo" is a complete body: so "hel" can still complete, and Reject is wrong.
    let ext = seq![b'l', b'o'];
    let all = hel + ext;
    assert(all.subrange(0, 5) =~= all);
    assert(wire_body(f, lim(), all.subrange(0, 5), all, Seq::<Field>::empty()));
    assert(has_complete_body_prefix(f, lim(), hel + ext));
    assert(post.consumed + ext == hel + ext);
    assert(can_still_complete(f, lim(), post.consumed));
    assert(e + hel + ext =~= hel + ext);
    assert(has_complete_body_prefix(f, lim(), e + hel + ext));
}

// ---------------------------------------------------------------- negative examples: framing

/// N1 (A01, A02): Content-Length together with Transfer-Encoding is Invalid, in either
/// order, even when the two would agree.
pub proof fn neg_cl_and_te()
    ensures
        request_framing(
            m_post(seq![Field { name: s_cl(), value: seq![b'5'] }, Field { name: s_te(), value: coding_chunked() }]),
            lim(),
        ) == Framing::Invalid,
        request_framing(
            m_post(seq![Field { name: s_te(), value: coding_chunked() }, Field { name: s_cl(), value: seq![b'5'] }]),
            lim(),
        ) == Framing::Invalid,
{
    lemma_names();
    let c = Field { name: s_cl(), value: seq![b'5'] };
    let t = Field { name: s_te(), value: coding_chunked() };
    lemma_field_values_small(c, t, name_content_length());
    lemma_field_values_small(c, t, name_transfer_encoding());
    lemma_field_values_small(t, c, name_content_length());
    lemma_field_values_small(t, c, name_transfer_encoding());
}

/// N2 (A06, A03): "Transfer-Encoding: chunked, identity" is Invalid; so are "identity",
/// "xchunked" and the empty value.
pub proof fn neg_te_not_exactly_chunked()
    ensures
        request_framing(
            m_post(
                seq![
                    Field {
                        name: s_te(),
                        value: seq![
                            b'c', b'h', b'u', b'n', b'k', b'e', b'd', b',', b' ',
                            b'i', b'd', b'e', b'n', b't', b'i', b't', b'y',
                        ],
                    },
                ],
            ),
            lim(),
        ) == Framing::Invalid,
        request_framing(
            m_post(seq![Field { name: s_te(), value: seq![b'i', b'd', b'e', b'n', b't', b'i', b't', b'y'] }]),
            lim(),
        ) == Framing::Invalid,
        request_framing(
            m_post(seq![Field { name: s_te(), value: seq![b'x', b'c', b'h', b'u', b'n', b'k', b'e', b'd'] }]),
            lim(),
        ) == Framing::Invalid,
        request_framing(m_post(seq![Field { name: s_te(), value: Seq::empty() }]), lim()) == Framing::Invalid,
{
    lemma_names();
    assert forall|v: Seq<u8>| v.len() != 7 implies #[trigger] request_framing(
        m_post(seq![Field { name: s_te(), value: v }]),
        lim(),
    ) == Framing::Invalid by {
        let f = Field { name: s_te(), value: v };
        lemma_field_values_small(f, f, name_content_length());
        lemma_field_values_small(f, f, name_transfer_encoding());
    }
}

/// N3 (A05, A07): two Transfer-Encoding lines are Invalid even when both say "chunked";
/// two Content-Length lines are Invalid even when both say "5".
pub proof fn neg_duplicates()
    ensures
        request_framing(
            m_post(
                seq![Field { name: s_te(), value: coding_chunked() }, Field { name: s_te(), value: coding_chunked() }],
            ),
            lim(),
        ) == Framing::Invalid,
        request_framing(
            m_post(seq![Field { name: s_cl(), value: seq![b'5'] }, Field { name: s_cl(), value: seq![b'5'] }]),
            lim(),
        ) == Framing::Invalid,
{
    lemma_names();
    let c = Field { name: s_cl(), value: seq![b'5'] };
    let t = Field { name: s_te(), value: coding_chunked() };
    lemma_field_values_small(c, c, name_content_length());
    lemma_field_values_small(c, c, name_transfer_encoding());
    lemma_field_values_small(t, t, name_content_length());
    lemma_field_values_small(t, t, name_transfer_encoding());
    assert((seq![c.value] + seq![c.value]).len() == 2);
    assert((seq![t.value] + seq![t.value]).len() == 2);
}

/// N4 (A08, A07): "+5", "-5", "05", "5 5", "5, 5", "0x5" and the empty string are not
/// Content-Length values; a head whose only framing field has such a value is Invalid.
pub proof fn neg_cl_malformed()
    ensures
        !is_content_length_value(seq![b'+', b'5']),
        !is_content_length_value(seq![b'-', b'5']),
        !is_content_length_value(seq![b'0', b'5']),
        !is_content_length_value(seq![b'5', b' ', b'5']),
        !is_content_length_value(seq![b'5', b',', b' ', b'5']),
        !is_content_length_value(seq![b'0', b'x', b'5']),
        !is_content_length_value(Seq::empty()),
        forall|v: Seq<u8>|
            !is_content_length_value(v) ==> #[trigger] request_framing(
                m_post(seq![Field { name: s_cl(), value: v }]),
                lim(),
            ) == Framing::Invalid,
{
    assert(seq![b'+', b'5'][0] == b'+');
    assert(seq![b'-', b'5'][0] == b'-');
    assert(seq![b'0', b'5'][0] == b'0');
    assert(seq![b'5', b' ', b'5'][1] == b' ');
    assert(seq![b'5', b',', b' ', b'5'][1] == b',');
    assert(seq![b'0', b'x', b'5'][1] == b'x');
    lemma_names();
    assert forall|v: Seq<u8>| !is_content_length_value(v) implies #[trigger] request_framing(
        m_post(seq![Field { name: s_cl(), value: v }]),
        lim(),
    ) == Framing::Invalid by {
        let f = Field { name: s_cl(), value: v };
        lemma_field_values_small(f, f, name_content_length());
        lemma_field_values_small(f, f, name_transfer_encoding());
    }
}

/// N5 (A08): a Content-Length above the limit is Invalid: "10" when the limit is 9.
pub proof fn neg_cl_over_limit()
    ensures
        request_framing(
            m_post(seq![Field { name: s_cl(), value: seq![b'1', b'0'] }]),
            BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 },
        ) == Framing::Invalid,
{
    lemma_names();
    let f = Field { name: s_cl(), value: seq![b'1', b'0'] };
    lemma_field_values_small(f, f, name_content_length());
    lemma_field_values_small(f, f, name_transfer_encoding());
    assert(seq![b'1', b'0'].drop_last() =~= seq![b'1']);
    assert(seq![b'1'].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(decimal_value, 4);
    assert(decimal_value(seq![b'1', b'0']) == 10);
}

// ---------------------------------------------------------------- negative examples: chunked

/// N6 (A14): a chunk extension. "5;x\r\nhello\r\n0\r\n\r\n" is not a chunked body, for
/// any content, trailers and limits.
pub proof fn neg_chunk_extension()
    ensures
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![
                    b'5', b';', b'x', 13u8, 10u8,
                    b'h', b'e', b'l', b'l', b'o', 13u8, 10u8,
                    b'0', 13u8, 10u8, 13u8, 10u8,
                ],
                d,
                t,
                limits,
            ),
{
    let b = seq![
        b'5', b';', b'x', 13u8, 10u8,
        b'h', b'e', b'l', b'l', b'o', 13u8, 10u8,
        b'0', 13u8, 10u8, 13u8, 10u8,
    ];
    assert forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| !wire_chunked_body(b, d, t, limits) by {
        if wire_chunked_body(b, d, t, limits) {
            lemma_chunked_start(b, d, t, limits);
            assert(b[0] == b'5');
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len();
            assert(b[3] == CR);
            assert(b[0] != CR && b[1] != CR && b[2] != CR);
            lemma_size_is(b, size, data, rest, 3);
            assert(size[1] == b[1]);
            assert(!is_hexdig(b';'));
            assert(false);
        }
    }
}

/// N7 (A11): bare LF in chunk framing. Neither "5\nhello\r\n0\r\n\r\n" (LF after the
/// size) nor "5\r\nhello\n0\r\n\r\n" (LF after the data) is a chunked body.
pub proof fn neg_chunk_bare_lf()
    ensures
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![b'5', 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8, b'0', 13u8, 10u8, 13u8, 10u8],
                d,
                t,
                limits,
            ),
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 10u8, b'0', 13u8, 10u8, 13u8, 10u8],
                d,
                t,
                limits,
            ),
{
    let b1 = seq![b'5', 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8, b'0', 13u8, 10u8, 13u8, 10u8];
    let b2 = seq![b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 10u8, b'0', 13u8, 10u8, 13u8, 10u8];
    assert forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| !wire_chunked_body(b1, d, t, limits) by {
        if wire_chunked_body(b1, d, t, limits) {
            lemma_chunked_start(b1, d, t, limits);
            assert(b1[0] == b'5');
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b1 == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len();
            assert(b1[7] == CR);
            assert(forall|j: int| 0 <= j < 7 ==> #[trigger] b1[j] != CR);
            lemma_size_is(b1, size, data, rest, 7);
            assert(size[1] == b1[1]);
            assert(!is_hexdig(10u8));
            assert(false);
        }
    }
    assert forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| !wire_chunked_body(b2, d, t, limits) by {
        if wire_chunked_body(b2, d, t, limits) {
            lemma_chunked_start(b2, d, t, limits);
            assert(b2[0] == b'5');
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b2 == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len();
            assert(b2[1] == CR);
            assert(b2[0] != CR);
            lemma_size_is(b2, size, data, rest, 1);
            assert(size =~= seq![b'5']);
            lemma_hex_push(Seq::<u8>::empty(), b'5');
            assert(Seq::<u8>::empty().push(b'5') =~= seq![b'5']);
            assert(data.len() == 5);
            assert(b2[8] == CR);
            assert(false);
        }
    }
}

/// N8 (A13): a chunk-size that does not fit in 64 bits. "10000000000000000\r\n"
/// (2^64, seventeen hex digits) followed by anything is not the start of a chunked body,
/// whatever the limits. Nor is a size above the configured limit: "a\r\n" (ten) when the
/// limit is 9.
pub proof fn neg_chunk_size_too_large(tail: Seq<u8>)
    ensures
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![
                    b'1', b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0',
                    b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0', 13u8, 10u8,
                ] + tail,
                d,
                t,
                limits,
            ),
        forall|d: Seq<u8>, t: Seq<Field>|
            !wire_chunked_body(
                seq![b'a', 13u8, 10u8] + tail,
                d,
                t,
                BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 },
            ),
{
    let s17 = seq![
        b'1', b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0',
        b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0',
    ];
    let h = seq![
        b'1', b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0',
        b'0', b'0', b'0', b'0', b'0', b'0', b'0', b'0', 13u8, 10u8,
    ];
    let b = h + tail;
    let e = Seq::<u8>::empty();
    // the value of the seventeen digits
    let p1 = e.push(b'1');
    lemma_hex_push(e, b'1');
    let p5 = p1.push(b'0').push(b'0').push(b'0').push(b'0');
    lemma_hex_push(p1, b'0');
    lemma_hex_push(p1.push(b'0'), b'0');
    lemma_hex_push(p1.push(b'0').push(b'0'), b'0');
    lemma_hex_push(p1.push(b'0').push(b'0').push(b'0'), b'0');
    assert(hex_value(p5) == 0x1_0000);
    let p9 = p5.push(b'0').push(b'0').push(b'0').push(b'0');
    lemma_hex_push(p5, b'0');
    lemma_hex_push(p5.push(b'0'), b'0');
    lemma_hex_push(p5.push(b'0').push(b'0'), b'0');
    lemma_hex_push(p5.push(b'0').push(b'0').push(b'0'), b'0');
    assert(hex_value(p9) == 0x1_0000_0000);
    let p13 = p9.push(b'0').push(b'0').push(b'0').push(b'0');
    lemma_hex_push(p9, b'0');
    lemma_hex_push(p9.push(b'0'), b'0');
    lemma_hex_push(p9.push(b'0').push(b'0'), b'0');
    lemma_hex_push(p9.push(b'0').push(b'0').push(b'0'), b'0');
    assert(hex_value(p13) == 0x1_0000_0000_0000);
    let p17 = p13.push(b'0').push(b'0').push(b'0').push(b'0');
    lemma_hex_push(p13, b'0');
    lemma_hex_push(p13.push(b'0'), b'0');
    lemma_hex_push(p13.push(b'0').push(b'0'), b'0');
    lemma_hex_push(p13.push(b'0').push(b'0').push(b'0'), b'0');
    assert(hex_value(p17) == 0x1_0000_0000_0000_0000);
    assert(p17 =~= s17);
    assert forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| !wire_chunked_body(b, d, t, limits) by {
        if wire_chunked_body(b, d, t, limits) {
            lemma_chunked_start(b, d, t, limits);
            assert(b[0] == h[0]);
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len() && data.len() <= limits.max_content_length as nat;
            assert(b[17] == h[17]);
            assert forall|j: int| 0 <= j < 17 implies #[trigger] b[j] != CR by {
                assert(b[j] == h[j]);
            }
            lemma_size_is(b, size, data, rest, 17);
            assert(b.subrange(0, 17) =~= s17);
            assert(false);
        }
    }
    let small = BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 };
    let b2 = seq![b'a', 13u8, 10u8] + tail;
    lemma_hex_push(e, b'a');
    assert forall|d: Seq<u8>, t: Seq<Field>| !wire_chunked_body(b2, d, t, small) by {
        if wire_chunked_body(b2, d, t, small) {
            lemma_chunked_start(b2, d, t, small);
            assert(b2[0] == b'a');
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b2 == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len() && data.len() <= small.max_content_length as nat;
            assert(b2[1] == CR);
            assert(b2[0] != CR);
            lemma_size_is(b2, size, data, rest, 1);
            assert(size =~= e.push(b'a'));
            assert(false);
        }
    }
}

/// N9 (A13, D-030): leading zeros. "05\r\nhello\r\n0\r\n\r\n" is not a chunked body, and
/// neither is "00\r\n\r\n" (a last-chunk spelled with two zeros).
pub proof fn neg_chunk_size_leading_zero()
    ensures
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![b'0', b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8, b'0', 13u8, 10u8, 13u8, 10u8],
                d,
                t,
                limits,
            ),
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(seq![b'0', b'0', 13u8, 10u8, 13u8, 10u8], d, t, limits),
{
    assert forall|b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
        b.len() >= 2 && b[0] == 0x30 && b[1] != CR implies !#[trigger] wire_chunked_body(b, d, t, limits) by {
        if wire_chunked_body(b, d, t, limits) {
            lemma_chunked_start(b, d, t, limits);
            let tb = choose|tb: Seq<u8>| b == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, t);
            assert(b[1] == last_chunk()[1]);
            assert(false);
        }
    }
    assert(seq![b'0', b'5', 13u8, 10u8, b'h', b'e', b'l', b'l', b'o', 13u8, 10u8, b'0', 13u8, 10u8, 13u8, 10u8][1]
        == b'5');
    assert(seq![b'0', b'0', 13u8, 10u8, 13u8, 10u8][1] == b'0');
}

/// A field line starts with its name (tchar octets) directly followed by ":".
pub proof fn lemma_field_line_name(line: Seq<u8>, f: Field)
    requires
        wire_field_line(line, f),
    ensures
        f.name.len() < line.len(),
        line[f.name.len() as int] == COLON,
        forall|i: int| 0 <= i < f.name.len() ==> is_tchar(#[trigger] line[i]),
{
    let (o1, o2) = choose|o1: Seq<u8>, o2: Seq<u8>|
        #[trigger] is_ows(o1) && #[trigger] is_ows(o2) && line == f.name + seq![COLON] + o1 + f.value + o2;
    assert forall|i: int| 0 <= i < f.name.len() implies is_tchar(#[trigger] line[i]) by {
        assert(line[i] == f.name[i]);
    }
}

/// "Host : a\r\n" is not a trailer section (nor a header section), for any fields.
pub proof fn lemma_host_space_colon(tb: Seq<u8>, t: Seq<Field>)
    requires
        tb == seq![b'H', b'o', b's', b't', b' ', b':', b' ', b'a', 13u8, 10u8],
    ensures
        !wire_field_lines(tb, t),
{
    if wire_field_lines(tb, t) {
        if t.len() == 0 {
            assert(false);
        } else {
            let (line, rest) = choose|line: Seq<u8>, rest: Seq<u8>|
                tb == #[trigger] (line + crlf() + rest) && wire_field_line(line, t[0]) && wire_field_lines(
                    rest,
                    t.drop_first(),
                );
            lemma_field_line_name(line, t[0]);
            let n = t[0].name.len() as int;
            assert(tb.len() == line.len() + 2 + rest.len());
            assert(tb[n] == line[n]);
            assert(n == 5);
            assert(tb[4] == line[4]);
            assert(is_tchar(line[4]));
            assert(false);
        }
    }
}

/// In "0 CRLF tb CRLF" the part `tb` is everything between the first three and the last
/// two octets.
pub proof fn lemma_end_parts(b: Seq<u8>, tb: Seq<u8>)
    requires
        b == last_chunk() + tb + crlf(),
    ensures
        b.len() == tb.len() + 5,
        tb == b.subrange(3, b.len() - 2),
{
    assert(tb =~= b.subrange(3, b.len() - 2));
}

/// N10 (A18): a malformed trailer. "0\r\nHost : a\r\n\r\n" (whitespace before the colon in
/// a trailer field) is not a chunked body.
pub proof fn neg_malformed_trailer()
    ensures
        forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits|
            !wire_chunked_body(
                seq![b'0', 13u8, 10u8, b'H', b'o', b's', b't', b' ', b':', b' ', b'a', 13u8, 10u8, 13u8, 10u8],
                d,
                t,
                limits,
            ),
{
    let b = seq![b'0', 13u8, 10u8, b'H', b'o', b's', b't', b' ', b':', b' ', b'a', 13u8, 10u8, 13u8, 10u8];
    assert forall|d: Seq<u8>, t: Seq<Field>, limits: BodyLimits| !wire_chunked_body(b, d, t, limits) by {
        if wire_chunked_body(b, d, t, limits) {
            lemma_chunked_start(b, d, t, limits);
            assert(b[0] == b'0');
            let tb = choose|tb: Seq<u8>| b == last_chunk() + tb + crlf() && #[trigger] wire_field_lines(tb, t);
            lemma_end_parts(b, tb);
            assert(b.subrange(3, 13) =~= seq![b'H', b'o', b's', b't', b' ', b':', b' ', b'a', 13u8, 10u8]);
            lemma_host_space_colon(tb, t);
        }
    }
}

/// N11 (decoder contract, Reject): framing Chunked, nothing consumed yet, input "5;".
/// Reject satisfies the contract: no continuation makes it a chunked body.
pub proof fn neg_contract_reject()
    ensures
        decode_step_contract(
            Framing::Chunked,
            lim(),
            BodyProgress { consumed: Seq::empty(), data: Seq::empty() },
            seq![b'5', b';'],
            StepOutcome { consumed: 0, data: Seq::empty(), status: StepStatusView::Reject },
        ),
{
    let e = Seq::<u8>::empty();
    let input = seq![b'5', b';'];
    assert forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, lim(), e + input + ext) by {
        let s = e + input + ext;
        if has_complete_body_prefix(Framing::Chunked, lim(), s) {
            let (n, d, t) = choose|n: int, d: Seq<u8>, t: Seq<Field>|
                0 <= n <= s.len() && #[trigger] wire_body(Framing::Chunked, lim(), s.subrange(0, n), d, t);
            let b = s.subrange(0, n);
            lemma_chunked_start(b, d, t, lim());
            assert(b[0] == b'5');
            assert(b[1] == b';');
            let (size, data, rest) = choose|size: Seq<u8>, data: Seq<u8>, rest: Seq<u8>|
                b == #[trigger] (size + crlf() + data + crlf() + rest) && is_chunk_size(size) && hex_value(size)
                    == data.len();
            let k = size.len() as int;
            assert(b[k] == CR);
            if k >= 2 {
                assert(size[1] == b[1]);
                assert(!is_hexdig(b';'));
            }
            assert(false);
        }
    }
}

/// "Transfer_Encoding" (underscore instead of hyphen)
pub open spec fn s_te_underscore() -> Seq<u8> {
    seq![b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'_', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g']
}

/// "X-Transfer-Encoding"
pub open spec fn s_x_te() -> Seq<u8> {
    seq![
        b'X', b'-', b'T', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'E', b'n', b'c', b'o', b'd', b'i', b'n', b'g',
    ]
}

/// N12 (A04 sample 14, D-039): look-alike names. "Transfer_Encoding" is not the
/// Transfer-Encoding field but is a look-alike; a head with "Content-Length: 13" and
/// "Transfer_Encoding: chunked" is Invalid, and so is "Transfer_Encoding: chunked" alone.
/// "X-Transfer-Encoding: chunked" is an unrelated field: that head has no body.
pub proof fn neg_framing_lookalike()
    ensures
        !is_te_field(Field { name: s_te_underscore(), value: coding_chunked() }),
        is_framing_lookalike(Field { name: s_te_underscore(), value: coding_chunked() }),
        request_framing(
            m_post(
                seq![
                    Field { name: s_cl(), value: seq![b'1', b'3'] },
                    Field { name: s_te_underscore(), value: coding_chunked() },
                ],
            ),
            lim(),
        ) == Framing::Invalid,
        request_framing(m_post(seq![Field { name: s_te_underscore(), value: coding_chunked() }]), lim())
            == Framing::Invalid,
        !is_framing_lookalike(Field { name: s_x_te(), value: coding_chunked() }),
        request_framing(m_post(seq![Field { name: s_x_te(), value: coding_chunked() }]), lim()) == Framing::NoBody,
{
    let u = Field { name: s_te_underscore(), value: coding_chunked() };
    let c = Field { name: s_cl(), value: seq![b'1', b'3'] };
    let x = Field { name: s_x_te(), value: coding_chunked() };
    assert(ascii_lower(s_te_underscore()[8]) != ascii_lower(name_transfer_encoding()[8]));
    assert(eq_folded(u.name, name_transfer_encoding()));
    assert(is_framing_lookalike(u));
    let two = seq![c, u];
    assert(two[1] == u);
    assert(has_framing_lookalike(two));
    let one = seq![u];
    assert(one[0] == u);
    assert(has_framing_lookalike(one));
    // X-Transfer-Encoding: 19 octets, neither name has that length.
    assert(!is_framing_lookalike(x));
    let xs = seq![x];
    assert(!has_framing_lookalike(xs));
    lemma_field_values_small(x, x, name_content_length());
    lemma_field_values_small(x, x, name_transfer_encoding());
}

/// N13 (A13/A15, D-040): the content limit binds what a decoder may hand out. Chunked,
/// content limit 9, fresh decoder, input "a\r\n0123456789\r\n" (one chunk of ten octets).
/// The step "consumed all 15 octets, data = the ten octets, NeedMore" does NOT satisfy the
/// contract: after "a\r\n" no continuation is a body within the limit.
pub proof fn neg_contract_content_limit()
    ensures
        !decode_step_contract(
            Framing::Chunked,
            BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 },
            progress_start(),
            seq![b'a', 13u8, 10u8, b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', 13u8, 10u8],
            StepOutcome {
                consumed: 15,
                data: seq![b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'],
                status: StepStatusView::NeedMore,
            },
        ),
{
    let small = BodyLimits { max_content_length: 9, max_trailer_len: 100, max_trailer_fields: 10 };
    let input = seq![b'a', 13u8, 10u8, b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', 13u8, 10u8];
    let consumed = Seq::<u8>::empty() + input.subrange(0, 15);
    assert(consumed =~= input);
    assert forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, small, input + ext) by {
        let s = input + ext;
        if has_complete_body_prefix(Framing::Chunked, small, s) {
            let (n, d, t) = choose|n: int, d: Seq<u8>, t: Seq<Field>|
                0 <= n <= s.len() && #[trigger] wire_body(Framing::Chunked, small, s.subrange(0, n), d, t);
            let b = s.subrange(0, n);
            lemma_chunked_start(b, d, t, small);
            let tail = b.subrange(3, n);
            assert(b =~= seq![b'a', 13u8, 10u8] + tail);
            neg_chunk_size_too_large(tail);
            assert(false);
        }
    }
    assert(!can_still_complete(Framing::Chunked, small, consumed));
}

} // verus!
