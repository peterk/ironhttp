//! Adversarial review of M3, part 2: the lenient recipient model (recipient.rs, D-064).
//! - `a17_get_content_closes`, `bodiless_methods_after_d104` (after the D-104 amendment;
//!   formerly `closed_a17_get_body_rejected` / `closed_bodiless_methods_no_body`, before that
//!   `witness_a17_method_blind`): a GET/DELETE with Content-Length content is forwarded with the
//!   same framing and the connection closes after its exchange; HEAD carries no content; no
//!   GET/HEAD/DELETE is forwarded chunked.
//! - positive witnesses that the lenient model really admits the leniencies it claims (bare LF,
//!   leading empty line, duplicated Content-Length with a leading zero, chunk extension).
//! - closure: every line of a forwarded head starts with a tchar, holds no CR/LF, and its name
//!   is directly followed by ":" (no obs-fold, no whitespace before the colon is ever emitted).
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
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::spec::theorems_m3::*;
#[allow(unused_imports)]
use crate::spec::sanity_m3::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::spec::theorems_m4::*;
#[allow(unused_imports)]
use crate::theorems_m3::*;
#[allow(unused_imports)]
use crate::theorems_m4::*;
#[allow(unused_imports)]
use crate::proofs::m3_transform::*;
#[allow(unused_imports)]
use crate::proofs::m3_numbers::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_out::*;

verus! {

// =================================================================== helpers

/// Canonical lines (CR LF after each) are lenient lines.
pub proof fn lemma_canon_lenient(ls: Seq<Seq<u8>>)
    requires
        canon_lines(ls),
    ensures
        lenient_lines(canon(ls), ls),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let l = ls[0];
        let rest = ls.drop_first();
        assert(canon_lines(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() >= 1 && no_cr_lf(rest[i]) by {
                assert(rest[i] == ls[i + 1]);
            }
        }
        lemma_canon_lenient(rest);
        assert(l.len() >= 1 && no_cr_lf(l));
        assert(l[l.len() - 1] != CR);
        assert(lenient_line(l + crlf(), l));
        assert(canon(ls) == (l + crlf()) + canon(rest));
    }
}

/// The empty line CR LF.
pub proof fn lemma_crlf_empty_line()
    ensures
        lenient_line(crlf(), Seq::<u8>::empty()),
{
    assert(crlf() =~= Seq::<u8>::empty() + crlf());
}

/// The canonical spelling of a valid head is a lenient head whose lines are `head_lines(h)`.
pub proof fn lemma_canon_head_lenient(h: RequestHead)
    requires
        valid_request_head(h),
    ensures
        lenient_head(serialize_request_head(h), head_lines(h)),
{
    lemma_head_lines(h);
    let ls = head_lines(h);
    lemma_canon_lenient(ls);
    lemma_crlf_empty_line();
    let pre = Seq::<u8>::empty();
    let empties = Seq::<Seq<u8>>::empty();
    assert(lenient_lines(pre, empties));
    assert(serialize_request_head(h) == pre + canon(ls) + crlf()) by {
        assert(pre + canon(ls) =~= canon(ls));
    }
    assert(ls.len() >= 1);
}

// =================================================================== 1. A17, method-blind recipients

/// A17 after D-104 (user-approved 2026-11-20; was `closed_a17_get_body_rejected`, before that
/// `witness_a17_method_blind`). A GET with "Content-Length: 5" is now ACCEPTED and forwarded with
/// the same Content-Length framing; the request is `content_on_get_delete`, so whatever the
/// upstream answers, the exchange closes (`closes_after`, hence `exchange_closes` once the
/// answer is complete and the step contract (iii) closes both connections). A method-blind
/// recipient may still read the content as a further request (the weakened guarantee of
/// D-104); no further request of the proxy follows it on that connection.
pub proof fn a17_get_content_closes(resp: ResponseHead, c: ConnConfigView)
    requires
        c.proxy == cfg(),
    ensures
        transform_request_head(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), cfg()) is Some,
        request_framing(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), cfg().body_limits) == Framing::ContentLength(5),
        content_on_get_delete(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), cfg().body_limits),
        closes_after(get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]), resp, c),
{
    pos_get_with_content();
    let head = get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]);
    assert(request_framing(head, cfg().body_limits) matches Framing::ContentLength(n) && n > 0);
    let h2 = transform_request_head(head, cfg())->Some_0;
    prove_thm_bodiless_methods();
    assert(is_bodiless_method(head.method)) by {
        lemma_eq_ic_refl(m_get());
    }
    assert(request_framing(h2, cfg().body_limits) == request_framing(head, cfg().body_limits));
    assert(request_framing(h2, cfg().body_limits) == Framing::ContentLength(5)) by {
        assert(h2.fields == seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()]);
        lemma_get5_framing(head);
    }
}

/// The received framing of the GET of `a17_get_content_closes` (equal to the forwarded one).
proof fn lemma_get5_framing(head: RequestHead)
    requires
        head == get_with(seq![f_host(s_a()), f_cl(seq![b'5'])]),
        transform_request_head(head, cfg()) == Some(
            RequestHead {
                method: s_get(),
                target: s_slash(),
                fields: seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()],
            },
        ),
        content_on_get_delete(head, cfg().body_limits),
    ensures
        request_framing(head, cfg().body_limits) == Framing::ContentLength(5),
{
    let h2 = transform_request_head(head, cfg())->Some_0;
    prove_thm_transform_framing();
    assert(request_framing(h2, cfg().body_limits) == request_framing(head, cfg().body_limits));
    let n = request_framing(head, cfg().body_limits)->ContentLength_0;
    // the forwarded head spells the length as decimal_digits(n) (D-055): here "5"
    prove_thm_decimal_digits_correct();
    lemma_out_fv(head, cfg());
    assert(h2.fields == out_fields(head, cfg()));
    assert(field_values(h2.fields, name_content_length()) == seq![decimal_digits(n)]);
    lemma_cl5_values(h2.fields);
    assert(decimal_digits(n) == seq![b'5']);
    let five = seq![b'5'];
    assert(five.drop_last() =~= Seq::<u8>::empty());
    assert(five.last() == b'5');
    assert(decimal_value(five.drop_last()) == 0);
    assert(decimal_value(five) == 5);
    assert(n == decimal_value(decimal_digits(n)));
}

/// The Content-Length values of the forwarded GET of `a17_get_content_closes`.
proof fn lemma_cl5_values(fs: Seq<Field>)
    requires
        fs == seq![f_host(s_a()), Field { name: name_content_length(), value: seq![b'5'] }, f_via()],
    ensures
        field_values(fs, name_content_length()) == seq![seq![b'5']],
{
    let cl = name_content_length();
    lemma_name_lengths();
    assert(fs[0].name.len() == 4);
    assert(!eq_ignore_case(fs[0].name, cl));
    assert(eq_ignore_case(fs[1].name, cl)) by {
        lemma_eq_ic_refl(cl);
    }
    assert(fs[2] == f_via());
    assert(!eq_ignore_case(fs[2].name, cl));
    let r1 = fs.drop_first();
    let r2 = r1.drop_first();
    let r3 = r2.drop_first();
    assert(r1[0] == fs[1]);
    assert(r2[0] == fs[2]);
    assert(r3 =~= Seq::<Field>::empty());
    assert(field_values(r3, cl) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(r2, cl) =~= Seq::<Seq<u8>>::empty());
    assert(field_values(r1, cl) =~= seq![seq![b'5']]);
    assert(field_values(fs, cl) =~= seq![seq![b'5']]);
}

/// Review M-1, general form after D-104 (was `closed_bodiless_methods_no_body`). An accepted
/// GET, HEAD or DELETE is the exact token and is forwarded with the same framing, never chunked;
/// HEAD carries no content. A GET/DELETE with content is `content_on_get_delete`: every final
/// response to it closes the connection (`closes_after`), and in every connection state no
/// request was started after it (`thm_get_delete_content_last`).
pub proof fn bodiless_methods_after_d104(head: RequestHead, c: ConnConfigView, resp: ResponseHead)
    requires
        is_bodiless_method(head.method),
        transform_request_head(head, c.proxy) is Some,
    ensures
        request_framing(transform_request_head(head, c.proxy)->Some_0, c.proxy.body_limits) == request_framing(
            head,
            c.proxy.body_limits,
        ),
        !(request_framing(head, c.proxy.body_limits) is Chunked),
        head.method == m_head() ==> framing_is_empty(request_framing(head, c.proxy.body_limits)),
        (transform_request_head(head, c.proxy)->Some_0).method == head.method,
        !framing_is_empty(request_framing(head, c.proxy.body_limits)) ==> content_on_get_delete(head, c.proxy.body_limits)
            && closes_after(head, resp, c),
        thm_get_delete_content_last(),
{
    prove_thm_bodiless_methods();
    prove_thm_get_delete_content_last();
    let bl = c.proxy.body_limits;
    assert(head.method == m_get() || head.method == m_head() || head.method == m_delete());
    if !framing_is_empty(request_framing(head, bl)) {
        assert(head.method != m_head());
        assert(!(request_framing(head, bl) is Invalid)) by {
            assert(request_acceptable(head, c.proxy));
        }
        assert(request_framing(head, bl) matches Framing::ContentLength(n) && n > 0);
    }
}

// =================================================================== 2. the model admits what it claims

/// LF "G" LF LF: a leading empty line, a request-line, bare-LF line ends, no fields.
pub open spec fn s_bare_lf_msg() -> Seq<u8> {
    seq![LF, b'G', LF, LF]
}

/// POSITIVE: the lenient recipient reads a bare-LF message with a leading empty line as one
/// request without content (RFC 9112 §2.2 latitude is really modelled).
pub proof fn pos_lenient_bare_lf_leading_empty()
    ensures
        lenient_request(s_bare_lf_msg(), Seq::empty()),
{
    let e = Seq::<u8>::empty();
    let pre = seq![LF];
    let empties = seq![e];
    assert(lenient_line(pre, e)) by {
        assert(pre =~= e + seq![LF]);
    }
    assert(lenient_lines(e, empties.drop_first())) by {
        assert(empties.drop_first() =~= Seq::<Seq<u8>>::empty());
    }
    assert(pre =~= pre + e);
    assert(lenient_lines(pre, empties));
    let g = seq![b'G'];
    let mid = seq![b'G', LF];
    let lines = seq![g];
    assert(lenient_line(mid, g)) by {
        assert(mid =~= g + seq![LF]);
    }
    assert(lenient_lines(e, lines.drop_first())) by {
        assert(lines.drop_first() =~= Seq::<Seq<u8>>::empty());
    }
    assert(mid =~= mid + e);
    assert(lenient_lines(mid, lines));
    let end = seq![LF];
    assert(lenient_line(end, e)) by {
        assert(end =~= e + seq![LF]);
    }
    assert(s_bare_lf_msg() =~= pre + mid + end);
    assert(lenient_head(s_bare_lf_msg(), lines));
    assert(lines.drop_first().len() == 0);
    assert(lenient_framing(lines.drop_first(), Framing::NoBody));
    assert(lenient_body(Framing::NoBody, e, e));
    assert(s_bare_lf_msg() =~= s_bare_lf_msg() + e);
}

/// "Content-Length: 05"
pub open spec fn s_cl05_line() -> Seq<u8> {
    s_cl_name() + seq![COLON, SP, b'0', b'5']
}

/// "content-length: 5"
pub open spec fn s_cl5_line() -> Seq<u8> {
    name_content_length() + seq![COLON, SP, b'5']
}

/// "hello"
pub open spec fn s_hello5() -> Seq<u8> {
    seq![b'h', b'e', b'l', b'l', b'o']
}

/// A plain field line whose name (a token) ends at `k`.
pub proof fn lemma_plain(c: Seq<u8>, k: int)
    requires
        1 <= k < c.len(),
        c[k] == COLON,
        is_token(c.subrange(0, k)),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] != CR,
    ensures
        plain_field_line(c),
{
}

/// The framing a lenient recipient chooses for the two lines
/// "Content-Length: 05", "content-length: 5" is Content-Length(5) and nothing else
/// (RFC 9112 §6.3 rule 5 latitude, leading zero allowed).
pub proof fn lemma_cl05_framing()
    ensures
        lenient_framing(seq![s_cl05_line(), s_cl5_line()], Framing::ContentLength(5)),
{
    let c1 = s_cl05_line();
    let c2 = s_cl5_line();
    let fls = seq![c1, c2];
    assert(c1.len() == 18 && c2.len() == 17);
    assert(c1.subrange(0, 14) =~= s_cl_name());
    assert(c2.subrange(0, 14) =~= name_content_length());
    lemma_plain(c1, 14);
    lemma_plain(c2, 14);
    assert forall|i: int| 0 <= i < fls.len() implies #[trigger] plain_field_line(fls[i]) by {
        if i == 0 {} else {}
    }
    // no Transfer-Encoding line
    assert(!eq_folded(c1.subrange(0, 17), name_transfer_encoding())) by {
        assert(fold_name_octet(c1.subrange(0, 17)[0]) != fold_name_octet(name_transfer_encoding()[0]));
    }
    assert(!line_named(c2, name_transfer_encoding()));
    assert forall|i: int| 0 <= i < fls.len() implies !#[trigger] line_named(fls[i], name_transfer_encoding()) by {
        if i == 0 {} else {}
    }
    // a Content-Length line
    assert(eq_folded(s_cl_name(), name_content_length()));
    assert(line_named(fls[0], name_content_length()));
    // the value of the first line is "05", its only element; so every all-equal n is 5
    let v = seq![b'0', b'5'];
    assert(c1.subrange(15, 18) =~= seq![SP] + v);
    reveal_with_fuel(trim_ows, 3);
    assert((seq![SP] + v).drop_first() =~= v);
    assert(trim_ows(v) == v);
    assert(line_value(c1, name_content_length()) == v);
    lemma_no_comma(v);
    assert(list_elements(v) =~= seq![trim_ows(v)]);
    assert(list_elements(v)[0] == v);
    reveal_with_fuel(decimal_value, 3);
    assert(v.drop_last() =~= seq![b'0']);
    assert(seq![b'0'].drop_last() =~= Seq::<u8>::empty());
    assert(decimal_value(v) == 5);
    assert forall|n: nat| #[trigger] cl_all_equal(fls, n) implies Framing::ContentLength(5) == Framing::ContentLength(n) by {
        assert(line_named(fls[0], name_content_length()));
        assert(0 < list_elements(line_value(fls[0], name_content_length())).len());
        assert(digits_of(list_elements(line_value(fls[0], name_content_length()))[0], n));
    }
}

/// POSITIVE: "G" LF "Content-Length: 05" LF "content-length: 5" LF LF "hello" -- duplicated
/// Content-Length lines with equal values, one with a leading zero, bare-LF line ends -- is read
/// by the lenient recipient as one request with content "hello".
pub proof fn pos_lenient_duplicate_cl05()
    ensures
        lenient_request(
            seq![b'G', LF] + s_cl05_line() + seq![LF] + s_cl5_line() + seq![LF, LF] + s_hello5(),
            s_hello5(),
        ),
{
    let e = Seq::<u8>::empty();
    let g = seq![b'G'];
    let c1 = s_cl05_line();
    let c2 = s_cl5_line();
    let lines = seq![g, c1, c2];
    lemma_cl05_framing();
    assert(lines.drop_first() =~= seq![c1, c2]);
    // lines with LF ends
    let l0 = g + seq![LF];
    let l1 = c1 + seq![LF];
    let l2 = c2 + seq![LF];
    assert(c1.len() == 18 && c2.len() == 17);
    assert forall|i: int| 0 <= i < c1.len() implies #[trigger] c1[i] != LF by {}
    assert forall|i: int| 0 <= i < c2.len() implies #[trigger] c2[i] != LF by {}
    assert(lenient_line(l0, g));
    assert(lenient_line(l1, c1));
    assert(lenient_line(l2, c2));
    let s3 = lines.drop_first().drop_first().drop_first();
    assert(s3 =~= Seq::<Seq<u8>>::empty());
    assert(lenient_lines(e, s3));
    let s2 = lines.drop_first().drop_first();
    assert(s2 =~= seq![c2]);
    assert(l2 =~= l2 + e);
    assert(lenient_lines(l2, s2));
    assert(lenient_lines(l1 + l2, lines.drop_first()));
    assert(lenient_lines(l0 + (l1 + l2), lines));
    let end = seq![LF];
    assert(lenient_line(end, e)) by {
        assert(end =~= e + seq![LF]);
    }
    let pre = e;
    let empties = Seq::<Seq<u8>>::empty();
    assert(lenient_lines(pre, empties));
    let hb = seq![b'G', LF] + c1 + seq![LF] + c2 + seq![LF, LF];
    assert(hb =~= pre + (l0 + (l1 + l2)) + end);
    assert(lenient_head(hb, lines));
    assert(lenient_body(Framing::ContentLength(5), s_hello5(), s_hello5()));
    assert(seq![b'G', LF] + c1 + seq![LF] + c2 + seq![LF, LF] + s_hello5() =~= hb + s_hello5());
}

/// "1;x" CR LF "a" CR LF "0" CR LF CR LF
pub open spec fn s_chunk_ext() -> Seq<u8> {
    seq![b'1', b';', b'x', CR, LF, b'a', CR, LF, b'0', CR, LF, CR, LF]
}

/// POSITIVE: a chunk extension is ignored (RFC 9112 §7.1.1): the lenient recipient reads
/// `s_chunk_ext()` as a chunked body with content "a".
pub proof fn pos_lenient_chunk_extension()
    ensures
        lenient_chunked(s_chunk_ext(), seq![b'a']),
{
    let e = Seq::<u8>::empty();
    let a = seq![b'a'];
    let sc = seq![b'1', b';', b'x'];
    let sl = sc + crlf();
    reveal_with_fuel(hex_value, 2);
    assert(sc.subrange(0, 1) =~= seq![b'1']);
    assert(seq![b'1'].drop_last() =~= e);
    assert(hex_value(seq![b'1']) == 1);
    assert(all_hexdig(sc.subrange(0, 1)));
    assert(lenient_size(sc, 1));
    assert(lenient_line(sl, sc));
    lemma_crlf_empty_line();
    let chunks = seq![a];
    assert(lenient_chunks(e, chunks.drop_first())) by {
        assert(chunks.drop_first() =~= Seq::<Seq<u8>>::empty());
    }
    let cb = sl + a + crlf();
    assert(cb =~= sl + chunks[0] + crlf() + e);
    assert(lenient_chunks(cb, chunks));
    assert(chunks.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(chunks) =~= a + concat(Seq::<Seq<u8>>::empty()));
    assert(concat(chunks) =~= a);
    let lc = seq![b'0'];
    let ll = lc + crlf();
    assert(lc.subrange(0, 1) =~= lc);
    assert(lc.drop_last() =~= e);
    assert(hex_value(lc) == 0);
    assert(all_hexdig(lc.subrange(0, 1)));
    assert(lenient_size(lc, 0));
    assert(lenient_line(ll, lc));
    let tls = Seq::<Seq<u8>>::empty();
    assert(lenient_lines(e, tls));
    assert(s_chunk_ext() =~= cb + ll + e + crlf());
}

// =================================================================== 3. closure: emitted head lines

/// CLOSURE. Every line of the canonical head of a valid head (in particular of every forwarded
/// head, `thm_transform_valid`) is non-empty, free of CR and LF, starts with a tchar (so never
/// with SP/HTAB: no obs-fold), and every field line is the token name directly followed by
/// ":" (no whitespace, no other octet before the colon) and then SP.
pub proof fn closed_emitted_lines_plain(h: RequestHead)
    requires
        valid_request_head(h),
    ensures
        serialize_request_head(h) == canon(head_lines(h)) + crlf(),
        forall|i: int| 0 <= i < head_lines(h).len() ==> (#[trigger] head_lines(h)[i]).len() >= 1 && no_cr_lf(head_lines(h)[i])
            && is_tchar(head_lines(h)[i][0]),
        forall|i: int| 0 <= i < h.fields.len() ==> {
            let c = #[trigger] field_contents(h.fields)[i];
            &&& c.subrange(0, h.fields[i].name.len() as int) == h.fields[i].name
            &&& is_token(h.fields[i].name)
            &&& c[h.fields[i].name.len() as int] == COLON
            &&& c[h.fields[i].name.len() as int + 1] == SP
        },
{
    lemma_head_lines(h);
    let ls = head_lines(h);
    assert forall|i: int| 0 <= i < ls.len() implies is_tchar(#[trigger] ls[i][0]) by {
        if i == 0 {
            assert(ls[0] == canon_rl(h));
            assert(canon_rl(h)[0] == h.method[0]);
        } else {
            let f = h.fields[i - 1];
            assert(ls[i] == field_contents(h.fields)[i - 1]);
            assert(valid_field(f));
            assert(field_contents(h.fields)[i - 1][0] == f.name[0]);
        }
    }
    assert forall|i: int| 0 <= i < h.fields.len() implies {
        let c = #[trigger] field_contents(h.fields)[i];
        &&& c.subrange(0, h.fields[i].name.len() as int) == h.fields[i].name
        &&& is_token(h.fields[i].name)
        &&& c[h.fields[i].name.len() as int] == COLON
        &&& c[h.fields[i].name.len() as int + 1] == SP
    } by {
        let f = h.fields[i];
        assert(valid_field(f));
        let c = field_contents(h.fields)[i];
        assert(c == f.name + seq![COLON, SP] + f.value);
        assert(c.subrange(0, f.name.len() as int) =~= f.name);
    }
}

} // verus!
