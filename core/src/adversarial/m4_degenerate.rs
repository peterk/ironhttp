//! Adversarial review of M4, angle 3: degenerate `ConnectionCore` implementations.
//! CLOSURES (the frozen contract rules them out):
//! - `closed_close_on_good_request`: a step that closes (or writes any error response) on a
//!   good first request "GET / HTTP/1.1\r\nHost: a\r\n\r\n" is not justified.
//! - `closed_sit_on_response_head`: a step that consumes nothing and stays open while the
//!   upstream input starts with an acceptable response head violates the progress clause.
//! - `closed_502_on_good_answer`: a 502 on upstream octets that are a good answer is not justified.
//! WITNESSES (the contract allows them):
//! - `witness_wait_on_garbage`: the proxy may sit (consume 0, stay open, write nothing) on
//!   upstream input that can never become a response head, e.g. one NUL octet, instead of
//!   answering 502 (allowed until `max_head_len` octets or the upstream end of stream).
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
use crate::spec::contract::*;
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
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::spec::sanity_m4::*;

verus! {

/// Every response head is at least 17 octets ("HTTP/1.1 ddd " CRLF CRLF).
pub proof fn lemma_resp_head_len(b: Seq<u8>, h: ResponseHead)
    requires
        wire_response_head(b, h),
    ensures
        b.len() >= 17,
{
    let (sl, fl) = choose|sl: Seq<u8>, fl: Seq<u8>|
        b == sl + crlf() + fl + crlf() && #[trigger] wire_status_line(sl, h) && #[trigger] wire_field_lines(fl, h.fields);
    assert(sl.len() >= 13);
}

/// Every complete answer is non-empty.
pub proof fn lemma_answer_nonempty(b: Seq<u8>, m: Seq<u8>, a: Answer, hl: Limits, bl: BodyLimits, eos: bool)
    requires
        wire_answer(b, m, a, hl, bl, eos),
    ensures
        b.len() >= 17,
{
    let (ib, hb, bb) = choose|ib: Seq<u8>, hb: Seq<u8>, bb: Seq<u8>|
        b == #[trigger] (ib + hb + bb) && wire_interims(ib, a.interim, hl) && resp_accepts(hb, a.response.head, hl)
            && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl),
            bl,
            bb,
            a.response.body,
            a.response.trailers,
            eos,
        );
    lemma_resp_head_len(hb, a.response.head);
}

/// With no upstream octet consumed, no answer is complete, so no exchange can require closing.
pub proof fn lemma_no_upstream_no_answer(h: ConnHist, v: ConnView, cfg: ConnConfigView)
    requires
        conn_inv(h, v, cfg),
        h.ui.len() == 0,
    ensures
        v.answers.len() == 0,
        !exchange_closes(v, cfg),
{
    let heads = started_heads(v);
    let (ubs, aps, cb) = choose|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
        #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
        && #[trigger] pieces_fit_answers(v.answers, aps)
        && #[trigger] rest_ok(v, heads, cb, cfg)
        && h.ui == concat(ubs) + v.ub
        && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb;
    if v.answers.len() > 0 {
        lemma_answer_nonempty(
            ubs[0],
            heads[0].method,
            v.answers[0],
            cfg.resp_head_limits,
            cfg.resp_body_limits,
            upstream_ended(h, v) && 0 == v.answers.len() - 1,
        );
        assert(concat(ubs) == ubs[0] + concat(ubs.drop_first()));
        assert(h.ui.len() >= ubs[0].len());
    }
}

/// The good request can continue with another good request: nothing_more_accepted fails at any
/// point inside or at the end of it.
pub proof fn lemma_get_continues(n: nat)
    requires
        n <= crate::spec::sanity::b_get_host().len(),
    ensures
        !nothing_more_accepted(crate::spec::sanity::b_get_host(), n, pc()),
{
    crate::spec::sanity_m3::pos_stream_premises();
    lemma_o_get_no_body();
    lemma_get_no_close();
    let g = crate::spec::sanity::b_get_host();
    let e = Seq::<u8>::empty();
    let bs = seq![g, g];
    let rs = seq![r_get(), r_get()];
    let os = seq![o_get(), o_get()];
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
    assert(g.is_prefix_of(g + g));
    assert((g + g).len() > n);
}

/// CLOSURE. A step on the good first request that closes, or that writes an error response,
/// is not justified (so "always close", "always 400", "always 417", "always 502" are excluded).
pub proof fn closed_close_on_good_request(nh: ConnHist, nv: ConnView, s: nat)
    requires
        conn_inv(nh, nv, rc()),
        nh.ui.len() == 0,
        !nh.ceof,
        nh.ci.len() <= crate::spec::sanity::b_get_host().len(),
    ensures
        !close_justified(hist_start(), view_start(), EventView::ClientData, crate::spec::sanity::b_get_host(), nh, nv, rc()),
        !error_justified(s, hist_start(), view_start(), EventView::ClientData, crate::spec::sanity::b_get_host(), nh, rc()),
{
    lemma_no_upstream_no_answer(nh, nv, rc());
    lemma_get_continues(nh.ci.len());
    assert(hist_start().ci + crate::spec::sanity::b_get_host() =~= crate::spec::sanity::b_get_host());
    assert(started_heads(view_start()) =~= Seq::<RequestHead>::empty());
    assert(!outstanding(view_start()));
}

/// CLOSURE. While the answer's head is awaited, input that starts with an acceptable response
/// head may not be left unconsumed (the 204 head of the sanity examples).
pub proof fn closed_sit_on_response_head(v: ConnView)
    requires
        v.fin is None,
    ensures
        !resp_waiting_justified(v, serialize_response_head(h204()), rc()),
{
    let a = serialize_response_head(h204());
    assert(valid_response_head(h204()));
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(status_digits(204) =~= seq![b'2', b'0', b'4']);
    assert(a.len() == 17);
    lemma_ser_head(h204(), rhl());
    assert(a.subrange(0, a.len() as int) =~= a);
    assert(resp_accepts(a.subrange(0, a.len() as int), h204(), rhl()));
    assert(resp_has_accepted_prefix(a, rhl()));
}

/// CLOSURE. The 204 head is a good answer to GET: refusing it with 502 is not justified.
pub proof fn closed_502_on_good_answer()
    ensures
        !answer_hopeless(serialize_response_head(h204()), crate::spec::sanity::m_get_host(), rc()),
{
    pos_204();
    lemma_get_no_close();
    let e = Seq::<u8>::empty();
    let a = serialize_response_head(h204());
    assert(valid_response_head(h204()));
    assert(serialize_fields(Seq::<Field>::empty()) =~= e);
    assert(status_digits(204) =~= seq![b'2', b'0', b'4']);
    assert(a.len() == 17);
    lemma_ser_head(h204(), rhl());
    let ibs = Seq::<Seq<u8>>::empty();
    assert(concat(ibs) =~= e);
    assert(wire_interims(e, Seq::<ResponseHead>::empty(), rhl()));
    assert(a =~= e + a + e);
    assert(wire_resp_body(RespFraming::NoBody, crate::spec::sanity_m2::lim(), e, e, Seq::empty(), false));
    assert(wire_answer(a, s_get(), ans204(), rhl(), crate::spec::sanity_m2::lim(), false));
    assert(interims_ok(s_get(), Seq::<ResponseHead>::empty(), rc()));
    assert(answer_ok(s_get(), ans204(), rc()));
    assert((a + e).subrange(0, a.len() as int) =~= a);
    assert(rc().resp_head_limits == rhl() && rc().resp_body_limits == crate::spec::sanity_m2::lim());
    let s = a + e;
    let n = a.len() as int;
    assert(s.subrange(0, n) =~= a);
    assert(crate::spec::sanity::m_get_host().method == s_get());
    assert(wire_answer(s.subrange(0, n), crate::spec::sanity::m_get_host().method, ans204(), rc().resp_head_limits, rc().resp_body_limits, false));
    assert(answer_ok(crate::spec::sanity::m_get_host().method, ans204(), rc()));
    assert(0 <= n <= s.len() && (false ==> n == s.len()));
    assert(answer_possible(s, crate::spec::sanity::m_get_host(), rc()));
}

/// WITNESS. Upstream input that no continuation turns into a response head (a NUL octet: every
/// head starts with "HTTP/1.1") may be left unconsumed with the connection open, writing
/// nothing: `resp_waiting_justified` holds. The proxy need not answer 502 until the input
/// reaches `max_head_len` octets or the upstream ends.
pub proof fn witness_wait_on_garbage(v: ConnView)
    requires
        outstanding(v),
        v.fin is None,
    ensures
        resp_waiting_justified(v, seq![0x00u8], rc()),
{
    let w = seq![0x00u8];
    if resp_has_accepted_prefix(w, rhl()) {
        let (n, h) = choose|n: int, h: ResponseHead| 0 <= n <= w.len() && #[trigger] resp_accepts(w.subrange(0, n), h, rhl());
        lemma_resp_head_len(w.subrange(0, n), h);
    }
}

} // verus!
