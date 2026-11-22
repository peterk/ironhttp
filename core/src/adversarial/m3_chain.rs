//! Adversarial review of M3, part 1: the chain  RequestProxy::step  ->  proxy_inv  ->  T3 / T4.
//! - `xref_thm_end_to_end`: the composed statement a user actually gets (snapshot form); now
//!   frozen as `spec::theorems_m3::thm_end_to_end` and proved in `crate::theorems_m3`.
//! - `witness_partial_absorbs_next`: after the head of a Content-Length request is forwarded,
//!   whatever the upstream connection carries next is read, by EVERY strict recipient, as that
//!   request's body (the D-062 shell obligation is load-bearing and unchecked).
//! - `closed_idle_step_excluded`, `closed_withhold_complete_request` (after the amendment;
//!   formerly `witness_idle_step_admitted`, `witness_withhold_complete_request`): the progress
//!   clause of the step contract excludes a proxy that sits on a complete acceptable request.
//! - `closed_always_reject_excluded`: a proxy that rejects good traffic is excluded.
//! Proof obligations only. Uses the proved M3 theorems (`crate::theorems_m3`) as facts.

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
use crate::spec::target::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
#[allow(unused_imports)]
use crate::spec::recipient::*;
#[allow(unused_imports)]
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::theorems_m3::*;
#[allow(unused_imports)]
use crate::spec::sanity_m3::*;
#[allow(unused_imports)]
use crate::theorems_m3::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;

verus! {

// =================================================================== 1. the composed statement

/// Cross-reference. The composed statement first proved here is now frozen as
/// `spec::theorems_m3::thm_end_to_end` (with `end_to_end`, `strict_reading_unique`,
/// `lenient_reading_unique`) and proved by `crate::theorems_m3::prove_thm_end_to_end`.
pub proof fn xref_thm_end_to_end()
    ensures
        thm_end_to_end(),
{
    prove_thm_end_to_end();
}

// =================================================================== 2. partial output (task 1b)

/// One body octet string as a list of pieces.
pub proof fn lemma_concat_single(z: Seq<u8>)
    ensures
        concat(seq![z]) == z,
{
    assert(seq![z].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(seq![z]) =~= z + concat(Seq::<Seq<u8>>::empty()));
    assert(concat(seq![z]) =~= z);
}

/// WITNESS (finding: the D-062 shell obligation is load-bearing). Take any accepted request
/// head `hb` with framing Content-Length(n), n >= 1, that the proxy accepts. Right after the
/// step that consumed exactly `hb`, the state (consumed = hb, emitted = the forwarded head) is a
/// valid `proxy_inv` state with NeedInput. If the client then stops (end of stream) or the
/// proxy is dropped, and the shell lets ANY n octets `z` follow on the same upstream connection
/// (a pooled connection reused for another client's request, for instance), then EVERY strict
/// recipient reads `emitted + z` as ONE request whose content is `z`: the next octets are
/// swallowed as body, and whatever follows them is parsed as a new request (the classic
/// connection-reuse desync). Nothing in the verified core prevents this; the only protection is
/// the prose obligation in proxy_contract.rs, and `ProxyStep` gives the shell no exec-visible
/// way to know that a request is in progress.
pub proof fn witness_partial_absorbs_next(cfg: ProxyConfigView, hb: Seq<u8>, head: RequestHead, h2: RequestHead, n: nat, z: Seq<u8>)
    requires
        proxy_config_wf(cfg),
        accepts(hb, head, cfg.head_limits),
        transform_request_head(head, cfg) == Some(h2),
        request_framing(head, cfg.body_limits) == Framing::ContentLength(n),
        n >= 1,
        z.len() == n,
    ensures
        proxy_inv(hb, serialize_request_head(h2), cfg),
        forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
            #[trigger] wire_messages(serialize_request_head(h2) + z, bs2, parsed, hl2, bl2) ==> bs2 == seq![
                serialize_request_head(h2) + z,
            ] && parsed.len() == 1 && parsed[0].head == h2 && parsed[0].body == z,
{
    let bl = cfg.body_limits;
    let e0 = Seq::<u8>::empty();
    // the state after the head step
    let bs0 = Seq::<Seq<u8>>::empty();
    let rs0 = Seq::<Request>::empty();
    let ps0 = Seq::<Seq<Seq<u8>>>::empty();
    assert(concat(bs0) =~= e0);
    assert(wire_messages(concat(bs0), bs0, rs0, cfg.head_limits, bl));
    assert(proxy_maps(rs0, rs0, cfg));
    assert(pieces_fit(rs0, ps0));
    assert(emits(rs0, ps0, bl) =~= bs0);
    assert(body_in_progress(request_framing(head, bl), bl, e0, e0));
    assert(hb =~= hb + e0);
    assert(serialize_request_head(h2) =~= serialize_request_head(h2) + e0);
    assert(partial_ok(hb, serialize_request_head(h2), cfg));
    assert(hb =~= concat(bs0) + hb);
    assert(serialize_request_head(h2) =~= concat(emits(rs0, ps0, bl)) + serialize_request_head(h2));
    assert(proxy_inv(hb, serialize_request_head(h2), cfg));
    // the request that `z` completes
    let r = Request { head: head, body: z, trailers: Seq::<Field>::empty() };
    let o = Request { head: h2, body: z, trailers: Seq::<Field>::empty() };
    let x = hb + z;
    assert(wire_body(request_framing(r.head, bl), bl, z, r.body, r.trailers));
    assert(wire_request(x, r, cfg.head_limits, bl));
    let bs = seq![x];
    let reqs = seq![r];
    let outs = seq![o];
    lemma_concat_single(x);
    assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, bl)) by {
        assert(bs[0] == x && reqs[0] == r);
    }
    assert(proxy_request(r, cfg) == Some(o));
    assert(proxy_maps(reqs, outs, cfg)) by {
        assert(reqs[0] == r && outs[0] == o);
    }
    let pieces = seq![seq![z]];
    lemma_concat_single(z);
    assert(pieces_fit(reqs, pieces)) by {
        assert(pieces[0] == seq![z]);
    }
    prove_thm_transform_framing();
    assert(request_framing(h2, bl) == request_framing(head, bl));
    let e = emits(outs, pieces, bl);
    assert(e[0] == emit_request(o, seq![z], bl));
    assert(emit_request(o, seq![z], bl) == serialize_request_head(h2) + z);
    assert(e =~= seq![serialize_request_head(h2) + z]);
    lemma_concat_single(serialize_request_head(h2) + z);
    assert(concat(e) == serialize_request_head(h2) + z);
    prove_thm_no_smuggling_strict();
    assert forall|bs2: Seq<Seq<u8>>, parsed: Seq<Request>, hl2: Limits, bl2: BodyLimits|
        #[trigger] wire_messages(serialize_request_head(h2) + z, bs2, parsed, hl2, bl2) implies bs2 == seq![
            serialize_request_head(h2) + z,
        ] && parsed.len() == 1 && parsed[0].head == h2 && parsed[0].body == z by {
        assert(wire_messages(concat(e), bs2, parsed, hl2, bl2));
        assert(wire_messages(concat(bs), bs, reqs, cfg.head_limits, bl));
        assert(parsed == outs);
    }
}

// =================================================================== 3. the step contract (task 4)

/// The `ensures` of `RequestProxy::step`, transcribed clause by clause, with the ghost history
/// before (`oc`, `oe`, `oclosed`) and after (`fc`, `fe`, `fclosed`), the caller's `out` before
/// and after, and the result `r`. (`inv` and `config` are the implementer's and are left out.)
pub open spec fn step_ensures(
    cfg: ProxyConfigView,
    oc: Seq<u8>,
    oe: Seq<u8>,
    oclosed: bool,
    input: Seq<u8>,
    oout: Seq<u8>,
    fout: Seq<u8>,
    r: ProxyStep,
    fc: Seq<u8>,
    fe: Seq<u8>,
    fclosed: bool,
) -> bool {
    &&& r.consumed <= input.len()
    &&& fc == oc + input.subrange(0, r.consumed as int)
    &&& oout.is_prefix_of(fout)
    &&& fe == oe + fout.subrange(oout.len() as int, fout.len() as int)
    &&& proxy_inv(fc, fe, cfg)
    &&& fe.len() <= (8 + cfg.pseudonym.len()) * fc.len()
    &&& fclosed == !(r.status is NeedInput)
    &&& oclosed ==> r.consumed == 0 && fout == oout && r.status is Closed
    &&& !oclosed && r.status is Rejected ==> nothing_more_accepted(oc + input, fc.len(), cfg)
    &&& !oclosed && r.status is Closed ==> ends_with_close(fc, cfg)
    &&& ends_with_close(fc, cfg) ==> fclosed
    &&& r.status is NeedInput && r.consumed == 0 ==> input.len() < wait_bound(cfg)
    &&& r.status is NeedInput && r.consumed == 0 ==> waiting_is_justified(oc, input, cfg)
}

/// A complete body inside `bb` is a complete body inside `bb + x`.
pub proof fn lemma_complete_prefix_mono(f: Framing, bl: BodyLimits, bb: Seq<u8>, x: Seq<u8>)
    requires
        has_complete_body_prefix(f, bl, bb),
    ensures
        has_complete_body_prefix(f, bl, bb + x),
{
    let (n, body, trailers) = choose|n: int, body: Seq<u8>, trailers: Seq<Field>|
        0 <= n <= bb.len() && #[trigger] wire_body(f, bl, bb.subrange(0, n), body, trailers);
    assert((bb + x).subrange(0, n) =~= bb.subrange(0, n));
}

/// CLOSED (review M-3, liveness; was `witness_idle_step_admitted`). At a message boundary, on
/// an input that starts with a complete acceptable head, the answer "consumed 0, NeedInput"
/// violates the step contract (progress clause, `waiting_is_justified`), whatever is written
/// and whatever the state after.
pub proof fn closed_idle_step_excluded(
    cfg: ProxyConfigView,
    oc: Seq<u8>,
    oe: Seq<u8>,
    input: Seq<u8>,
    oout: Seq<u8>,
    fout: Seq<u8>,
    fc: Seq<u8>,
    fe: Seq<u8>,
    fclosed: bool,
)
    requires
        at_boundary(oc, cfg),
        has_accepted_prefix(input, cfg.head_limits),
    ensures
        !step_ensures(cfg, oc, oe, false, input, oout, fout, ProxyStep { consumed: 0, status: ProxyStatus::NeedInput }, fc, fe, fclosed),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let (n, m) = choose|n: int, m: RequestHead| 0 <= n <= input.len() && #[trigger] accepts(input.subrange(0, n), m, hl);
    crate::proofs::head::lemma_head_shape(input.subrange(0, n), m);
    assert(input.len() > 0);
    if exists|bs: Seq<Seq<u8>>, reqs: Seq<Request>, hb: Seq<u8>, head: RequestHead, bb: Seq<u8>|
        #[trigger] wire_messages(concat(bs), bs, reqs, hl, bl)
        && oc == concat(bs) + hb + bb
        && #[trigger] accepts(hb, head, hl)
        && request_framing(head, bl) == Framing::Chunked
        && !#[trigger] has_complete_body_prefix(Framing::Chunked, bl, bb + input) {
        let (bs, reqs, hb, head, bb) = choose|bs: Seq<Seq<u8>>, reqs: Seq<Request>, hb: Seq<u8>, head: RequestHead, bb: Seq<u8>|
            #[trigger] wire_messages(concat(bs), bs, reqs, hl, bl)
            && oc == concat(bs) + hb + bb
            && #[trigger] accepts(hb, head, hl)
            && request_framing(head, bl) == Framing::Chunked
            && !#[trigger] has_complete_body_prefix(Framing::Chunked, bl, bb + input);
        if has_complete_body_prefix(Framing::Chunked, bl, bb) {
            lemma_complete_prefix_mono(Framing::Chunked, bl, bb, input);
        }
        crate::proofs::m3_exec_machine::lemma_not_boundary(cfg, bs, reqs, hb, bb, head);
        assert(concat(bs) + hb + bb =~= concat(bs) + (hb + bb));
    }
    assert(!waiting_is_justified(oc, input, cfg));
}

/// The configuration of sanity P9 (`pos_stream_premises`).
pub open spec fn cfg9() -> ProxyConfigView {
    ProxyConfigView {
        pseudonym: seq![b'p'],
        head_limits: Limits { max_head_len: 100, max_fields: 10, max_line_len: 50 },
        body_limits: crate::spec::sanity_m2::lim(),
    }
}

/// The request P9: "GET / HTTP/1.1\r\nHost: a\r\n\r\n".
pub open spec fn req9() -> Request {
    Request { head: crate::spec::sanity::m_get_host(), body: Seq::empty(), trailers: Seq::empty() }
}

/// Its forwarded form.
pub open spec fn out9() -> Request {
    Request {
        head: RequestHead { method: s_get(), target: s_slash(), fields: seq![f_host(s_a()), f_via()] },
        body: Seq::empty(),
        trailers: Seq::empty(),
    }
}

/// No run of requests is empty, so the empty history never "ends with close".
pub proof fn lemma_empty_not_ended(cfg: ProxyConfigView)
    ensures
        !ends_with_close(Seq::<u8>::empty(), cfg),
{
    if ends_with_close(Seq::<u8>::empty(), cfg) {
        let (bs, reqs) = choose|bs: Seq<Seq<u8>>, reqs: Seq<Request>|
            #[trigger] wire_messages(Seq::<u8>::empty(), bs, reqs, cfg.head_limits, cfg.body_limits) && reqs.len() >= 1
                && has_close(reqs.last().head);
        assert(wire_request(bs[0], reqs[0], cfg.head_limits, cfg.body_limits));
        lemma_wire_loose(bs[0], reqs[0], cfg.head_limits, cfg.body_limits);
        lemma_loose_nonempty(bs[0], reqs[0], cfg.body_limits);
        lemma_concat_cons(bs);
        assert(concat(bs).len() >= bs[0].len());
    }
}

/// The empty state satisfies `proxy_inv`.
pub proof fn lemma_inv_start(cfg: ProxyConfigView)
    ensures
        proxy_inv(Seq::<u8>::empty(), Seq::<u8>::empty(), cfg),
{
    let e = Seq::<u8>::empty();
    let bs = Seq::<Seq<u8>>::empty();
    let rs = Seq::<Request>::empty();
    let ps = Seq::<Seq<Seq<u8>>>::empty();
    assert(concat(bs) =~= e);
    assert(wire_messages(concat(bs), bs, rs, cfg.head_limits, cfg.body_limits));
    assert(proxy_maps(rs, rs, cfg));
    assert(pieces_fit(rs, ps));
    assert(partial_ok(e, e, cfg));
    assert(emits(rs, ps, cfg.body_limits) =~= bs);
    assert(e =~= concat(bs) + e);
}

/// CLOSED (concrete; was `witness_withhold_complete_request`). A fresh proxy is handed one
/// complete, acceptable request "GET / HTTP/1.1\r\nHost: a\r\n\r\n" (27 octets, wait_bound =
/// 200). Answering NeedInput, consuming nothing, now violates the step contract: the progress
/// clause excludes withholding a complete request.
pub proof fn closed_withhold_complete_request(oout: Seq<u8>, fout: Seq<u8>, fc: Seq<u8>, fe: Seq<u8>, fclosed: bool)
    ensures
        proxy_config_wf(cfg9()),
        wire_messages(crate::spec::sanity::b_get_host(), seq![crate::spec::sanity::b_get_host()], seq![req9()], cfg9().head_limits, cfg9().body_limits),
        proxy_maps(seq![req9()], seq![out9()], cfg9()),
        crate::spec::sanity::b_get_host().len() < wait_bound(cfg9()),
        !step_ensures(
            cfg9(),
            Seq::<u8>::empty(),
            Seq::<u8>::empty(),
            false,
            crate::spec::sanity::b_get_host(),
            oout,
            fout,
            ProxyStep { consumed: 0, status: ProxyStatus::NeedInput },
            fc,
            fe,
            fclosed,
        ),
{
    pos_stream_premises();
    let c = cfg9();
    let x = crate::spec::sanity::b_get_host();
    let e = Seq::<u8>::empty();
    let bs0 = Seq::<Seq<u8>>::empty();
    let rs0 = Seq::<Request>::empty();
    assert(concat(bs0) =~= e);
    assert(wire_messages(e, bs0, rs0, c.head_limits, c.body_limits));
    assert(proxy_maps(rs0, rs0, c));
    assert(at_boundary(e, c));
    assert(wire_request(seq![x][0], seq![req9()][0], c.head_limits, c.body_limits));
    let (hb, bb) = choose|hb: Seq<u8>, bb: Seq<u8>|
        x == hb + bb && #[trigger] accepts(hb, req9().head, c.head_limits) && #[trigger] wire_body(
            request_framing(req9().head, c.body_limits),
            c.body_limits,
            bb,
            req9().body,
            req9().trailers,
        );
    assert(x.subrange(0, hb.len() as int) =~= hb);
    assert(accepts(x.subrange(0, hb.len() as int), req9().head, c.head_limits));
    assert(has_accepted_prefix(x, c.head_limits));
    closed_idle_step_excluded(c, e, e, x, oout, fout, fc, fe, fclosed);
}

/// CLOSURE. A proxy that answers Rejected on that good request (consuming nothing) violates
/// the contract: `nothing_more_accepted` fails. Same for any prefix of it (`seen` a prefix of
/// an accepted run), so a proxy cannot reject an incomplete good request either.
pub proof fn closed_always_reject_excluded(k: int)
    requires
        0 <= k <= crate::spec::sanity::b_get_host().len(),
    ensures
        !nothing_more_accepted(crate::spec::sanity::b_get_host().subrange(0, k), 0, cfg9()),
{
    pos_stream_premises();
    let p = crate::spec::sanity::b_get_host();
    let seen = p.subrange(0, k);
    assert(seen.is_prefix_of(p));
    assert(wire_messages(p, seq![p], seq![req9()], cfg9().head_limits, cfg9().body_limits));
    assert(proxy_maps(seq![req9()], seq![out9()], cfg9()));
    assert(p.len() > 0);
}

} // verus!
