//! Why the connection core may refuse an answer (`answer_hopeless`): the response-side analogue
//! of the M3 Reject lemmas. Every reading of an answer to the outstanding request that starts
//! with the octets already consumed has the same interim heads first (`lemma_strip`); its next
//! head starts where the proxy's parser looked, so a Reject of the parser, an unacceptable head,
//! too many interim heads, a Reject of the chunked decoder, or a close-delimited body over the
//! content limit leaves no acceptable answer.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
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
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m4_answer::*;
#[allow(unused_imports)]
use crate::proofs::m4_incomplete::*;

verus! {

/// Our interim heads `ibs` and an answer's interim heads `ibs2` then its final head `hb2` both
/// start the same string: the answer's interims start with ours, and the rest `z` of the string
/// after ours starts with the answer's remaining interims, then `hb2`.
#[verifier::spinoff_prover]
pub proof fn lemma_strip(
    ibs: Seq<Seq<u8>>,
    hs: Seq<ResponseHead>,
    ibs2: Seq<Seq<u8>>,
    hs2: Seq<ResponseHead>,
    hb2: Seq<u8>,
    f2: ResponseHead,
    z: Seq<u8>,
    y: Seq<u8>,
)
    requires
        ibs.len() == hs.len(),
        forall|k: int| 0 <= k < hs.len() ==> #[trigger] wire_response_head(ibs[k], hs[k]) && is_interim_status(hs[k].status),
        ibs2.len() == hs2.len(),
        forall|k: int| 0 <= k < hs2.len() ==> #[trigger] wire_response_head(ibs2[k], hs2[k]),
        wire_response_head(hb2, f2),
        is_final_status(f2.status),
        concat(ibs) + z == concat(ibs2) + (hb2 + y),
    ensures
        hs.len() <= hs2.len(),
        hs2.subrange(0, hs.len() as int) == hs,
        z == concat(ibs2.subrange(hs.len() as int, hs2.len() as int)) + (hb2 + y),
    decreases ibs.len(),
{
    if ibs.len() == 0 {
        assert(concat(ibs) =~= Seq::<u8>::empty());
        assert(concat(ibs) + z =~= z);
        assert(ibs2.subrange(0, hs2.len() as int) =~= ibs2);
        assert(hs2.subrange(0, 0) =~= hs);
    } else {
        let s = concat(ibs) + z;
        lemma_concat_cons(ibs);
        assert(wire_response_head(ibs[0], hs[0]));
        assert(s =~= ibs[0] + (concat(ibs.drop_first()) + z));
        lemma_left_prefix(ibs[0], concat(ibs.drop_first()) + z);
        if hs2.len() == 0 {
            assert(concat(ibs2) =~= Seq::<u8>::empty());
            assert(s =~= hb2 + y);
            lemma_left_prefix(hb2, y);
            lemma_heads_cmp(ibs[0], hs[0], hb2, f2, s);
            assert(false);
        } else {
            lemma_concat_cons(ibs2);
            assert(wire_response_head(ibs2[0], hs2[0]));
            assert(s =~= ibs2[0] + (concat(ibs2.drop_first()) + (hb2 + y)));
            lemma_left_prefix(ibs2[0], concat(ibs2.drop_first()) + (hb2 + y));
            lemma_heads_cmp(ibs[0], hs[0], ibs2[0], hs2[0], s);
            lemma_cancel(ibs[0], concat(ibs.drop_first()) + z, concat(ibs2.drop_first()) + (hb2 + y));
            let i1 = ibs.drop_first();
            let h1 = hs.drop_first();
            let i2 = ibs2.drop_first();
            let h2 = hs2.drop_first();
            assert forall|k: int| 0 <= k < h1.len() implies #[trigger] wire_response_head(i1[k], h1[k])
                && is_interim_status(h1[k].status) by {
                assert(wire_response_head(ibs[k + 1], hs[k + 1]));
            }
            assert forall|k: int| 0 <= k < h2.len() implies #[trigger] wire_response_head(i2[k], h2[k]) by {
                assert(wire_response_head(ibs2[k + 1], hs2[k + 1]));
            }
            lemma_strip(i1, h1, i2, h2, hb2, f2, z, y);
            assert(hs2.subrange(0, hs.len() as int) =~= hs) by {
                assert forall|k: int| 0 <= k < hs.len() implies hs2.subrange(0, hs.len() as int)[k] == hs[k] by {
                    if k > 0 {
                        assert(h2.subrange(0, h1.len() as int)[k - 1] == h1[k - 1]);
                        assert(h2[k - 1] == hs2[k]);
                        assert(h1[k - 1] == hs[k]);
                    } else {
                        assert(hs2[0] == hs[0]);
                    }
                }
            }
            assert(i2.subrange(h1.len() as int, h2.len() as int) =~= ibs2.subrange(hs.len() as int, hs2.len() as int));
        }
    }
}

/// What a reading of an answer that starts with our complete interim heads `ibs` looks like:
/// the answer's remaining interims `r.0` (heads `r.1`), its final head octets `r.2` and its body
/// octets `r.3`, all lying in `z` right after ours.
#[verifier::spinoff_prover]
pub proof fn lemma_answer_after(
    ibs: Seq<Seq<u8>>,
    hs: Seq<ResponseHead>,
    z: Seq<u8>,
    n: int,
    m: Seq<u8>,
    a: Answer,
    hl: Limits,
    bl: BodyLimits,
    eos: bool,
) -> (r: (Seq<Seq<u8>>, Seq<ResponseHead>, Seq<u8>, Seq<u8>))
    requires
        ibs.len() == hs.len(),
        forall|k: int| 0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], hl) && is_interim_status(hs[k].status),
        0 <= n <= (concat(ibs) + z).len(),
        wire_answer((concat(ibs) + z).subrange(0, n), m, a, hl, bl, eos),
    ensures
        r.0.len() == r.1.len(),
        forall|k: int| 0 <= k < r.1.len() ==> #[trigger] resp_accepts(r.0[k], r.1[k], hl) && is_interim_status(r.1[k].status),
        a.interim == hs + r.1,
        resp_accepts(r.2, a.response.head, hl),
        is_final_status(a.response.head.status),
        wire_resp_body(response_framing(m, a.response.head, bl), bl, r.3, a.response.body, a.response.trailers, eos),
        z == concat(r.0) + (r.2 + (r.3 + (concat(ibs) + z).subrange(n, (concat(ibs) + z).len() as int))),
{
    let s = concat(ibs) + z;
    let (ib2, hb2, bb2) = choose|ib2: Seq<u8>, hb2: Seq<u8>, bb2: Seq<u8>|
        s.subrange(0, n) == #[trigger] (ib2 + hb2 + bb2) && wire_interims(ib2, a.interim, hl) && resp_accepts(
            hb2,
            a.response.head,
            hl,
        ) && is_final_status(a.response.head.status) && wire_resp_body(
            response_framing(m, a.response.head, bl),
            bl,
            bb2,
            a.response.body,
            a.response.trailers,
            eos,
        );
    let ibs2 = choose|ibs2: Seq<Seq<u8>>|
        ibs2.len() == a.interim.len() && ib2 == #[trigger] concat(ibs2) && forall|k: int|
            0 <= k < a.interim.len() ==> #[trigger] resp_accepts(ibs2[k], a.interim[k], hl) && is_interim_status(
                a.interim[k].status,
            );
    let tl = s.subrange(n, s.len() as int);
    let y = bb2 + tl;
    assert(s =~= s.subrange(0, n) + tl);
    assert(s =~= concat(ibs2) + (hb2 + y));
    assert forall|k: int| 0 <= k < hs.len() implies #[trigger] wire_response_head(ibs[k], hs[k]) && is_interim_status(
        hs[k].status,
    ) by {
        assert(resp_accepts(ibs[k], hs[k], hl));
    }
    assert forall|k: int| 0 <= k < a.interim.len() implies #[trigger] wire_response_head(ibs2[k], a.interim[k]) by {
        assert(resp_accepts(ibs2[k], a.interim[k], hl));
    }
    lemma_strip(ibs, hs, ibs2, a.interim, hb2, a.response.head, z, y);
    let j = hs.len() as int;
    let r0 = ibs2.subrange(j, ibs2.len() as int);
    let r1 = a.interim.subrange(j, a.interim.len() as int);
    assert forall|k: int| 0 <= k < r1.len() implies #[trigger] resp_accepts(r0[k], r1[k], hl) && is_interim_status(
        r1[k].status,
    ) by {
        assert(resp_accepts(ibs2[k + j], a.interim[k + j], hl));
    }
    assert(a.interim =~= hs + r1) by {
        assert(a.interim =~= a.interim.subrange(0, j) + r1);
    }
    assert(z =~= concat(r0) + (hb2 + (bb2 + tl)));
    (r0, r1, hb2, bb2)
}

/// The next head of the answer (an interim one or the final one) starts `z`, and is accepted.
pub proof fn lemma_next_head(r0: Seq<Seq<u8>>, r1: Seq<ResponseHead>, hb2: Seq<u8>, f2: ResponseHead, w: Seq<u8>, hl: Limits) -> (r: (Seq<u8>, ResponseHead))
    requires
        r0.len() == r1.len(),
        forall|k: int| 0 <= k < r1.len() ==> #[trigger] resp_accepts(r0[k], r1[k], hl) && is_interim_status(r1[k].status),
        resp_accepts(hb2, f2, hl),
    ensures
        resp_accepts(r.0, r.1, hl),
        r.0.is_prefix_of(concat(r0) + (hb2 + w)),
        r1.len() > 0 ==> r.1 == r1[0] && is_interim_status(r.1.status),
        r1.len() == 0 ==> r.1 == f2 && r.0 == hb2,
{
    if r1.len() > 0 {
        assert(resp_accepts(r0[0], r1[0], hl) && is_interim_status(r1[0].status));
        lemma_concat_cons(r0);
        assert(concat(r0) + (hb2 + w) =~= r0[0] + (concat(r0.drop_first()) + (hb2 + w)));
        lemma_left_prefix(r0[0], concat(r0.drop_first()) + (hb2 + w));
        (r0[0], r1[0])
    } else {
        assert(concat(r0) =~= Seq::<u8>::empty());
        assert(concat(r0) + (hb2 + w) =~= hb2 + w);
        lemma_left_prefix(hb2, w);
        (hb2, f2)
    }
}

/// The interim heads consumed so far, as a list of pieces.
pub proof fn lemma_interims_pieces(ib: Seq<u8>, hs: Seq<ResponseHead>, hl: Limits) -> (ibs: Seq<Seq<u8>>)
    requires
        wire_interims(ib, hs, hl),
    ensures
        ibs.len() == hs.len(),
        ib == concat(ibs),
        forall|k: int| 0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], hl) && is_interim_status(hs[k].status),
{
    choose|ibs: Seq<Seq<u8>>|
        ibs.len() == hs.len() && ib == #[trigger] concat(ibs) && forall|k: int|
            0 <= k < hs.len() ==> #[trigger] resp_accepts(ibs[k], hs[k], hl) && is_interim_status(hs[k].status)
}

/// The response-head parser rejected the octets after the interim heads.
#[verifier::spinoff_prover]
pub proof fn lemma_hopeless_head(ib: Seq<u8>, hs: Seq<ResponseHead>, input: Seq<u8>, req: RequestHead, cfg: ConnConfigView)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        forall|ext: Seq<u8>| !#[trigger] resp_has_accepted_prefix(input + ext, cfg.resp_head_limits),
    ensures
        answer_hopeless(ib + input, req, cfg),
{
    let hl = cfg.resp_head_limits;
    let bl = cfg.resp_body_limits;
    let ibs = lemma_interims_pieces(ib, hs, hl);
    assert forall|ext: Seq<u8>| !#[trigger] answer_possible(ib + input + ext, req, cfg) by {
        if answer_possible(ib + input + ext, req, cfg) {
            let (n, a, eos) = choose|n: int, a: Answer, eos: bool|
                0 <= n <= (ib + input + ext).len() && (eos ==> n == (ib + input + ext).len()) && #[trigger] wire_answer(
                    (ib + input + ext).subrange(0, n),
                    req.method,
                    a,
                    hl,
                    bl,
                    eos,
                ) && answer_ok(req.method, a, cfg);
            let z = input + ext;
            assert(ib + input + ext =~= concat(ibs) + z);
            let r = lemma_answer_after(ibs, hs, z, n, req.method, a, hl, bl, eos);
            let w = r.3 + (concat(ibs) + z).subrange(n, (concat(ibs) + z).len() as int);
            let nh = lemma_next_head(r.0, r.1, r.2, a.response.head, w, hl);
            assert(z.subrange(0, nh.0.len() as int) =~= nh.0);
            assert(resp_has_accepted_prefix(z, hl));
        }
    }
}

/// The next head `g` (the first `n0` octets of `input`) is not acceptable, or it is a further
/// interim head beyond `max_interim`.
#[verifier::spinoff_prover]
pub proof fn lemma_hopeless_bad_head(
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    input: Seq<u8>,
    n0: int,
    g: ResponseHead,
    req: RequestHead,
    cfg: ConnConfigView,
)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        0 <= n0 <= input.len(),
        resp_accepts(input.subrange(0, n0), g, cfg.resp_head_limits),
        !response_acceptable(req.method, g, cfg) || (is_interim_status(g.status) && hs.len() + 1 > cfg.max_interim),
    ensures
        answer_hopeless(ib + input, req, cfg),
{
    let hl = cfg.resp_head_limits;
    let bl = cfg.resp_body_limits;
    let ibs = lemma_interims_pieces(ib, hs, hl);
    assert forall|ext: Seq<u8>| !#[trigger] answer_possible(ib + input + ext, req, cfg) by {
        if answer_possible(ib + input + ext, req, cfg) {
            let (n, a, eos) = choose|n: int, a: Answer, eos: bool|
                0 <= n <= (ib + input + ext).len() && (eos ==> n == (ib + input + ext).len()) && #[trigger] wire_answer(
                    (ib + input + ext).subrange(0, n),
                    req.method,
                    a,
                    hl,
                    bl,
                    eos,
                ) && answer_ok(req.method, a, cfg);
            let z = input + ext;
            assert(ib + input + ext =~= concat(ibs) + z);
            let r = lemma_answer_after(ibs, hs, z, n, req.method, a, hl, bl, eos);
            let w = r.3 + (concat(ibs) + z).subrange(n, (concat(ibs) + z).len() as int);
            let nh = lemma_next_head(r.0, r.1, r.2, a.response.head, w, hl);
            let gb = input.subrange(0, n0);
            assert(z.subrange(0, n0) =~= gb);
            assert(gb.is_prefix_of(z));
            assert(z == concat(r.0) + (r.2 + w));
            lemma_heads_cmp(nh.0, nh.1, gb, g, z);
            if r.1.len() > 0 {
                assert(a.interim[hs.len() as int] == r.1[0]);
                assert(response_acceptable(req.method, a.interim[hs.len() as int], cfg));
                assert(a.interim.len() >= hs.len() + 1);
            } else {
                assert(is_final_status(g.status));
            }
        }
    }
}

#[verifier::spinoff_prover]
/// With our interim heads and final head `hb` (head `f`) consumed, every answer reading has
/// the same interim and final heads, and its body octets lie in `bb + rest`.
pub proof fn lemma_same_heads(
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    hb: Seq<u8>,
    f: ResponseHead,
    rest: Seq<u8>,
    n: int,
    req: RequestHead,
    a: Answer,
    eos: bool,
    cfg: ConnConfigView,
) -> (bb2: Seq<u8>)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        resp_accepts(hb, f, cfg.resp_head_limits),
        is_final_status(f.status),
        0 <= n <= (ib + hb + rest).len(),
        wire_answer((ib + hb + rest).subrange(0, n), req.method, a, cfg.resp_head_limits, cfg.resp_body_limits, eos),
    ensures
        a.response.head == f,
        wire_resp_body(response_framing(req.method, f, cfg.resp_body_limits), cfg.resp_body_limits, bb2, a.response.body, a.response.trailers, eos),
        rest == bb2 + (ib + hb + rest).subrange(n, (ib + hb + rest).len() as int),
{
    let hl = cfg.resp_head_limits;
    let bl = cfg.resp_body_limits;
    let ibs = lemma_interims_pieces(ib, hs, hl);
    let z = hb + rest;
    assert(ib + hb + rest =~= concat(ibs) + z);
    let r = lemma_answer_after(ibs, hs, z, n, req.method, a, hl, bl, eos);
    let s = concat(ibs) + z;
    let tl = s.subrange(n, s.len() as int);
    let w = r.3 + tl;
    let nh = lemma_next_head(r.0, r.1, r.2, a.response.head, w, hl);
    lemma_left_prefix(hb, rest);
    lemma_heads_cmp(nh.0, nh.1, hb, f, z);
    if r.1.len() > 0 {
        assert(is_interim_status(nh.1.status));
        assert(nh.1 == f);
        assert(false);
    }
    assert(concat(r.0) =~= Seq::<u8>::empty());
    assert(z =~= r.2 + w);
    lemma_cancel(hb, rest, r.3 + tl);
    r.3
}

/// The chunked decoder rejected the body octets `bb + input`.
#[verifier::spinoff_prover]
pub proof fn lemma_hopeless_chunked(
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    hb: Seq<u8>,
    f: ResponseHead,
    bb: Seq<u8>,
    input: Seq<u8>,
    req: RequestHead,
    cfg: ConnConfigView,
)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        resp_accepts(hb, f, cfg.resp_head_limits),
        is_final_status(f.status),
        response_framing(req.method, f, cfg.resp_body_limits) == RespFraming::Chunked,
        forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, cfg.resp_body_limits, bb + input + ext),
    ensures
        answer_hopeless(ib + hb + bb + input, req, cfg),
{
    let hl = cfg.resp_head_limits;
    let bl = cfg.resp_body_limits;
    assert forall|ext: Seq<u8>| !#[trigger] answer_possible(ib + hb + bb + input + ext, req, cfg) by {
        if answer_possible(ib + hb + bb + input + ext, req, cfg) {
            let s = ib + hb + bb + input + ext;
            let (n, a, eos) = choose|n: int, a: Answer, eos: bool|
                0 <= n <= s.len() && (eos ==> n == s.len()) && #[trigger] wire_answer(s.subrange(0, n), req.method, a, hl, bl, eos)
                    && answer_ok(req.method, a, cfg);
            let rest = bb + input + ext;
            assert(s =~= ib + hb + rest);
            let bb2 = lemma_same_heads(ib, hs, hb, f, rest, n, req, a, eos, cfg);
            assert(rest.subrange(0, bb2.len() as int) =~= bb2);
            assert(has_complete_body_prefix(Framing::Chunked, bl, rest));
        }
    }
}

/// A close-delimited body whose octets `bb + input` exceed the content limit.
#[verifier::spinoff_prover]
pub proof fn lemma_hopeless_until(
    ib: Seq<u8>,
    hs: Seq<ResponseHead>,
    hb: Seq<u8>,
    f: ResponseHead,
    bb: Seq<u8>,
    input: Seq<u8>,
    req: RequestHead,
    cfg: ConnConfigView,
)
    requires
        wire_interims(ib, hs, cfg.resp_head_limits),
        resp_accepts(hb, f, cfg.resp_head_limits),
        is_final_status(f.status),
        response_framing(req.method, f, cfg.resp_body_limits) == RespFraming::UntilClose,
        bb.len() + input.len() > cfg.resp_body_limits.max_content_length,
    ensures
        answer_hopeless(ib + hb + bb + input, req, cfg),
{
    let hl = cfg.resp_head_limits;
    let bl = cfg.resp_body_limits;
    assert forall|ext: Seq<u8>| !#[trigger] answer_possible(ib + hb + bb + input + ext, req, cfg) by {
        if answer_possible(ib + hb + bb + input + ext, req, cfg) {
            let s = ib + hb + bb + input + ext;
            let (n, a, eos) = choose|n: int, a: Answer, eos: bool|
                0 <= n <= s.len() && (eos ==> n == s.len()) && #[trigger] wire_answer(s.subrange(0, n), req.method, a, hl, bl, eos)
                    && answer_ok(req.method, a, cfg);
            let rest = bb + input + ext;
            assert(s =~= ib + hb + rest);
            let bb2 = lemma_same_heads(ib, hs, hb, f, rest, n, req, a, eos, cfg);
            assert(eos);
            assert(s.subrange(n, s.len() as int) =~= Seq::<u8>::empty());
            assert(rest =~= bb2);
        }
    }
}

} // verus!
