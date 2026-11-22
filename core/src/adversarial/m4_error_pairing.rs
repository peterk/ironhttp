//! Adversarial review of M4, finding F1: a proxy-generated 400 may be written as the answer to a
//! request that was completely forwarded to the upstream.
//! Before the amendment, `witness_400_answers_forwarded_request` showed that one ClientData step
//! from the empty connection, on "GET / HTTP/1.1\r\nHost: a\r\n\r\n" followed by a NUL octet,
//! could consume and forward the GET, then write the 400 and close, with every constraining
//! contract clause holding. After the amendment (D-094, `current_ok`) the attack is CLOSED:
//! - `closed_no_400_while_awaiting`: under `conn_inv`, while a completely forwarded request
//!   awaits its answer, a generated response is a 502;
//! - `closed_400_answers_forwarded_request`: the step still satisfies `hist_step`,
//!   `close_justified` and `error_justified`, but its post-state violates `conn_inv`.
//! Proof obligations only. Uses spec sanity values and the proved M3 reject lemma as facts.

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
use crate::spec::theorems_m4::*;
#[allow(unused_imports)]
use crate::spec::conn_contract::*;
#[allow(unused_imports)]
use crate::spec::sanity_m4::*;

verus! {

/// The client input of the step: the GET, then one NUL octet (which no request can start with).
pub open spec fn in_bad() -> Seq<u8> {
    crate::spec::sanity::b_get_host() + seq![0x00u8]
}

/// The histories after the step: the GET consumed and forwarded; the 400 written.
pub open spec fn hist_bad() -> ConnHist {
    ConnHist {
        ci: crate::spec::sanity::b_get_host(),
        uo: serialize_request_head(o_get().head),
        ui: Seq::empty(),
        co: error_response(400),
        ueof: false,
        ceof: false,
    }
}

/// Their meaning: one complete request, no answer yet, the 400 written.
pub open spec fn view_bad() -> ConnView {
    ConnView {
        reqs: seq![r_get()],
        cur: None,
        early: false,
        answers: Seq::empty(),
        ub: Seq::empty(),
        interim: Seq::empty(),
        fin: None,
        bb: Seq::empty(),
        error: Some(400),
    }
}

/// The request side: the GET is complete and forwarded.
pub proof fn lemma_requests1()
    ensures
        requests_sent(hist_bad().ci, hist_bad().uo, view_bad().reqs, None, pc()),
{
    crate::spec::sanity_m3::pos_stream_premises();
    lemma_o_get_no_body();
    lemma_get_no_close();
    let g = crate::spec::sanity::b_get_host();
    let o = serialize_request_head(o_get().head);
    let e = Seq::<u8>::empty();
    let bs = seq![g];
    let rs = seq![r_get()];
    let os = seq![o_get()];
    let ep = Seq::<Seq<u8>>::empty();
    let ps = seq![ep];
    assert(concat(Seq::<Seq<u8>>::empty()) =~= e);
    assert(bs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(bs) =~= g);
    assert(wire_messages(concat(bs), bs, rs, pc().head_limits, pc().body_limits));
    assert(proxy_maps(rs, os, pc()));
    assert(concat(ep) =~= e);
    assert(pieces_fit(rs, ps));
    let em = emits(os, ps, pc().body_limits);
    assert(em =~= seq![o]);
    assert(seq![o].drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(em) =~= o);
    assert(tail_ok(e, e, None, pc()));
    assert(hist_bad().ci =~= concat(bs) + e);
    assert(hist_bad().uo =~= concat(em) + e);
    assert(close_only_last(rs));
}

/// CLOSURE (F1, D-094), in general: in every state satisfying the frozen invariant in which a
/// completely forwarded request awaits its answer, a proxy-generated response is a 502.
pub proof fn closed_no_400_while_awaiting()
    ensures
        forall|h: ConnHist, v: ConnView, cfg: ConnConfigView|
            #[trigger] conn_inv(h, v, cfg) && awaiting_response(v) ==> (v.error matches Some(s) ==> s == 502),
{
    assert forall|h: ConnHist, v: ConnView, cfg: ConnConfigView|
        #[trigger] conn_inv(h, v, cfg) && awaiting_response(v) implies (v.error matches Some(s) ==> s == 502) by {
        let heads = started_heads(v);
        let (ubs, aps, cb) = choose|ubs: Seq<Seq<u8>>, aps: Seq<Seq<Seq<u8>>>, cb: Seq<u8>|
            #[trigger] answers_read(ubs, heads, v.answers, upstream_ended(h, v), cfg)
            && #[trigger] pieces_fit_answers(v.answers, aps)
            && #[trigger] rest_ok(v, heads, cb, cfg)
            && h.ui == concat(ubs) + v.ub
            && h.co == concat(emit_answers(heads, v.answers, aps, cfg)) + cb;
        assert(heads.len() == v.answers.len() + 1);
        assert(current_ok(v, heads[v.answers.len() as int], cb, cfg));
    }
}

/// No accepted request head starts with a NUL octet, whatever follows.
pub proof fn lemma_nul_never_head(ext: Seq<u8>)
    ensures
        !has_accepted_prefix(seq![0x00u8] + ext, pc().head_limits),
{
    let w = seq![0x00u8] + ext;
    if has_accepted_prefix(w, pc().head_limits) {
        let (n, head) = choose|n: int, head: RequestHead|
            0 <= n <= w.len() && #[trigger] accepts(w.subrange(0, n), head, pc().head_limits);
        crate::spec::sanity::lemma_head_shape(w.subrange(0, n), head);
        assert(w.subrange(0, n)[0] == w[0]);
        assert(w[0] == 0x00u8);
    }
}

/// CLOSURE (F1, formerly `witness_400_answers_forwarded_request`). The step ClientData(in_bad())
/// from the empty connection to (hist_bad(), view_bad()) still satisfies `hist_step`,
/// `close_justified` and `error_justified`, but the post-state no longer satisfies the frozen
/// `conn_inv` (D-094: no 400 once the outstanding request is completely forwarded), so no
/// implementation of `ConnectionCore::step` can take it.
pub proof fn closed_400_answers_forwarded_request()
    ensures
        hist_step(
            hist_start(),
            EventView::ClientData,
            in_bad(),
            crate::spec::sanity::b_get_host().len() as nat,
            Seq::empty(),
            hist_bad().uo,
            Seq::empty(),
            hist_bad().co,
            hist_bad(),
        ),
        close_justified(hist_start(), view_start(), EventView::ClientData, in_bad(), hist_bad(), view_bad(), rc()),
        error_justified(400, hist_start(), view_start(), EventView::ClientData, in_bad(), hist_bad(), rc()),
        awaiting_response(view_bad()),
        !conn_inv(hist_bad(), view_bad(), rc()),
{
    lemma_rc_wf();
    lemma_get_no_close();
    crate::spec::sanity_m3::pos_stream_premises();
    let g = crate::spec::sanity::b_get_host();
    let e = Seq::<u8>::empty();
    // hist_step
    assert(in_bad().subrange(0, g.len() as int) =~= g);
    assert(hist_bad().ci =~= hist_start().ci + in_bad().subrange(0, g.len() as int));
    assert(hist_bad().uo =~= hist_start().uo + hist_bad().uo.subrange(0, hist_bad().uo.len() as int));
    assert(hist_bad().co =~= hist_start().co + hist_bad().co.subrange(0, hist_bad().co.len() as int));
    assert(hist_bad().ui =~= hist_start().ui + e);
    assert(e.is_prefix_of(hist_bad().uo));
    assert(e.is_prefix_of(hist_bad().co));
    // nothing more can be accepted after the GET
    let bs = seq![g];
    assert(bs.drop_first() =~= Seq::<Seq<u8>>::empty());
    assert(concat(Seq::<Seq<u8>>::empty()) =~= e);
    assert(concat(bs) =~= g);
    assert(wire_messages(concat(bs), bs, seq![r_get()], pc().head_limits, pc().body_limits));
    assert forall|ext: Seq<u8>| !#[trigger] has_accepted_prefix(seq![0x00u8] + ext, pc().head_limits) by {
        lemma_nul_never_head(ext);
    }
    crate::proofs::m3_exec_machine::lemma_reject_head(pc(), bs, seq![r_get()], seq![0x00u8]);
    assert(hist_start().ci + in_bad() =~= concat(bs) + seq![0x00u8]);
    assert(nothing_more_accepted(hist_start().ci + in_bad(), hist_bad().ci.len(), pc()));
    assert(started_heads(view_start()) =~= Seq::<RequestHead>::empty());
    assert(!awaiting_response(view_start()));
    // the attack state is excluded
    let v = view_bad();
    assert(started_heads(v) =~= seq![crate::spec::sanity::m_get_host()]);
    assert(awaiting_response(v));
    closed_no_400_while_awaiting();
}

} // verus!
