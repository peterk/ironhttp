//! Message boundaries of a proxy state (M3 amendment, D-069 / D-070): no complete request
//! reaches into the request in progress, so `at_boundary` means "no request in progress"
//! (`thm_boundary_output`) and nothing follows a "close" request (`thm_close_is_final`).

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::body_contract::*;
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
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::m3_stream::*;
#[allow(unused_imports)]
use crate::proofs::m3_lenient_lines::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_machine::*;

verus! {

/// An empty request in progress has written nothing (an accepted head is not empty).
pub proof fn lemma_partial_empty(tail: Seq<u8>, partial: Seq<u8>, cfg: ProxyConfigView)
    requires
        partial_ok(tail, partial, cfg),
        tail.len() == 0,
    ensures
        partial.len() == 0,
{
    if !(tail.len() == 0 && partial.len() == 0) {
        let (hb, bb, head, pb) = choose|hb: Seq<u8>, bb: Seq<u8>, head: RequestHead, pb: Seq<u8>|
            tail == hb + bb && #[trigger] accepts(hb, head, cfg.head_limits) && #[trigger] body_in_progress(
                request_framing(head, cfg.body_limits),
                cfg.body_limits,
                bb,
                pb,
            ) && (transform_request_head(head, cfg) matches Some(h2) && partial == serialize_request_head(h2) + pb);
        lemma_head_shape(hb, head);
    }
}

/// Complete requests `bs`, then a request in progress `tail`: no run of complete requests
/// `p` within `concat(bs) + tail` is longer than `concat(bs)`.
pub proof fn lemma_no_request_in_tail(
    cfg: ProxyConfigView,
    bs: Seq<Seq<u8>>,
    reqs: Seq<Request>,
    tail: Seq<u8>,
    partial: Seq<u8>,
    p: Seq<u8>,
    bs2: Seq<Seq<u8>>,
    reqs2: Seq<Request>,
)
    requires
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits),
        partial_ok(tail, partial, cfg),
        wire_messages(p, bs2, reqs2, cfg.head_limits, cfg.body_limits),
        p.is_prefix_of(concat(bs) + tail),
    ensures
        p.len() <= concat(bs).len(),
{
    let hl = cfg.head_limits;
    let bl = cfg.body_limits;
    let a = concat(bs);
    let s = a + tail;
    if p.len() > a.len() {
        assert(tail.len() > 0);
        let (hb, bb, head, pb) = choose|hb: Seq<u8>, bb: Seq<u8>, head: RequestHead, pb: Seq<u8>|
            tail == hb + bb && #[trigger] accepts(hb, head, hl) && #[trigger] body_in_progress(
                request_framing(head, bl),
                bl,
                bb,
                pb,
            ) && (transform_request_head(head, cfg) matches Some(h2) && partial == serialize_request_head(h2) + pb);
        let f = request_framing(head, bl);
        match f {
            Framing::ContentLength(n) => {
                lemma_cl_incomplete(n, bl, bb);
            },
            _ => {},
        }
        assert(!has_complete_body_prefix(f, bl, bb));
        assert(pfx(a, p)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == p[i] by {
                assert(p[i] == s.subrange(0, p.len() as int)[i]);
            }
        }
        lemma_next_request(cfg, bs, reqs, p, bs2, reqs2);
        let k = bs.len() as int;
        let u = skip(p, a.len() as int);
        assert(pfx(u, tail)) by {
            assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i] == tail[i] by {
                assert(u[i] == p[a.len() + i]);
                assert(p[a.len() + i] == s.subrange(0, p.len() as int)[a.len() + i]);
            }
        }
        lemma_pfx_trans(bs2[k], u, tail);
        assert(pfx(hb, tail)) by {
            assert forall|i: int| 0 <= i < hb.len() implies #[trigger] hb[i] == tail[i] by {}
        }
        lemma_req_at(hl, bl, hb, head, bs2[k], reqs2[k], tail);
        assert(skip(tail, hb.len() as int) =~= bb);
    }
}

} // verus!
