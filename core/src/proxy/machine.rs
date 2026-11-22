//! The request-side proxy state machine (M3): `Proxy` implements the frozen trait
//! `spec::proxy_contract::RequestProxy`.
//!
//! State (exec fields; everything else is ghost and erased):
//!   cfg        a copy of the configuration (pseudonym octets and limits)
//!   phase      Head | Length | Chunked: what the next client octets are
//!   remaining  Length: body octets still to come (a counter, no octets)
//!   dec        Chunked: the M2 body decoder (constant-size state, holds no octets)
//!   close      the request in progress carries "close"
//!   closed     Rejected or Closed was answered; nothing more is consumed
//! No field holds client octets: a head is parsed in the caller's buffer and consumed only
//! when it is complete and accepted; Content-Length body octets are copied to `out` as they
//! are consumed; chunked content is written as one chunk per decoded piece in the same step
//! that consumes it.

use vstd::prelude::*;
use vstd::slice::slice_subrange;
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
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
#[allow(unused_imports)]
use crate::spec::stream::*;
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::m3_prefix::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_machine::*;
use crate::parse::types::*;
use crate::parse::head::parse_request_head;
use crate::body::decoder::Decoder;
use crate::body::serialize::serialize_chunk as emit_chunk;
use crate::proxy::helpers::push_lit;
use crate::proxy::transform::ProxyTransform;

verus! {

/// What the next client octets are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// The start of a request (its head).
    Head,
    /// A Content-Length body.
    Length,
    /// A chunked body.
    Chunked,
}

/// The request-side proxy.
pub struct Proxy {
    cfg: ProxyConfig,
    phase: Phase,
    remaining: u64,
    dec: Decoder,
    close: bool,
    closed: bool,
    /// Ghost: the complete requests consumed so far (octets, requests, forwarded requests,
    /// cutting of their content into the pieces written).
    bs: Ghost<Seq<Seq<u8>>>,
    reqs: Ghost<Seq<Request>>,
    outs: Ghost<Seq<Request>>,
    pieces: Ghost<Seq<Seq<Seq<u8>>>>,
    /// Ghost: the request in progress (body phases): head octets, body octets consumed, head,
    /// forwarded head, pieces of content written (chunked).
    hb: Ghost<Seq<u8>>,
    bb: Ghost<Seq<u8>>,
    head: Ghost<RequestHead>,
    h2: Ghost<RequestHead>,
    cur: Ghost<Seq<Seq<u8>>>,
}

/// The amplification factor 8 + pseudonym length.
pub open spec fn kf(c: ProxyConfigView) -> int {
    8 + c.pseudonym.len() as int
}

impl Proxy {
    pub closed spec fn cv(&self) -> ProxyConfigView {
        self.cfg.view()
    }

    pub closed spec fn tail(&self) -> Seq<u8> {
        if self.phase is Head {
            Seq::<u8>::empty()
        } else {
            self.hb@ + self.bb@
        }
    }

    pub closed spec fn pb(&self) -> Seq<u8> {
        if self.phase is Chunked {
            serialize_chunks(self.cur@)
        } else {
            self.bb@
        }
    }

    pub closed spec fn partial(&self) -> Seq<u8> {
        if self.phase is Head {
            Seq::<u8>::empty()
        } else {
            serialize_request_head(self.h2@) + self.pb()
        }
    }

    pub closed spec fn sent(&self) -> Seq<u8> {
        concat(emits(self.outs@, self.pieces@, self.cv().body_limits))
    }

    /// The complete requests.
    #[verifier::opaque]
    pub closed spec fn done_ok(&self) -> bool {
        let c = self.cv();
        &&& wire_messages(concat(self.bs@), self.bs@, self.reqs@, c.head_limits, c.body_limits)
        &&& proxy_maps(self.reqs@, self.outs@, c)
        &&& pieces_fit(self.reqs@, self.pieces@)
        &&& close_only_last(self.reqs@)
        &&& self.sent().len() <= kf(c) * concat(self.bs@).len()
        &&& !self.closed ==> forall|i: int| 0 <= i < self.reqs@.len() ==> !has_close(#[trigger] self.reqs@[i].head)
        &&& self.reqs@.len() >= 1 && has_close(self.reqs@.last().head) ==> self.phase is Head
    }

    /// The request in progress.
    #[verifier::opaque]
    pub closed spec fn body_ok(&self) -> bool {
        let c = self.cv();
        let bl = c.body_limits;
        let f = request_framing(self.head@, bl);
        self.phase is Head || {
            &&& accepts(self.hb@, self.head@, c.head_limits)
            &&& transform_request_head(self.head@, c) == Some(self.h2@)
            &&& self.close == has_close(self.head@)
            &&& serialize_request_head(self.h2@).len() <= kf(c) * self.hb@.len()
            &&& self.phase is Length ==> {
                &&& f == Framing::ContentLength((self.bb@.len() + self.remaining) as nat)
                &&& self.remaining > 0
            }
            &&& self.phase is Chunked ==> {
                &&& f == Framing::Chunked
                &&& self.dec.framing() == Framing::Chunked
                &&& self.dec.limits() == bl
                &&& self.dec.progress() == BodyProgress { consumed: self.bb@, data: concat(self.cur@) }
                &&& !self.closed ==> self.dec.inv() && !self.dec.finished()
                &&& !has_complete_body_prefix(f, bl, self.bb@)
                &&& can_still_complete(f, bl, self.bb@)
                &&& data_is_committed(f, bl, BodyProgress { consumed: self.bb@, data: concat(self.cur@) })
                &&& serialize_chunks(self.cur@).len() <= 6 * concat(self.cur@).len()
                &&& concat(self.cur@).len() <= self.bb@.len()
            }
        }
    }

    pub closed spec fn inv_impl(&self) -> bool {
        &&& proxy_config_wf(self.cv())
        &&& self.done_ok()
        &&& self.body_ok()
    }

    pub closed spec fn consumed_impl(&self) -> Seq<u8> {
        concat(self.bs@) + self.tail()
    }

    pub closed spec fn emitted_impl(&self) -> Seq<u8> {
        self.sent() + self.partial()
    }

    /// The complete requests consumed so far (for the M4 connection core).
    pub closed spec fn reqs_v(&self) -> Seq<Request> {
        self.reqs@
    }

    /// The head of the request in progress, if any (for the M4 connection core).
    pub closed spec fn cur_v(&self) -> Option<RequestHead> {
        if self.phase is Head {
            None
        } else {
            Some(self.head@)
        }
    }

    /// What the invariant gives: T5, the amplification bound, and "not ended by close"
    /// while open.
    proof fn lemma_inv_facts(&self)
        requires
            self.inv_impl(),
        ensures
            proxy_inv(self.consumed_impl(), self.emitted_impl(), self.cv()),
            self.emitted_impl().len() <= kf(self.cv()) * self.consumed_impl().len(),
            !self.closed ==> !ends_with_close(self.consumed_impl(), self.cv()),
    {
        reveal(Proxy::done_ok);
        reveal(Proxy::body_ok);
        let c = self.cv();
        let hl = c.head_limits;
        let bl = c.body_limits;
        let bs = self.bs@;
        let reqs = self.reqs@;
        let outs = self.outs@;
        let pieces = self.pieces@;
        let tail = self.tail();
        let partial = self.partial();
        let k = kf(c);
        if self.phase is Head {
            assert(partial_ok(tail, partial, c));
            assert(self.consumed_impl() =~= concat(bs));
            assert(self.emitted_impl() =~= self.sent());
            if !self.closed {
                lemma_not_ended(c, bs, reqs, tail, tail, tail, self.head@);
                assert(concat(bs) + tail =~= concat(bs));
            }
        } else {
            let f = request_framing(self.head@, bl);
            let hb = self.hb@;
            let bb = self.bb@;
            let pb = self.pb();
            if self.phase is Length {
                lemma_cl_incomplete((bb.len() + self.remaining) as nat, bl, bb);
                assert(body_in_progress(f, bl, bb, pb));
                lemma_amp_le(k, bb.len() as int, 1);
            } else {
                assert(pb == serialize_chunks(self.cur@));
                assert(body_in_progress(f, bl, bb, pb));
                lemma_amp_le(k, bb.len() as int, 6);
            }
            assert(accepts(hb, self.head@, hl));
            assert(partial_ok(tail, partial, c));
            lemma_amp_add(k, hb.len() as int, bb.len() as int, serialize_request_head(self.h2@).len() as int, pb.len() as int);
            lemma_amp_add(k, concat(bs).len() as int, (hb + bb).len() as int, self.sent().len() as int, partial.len() as int);
            if !self.closed {
                lemma_not_ended(c, bs, reqs, tail, hb, bb, self.head@);
            }
        }
        assert(wire_messages(concat(bs), bs, reqs, hl, bl));
        assert(proxy_maps(reqs, outs, c));
        assert(pieces_fit(reqs, pieces));
        assert(proxy_inv(self.consumed_impl(), self.emitted_impl(), c));
    }
}

/// The two states differ at most in the decoder.
pub closed spec fn same_but_dec(a: Proxy, b: Proxy) -> bool {
    &&& a.cfg == b.cfg
    &&& a.phase == b.phase
    &&& a.remaining == b.remaining
    &&& a.close == b.close
    &&& a.closed == b.closed
    &&& a.bs == b.bs
    &&& a.reqs == b.reqs
    &&& a.outs == b.outs
    &&& a.pieces == b.pieces
    &&& a.hb == b.hb
    &&& a.bb == b.bb
    &&& a.head == b.head
    &&& a.h2 == b.h2
    &&& a.cur == b.cur
}

/// "0" CRLF CRLF: the last chunk with no trailer section.
fn lit_last_chunk() -> (r: [u8; 5])
    ensures
        r@ == seq![0x30u8, CR, LF, CR, LF],
{
    let r: [u8; 5] = [0x30, 0x0D, 0x0A, 0x0D, 0x0A];
    assert(r@ =~= seq![0x30u8, CR, LF, CR, LF]);
    r
}

/// Appends "0" CRLF CRLF (kept out of the callers' proof context: no array there).
fn push_last_chunk(out: &mut Vec<u8>) -> (end: Ghost<Seq<u8>>)
    ensures
        end@ == seq![0x30u8, CR, LF, CR, LF],
        final(out)@ == old(out)@ + end@,
{
    let end = lit_last_chunk();
    push_lit(end.as_slice(), out);
    Ghost(end@)
}

/// `transform_request_head(h, c) == Some(h2)`, kept opaque so that the large
/// `request_acceptable` is not unfolded in the contexts that only pass it on.
#[verifier::opaque]
pub open spec fn head_maps(h: RequestHead, c: ProxyConfigView, h2: RequestHead) -> bool {
    transform_request_head(h, c) == Some(h2)
}

/// `proxy_request(r, c) == Some(o)`, kept opaque for the same reason.
#[verifier::opaque]
pub open spec fn req_maps(r: Request, c: ProxyConfigView, o: Request) -> bool {
    proxy_request(r, c) == Some(o)
}

/// The request forwarded for a head that maps to `h2`, and the framing they share.
pub proof fn lemma_head_maps_req(h: RequestHead, c: ProxyConfigView, h2: RequestHead, body: Seq<u8>, tr: Seq<Field>)
    requires
        head_maps(h, c, h2),
    ensures
        req_maps(
            Request { head: h, body: body, trailers: tr },
            c,
            Request { head: h2, body: body, trailers: Seq::<Field>::empty() },
        ),
        request_framing(h2, c.body_limits) == request_framing(h, c.body_limits),
{
    reveal(head_maps);
    reveal(req_maps);
    crate::theorems_m3::prove_thm_transform_framing();
}

pub proof fn lemma_req_maps(r: Request, c: ProxyConfigView, o: Request)
    requires
        proxy_request(r, c) == Some(o),
    ensures
        req_maps(r, c, o),
{
    reveal(req_maps);
}

/// The end of a chunked body: the complete request and what is written for it.
pub proof fn lemma_chunk_done(
    c: ProxyConfigView,
    hb: Seq<u8>,
    h: RequestHead,
    h2: RequestHead,
    bb2: Seq<u8>,
    cur: Seq<Seq<u8>>,
    dv: Seq<u8>,
    tv: Seq<Field>,
    end: Seq<u8>,
    bb: Seq<u8>,
    run: Seq<u8>,
)
    requires
        bb2 == bb + run,
        !has_complete_body_prefix(Framing::Chunked, c.body_limits, bb),
        proxy_config_wf(c),
        accepts(hb, h, c.head_limits),
        head_maps(h, c, h2),
        request_framing(h, c.body_limits) == Framing::Chunked,
        serialize_request_head(h2).len() <= kf(c) * hb.len(),
        wire_body(Framing::Chunked, c.body_limits, bb2, concat(cur.push(dv)), tv),
        serialize_chunks(cur).len() <= 6 * concat(cur).len(),
        end == seq![0x30u8, CR, LF, CR, LF],
    ensures
        wire_request(hb + bb2, Request { head: h, body: concat(cur.push(dv)), trailers: tv }, c.head_limits, c.body_limits),
        req_maps(
            Request { head: h, body: concat(cur.push(dv)), trailers: tv },
            c,
            Request { head: h2, body: concat(cur.push(dv)), trailers: Seq::<Field>::empty() },
        ),
        emit_request(
            Request { head: h2, body: concat(cur.push(dv)), trailers: Seq::<Field>::empty() },
            cur.push(dv),
            c.body_limits,
        ) == serialize_request_head(h2) + serialize_chunks(cur) + (serialize_chunk(dv) + end),
        emit_request(
            Request { head: h2, body: concat(cur.push(dv)), trailers: Seq::<Field>::empty() },
            cur.push(dv),
            c.body_limits,
        ).len() <= kf(c) * (hb + bb2).len(),
        run.len() > 0,
{
    let bl = c.body_limits;
    let cur2 = cur.push(dv);
    let body = concat(cur2);
    let rq = Request { head: h, body: body, trailers: tv };
    let o = Request { head: h2, body: body, trailers: Seq::<Field>::empty() };
    let sh = serialize_request_head(h2);
    lemma_serialize_chunks_push(cur, dv);
    lemma_concat_push(cur, dv);
    lemma_chunk_len(dv);
    lemma_chunked_body_len(bb2, body, tv, bl);
    lemma_wire_request_intro(hb, bb2, rq, c.head_limits, bl);
    lemma_head_maps_req(h, c, h2, body, tv);
    assert(request_framing(h2, bl) == request_framing(h, bl));
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(serialize_last_chunk(Seq::<Field>::empty()) =~= end);
    assert(emit_request(o, cur2, bl) =~= sh + serialize_chunks(cur) + (serialize_chunk(dv) + end));
    lemma_amp_le(kf(c), bb2.len() as int, 6);
    lemma_amp_add(kf(c), hb.len() as int, bb2.len() as int, sh.len() as int, (serialize_chunks(cur2) + end).len() as int);
    if run.len() == 0 {
        assert(bb2 =~= bb);
        assert(bb.subrange(0, bb.len() as int) =~= bb);
        assert(has_complete_body_prefix(Framing::Chunked, bl, bb));
    }
}

/// Everything `RequestProxy::step` promises, as one predicate over the states before and
/// after.
#[verifier::opaque]
pub open spec fn step_ok(pre: Proxy, post: Proxy, input: Seq<u8>, o0: Seq<u8>, o1: Seq<u8>, r: ProxyStep) -> bool {
    &&& post.inv()
    &&& post.config() == pre.config()
    &&& r.consumed <= input.len()
    &&& post.consumed() == pre.consumed() + input.subrange(0, r.consumed as int)
    &&& o0.is_prefix_of(o1)
    &&& post.emitted() == pre.emitted() + o1.subrange(o0.len() as int, o1.len() as int)
    &&& proxy_inv(post.consumed(), post.emitted(), post.config())
    &&& post.emitted().len() <= (8 + post.config().pseudonym.len()) * post.consumed().len()
    &&& post.closed() == !(r.status is NeedInput)
    &&& pre.closed() ==> r.consumed == 0 && o1 == o0 && r.status is Closed
    &&& !pre.closed() && r.status is Rejected ==> nothing_more_accepted(
        pre.consumed() + input,
        post.consumed().len(),
        post.config(),
    )
    &&& !pre.closed() && r.status is Closed ==> ends_with_close(post.consumed(), post.config())
    &&& ends_with_close(post.consumed(), post.config()) ==> post.closed()
    &&& r.status is NeedInput && r.consumed == 0 ==> input.len() < wait_bound(post.config())
    &&& r.status is NeedInput && r.consumed == 0 ==> waiting_is_justified(pre.consumed(), input, post.config())
}

/// How one step changes the requests (for the M4 connection core, which must stop at every
/// request boundary): nothing; or a head is consumed (exactly the consumed octets) and its body
/// starts; or a head without body is consumed (exactly the consumed octets) and the request is
/// complete; or the body of the request in progress completes.
#[verifier::opaque]
pub open spec fn shape_ok(pre: Proxy, post: Proxy, input: Seq<u8>, r: ProxyStep) -> bool {
    let hl = pre.config().head_limits;
    let n = r.consumed as int;
    let same = post.reqs_v() == pre.reqs_v() && post.cur_v() == pre.cur_v();
    let pushed = post.reqs_v().len() >= 1 && post.reqs_v() == pre.reqs_v().push(post.reqs_v().last());
    &&& r.status is Rejected ==> r.consumed == 0
    &&& r.consumed == 0 ==> same
    &&& pre.cur_v() is None && r.consumed > 0 ==> !same
    &&& {
        ||| same
        ||| pre.cur_v() is None && post.reqs_v() == pre.reqs_v() && post.cur_v() is Some && accepts(
            input.subrange(0, n),
            post.cur_v()->Some_0,
            hl,
        )
        ||| pre.cur_v() is None && post.cur_v() is None && pushed && accepts(input.subrange(0, n), post.reqs_v().last().head, hl)
        ||| pre.cur_v() is Some && post.cur_v() is None && pushed && post.reqs_v().last().head == pre.cur_v()->Some_0
    }
    &&& r.status is Closed && !pre.closed() ==> pushed && has_close(post.reqs_v().last().head) && post.cur_v() is None
    &&& r.status is NeedInput && pushed ==> !has_close(post.reqs_v().last().head)
}

impl Proxy {
    /// The request side as the M4 connection invariant names it (`requests_sent`).
    pub proof fn lemma_requests_sent(&self)
        requires
            self.inv(),
        ensures
            requests_sent(self.consumed(), self.emitted(), self.reqs_v(), self.cur_v(), self.config()),
    {
        reveal(Proxy::done_ok);
        reveal(Proxy::body_ok);
        let c = self.cv();
        let hl = c.head_limits;
        let bl = c.body_limits;
        let bs = self.bs@;
        let reqs = self.reqs@;
        let outs = self.outs@;
        let pieces = self.pieces@;
        let tail = self.tail();
        let partial = self.partial();
        if !(self.phase is Head) {
            let f = request_framing(self.head@, bl);
            let bb = self.bb@;
            let pb = self.pb();
            if self.phase is Length {
                lemma_cl_incomplete((bb.len() + self.remaining) as nat, bl, bb);
            } else {
                assert(pb == serialize_chunks(self.cur@));
            }
            assert(body_in_progress(f, bl, bb, pb));
            assert(accepts(self.hb@, self.head@, hl));
        }
        assert(tail_ok(tail, partial, self.cur_v(), c));
        assert(wire_messages(concat(bs), bs, reqs, hl, bl));
        assert(proxy_maps(reqs, outs, c));
        assert(pieces_fit(reqs, pieces));
    }

    /// `RequestProxy::new`, with the requests named: none.
    pub fn new_empty(cfg: &ProxyConfig) -> (p: Proxy)
        requires
            proxy_config_wf(cfg.view()),
        ensures
            p.inv(),
            p.config() == cfg.view(),
            p.consumed() == Seq::<u8>::empty(),
            p.emitted() == Seq::<u8>::empty(),
            !p.closed(),
            p.reqs_v() == Seq::<Request>::empty(),
            p.cur_v() is None,
    {
        let mut ps: Vec<u8> = Vec::new();
        push_lit(cfg.via_pseudonym.as_slice(), &mut ps);
        assert(ps@ =~= cfg.via_pseudonym@);
        let c = ProxyConfig {
            via_pseudonym: ps,
            head_limits: Limits {
                max_head_len: cfg.head_limits.max_head_len,
                max_fields: cfg.head_limits.max_fields,
                max_line_len: cfg.head_limits.max_line_len,
            },
            body_limits: BodyLimits {
                max_content_length: cfg.body_limits.max_content_length,
                max_trailer_len: cfg.body_limits.max_trailer_len,
                max_trailer_fields: cfg.body_limits.max_trailer_fields,
            },
        };
        let dec = Decoder::new(FramingExec::NoBody, &c.body_limits);
        let p = Proxy {
            cfg: c,
            phase: Phase::Head,
            remaining: 0,
            dec: dec,
            close: false,
            closed: false,
            bs: Ghost(Seq::empty()),
            reqs: Ghost(Seq::empty()),
            outs: Ghost(Seq::empty()),
            pieces: Ghost(Seq::empty()),
            hb: Ghost(Seq::empty()),
            bb: Ghost(Seq::empty()),
            head: Ghost(RequestHead { method: Seq::empty(), target: Seq::empty(), fields: Seq::empty() }),
            h2: Ghost(RequestHead { method: Seq::empty(), target: Seq::empty(), fields: Seq::empty() }),
            cur: Ghost(Seq::empty()),
        };
        proof {
            let e = Seq::<Seq<u8>>::empty();
            assert(concat(e) =~= Seq::<u8>::empty());
            assert(emits(p.outs@, p.pieces@, p.cv().body_limits) =~= e);
            assert(p.sent() =~= Seq::<u8>::empty());
            assert(wire_messages(concat(e), e, p.reqs@, p.cv().head_limits, p.cv().body_limits));
            assert(p.done_ok()) by {
                reveal(Proxy::done_ok);
            }
            assert(p.body_ok()) by {
                reveal(Proxy::body_ok);
            }
            assert(p.consumed_impl() =~= Seq::<u8>::empty());
            assert(p.emitted_impl() =~= Seq::<u8>::empty());
        }
        p
    }

    /// The request in progress is none (the proxy waits for a request head).
    pub fn in_head(&self) -> (b: bool)
        ensures
            b == (self.cur_v() is None),
    {
        match self.phase {
            Phase::Head => true,
            _ => false,
        }
    }

    /// `RequestProxy::step` with the additional guarantee `shape_ok`.
    pub fn step_shaped(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            old(self).inv(),
        ensures
            step_ok(*old(self), *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(*old(self), *final(self), input@, r),
    {
        if self.closed {
            let r = ProxyStep { consumed: 0, status: ProxyStatus::Closed };
            proof {
                reveal(step_ok);
                reveal(shape_ok);
                self.lemma_inv_facts();
                assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
                assert(self.consumed_impl() + input@.subrange(0, 0) =~= self.consumed_impl());
                assert(out@.subrange(out@.len() as int, out@.len() as int) =~= Seq::<u8>::empty());
                assert(self.emitted_impl() + out@.subrange(out@.len() as int, out@.len() as int)
                    =~= self.emitted_impl());
                assert(out@.is_prefix_of(out@)) by {
                    assert(out@.subrange(0, out@.len() as int) =~= out@);
                }
            }
            return r;
        }
        match self.phase {
            Phase::Head => self.step_head(input, out),
            Phase::Length => self.step_length(input, out),
            Phase::Chunked => self.step_chunked(input, out),
        }
    }
}

impl Proxy {
    /// Final checks of a step: the invariant gives T5, the bound and "not ended by close".
    proof fn lemma_step_ok(
        pre: Proxy,
        post: Proxy,
        input: Seq<u8>,
        o0: Seq<u8>,
        o1: Seq<u8>,
        delta: Seq<u8>,
        r: ProxyStep,
    )
        requires
            post.inv_impl(),
            post.cv() == pre.cv(),
            r.consumed <= input.len(),
            post.consumed_impl() == pre.consumed_impl() + input.subrange(0, r.consumed as int),
            o1 == o0 + delta,
            post.emitted_impl() == pre.emitted_impl() + delta,
            post.closed == !(r.status is NeedInput),
            !pre.closed,
            r.status is Rejected ==> nothing_more_accepted(
                pre.consumed_impl() + input,
                post.consumed_impl().len(),
                post.cv(),
            ),
            r.status is Closed ==> ends_with_close(post.consumed_impl(), post.cv()),
            r.status is NeedInput && r.consumed == 0 ==> input.len() < wait_bound(post.cv()),
            r.status is NeedInput && r.consumed == 0 ==> waiting_is_justified(pre.consumed_impl(), input, post.cv()),
        ensures
            step_ok(pre, post, input, o0, o1, r),
    {
        reveal(step_ok);
        post.lemma_inv_facts();
        assert(o0.is_prefix_of(o1)) by {
            assert(o1.subrange(0, o0.len() as int) =~= o0);
        }
        assert(o1.subrange(o0.len() as int, o1.len() as int) =~= delta);
    }
}

impl Proxy {
    proof fn lemma_done_ok_same(a: Proxy, b: Proxy)
        requires
            same_but_dec(a, b),
            a.done_ok(),
        ensures
            b.done_ok(),
            b.cv() == a.cv(),
            b.sent() == a.sent(),
            concat(b.bs@) == concat(a.bs@),
    {
        reveal(Proxy::done_ok);
    }
}

impl Proxy {
    proof fn lemma_chunk_facts(p: Proxy)
        requires
            p.inv_impl(),
            p.phase is Chunked,
        ensures
            proxy_config_wf(p.cv()),
            p.done_ok(),
            wire_messages(concat(p.bs@), p.bs@, p.reqs@, p.cv().head_limits, p.cv().body_limits),
            accepts(p.hb@, p.head@, p.cv().head_limits),
            head_maps(p.head@, p.cv(), p.h2@),
            request_framing(p.head@, p.cv().body_limits) == Framing::Chunked,
            !p.closed ==> p.dec.inv() && !p.dec.finished(),
            p.dec.framing() == Framing::Chunked,
            p.dec.limits() == p.cv().body_limits,
            p.close == has_close(p.head@),
            serialize_request_head(p.h2@).len() <= kf(p.cv()) * p.hb@.len(),
            p.dec.progress() == (BodyProgress { consumed: p.bb@, data: concat(p.cur@) }),
            serialize_chunks(p.cur@).len() <= 6 * concat(p.cur@).len(),
            !has_complete_body_prefix(Framing::Chunked, p.cv().body_limits, p.bb@),
            p.consumed_impl() == concat(p.bs@) + (p.hb@ + p.bb@),
            p.emitted_impl() == p.sent() + (serialize_request_head(p.h2@) + serialize_chunks(p.cur@)),
    {
        reveal(Proxy::done_ok);
        reveal(Proxy::body_ok);
        reveal(head_maps);
    }
}

impl Proxy {
    proof fn lemma_done_ok_transfer(a: Proxy, b: Proxy)
        requires
            a.done_ok(),
            a.cfg == b.cfg,
            a.bs == b.bs,
            a.reqs == b.reqs,
            a.outs == b.outs,
            a.pieces == b.pieces,
            a.closed ==> b.closed,
            !(b.phase is Head) ==> !(a.phase is Head) || !a.closed,
        ensures
            b.done_ok(),
            b.cv() == a.cv(),
            b.sent() == a.sent(),
    {
        reveal(Proxy::done_ok);
    }

    proof fn lemma_head_facts(p: Proxy)
        requires
            p.inv_impl(),
            p.phase is Head,
        ensures
            proxy_config_wf(p.cv()),
            wire_messages(concat(p.bs@), p.bs@, p.reqs@, p.cv().head_limits, p.cv().body_limits),
            p.consumed_impl() == concat(p.bs@),
            p.emitted_impl() == p.sent(),
    {
        reveal(Proxy::done_ok);
        assert(p.consumed_impl() =~= concat(p.bs@));
        assert(p.emitted_impl() =~= p.sent());
    }

    proof fn lemma_length_facts(p: Proxy)
        requires
            p.inv_impl(),
            p.phase is Length,
        ensures
            proxy_config_wf(p.cv()),
            p.done_ok(),
            accepts(p.hb@, p.head@, p.cv().head_limits),
            head_maps(p.head@, p.cv(), p.h2@),
            request_framing(p.head@, p.cv().body_limits) == Framing::ContentLength((p.bb@.len() + p.remaining) as nat),
            p.remaining > 0,
            p.close == has_close(p.head@),
            serialize_request_head(p.h2@).len() <= kf(p.cv()) * p.hb@.len(),
            p.consumed_impl() == concat(p.bs@) + (p.hb@ + p.bb@),
            p.emitted_impl() == p.sent() + (serialize_request_head(p.h2@) + p.bb@),
    {
        reveal(Proxy::body_ok);
        reveal(head_maps);
    }

    /// The phase is Head exactly at message boundaries.
    proof fn lemma_boundary_iff(p: Proxy)
        requires
            p.inv_impl(),
        ensures
            (p.phase is Head) == at_boundary(p.consumed_impl(), p.cv()),
    {
        let c = p.cv();
        if p.phase is Head {
            Proxy::lemma_head_facts(p);
            assert(proxy_maps(p.reqs@, p.outs@, c)) by {
                reveal(Proxy::done_ok);
            }
            assert(wire_messages(p.consumed_impl(), p.bs@, p.reqs@, c.head_limits, c.body_limits));
        } else if p.phase is Length {
            Proxy::lemma_length_facts(p);
            assert(wire_messages(concat(p.bs@), p.bs@, p.reqs@, c.head_limits, c.body_limits)) by {
                reveal(Proxy::done_ok);
            }
            lemma_cl_incomplete((p.bb@.len() + p.remaining) as nat, c.body_limits, p.bb@);
            lemma_not_boundary(c, p.bs@, p.reqs@, p.hb@, p.bb@, p.head@);
        } else {
            Proxy::lemma_chunk_facts(p);
            lemma_not_boundary(c, p.bs@, p.reqs@, p.hb@, p.bb@, p.head@);
        }
    }
}

impl RequestProxy for Proxy {
    closed spec fn inv(&self) -> bool {
        self.inv_impl()
    }

    closed spec fn config(&self) -> ProxyConfigView {
        self.cv()
    }

    closed spec fn consumed(&self) -> Seq<u8> {
        self.consumed_impl()
    }

    closed spec fn emitted(&self) -> Seq<u8> {
        self.emitted_impl()
    }

    closed spec fn closed(&self) -> bool {
        self.closed
    }

    fn idle(&self) -> (b: bool) {
        proof {
            Proxy::lemma_boundary_iff(*self);
        }
        match self.phase {
            Phase::Head => true,
            _ => false,
        }
    }

    fn new(cfg: &ProxyConfig) -> (p: Self) {
        Proxy::new_empty(cfg)
    }

    fn step(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep) {
        let r = self.step_shaped(input, out);
        proof {
            reveal(step_ok);
        }
        r
    }
}

impl Proxy {
    /// Records one more complete request `b` (forwarded as `o`, content cut into `ps`) and
    /// goes back to the Head phase; Closed if the request carries "close".
    #[verifier::spinoff_prover]
    fn complete(
        &mut self,
        Ghost(b): Ghost<Seq<u8>>,
        Ghost(r): Ghost<Request>,
        Ghost(o): Ghost<Request>,
        Ghost(ps): Ghost<Seq<Seq<u8>>>,
    ) -> (st: ProxyStatus)
        requires
            proxy_config_wf(old(self).cv()),
            old(self).done_ok(),
            !old(self).closed,
            wire_request(b, r, old(self).cv().head_limits, old(self).cv().body_limits),
            req_maps(r, old(self).cv(), o),
            concat(ps) == r.body,
            emit_request(o, ps, old(self).cv().body_limits).len() <= kf(old(self).cv()) * b.len(),
            old(self).close == has_close(r.head),
        ensures
            final(self).inv_impl(),
            final(self).cv() == old(self).cv(),
            final(self).consumed_impl() == concat(old(self).bs@) + b,
            final(self).emitted_impl() == old(self).sent() + emit_request(o, ps, old(self).cv().body_limits),
            final(self).closed == old(self).close,
            st is Closed <==> old(self).close,
            st is NeedInput <==> !old(self).close,
            st is Closed ==> ends_with_close(final(self).consumed_impl(), final(self).cv()),
            final(self).reqs@ == old(self).reqs@.push(r),
            final(self).phase is Head,
    {
        reveal(Proxy::done_ok);
        reveal(Proxy::body_ok);
        reveal(req_maps);
        let ghost c = self.cv();
        let ghost bs0 = self.bs@;
        let ghost reqs0 = self.reqs@;
        let ghost outs0 = self.outs@;
        let ghost pieces0 = self.pieces@;
        let ghost sent0 = self.sent();
        proof {
            lemma_append_request(c, bs0, reqs0, outs0, pieces0, b, r, o, ps);
            lemma_amp_add(kf(c), concat(bs0).len() as int, b.len() as int, sent0.len() as int, emit_request(o, ps, c.body_limits).len() as int);
        }
        self.bs = Ghost(bs0.push(b));
        self.reqs = Ghost(reqs0.push(r));
        self.outs = Ghost(outs0.push(o));
        self.pieces = Ghost(pieces0.push(ps));
        self.phase = Phase::Head;
        let st = if self.close {
            self.closed = true;
            ProxyStatus::Closed
        } else {
            ProxyStatus::NeedInput
        };
        proof {
            let reqs1 = self.reqs@;
            assert(reqs1.last() == r);
            assert(close_only_last(reqs1)) by {
                assert forall|i: int| 0 <= i < reqs1.len() - 1 implies !has_close(#[trigger] reqs1[i].head) by {
                    assert(reqs1[i] == reqs0[i]);
                }
            }
            assert forall|i: int| 0 <= i < reqs1.len() && !self.closed implies !has_close(#[trigger] reqs1[i].head) by {
                if i < reqs0.len() {
                    assert(reqs1[i] == reqs0[i]);
                }
            }
            assert(self.done_ok());
            assert(self.consumed_impl() =~= concat(bs0) + b);
            assert(self.emitted_impl() =~= sent0 + emit_request(o, ps, c.body_limits));
            if self.closed {
                assert(wire_messages(concat(self.bs@), self.bs@, reqs1, c.head_limits, c.body_limits));
                assert(ends_with_close(self.consumed_impl(), c));
            }
        }
        st
    }

    #[verifier::spinoff_prover]
    fn step_head(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            old(self).inv_impl(),
            !old(self).closed,
            old(self).phase is Head,
        ensures
            step_ok(*old(self), *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(*old(self), *final(self), input@, r),
    {
        let ghost pre = *self;
        let ghost o0 = out@;
        let ghost c = self.cv();
        let ghost hl = c.head_limits;
        let ghost bl = c.body_limits;
        let ghost a = concat(self.bs@);
        proof {
            Proxy::lemma_head_facts(pre);
        }
        let pr = parse_request_head(input, &self.cfg.head_limits);
        match pr {
            ParseResult::Incomplete => {
                let r = ProxyStep { consumed: 0, status: ProxyStatus::NeedInput };
                proof {
                    assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
                    assert(a + input@.subrange(0, 0) =~= a);
                    assert(o0 =~= o0 + Seq::<u8>::empty());
                    assert(pre.emitted_impl() =~= pre.emitted_impl() + Seq::<u8>::empty());
                    Proxy::lemma_boundary_iff(pre);
                    assert(waiting_is_justified(pre.consumed_impl(), input@, c));
                    reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, Seq::<u8>::empty(), r);
                }
                r
            },
            ParseResult::Reject => {
                self.closed = true;
                let r = ProxyStep { consumed: 0, status: ProxyStatus::Rejected };
                proof {
                    lemma_reject_head(c, pre.bs@, pre.reqs@, input@);
                    Proxy::lemma_done_ok_transfer(pre, *self);
                    assert(self.body_ok()) by {
                        reveal(Proxy::body_ok);
                    }
                    assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
                    assert(a + input@.subrange(0, 0) =~= a);
                    assert(o0 =~= o0 + Seq::<u8>::empty());
                    assert(pre.emitted_impl() =~= pre.emitted_impl() + Seq::<u8>::empty());
                    assert(self.consumed_impl() =~= a);
                    reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, Seq::<u8>::empty(), r);
                }
                r
            },
            ParseResult::Complete { head: hs, consumed: n } => {
                let ghost hb = input@.subrange(0, n as int);
                let ghost h = hs.view(input@);
                proof {
                    assert(accepts(hb, h, hl));
                    crate::theorems::lemma_wire_implies_valid(hb, h);
                    assert forall|i: int| 0 <= i < hs.fields@.len() implies (#[trigger] hs.fields@[i]).wf(
                        input@.len(),
                    ) by {
                        assert(hs.fields@[i].wf(n as nat));
                    }
                    assert(hs.wf(input@.len()));
                    assert(hb.is_prefix_of(input@)) by {
                        assert(input@.subrange(0, hb.len() as int) =~= hb);
                    }
                    lemma_pfx_of_is_prefix(hb, input@);
                }
                let v = ProxyTransform::transform_head_exec(&hs, input, &self.cfg, out);
                match v {
                    None => {
                        self.closed = true;
                        let r = ProxyStep { consumed: 0, status: ProxyStatus::Rejected };
                        proof {
                            lemma_reject_transform(c, pre.bs@, pre.reqs@, input@, hb, h);
                            Proxy::lemma_done_ok_transfer(pre, *self);
                            assert(self.body_ok()) by {
                                reveal(Proxy::body_ok);
                            }
                            assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
                            assert(a + input@.subrange(0, 0) =~= a);
                            assert(o0 =~= o0 + Seq::<u8>::empty());
                            assert(pre.emitted_impl() =~= pre.emitted_impl() + Seq::<u8>::empty());
                            assert(self.consumed_impl() =~= a);
                            reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, Seq::<u8>::empty(), r);
                        }
                        r
                    },
                    Some(verdict) => {
                        let ghost h2 = transform_request_head(h, c)->Some_0;
                        proof {
                            lemma_head_amp(c, hb, h, h2);
                            crate::theorems_m3::prove_thm_transform_framing();
                            assert(request_framing(h2, bl) == request_framing(h, bl));
                        }
                        self.close = verdict.close;
                        proof {
                            Proxy::lemma_done_ok_transfer(pre, *self);
                        }
                        self.r_head_accepted(Ghost(hb), Ghost(h), Ghost(h2), verdict.framing, input, n, Ghost(o0), Ghost(pre), out)
                    },
                }
            },
        }
    }

    /// The head `hb` (the first `n` octets of `input`) is accepted and its transform `h2` is
    /// written: complete a bodiless request, or start the body.
    #[verifier::spinoff_prover]
    fn r_head_accepted(
        &mut self,
        Ghost(hb): Ghost<Seq<u8>>,
        Ghost(h): Ghost<RequestHead>,
        Ghost(h2): Ghost<RequestHead>,
        framing: FramingExec,
        input: &[u8],
        n: usize,
        Ghost(o0): Ghost<Seq<u8>>,
        Ghost(pre): Ghost<Proxy>,
        out: &mut Vec<u8>,
    ) -> (r: ProxyStep)
        requires
            pre.inv_impl(),
            !pre.closed,
            pre.phase is Head,
            old(self).cfg == pre.cfg,
            old(self).done_ok() == pre.done_ok(),
            old(self).bs == pre.bs,
            old(self).reqs == pre.reqs,
            old(self).outs == pre.outs,
            old(self).pieces == pre.pieces,
            old(self).phase is Head,
            !old(self).closed,
            old(self).dec == pre.dec,
            n <= input@.len(),
            hb == input@.subrange(0, n as int),
            accepts(hb, h, pre.cv().head_limits),
            transform_request_head(h, pre.cv()) == Some(h2),
            framing.view() == request_framing(h, pre.cv().body_limits),
            request_framing(h2, pre.cv().body_limits) == request_framing(h, pre.cv().body_limits),
            old(self).close == has_close(h),
            old(out)@ == o0 + serialize_request_head(h2),
            serialize_request_head(h2).len() <= kf(pre.cv()) * hb.len(),
            hb.len() >= 14,
        ensures
            step_ok(pre, *final(self), input@, o0, final(out)@, r),
            shape_ok(pre, *final(self), input@, r),
    {
        let ghost c = pre.cv();
        let ghost bl = c.body_limits;
        let ghost a = concat(pre.bs@);
        let ghost sh = serialize_request_head(h2);
        proof {
            Proxy::lemma_head_facts(pre);
            assert(input@.subrange(0, n as int) == hb);
        }
        match framing {
            FramingExec::ContentLength(m) if m > 0 => {
                self.phase = Phase::Length;
                self.remaining = m;
                self.hb = Ghost(hb);
                self.bb = Ghost(Seq::empty());
                self.head = Ghost(h);
                self.h2 = Ghost(h2);
                let r = ProxyStep { consumed: n, status: ProxyStatus::NeedInput };
                proof {
                    assert(self.bb@.len() + self.remaining == m);
                    Proxy::lemma_done_ok_transfer(pre, *self);
                    assert(self.body_ok()) by {
                        reveal(Proxy::body_ok);
                    }
                    assert(self.consumed_impl() =~= a + hb);
                    assert(self.emitted_impl() =~= pre.sent() + sh);
                    reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, sh, r);
                }
                r
            },
            FramingExec::Chunked => {
                let d = Decoder::new(FramingExec::Chunked, &self.cfg.body_limits);
                self.dec = d;
                self.phase = Phase::Chunked;
                self.hb = Ghost(hb);
                self.bb = Ghost(Seq::empty());
                self.head = Ghost(h);
                self.h2 = Ghost(h2);
                self.cur = Ghost(Seq::empty());
                let r = ProxyStep { consumed: n, status: ProxyStatus::NeedInput };
                proof {
                    lemma_chunked_start(bl);
                    let e = Seq::<Seq<u8>>::empty();
                    assert(concat(e) =~= Seq::<u8>::empty());
                    assert(serialize_chunks(e) =~= Seq::<u8>::empty());
                    assert(progress_start() == BodyProgress { consumed: self.bb@, data: concat(self.cur@) });
                    Proxy::lemma_done_ok_transfer(pre, *self);
                    assert(self.body_ok()) by {
                        reveal(Proxy::body_ok);
                    }
                    assert(self.consumed_impl() =~= a + hb);
                    assert(self.emitted_impl() =~= pre.sent() + sh);
                    reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, sh, r);
                }
                r
            },
            FramingExec::Invalid => {
                proof {
                    assert(false);
                }
                ProxyStep { consumed: 0, status: ProxyStatus::Rejected }
            },
            _ => {
                // NoBody or Content-Length 0: the request is complete with its head.
                let ghost e = Seq::<u8>::empty();
                let ghost rq = Request { head: h, body: e, trailers: Seq::<Field>::empty() };
                let ghost o = Request { head: h2, body: e, trailers: Seq::<Field>::empty() };
                let ghost ps = Seq::<Seq<u8>>::empty();
                proof {
                    assert(hb =~= hb + e);
                    assert(wire_body(request_framing(h, bl), bl, e, e, Seq::<Field>::empty()));
                    lemma_wire_request_intro(hb, e, rq, c.head_limits, bl);
                    assert(wire_request(hb, rq, c.head_limits, bl));
                    assert(concat(ps) =~= e);
                    assert(serialize_body(request_framing(h2, bl), ps, o.trailers) =~= e);
                    assert(emit_request(o, ps, bl) =~= sh);
                    lemma_req_maps(rq, c, o);
                }
                let st = self.complete(Ghost(hb), Ghost(rq), Ghost(o), Ghost(ps));
                let r = ProxyStep { consumed: n, status: st };
                proof {
                    reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, sh, r);
                }
                r
            },
        }
    }

    #[verifier::spinoff_prover]
    fn step_length(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            old(self).inv_impl(),
            !old(self).closed,
            old(self).phase is Length,
        ensures
            step_ok(*old(self), *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(*old(self), *final(self), input@, r),
    {
        let ghost pre = *self;
        let ghost o0 = out@;
        let ghost c = self.cv();
        let ghost bl = c.body_limits;
        let ghost a = concat(self.bs@);
        let ghost hb = self.hb@;
        let ghost bb = self.bb@;
        let ghost h = self.head@;
        let ghost h2 = self.h2@;
        let ghost sh = serialize_request_head(h2);
        let ghost m = bb.len() + self.remaining;
        proof {
            Proxy::lemma_length_facts(pre);
            assert(pre.consumed_impl() =~= a + (hb + bb));
            assert(pre.emitted_impl() =~= pre.sent() + (sh + bb));
        }
        let avail = input.len();
        if avail == 0 {
            let r = ProxyStep { consumed: 0, status: ProxyStatus::NeedInput };
            proof {
                assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
                assert(pre.consumed_impl() + input@.subrange(0, 0) =~= pre.consumed_impl());
                assert(o0 =~= o0 + Seq::<u8>::empty());
                assert(pre.emitted_impl() =~= pre.emitted_impl() + Seq::<u8>::empty());
                reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, Seq::<u8>::empty(), r);
            }
            return r;
        }
        let take: usize = if self.remaining >= avail as u64 {
            avail
        } else {
            self.remaining as usize
        };
        let ghost run = input@.subrange(0, take as int);
        let data = slice_subrange(input, 0, take);
        push_lit(data, out);
        self.remaining = self.remaining - take as u64;
        let ghost bb2 = bb + run;
        self.bb = Ghost(bb2);
        if self.remaining == 0 {
            let ghost rq = Request { head: h, body: bb2, trailers: Seq::<Field>::empty() };
            let ghost o = Request { head: h2, body: bb2, trailers: Seq::<Field>::empty() };
            let ghost ps = seq![bb2];
            proof {
                lemma_head_maps_req(h, c, h2, bb2, Seq::<Field>::empty());
                assert(request_framing(h2, bl) == request_framing(h, bl));
                assert(wire_body(request_framing(h, bl), bl, bb2, bb2, Seq::<Field>::empty()));
                lemma_wire_request_intro(hb, bb2, rq, c.head_limits, bl);
                lemma_concat_one(bb2);
                assert(emit_request(o, ps, bl) == sh + bb2);
                lemma_amp_le(kf(c), bb2.len() as int, 1);
                lemma_amp_add(kf(c), hb.len() as int, bb2.len() as int, sh.len() as int, bb2.len() as int);
            }
            proof {
                Proxy::lemma_done_ok_transfer(pre, *self);
            }
            let st = self.complete(Ghost(hb + bb2), Ghost(rq), Ghost(o), Ghost(ps));
            let r = ProxyStep { consumed: take, status: st };
            proof {
                assert(self.consumed_impl() =~= pre.consumed_impl() + input@.subrange(0, take as int));
                assert(out@ =~= o0 + run);
                assert(self.emitted_impl() =~= pre.emitted_impl() + run);
                reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, run, r);
            }
            r
        } else {
            let r = ProxyStep { consumed: take, status: ProxyStatus::NeedInput };
            proof {
                assert(self.bb@.len() + self.remaining == m);
                Proxy::lemma_done_ok_transfer(pre, *self);
                assert(self.body_ok()) by {
                    reveal(Proxy::body_ok);
                }
                assert(self.consumed_impl() =~= pre.consumed_impl() + input@.subrange(0, take as int));
                assert(out@ =~= o0 + run);
                assert(self.emitted_impl() =~= pre.emitted_impl() + run);
                reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, run, r);
            }
            r
        }
    }

    fn step_chunked(&mut self, input: &[u8], out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            old(self).inv_impl(),
            !old(self).closed,
            old(self).phase is Chunked,
        ensures
            step_ok(*old(self), *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(*old(self), *final(self), input@, r),
    {
        let ghost pre = *self;
        proof {
            Proxy::lemma_chunk_facts(pre);
        }
        let res = self.dec.decode(input);
        match res.status {
            StepStatus::Reject => self.chunk_reject(input, &res, Ghost(pre), out),
            StepStatus::NeedMore => self.chunk_more(input, &res, Ghost(pre), out),
            StepStatus::Done { .. } => self.chunk_done(input, &res, Ghost(pre), out),
        }
    }

    #[verifier::spinoff_prover]
    fn chunk_reject(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Proxy>, out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            pre.inv_impl(),
            !pre.closed,
            pre.phase is Chunked,
            same_but_dec(pre, *old(self)),
            old(self).dec.inv(),
            old(self).dec.framing() == Framing::Chunked,
            old(self).dec.limits() == pre.cv().body_limits,
            decode_step_ok(Framing::Chunked, pre.cv().body_limits, pre.dec.progress(), input@, *res),
            old(self).dec.progress() == advance(pre.dec.progress(), input@, res.view(input@)),
            old(self).dec.finished() == !(res.status is NeedMore),
            res.status is Reject,
        ensures
            step_ok(pre, *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(pre, *final(self), input@, r),
    {
        let ghost o0 = out@;
        let ghost c = pre.cv();
        let ghost bl = c.body_limits;
        let ghost a = concat(pre.bs@);
        let ghost hb = pre.hb@;
        let ghost bb = pre.bb@;
        let ghost h = pre.head@;
        let ghost h2 = pre.h2@;
        let ghost cur = pre.cur@;
        let ghost sh = serialize_request_head(h2);
        let ghost pg = pre.dec.progress();
        let ghost rv = res.view(input@);
        let ghost post = advance(pg, input@, rv);
        proof {
            Proxy::lemma_chunk_facts(pre);
            assert(pre.consumed_impl() =~= a + (hb + bb));
            assert(pre.emitted_impl() =~= pre.sent() + (sh + serialize_chunks(cur)));
        }
        self.closed = true;
        let r = ProxyStep { consumed: 0, status: ProxyStatus::Rejected };
        proof {
            assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(post == pg) by {
                assert(post.consumed =~= pg.consumed);
                assert(post.data =~= pg.data);
            }
            assert forall|ext: Seq<u8>|
                !#[trigger] has_complete_body_prefix(request_framing(h, bl), bl, bb + input@ + ext) by {
                assert(!has_complete_body_prefix(Framing::Chunked, bl, pg.consumed + input@ + ext));
            }
            lemma_reject_body(c, pre.bs@, pre.reqs@, hb, bb, h, input@);
            assert(pre.consumed_impl() + input@ =~= a + (hb + bb) + input@);
            Proxy::lemma_done_ok_transfer(pre, *self);
            assert(self.body_ok()) by {
                reveal(Proxy::body_ok);
            }
            assert(self.consumed_impl() =~= pre.consumed_impl());
            assert(pre.consumed_impl() + input@.subrange(0, 0) =~= pre.consumed_impl());
            assert(o0 =~= o0 + Seq::<u8>::empty());
            assert(pre.emitted_impl() =~= pre.emitted_impl() + Seq::<u8>::empty());
            reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, Seq::<u8>::empty(), r);
        }
        r
    }

    #[verifier::spinoff_prover]
    fn chunk_more(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Proxy>, out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            pre.inv_impl(),
            !pre.closed,
            pre.phase is Chunked,
            same_but_dec(pre, *old(self)),
            old(self).dec.inv(),
            old(self).dec.framing() == Framing::Chunked,
            old(self).dec.limits() == pre.cv().body_limits,
            decode_step_ok(Framing::Chunked, pre.cv().body_limits, pre.dec.progress(), input@, *res),
            old(self).dec.progress() == advance(pre.dec.progress(), input@, res.view(input@)),
            old(self).dec.finished() == !(res.status is NeedMore),
            res.status is NeedMore,
        ensures
            step_ok(pre, *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(pre, *final(self), input@, r),
    {
        let ghost o0 = out@;
        let ghost c = pre.cv();
        let ghost bl = c.body_limits;
        let ghost a = concat(pre.bs@);
        let ghost hb = pre.hb@;
        let ghost bb = pre.bb@;
        let ghost h = pre.head@;
        let ghost h2 = pre.h2@;
        let ghost cur = pre.cur@;
        let ghost sh = serialize_request_head(h2);
        let ghost pg = pre.dec.progress();
        let ghost rv = res.view(input@);
        let ghost post = advance(pg, input@, rv);
        proof {
            Proxy::lemma_chunk_facts(pre);
            assert(pre.consumed_impl() =~= a + (hb + bb));
            assert(pre.emitted_impl() =~= pre.sent() + (sh + serialize_chunks(cur)));
        }
        let cn = res.consumed;
        let ds = slice_subrange(input, res.data.start, res.data.end);
        let ghost dv = ds@;
        let ghost run = input@.subrange(0, cn as int);
        emit_chunk(ds, out);
        let ghost cur2 = cur.push(dv);
        self.bb = Ghost(bb + run);
        self.cur = Ghost(cur2);
        let r = ProxyStep { consumed: cn, status: ProxyStatus::NeedInput };
        proof {
            lemma_serialize_chunks_push(cur, dv);
            lemma_concat_push(cur, dv);
            lemma_chunk_len(dv);
            assert(post == BodyProgress { consumed: bb + run, data: concat(cur2) });
            if cn == 0 {
                let hl = c.head_limits;
                assert(pg.consumed == bb);
                assert(!has_complete_body_prefix(Framing::Chunked, bl, bb + input@));
                assert(wire_messages(concat(pre.bs@), pre.bs@, pre.reqs@, hl, bl));
                assert(accepts(hb, h, hl));
                assert(pre.consumed_impl() == concat(pre.bs@) + hb + bb) by {
                    assert(a + (hb + bb) =~= a + hb + bb);
                }
                assert(waiting_is_justified(pre.consumed_impl(), input@, c));
            }
            Proxy::lemma_done_ok_transfer(pre, *self);
            assert(self.body_ok()) by {
                reveal(Proxy::body_ok);
            }
            assert(self.consumed_impl() =~= pre.consumed_impl() + run);
            let delta = serialize_chunk(dv);
            assert(self.emitted_impl() =~= pre.emitted_impl() + delta);
            reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, delta, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    fn chunk_done(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Proxy>, out: &mut Vec<u8>) -> (r: ProxyStep)
        requires
            pre.inv_impl(),
            !pre.closed,
            pre.phase is Chunked,
            same_but_dec(pre, *old(self)),
            old(self).dec.inv(),
            old(self).dec.framing() == Framing::Chunked,
            old(self).dec.limits() == pre.cv().body_limits,
            res.consumed <= input@.len(),
            res.data.wf(res.consumed as nat),
            res.view(input@).status is Done,
            wire_body(
                Framing::Chunked,
                pre.cv().body_limits,
                advance(pre.dec.progress(), input@, res.view(input@)).consumed,
                advance(pre.dec.progress(), input@, res.view(input@)).data,
                res.view(input@).status->Done_trailers,
            ),
            old(self).dec.progress() == advance(pre.dec.progress(), input@, res.view(input@)),
            old(self).dec.finished() == !(res.status is NeedMore),
            res.status is Done,
        ensures
            step_ok(pre, *final(self), input@, old(out)@, final(out)@, r),
            shape_ok(pre, *final(self), input@, r),
    {
        proof {
            Proxy::lemma_chunk_facts(pre);
            Proxy::lemma_done_ok_same(pre, *self);
        }
        let ghost o0 = out@;
        let ghost c = pre.cv();
        let ghost bl = c.body_limits;
        let ghost a = concat(pre.bs@);
        let ghost hb = pre.hb@;
        let ghost bb = pre.bb@;
        let ghost h = pre.head@;
        let ghost h2 = pre.h2@;
        let ghost cur = pre.cur@;
        let ghost sh = serialize_request_head(h2);
        let ghost pg = pre.dec.progress();
        let ghost rv = res.view(input@);
        let ghost post = advance(pg, input@, rv);
        proof {
            assert(pre.consumed_impl() =~= a + (hb + bb));
            assert(pre.emitted_impl() =~= pre.sent() + (sh + serialize_chunks(cur)));
        }
        let cn = res.consumed;
        let ds = slice_subrange(input, res.data.start, res.data.end);
        let ghost dv = ds@;
        let ghost run = input@.subrange(0, cn as int);
        let ghost tv = rv.status->Done_trailers;
        emit_chunk(ds, out);
        let ghost mid = out@;
        let Ghost(end) = push_last_chunk(out);
        let ghost cur2 = cur.push(dv);
        let ghost bb2 = bb + run;
        let ghost body = concat(cur2);
        let ghost rq = Request { head: h, body: body, trailers: tv };
        let ghost o = Request { head: h2, body: body, trailers: Seq::<Field>::empty() };
        proof {
            lemma_concat_push(cur, dv);
            assert(post == BodyProgress { consumed: bb2, data: body });
            lemma_chunk_done(c, hb, h, h2, bb2, cur, dv, tv, end, bb, run);
            assert(cn > 0);
        }
        let st = self.complete(Ghost(hb + bb2), Ghost(rq), Ghost(o), Ghost(cur2));
        let r = ProxyStep { consumed: cn, status: st };
        proof {
            assert(r.consumed > 0);
            assert(!(r.status is Rejected));
            let delta = serialize_chunk(dv) + end;
            assert(out@ =~= o0 + delta);
            assert(self.consumed_impl() =~= pre.consumed_impl() + run);
            assert(self.emitted_impl() =~= pre.emitted_impl() + delta);
            reveal(shape_ok);
                    Proxy::lemma_step_ok(pre, *self, input@, o0, out@, delta, r);
        }
        r
    }
}

} // verus!
