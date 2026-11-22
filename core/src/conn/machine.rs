//! The connection core (M4): `Conn` implements the frozen trait `ConnectionCore`
//! (spec/conn_contract.rs).
//!
//! Exec state (everything else is ghost and erased):
//!   cfg          a copy of the configuration
//!   req          the M3 request side (`Proxy`), driven one request at a time
//!   rphase       Idle | Head | Length | Chunked | Until: what the next upstream octets are
//!                (Idle: no request outstanding)
//!   remaining    Length: body octets still to come (a counter)
//!   taken        Until: body octets consumed so far (a counter, for the content limit)
//!   dec          Chunked: the M2 body decoder (constant-size state)
//!   ninterim     interim heads of the answer in progress forwarded so far
//!   info         method facts and "close" of the outstanding request
//!   close_after  the final head in progress requires closing after the answer (`closes_after`)
//!   early        the final head of the answer in progress was consumed while its request was
//!                still in progress (D-096): the exchange closes when the answer completes
//!   ceof         the client stream has ended
//!   closed       the connection is closed
//! No field holds client or upstream octets: heads are parsed in the caller's buffers and
//! consumed only when complete and accepted; body octets are written as they are consumed.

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
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
#[allow(unused_imports)]
use crate::spec::connection::*;
use crate::spec::conn_contract::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
#[allow(unused_imports)]
use crate::proofs::m3_prefix::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_machine::*;
#[allow(unused_imports)]
use crate::proofs::m4_error::*;
#[allow(unused_imports)]
use crate::proofs::m4_head::*;
#[allow(unused_imports)]
use crate::proofs::m4_exec_conn::*;
#[allow(unused_imports)]
use crate::proofs::m4_exec_hope::*;
use crate::parse::types::*;
use crate::body::decoder::Decoder;
use crate::parse::head::parse_request_head;
use crate::body::serialize::serialize_chunk as emit_chunk;
use crate::proxy::helpers::push_lit;
use crate::proxy::machine::*;
use crate::proxy::transform::expect_bad_exec;
use crate::conn::resp_transform::*;
use crate::conn::resp_head::RespHeadParser;

verus! {

/// What the next upstream octets are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RPhase {
    /// No request outstanding: upstream octets are unsolicited.
    Idle,
    /// A response head (interim or final) of the answer in progress.
    Head,
    /// A Content-Length body.
    Length,
    /// A chunked body.
    Chunked,
    /// A body delimited by the end of the upstream stream.
    Until,
}

/// The connection core.
pub struct Conn {
    cfg: ConnConfig,
    req: Proxy,
    rphase: RPhase,
    remaining: u64,
    taken: u64,
    dec: Decoder,
    ninterim: usize,
    info: ReqInfo,
    close_after: bool,
    early: bool,
    ceof: bool,
    closed: bool,
    /// Ghost: the upstream octets consumed and the client octets written; the upstream end.
    ui: Ghost<Seq<u8>>,
    co: Ghost<Seq<u8>>,
    ueof: Ghost<bool>,
    /// Ghost: the complete answers, their octets and the cutting of their content.
    answers: Ghost<Seq<Answer>>,
    ubs: Ghost<Seq<Seq<u8>>>,
    aps: Ghost<Seq<Seq<Seq<u8>>>>,
    /// Ghost: the answer in progress: interim octets and heads, final head octets and head,
    /// body octets consumed, pieces of content and octets written for them; the generated
    /// response; the client octets written for the exchange in progress.
    ib: Ghost<Seq<u8>>,
    interim: Ghost<Seq<ResponseHead>>,
    hb: Ghost<Seq<u8>>,
    fin: Ghost<Option<ResponseHead>>,
    bb: Ghost<Seq<u8>>,
    pcs: Ghost<Seq<Seq<u8>>>,
    pb: Ghost<Seq<u8>>,
    error: Ghost<Option<nat>>,
    cb: Ghost<Seq<u8>>,
}

impl Conn {
    pub closed spec fn config_c(&self) -> ConnConfigView {
        self.cfg.view()
    }

    pub closed spec fn hist_c(&self) -> ConnHist {
        ConnHist {
            ci: self.req.consumed(),
            uo: self.req.emitted(),
            ui: self.ui@,
            co: self.co@,
            ueof: self.ueof@,
            ceof: self.ceof,
        }
    }

    pub closed spec fn view_c(&self) -> ConnView {
        ConnView {
            reqs: self.req.reqs_v(),
            cur: self.req.cur_v(),
            early: self.early,
            answers: self.answers@,
            ub: self.ib@ + self.hb@ + self.bb@,
            interim: self.interim@,
            fin: self.fin@,
            bb: self.bb@,
            error: self.error@,
        }
    }

    pub closed spec fn closed_c(&self) -> bool {
        self.closed
    }

    pub closed spec fn kc(&self) -> int {
        8 + self.cfg.view().proxy.pseudonym.len() as int
    }

    pub closed spec fn heads_c(&self) -> Seq<RequestHead> {
        started_heads(self.view_c())
    }

    /// The outstanding request (meaningful when one is).
    pub closed spec fn req_c(&self) -> RequestHead {
        self.heads_c()[self.answers@.len() as int]
    }

    pub closed spec fn rf_c(&self) -> RespFraming {
        response_framing(self.req_c().method, self.fin@->Some_0, self.cfg.view().resp_body_limits)
    }

    #[verifier::opaque]
    pub closed spec fn base_ok(&self) -> bool {
        let c = self.cfg.view();
        &&& conn_config_wf(c)
        &&& self.req.inv()
        &&& self.req.config() == c.proxy
        &&& self.req.emitted().len() <= self.kc() * self.req.consumed().len()
    }

    /// The complete answers and the two output histories.
    #[verifier::opaque]
    pub closed spec fn done_ok(&self) -> bool {
        let c = self.cfg.view();
        let v = self.view_c();
        let heads = self.heads_c();
        &&& answers_read(self.ubs@, heads, self.answers@, upstream_ended(self.hist_c(), v), c)
        &&& pieces_fit_answers(self.answers@, self.aps@)
        &&& self.ui@ == concat(self.ubs@) + v.ub
        &&& self.co@ == concat(emit_answers(heads, self.answers@, self.aps@, c)) + self.cb@
        &&& self.error@ matches Some(s) ==> is_error_status(s)
        &&& self.answers@.len() <= heads.len() <= self.answers@.len() + 1
        // D-104: conn_inv (g).
        &&& no_gd_before_last(heads, c.proxy.body_limits)
    }

    /// The exchange in progress.
    #[verifier::opaque]
    pub closed spec fn cur_ok(&self) -> bool {
        let c = self.cfg.view();
        let heads = self.heads_c();
        let k = self.answers@.len();
        let rhl = c.resp_head_limits;
        if self.rphase is Idle {
            &&& heads.len() == k
            &&& self.ib@.len() == 0 && self.hb@.len() == 0 && self.bb@.len() == 0 && self.pb@.len() == 0
            &&& self.interim@.len() == 0 && self.fin@ is None
            &&& self.cb@ == error_octets(self.error@)
            &&& self.error@ matches Some(s) ==> s == 400 || s == 417
            &&& self.early ==> k >= 1
        } else {
            let req = self.req_c();
            &&& heads.len() == k + 1
            &&& self.info.matches(req)
            &&& self.info.matches_gd(req, c.proxy.body_limits)
            &&& wire_interims(self.ib@, self.interim@, rhl)
            &&& interims_ok(req.method, self.interim@, c)
            &&& self.ninterim == self.interim@.len()
            &&& if self.rphase is Head {
                &&& self.fin@ is None && self.hb@.len() == 0 && self.bb@.len() == 0 && self.pb@.len() == 0
                &&& self.cb@ == emit_interims(req, self.interim@, c) + error_octets(self.error@)
                &&& !self.early
                // D-094: a 502, or a 400 while the request is still in progress.
                &&& self.error@ matches Some(s) ==> s == 502 || (s == 400 && self.req.cur_v() is Some)
            } else {
                let f = self.fin@->Some_0;
                &&& self.fin@ is Some
                &&& self.error@ is None
                &&& resp_accepts(self.hb@, f, rhl)
                &&& is_final_status(f.status)
                &&& response_acceptable(req.method, f, c)
                &&& self.close_after == closes_after(req, f, c)
                &&& self.cb@ == emit_interims(req, self.interim@, c) + serialize_response_head(forward_response_head(req, f, c))
                    + self.pb@
            }
        }
    }

    /// The body in progress.
    #[verifier::opaque]
    pub closed spec fn body_ok(&self) -> bool {
        let rbl = self.cfg.view().resp_body_limits;
        let rf = self.rf_c();
        let bb = self.bb@;
        match self.rphase {
            RPhase::Length => {
                &&& rf == RespFraming::ContentLength((bb.len() + self.remaining) as nat)
                &&& self.remaining > 0
                &&& self.pb@ == bb
            },
            RPhase::Chunked => {
                &&& rf == RespFraming::Chunked
                &&& self.dec.framing() == Framing::Chunked
                &&& self.dec.limits() == rbl
                &&& self.dec.progress() == (BodyProgress { consumed: bb, data: concat(self.pcs@) })
                &&& !self.closed ==> self.dec.inv() && !self.dec.finished()
                &&& self.pb@ == serialize_chunks(self.pcs@)
                &&& !has_complete_body_prefix(Framing::Chunked, rbl, bb)
                &&& can_still_complete(Framing::Chunked, rbl, bb)
                &&& data_is_committed(Framing::Chunked, rbl, BodyProgress { consumed: bb, data: concat(self.pcs@) })
                &&& self.pb@.len() <= 6 * concat(self.pcs@).len()
                &&& concat(self.pcs@).len() <= bb.len()
            },
            RPhase::Until => {
                &&& rf == RespFraming::UntilClose
                &&& self.taken == bb.len()
                &&& bb.len() <= rbl.max_content_length
                &&& self.pb@ == serialize_chunks(self.pcs@)
                &&& concat(self.pcs@) == bb
                &&& self.pb@.len() <= 6 * bb.len()
            },
            _ => true,
        }
    }

    /// Facts of an open connection, and the output bound.
    #[verifier::opaque]
    pub closed spec fn open_ok(&self) -> bool {
        let v = self.view_c();
        let k = self.kc();
        &&& self.co@.len() <= k * self.ui@.len() + 73
        &&& !self.closed ==> {
            &&& !self.ueof@
            &&& self.error@ is None
            &&& !(self.ceof && !awaiting_response(v))
            &&& !exchange_closes(v, self.cfg.view())
            &&& self.req.closed() ==> awaiting_response(v) && v.reqs.len() >= 1 && has_close(v.reqs.last().head)
            &&& self.co@.len() + k * self.bb@.len() <= k * self.ui@.len() + self.pb@.len()
            &&& self.pb@.len() <= 6 * self.bb@.len()
        }
    }

    pub closed spec fn inv_c(&self) -> bool {
        &&& self.base_ok()
        &&& self.done_ok()
        &&& self.cur_ok()
        &&& self.body_ok()
        &&& self.open_ok()
    }

    /// The phase says whether a request is outstanding.
    proof fn lemma_phase(&self)
        requires
            self.done_ok(),
            self.cur_ok(),
        ensures
            (self.rphase is Idle) == !outstanding(self.view_c()),
            !(self.rphase is Idle) ==> cur_req(self.view_c()) == self.req_c(),
            self.heads_c() == started_heads(self.view_c()),
    {
        reveal(Conn::done_ok);
        reveal(Conn::cur_ok);
    }

    /// What the invariant gives: `conn_inv` and the output bounds.
    proof fn lemma_inv(&self)
        requires
            self.inv_c(),
        ensures
            conn_inv(self.hist_c(), self.view_c(), self.config_c()),
            self.hist_c().uo.len() <= self.kc() * self.hist_c().ci.len(),
            self.hist_c().co.len() <= self.kc() * self.hist_c().ui.len() + 73,
            self.kc() >= 8,
            !self.closed ==> !exchange_closes(self.view_c(), self.config_c()),
            !self.closed ==> !(self.hist_c().ceof && !awaiting_response(self.view_c())),
            !self.closed ==> self.view_c().error is None,
            !self.closed ==> !self.ueof@,
            self.view_c().error is Some ==> self.closed,
    {
        reveal(Conn::base_ok);
        reveal(Conn::done_ok);
        reveal(Conn::cur_ok);
        reveal(Conn::body_ok);
        reveal(Conn::open_ok);
        reveal(no_gd_before_last);
        let c = self.cfg.view();
        let v = self.view_c();
        let h = self.hist_c();
        let heads = started_heads(v);
        let rbl = c.resp_body_limits;
        self.req.lemma_requests_sent();
        assert(requests_sent(h.ci, h.uo, v.reqs, v.cur, c.proxy));
        if !(self.rphase is Idle) {
            let req = heads[v.answers.len() as int];
            if !(self.rphase is Head) {
                let f = self.fin@->Some_0;
                let rf = response_framing(req.method, f, rbl);
                let bb = self.bb@;
                let pb = self.pb@;
                match self.rphase {
                    RPhase::Length => {
                        assert(resp_body_in_progress(rf, rbl, bb, pb));
                    },
                    RPhase::Chunked => {
                        assert(body_in_progress(Framing::Chunked, rbl, bb, pb));
                        assert(resp_body_in_progress(rf, rbl, bb, pb));
                    },
                    _ => {
                        assert(resp_body_in_progress(rf, rbl, bb, pb));
                    },
                }
            }
            assert(v.ub == self.ib@ + self.hb@ + v.bb);
            assert(current_ok(v, req, self.cb@, c));
        } else {
            assert(v.ub =~= Seq::<u8>::empty());
        }
        assert(rest_ok(v, heads, self.cb@, c));
        assert(answers_read(self.ubs@, heads, v.answers, upstream_ended(h, v), c));
        assert(pieces_fit_answers(v.answers, self.aps@));
    }
}

/// Everything `ConnectionCore::step` promises, as one predicate over the states before and after.
#[verifier::opaque]
pub open spec fn step_ens(
    pre: Conn,
    post: Conn,
    ev: ConnEvent,
    input: Seq<u8>,
    up0: Seq<u8>,
    up1: Seq<u8>,
    cl0: Seq<u8>,
    cl1: Seq<u8>,
    r: ConnStep,
) -> bool {
    let oh = pre.hist_c();
    let ov = pre.view_c();
    let nh = post.hist_c();
    let nv = post.view_c();
    let c = post.config_c();
    let e = ev.view();
    &&& post.inv_c()
    &&& post.config_c() == pre.config_c()
    &&& hist_step(oh, e, input, r.consumed as nat, up0, up1, cl0, cl1, nh)
    &&& conn_inv(nh, nv, c)
    &&& nh.uo.len() <= (8 + c.proxy.pseudonym.len()) * nh.ci.len()
    &&& nh.co.len() <= (8 + c.proxy.pseudonym.len()) * nh.ui.len() + 73
    &&& post.closed_c() == r.close
    &&& pre.closed_c() ==> r.close && r.consumed == 0 && up1 == up0 && cl1 == cl0 && nv == ov
    &&& !pre.closed_c() && r.close ==> close_justified(oh, ov, e, input, nh, nv, c)
    &&& exchange_closes(nv, c) ==> r.close
    &&& ev is UpstreamEof ==> r.close
    &&& nh.ceof && !awaiting_response(nv) ==> r.close
    &&& !pre.closed_c() && ev is ClientEof ==> (r.close <==> !awaiting_response(ov))
    &&& ev is UpstreamData && !outstanding(nv) && r.consumed < input.len() ==> r.close
    &&& nv.error != ov.error ==> ov.error is None && (nv.error matches Some(s) && error_justified(s, oh, ov, e, input, nh, c))
    &&& nv.error is Some ==> r.close
    &&& !pre.closed_c() && r.close && (ev is UpstreamData || ev is UpstreamEof) && outstanding(nv) && nv.fin is None
        ==> nv.error is Some
    &&& !pre.closed_c() && r.close && ev is ClientData && nv.fin is None ==> nv.error is Some
    &&& !pre.closed_c() && r.close && ev is ClientData && ov.cur is None && !awaiting_response(ov) && expect_head(
        input,
        c.proxy.head_limits,
    ) ==> nv.error == Some(417nat)
    &&& !pre.closed_c() && ev is UpstreamEof && outstanding(ov) && (ov.fin matches Some(f) && response_framing(
        cur_req(ov).method,
        f,
        pre.config_c().resp_body_limits,
    ) is UntilClose) ==> nv.answers.len() == ov.answers.len() + 1
    &&& !pre.closed_c() && ev is ClientData && r.consumed == 0 && !r.close && input.len() > 0 ==> awaiting_response(ov)
        || (input.len() < wait_bound(c.proxy) && waiting_is_justified(oh.ci, input, c.proxy))
    &&& !pre.closed_c() && ev is UpstreamData && r.consumed == 0 && !r.close && input.len() > 0
        ==> resp_waiting_justified(ov, input, c)
    &&& r.want_client_read == (!r.close && !nh.ceof && !awaiting_response(nv))
    &&& view_mono(ov, nv)
}

/// Step ensures (vi) and (vii): complete requests and answers are only appended (D-098); `early`
/// is set exactly when a final head is consumed while the request is in progress (D-096).
#[verifier::opaque]
pub open spec fn view_mono(ov: ConnView, nv: ConnView) -> bool {
    &&& ov.reqs.is_prefix_of(nv.reqs)
    &&& ov.answers.is_prefix_of(nv.answers)
    &&& nv.early == (ov.early || (ov.cur is Some && ov.fin is None && nv.fin is Some))
}

/// `view_mono` from the exec state: each of the two sequences is unchanged or grows by one.
proof fn lemma_mono(pre: Conn, post: Conn)
    requires
        post.req.reqs_v() == pre.req.reqs_v() || post.req.reqs_v() == pre.req.reqs_v().push(post.req.reqs_v().last()),
        post.answers@ == pre.answers@ || post.answers@ == pre.answers@.push(post.answers@.last()),
        post.early == (pre.early || (pre.req.cur_v() is Some && pre.fin@ is None && post.fin@ is Some)),
    ensures
        view_mono(pre.view_c(), post.view_c()),
{
    reveal(view_mono);
    lemma_prefix_refl(pre.req.reqs_v());
    lemma_prefix_refl(pre.answers@);
    if post.req.reqs_v() != pre.req.reqs_v() {
        lemma_prefix_push(pre.req.reqs_v(), post.req.reqs_v().last());
    }
    if post.answers@ != pre.answers@ {
        lemma_prefix_push(pre.answers@, post.answers@.last());
    }
}

pub proof fn lemma_prefix_refl<A>(s: Seq<A>)
    ensures
        s.is_prefix_of(s),
{
    assert(s =~= s.subrange(0, s.len() as int));
}

pub proof fn lemma_prefix_push<A>(s: Seq<A>, x: A)
    ensures
        s.is_prefix_of(s.push(x)),
{
    assert(s =~= s.push(x).subrange(0, s.len() as int));
}

pub proof fn lemma_empty_sub(s: Seq<u8>)
    ensures
        s.subrange(0, 0) =~= Seq::<u8>::empty(),
        s.subrange(s.len() as int, s.len() as int) =~= Seq::<u8>::empty(),
        s.is_prefix_of(s),
        s + Seq::<u8>::empty() =~= s,
{
    assert(s.subrange(0, s.len() as int) =~= s);
}

impl Conn {
    /// A step on a closed connection: nothing happens (but the end-of-stream flags of the
    /// history are recorded).
    #[verifier::spinoff_prover]
    fn t_closed(&mut self, ev: ConnEvent, input: &[u8], out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            old(self).closed,
        ensures
            step_ens(*old(self), *final(self), ev, input@, out_upstream@, out_upstream@, out_client@, out_client@, r),
    {
        let ghost pre = *self;
        if let ConnEvent::ClientEof = ev {
            self.ceof = true;
        }
        if let ConnEvent::UpstreamEof = ev {
            self.ueof = Ghost(true);
        }
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(out_client@);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            assert(self.view_c() == pre.view_c());
            assert(self.heads_c() == pre.heads_c());
            if !upstream_ended(pre.hist_c(), pre.view_c()) {
                lemma_answers_read_end(
                    self.ubs@,
                    self.heads_c(),
                    self.answers@,
                    upstream_ended(self.hist_c(), self.view_c()),
                    self.cfg.view(),
                );
            }
            assert(self.inv_c());
            self.lemma_inv();
        }
        r
    }
}

impl Conn {
    fn new_c(cfg: &ConnConfig) -> (c: Conn)
        requires
            conn_config_wf(cfg.view()),
        ensures
            c.inv_c(),
            c.config_c() == cfg.view(),
            c.hist_c() == hist_start(),
            c.view_c() == view_start(),
            !c.closed_c(),
    {
        let mut ps: Vec<u8> = Vec::new();
        push_lit(cfg.proxy.via_pseudonym.as_slice(), &mut ps);
        assert(ps@ =~= cfg.proxy.via_pseudonym@);
        let pc = ProxyConfig {
            via_pseudonym: ps,
            head_limits: Limits {
                max_head_len: cfg.proxy.head_limits.max_head_len,
                max_fields: cfg.proxy.head_limits.max_fields,
                max_line_len: cfg.proxy.head_limits.max_line_len,
            },
            body_limits: BodyLimits {
                max_content_length: cfg.proxy.body_limits.max_content_length,
                max_trailer_len: cfg.proxy.body_limits.max_trailer_len,
                max_trailer_fields: cfg.proxy.body_limits.max_trailer_fields,
            },
        };
        let c2 = ConnConfig {
            proxy: pc,
            resp_head_limits: Limits {
                max_head_len: cfg.resp_head_limits.max_head_len,
                max_fields: cfg.resp_head_limits.max_fields,
                max_line_len: cfg.resp_head_limits.max_line_len,
            },
            resp_body_limits: BodyLimits {
                max_content_length: cfg.resp_body_limits.max_content_length,
                max_trailer_len: cfg.resp_body_limits.max_trailer_len,
                max_trailer_fields: cfg.resp_body_limits.max_trailer_fields,
            },
            max_interim: cfg.max_interim,
        };
        assert(c2.view() == cfg.view());
        let req = Proxy::new_empty(&c2.proxy);
        let dec = Decoder::new(FramingExec::NoBody, &c2.resp_body_limits);
        let c = Conn {
            cfg: c2,
            req: req,
            rphase: RPhase::Idle,
            remaining: 0,
            taken: 0,
            dec: dec,
            ninterim: 0,
            info: ReqInfo { is_head: false, is_connect: false, close: false, gd: false },
            close_after: false,
            early: false,
            ceof: false,
            closed: false,
            ui: Ghost(Seq::empty()),
            co: Ghost(Seq::empty()),
            ueof: Ghost(false),
            answers: Ghost(Seq::empty()),
            ubs: Ghost(Seq::empty()),
            aps: Ghost(Seq::empty()),
            ib: Ghost(Seq::empty()),
            interim: Ghost(Seq::empty()),
            hb: Ghost(Seq::empty()),
            fin: Ghost(None),
            bb: Ghost(Seq::empty()),
            pcs: Ghost(Seq::empty()),
            pb: Ghost(Seq::empty()),
            error: Ghost(None),
            cb: Ghost(Seq::empty()),
        };
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            let e = Seq::<Seq<u8>>::empty();
            assert(concat(e) =~= Seq::<u8>::empty());
            assert(c.view_c() =~= view_start());
            assert(c.heads_c() =~= Seq::<RequestHead>::empty());
            assert(emit_answers(c.heads_c(), c.answers@, c.aps@, c.cfg.view()) =~= e);
            assert(c.ui@ =~= concat(c.ubs@) + c.view_c().ub);
            assert(c.co@ =~= concat(emit_answers(c.heads_c(), c.answers@, c.aps@, c.cfg.view())) + c.cb@);
            assert(c.cb@ =~= error_octets(c.error@));
            assert(c.hist_c() =~= hist_start());
            reveal(no_gd_before_last);
            assert(c.inv_c());
        }
        c
    }

    /// The client stream ends: close, unless the proxy waits for the answer to a completely
    /// forwarded request (RFC 9112 §9.6).
    #[verifier::spinoff_prover]
    fn t_client_eof(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::ClientEof, input@, out_upstream@, out_upstream@, out_client@,
                out_client@, r),
    {
        let ghost pre = *self;
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            pre.lemma_phase();
        }
        let waiting = !matches!(self.rphase, RPhase::Idle) && self.req.in_head();
        assert(waiting == awaiting_response(pre.view_c()));
        self.ceof = true;
        if !waiting {
            self.closed = true;
        }
        let r = ConnStep { consumed: 0, close: !waiting, want_client_read: false };
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            reveal(Conn::base_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(out_client@);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            assert(self.view_c() == pre.view_c());
            assert(self.heads_c() == pre.heads_c());
            assert(self.inv_c());
            self.lemma_inv();
        }
        r
    }
}

/// "0" CRLF CRLF: the last chunk with no trailer section.
fn lit_end_chunk() -> (r: [u8; 5])
    ensures
        r@ == serialize_last_chunk(Seq::<Field>::empty()),
{
    let r: [u8; 5] = [0x30, 0x0D, 0x0A, 0x0D, 0x0A];
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
    assert(r@ =~= serialize_last_chunk(Seq::<Field>::empty()));
    r
}

pub proof fn lemma_error_len(s: nat)
    requires
        is_error_status(s),
    ensures
        error_response(s).len() <= 73,
{
    lemma_error_head(s, Limits { max_head_len: 73, max_fields: 2, max_line_len: 31 });
}

/// `no_gd_before_last` carries over to a state with the same started requests.
proof fn lemma_gd_carry(pre: Conn, post: Conn)
    requires
        pre.done_ok(),
        post.heads_c() == pre.heads_c(),
        post.cfg == pre.cfg,
    ensures
        no_gd_before_last(post.heads_c(), post.config_c().proxy.body_limits),
{
    reveal(Conn::done_ok);
}

/// conn_inv (g) (D-104): no started request follows a GET/DELETE with content.
#[verifier::opaque]
pub open spec fn no_gd_before_last(heads: Seq<RequestHead>, bl: BodyLimits) -> bool {
    forall|i: int| 0 <= i < heads.len() - 1 ==> !content_on_get_delete(#[trigger] heads[i], bl)
}

impl Conn {
    pub fn awaiting(&self) -> (b: bool)
        requires
            self.done_ok(),
            self.cur_ok(),
        ensures
            b == awaiting_response(self.view_c()),
    {
        proof {
            self.lemma_phase();
        }
        !matches!(self.rphase, RPhase::Idle) && self.req.in_head()
    }

    /// The answer in progress is complete: its octets `u`, the answer `a`, the content pieces
    /// `ps`; the client octets written for it are already appended (`co` ends with its emitted
    /// spelling). Record it and go back to Idle.
    fn complete_answer(&mut self, Ghost(u): Ghost<Seq<u8>>, Ghost(a): Ghost<Answer>, Ghost(ps): Ghost<Seq<Seq<u8>>>)
        requires
            old(self).base_ok(),
            answers_read(old(self).ubs@, old(self).heads_c(), old(self).answers@, false, old(self).config_c()),
            pieces_fit_answers(old(self).answers@, old(self).aps@),
            old(self).heads_c().len() == old(self).answers@.len() + 1,
            old(self).ui@ == concat(old(self).ubs@) + u,
            old(self).co@ == concat(emit_answers(old(self).heads_c(), old(self).answers@, old(self).aps@, old(self).config_c()))
                + emit_answer(old(self).req_c(), a, ps, old(self).config_c()),
            wire_answer(u, old(self).req_c().method, a, old(self).config_c().resp_head_limits,
                old(self).config_c().resp_body_limits, old(self).ueof@),
            answer_ok(old(self).req_c().method, a, old(self).config_c()),
            concat(ps) == a.response.body,
            old(self).error@ is None,
            no_gd_before_last(old(self).heads_c(), old(self).config_c().proxy.body_limits),
        ensures
            final(self).base_ok(),
            final(self).done_ok(),
            final(self).cur_ok(),
            final(self).body_ok(),
            final(self).rphase is Idle,
            final(self).req == old(self).req,
            final(self).cfg == old(self).cfg,
            final(self).closed == old(self).closed,
            final(self).ceof == old(self).ceof,
            final(self).ueof == old(self).ueof,
            final(self).ui == old(self).ui,
            final(self).co == old(self).co,
            final(self).close_after == old(self).close_after,
            final(self).early == old(self).early,
            final(self).fin@ is None,
            final(self).error@ is None,
            final(self).bb@.len() == 0,
            final(self).pb@.len() == 0,
            final(self).answers@ == old(self).answers@.push(a),
            final(self).heads_c() == old(self).heads_c(),
            final(self).hist_c() == old(self).hist_c(),
            final(self).view_c().cur == old(self).view_c().cur,
            !outstanding(final(self).view_c()),
    {
        let ghost pre = *self;
        let ghost c = self.cfg.view();
        let ghost heads = self.heads_c();
        proof {
            lemma_answer_push(pre.ubs@, heads, pre.answers@, pre.aps@, u, a, ps, pre.ueof@, c);
        }
        self.answers = Ghost(pre.answers@.push(a));
        self.ubs = Ghost(pre.ubs@.push(u));
        self.aps = Ghost(pre.aps@.push(ps));
        self.ib = Ghost(Seq::empty());
        self.interim = Ghost(Seq::empty());
        self.hb = Ghost(Seq::empty());
        self.fin = Ghost(None);
        self.bb = Ghost(Seq::empty());
        self.pcs = Ghost(Seq::empty());
        self.pb = Ghost(Seq::empty());
        self.cb = Ghost(Seq::empty());
        self.rphase = RPhase::Idle;
        self.ninterim = 0;
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            assert(self.heads_c() == heads);
            assert(self.view_c().ub =~= Seq::<u8>::empty());
            assert(self.ui@ =~= concat(self.ubs@) + self.view_c().ub);
            assert(self.co@ =~= concat(emit_answers(heads, self.answers@, self.aps@, c)) + self.cb@);
            assert(self.cb@ =~= error_octets(self.error@));
            assert(upstream_ended(self.hist_c(), self.view_c()) == pre.ueof@);
        }
    }

    /// A step that changes nothing and does not close.
    #[verifier::spinoff_prover]
    fn t_noop(&mut self, ev: ConnEvent, input: &[u8], out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            ev is ClientData || ev is UpstreamData,
            ev is UpstreamData && input@.len() > 0 ==> outstanding(old(self).view_c()) && resp_waiting_justified(
                old(self).view_c(),
                input@,
                old(self).config_c(),
            ),
            ev is ClientData && input@.len() > 0 ==> awaiting_response(old(self).view_c()) || (input@.len() < wait_bound(
                old(self).config_c().proxy,
            ) && waiting_is_justified(old(self).hist_c().ci, input@, old(self).config_c().proxy)),
        ensures
            step_ens(*old(self), *final(self), ev, input@, out_upstream@, out_upstream@, out_client@, out_client@, r),
    {
        let ghost pre = *self;
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
        }
        let w = !self.ceof && !self.awaiting();
        let r = ConnStep { consumed: 0, close: false, want_client_read: w };
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(out_client@);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            self.lemma_inv();
        }
        r
    }

    /// Upstream octets while no request is outstanding: unsolicited, close (P-4).
    #[verifier::spinoff_prover]
    fn t_unsolicited(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            !outstanding(old(self).view_c()),
            input@.len() > 0,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@, out_client@,
                out_client@, r),
    {
        let ghost pre = *self;
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(out_client@);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            assert(self.view_c() == pre.view_c());
            assert(self.heads_c() == pre.heads_c());
            assert(self.inv_c());
            self.lemma_inv();
        }
        r
    }

}

impl Conn {
    /// The upstream stream ends: close. Before the final head: 502. During a close-delimited
    /// body: the answer is complete (the last chunk is written). Otherwise: just close.
    fn t_upstream_eof(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamEof, input@, out_upstream@, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        match self.rphase {
            RPhase::Head => self.eof_head(input, out_upstream, out_client),
            RPhase::Until => self.eof_until(input, out_upstream, out_client),
            _ => {
                let r = self.eof_plain(input, out_upstream, out_client);
                proof {
                    lemma_empty_sub(out_client@);
                }
                r
            },
        }
    }

    #[verifier::spinoff_prover]
    fn eof_plain(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            !(old(self).rphase is Head),
            !(old(self).rphase is Until),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamEof, input@, out_upstream@, out_upstream@, out_client@,
                out_client@, r),
    {
        let ghost pre = *self;
        let ghost c = self.cfg.view();
        self.ueof = Ghost(true);
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            pre.lemma_phase();
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(out_client@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            assert(self.view_c() == pre.view_c());
            assert(self.heads_c() == pre.heads_c());
            lemma_answers_read_end(self.ubs@, self.heads_c(), self.answers@, upstream_ended(self.hist_c(), self.view_c()), c);
            assert(self.inv_c());
            self.lemma_inv();
        }
        r
    }

    #[verifier::spinoff_prover]
    fn eof_head(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamEof, input@, out_upstream@, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        self.ueof = Ghost(true);
        emit_error(502, out_client);
        let ghost err = error_response(502);
        self.co = Ghost(pre.co@ + err);
        self.cb = Ghost(pre.cb@ + err);
        self.error = Ghost(Some(502));
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::open_ok);
            pre.lemma_phase();
            assert(pre.error@ is None);
            assert(pre.cb@ =~= emit_interims(pre.req_c(), pre.interim@, c));
            lemma_error_len(502);
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= err);
            assert(self.heads_c() == pre.heads_c());
            assert(self.req_c() == pre.req_c());
            assert(self.cb@ =~= emit_interims(pre.req_c(), pre.interim@, c) + error_octets(self.error@));
            assert(self.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + self.cb@);
            assert(self.view_c().ub == pre.view_c().ub);
            lemma_answers_read_end(self.ubs@, self.heads_c(), self.answers@, upstream_ended(self.hist_c(), self.view_c()), c);
            assert(self.done_ok());
            assert(self.cur_ok());
        }
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            assert(self.base_ok());
            assert(self.body_ok());
            assert(self.open_ok());
        }
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            lemma_empty_sub(pre.ui@);
            self.lemma_inv();
            assert(self.view_c().error != pre.view_c().error);
            assert(error_justified(502, pre.hist_c(), pre.view_c(), ConnEvent::UpstreamEof.view(), input@, self.hist_c(), c));
        }
        r
    }

    #[verifier::spinoff_prover]
    fn eof_until(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Until,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamEof, input@, out_upstream@, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        self.ueof = Ghost(true);
        let end = lit_end_chunk();
        push_lit(end.as_slice(), out_client);
        let ghost req = pre.req_c();
        let ghost f = pre.fin@->Some_0;
        let ghost a = Answer {
            interim: pre.interim@,
            response: Response { head: f, body: pre.bb@, trailers: Seq::<Field>::empty() },
        };
        let ghost u = pre.ib@ + pre.hb@ + pre.bb@;
        self.co = Ghost(pre.co@ + end@);
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::body_ok);
            pre.lemma_phase();
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= end@);
            assert(wire_resp_body(pre.rf_c(), c.resp_body_limits, pre.bb@, pre.bb@, Seq::<Field>::empty(), true));
            assert(wire_answer(u, req.method, a, c.resp_head_limits, c.resp_body_limits, true));
            assert(emit_answer(req, a, pre.pcs@, c) =~= pre.cb@ + end@);
            assert(self.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + emit_answer(req, a, pre.pcs@, c));
            assert(self.heads_c() == pre.heads_c());
            assert(self.req_c() == req);
            assert(upstream_ended(pre.hist_c(), pre.view_c()) == false);
            assert(self.ui@ == concat(self.ubs@) + u);
        }
        self.complete_answer(Ghost(u), Ghost(a), Ghost(pre.pcs@));
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(Conn::open_ok);
            reveal(Conn::body_ok);
            assert(pre.co@.len() <= pre.kc() * pre.ui@.len()) by {
                assert(pre.pb@.len() <= 6 * pre.bb@.len());
                assert(pre.kc() >= 8);
                lemma_amp_le(pre.kc(), pre.bb@.len() as int, 6);
            }
            assert(self.kc() == pre.kc());
            assert(self.open_ok());
            assert(self.body_ok());
        }
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            lemma_empty_sub(pre.ui@);
            self.lemma_inv();
            pre.lemma_phase();
        }
        r
    }
}

/// The common conclusions of an upstream-data step that keeps the request side, the end
/// flags and the generated response unchanged.
#[verifier::spinoff_prover]
proof fn lemma_up_ens(pre: Conn, post: Conn, input: Seq<u8>, up: Seq<u8>, cl0: Seq<u8>, cl1: Seq<u8>, r: ConnStep)
    requires
        pre.inv_c(),
        !pre.closed,
        post.inv_c(),
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.ceof == pre.ceof,
        post.ueof == pre.ueof,
        post.error == pre.error,
        r.consumed <= input.len(),
        post.ui@ == pre.ui@ + input.subrange(0, r.consumed as int),
        cl0.is_prefix_of(cl1),
        post.co@ == pre.co@ + cl1.subrange(cl0.len() as int, cl1.len() as int),
        post.closed == r.close,
        r.close ==> close_justified(
            pre.hist_c(),
            pre.view_c(),
            EventView::UpstreamData,
            input,
            post.hist_c(),
            post.view_c(),
            post.config_c(),
        ),
        !outstanding(post.view_c()) && r.consumed < input.len() ==> r.close,
        r.close && outstanding(post.view_c()) ==> post.view_c().fin is Some,
        r.consumed == 0 && !r.close && input.len() > 0 ==> resp_waiting_justified(pre.view_c(), input, pre.config_c()),
        r.want_client_read == (!r.close && !post.ceof && !awaiting_response(post.view_c())),
        post.answers@ == pre.answers@ || post.answers@ == pre.answers@.push(post.answers@.last()),
        post.early == (pre.early || (pre.view_c().cur is Some && pre.fin@ is None && post.fin@ is Some)),
    ensures
        step_ens(pre, post, ConnEvent::UpstreamData, input, up, up, cl0, cl1, r),
{
    reveal(step_ens);
    lemma_mono(pre, post);
    lemma_empty_sub(up);
    lemma_empty_sub(pre.hist_c().ci);
    lemma_empty_sub(pre.hist_c().uo);
    pre.lemma_inv();
    post.lemma_inv();
}

impl Conn {
    /// Before the final head, the answer cannot become acceptable: 502 and close.
    #[verifier::spinoff_prover]
    fn head_fail(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            answer_hopeless(old(self).view_c().ub + input@, cur_req(old(self).view_c()), old(self).config_c()),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        emit_error(502, out_client);
        let ghost err = error_response(502);
        self.co = Ghost(pre.co@ + err);
        self.cb = Ghost(pre.cb@ + err);
        self.error = Ghost(Some(502));
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            reveal(Conn::open_ok);
            pre.lemma_phase();
            assert(pre.error@ is None);
            assert(pre.cb@ =~= emit_interims(pre.req_c(), pre.interim@, c));
            lemma_error_len(502);
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= err);
            assert(self.heads_c() == pre.heads_c());
            assert(self.req_c() == pre.req_c());
            assert(self.cb@ =~= emit_interims(pre.req_c(), pre.interim@, c) + error_octets(self.error@));
            assert(self.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + self.cb@);
            assert(self.view_c().ub == pre.view_c().ub);
            assert(upstream_ended(self.hist_c(), self.view_c()) == upstream_ended(pre.hist_c(), pre.view_c()));
            assert(self.done_ok());
            assert(self.cur_ok());
        }
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            assert(self.base_ok());
            assert(self.body_ok());
            assert(self.open_ok());
        }
        proof {
            reveal(step_ens);
            lemma_mono(pre, *self);
            lemma_empty_sub(input@);
            lemma_empty_sub(out_upstream@);
            lemma_empty_sub(pre.hist_c().ci);
            lemma_empty_sub(pre.hist_c().uo);
            lemma_empty_sub(pre.ui@);
            self.lemma_inv();
            assert(error_justified(502, pre.hist_c(), pre.view_c(), EventView::UpstreamData, input@, self.hist_c(), c));
        }
        r
    }
}

impl Conn {
    /// After an answer completed in an upstream-data step that consumed `n` of `len` octets:
    /// close if the exchange requires it, if the client stream has ended, or if upstream octets
    /// are left over (P-4).
    #[verifier::spinoff_prover]
    fn close_after_answer(&mut self, n: usize, len: usize) -> (r: ConnStep)
        requires
            old(self).base_ok(),
            old(self).done_ok(),
            old(self).cur_ok(),
            old(self).body_ok(),
            old(self).rphase is Idle,
            !old(self).closed,
            !old(self).ueof@,
            old(self).error@ is None,
            old(self).co@.len() <= old(self).kc() * old(self).ui@.len(),
            old(self).answers@.len() >= 1,
            old(self).close_after == closes_after(old(self).heads_c().last(), old(self).answers@.last().response.head,
                old(self).config_c()),
            old(self).req.closed() ==> old(self).view_c().reqs.len() >= 1 && has_close(old(self).view_c().reqs.last().head)
                && old(self).view_c().cur is None,
            n <= len,
        ensures
            final(self).inv_c(),
            final(self).closed == r.close,
            final(self).view_c() == old(self).view_c(),
            final(self).hist_c() == old(self).hist_c(),
            final(self).cfg == old(self).cfg,
            final(self).req == old(self).req,
            final(self).ui == old(self).ui,
            final(self).co == old(self).co,
            final(self).ceof == old(self).ceof,
            final(self).ueof == old(self).ueof,
            final(self).error == old(self).error,
            final(self).early == old(self).early,
            final(self).answers == old(self).answers,
            final(self).fin == old(self).fin,
            r.consumed == n,
            r.close ==> exchange_closes(final(self).view_c(), final(self).config_c()) || (final(self).ceof
                && !awaiting_response(final(self).view_c())) || n < len,
            n < len ==> r.close,
            r.want_client_read == (!r.close && !final(self).ceof && !awaiting_response(final(self).view_c())),
            !outstanding(final(self).view_c()),
    {
        let ghost pre = *self;
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            pre.lemma_phase();
        }
        let close = !self.req.in_head() || self.close_after || self.early || self.ceof || n < len;
        if close {
            self.closed = true;
        }
        let w = !close && !self.ceof;
        let r = ConnStep { consumed: n, close: close, want_client_read: w };
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::body_ok);
            reveal(Conn::open_ok);
            assert(self.view_c() == pre.view_c());
            assert(self.heads_c() == pre.heads_c());
            let v = self.view_c();
            assert(!awaiting_response(v));
            assert(exchange_closes(v, self.cfg.view()) == (v.cur is Some || self.early || self.close_after));
            if self.req.closed() && !close {
                assert(self.heads_c().last() == v.reqs.last().head);
                assert(false);
            }
            assert(self.kc() * self.ui@.len() + 0 <= self.kc() * self.ui@.len() + 73);
            assert(self.open_ok());
            assert(self.inv_c());
        }
        r
    }

    /// The response-head parser answered on the upstream octets (Head phase).
    #[verifier::spinoff_prover]
    fn t_up_head(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost c = self.cfg.view();
        proof {
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            pre.lemma_phase();
            assert(pre.view_c().ub =~= pre.ib@);
        }
        let pr = RespHeadParser::parse_response_head(input, &self.cfg.resp_head_limits);
        match pr {
            ResponseParseResult::Incomplete => {
                let r = self.t_noop(ConnEvent::UpstreamData, input, out_upstream, out_client);
                proof {
                    lemma_empty_sub(out_client@);
                }
                r
            },
            ResponseParseResult::Reject => {
                proof {
                    lemma_hopeless_head(pre.ib@, pre.interim@, input@, pre.req_c(), c);
                }
                self.head_fail(input, out_upstream, out_client)
            },
            ResponseParseResult::Complete { head, consumed } => self.head_complete(input, head, consumed, out_upstream, out_client),
        }
    }

    /// A complete response head `head` (the first `n` octets of `input`).
    #[verifier::spinoff_prover]
    fn head_complete(&mut self, input: &[u8], head: ResponseHeadSpans, n: usize, out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            n <= input@.len(),
            head.wf(n as nat),
            resp_accepts(input@.subrange(0, n as int), head.view(input@), old(self).config_c().resp_head_limits),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost c = self.cfg.view();
        let ghost req = self.req_c();
        let ghost hv = head.view(input@);
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::cur_ok);
            pre.lemma_phase();
            assert(pre.view_c().ub =~= pre.ib@);
            lemma_resp_head_valid(input@.subrange(0, n as int), hv);
        }
        let ResponseHeadSpans { status, reason, fields } = head;
        let fh = HeadSpans { method: Span { start: 0, end: 0 }, target: Span { start: 0, end: 0 }, fields: fields };
        let ghost g = ResponseHead { status: status as nat, reason: reason.view(input@), fields: fh.view(input@).fields };
        proof {
            assert(g == hv);
            assert(fh.wf(input@.len())) by {
                assert forall|i: int| 0 <= i < fh.fields@.len() implies (#[trigger] fh.fields@[i]).wf(input@.len()) by {
                    assert(fh.fields@[i].wf(n as nat));
                }
            }
        }
        let f = response_framing_exec(&fh, input, status, self.info, &self.cfg.resp_body_limits, Ghost(req), Ghost(g));
        let acc = head_acceptable_exec(&fh, input, status, f);
        let is_int = status < 200;
        if !acc || (is_int && self.ninterim >= self.cfg.max_interim) {
            proof {
                assert(acc == response_acceptable(req.method, g, c));
                lemma_hopeless_bad_head(pre.ib@, pre.interim@, input@, n as int, g, req, c);
            }
            return self.head_fail(input, out_upstream, out_client);
        }
        if is_int {
            self.accept_interim(input, &fh, status, &reason, f, n, Ghost(g), out_upstream, out_client)
        } else {
            self.accept_final(input, &fh, status, &reason, f, n, Ghost(g), out_upstream, out_client)
        }
    }

    /// An acceptable interim head: forward it.
    #[verifier::spinoff_prover]
    fn accept_interim(
        &mut self,
        input: &[u8],
        fh: &HeadSpans,
        status: u16,
        reason: &Span,
        f: RespFramingExec,
        n: usize,
        Ghost(g): Ghost<ResponseHead>,
        out_upstream: &Vec<u8>,
        out_client: &mut Vec<u8>,
    ) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            fh.wf(input@.len()),
            fields_head(fh),
            reason.wf(input@.len()),
            100 <= status <= 199,
            g == (ResponseHead { status: status as nat, reason: reason.view(input@), fields: fh.view(input@).fields }),
            n <= input@.len(),
            resp_accepts(input@.subrange(0, n as int), g, old(self).config_c().resp_head_limits),
            response_acceptable(old(self).req_c().method, g, old(self).config_c()),
            f.view() == response_framing(old(self).req_c().method, g, old(self).config_c().resp_body_limits),
            old(self).ninterim < old(self).cfg.max_interim,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        let ghost req = self.req_c();
        let ghost hb = input@.subrange(0, n as int);
        let ghost fwd = serialize_response_head(forward_response_head(req, g, c));
        proof {
            reveal(Conn::cur_ok);
        }
        let _ = emit_forward_head(fh, input, status, reason, f, self.info, &self.cfg, Ghost(req), Ghost(g), out_client);
        self.ui = Ghost(pre.ui@ + hb);
        self.ib = Ghost(pre.ib@ + hb);
        self.interim = Ghost(pre.interim@.push(g));
        self.cb = Ghost(pre.cb@ + fwd);
        self.co = Ghost(pre.co@ + fwd);
        self.ninterim = self.ninterim + 1;
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::done_ok);
            reveal(Conn::open_ok);
            pre.lemma_phase();
            lemma_interim_push(pre.ib@, pre.interim@, hb, g, req, c);
            lemma_fwd_len(req, g, hb, c);
            lemma_resp_head_shape(hb, g);
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= fwd);
            assert(self.heads_c() == pre.heads_c());
            assert(self.req_c() == req);
            assert(pre.error@ is None);
            assert(self.cb@ =~= emit_interims(req, self.interim@, c) + error_octets(self.error@));
            assert(self.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + self.cb@);
            assert(self.view_c().ub =~= pre.view_c().ub + hb);
            assert(self.ui@ =~= concat(self.ubs@) + self.view_c().ub);
            assert(upstream_ended(self.hist_c(), self.view_c()) == upstream_ended(pre.hist_c(), pre.view_c()));
            assert(self.done_ok());
            assert(self.cur_ok());
            lemma_amp_add(pre.kc(), pre.ui@.len() as int, hb.len() as int, pre.co@.len() as int, fwd.len() as int);
            assert(self.open_ok());
        }
        proof {
            reveal(Conn::body_ok);
            assert(self.body_ok());
            assert(self.inv_c());
        }
        let w = !self.ceof && !self.awaiting();
        let r = ConnStep { consumed: n, close: false, want_client_read: w };
        proof {
            self.lemma_phase();
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }
}

impl Conn {
    /// An acceptable final head: forward it; the body starts, or the answer is complete.
    fn accept_final(
        &mut self,
        input: &[u8],
        fh: &HeadSpans,
        status: u16,
        reason: &Span,
        f: RespFramingExec,
        n: usize,
        Ghost(g): Ghost<ResponseHead>,
        out_upstream: &Vec<u8>,
        out_client: &mut Vec<u8>,
    ) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            fh.wf(input@.len()),
            fields_head(fh),
            reason.wf(input@.len()),
            200 <= status <= 599,
            g == (ResponseHead { status: status as nat, reason: reason.view(input@), fields: fh.view(input@).fields }),
            n <= input@.len(),
            resp_accepts(input@.subrange(0, n as int), g, old(self).config_c().resp_head_limits),
            response_acceptable(old(self).req_c().method, g, old(self).config_c()),
            f.view() == response_framing(old(self).req_c().method, g, old(self).config_c().resp_body_limits),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        match f {
            RespFramingExec::ContentLength(m) if m > 0 => self.final_body(input, fh, status, reason, f, n, Ghost(g),
                out_upstream, out_client),
            RespFramingExec::Chunked => self.final_body(input, fh, status, reason, f, n, Ghost(g), out_upstream, out_client),
            RespFramingExec::UntilClose => self.final_body(input, fh, status, reason, f, n, Ghost(g), out_upstream,
                out_client),
            _ => self.final_nobody(input, fh, status, reason, f, n, Ghost(g), out_upstream, out_client),
        }
    }

    #[verifier::spinoff_prover]
    fn final_body(
        &mut self,
        input: &[u8],
        fh: &HeadSpans,
        status: u16,
        reason: &Span,
        f: RespFramingExec,
        n: usize,
        Ghost(g): Ghost<ResponseHead>,
        out_upstream: &Vec<u8>,
        out_client: &mut Vec<u8>,
    ) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            fh.wf(input@.len()),
            fields_head(fh),
            reason.wf(input@.len()),
            200 <= status <= 599,
            g == (ResponseHead { status: status as nat, reason: reason.view(input@), fields: fh.view(input@).fields }),
            n <= input@.len(),
            resp_accepts(input@.subrange(0, n as int), g, old(self).config_c().resp_head_limits),
            response_acceptable(old(self).req_c().method, g, old(self).config_c()),
            f.view() == response_framing(old(self).req_c().method, g, old(self).config_c().resp_body_limits),
            f matches RespFramingExec::ContentLength(m) ==> m > 0,
            f is ContentLength || f is Chunked || f is UntilClose,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        let ghost req = self.req_c();
        let ghost hb = input@.subrange(0, n as int);
        let ghost fwd = serialize_response_head(forward_response_head(req, g, c));
        proof {
            pre.lemma_head_phase();
            reveal(Conn::base_ok);
            assert(!pre.early) by {
                reveal(Conn::cur_ok);
            }
        }
        let closes = emit_forward_head(fh, input, status, reason, f, self.info, &self.cfg, Ghost(req), Ghost(g), out_client);
        self.close_after = closes;
        // D-096: the final head arrives while the request is still in progress.
        self.early = !self.req.in_head();
        self.ui = Ghost(pre.ui@ + hb);
        self.hb = Ghost(hb);
        self.fin = Ghost(Some(g));
        self.cb = Ghost(pre.cb@ + fwd);
        self.co = Ghost(pre.co@ + fwd);
        self.pcs = Ghost(Seq::empty());
        match f {
            RespFramingExec::ContentLength(m) => {
                self.rphase = RPhase::Length;
                self.remaining = m;
            },
            RespFramingExec::Chunked => {
                self.dec = Decoder::new(FramingExec::Chunked, &self.cfg.resp_body_limits);
                self.rphase = RPhase::Chunked;
            },
            _ => {
                self.rphase = RPhase::Until;
                self.taken = 0;
            },
        }
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= fwd);
            lemma_final_body(pre, *self, req, g, hb, fwd);
        }
        let w = !self.ceof && !self.awaiting();
        let r = ConnStep { consumed: n, close: false, want_client_read: w };
        proof {
            self.lemma_phase();
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    fn final_nobody(
        &mut self,
        input: &[u8],
        fh: &HeadSpans,
        status: u16,
        reason: &Span,
        f: RespFramingExec,
        n: usize,
        Ghost(g): Ghost<ResponseHead>,
        out_upstream: &Vec<u8>,
        out_client: &mut Vec<u8>,
    ) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Head,
            fh.wf(input@.len()),
            fields_head(fh),
            reason.wf(input@.len()),
            200 <= status <= 599,
            g == (ResponseHead { status: status as nat, reason: reason.view(input@), fields: fh.view(input@).fields }),
            n <= input@.len(),
            resp_accepts(input@.subrange(0, n as int), g, old(self).config_c().resp_head_limits),
            response_acceptable(old(self).req_c().method, g, old(self).config_c()),
            f.view() == response_framing(old(self).req_c().method, g, old(self).config_c().resp_body_limits),
            f is NoBody || f == RespFramingExec::ContentLength(0),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        let ghost req = self.req_c();
        let ghost hb = input@.subrange(0, n as int);
        let ghost fwd = serialize_response_head(forward_response_head(req, g, c));
        proof {
            pre.lemma_head_phase();
        }
        let closes = emit_forward_head(fh, input, status, reason, f, self.info, &self.cfg, Ghost(req), Ghost(g), out_client);
        self.close_after = closes;
        let ghost e = Seq::<u8>::empty();
        let ghost ps = Seq::<Seq<u8>>::empty();
        let ghost a = Answer { interim: pre.interim@, response: Response { head: g, body: e, trailers: Seq::<Field>::empty() } };
        let ghost u = pre.ib@ + hb;
        self.ui = Ghost(pre.ui@ + hb);
        self.co = Ghost(pre.co@ + fwd);
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= fwd);
            lemma_final_nobody(pre, *self, req, g, hb, fwd, f.view(), u, a, ps);
        }
        proof {
            lemma_gd_carry(pre, *self);
        }
        self.complete_answer(Ghost(u), Ghost(a), Ghost(ps));
        proof {
            assert(self.answers@.last() == a);
            assert(self.heads_c().last() == req);
            assert(is_final_status(g.status));
        }
        let r = self.close_after_answer(n, input.len());
        proof {
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }
}

/// The state after an acceptable final head whose body follows.
#[verifier::spinoff_prover]
proof fn lemma_final_body(pre: Conn, post: Conn, req: RequestHead, g: ResponseHead, hb: Seq<u8>, fwd: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Head,
        req == pre.req_c(),
        resp_accepts(hb, g, pre.config_c().resp_head_limits),
        is_final_status(g.status),
        response_acceptable(req.method, g, pre.config_c()),
        fwd == serialize_response_head(forward_response_head(req, g, pre.config_c())),
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.ui@ == pre.ui@ + hb,
        post.hb@ == hb,
        post.fin@ == Some(g),
        post.cb@ == pre.cb@ + fwd,
        post.co@ == pre.co@ + fwd,
        post.bb == pre.bb,
        post.pb == pre.pb,
        post.pcs@ == Seq::<Seq<u8>>::empty(),
        post.close_after == (is_final_status(g.status) && closes_after(req, g, pre.config_c())),
        ({
            let rf = response_framing(req.method, g, pre.config_c().resp_body_limits);
            ||| post.rphase is Length && rf == RespFraming::ContentLength(post.remaining as nat) && post.remaining > 0
            ||| post.rphase is Chunked && rf == RespFraming::Chunked && post.dec.inv() && !post.dec.finished()
                && post.dec.framing() == Framing::Chunked && post.dec.limits() == pre.config_c().resp_body_limits
                && post.dec.progress() == progress_start()
            ||| post.rphase is Until && rf == RespFraming::UntilClose && post.taken == 0
        }),
    ensures
        post.inv_c(),
{
    let c = pre.config_c();
    reveal(Conn::cur_ok);
    pre.lemma_phase();
    assert(pre.bb@.len() == 0 && pre.pb@.len() == 0 && pre.hb@.len() == 0);
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == req);
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        reveal(Conn::open_ok);
        assert(pre.error@ is None);
        assert(post.view_c().ub =~= pre.view_c().ub + hb);
        assert(post.ui@ =~= concat(post.ubs@) + post.view_c().ub);
        assert(post.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + post.cb@);
        assert(upstream_ended(post.hist_c(), post.view_c()) == upstream_ended(pre.hist_c(), pre.view_c()));
    }
    assert(post.cur_ok()) by {
        reveal(Conn::open_ok);
        assert(pre.error@ is None);
        assert(pre.pb@ =~= Seq::<u8>::empty());
        assert(post.cb@ =~= emit_interims(req, post.interim@, c) + fwd + post.pb@);
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
        let e = Seq::<Seq<u8>>::empty();
        assert(concat(e) =~= Seq::<u8>::empty());
        assert(serialize_chunks(e) =~= Seq::<u8>::empty());
        assert(post.rf_c() == response_framing(req.method, g, c.resp_body_limits));
        assert(pre.bb@ =~= Seq::<u8>::empty());
        assert(pre.pb@ =~= Seq::<u8>::empty());
        if post.rphase is Chunked {
            reveal(Conn::base_ok);
            lemma_chunked_start(c.resp_body_limits);
        }
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
        reveal(Conn::base_ok);
        lemma_fwd_len(req, g, hb, c);
        assert(post.kc() == pre.kc());
        lemma_amp_add(pre.kc(), pre.ui@.len() as int, hb.len() as int, pre.co@.len() as int, fwd.len() as int);
        assert(post.view_c().cur == pre.view_c().cur);
        assert(post.view_c().answers == pre.view_c().answers);
        assert(outstanding(post.view_c()));
    }
}

/// The state just before an answer completes with its final head (no body).
#[verifier::spinoff_prover]
proof fn lemma_final_nobody(
    pre: Conn,
    mid: Conn,
    req: RequestHead,
    g: ResponseHead,
    hb: Seq<u8>,
    fwd: Seq<u8>,
    rf: RespFraming,
    u: Seq<u8>,
    a: Answer,
    ps: Seq<Seq<u8>>,
)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Head,
        req == pre.req_c(),
        resp_accepts(hb, g, pre.config_c().resp_head_limits),
        is_final_status(g.status),
        response_acceptable(req.method, g, pre.config_c()),
        fwd == serialize_response_head(forward_response_head(req, g, pre.config_c())),
        rf == response_framing(req.method, g, pre.config_c().resp_body_limits),
        rf is NoBody || rf == RespFraming::ContentLength(0),
        u == pre.ib@ + hb,
        a == (Answer { interim: pre.interim@, response: Response { head: g, body: Seq::<u8>::empty(), trailers: Seq::<Field>::empty() } }),
        ps == Seq::<Seq<u8>>::empty(),
        mid.cfg == pre.cfg,
        mid.req == pre.req,
        mid.ueof == pre.ueof,
        mid.error == pre.error,
        mid.answers == pre.answers,
        mid.ubs == pre.ubs,
        mid.aps == pre.aps,
        mid.ui@ == pre.ui@ + hb,
        mid.co@ == pre.co@ + fwd,
    ensures
        mid.base_ok(),
        answers_read(mid.ubs@, mid.heads_c(), mid.answers@, false, mid.config_c()),
        pieces_fit_answers(mid.answers@, mid.aps@),
        mid.heads_c().len() == mid.answers@.len() + 1,
        mid.ui@ == concat(mid.ubs@) + u,
        mid.co@ == concat(emit_answers(mid.heads_c(), mid.answers@, mid.aps@, mid.config_c())) + emit_answer(mid.req_c(), a, ps,
            mid.config_c()),
        wire_answer(u, mid.req_c().method, a, mid.config_c().resp_head_limits, mid.config_c().resp_body_limits, mid.ueof@),
        answer_ok(mid.req_c().method, a, mid.config_c()),
        concat(ps) == a.response.body,
        mid.error@ is None,
        mid.co@.len() <= mid.kc() * mid.ui@.len(),
        mid.heads_c() == pre.heads_c(),
        mid.req_c() == req,
        !mid.ueof@,
{
    hide(closes_after);
    let c = pre.config_c();
    let e = Seq::<u8>::empty();
    reveal(Conn::cur_ok);
    reveal(Conn::done_ok);
    reveal(Conn::open_ok);
    pre.lemma_phase();
    assert(mid.heads_c() == pre.heads_c());
    assert(mid.req_c() == req);
    assert(mid.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(pre.error@ is None);
    assert(pre.cb@ =~= emit_interims(req, pre.interim@, c));
    assert(concat(ps) =~= e);
    assert(serialize_body(emitted_framing(rf), ps, Seq::<Field>::empty()) =~= e);
    assert(emit_answer(req, a, ps, c) =~= pre.cb@ + fwd);
    assert(mid.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + emit_answer(req, a, ps, c));
    assert(wire_resp_body(rf, c.resp_body_limits, e, e, Seq::<Field>::empty(), false));
    assert(u =~= pre.ib@ + hb + e);
    assert(wire_answer(u, req.method, a, c.resp_head_limits, c.resp_body_limits, false));
    assert(pre.view_c().ub =~= pre.ib@);
    assert(mid.ui@ =~= concat(mid.ubs@) + u);
    assert(answers_read(pre.ubs@, pre.heads_c(), pre.answers@, false, c));
    assert(mid.co@.len() <= mid.kc() * mid.ui@.len()) by {
        reveal(Conn::base_ok);
        lemma_fwd_len(req, g, hb, c);
        assert(mid.kc() == pre.kc());
        lemma_amp_add(pre.kc(), pre.ui@.len() as int, hb.len() as int, pre.co@.len() as int, fwd.len() as int);
    }
}

impl Conn {
    proof fn lemma_head_phase(&self)
        requires
            self.inv_c(),
            !self.closed,
            self.rphase is Head,
        ensures
            self.info.matches(self.req_c()),
            self.info.matches_gd(self.req_c(), self.config_c().proxy.body_limits),
            outstanding(self.view_c()),
            cur_req(self.view_c()) == self.req_c(),
            self.error@ is None,
            self.ninterim == self.interim@.len(),
            wire_interims(self.ib@, self.interim@, self.config_c().resp_head_limits),
            self.view_c().ub == self.ib@,
            self.view_c().fin is None,
            self.req.closed() ==> self.view_c().reqs.len() >= 1 && has_close(self.view_c().reqs.last().head)
                && self.view_c().cur is None,
    {
        reveal(Conn::done_ok);
        reveal(Conn::cur_ok);
        reveal(Conn::open_ok);
        self.lemma_phase();
        assert(self.view_c().ub =~= self.ib@);
    }
}

impl Conn {
    /// Facts of a body phase.
    proof fn lemma_body_phase(&self)
        requires
            self.inv_c(),
            !self.closed,
            self.rphase is Length || self.rphase is Chunked || self.rphase is Until,
        ensures
            outstanding(self.view_c()),
            cur_req(self.view_c()) == self.req_c(),
            self.fin@ is Some,
            self.view_c().fin == self.fin@,
            self.error@ is None,
            !self.ueof@,
            wire_interims(self.ib@, self.interim@, self.config_c().resp_head_limits),
            interims_ok(self.req_c().method, self.interim@, self.config_c()),
            resp_accepts(self.hb@, self.fin@->Some_0, self.config_c().resp_head_limits),
            is_final_status(self.fin@->Some_0.status),
            response_acceptable(self.req_c().method, self.fin@->Some_0, self.config_c()),
            self.close_after == closes_after(self.req_c(), self.fin@->Some_0, self.config_c()),
            self.cb@ == emit_interims(self.req_c(), self.interim@, self.config_c()) + serialize_response_head(
                forward_response_head(self.req_c(), self.fin@->Some_0, self.config_c()),
            ) + self.pb@,
            self.view_c().ub == self.ib@ + self.hb@ + self.bb@,
            self.heads_c().len() == self.answers@.len() + 1,
            self.heads_c().last() == self.req_c(),
            answers_read(self.ubs@, self.heads_c(), self.answers@, false, self.config_c()),
            pieces_fit_answers(self.answers@, self.aps@),
            self.ui@ == concat(self.ubs@) + self.view_c().ub,
            self.co@ == concat(emit_answers(self.heads_c(), self.answers@, self.aps@, self.config_c())) + self.cb@,
            self.co@.len() + self.kc() * self.bb@.len() <= self.kc() * self.ui@.len() + self.pb@.len(),
            self.pb@.len() <= 6 * self.bb@.len(),
            self.kc() >= 8,
            self.rf_c() == response_framing(self.req_c().method, self.fin@->Some_0, self.config_c().resp_body_limits),
            body_limits_wf(self.config_c().resp_body_limits),
            self.req.closed() ==> self.view_c().reqs.len() >= 1 && has_close(self.view_c().reqs.last().head)
                && self.view_c().cur is None,
    {
        reveal(Conn::base_ok);
        reveal(Conn::done_ok);
        reveal(Conn::cur_ok);
        reveal(Conn::open_ok);
        self.lemma_phase();
        assert(upstream_ended(self.hist_c(), self.view_c()) == false);
    }
}

/// Content-Length body octets that do not complete the body.
#[verifier::spinoff_prover]
proof fn lemma_length_more(pre: Conn, post: Conn, run: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Length,
        run.len() > 0,
        run.len() < pre.remaining,
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.remaining == pre.remaining - run.len(),
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pb@ == pre.pb@ + run,
        post.cb@ == pre.cb@ + run,
        post.co@ == pre.co@ + run,
    ensures
        post.inv_c(),
{
    hide(content_on_get_delete);
    hide(closes_after);
    let c = pre.config_c();
    pre.lemma_body_phase();
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == pre.req_c());
    assert(post.view_c().ub =~= pre.view_c().ub + run);
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        assert(post.ui@ =~= concat(post.ubs@) + post.view_c().ub);
        assert(post.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + post.cb@);
        assert(upstream_ended(post.hist_c(), post.view_c()) == false);
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
        assert(post.cb@ =~= emit_interims(post.req_c(), post.interim@, c) + serialize_response_head(
            forward_response_head(post.req_c(), post.fin@->Some_0, c),
        ) + post.pb@);
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
        assert(post.rf_c() == pre.rf_c());
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
        assert(post.kc() == pre.kc());
        assert(post.kc() * post.bb@.len() == pre.kc() * pre.bb@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.bb@.len() == pre.bb@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        assert(post.kc() * post.ui@.len() == pre.kc() * pre.ui@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.ui@.len() == pre.ui@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        assert(post.view_c().cur == pre.view_c().cur);
        assert(post.view_c().answers == pre.view_c().answers);
        assert(post.view_c().reqs == pre.view_c().reqs);
        assert(awaiting_response(post.view_c()) == awaiting_response(pre.view_c()));
        assert(exchange_closes(post.view_c(), c) == exchange_closes(pre.view_c(), c));
        assert(post.co@.len() == pre.co@.len() + run.len());
        assert(post.pb@.len() == pre.pb@.len() + run.len());
        lemma_amp_le(pre.kc(), run.len() as int, 1);
        assert(post.closed == pre.closed);
    }
}

/// The reading of the answer completed by `lemma_length_done`.
proof fn lemma_length_done_wire(
    req: RequestHead,
    f: ResponseHead,
    a: Answer,
    c: ConnConfigView,
    interim: Seq<ResponseHead>,
    ib: Seq<u8>,
    hb: Seq<u8>,
    bb2: Seq<u8>,
    u: Seq<u8>,
    rf: RespFraming,
)
    requires
        a == (Answer { interim: interim, response: Response { head: f, body: bb2, trailers: Seq::<Field>::empty() } }),
        rf == response_framing(req.method, f, c.resp_body_limits),
        rf == RespFraming::ContentLength(bb2.len() as nat),
        wire_interims(ib, interim, c.resp_head_limits),
        resp_accepts(hb, f, c.resp_head_limits),
        is_final_status(f.status),
        u == ib + hb + bb2,
    ensures
        wire_answer(u, req.method, a, c.resp_head_limits, c.resp_body_limits, false),
{
    hide(closes_after);
    assert(wire_resp_body(rf, c.resp_body_limits, bb2, bb2, Seq::<Field>::empty(), false));
}

/// The client octets of the answer completed by `lemma_length_done`.
proof fn lemma_length_done_emit(
    req: RequestHead,
    f: ResponseHead,
    a: Answer,
    ps: Seq<Seq<u8>>,
    c: ConnConfigView,
    interim: Seq<ResponseHead>,
    bb: Seq<u8>,
    run: Seq<u8>,
    cb: Seq<u8>,
    rf: RespFraming,
)
    requires
        a == (Answer { interim: interim, response: Response { head: f, body: bb + run, trailers: Seq::<Field>::empty() } }),
        ps == seq![bb + run],
        rf == response_framing(req.method, f, c.resp_body_limits),
        rf == RespFraming::ContentLength((bb + run).len() as nat),
        cb == emit_interims(req, interim, c) + serialize_response_head(forward_response_head(req, f, c)) + bb,
    ensures
        emit_answer(req, a, ps, c) == cb + run,
{
    hide(closes_after);
    hide(forward_response_head);
    let bb2 = bb + run;
    lemma_concat_one(bb2);
    assert(serialize_body(emitted_framing(rf), ps, Seq::<Field>::empty()) == bb2);
    assert(emit_answer(req, a, ps, c) =~= cb + run);
}

/// Content-Length body octets that complete the body: the requirements of `complete_answer`.
#[verifier::spinoff_prover]
proof fn lemma_length_done(pre: Conn, mid: Conn, run: Seq<u8>, u: Seq<u8>, a: Answer, ps: Seq<Seq<u8>>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Length,
        run.len() == pre.remaining,
        u == pre.ib@ + pre.hb@ + (pre.bb@ + run),
        a == (Answer {
            interim: pre.interim@,
            response: Response { head: pre.fin@->Some_0, body: pre.bb@ + run, trailers: Seq::<Field>::empty() },
        }),
        ps == seq![pre.bb@ + run],
        mid.cfg == pre.cfg,
        mid.req == pre.req,
        mid.ueof == pre.ueof,
        mid.error == pre.error,
        mid.answers == pre.answers,
        mid.ubs == pre.ubs,
        mid.aps == pre.aps,
        mid.close_after == pre.close_after,
        mid.early == pre.early,
        mid.ui@ == pre.ui@ + run,
        mid.co@ == pre.co@ + run,
    ensures
        mid.base_ok(),
        answers_read(mid.ubs@, mid.heads_c(), mid.answers@, false, mid.config_c()),
        pieces_fit_answers(mid.answers@, mid.aps@),
        mid.heads_c().len() == mid.answers@.len() + 1,
        mid.ui@ == concat(mid.ubs@) + u,
        mid.co@ == concat(emit_answers(mid.heads_c(), mid.answers@, mid.aps@, mid.config_c())) + emit_answer(mid.req_c(), a, ps,
            mid.config_c()),
        wire_answer(u, mid.req_c().method, a, mid.config_c().resp_head_limits, mid.config_c().resp_body_limits, mid.ueof@),
        answer_ok(mid.req_c().method, a, mid.config_c()),
        concat(ps) == a.response.body,
        mid.error@ is None,
        mid.co@.len() <= mid.kc() * mid.ui@.len(),
        mid.heads_c() == pre.heads_c(),
        mid.close_after == closes_after(mid.heads_c().last(), a.response.head, mid.config_c()),
        !mid.ueof@,
{
    hide(content_on_get_delete);
    hide(closes_after);
    let c = pre.config_c();
    let rbl = c.resp_body_limits;
    pre.lemma_body_phase();
    let req = pre.req_c();
    let f = pre.fin@->Some_0;
    let bb2 = pre.bb@ + run;
    assert(mid.heads_c() == pre.heads_c());
    assert(mid.req_c() == req);
    assert(mid.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(pre.rf_c() == RespFraming::ContentLength(bb2.len() as nat) && pre.pb@ == pre.bb@) by {
        reveal(Conn::body_ok);
    }
    assert(wire_answer(u, req.method, a, c.resp_head_limits, rbl, false)) by {
        lemma_length_done_wire(req, f, a, c, pre.interim@, pre.ib@, pre.hb@, bb2, u, pre.rf_c());
    }
    assert(emit_answer(req, a, ps, c) == pre.cb@ + run) by {
        lemma_length_done_emit(req, f, a, ps, c, pre.interim@, pre.bb@, run, pre.cb@, pre.rf_c());
    }
    assert(mid.co@ == concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + emit_answer(req, a, ps, c)) by {
        reveal(Conn::done_ok);
        assert(mid.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + (pre.cb@ + run));
    }
    assert(concat(ps) == a.response.body) by {
        lemma_concat_one(bb2);
    }
    assert(mid.ui@ =~= concat(mid.ubs@) + u);
    assert(mid.co@.len() <= mid.kc() * mid.ui@.len()) by {
        assert(mid.kc() == pre.kc());
        lemma_amp_le(pre.kc(), pre.bb@.len() as int, 1);
        lemma_amp_le(pre.kc(), run.len() as int, 1);
        assert(pre.kc() * mid.ui@.len() == pre.kc() * pre.ui@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                mid.ui@.len() == pre.ui@.len() + run.len(),
        ;
    }
}

impl Conn {
    /// Upstream octets of a Content-Length body: forwarded at once.
    #[verifier::spinoff_prover]
    fn t_up_length(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Length,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        hide(content_on_get_delete);
        if input.len() == 0 {
            let r = self.t_noop(ConnEvent::UpstreamData, input, out_upstream, out_client);
            proof {
                lemma_empty_sub(out_client@);
            }
            return r;
        }
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        proof {
            reveal(Conn::body_ok);
            pre.lemma_body_phase();
        }
        let avail = input.len();
        let take: usize = if self.remaining >= avail as u64 {
            avail
        } else {
            self.remaining as usize
        };
        let data = slice_subrange(input, 0, take);
        push_lit(data, out_client);
        let ghost run = input@.subrange(0, take as int);
        self.remaining = self.remaining - take as u64;
        self.ui = Ghost(pre.ui@ + run);
        self.co = Ghost(pre.co@ + run);
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= run);
        }
        if self.remaining == 0 {
            let ghost bb2 = pre.bb@ + run;
            let ghost a = Answer {
                interim: pre.interim@,
                response: Response { head: pre.fin@->Some_0, body: bb2, trailers: Seq::<Field>::empty() },
            };
            let ghost ps = seq![bb2];
            let ghost u = pre.ib@ + pre.hb@ + bb2;
            proof {
                lemma_length_done(pre, *self, run, u, a, ps);
            }
            proof {
            lemma_gd_carry(pre, *self);
        }
        self.complete_answer(Ghost(u), Ghost(a), Ghost(ps));
            let r = self.close_after_answer(take, avail);
            proof {
                lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
            }
            r
        } else {
            self.bb = Ghost(pre.bb@ + run);
            self.pb = Ghost(pre.pb@ + run);
            self.cb = Ghost(pre.cb@ + run);
            proof {
                lemma_length_more(pre, *self, run);
            }
            let w = !self.ceof && !self.awaiting();
            let r = ConnStep { consumed: take, close: false, want_client_read: w };
            proof {
                self.lemma_phase();
                lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
            }
            r
        }
    }
}

/// The two states differ at most in the decoder (whose framing, limits and progress agree) and
/// in `closed`.
pub closed spec fn same_but_dec(a: Conn, b: Conn) -> bool {
    &&& a.cfg == b.cfg
    &&& a.req == b.req
    &&& a.rphase == b.rphase
    &&& a.remaining == b.remaining
    &&& a.taken == b.taken
    &&& a.ninterim == b.ninterim
    &&& a.info == b.info
    &&& a.close_after == b.close_after
    &&& a.early == b.early
    &&& a.ceof == b.ceof
    &&& a.ui == b.ui
    &&& a.co == b.co
    &&& a.ueof == b.ueof
    &&& a.answers == b.answers
    &&& a.ubs == b.ubs
    &&& a.aps == b.aps
    &&& a.ib == b.ib
    &&& a.interim == b.interim
    &&& a.hb == b.hb
    &&& a.fin == b.fin
    &&& a.bb == b.bb
    &&& a.pcs == b.pcs
    &&& a.pb == b.pb
    &&& a.error == b.error
    &&& a.cb == b.cb
    &&& a.dec.framing() == b.dec.framing()
    &&& a.dec.limits() == b.dec.limits()
    &&& a.dec.progress() == b.dec.progress()
}

/// Closing a body phase without writing anything keeps the invariant.
#[verifier::spinoff_prover]
proof fn lemma_close_same(pre: Conn, post: Conn)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Length || pre.rphase is Chunked || pre.rphase is Until,
        same_but_dec(pre, post),
        post.closed,
    ensures
        post.inv_c(),
        post.view_c() == pre.view_c(),
        post.hist_c() == pre.hist_c(),
{
    assert(post.view_c() == pre.view_c());
    assert(post.hist_c() == pre.hist_c());
    assert(post.heads_c() == pre.heads_c());
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
    }
}

/// Chunk data `dv` decoded from the consumed octets `run`, the body not complete.
#[verifier::spinoff_prover]
proof fn lemma_chunk_more(pre: Conn, post: Conn, run: Seq<u8>, dv: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Chunked,
        dv.len() <= run.len(),
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pcs@ == pre.pcs@.push(dv),
        post.pb@ == pre.pb@ + serialize_chunk(dv),
        post.cb@ == pre.cb@ + serialize_chunk(dv),
        post.co@ == pre.co@ + serialize_chunk(dv),
        post.dec.inv(),
        !post.dec.finished(),
        post.dec.framing() == Framing::Chunked,
        post.dec.limits() == pre.config_c().resp_body_limits,
        post.dec.progress() == (BodyProgress { consumed: pre.bb@ + run, data: concat(pre.pcs@) + dv }),
        !has_complete_body_prefix(Framing::Chunked, pre.config_c().resp_body_limits, pre.bb@ + run),
        can_still_complete(Framing::Chunked, pre.config_c().resp_body_limits, pre.bb@ + run),
        data_is_committed(
            Framing::Chunked,
            pre.config_c().resp_body_limits,
            BodyProgress { consumed: pre.bb@ + run, data: concat(pre.pcs@) + dv },
        ),
    ensures
        post.inv_c(),
{
    hide(closes_after);
    let c = pre.config_c();
    pre.lemma_body_phase();
    let ch = serialize_chunk(dv);
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == pre.req_c());
    assert(post.view_c().ub =~= pre.view_c().ub + run);
    lemma_serialize_chunks_push(pre.pcs@, dv);
    lemma_concat_push(pre.pcs@, dv);
    lemma_chunk_len(dv);
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        assert(post.ui@ =~= concat(post.ubs@) + post.view_c().ub);
        assert(post.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + post.cb@);
        assert(upstream_ended(post.hist_c(), post.view_c()) == false);
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
        assert(post.cb@ =~= emit_interims(post.req_c(), post.interim@, c) + serialize_response_head(
            forward_response_head(post.req_c(), post.fin@->Some_0, c),
        ) + post.pb@);
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
        assert(post.rf_c() == pre.rf_c());
        assert(post.pb@ == serialize_chunks(post.pcs@));
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
        reveal(Conn::body_ok);
        assert(post.kc() == pre.kc());
        assert(post.kc() * post.bb@.len() == pre.kc() * pre.bb@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.bb@.len() == pre.bb@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        assert(post.kc() * post.ui@.len() == pre.kc() * pre.ui@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.ui@.len() == pre.ui@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        lemma_amp_le(pre.kc(), run.len() as int, 6);
        assert(post.view_c().cur == pre.view_c().cur);
        assert(post.view_c().answers == pre.view_c().answers);
        assert(post.view_c().reqs == pre.view_c().reqs);
        assert(awaiting_response(post.view_c()) == awaiting_response(pre.view_c()));
        assert(exchange_closes(post.view_c(), c) == exchange_closes(pre.view_c(), c));
        assert(post.co@.len() == pre.co@.len() + ch.len());
        assert(post.pb@.len() == pre.pb@.len() + ch.len());
        assert(pre.pb@.len() <= 6 * concat(pre.pcs@).len());
        assert(concat(pre.pcs@).len() <= pre.bb@.len());
        assert(post.pb@.len() <= 6 * concat(post.pcs@).len());
        assert(concat(post.pcs@).len() <= post.bb@.len());
    }
}

/// The chunked body is complete: the requirements of `complete_answer`.
#[verifier::spinoff_prover]
proof fn lemma_chunk_done(pre: Conn, mid: Conn, run: Seq<u8>, dv: Seq<u8>, tv: Seq<Field>, end: Seq<u8>, u: Seq<u8>, a: Answer, ps: Seq<Seq<u8>>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Chunked,
        dv.len() <= run.len(),
        end == serialize_last_chunk(Seq::<Field>::empty()),
        wire_body(Framing::Chunked, pre.config_c().resp_body_limits, pre.bb@ + run, concat(pre.pcs@) + dv, tv),
        ps == pre.pcs@.push(dv),
        u == pre.ib@ + pre.hb@ + (pre.bb@ + run),
        a == (Answer {
            interim: pre.interim@,
            response: Response { head: pre.fin@->Some_0, body: concat(ps), trailers: tv },
        }),
        mid.cfg == pre.cfg,
        mid.req == pre.req,
        mid.ueof == pre.ueof,
        mid.error == pre.error,
        mid.answers == pre.answers,
        mid.ubs == pre.ubs,
        mid.aps == pre.aps,
        mid.close_after == pre.close_after,
        mid.early == pre.early,
        mid.ui@ == pre.ui@ + run,
        mid.co@ == pre.co@ + (serialize_chunk(dv) + end),
    ensures
        mid.base_ok(),
        answers_read(mid.ubs@, mid.heads_c(), mid.answers@, false, mid.config_c()),
        pieces_fit_answers(mid.answers@, mid.aps@),
        mid.heads_c().len() == mid.answers@.len() + 1,
        mid.ui@ == concat(mid.ubs@) + u,
        mid.co@ == concat(emit_answers(mid.heads_c(), mid.answers@, mid.aps@, mid.config_c())) + emit_answer(mid.req_c(), a, ps,
            mid.config_c()),
        wire_answer(u, mid.req_c().method, a, mid.config_c().resp_head_limits, mid.config_c().resp_body_limits, mid.ueof@),
        answer_ok(mid.req_c().method, a, mid.config_c()),
        concat(ps) == a.response.body,
        mid.error@ is None,
        mid.co@.len() <= mid.kc() * mid.ui@.len(),
        mid.heads_c() == pre.heads_c(),
        mid.close_after == closes_after(mid.heads_c().last(), a.response.head, mid.config_c()),
        !mid.ueof@,
        run.len() > 0,
{
    let c = pre.config_c();
    let rbl = c.resp_body_limits;
    pre.lemma_body_phase();
    let req = pre.req_c();
    let bb2 = pre.bb@ + run;
    assert(mid.heads_c() == pre.heads_c());
    assert(mid.req_c() == req);
    assert(mid.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(pre.rf_c() == RespFraming::Chunked && pre.pb@ == serialize_chunks(pre.pcs@)
        && !has_complete_body_prefix(Framing::Chunked, rbl, pre.bb@) && pre.pb@.len() <= 6 * concat(pre.pcs@).len()
        && concat(pre.pcs@).len() <= pre.bb@.len()) by {
        reveal(Conn::body_ok);
    }
    lemma_run_nonempty(pre.bb@, run, concat(pre.pcs@) + dv, tv, rbl);
    lemma_chunk_answer(c, req, pre.interim@, pre.ib@, pre.hb@, pre.fin@->Some_0, pre.bb@, run, pre.pcs@, dv, tv, end, pre.cb@,
        pre.pb@);
    let x = serialize_chunk(dv) + end;
    let ee = concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c));
    vstd::seq_lib::lemma_concat_associative(ee, pre.cb@, x);
    let ih = pre.ib@ + pre.hb@;
    vstd::seq_lib::lemma_concat_associative(concat(pre.ubs@), ih + pre.bb@, run);
    vstd::seq_lib::lemma_concat_associative(ih, pre.bb@, run);
    lemma_chunk_sizes(pre.pcs@, dv, bb2, tv, rbl, end);
    lemma_chunk_bound(
        pre.kc(),
        pre.co@.len() as int,
        pre.ui@.len() as int,
        pre.bb@.len() as int,
        run.len() as int,
        pre.pb@.len() as int,
        serialize_chunk(dv).len() as int,
        concat(ps).len() as int,
        bb2.len() as int,
        serialize_chunks(ps).len() as int,
    );
    assert(mid.kc() == pre.kc());
}

proof fn lemma_run_nonempty(bb: Seq<u8>, run: Seq<u8>, d: Seq<u8>, t: Seq<Field>, rbl: BodyLimits)
    requires
        !has_complete_body_prefix(Framing::Chunked, rbl, bb),
        wire_body(Framing::Chunked, rbl, bb + run, d, t),
    ensures
        run.len() > 0,
{
    if run.len() == 0 {
        assert(bb + run =~= bb);
        assert(bb.subrange(0, bb.len() as int) =~= bb);
        assert(has_complete_body_prefix(Framing::Chunked, rbl, bb));
    }
}

proof fn lemma_chunk_sizes(pcs: Seq<Seq<u8>>, dv: Seq<u8>, bb2: Seq<u8>, tv: Seq<Field>, rbl: BodyLimits, end: Seq<u8>)
    requires
        wire_body(Framing::Chunked, rbl, bb2, concat(pcs) + dv, tv),
        end == serialize_last_chunk(Seq::<Field>::empty()),
    ensures
        serialize_chunks(pcs.push(dv)) == serialize_chunks(pcs) + serialize_chunk(dv),
        concat(pcs.push(dv)) == concat(pcs) + dv,
        serialize_chunk(dv).len() <= 6 * dv.len(),
        concat(pcs.push(dv)).len() + 5 <= bb2.len(),
        end.len() == 5,
{
    lemma_concat_push(pcs, dv);
    lemma_serialize_chunks_push(pcs, dv);
    lemma_chunk_len(dv);
    lemma_chunked_body_len(bb2, concat(pcs) + dv, tv, rbl);
    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
}

pub proof fn lemma_chunk_bound(k: int, co: int, ui: int, bb: int, run: int, pb: int, chl: int, d: int, bb2: int, sc: int)
    requires
        co + k * bb <= k * ui + pb,
        k >= 8,
        sc == pb + chl,
        sc <= 6 * d,
        d + 5 <= bb2,
        bb2 == bb + run,
        bb >= 0,
        run >= 0,
    ensures
        co + (chl + 5) <= k * (ui + run),
{
    assert(6 * bb2 <= k * bb2) by (nonlinear_arith)
        requires
            k >= 8,
            bb2 >= 0,
    ;
    assert(k * bb2 == k * bb + k * run) by (nonlinear_arith)
        requires
            bb2 == bb + run,
    ;
    assert(k * (ui + run) == k * ui + k * run) by (nonlinear_arith);
}

#[verifier::spinoff_prover]
proof fn lemma_chunk_answer(
    cfg: ConnConfigView,
    req: RequestHead,
    interim: Seq<ResponseHead>,
    ib: Seq<u8>,
    hb: Seq<u8>,
    f: ResponseHead,
    bb: Seq<u8>,
    run: Seq<u8>,
    pcs: Seq<Seq<u8>>,
    dv: Seq<u8>,
    tv: Seq<Field>,
    end: Seq<u8>,
    cb: Seq<u8>,
    pb: Seq<u8>,
)
    requires
        wire_interims(ib, interim, cfg.resp_head_limits),
        resp_accepts(hb, f, cfg.resp_head_limits),
        is_final_status(f.status),
        response_framing(req.method, f, cfg.resp_body_limits) == RespFraming::Chunked,
        wire_body(Framing::Chunked, cfg.resp_body_limits, bb + run, concat(pcs) + dv, tv),
        end == serialize_last_chunk(Seq::<Field>::empty()),
        cb == emit_interims(req, interim, cfg) + serialize_response_head(forward_response_head(req, f, cfg)) + pb,
        pb == serialize_chunks(pcs),
    ensures
        ({
            let a = Answer {
                interim: interim,
                response: Response { head: f, body: concat(pcs.push(dv)), trailers: tv },
            };
            &&& wire_answer(ib + hb + (bb + run), req.method, a, cfg.resp_head_limits, cfg.resp_body_limits, false)
            &&& emit_answer(req, a, pcs.push(dv), cfg) == cb + (serialize_chunk(dv) + end)
        }),
{
    let a = Answer { interim: interim, response: Response { head: f, body: concat(pcs.push(dv)), trailers: tv } };
    lemma_concat_push(pcs, dv);
    lemma_serialize_chunks_push(pcs, dv);
    assert(wire_resp_body(RespFraming::Chunked, cfg.resp_body_limits, bb + run, concat(pcs.push(dv)), tv, false));
    assert(serialize_body(Framing::Chunked, pcs.push(dv), Seq::<Field>::empty()) == serialize_chunks(pcs.push(dv)) + end);
    assert(emit_answer(req, a, pcs.push(dv), cfg) =~= cb + (serialize_chunk(dv) + end));
}

impl Conn {
    /// Upstream octets of a chunked body: the M2 decoder.
    fn t_up_chunked(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Chunked,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        proof {
            reveal(Conn::body_ok);
        }
        let res = self.dec.decode(input);
        match res.status {
            StepStatus::Reject => {
                let r = self.chunk_reject(input, &res, Ghost(pre), out_upstream, out_client);
                proof {
                    lemma_empty_sub(out_client@);
                }
                r
            },
            StepStatus::NeedMore => self.chunk_more(input, &res, Ghost(pre), out_upstream, out_client),
            StepStatus::Done { .. } => self.chunk_done(input, &res, Ghost(pre), out_upstream, out_client),
        }
    }

    #[verifier::spinoff_prover]
    fn chunk_reject(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Conn>, out_upstream: &Vec<u8>, out_client: &Vec<u8>) -> (r: ConnStep)
        requires
            pre.inv_c(),
            !pre.closed,
            pre.rphase is Chunked,
            old(self).cfg == pre.cfg,
            old(self).dec.framing() == pre.dec.framing(),
            old(self).dec.limits() == pre.dec.limits(),
            old(self).dec.progress() == advance(pre.dec.progress(), input@, res.view(input@)),
            same_but_dec(pre, *old(self)) || true,
            decode_step_ok(Framing::Chunked, pre.config_c().resp_body_limits, pre.dec.progress(), input@, *res),
            res.status is Reject,
            ({
                let o = *old(self);
                &&& o.req == pre.req && o.rphase == pre.rphase && o.remaining == pre.remaining && o.taken == pre.taken
                &&& o.ninterim == pre.ninterim && o.info == pre.info && o.close_after == pre.close_after && o.early == pre.early && o.ceof == pre.ceof
                &&& o.ui == pre.ui && o.co == pre.co && o.ueof == pre.ueof && o.answers == pre.answers && o.ubs == pre.ubs
                &&& o.aps == pre.aps && o.ib == pre.ib && o.interim == pre.interim && o.hb == pre.hb && o.fin == pre.fin
                &&& o.bb == pre.bb && o.pcs == pre.pcs && o.pb == pre.pb && o.error == pre.error && o.cb == pre.cb
                &&& o.closed == pre.closed
            }),
        ensures
            step_ens(pre, *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@, out_client@, out_client@, r),
    {
        let ghost c = pre.config_c();
        self.closed = true;
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            pre.lemma_body_phase();
            reveal(Conn::body_ok);
            let pg = pre.dec.progress();
            let post = advance(pg, input@, res.view(input@));
            assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(post == pg) by {
                assert(post.consumed =~= pg.consumed);
                assert(post.data =~= pg.data);
            }
            assert(same_but_dec(pre, *self));
            lemma_close_same(pre, *self);
            lemma_hopeless_chunked(pre.ib@, pre.interim@, pre.hb@, pre.fin@->Some_0, pre.bb@, input@, pre.req_c(), c);
            assert(pre.view_c().ub + input@ =~= pre.ib@ + pre.hb@ + pre.bb@ + input@);
            lemma_empty_sub(pre.ui@);
            lemma_empty_sub(pre.co@);
            lemma_empty_sub(out_client@);
            lemma_up_ens(pre, *self, input@, out_upstream@, out_client@, out_client@, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    fn chunk_more(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Conn>, out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            pre.inv_c(),
            !pre.closed,
            pre.rphase is Chunked,
            old(self).cfg == pre.cfg,
            old(self).dec.inv(),
            old(self).dec.framing() == pre.dec.framing(),
            old(self).dec.limits() == pre.dec.limits(),
            old(self).dec.progress() == advance(pre.dec.progress(), input@, res.view(input@)),
            old(self).dec.finished() == !(res.status is NeedMore),
            decode_step_ok(Framing::Chunked, pre.config_c().resp_body_limits, pre.dec.progress(), input@, *res),
            res.status is NeedMore,
            ({
                let o = *old(self);
                &&& o.req == pre.req && o.rphase == pre.rphase && o.remaining == pre.remaining && o.taken == pre.taken
                &&& o.ninterim == pre.ninterim && o.info == pre.info && o.close_after == pre.close_after && o.early == pre.early && o.ceof == pre.ceof
                &&& o.ui == pre.ui && o.co == pre.co && o.ueof == pre.ueof && o.answers == pre.answers && o.ubs == pre.ubs
                &&& o.aps == pre.aps && o.ib == pre.ib && o.interim == pre.interim && o.hb == pre.hb && o.fin == pre.fin
                &&& o.bb == pre.bb && o.pcs == pre.pcs && o.pb == pre.pb && o.error == pre.error && o.cb == pre.cb
                &&& o.closed == pre.closed
            }),
        ensures
            step_ens(pre, *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        let ghost cl0 = out_client@;
        let ghost c = pre.config_c();
        proof {
            pre.lemma_body_phase();
            reveal(Conn::body_ok);
        }
        let cn = res.consumed;
        let ds = slice_subrange(input, res.data.start, res.data.end);
        let ghost dv = ds@;
        let ghost run = input@.subrange(0, cn as int);
        emit_chunk(ds, out_client);
        let ghost ch = serialize_chunk(dv);
        self.ui = Ghost(pre.ui@ + run);
        self.bb = Ghost(pre.bb@ + run);
        self.pcs = Ghost(pre.pcs@.push(dv));
        self.pb = Ghost(pre.pb@ + ch);
        self.cb = Ghost(pre.cb@ + ch);
        self.co = Ghost(pre.co@ + ch);
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= ch);
            assert(res.view(input@).data == dv);
            lemma_chunk_more(pre, *self, run, dv);
        }
        let w = !self.ceof && !self.awaiting();
        let r = ConnStep { consumed: cn, close: false, want_client_read: w };
        proof {
            self.lemma_phase();
            if cn == 0 {
                assert(pre.dec.progress().consumed == pre.bb@);
                assert(!has_complete_body_prefix(Framing::Chunked, c.resp_body_limits, pre.bb@ + input@));
                assert(resp_waiting_justified(pre.view_c(), input@, c));
            }
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }

    #[verifier::spinoff_prover]
    fn chunk_done(&mut self, input: &[u8], res: &StepResult, Ghost(pre): Ghost<Conn>, out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            pre.inv_c(),
            !pre.closed,
            pre.rphase is Chunked,
            old(self).cfg == pre.cfg,
            res.consumed <= input@.len(),
            res.data.wf(res.consumed as nat),
            res.view(input@).status is Done,
            wire_body(
                Framing::Chunked,
                pre.config_c().resp_body_limits,
                advance(pre.dec.progress(), input@, res.view(input@)).consumed,
                advance(pre.dec.progress(), input@, res.view(input@)).data,
                res.view(input@).status->Done_trailers,
            ),
            res.status is Done,
            ({
                let o = *old(self);
                &&& o.req == pre.req && o.rphase == pre.rphase && o.remaining == pre.remaining && o.taken == pre.taken
                &&& o.ninterim == pre.ninterim && o.info == pre.info && o.close_after == pre.close_after && o.early == pre.early && o.ceof == pre.ceof
                &&& o.ui == pre.ui && o.co == pre.co && o.ueof == pre.ueof && o.answers == pre.answers && o.ubs == pre.ubs
                &&& o.aps == pre.aps && o.ib == pre.ib && o.interim == pre.interim && o.hb == pre.hb && o.fin == pre.fin
                &&& o.bb == pre.bb && o.pcs == pre.pcs && o.pb == pre.pb && o.error == pre.error && o.cb == pre.cb
                &&& o.closed == pre.closed
            }),
        ensures
            step_ens(pre, *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        let ghost cl0 = out_client@;
        let ghost c = pre.config_c();
        proof {
            pre.lemma_body_phase();
            reveal(Conn::body_ok);
        }
        let cn = res.consumed;
        let ds = slice_subrange(input, res.data.start, res.data.end);
        let ghost dv = ds@;
        let ghost run = input@.subrange(0, cn as int);
        let ghost tv = res.view(input@).status->Done_trailers;
        emit_chunk(ds, out_client);
        let end = lit_end_chunk();
        push_lit(end.as_slice(), out_client);
        let ghost ps = pre.pcs@.push(dv);
        let ghost a = Answer {
            interim: pre.interim@,
            response: Response { head: pre.fin@->Some_0, body: concat(ps), trailers: tv },
        };
        let ghost u = pre.ib@ + pre.hb@ + (pre.bb@ + run);
        self.ui = Ghost(pre.ui@ + run);
        self.co = Ghost(pre.co@ + (serialize_chunk(dv) + end@));
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= serialize_chunk(dv) + end@);
            assert(res.view(input@).data == dv);
            lemma_chunk_done(pre, *self, run, dv, tv, end@, u, a, ps);
        }
        proof {
            lemma_gd_carry(pre, *self);
        }
        self.complete_answer(Ghost(u), Ghost(a), Ghost(ps));
        let r = self.close_after_answer(cn, input.len());
        proof {
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }
}

/// Octets of a close-delimited body, within the content limit: written as one chunk.
#[verifier::spinoff_prover]
proof fn lemma_until_a(pre: Conn, post: Conn, run: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Until,
        pre.bb@.len() + run.len() <= pre.config_c().resp_body_limits.max_content_length,
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.taken == pre.taken + run.len(),
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pcs@ == pre.pcs@.push(run),
        post.pb@ == pre.pb@ + serialize_chunk(run),
        post.cb@ == pre.cb@ + serialize_chunk(run),
        post.co@ == pre.co@ + serialize_chunk(run),
    ensures
        post.base_ok(),
        post.done_ok(),
        post.cur_ok(),
{
    hide(closes_after);
    let c = pre.config_c();
    let ch = serialize_chunk(run);
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == pre.req_c());
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        reveal(Conn::open_ok);
        assert(post.view_c().ub =~= pre.view_c().ub + run);
        assert(post.ui@ =~= concat(post.ubs@) + post.view_c().ub);
        assert(post.co@ =~= concat(emit_answers(pre.heads_c(), pre.answers@, pre.aps@, c)) + post.cb@);
        assert(upstream_ended(post.hist_c(), post.view_c()) == false);
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
        assert(post.cb@ =~= emit_interims(post.req_c(), post.interim@, c) + serialize_response_head(
            forward_response_head(post.req_c(), post.fin@->Some_0, c),
        ) + post.pb@);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_until_b(pre: Conn, post: Conn, run: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Until,
        pre.bb@.len() + run.len() <= pre.config_c().resp_body_limits.max_content_length,
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.taken == pre.taken + run.len(),
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pcs@ == pre.pcs@.push(run),
        post.pb@ == pre.pb@ + serialize_chunk(run),
        post.cb@ == pre.cb@ + serialize_chunk(run),
        post.co@ == pre.co@ + serialize_chunk(run),
    ensures
        post.body_ok(),
{
    let c = pre.config_c();
    let ch = serialize_chunk(run);
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == pre.req_c());
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
        lemma_serialize_chunks_push(pre.pcs@, run);
        lemma_concat_push(pre.pcs@, run);
        lemma_chunk_len(run);
        assert(post.rf_c() == pre.rf_c());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_until_c(pre: Conn, post: Conn, run: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Until,
        pre.bb@.len() + run.len() <= pre.config_c().resp_body_limits.max_content_length,
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.taken == pre.taken + run.len(),
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pcs@ == pre.pcs@.push(run),
        post.pb@ == pre.pb@ + serialize_chunk(run),
        post.cb@ == pre.cb@ + serialize_chunk(run),
        post.co@ == pre.co@ + serialize_chunk(run),
    ensures
        post.open_ok(),
{
    let c = pre.config_c();
    let ch = serialize_chunk(run);
    assert(post.heads_c() == pre.heads_c());
    assert(post.req_c() == pre.req_c());
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
        reveal(Conn::base_ok);
        lemma_chunk_len(run);
        assert(post.kc() == pre.kc());
        assert(pre.kc() >= 8);
        assert(post.kc() * post.bb@.len() == pre.kc() * pre.bb@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.bb@.len() == pre.bb@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        assert(post.kc() * post.ui@.len() == pre.kc() * pre.ui@.len() + pre.kc() * run.len()) by (nonlinear_arith)
            requires
                post.ui@.len() == pre.ui@.len() + run.len(),
                post.kc() == pre.kc(),
        ;
        lemma_amp_le(pre.kc(), run.len() as int, 6);
        assert(post.view_c().cur == pre.view_c().cur);
        assert(post.view_c().answers == pre.view_c().answers);
        assert(post.view_c().reqs == pre.view_c().reqs);
        assert(awaiting_response(post.view_c()) == awaiting_response(pre.view_c()));
        assert(exchange_closes(post.view_c(), c) == exchange_closes(pre.view_c(), c));
        assert(post.co@.len() == pre.co@.len() + ch.len());
        assert(post.pb@.len() == pre.pb@.len() + ch.len());
    }
}

proof fn lemma_until_more(pre: Conn, post: Conn, run: Seq<u8>)
    requires
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Until,
        pre.bb@.len() + run.len() <= pre.config_c().resp_body_limits.max_content_length,
        post.cfg == pre.cfg,
        post.req == pre.req,
        post.rphase == pre.rphase,
        post.taken == pre.taken + run.len(),
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ueof == pre.ueof,
        post.error == pre.error,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.ui@ == pre.ui@ + run,
        post.bb@ == pre.bb@ + run,
        post.pcs@ == pre.pcs@.push(run),
        post.pb@ == pre.pb@ + serialize_chunk(run),
        post.cb@ == pre.cb@ + serialize_chunk(run),
        post.co@ == pre.co@ + serialize_chunk(run),
    ensures
        post.inv_c(),
{
    lemma_until_a(pre, post, run);
    lemma_until_b(pre, post, run);
    lemma_until_c(pre, post, run);
}

impl Conn {
    /// Upstream octets of a close-delimited body: re-framed as one chunk at once (D-084);
    /// beyond the content limit the answer cannot be accepted: close.
    #[verifier::spinoff_prover]
    fn t_up_until(&mut self, input: &[u8], out_upstream: &Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            old(self).rphase is Until,
        ensures
            step_ens(*old(self), *final(self), ConnEvent::UpstreamData, input@, out_upstream@, out_upstream@,
                old(out_client)@, final(out_client)@, r),
    {
        if input.len() == 0 {
            let r = self.t_noop(ConnEvent::UpstreamData, input, out_upstream, out_client);
            proof {
                lemma_empty_sub(out_client@);
            }
            return r;
        }
        let ghost pre = *self;
        let ghost cl0 = out_client@;
        let ghost c = self.cfg.view();
        proof {
            pre.lemma_body_phase();
            reveal(Conn::body_ok);
        }
        let avail = input.len();
        let maxc = self.cfg.resp_body_limits.max_content_length;
        if avail as u64 > maxc - self.taken {
            self.closed = true;
            let r = ConnStep { consumed: 0, close: true, want_client_read: false };
            proof {
                assert(same_but_dec(pre, *self));
                lemma_close_same(pre, *self);
                lemma_hopeless_until(pre.ib@, pre.interim@, pre.hb@, pre.fin@->Some_0, pre.bb@, input@, pre.req_c(), c);
                assert(pre.view_c().ub + input@ =~= pre.ib@ + pre.hb@ + pre.bb@ + input@);
                lemma_empty_sub(pre.ui@);
                lemma_empty_sub(pre.co@);
                lemma_empty_sub(out_client@);
                lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
            }
            return r;
        }
        emit_chunk(input, out_client);
        let ghost run = input@;
        let ghost ch = serialize_chunk(run);
        self.taken = self.taken + avail as u64;
        self.ui = Ghost(pre.ui@ + run);
        self.bb = Ghost(pre.bb@ + run);
        self.pcs = Ghost(pre.pcs@.push(run));
        self.pb = Ghost(pre.pb@ + ch);
        self.cb = Ghost(pre.cb@ + ch);
        self.co = Ghost(pre.co@ + ch);
        proof {
            assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= ch);
            lemma_until_more(pre, *self, run);
        }
        let w = !self.ceof && !self.awaiting();
        let r = ConnStep { consumed: avail, close: false, want_client_read: w };
        proof {
            self.lemma_phase();
            assert(input@.subrange(0, avail as int) =~= run);
            lemma_up_ens(pre, *self, input@, out_upstream@, cl0, out_client@, r);
        }
        r
    }
}

/// Two accepted request heads at the start of the same octets are the same.
/// `expect_head` decided by the one accepted head prefix of the input.
pub proof fn lemma_expect_head_at(input: Seq<u8>, n0: int, h0: RequestHead, hl: Limits)
    requires
        0 <= n0 <= input.len(),
        accepts(input.subrange(0, n0), h0, hl),
    ensures
        expect_head(input, hl) == !expect_value_ok(h0.fields),
{
    if expect_head(input, hl) {
        let (n, h) = choose|n: int, h: RequestHead|
            0 <= n <= input.len() && #[trigger] accepts(input.subrange(0, n), h, hl) && !expect_value_ok(h.fields);
        lemma_accepts_same(input, n, h, n0, h0, hl);
    }
}

/// No accepted head prefix: no `expect_head`.
pub proof fn lemma_no_expect_head(input: Seq<u8>, hl: Limits)
    requires
        !has_accepted_prefix(input, hl),
    ensures
        !expect_head(input, hl),
{
    if expect_head(input, hl) {
        let (n, h) = choose|n: int, h: RequestHead|
            0 <= n <= input.len() && #[trigger] accepts(input.subrange(0, n), h, hl) && !expect_value_ok(h.fields);
        assert(has_accepted_prefix(input, hl));
    }
}

pub proof fn lemma_accepts_same(input: Seq<u8>, n1: int, h1: RequestHead, n2: int, h2: RequestHead, hl: Limits)
    requires
        0 <= n1 <= input.len(),
        0 <= n2 <= input.len(),
        accepts(input.subrange(0, n1), h1, hl),
        accepts(input.subrange(0, n2), h2, hl),
    ensures
        n1 == n2,
        h1 == h2,
{
    let b1 = input.subrange(0, n1);
    let b2 = input.subrange(0, n2);
    assert(b1.is_prefix_of(input)) by {
        assert(input.subrange(0, b1.len() as int) =~= b1);
    }
    assert(b2.is_prefix_of(input)) by {
        assert(input.subrange(0, b2.len() as int) =~= b2);
    }
    if n1 <= n2 {
        crate::proofs::m4_answer::lemma_two_prefixes(b1, b2, input);
        crate::theorems::lemma_prefix_free(b1, h1, b2, h2);
    } else {
        crate::proofs::m4_answer::lemma_two_prefixes(b2, b1, input);
        crate::theorems::lemma_prefix_free(b2, h2, b1, h1);
    }
    crate::proofs::head::lemma_head_unique(b1, h1, h2);
}

/// The request side moved in a client step, nothing else changed (`post.req` is the proxy after
/// the step `r0`); with `grow` the step started a request while none was outstanding, whose
/// head `ninfo` describes.
#[verifier::spinoff_prover]
proof fn lemma_client_progress(pre: Conn, post: Conn, input: Seq<u8>, up0: Seq<u8>, up1: Seq<u8>, r0: ProxyStep, grow: bool)
    requires
        pre.inv_c(),
        !pre.closed,
        !awaiting_response(pre.view_c()),
        step_ok(pre.req, post.req, input, up0, up1, r0),
        shape_ok(pre.req, post.req, input, r0),
        !pre.req.closed(),
        r0.consumed > 0,
        !(r0.status is Rejected),
        grow == (pre.rphase is Idle),
        post.cfg == pre.cfg,
        post.rphase == (if grow { RPhase::Head } else { pre.rphase }),
        post.ninterim == (if grow { 0 } else { pre.ninterim }),
        grow ==> forall|n: int, h: RequestHead|
            0 <= n <= input.len() && #[trigger] accepts(input.subrange(0, n), h, pre.config_c().proxy.head_limits)
                ==> post.info.matches(h) && post.info.matches_gd(h, pre.config_c().proxy.body_limits),
        !grow ==> post.info == pre.info,
        post.remaining == pre.remaining,
        post.taken == pre.taken,
        post.dec == pre.dec,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.ceof == pre.ceof,
        post.closed == pre.closed,
        post.ui == pre.ui,
        post.co == pre.co,
        post.ueof == pre.ueof,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.bb == pre.bb,
        post.pcs == pre.pcs,
        post.pb == pre.pb,
        post.error == pre.error,
        post.cb == pre.cb,
    ensures
        post.inv_c(),
{
    reveal(step_ok);
    reveal(shape_ok);
    let c = pre.config_c();
    let ov = pre.view_c();
    let nv = post.view_c();
    let k = pre.answers@.len();
    let heads = pre.heads_c();
    let heads2 = post.heads_c();
    pre.lemma_phase();
    assert(!pre.ceof) by {
        reveal(Conn::open_ok);
    }
    assert(pre.base_ok() && pre.done_ok() && pre.cur_ok() && pre.body_ok() && pre.open_ok());
    assert(pre.req.config() == c.proxy) by {
        reveal(Conn::base_ok);
    }
    if grow {
        assert(ov.cur is None) by {
            reveal(Conn::open_ok);
            reveal(Conn::cur_ok);
            if ov.cur is Some {
                assert(exchange_closes(ov, c));
            }
        }
        // the new head
        let h = if post.req.cur_v() is Some { post.req.cur_v()->Some_0 } else { post.req.reqs_v().last().head };
        assert(heads2 =~= heads.push(h)) by {
            if post.req.cur_v() is Some {
                assert(post.req.reqs_v() == pre.req.reqs_v());
            } else {
                assert(post.req.reqs_v() == pre.req.reqs_v().push(post.req.reqs_v().last()));
            }
        }
        assert(post.info.matches(h));
        assert(post.info.matches_gd(h, c.proxy.body_limits));
        assert(heads.len() == k) by {
            reveal(Conn::cur_ok);
        }
        assert(post.req_c() == h);
        assert(forall|i: int| 0 <= i < k ==> heads2[i] == heads[i]);
        assert(post.base_ok()) by {
            reveal(Conn::base_ok);
        }
        assert(post.done_ok()) by {
            reveal(Conn::done_ok);
            lemma_answers_heads(pre.ubs@, heads, heads2, pre.answers@, pre.aps@, upstream_ended(pre.hist_c(), ov), c);
            assert(upstream_ended(post.hist_c(), nv) == upstream_ended(pre.hist_c(), ov));
            // D-104: the request before the new one is no GET/DELETE with content, else its
            // completed exchange would close (`exchange_closes`), and the connection is open.
            reveal(no_gd_before_last);
            assert forall|i: int| 0 <= i < heads2.len() - 1 implies !content_on_get_delete(
                #[trigger] heads2[i],
                c.proxy.body_limits,
            ) by {
                assert(heads2[i] == heads[i]);
                if i == k - 1 && content_on_get_delete(heads[i], c.proxy.body_limits) {
                    assert(closes_after(heads.last(), ov.answers.last().response.head, c));
                    assert(exchange_closes(ov, c));
                    reveal(Conn::open_ok);
                }
            }
        }
        assert(post.cur_ok()) by {
            reveal(Conn::cur_ok);
            reveal(Conn::open_ok);
            let e = Seq::<Seq<u8>>::empty();
            assert(concat(e) =~= Seq::<u8>::empty());
            assert(pre.ib@ =~= concat(e));
            assert(pre.interim@ =~= Seq::<ResponseHead>::empty());
            assert(wire_interims(pre.ib@, pre.interim@, c.resp_head_limits));
            assert(emit_interims(h, pre.interim@, c) =~= Seq::<u8>::empty());
            assert(pre.cb@ =~= Seq::<u8>::empty());
            assert(post.cb@ =~= emit_interims(h, post.interim@, c) + error_octets(post.error@));
        }
        assert(post.body_ok()) by {
            reveal(Conn::body_ok);
        }
        assert(post.open_ok()) by {
            reveal(Conn::open_ok);
            reveal(Conn::cur_ok);
            assert(heads2.len() == k + 1);
            assert(!exchange_closes(nv, c));
            if post.req.closed() {
                assert(r0.status is Closed);
                assert(post.req.cur_v() is None);
                assert(awaiting_response(nv));
            }
        }
    } else {
        assert(ov.cur is Some) by {
            reveal(Conn::cur_ok);
        }
        assert(heads2 =~= heads) by {
            if post.req.cur_v() is None {
                assert(post.req.reqs_v() == pre.req.reqs_v().push(post.req.reqs_v().last()));
                assert(post.req.reqs_v().last().head == ov.cur->Some_0);
            } else {
                assert(post.req.reqs_v() == pre.req.reqs_v() && post.req.cur_v() == pre.req.cur_v());
            }
        }
        assert(post.req_c() == pre.req_c());
        assert(post.base_ok()) by {
            reveal(Conn::base_ok);
        }
        assert(post.done_ok()) by {
            reveal(Conn::done_ok);
            assert(upstream_ended(post.hist_c(), nv) == upstream_ended(pre.hist_c(), ov));
        }
        assert(post.cur_ok()) by {
            reveal(Conn::cur_ok);
            reveal(Conn::open_ok);
            assert(pre.error@ is None);
        }
        assert(post.body_ok()) by {
            reveal(Conn::body_ok);
            assert(post.rf_c() == pre.rf_c());
        }
        assert(post.open_ok()) by {
            reveal(Conn::open_ok);
            assert(nv.answers == ov.answers);
            assert(!exchange_closes(nv, c)) by {
                reveal(Conn::cur_ok);
            }
            if post.req.closed() {
                assert(r0.status is Closed);
                assert(post.req.cur_v() is None);
                assert(heads2.len() == k + 1) by {
                    reveal(Conn::cur_ok);
                }
                assert(awaiting_response(nv));
            }
        }
    }
}

/// The request side waited (consumed nothing) or rejected: the view is unchanged.
#[verifier::spinoff_prover]
proof fn lemma_client_same(pre: Conn, post: Conn, input: Seq<u8>, up0: Seq<u8>, up1: Seq<u8>, r0: ProxyStep)
    requires
        pre.inv_c(),
        !pre.closed,
        step_ok(pre.req, post.req, input, up0, up1, r0),
        shape_ok(pre.req, post.req, input, r0),
        r0.consumed == 0,
        post.cfg == pre.cfg,
        post.rphase == pre.rphase,
        post.ninterim == pre.ninterim,
        post.info == pre.info,
        post.remaining == pre.remaining,
        post.taken == pre.taken,
        post.dec == pre.dec,
        post.close_after == pre.close_after,
        post.early == pre.early,
        post.ceof == pre.ceof,
        post.ui == pre.ui,
        post.co == pre.co,
        post.ueof == pre.ueof,
        post.answers == pre.answers,
        post.ubs == pre.ubs,
        post.aps == pre.aps,
        post.ib == pre.ib,
        post.interim == pre.interim,
        post.hb == pre.hb,
        post.fin == pre.fin,
        post.bb == pre.bb,
        post.pcs == pre.pcs,
        post.pb == pre.pb,
        post.error == pre.error,
        post.cb == pre.cb,
        !post.closed ==> post.closed == pre.closed && r0.status is NeedInput && !pre.req.closed(),
    ensures
        post.view_c() == pre.view_c(),
        post.heads_c() == pre.heads_c(),
        post.base_ok(),
        post.done_ok(),
        post.cur_ok(),
        post.body_ok(),
        post.closed ==> post.open_ok(),
        !post.closed ==> post.inv_c(),
        post.hist_c().ci == pre.hist_c().ci,
{
    reveal(step_ok);
    reveal(shape_ok);
    assert(input.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(pre.req.consumed() + Seq::<u8>::empty() =~= pre.req.consumed());
    assert(post.view_c() == pre.view_c());
    assert(post.heads_c() == pre.heads_c());
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        assert(upstream_ended(post.hist_c(), post.view_c()) == upstream_ended(pre.hist_c(), pre.view_c()));
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
    }
}

impl Conn {
    /// Client octets while the proxy is not waiting for an answer: the M3 request side, one
    /// request at a time.
    #[verifier::spinoff_prover]
    fn t_client(&mut self, input: &[u8], out_upstream: &mut Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep)
        requires
            old(self).inv_c(),
            !old(self).closed,
            !awaiting_response(old(self).view_c()),
        ensures
            step_ens(*old(self), *final(self), ConnEvent::ClientData, input@, old(out_upstream)@, final(out_upstream)@,
                old(out_client)@, final(out_client)@, r),
    {
        let ghost pre = *self;
        let ghost up0 = out_upstream@;
        let ghost c = self.cfg.view();
        let ghost hl = c.proxy.head_limits;
        proof {
            reveal(Conn::base_ok);
            reveal(Conn::open_ok);
            assert(!pre.req.closed());
            assert(proxy_config_wf(c.proxy));
        }
        let grow = matches!(self.rphase, RPhase::Idle);
        let mut ninfo = self.info;
        // D-105: the input starts with an M1-accepted head whose Expect is not acceptable.
        let mut ebad = false;
        if grow {
            let pr0 = parse_request_head(input, &self.cfg.proxy.head_limits);
            match pr0 {
                ParseResult::Complete { head: hs, consumed: n0 } => {
                    proof {
                        assert(hs.wf(input@.len())) by {
                            assert forall|i: int| 0 <= i < hs.fields@.len() implies (#[trigger] hs.fields@[i]).wf(
                                input@.len(),
                            ) by {
                                assert(hs.fields@[i].wf(n0 as nat));
                            }
                        }
                    }
                    ninfo = req_info(&hs, input, &self.cfg.proxy.body_limits);
                    ebad = expect_bad_exec(&hs, input);
                    proof {
                        assert forall|n: int, h: RequestHead|
                            0 <= n <= input@.len() && #[trigger] accepts(input@.subrange(0, n), h, hl) implies ninfo.matches(h) && ninfo.matches_gd(h, c.proxy.body_limits) by {
                            lemma_accepts_same(input@, n, h, n0 as int, hs.view(input@), hl);
                        }
                        lemma_expect_head_at(input@, n0 as int, hs.view(input@), hl);
                    }
                },
                ParseResult::Incomplete => {
                    proof {
                        assert forall|n: int, h: RequestHead|
                            0 <= n <= input@.len() && #[trigger] accepts(input@.subrange(0, n), h, hl) implies ninfo.matches(h) && ninfo.matches_gd(h, c.proxy.body_limits) by {
                            assert(has_accepted_prefix(input@, hl));
                        }
                        lemma_no_expect_head(input@, hl);
                    }
                },
                ParseResult::Reject => {
                    proof {
                        assert forall|n: int, h: RequestHead|
                            0 <= n <= input@.len() && #[trigger] accepts(input@.subrange(0, n), h, hl) implies ninfo.matches(h) && ninfo.matches_gd(h, c.proxy.body_limits) by {
                            let e = Seq::<u8>::empty();
                            assert(input@ + e =~= input@);
                            assert(has_accepted_prefix(input@ + e, hl));
                        }
                        let e = Seq::<u8>::empty();
                        assert(input@ + e =~= input@);
                        assert(!has_accepted_prefix(input@ + e, hl));
                        lemma_no_expect_head(input@, hl);
                    }
                },
            }
        }
        let r0 = self.req.step_shaped(input, out_upstream);
        let ghost mid = *self;
        proof {
            reveal(step_ok);
        }
        match r0.status {
            ProxyStatus::Rejected => {
                proof {
                    reveal(shape_ok);
                }
                self.client_reject(input, r0, ebad, Ghost(pre), Ghost(up0), out_upstream, out_client)
            },
            _ => {
                if r0.consumed == 0 {
                    proof {
                        reveal(shape_ok);
                        lemma_client_same(pre, *self, input@, up0, out_upstream@, r0);
                    }
                    let w = !self.ceof && !self.awaiting();
                    let r = ConnStep { consumed: 0, close: false, want_client_read: w };
                    proof {
                        reveal(step_ens);
                        reveal(shape_ok);
                        lemma_mono(pre, *self);
                        lemma_empty_sub(out_client@);
                        lemma_empty_sub(pre.ui@);
                        lemma_empty_sub(pre.co@);
                        lemma_empty_sub(input@);
                        pre.lemma_inv();
                        self.lemma_inv();
                        assert(self.hist_c().uo == pre.hist_c().uo + out_upstream@.subrange(up0.len() as int,
                            out_upstream@.len() as int));
                    }
                    r
                } else {
                    if grow {
                        self.rphase = RPhase::Head;
                        self.ninterim = 0;
                        self.info = ninfo;
                    }
                    proof {
                        lemma_client_progress(pre, *self, input@, up0, out_upstream@, r0, grow);
                    }
                    let w = !self.ceof && !self.awaiting();
                    let r = ConnStep { consumed: r0.consumed, close: false, want_client_read: w };
                    proof {
                        reveal(step_ens);
                        reveal(shape_ok);
                        lemma_mono(pre, *self);
                        lemma_empty_sub(out_client@);
                        lemma_empty_sub(pre.ui@);
                        lemma_empty_sub(pre.co@);
                        pre.lemma_inv();
                        self.lemma_inv();
                        assert(!pre.ceof);
                    }
                    r
                }
            },
        }
    }

    #[verifier::spinoff_prover]
    fn client_reject(
        &mut self,
        input: &[u8],
        r0: ProxyStep,
        ebad: bool,
        Ghost(pre): Ghost<Conn>,
        Ghost(up0): Ghost<Seq<u8>>,
        out_upstream: &Vec<u8>,
        out_client: &mut Vec<u8>,
    ) -> (r: ConnStep)
        requires
            pre.inv_c(),
            !pre.closed,
            !awaiting_response(pre.view_c()),
            !pre.req.closed(),
            step_ok(pre.req, old(self).req, input@, up0, out_upstream@, r0),
            shape_ok(pre.req, old(self).req, input@, r0),
            r0.status is Rejected,
            r0.consumed == 0,
            pre.req.config() == pre.config_c().proxy,
            pre.rphase is Idle ==> ebad == expect_head(input@, pre.config_c().proxy.head_limits),
            ({
                let o = *old(self);
                &&& o.cfg == pre.cfg && o.rphase == pre.rphase && o.remaining == pre.remaining && o.taken == pre.taken
                &&& o.ninterim == pre.ninterim && o.info == pre.info && o.close_after == pre.close_after && o.ceof == pre.ceof
                &&& o.ui == pre.ui && o.co == pre.co && o.ueof == pre.ueof && o.answers == pre.answers && o.ubs == pre.ubs
                &&& o.aps == pre.aps && o.ib == pre.ib && o.interim == pre.interim && o.hb == pre.hb && o.fin == pre.fin
                &&& o.bb == pre.bb && o.pcs == pre.pcs && o.pb == pre.pb && o.error == pre.error && o.cb == pre.cb
                &&& o.closed == pre.closed && o.dec == pre.dec && o.early == pre.early
            }),
        ensures
            step_ens(pre, *final(self), ConnEvent::ClientData, input@, up0, out_upstream@, old(out_client)@,
                final(out_client)@, r),
    {
        let ghost cl0 = out_client@;
        let ghost c = pre.config_c();
        self.closed = true;
        proof {
            lemma_client_same(pre, *self, input@, up0, out_upstream@, r0);
        }
        let idle = matches!(self.rphase, RPhase::Idle);
        let bare = idle || matches!(self.rphase, RPhase::Head);
        if bare {
            let ghost mid = *self;
            // D-105: 417 for a refused head with an Expect other than exactly 100-continue.
            let st: u16 = if idle && ebad {
                417
            } else {
                400
            };
            emit_error(st, out_client);
            let ghost err = error_response(st as nat);
            self.co = Ghost(mid.co@ + err);
            self.cb = Ghost(mid.cb@ + err);
            self.error = Ghost(Some(st as nat));
            proof {
                assert(out_client@.subrange(cl0.len() as int, out_client@.len() as int) =~= err);
                assert(pre.rphase is Head ==> pre.view_c().cur is Some) by {
                    reveal(Conn::done_ok);
                    reveal(Conn::cur_ok);
                    pre.lemma_phase();
                }
                lemma_add_400(pre, mid, *self, st as nat);
            }
        } else {
            proof {
                lemma_empty_sub(out_client@);
                lemma_empty_sub(pre.co@);
            }
        }
        let r = ConnStep { consumed: 0, close: true, want_client_read: false };
        proof {
            lemma_reject_nma(pre.req, self.req, input@, up0, out_upstream@, r0);
            assert(pre.fin@ is None ==> (pre.rphase is Idle || pre.rphase is Head)) by {
                reveal(Conn::cur_ok);
            }
            pre.lemma_phase();
            assert(pre.rphase is Idle <==> pre.view_c().cur is None) by {
                reveal(Conn::cur_ok);
                reveal(Conn::done_ok);
                reveal(Conn::open_ok);
                if pre.rphase is Idle && pre.view_c().cur is Some {
                    assert(exchange_closes(pre.view_c(), c));
                }
            }
            lemma_reject_ens(pre, *self, input@, up0, out_upstream@, cl0, out_client@, r);
        }
        r
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reject_ens(pre: Conn, post: Conn, input: Seq<u8>, up0: Seq<u8>, up1: Seq<u8>, cl0: Seq<u8>, cl1: Seq<u8>, r: ConnStep)
    requires
        pre.inv_c(),
        !pre.closed,
        !awaiting_response(pre.view_c()),
        post.inv_c(),
        post.closed,
        post.cfg == pre.cfg,
        post.ceof == pre.ceof,
        post.ueof == pre.ueof,
        post.ui == pre.ui,
        post.view_c().reqs == pre.view_c().reqs,
        post.view_c().cur == pre.view_c().cur,
        post.view_c().answers == pre.view_c().answers,
        post.view_c().ub == pre.view_c().ub,
        post.view_c().fin == pre.view_c().fin,
        post.view_c().interim == pre.view_c().interim,
        post.view_c().bb == pre.view_c().bb,
        post.early == pre.early,
        post.answers == pre.answers,
        post.req.reqs_v() == pre.req.reqs_v(),
        post.req.consumed() == pre.req.consumed(),
        post.req.emitted() == pre.req.emitted() + up1.subrange(up0.len() as int, up1.len() as int),
        up0.is_prefix_of(up1),
        cl0.is_prefix_of(cl1),
        post.co@ == pre.co@ + cl1.subrange(cl0.len() as int, cl1.len() as int),
        nothing_more_accepted(pre.req.consumed() + input, post.req.consumed().len(), pre.config_c().proxy),
        post.error != pre.error ==> post.error@ == Some(400nat) || (post.error@ == Some(417nat) && pre.view_c().cur is None
            && expect_head(input, pre.config_c().proxy.head_limits)),
        pre.view_c().cur is None && expect_head(input, pre.config_c().proxy.head_limits) ==> post.error@ == Some(417nat),
        pre.fin@ is None ==> post.error@ is Some,
        r == (ConnStep { consumed: 0, close: true, want_client_read: false }),
    ensures
        step_ens(pre, post, ConnEvent::ClientData, input, up0, up1, cl0, cl1, r),
{
    reveal(step_ens);
    lemma_mono(pre, post);
    lemma_empty_sub(pre.ui@);
    assert(input.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(pre.req.consumed() + Seq::<u8>::empty() =~= pre.req.consumed());
    pre.lemma_inv();
    post.lemma_inv();
    assert(post.view_c().fin == pre.fin@);
}

proof fn lemma_reject_nma(p0: Proxy, p1: Proxy, input: Seq<u8>, up0: Seq<u8>, up1: Seq<u8>, r0: ProxyStep)
    requires
        step_ok(p0, p1, input, up0, up1, r0),
        r0.status is Rejected,
        !p0.closed(),
        r0.consumed == 0,
    ensures
        nothing_more_accepted(p0.consumed() + input, p1.consumed().len(), p0.config()),
        p1.consumed() == p0.consumed(),
        p1.emitted() == p0.emitted() + up1.subrange(up0.len() as int, up1.len() as int),
        up0.is_prefix_of(up1),
        p1.inv(),
        p1.config() == p0.config(),
        p1.emitted().len() <= (8 + p1.config().pseudonym.len()) * p1.consumed().len(),
{
    reveal(step_ok);
    assert(input.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(p0.consumed() + Seq::<u8>::empty() =~= p0.consumed());
}

/// A 400 (or, with no request outstanding, a 417) written while no final head is consumed.
#[verifier::spinoff_prover]
proof fn lemma_add_400(pre: Conn, mid: Conn, post: Conn, st: nat)
    requires
        st == 400 || (st == 417 && pre.rphase is Idle),
        pre.inv_c(),
        !pre.closed,
        pre.rphase is Idle || pre.rphase is Head,
        pre.rphase is Head ==> pre.view_c().cur is Some,
        mid.base_ok(),
        mid.done_ok(),
        mid.cur_ok(),
        mid.body_ok(),
        mid.open_ok(),
        mid.closed,
        mid.rphase == pre.rphase,
        mid.view_c() == pre.view_c(),
        mid.heads_c() == pre.heads_c(),
        mid.co == pre.co,
        mid.cb == pre.cb,
        mid.error == pre.error,
        mid.cfg == pre.cfg,
        mid.ui == pre.ui,
        mid.bb == pre.bb,
        mid.pb == pre.pb,
        post.cfg == mid.cfg,
        post.req == mid.req,
        post.rphase == mid.rphase,
        post.remaining == mid.remaining,
        post.taken == mid.taken,
        post.dec == mid.dec,
        post.ninterim == mid.ninterim,
        post.info == mid.info,
        post.close_after == mid.close_after,
        post.early == mid.early,
        mid.early == pre.early,
        post.ceof == mid.ceof,
        post.closed == mid.closed,
        post.ui == mid.ui,
        post.ueof == mid.ueof,
        post.answers == mid.answers,
        post.ubs == mid.ubs,
        post.aps == mid.aps,
        post.ib == mid.ib,
        post.interim == mid.interim,
        post.hb == mid.hb,
        post.fin == mid.fin,
        post.bb == mid.bb,
        post.pcs == mid.pcs,
        post.pb == mid.pb,
        post.co@ == mid.co@ + error_response(st),
        post.cb@ == mid.cb@ + error_response(st),
        post.error@ == Some(st),
    ensures
        post.inv_c(),
{
    let c = pre.config_c();
    let err = error_response(st);
    lemma_error_len(st);
    assert(pre.error@ is None && pre.co@.len() <= pre.kc() * pre.ui@.len()) by {
        reveal(Conn::open_ok);
        reveal(Conn::cur_ok);
    }
    assert(post.heads_c() == mid.heads_c());
    assert(post.req_c() == mid.req_c());
    assert(post.base_ok()) by {
        reveal(Conn::base_ok);
    }
    assert(post.done_ok()) by {
        reveal(Conn::done_ok);
        assert(post.co@ =~= concat(emit_answers(mid.heads_c(), mid.answers@, mid.aps@, c)) + post.cb@);
        assert(post.view_c().ub == mid.view_c().ub);
        assert(upstream_ended(post.hist_c(), post.view_c()) == upstream_ended(mid.hist_c(), mid.view_c()));
    }
    assert(post.cur_ok()) by {
        reveal(Conn::cur_ok);
        if pre.rphase is Idle {
            assert(mid.cb@ =~= Seq::<u8>::empty());
            assert(post.cb@ =~= error_octets(post.error@));
        } else {
            assert(mid.cb@ =~= emit_interims(mid.req_c(), mid.interim@, c));
            assert(post.cb@ =~= emit_interims(mid.req_c(), mid.interim@, c) + error_octets(post.error@));
        }
    }
    assert(post.body_ok()) by {
        reveal(Conn::body_ok);
    }
    assert(post.open_ok()) by {
        reveal(Conn::open_ok);
        assert(post.kc() == pre.kc());
    }
}

impl ConnectionCore for Conn {
    closed spec fn inv(&self) -> bool {
        self.inv_c()
    }

    closed spec fn config(&self) -> ConnConfigView {
        self.config_c()
    }

    closed spec fn hist(&self) -> ConnHist {
        self.hist_c()
    }

    closed spec fn view(&self) -> ConnView {
        self.view_c()
    }

    closed spec fn closed(&self) -> bool {
        self.closed
    }

    fn new(cfg: &ConnConfig) -> (c: Self) {
        Conn::new_c(cfg)
    }

    fn step(&mut self, ev: ConnEvent, input: &[u8], out_upstream: &mut Vec<u8>, out_client: &mut Vec<u8>) -> (r: ConnStep) {
        let r = if self.closed {
            self.t_closed(ev, input, out_upstream, out_client)
        } else {
            match ev {
                ConnEvent::ClientEof => self.t_client_eof(input, out_upstream, out_client),
                ConnEvent::UpstreamEof => self.t_upstream_eof(input, out_upstream, out_client),
                ConnEvent::UpstreamData => match self.rphase {
                    RPhase::Idle => {
                        proof {
                            self.lemma_phase();
                        }
                        if input.len() == 0 {
                            self.t_noop(ev, input, out_upstream, out_client)
                        } else {
                            self.t_unsolicited(input, out_upstream, out_client)
                        }
                    },
                    RPhase::Head => self.t_up_head(input, out_upstream, out_client),
                    RPhase::Length => self.t_up_length(input, out_upstream, out_client),
                    RPhase::Chunked => self.t_up_chunked(input, out_upstream, out_client),
                    RPhase::Until => self.t_up_until(input, out_upstream, out_client),
                },
                ConnEvent::ClientData => {
                    if self.awaiting() {
                        self.t_noop(ev, input, out_upstream, out_client)
                    } else {
                        self.t_client(input, out_upstream, out_client)
                    }
                },
            }
        };
        proof {
            reveal(step_ens);
            reveal(view_mono);
        }
        r
    }
}

} // verus!
