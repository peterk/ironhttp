//! Exec response framing (`response_framing`), the acceptance checks of `response_acceptable`,
//! the forwarded-head writer (`serialize_response_head(forward_response_head(..))`) and the
//! writers of the three proxy-generated responses (`error_response`). Each function `ensures`
//! equality with its spec fn.
//!
//! A response head is handled as a `HeadSpans` with empty method and target spans
//! (`fields_head`), so that the M2/M3 field-line helpers (framing, Connection scanning, kept
//! fields, look-alikes) apply unchanged: their meaning depends on the field lines only.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::transform::*;
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::spec::proxy_contract::*;
#[allow(unused_imports)]
use crate::spec::response::*;
#[allow(unused_imports)]
use crate::spec::response_framing::*;
#[allow(unused_imports)]
use crate::spec::response_transform::*;
use crate::spec::conn_contract::*;
#[allow(unused_imports)]
use crate::proofs::m3_limits::*;
#[allow(unused_imports)]
use crate::proofs::m3_exec_lists::*;
#[allow(unused_imports)]
use crate::proofs::m4_transform::*;
#[allow(unused_imports)]
use crate::proofs::m4_error::*;
use crate::parse::types::*;
use crate::serialize::push_span;
use crate::framing::{eq_ignore_case_exec, RequestFraming};
use crate::proxy::helpers::*;
use crate::proxy::transform::*;

verus! {

/// Exec form of `RespFraming`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RespFramingExec {
    NoBody,
    ContentLength(u64),
    Chunked,
    UntilClose,
    Invalid,
}

impl RespFramingExec {
    pub open spec fn view(&self) -> RespFraming {
        match *self {
            RespFramingExec::NoBody => RespFraming::NoBody,
            RespFramingExec::ContentLength(n) => RespFraming::ContentLength(n as nat),
            RespFramingExec::Chunked => RespFraming::Chunked,
            RespFramingExec::UntilClose => RespFraming::UntilClose,
            RespFramingExec::Invalid => RespFraming::Invalid,
        }
    }
}

/// What the response side needs to know about a request head.
#[derive(Clone, Copy, Debug)]
pub struct ReqInfo {
    pub is_head: bool,
    pub is_connect: bool,
    pub close: bool,
    /// `content_on_get_delete` (D-104).
    pub gd: bool,
}

impl ReqInfo {
    pub open spec fn matches(&self, req: RequestHead) -> bool {
        &&& self.is_head == eq_ignore_case(req.method, m_head())
        &&& self.is_connect == eq_ignore_case(req.method, m_connect())
        &&& self.close == has_close(req)
    }

    /// `gd` is `content_on_get_delete` for the request body limits `bl`.
    pub open spec fn matches_gd(&self, req: RequestHead, bl: BodyLimits) -> bool {
        self.gd == content_on_get_delete(req, bl)
    }
}

/// The facts of a request head the response side uses.
pub fn req_info(hs: &HeadSpans, buf: &[u8], bl: &BodyLimits) -> (r: ReqInfo)
    requires
        hs.wf(buf@.len()),
    ensures
        r.matches(hs.view(buf@)),
        r.matches_gd(hs.view(buf@), *bl),
{
    let lh = lit_head();
    let lc = lit_connect();
    let lclose = lit_close();
    let is_head = eq_ignore_case_exec(buf, &hs.method, lh.as_slice());
    let is_connect = eq_ignore_case_exec(buf, &hs.method, lc.as_slice());
    let close = conn_query(hs, buf, false, lclose.as_slice());
    proof {
        lemma_conn_queries(hs.view(buf@).fields, n_close());
    }
    let lg = lit_get();
    let ld = lit_delete();
    let gdm = eq_exact_span(buf, &hs.method, lg.as_slice()) || eq_exact_span(buf, &hs.method, ld.as_slice());
    let gd = if gdm {
        match RequestFraming::request_framing_exec(hs, buf, bl) {
            FramingExec::ContentLength(n) => n > 0,
            _ => false,
        }
    } else {
        false
    };
    ReqInfo { is_head, is_connect, close, gd }
}

/// A head that is only field lines: empty method and target spans.
pub open spec fn fields_head(fh: &HeadSpans) -> bool {
    fh.method == (Span { start: 0, end: 0 }) && fh.target == (Span { start: 0, end: 0 })
}

pub proof fn lemma_fields_head_view(fh: &HeadSpans, buf: Seq<u8>)
    requires
        fields_head(fh),
    ensures
        fh.view(buf) == fields_only(fh.view(buf).fields),
{
    assert(fh.method.view(buf) =~= Seq::<u8>::empty());
    assert(fh.target.view(buf) =~= Seq::<u8>::empty());
}

/// `response_framing` of the head `g` (status `status`, the field lines of `fh`) for a request
/// described by `info`.
pub fn response_framing_exec(
    fh: &HeadSpans,
    buf: &[u8],
    status: u16,
    info: ReqInfo,
    limits: &BodyLimits,
    Ghost(req): Ghost<RequestHead>,
    Ghost(g): Ghost<ResponseHead>,
) -> (f: RespFramingExec)
    requires
        fh.wf(buf@.len()),
        fields_head(fh),
        info.matches(req),
        g.status == status as nat,
        g.fields == fh.view(buf@).fields,
    ensures
        f.view() == response_framing(req.method, g, *limits),
{
    proof {
        lemma_fields_head_view(fh, buf@);
    }
    let s = status;
    let fr = RequestFraming::request_framing_exec(fh, buf, limits);
    if (100 <= s && s <= 199) || s == 204 {
        match fr {
            FramingExec::NoBody => RespFramingExec::NoBody,
            // D-106: exactly "Content-Length: 0" on a 204.
            FramingExec::ContentLength(n) => if s == 204 && n == 0 {
                RespFramingExec::NoBody
            } else {
                RespFramingExec::Invalid
            },
            _ => RespFramingExec::Invalid,
        }
    } else if info.is_head || s == 304 {
        let al = BodyLimits {
            max_content_length: 0xffff_ffff_ffff_ffffu64,
            max_trailer_len: limits.max_trailer_len,
            max_trailer_fields: limits.max_trailer_fields,
        };
        assert(al == any_length(*limits));
        let fa = RequestFraming::request_framing_exec(fh, buf, &al);
        match fa {
            FramingExec::Invalid => RespFramingExec::Invalid,
            _ => RespFramingExec::NoBody,
        }
    } else if info.is_connect && 200 <= s && s <= 299 {
        RespFramingExec::Invalid
    } else {
        match fr {
            FramingExec::NoBody => RespFramingExec::UntilClose,
            FramingExec::ContentLength(n) => RespFramingExec::ContentLength(n),
            FramingExec::Chunked => RespFramingExec::Chunked,
            FramingExec::Invalid => RespFramingExec::Invalid,
        }
    }
}

/// The checks of `response_acceptable` other than the grammar (which holds for every parsed
/// head), given the framing `f`.
pub fn head_acceptable_exec(fh: &HeadSpans, buf: &[u8], status: u16, f: RespFramingExec) -> (r: bool)
    requires
        fh.wf(buf@.len()),
    ensures
        r == (!(f.view() is Invalid) && status != 101 && connection_ok(fh.view(buf@).fields)
            && !has_special_lookalike(fh.view(buf@).fields)),
{
    if let RespFramingExec::Invalid = f {
        return false;
    }
    if status == 101 {
        return false;
    }
    let empty: [u8; 0] = [];
    let bad = conn_query(fh, buf, true, empty.as_slice());
    proof {
        lemma_conn_queries(fh.view(buf@).fields, empty@);
    }
    if bad {
        return false;
    }
    !has_special_lookalike_exec(fh, buf)
}

/// Appends the three status digits.
pub fn emit_status_digits(status: u16, out: &mut Vec<u8>)
    requires
        100 <= status <= 599,
    ensures
        final(out)@ == old(out)@ + status_digits(status as nat),
{
    let d0 = (0x30u16 + status / 100) as u8;
    let d1 = (0x30u16 + (status / 10) % 10) as u8;
    let d2 = (0x30u16 + status % 10) as u8;
    out.push(d0);
    out.push(d1);
    out.push(d2);
    proof {
        let s = status as nat;
        assert(status_digits(s) =~= seq![d0, d1, d2]);
    }
}

/// Appends "HTTP/1.1" SP status SP reason CRLF.
pub fn emit_status_line(status: u16, buf: &[u8], reason: &Span, out: &mut Vec<u8>)
    requires
        100 <= status <= 599,
        reason.wf(buf@.len()),
    ensures
        final(out)@ == old(out)@ + http_version_1_1() + seq![SP] + status_digits(status as nat) + seq![SP]
            + reason.view(buf@) + crlf(),
{
    let ghost out0 = out@;
    out.push(0x48);
    out.push(0x54);
    out.push(0x54);
    out.push(0x50);
    out.push(0x2F);
    out.push(0x31);
    out.push(0x2E);
    out.push(0x31);
    out.push(0x20);
    proof {
        assert(out@ =~= out0 + http_version_1_1() + seq![SP]);
    }
    emit_status_digits(status, out);
    out.push(0x20);
    let ghost mid = out@;
    push_span(buf, reason, out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        assert(out@ =~= mid + reason.view(buf@) + crlf());
    }
}

/// Appends "connection: close" CRLF.
pub fn emit_close_field(out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + serialize_fields(seq![close_field()]),
{
    let ghost out0 = out@;
    let lc = lit_connection();
    push_lit(lc.as_slice(), out);
    out.push(0x3A);
    out.push(0x20);
    let lclose = lit_close();
    push_lit(lclose.as_slice(), out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        lemma_sf_single(close_field());
        assert(out@ =~= out0 + serialize_field(close_field()));
    }
}

/// Appends `serialize_fields(kept_cl(fields))`.
pub fn emit_kept_cl(fh: &HeadSpans, buf: &[u8], out: &mut Vec<u8>)
    requires
        fh.wf(buf@.len()),
    ensures
        final(out)@ == old(out)@ + serialize_fields(kept_cl(fh.view(buf@).fields)),
{
    let ghost fields = fh.view(buf@).fields;
    let lcl = lit_content_length();
    let (n, idx) = count_named(fh, buf, lcl.as_slice());
    if n == 1 {
        let ghost out0 = out@;
        let v = fh.fields[idx].value;
        assert(fh.fields@[idx as int].wf(buf@.len()));
        let ghost f = Field { name: name_content_length(), value: v.view(buf@) };
        push_lit(lcl.as_slice(), out);
        out.push(0x3A);
        out.push(0x20);
        push_span(buf, &v, out);
        out.push(0x0D);
        out.push(0x0A);
        proof {
            assert(kept_cl(fields) == seq![f]);
            lemma_sf_single(f);
            assert(out@ =~= out0 + serialize_field(f));
        }
    } else {
        proof {
            assert(kept_cl(fields) =~= Seq::<Field>::empty());
            assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
            assert(out@ =~= old(out)@ + serialize_fields(kept_cl(fields)));
        }
    }
}

/// Appends `serialize_fields(resp_framing_fields(g, f))`.
pub fn emit_resp_framing_field(
    fh: &HeadSpans,
    buf: &[u8],
    status: u16,
    f: RespFramingExec,
    Ghost(g): Ghost<ResponseHead>,
    out: &mut Vec<u8>,
)
    requires
        fh.wf(buf@.len()),
        g.fields == fh.view(buf@).fields,
        g.status == status as nat,
    ensures
        final(out)@ == old(out)@ + serialize_fields(resp_framing_fields(g, f.view())),
{
    match f {
        RespFramingExec::NoBody => {
            // D-106: nothing for 1xx and 204 (a received "Content-Length: 0" on a 204 is removed).
            if (100 <= status && status <= 199) || status == 204 {
                proof {
                    assert(resp_framing_fields(g, f.view()) =~= Seq::<Field>::empty());
                    assert(serialize_fields(Seq::<Field>::empty()) =~= Seq::<u8>::empty());
                    assert(out@ =~= old(out)@ + serialize_fields(resp_framing_fields(g, f.view())));
                }
            } else {
                emit_kept_cl(fh, buf, out);
            }
        },
        RespFramingExec::ContentLength(n) => {
            emit_framing_field(FramingExec::ContentLength(n), out);
        },
        RespFramingExec::Invalid => {
            emit_framing_field(FramingExec::Invalid, out);
        },
        _ => {
            emit_framing_field(FramingExec::Chunked, out);
        },
    }
}

/// Whether the forwarded head of `g` carries "connection: close" and the exchange closes after
/// it: a final response with `closes_after` (request "close", response "close", close-delimited
/// body, or a GET/DELETE with content, D-104).
pub fn close_decision(
    fh: &HeadSpans,
    buf: &[u8],
    status: u16,
    f: RespFramingExec,
    info: ReqInfo,
    Ghost(req): Ghost<RequestHead>,
    Ghost(g): Ghost<ResponseHead>,
    Ghost(c): Ghost<ConnConfigView>,
) -> (r: bool)
    requires
        fh.wf(buf@.len()),
        100 <= status <= 599,
        g.status == status as nat,
        g.fields == fh.view(buf@).fields,
        info.matches(req),
        info.matches_gd(req, c.proxy.body_limits),
        f.view() == response_framing(req.method, g, c.resp_body_limits),
    ensures
        r == (is_final_status(g.status) && closes_after(req, g, c)),
{
    let lclose = lit_close();
    let nom = conn_query(fh, buf, false, lclose.as_slice());
    proof {
        lemma_conn_queries(g.fields, n_close());
    }
    let until = match f {
        RespFramingExec::UntilClose => true,
        _ => false,
    };
    status >= 200 && (info.close || nom || until || info.gd)
}

/// Appends the canonical spelling of the forwarded head of the response head `g` (status
/// `status`, reason `reason`, the field lines of `fh`) to the request `req`.
pub fn emit_forward_head(
    fh: &HeadSpans,
    buf: &[u8],
    status: u16,
    reason: &Span,
    f: RespFramingExec,
    info: ReqInfo,
    cfg: &ConnConfig,
    Ghost(req): Ghost<RequestHead>,
    Ghost(g): Ghost<ResponseHead>,
    out: &mut Vec<u8>,
) -> (closes: bool)
    requires
        fh.wf(buf@.len()),
        reason.wf(buf@.len()),
        100 <= status <= 599,
        g == (ResponseHead { status: status as nat, reason: reason.view(buf@), fields: fh.view(buf@).fields }),
        info.matches(req),
        info.matches_gd(req, cfg.view().proxy.body_limits),
        f.view() == response_framing(req.method, g, cfg.view().resp_body_limits),
    ensures
        final(out)@ == old(out)@ + serialize_response_head(forward_response_head(req, g, cfg.view())),
        closes == (is_final_status(g.status) && closes_after(req, g, cfg.view())),
{
    hide(closes_after);
    let ghost c = cfg.view();
    let ghost out0 = out@;
    emit_status_line(status, buf, reason, out);
    let ghost sl = out@.subrange(out0.len() as int, out@.len() as int);
    let ghost o1 = out@;
    emit_kept(fh, buf, out);
    let ghost o2 = out@;
    emit_resp_framing_field(fh, buf, status, f, Ghost(g), out);
    let ghost o3 = out@;
    let close = close_decision(fh, buf, status, f, info, Ghost(req), Ghost(g), Ghost(c));
    if close {
        emit_close_field(out);
    }
    let ghost o4 = out@;
    emit_via(&cfg.proxy, out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        let k = kept_fields(g.fields, g.fields);
        let rf = fwd_rf(req, g, c);
        let cl = fwd_close(req, g, c);
        let via = seq![via_field(c.proxy)];
        lemma_fwd_fields(req, g, c);
        if close {
            assert(cl == seq![close_field()]);
            assert(o4 == o3 + serialize_fields(cl));
        } else {
            assert(cl =~= Seq::<Field>::empty());
            assert(serialize_fields(cl) =~= Seq::<u8>::empty());
            assert(o4 =~= o3 + serialize_fields(cl));
        }
        lemma_sf_append(k + rf + cl, via);
        lemma_sf_append(k + rf, cl);
        lemma_sf_append(k, rf);
        let fwd = forward_response_head(req, g, c);
        assert(fwd.fields == k + rf + cl + via);
        assert(out@ =~= out0 + serialize_response_head(fwd));
    }
    close
}

/// Appends the proxy-generated response with status `s` (400, 417 or 502).
pub fn emit_error(s: u16, out: &mut Vec<u8>)
    requires
        s == 400 || s == 417 || s == 502,
    ensures
        final(out)@ == old(out)@ + error_response(s as nat),
{
    let ghost out0 = out@;
    out.push(0x48);
    out.push(0x54);
    out.push(0x54);
    out.push(0x50);
    out.push(0x2F);
    out.push(0x31);
    out.push(0x2E);
    out.push(0x31);
    out.push(0x20);
    emit_status_digits(s, out);
    out.push(0x20);
    let ghost o1 = out@;
    if s == 400 {
        let r: [u8; 11] = [b'B', b'a', b'd', b' ', b'R', b'e', b'q', b'u', b'e', b's', b't'];
        push_lit(r.as_slice(), out);
        proof {
            assert(r@ =~= error_reason(400));
        }
    } else if s == 417 {
        let r: [u8; 18] = [
            b'E', b'x', b'p', b'e', b'c', b't', b'a', b't', b'i', b'o', b'n', b' ', b'F', b'a', b'i', b'l', b'e', b'd',
        ];
        push_lit(r.as_slice(), out);
        proof {
            assert(r@ =~= error_reason(417));
        }
    } else {
        let r: [u8; 11] = [b'B', b'a', b'd', b' ', b'G', b'a', b't', b'e', b'w', b'a', b'y'];
        push_lit(r.as_slice(), out);
        proof {
            assert(r@ =~= error_reason(502));
        }
    }
    out.push(0x0D);
    out.push(0x0A);
    let ghost o2 = out@;
    let lcl = lit_content_length();
    push_lit(lcl.as_slice(), out);
    out.push(0x3A);
    out.push(0x20);
    out.push(0x30);
    out.push(0x0D);
    out.push(0x0A);
    let ghost o3 = out@;
    emit_close_field(out);
    out.push(0x0D);
    out.push(0x0A);
    proof {
        let a = cl0_field();
        let b = close_field();
        lemma_sf_single(a);
        lemma_sf_single(b);
        lemma_sf_append(seq![a], seq![b]);
        assert(seq![a] + seq![b] =~= seq![a, b]);
        assert(o3 =~= o2 + serialize_field(a));
        let h = error_head(s as nat);
        assert(h.fields == seq![a, b]);
        assert(out@ =~= out0 + serialize_response_head(h));
    }
}

} // verus!
