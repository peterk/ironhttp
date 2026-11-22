//! Streams of requests: a connection carries requests one after the other (RFC 9112 §9.3:
//! "HTTP/1.1 defaults to the use of "persistent connections", allowing multiple requests and
//! responses to be carried over a single connection"; §9.3.2 pipelining), and what the proxy
//! writes for them.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::grammar::*;
#[allow(unused_imports)]
use super::limits::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::transform::*;

verus! {

/// `s` is the requests `reqs`, one after the other, and `bs[i]` is the octets of `reqs[i]`:
/// `s` is exactly `bs[0] + bs[1] + ...`, and each `bs[i]` is an accepted request (M2
/// `wire_request`). The `bs[i]` are the message boundaries.
pub open spec fn wire_messages(s: Seq<u8>, bs: Seq<Seq<u8>>, reqs: Seq<Request>, hl: Limits, bl: BodyLimits) -> bool {
    &&& bs.len() == reqs.len()
    &&& s == concat(bs)
    &&& forall|i: int| 0 <= i < bs.len() ==> #[trigger] wire_request(bs[i], reqs[i], hl, bl)
}

/// `s` is exactly the requests `reqs`, one after the other.
pub open spec fn wire_requests(s: Seq<u8>, reqs: Seq<Request>, hl: Limits, bl: BodyLimits) -> bool {
    exists|bs: Seq<Seq<u8>>| #[trigger] wire_messages(s, bs, reqs, hl, bl)
}

/// The proxy accepts each of `reqs` and forwards `outs[i]` for `reqs[i]`.
pub open spec fn proxy_maps(reqs: Seq<Request>, outs: Seq<Request>, cfg: ProxyConfigView) -> bool {
    &&& reqs.len() == outs.len()
    &&& forall|i: int| 0 <= i < reqs.len() ==> #[trigger] proxy_request(reqs[i], cfg) == Some(outs[i])
}

/// Only the last request may carry the connection option "close". RFC 9112 §9.6: "A server
/// that receives a "close" connection option ... MUST NOT process any further requests
/// received on that connection." (D-060)
pub open spec fn close_only_last(reqs: Seq<Request>) -> bool {
    forall|i: int| 0 <= i < reqs.len() - 1 ==> !has_close(#[trigger] reqs[i].head)
}

/// `pieces[i]` cuts the content of `reqs[i]` into pieces, in any way (empty pieces allowed).
/// The exec proxy forwards a chunked body as one chunk per piece it decodes.
pub open spec fn pieces_fit(reqs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>) -> bool {
    &&& pieces.len() == reqs.len()
    &&& forall|i: int| 0 <= i < reqs.len() ==> concat(#[trigger] pieces[i]) == reqs[i].body
}

/// The octets the proxy writes for a forwarded request `o` whose content is cut into `pieces`:
/// the canonical head, then the canonical body for the framing that head announces (M2
/// `serialize_body`: the content verbatim, or one chunk per non-empty piece and then
/// "0" CRLF CRLF, since `o` has no trailer fields).
pub open spec fn emit_request(o: Request, pieces: Seq<Seq<u8>>, bl: BodyLimits) -> Seq<u8> {
    serialize_request_head(o.head) + serialize_body(request_framing(o.head, bl), pieces, o.trailers)
}

/// The octets of each forwarded request.
pub open spec fn emits(outs: Seq<Request>, pieces: Seq<Seq<Seq<u8>>>, bl: BodyLimits) -> Seq<Seq<u8>> {
    Seq::new(outs.len(), |i: int| emit_request(outs[i], pieces[i], bl))
}

/// Limits of a recipient of the proxy's output that accepts everything the proxy can write
/// (D-061, closes the M3 part of D-019). Each forwarded field line is at most one octet longer
/// than received ("name: value" for "name:value"); the proxy adds at most two lines:
///   the framing line   "content-length: " and at most 20 digits (u64), or
///                      "transfer-encoding: chunked"    -- at most 36 octets + CRLF
///   the Via line       "via: 1.1 " and the pseudonym  -- 9 + p octets + CRLF
/// and an origin-form target is never longer than the target received.
pub open spec fn out_limits_ok(cfg: ProxyConfigView, out: Limits) -> bool {
    let inl = cfg.head_limits;
    let p = cfg.pseudonym.len();
    &&& out.max_line_len >= inl.max_line_len + 1
    &&& out.max_line_len >= 36
    &&& out.max_line_len >= 9 + p
    &&& out.max_fields >= inl.max_fields + 2
    &&& out.max_head_len >= inl.max_head_len + inl.max_fields + 49 + p
}

} // verus!
