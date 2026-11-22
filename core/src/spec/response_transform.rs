//! M4: what the proxy does to the upstream's answer to one request: accept or refuse each
//! response head, the head it forwards to the client, the octets it writes, and the fixed error
//! responses it generates itself.
//! Sources: RFC 9110 §7.6.1 (Connection), §7.6.3 (Via), §8.6, §15.2, §15.2.2 (101), §15.5.1
//! (400), §15.5.18 (417), §15.6.3 (502); RFC 9112 §6.1, §6.3, §7.1.3, §9.3, §9.6.
//!
//! The forwarded head of an accepted response head `h` (to the request with head `req`):
//!   status, reason  unchanged
//!   fields          the received fields that are not dropped (M3 `kept_fields`: Connection, the
//!                   nominated fields, the fixed hop-by-hop set, Content-Length), in order; then
//!                   the one framing field (`resp_framing_fields`); then "connection: close" if
//!                   the proxy closes the client connection after this final response; then Via.
//! The body: the content unchanged, re-framed as announced; trailer fields dropped (D-082).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::message::*;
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
#[allow(unused_imports)]
use super::response::*;
#[allow(unused_imports)]
use super::response_framing::*;

verus! {

/// Configuration of one connection, spec view.
pub ghost struct ConnConfigView {
    /// The request side (M3): Via pseudonym, request head and body limits.
    pub proxy: ProxyConfigView,
    /// Limits on received response heads (interim and final).
    pub resp_head_limits: Limits,
    /// Limits on received response bodies.
    pub resp_body_limits: BodyLimits,
    /// Max number of interim (1xx) responses accepted for one request (D-081).
    pub max_interim: nat,
}

/// Sensible configuration. The last three conjuncts (D-097, M4 review F5) say that the growth of
/// a forwarded response head (`client_limits_ok`: each field line one octet longer, at most three
/// added lines, RFC 9110 §7.6.3 Via, RFC 9112 §6.1/§9.6) fits in a `usize`, so that client limits
/// able to read every forwarded head exist (`thm_client_limits_exist`) and the pairing theorems
/// are not vacuous for any well-formed configuration. Validated at start-up (TCB.md S-8).
pub open spec fn conn_config_wf(cfg: ConnConfigView) -> bool {
    let inl = cfg.resp_head_limits;
    let p = cfg.proxy.pseudonym.len();
    &&& proxy_config_wf(cfg.proxy) && resp_limits_wf(cfg.resp_head_limits) && body_limits_wf(cfg.resp_body_limits)
    &&& inl.max_head_len + inl.max_fields + 68 + p <= usize::MAX
    &&& inl.max_line_len + 1 <= usize::MAX
    &&& inl.max_fields + 3 <= usize::MAX
}

/// The proxy accepts a response head `h` received for a request with method `req_method`.
/// Each line is a decision entry.
pub open spec fn response_acceptable(req_method: Seq<u8>, h: ResponseHead, cfg: ConnConfigView) -> bool {
    // Grammar (always true for a parsed head).
    &&& valid_response_head(h)
    // RFC 9112 §6.3 rule 5: "If it is in a response message received by a proxy, the proxy MUST
    // close the connection to the server, discard the received response, and send a 502 (Bad
    // Gateway) response to the client"; the same for every framing refused (D-077 .. D-080).
    &&& !(response_framing(req_method, h, cfg.resp_body_limits) is Invalid)
    // D-083, RFC 9110 §15.2.2: 101 (Switching Protocols) answers an Upgrade, which the proxy
    // never forwards (D-054), so it is refused.
    &&& h.status != 101
    // D-052, D-053 applied to responses: Connection is a list of tokens, nominating no framing,
    // Host or Via field (or a look-alike).
    &&& connection_ok(h.fields)
    // D-067 applied to responses: no "_" look-alike of a name the proxy treats specially.
    &&& !has_special_lookalike(h.fields)
}

/// The answer `a` is accepted: every head acceptable, and at most `max_interim` interim heads.
/// RFC 9110 §15.2: "A proxy MUST forward 1xx responses unless the proxy itself requested the
/// generation of the 1xx response" (D-081).
pub open spec fn interims_ok(req_method: Seq<u8>, hs: Seq<ResponseHead>, cfg: ConnConfigView) -> bool {
    hs.len() <= cfg.max_interim && forall|k: int| 0 <= k < hs.len() ==> response_acceptable(req_method, #[trigger] hs[k], cfg)
}

pub open spec fn answer_ok(req_method: Seq<u8>, a: Answer, cfg: ConnConfigView) -> bool {
    interims_ok(req_method, a.interim, cfg) && response_acceptable(req_method, a.response.head, cfg)
}

/// The proxy closes the client connection (and the upstream connection) after this final
/// response (D-085): the request carried "close" (RFC 9112 §9.6: the server "MUST initiate
/// closure of the connection ... after it sends the final response to the request that
/// contained the "close" connection option"), or the response carries "close" (the upstream
/// closes; one upstream connection per client connection, TCB.md S-1), or the response is
/// delimited by the upstream closing (rule 8), or the request was a GET or DELETE with content
/// (D-104: a back-end that ignores such content may have read it as a further request, so the
/// upstream connection is not reused; the client is told by "connection: close").
pub open spec fn closes_after(req: RequestHead, h: ResponseHead, cfg: ConnConfigView) -> bool {
    ||| has_close(req)
    ||| nominated(h.fields, n_close())
    ||| response_framing(req.method, h, cfg.resp_body_limits) is UntilClose
    ||| content_on_get_delete(req, cfg.proxy.body_limits)
}

/// "connection: close": the proxy's own connection option for the client connection (RFC 9110
/// §7.6.1: "or replace it with the intermediary's own control options"; RFC 9112 §9.6: "The
/// server SHOULD send a "close" connection option in its final response on that connection").
pub open spec fn close_field() -> Field {
    Field { name: n_connection(), value: n_close() }
}

/// The received Content-Length line of a response to HEAD or of a 304, kept as
/// "content-length: <value received>" (RFC 9110 §8.6: a server MAY send it, and its value is
/// the length the GET response would have had). The value is canonical (response_framing is
/// not Invalid). Empty when there is none.
pub open spec fn kept_cl(fields: Seq<Field>) -> Seq<Field> {
    let cl = field_values(fields, name_content_length());
    if cl.len() == 1 {
        seq![Field { name: name_content_length(), value: cl[0] }]
    } else {
        Seq::<Field>::empty()
    }
}

/// The framing of the body the proxy writes for a response framed `f` (D-084):
///   UntilClose is re-framed as chunked (the client is HTTP/1.1, D-007, so it understands
///   chunked, RFC 9112 §6.1 "A recipient MUST be able to parse the chunked transfer coding");
///   every other framing is kept.
pub open spec fn emitted_framing(f: RespFraming) -> Framing {
    match f {
        RespFraming::NoBody => Framing::NoBody,
        RespFraming::ContentLength(n) => Framing::ContentLength(n),
        RespFraming::Chunked => Framing::Chunked,
        RespFraming::UntilClose => Framing::Chunked,
        RespFraming::Invalid => Framing::Invalid,
    }
}

/// The framing field of the forwarded head (as D-055): for NoBody the kept Content-Length of a
/// HEAD/304 response, and nothing for 1xx and 204 (a received "Content-Length: 0" on a 204,
/// D-106, is removed: RFC 9110 §8.6 "A server MUST NOT send a Content-Length header field in any
/// response with a status code of 1xx (Informational) or 204 (No Content)", and the proxy is the
/// server toward the client); otherwise M3 `framing_fields` of the emitted framing:
/// "content-length: <n>" or "transfer-encoding: chunked".
pub open spec fn resp_framing_fields(h: ResponseHead, f: RespFraming) -> Seq<Field> {
    if f is NoBody && (is_interim_status(h.status) || h.status == 204) {
        Seq::<Field>::empty()
    } else if f is NoBody {
        kept_cl(h.fields)
    } else {
        framing_fields(emitted_framing(f))
    }
}

/// The head the proxy forwards for an acceptable response head `h` to the request `req` (as
/// received from the client). Only meaningful when `response_acceptable(req.method, h, cfg)`.
/// RFC 9110 §7.6.3: "A proxy MUST send an appropriate Via header field ... in each message that
/// it forwards" (D-056, also on interim responses).
pub open spec fn forward_response_head(req: RequestHead, h: ResponseHead, cfg: ConnConfigView) -> ResponseHead {
    let f = response_framing(req.method, h, cfg.resp_body_limits);
    let close = if is_final_status(h.status) && closes_after(req, h, cfg) {
        seq![close_field()]
    } else {
        Seq::<Field>::empty()
    };
    ResponseHead {
        status: h.status,
        reason: h.reason,
        fields: kept_fields(h.fields, h.fields) + resp_framing_fields(h, f) + close + seq![via_field(cfg.proxy)],
    }
}

/// The answer the client receives for the upstream answer `a`: forwarded heads, the same content,
/// no trailer fields (D-082).
pub open spec fn forward_answer(req: RequestHead, a: Answer, cfg: ConnConfigView) -> Answer {
    Answer {
        interim: Seq::new(a.interim.len(), |k: int| forward_response_head(req, a.interim[k], cfg)),
        response: Response {
            head: forward_response_head(req, a.response.head, cfg),
            body: a.response.body,
            trailers: Seq::<Field>::empty(),
        },
    }
}

/// The octets the proxy writes for the interim heads `hs`: each forwarded head, canonically.
pub open spec fn emit_interims(req: RequestHead, hs: Seq<ResponseHead>, cfg: ConnConfigView) -> Seq<u8> {
    concat(Seq::new(hs.len(), |k: int| serialize_response_head(forward_response_head(req, hs[k], cfg))))
}

/// The octets the proxy writes for the answer `a` whose content is cut into `pieces`: the
/// interim heads, the final head, then the body as M2 `serialize_body` of the emitted framing
/// (the content verbatim, or one chunk per non-empty piece then "0" CRLF CRLF; no trailers).
pub open spec fn emit_answer(req: RequestHead, a: Answer, pieces: Seq<Seq<u8>>, cfg: ConnConfigView) -> Seq<u8> {
    emit_interims(req, a.interim, cfg) + serialize_response_head(forward_response_head(req, a.response.head, cfg))
        + serialize_body(
        emitted_framing(response_framing(req.method, a.response.head, cfg.resp_body_limits)),
        pieces,
        Seq::<Field>::empty(),
    )
}

// ------------------------------------------------------------------ proxy-generated responses

/// The status codes the proxy generates (D-086): 400 (Bad Request, RFC 9110 §15.5.1: "malformed
/// request syntax, invalid request message framing, or deceptive request routing"), 417
/// (Expectation Failed, §15.5.18, for a request whose Expect is not exactly "100-continue",
/// D-059, D-105), 502 (Bad Gateway, §15.6.3:
/// "received an invalid response from an inbound server").
pub open spec fn is_error_status(s: nat) -> bool {
    s == 400 || s == 417 || s == 502
}

/// The reason phrases of RFC 9110 §15.5.1, §15.5.18, §15.6.3.
pub open spec fn error_reason(s: nat) -> Seq<u8> {
    if s == 400 {
        seq![b'B', b'a', b'd', SP, b'R', b'e', b'q', b'u', b'e', b's', b't']
    } else if s == 417 {
        seq![
            b'E', b'x', b'p', b'e', b'c', b't', b'a', b't', b'i', b'o', b'n', SP, b'F', b'a', b'i', b'l', b'e', b'd',
        ]
    } else {
        seq![b'B', b'a', b'd', SP, b'G', b'a', b't', b'e', b'w', b'a', b'y']
    }
}

/// The head of a proxy-generated response: "content-length: 0" (no content; self-delimiting for
/// every request method) and "connection: close" (the proxy closes after it, RFC 9112 §9.6).
/// No Via: the proxy generates this message, it does not forward it (D-086).
pub open spec fn error_head(s: nat) -> ResponseHead {
    ResponseHead {
        status: s,
        reason: error_reason(s),
        fields: seq![Field { name: name_content_length(), value: seq![0x30u8] }, close_field()],
    }
}

/// The fixed octets of a proxy-generated response, e.g. for 502:
///   "HTTP/1.1 502 Bad Gateway" CRLF "content-length: 0" CRLF "connection: close" CRLF CRLF
pub open spec fn error_response(s: nat) -> Seq<u8> {
    serialize_response_head(error_head(s))
}

/// A proxy-generated response read as an answer: no interim heads, no content.
pub open spec fn error_answer(s: nat) -> Answer {
    Answer {
        interim: Seq::<ResponseHead>::empty(),
        response: Response { head: error_head(s), body: Seq::<u8>::empty(), trailers: Seq::<Field>::empty() },
    }
}

// ------------------------------------------------------------------ output limits

/// Limits of a client that accepts every response head and body the proxy can write (as M3
/// `out_limits_ok`, D-061). Each forwarded field line is at most one octet longer than received;
/// the status line is unchanged; the proxy adds at most three lines:
///   the framing line     "content-length: " and at most 20 digits   -- at most 36 octets + CRLF
///   "connection: close"                                             -- 17 octets + CRLF
///   the Via line         "via: 1.1 " and the pseudonym             -- 9 + p octets + CRLF
/// The longest error response line is "HTTP/1.1 417 Expectation Failed" (31 octets).
pub open spec fn client_limits_ok(cfg: ConnConfigView, ohl: Limits, obl: BodyLimits) -> bool {
    let inl = cfg.resp_head_limits;
    let p = cfg.proxy.pseudonym.len();
    &&& ohl.max_line_len >= inl.max_line_len + 1
    &&& ohl.max_line_len >= 36
    &&& ohl.max_line_len >= 9 + p
    &&& ohl.max_fields >= inl.max_fields + 3
    &&& ohl.max_head_len >= inl.max_head_len + inl.max_fields + 68 + p
    &&& obl.max_content_length >= cfg.resp_body_limits.max_content_length
    &&& body_limits_wf(obl)
}

} // verus!
