//! Independent model of the M3 request-side proxy: from a client stream, the exact octets the
//! proxy must write upstream (one-shot), the final status, how far it may consume, and where
//! the request boundaries are.
//!
//! Written from the policy text (docs given to the tester, SPEC_DECISIONS.md D-049..D-072), NOT
//! from core/. Heads, framing and bodies are read with the M1/M2 policy models of `model.rs`
//! (themselves independent of core/); everything about the transformation is here.
//!
//! One-shot piece granularity (D-032, D-055): with the whole stream available, the proxy
//! re-chunks every received chunk whose data is present as ONE chunk (only the present part of a
//! chunk cut by the end of input). Fragmentation can split pieces; P1 then compares the
//! decoded content, not the spelling.

use crate::model::{diagnose_limited, incomplete_permitted, is_tchar, model_body, model_framing, BodyDiag, ModelBodyLimits, ModelFraming, ModelLimits};
use crate::proxy::Status;
use crate::Verdict;

// ------------------------------------------------------------------ decision labels

pub const R_FRAMING: &str = "D-021..D-039 framing fields invalid (M2)";
pub const R_HEAD: &str = "D-001..D-017 head malformed / over a limit (M1)";
pub const R_BODY: &str = "D-027..D-033 chunked body malformed / over a limit (M2)";
pub const R_METHOD: &str = "D-058 CONNECT / TRACE (any case)";
pub const R_HOST: &str = "D-051 not exactly one Host, or Host value not a D-050 authority";
pub const R_TARGET: &str = "D-049/D-103 target neither origin-form nor http://authority absolute-form (asterisk, authority-form, https, `#`, bad `%`, non-VCHAR)";
pub const R_AUTHORITY: &str = "D-050 absolute-form authority invalid (userinfo, empty, IP-literal, bad port)";
pub const R_MISMATCH: &str = "D-051 absolute-form authority differs from Host (A16)";
pub const R_OPTIONS_EMPTY: &str = "D-058 OPTIONS with absolute-form and empty path (would be `*`)";
pub const R_OPTIONS_MF: &str = "D-058 OPTIONS with Max-Forwards";
pub const R_EXPECT: &str = "D-105 Expect other than exactly one `100-continue` line";
pub const R_EXPECT_NO_CONTENT: &str = "D-105 `Expect: 100-continue` on a request without content";
pub const R_CONN_SYNTAX: &str = "D-052 Connection element is not a token";
pub const R_CONN_REFUSED: &str = "D-053 Connection nominates Content-Length / Transfer-Encoding / Host / Via";
pub const R_LOOKALIKE: &str = "D-067 `_` look-alike of a special field name";
pub const R_BODILESS: &str = "D-066/D-104 HEAD with content, or GET / HEAD / DELETE (any case) chunked (A17)";
pub const R_CASE_VARIANT: &str = "D-095 case variant of GET / HEAD / DELETE (e.g. `head`, `Get`)";

/// The 14 names the proxy treats specially (D-067).
pub const SPECIAL: &[&[u8]] = &[
    b"host",
    b"connection",
    b"keep-alive",
    b"proxy-connection",
    b"te",
    b"transfer-encoding",
    b"upgrade",
    b"proxy-authenticate",
    b"proxy-authorization",
    b"trailer",
    b"expect",
    b"max-forwards",
    b"via",
    b"content-length",
];

/// Removed whether nominated or not (D-054, plus Content-Length which is replaced, D-055).
pub const HOP_BY_HOP: &[&[u8]] = &[
    b"connection",
    b"keep-alive",
    b"proxy-connection",
    b"te",
    b"transfer-encoding",
    b"upgrade",
    b"proxy-authenticate",
    b"proxy-authorization",
    b"trailer",
    b"content-length",
];

fn ieq(a: &[u8], b: &[u8]) -> bool {
    a.eq_ignore_ascii_case(b)
}

fn fold(b: u8) -> u8 {
    if b == b'_' {
        b'-'
    } else {
        b.to_ascii_lowercase()
    }
}

/// Equal after ASCII case folding and reading `_` as `-`.
fn eq_folded(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| fold(*x) == fold(*y))
}

// ------------------------------------------------------------------ target and authority

/// Path / query octets (D-103, amends D-049): every VCHAR except "#", "%" only as pct-encoded.
fn valid_path_query(s: &[u8]) -> bool {
    let mut i = 0;
    while i < s.len() {
        let b = s[i];
        if b == b'%' {
            if i + 2 >= s.len() {
                return false;
            }
            if !(s[i + 1].is_ascii_hexdigit() && s[i + 2].is_ascii_hexdigit()) {
                return false;
            }
            i += 3;
            continue;
        }
        if !((0x21..=0x7e).contains(&b) && b != b'#') {
            return false;
        }
        i += 1;
    }
    true
}

/// D-050: host = 1*( ALPHA / DIGIT / "-" / "." ) [ ":" 1*DIGIT ].
pub fn is_authority(s: &[u8]) -> bool {
    let (host, port) = match s.iter().position(|&b| b == b':') {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    !host.is_empty()
        && host.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'-' || b == b'.')
        && port.map_or(true, |p| !p.is_empty() && p.iter().all(u8::is_ascii_digit))
}

pub enum Target<'a> {
    Origin,
    /// authority, path-and-query (may be empty or start with "?")
    Absolute(&'a [u8], &'a [u8]),
}

fn classify_target(t: &[u8]) -> Result<Target<'_>, &'static str> {
    if t.first() == Some(&b'/') {
        return if valid_path_query(t) { Ok(Target::Origin) } else { Err(R_TARGET) };
    }
    let Some(rest) = t.strip_prefix(b"http://") else { return Err(R_TARGET) };
    let end = rest.iter().position(|&b| b == b'/' || b == b'?' || b == b'#').unwrap_or(rest.len());
    let (auth, pq) = rest.split_at(end);
    if !is_authority(auth) {
        return Err(R_AUTHORITY);
    }
    if !valid_path_query(pq) {
        return Err(R_TARGET);
    }
    Ok(Target::Absolute(auth, pq))
}

// ------------------------------------------------------------------ the head transformation

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transformed {
    /// The forwarded head, exact octets (request-line .. final CRLF).
    pub head: Vec<u8>,
    pub framing: ModelFraming,
    pub close: bool,
    /// D-104: GET or DELETE (exact token) with Content-Length content: the connection closes
    /// after the exchange (M4 `closes_after`).
    pub gd: bool,
}

impl Transformed {
    /// The proxy closes both connections after the final response to this request (the
    /// request side of M4 `closes_after`: "close", or content on GET / DELETE).
    pub fn closes(&self) -> bool {
        self.close || self.gd
    }
}

/// D-105: the Expect lines of an M1-accepted head are not acceptable (anything but none or
/// exactly one `100-continue`, any case). Such a refused head is answered 417 (contract (iv)).
pub fn expect_bad(headers: &[(Vec<u8>, Vec<u8>)]) -> bool {
    let e: Vec<&[u8]> = headers.iter().filter(|(n, _)| ieq(n, b"expect")).map(|(_, v)| &v[..]).collect();
    e.len() > 1 || e.iter().any(|v| !ieq(v, b"100-continue"))
}

/// The head the proxy forwards for an M1-accepted head (`headers` OWS-stripped values), or the
/// decision label of the rule that rejects it.
pub fn transform(method: &[u8], target: &[u8], headers: &[(Vec<u8>, Vec<u8>)], bl: &ModelBodyLimits, pseudonym: &[u8]) -> Result<Transformed, &'static str> {
    let framing = model_framing(headers, bl).map_err(|_| R_FRAMING)?;
    if ieq(method, b"CONNECT") || ieq(method, b"TRACE") {
        return Err(R_METHOD);
    }
    if headers.iter().any(|(n, _)| SPECIAL.iter().any(|s| eq_folded(n, s) && !ieq(n, s))) {
        return Err(R_LOOKALIKE);
    }
    let hosts: Vec<&[u8]> = headers.iter().filter(|(n, _)| ieq(n, b"host")).map(|(_, v)| &v[..]).collect();
    if hosts.len() != 1 || !is_authority(hosts[0]) {
        return Err(R_HOST);
    }
    let options_method = ieq(method, b"OPTIONS");
    let out_target: Vec<u8> = match classify_target(target)? {
        Target::Origin => target.to_vec(),
        Target::Absolute(auth, pq) => {
            if !ieq(auth, hosts[0]) {
                return Err(R_MISMATCH);
            }
            if options_method && pq.first() != Some(&b'/') {
                return Err(R_OPTIONS_EMPTY);
            }
            if pq.first() == Some(&b'/') {
                pq.to_vec()
            } else {
                let mut t = b"/".to_vec();
                t.extend_from_slice(pq);
                t
            }
        }
    };
    // Connection (D-052, D-053, D-060)
    let mut options: Vec<&[u8]> = Vec::new();
    for (_, v) in headers.iter().filter(|(n, _)| ieq(n, b"connection")) {
        for piece in v.split(|&b| b == b',') {
            let s = trim_ows(piece);
            if s.is_empty() {
                continue;
            }
            if !s.iter().all(|&b| is_tchar(b)) {
                return Err(R_CONN_SYNTAX);
            }
            options.push(s);
        }
    }
    if options.iter().any(|o| [&b"content-length"[..], b"transfer-encoding", b"host", b"via"].iter().any(|r| eq_folded(o, r))) {
        return Err(R_CONN_REFUSED);
    }
    // D-105: no Expect, or exactly one line "100-continue" (any case) on a request with content.
    let expects: Vec<&[u8]> = headers.iter().filter(|(n, _)| ieq(n, b"expect")).map(|(_, v)| &v[..]).collect();
    if expects.len() > 1 || expects.iter().any(|v| !ieq(v, b"100-continue")) {
        return Err(R_EXPECT);
    }
    if !expects.is_empty() && matches!(framing, ModelFraming::NoBody | ModelFraming::Length(0)) {
        return Err(R_EXPECT_NO_CONTENT);
    }
    if options_method && headers.iter().any(|(n, _)| ieq(n, b"max-forwards")) {
        return Err(R_OPTIONS_MF);
    }
    // D-066 as amended by D-104: HEAD without content; GET / DELETE may carry Content-Length
    // content (the connection then closes after the exchange, M4); none of them chunked.
    let bodiless = ieq(method, b"GET") || ieq(method, b"HEAD") || ieq(method, b"DELETE");
    if ieq(method, b"HEAD") && !matches!(framing, ModelFraming::NoBody | ModelFraming::Length(0)) {
        return Err(R_BODILESS);
    }
    if bodiless && matches!(framing, ModelFraming::Chunked) {
        return Err(R_BODILESS);
    }
    if bodiless && ![&b"GET"[..], b"HEAD", b"DELETE"].contains(&method) {
        return Err(R_CASE_VARIANT);
    }
    let close = options.iter().any(|o| ieq(o, b"close"));
    let mut h = Vec::new();
    h.extend_from_slice(method);
    h.push(b' ');
    h.extend_from_slice(&out_target);
    h.extend_from_slice(b" HTTP/1.1\r\n");
    for (n, v) in headers {
        if HOP_BY_HOP.iter().any(|x| ieq(n, x)) || options.iter().any(|o| ieq(n, o)) {
            continue;
        }
        h.extend_from_slice(n);
        h.extend_from_slice(b": ");
        h.extend_from_slice(v);
        h.extend_from_slice(b"\r\n");
    }
    match framing {
        ModelFraming::NoBody => {}
        ModelFraming::Length(n) => h.extend_from_slice(format!("content-length: {}\r\n", n).as_bytes()),
        ModelFraming::Chunked => h.extend_from_slice(b"transfer-encoding: chunked\r\n"),
    }
    h.extend_from_slice(b"via: 1.1 ");
    h.extend_from_slice(pseudonym);
    h.extend_from_slice(b"\r\n\r\n");
    let gd = (method == b"GET" || method == b"DELETE") && matches!(framing, ModelFraming::Length(n) if n > 0);
    Ok(Transformed { head: h, framing, close, gd })
}

fn trim_ows(s: &[u8]) -> &[u8] {
    let a = s.iter().position(|&b| b != b' ' && b != b'\t').unwrap_or(s.len());
    let e = s.iter().rposition(|&b| b != b' ' && b != b'\t').map_or(a, |i| i + 1);
    &s[a..e]
}

/// One canonical chunk (lower-case hex, no leading zeros).
pub fn chunk(data: &[u8]) -> Vec<u8> {
    let mut c = format!("{:x}\r\n", data.len()).into_bytes();
    c.extend_from_slice(data);
    c.extend_from_slice(b"\r\n");
    c
}

/// Data spans of the chunks of a chunked body that the model accepted up to `limit` octets:
/// one piece per chunk with data present before `limit`.
fn chunk_pieces(body: &[u8], limit: usize) -> Vec<Vec<u8>> {
    let body = &body[..limit.min(body.len())];
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        let Some(j) = body[i..].windows(2).position(|w| w == b"\r\n").map(|p| i + p) else { break };
        let Some(size) = std::str::from_utf8(&body[i..j]).ok().and_then(|s| usize::from_str_radix(s, 16).ok()) else { break };
        if size == 0 {
            break;
        }
        let start = j + 2;
        let end = start.saturating_add(size).min(body.len());
        if end > start {
            out.push(body[start..end].to_vec());
        }
        if start + size + 2 > body.len() {
            break;
        }
        i = start + size + 2;
    }
    out
}

// ------------------------------------------------------------------ the stream

/// One request the proxy forwards (completely or, for the last one, in part).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forwarded {
    /// Stream offset of the request.
    pub start: usize,
    /// Stream offset of the body.
    pub body_start: usize,
    pub t: Transformed,
    /// Content octets the proxy forwards for it (all of them if complete; the available ones
    /// otherwise), in one-shot pieces.
    pub pieces: Vec<Vec<u8>>,
    /// Stream offset just after the request, if it is complete.
    pub end: Option<usize>,
}

impl Forwarded {
    pub fn content(&self) -> Vec<u8> {
        self.pieces.concat()
    }
    /// The forwarded octets, one-shot.
    pub fn octets(&self) -> Vec<u8> {
        let mut o = self.t.head.clone();
        match self.t.framing {
            ModelFraming::Chunked => {
                for p in &self.pieces {
                    o.extend(chunk(p));
                }
                if self.end.is_some() {
                    o.extend_from_slice(b"0\r\n\r\n");
                }
            }
            _ => o.extend(self.pieces.concat()),
        }
        o
    }
}

#[derive(Clone, Debug)]
pub struct ProxyModel {
    pub forwarded: Vec<Forwarded>,
    pub status: Status,
    /// Decision label when Rejected.
    pub reason: &'static str,
    /// Consumed octets: exact (min == max) except inside a chunked body where the decoder may
    /// hold octets back (NeedInput) or stop before the hopeless octet (Rejected).
    pub consumed_min: usize,
    pub consumed_max: usize,
    /// Rejected at a request head that the M1 model rejects without CRLF CRLF: the head parser
    /// may still be waiting (D-017), i.e. NeedInput with nothing more consumed.
    pub head_wait_ok: bool,
    /// Rejected inside a chunked body: the decoder may still be waiting (D-040) if what it holds
    /// back is shorter than max_trailer_len.
    pub body_wait_ok: bool,
    /// Rejected in a chunked body: stream offset of the first hopeless octet.
    pub reject_at: usize,
    /// Stream offsets at which the consumed octets are complete accepted requests (0 included).
    pub boundaries: Vec<usize>,
    /// The exact one-shot output.
    pub output: Vec<u8>,
    /// Rejected at an M1-accepted head with an unacceptable Expect (D-105): the connection core
    /// answers 417 instead of 400.
    pub expect_417: bool,
}

impl ProxyModel {
    pub fn complete(&self) -> usize {
        self.forwarded.iter().filter(|f| f.end.is_some()).count()
    }

    /// SAMPLES.md spelling: `reject` or `forward(n_requests=N)` (N = complete forwarded
    /// requests; a trailing `+partial` / `+wait` / `+close` says how the stream ends).
    pub fn expect_str(&self) -> String {
        let n = self.complete();
        let partial = self.forwarded.len() > n;
        match self.status {
            // (a chunked request may have had its head and part of its body written already)
            Status::Rejected if n == 0 => "reject".into(),
            Status::Rejected => format!("forward(n_requests={})+reject", n),
            Status::Closed => format!("forward(n_requests={})+close", n),
            Status::NeedInput if partial => format!("forward(n_requests={})+partial", n),
            Status::NeedInput => format!("forward(n_requests={})", n),
        }
    }
}

pub fn model_proxy(stream: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits, pseudonym: &[u8]) -> ProxyModel {
    let mut m = ProxyModel {
        forwarded: Vec::new(),
        status: Status::NeedInput,
        reason: "",
        consumed_min: 0,
        consumed_max: 0,
        head_wait_ok: false,
        body_wait_ok: false,
        reject_at: 0,
        boundaries: vec![0],
        output: Vec::new(),
        expect_417: false,
    };
    let mut at = 0;
    loop {
        m.consumed_min = at;
        m.consumed_max = at;
        if at == stream.len() {
            break; // waiting at a boundary
        }
        let rest = &stream[at..];
        let d = diagnose_limited(rest, hl);
        let (method, target, headers) = match d.verdict {
            Verdict::Accept { method, target, headers } => (method, target, headers),
            Verdict::Reject => {
                m.status = Status::Rejected;
                m.reason = R_HEAD;
                m.head_wait_ok = incomplete_permitted(rest, hl);
                break;
            }
            _ => break, // head incomplete: waiting at a boundary
        };
        let t = match transform(&method, &target, &headers, bl, pseudonym) {
            Ok(t) => t,
            Err(r) => {
                m.status = Status::Rejected;
                m.reason = r;
                m.expect_417 = expect_bad(&headers);
                break;
            }
        };
        let body_start = at + d.consumed;
        let body = &stream[body_start..];
        let mut f = Forwarded { start: at, body_start, t, pieces: Vec::new(), end: None };
        match model_body(f.t.framing, body, bl) {
            BodyDiag::Accept { consumed, body: content, .. } => {
                f.pieces = match f.t.framing {
                    ModelFraming::Chunked => chunk_pieces(body, consumed),
                    _ if content.is_empty() => vec![],
                    _ => vec![content],
                };
                let end = body_start + consumed;
                f.end = Some(end);
                let close = f.t.close;
                m.output.extend(f.octets());
                m.forwarded.push(f);
                m.boundaries.push(end);
                at = end;
                if close {
                    m.consumed_min = at;
                    m.consumed_max = at;
                    m.status = Status::Closed;
                    break;
                }
            }
            BodyDiag::Incomplete => {
                match f.t.framing {
                    ModelFraming::Length(_) => {
                        if !body.is_empty() {
                            f.pieces = vec![body.to_vec()];
                        }
                        m.consumed_min = stream.len();
                        m.consumed_max = stream.len();
                    }
                    _ => {
                        f.pieces = chunk_pieces(body, body.len());
                        m.consumed_min = body_start + data_end(&f, body);
                        m.consumed_max = stream.len();
                    }
                }
                m.output.extend(f.octets());
                m.forwarded.push(f);
                break;
            }
            BodyDiag::Reject { at: a, .. } => {
                f.pieces = chunk_pieces(body, a);
                m.consumed_min = body_start + data_end(&f, body);
                m.consumed_max = body_start + a;
                m.reject_at = body_start + a;
                m.status = Status::Rejected;
                m.reason = R_BODY;
                m.body_wait_ok = true; // subject to the D-040 bound, checked against the actual consumed count
                m.output.extend(f.octets());
                m.forwarded.push(f);
                break;
            }
        }
    }
    m
}

/// Offset (in the body) just after the last data octet forwarded: the decoder cannot hand out
/// content it has not consumed.
fn data_end(f: &Forwarded, body: &[u8]) -> usize {
    // Walk the chunk framing again to find where the last forwarded piece ends.
    let mut i = 0;
    let mut end = 0;
    for p in &f.pieces {
        let j = i + body[i..].windows(2).position(|w| w == b"\r\n").unwrap_or(0);
        let start = j + 2;
        end = start + p.len();
        i = start + p.len() + 2;
        if i > body.len() {
            break;
        }
    }
    end
}

/// Read the octets the proxy wrote back into requests, using the model's forwarded heads as the
/// expected structure: every head must be exactly the model's, every body canonical (`content-
/// length` octets, or canonical chunks ending in `0 CRLF CRLF`). Returns, per request, the
/// content and whether it is complete; Err on any structural deviation.
pub fn read_output(out: &[u8], expected: &[Forwarded]) -> Result<Vec<(Vec<u8>, bool)>, String> {
    let mut i = 0;
    let mut res = Vec::new();
    for (k, f) in expected.iter().enumerate() {
        if i == out.len() {
            return Err(format!("output ends before forwarded request {}", k));
        }
        if !out[i..].starts_with(&f.t.head) {
            return Err(format!("request {}: head differs: expected {} got {}", k, crate::esc_max(&f.t.head, 300), crate::esc_max(&out[i..], 300)));
        }
        i += f.t.head.len();
        let mut content = Vec::new();
        let complete;
        match f.t.framing {
            ModelFraming::NoBody => complete = true,
            ModelFraming::Length(n) => {
                let take = (n as usize).min(out.len() - i);
                content.extend_from_slice(&out[i..i + take]);
                i += take;
                complete = take == n as usize;
            }
            ModelFraming::Chunked => loop {
                let Some(p) = out[i..].windows(2).position(|w| w == b"\r\n") else {
                    if i == out.len() {
                        complete = false;
                        break;
                    }
                    return Err(format!("request {}: partial chunk-size line at output offset {}", k, i));
                };
                let line = &out[i..i + p];
                let size = std::str::from_utf8(line).ok().and_then(|s| usize::from_str_radix(s, 16).ok());
                let canonical = size.map_or(false, |s| format!("{:x}", s).as_bytes() == line);
                if !canonical {
                    return Err(format!("request {}: non-canonical chunk-size {}", k, crate::esc(line)));
                }
                let size = size.unwrap();
                i += p + 2;
                if size == 0 {
                    if !out[i..].starts_with(b"\r\n") {
                        return Err(format!("request {}: last chunk not followed by CRLF (trailers?)", k));
                    }
                    i += 2;
                    complete = true;
                    break;
                }
                if i + size + 2 > out.len() {
                    return Err(format!("request {}: chunk of {} octets cut by the end of the output", k, size));
                }
                content.extend_from_slice(&out[i..i + size]);
                if &out[i + size..i + size + 2] != b"\r\n" {
                    return Err(format!("request {}: chunk data not followed by CRLF", k));
                }
                i += size + 2;
            },
        }
        res.push((content, complete));
        if !complete {
            break;
        }
    }
    if i != out.len() {
        return Err(format!("{} unexpected octets after the forwarded requests: {}", out.len() - i, crate::esc_max(&out[i..], 200)));
    }
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ironhttp::TEST_LIMITS;
    use crate::request::TEST_BODY_LIMITS;

    fn m(s: &[u8]) -> ProxyModel {
        model_proxy(s, &TEST_LIMITS, &TEST_BODY_LIMITS, b"p")
    }

    #[test]
    fn transform_basics() {
        let r = m(b"GET http://Ex.com:8/a?b HTTP/1.1\r\nHost: ex.COM:8\r\nConnection: x-a, ,close\r\nX-A: 1\r\nKeep-Alive: 5\r\nUser-Agent: u\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n");
        assert_eq!(r.status, Status::Closed);
        assert_eq!(r.output, b"GET /a?b HTTP/1.1\r\nHost: ex.COM:8\r\nUser-Agent: u\r\nvia: 1.1 p\r\n\r\n");
        assert_eq!(m(b"GET http://a HTTP/1.1\r\nHost: b\r\n\r\n").reason, R_MISMATCH);
        assert_eq!(m(b"GET http://a:80/ HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_MISMATCH);
        assert_eq!(m(b"GET http://u@a/ HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_AUTHORITY);
        assert_eq!(m(b"OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_TARGET);
        assert_eq!(m(b"POST / HTTP/1.1\r\nHost: a\r\nConnection: content_length\r\n\r\n").reason, R_CONN_REFUSED);
        assert_eq!(m(b"POST / HTTP/1.1\r\nHost: a\r\nKeep_Alive: 1\r\n\r\n").reason, R_LOOKALIKE);
        assert_eq!(m(b"get / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n\r\nx").reason, R_CASE_VARIANT);
        assert_eq!(m(b"HEAD / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n\r\nx").reason, R_BODILESS);
        assert_eq!(m(b"GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n").reason, R_BODILESS);
        let g = m(b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nok");
        assert_eq!(g.output, b"GET / HTTP/1.1\r\nHost: a\r\ncontent-length: 2\r\nvia: 1.1 p\r\n\r\nok");
        assert_eq!(m(b"GET /?a[]=1&b={x} HTTP/1.1\r\nHost: a\r\n\r\n").output, b"GET /?a[]=1&b={x} HTTP/1.1\r\nHost: a\r\nvia: 1.1 p\r\n\r\n");
        assert_eq!(m(b"GET /#x HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_TARGET);
        assert_eq!(m(b"POST / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\nContent-Length: 1\r\n\r\nx").reason, R_EXPECT);
        assert_eq!(m(b"GET / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\n\r\n").reason, R_EXPECT_NO_CONTENT);
        let e = m(b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-Continue\r\nContent-Length: 1\r\n\r\nx");
        assert_eq!(e.output, b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-Continue\r\ncontent-length: 1\r\nvia: 1.1 p\r\n\r\nx");
        assert_eq!(m(b"head / HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_CASE_VARIANT);
        assert_eq!(m(b"Delete / HTTP/1.1\r\nHost: a\r\n\r\n").reason, R_CASE_VARIANT);
        let c = m(b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nTrailer: X\r\n\r\n5\r\nhello\r\n0\r\nX: y\r\n\r\n");
        assert_eq!(c.output, b"POST / HTTP/1.1\r\nHost: a\r\ntransfer-encoding: chunked\r\nvia: 1.1 p\r\n\r\n5\r\nhello\r\n0\r\n\r\n");
    }
}
