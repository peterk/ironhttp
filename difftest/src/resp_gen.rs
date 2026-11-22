//! M4 structured-random upstream answers: interim heads, a final head, a body framed by
//! Content-Length / chunked / nothing (close-delimited), and mutations of head and framing
//! taken from the response-side attack classes (RFC 9112 §4, §6.3; D-073..D-091).
//!
//! UNVERIFIED TEST CODE. Deterministic per seed (SplitMix64 of `gen.rs`).

use crate::gen::Rng;

const REASONS: &[&[u8]] = &[b"OK", b"", b"Not Found", b" leading-sp", b"tab\there", b"obs\x80\xfftext", b"Continue", b"x"];
const STATUSES: &[u16] = &[200, 200, 200, 201, 204, 206, 301, 302, 304, 400, 404, 418, 500, 503, 599, 299];
const INTERIM: &[u16] = &[100, 102, 103, 199];

const PLAIN_FIELDS: &[(&[u8], &[u8])] = &[
    (b"Server", b"nginx"),
    (b"Date", b"Thu, 19 Nov 2026 10:00:00 GMT"),
    (b"Content-Type", b"text/plain; charset=utf-8"),
    (b"Set-Cookie", b"a=1; Path=/"),
    (b"Set-Cookie", b"b=2"),
    (b"ETag", b"\"abc\""),
    (b"cache-control", b"no-cache"),
    (b"Vary", b"Accept-Encoding"),
    (b"Location", b"/elsewhere"),
    (b"X-Foo", b"bar"),
    (b"X-Empty", b""),
    (b"X-Ows", b"  padded\t"),
    (b"Via", b"1.0 upstream"),
    (b"X-Obs", b"\x80\xfe"),
];
const HOP_FIELDS: &[(&[u8], &[u8])] = &[
    (b"Connection", b"close"),
    (b"Connection", b"keep-alive"),
    (b"Connection", b"X-Foo"),
    (b"Connection", b"Close, X-Foo"),
    (b"Connection", b", ,close"),
    (b"Keep-Alive", b"timeout=5"),
    (b"Trailer", b"X-T"),
    (b"Upgrade", b"h2c"),
    (b"Proxy-Authenticate", b"Basic"),
    (b"TE", b"trailers"),
    (b"Proxy-Connection", b"keep-alive"),
];
const BAD_FIELDS: &[(&[u8], &[u8])] = &[
    (b"Connection", b"Content-Length"),
    (b"Connection", b"transfer_encoding"),
    (b"Connection", b"a b"),
    (b"Connection", b"Via"),
    (b"Transfer_Encoding", b"chunked"),
    (b"Content_Length", b"5"),
    (b"Keep_Alive", b"x"),
    (b"Host_", b"x"),
];

const BODIES: &[&[u8]] = &[b"hello", b"", b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", b"0\r\n\r\n", b"\r\n\r\n", b"x"];

fn body(rng: &mut Rng) -> Vec<u8> {
    if rng.chance(20) {
        let n = rng.below(300);
        (0..n).map(|_| rng.below(256) as u8).collect()
    } else {
        let mut b = Vec::new();
        for _ in 0..1 + rng.below(3) {
            b.extend_from_slice(BODIES[rng.below(BODIES.len())]);
        }
        b
    }
}

fn line(out: &mut Vec<u8>, n: &[u8], v: &[u8]) {
    out.extend_from_slice(n);
    out.extend_from_slice(b": ");
    out.extend_from_slice(v);
    out.extend_from_slice(b"\r\n");
}

fn status_line(out: &mut Vec<u8>, rng: &mut Rng, status: u16) {
    out.extend_from_slice(format!("HTTP/1.1 {} ", status).as_bytes());
    out.extend_from_slice(REASONS[rng.below(REASONS.len())]);
    out.extend_from_slice(b"\r\n");
}

fn plain_fields(out: &mut Vec<u8>, rng: &mut Rng, what: &mut Vec<String>) {
    for _ in 0..rng.below(4) {
        let (n, v) = PLAIN_FIELDS[rng.below(PLAIN_FIELDS.len())];
        line(out, n, v);
    }
    if rng.chance(25) {
        let (n, v) = HOP_FIELDS[rng.below(HOP_FIELDS.len())];
        line(out, n, v);
        what.push(format!("hop[{}: {}]", String::from_utf8_lossy(n), String::from_utf8_lossy(v)));
    }
    if rng.chance(4) {
        let (n, v) = BAD_FIELDS[rng.below(BAD_FIELDS.len())];
        line(out, n, v);
        what.push(format!("bad[{}: {}]", String::from_utf8_lossy(n), String::from_utf8_lossy(v)));
    }
}

/// Chunked encoding of `data` in 1..4 chunks, with upper/lower hex, optional trailers.
fn chunked(rng: &mut Rng, data: &[u8], what: &mut Vec<String>) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < data.len() {
        let n = 1 + rng.below(data.len() - i);
        let size = if rng.chance(20) { format!("{:X}", n) } else { format!("{:x}", n) };
        out.extend_from_slice(size.as_bytes());
        out.extend_from_slice(b"\r\n");
        out.extend_from_slice(&data[i..i + n]);
        out.extend_from_slice(b"\r\n");
        i += n;
    }
    out.extend_from_slice(b"0\r\n");
    if rng.chance(20) {
        out.extend_from_slice(b"X-Trailer: t\r\n");
        what.push("trailer".into());
    }
    out.extend_from_slice(b"\r\n");
    out
}

/// One answer for a request with `method`. Returns (octets, description).
pub fn answer(rng: &mut Rng, method: &[u8], what: &mut Vec<String>) -> Vec<u8> {
    let mut out = Vec::new();
    let many = rng.chance(20);
    let n_interim = if rng.chance(15) { 1 + rng.below(if many { 4 } else { 2 }) } else { 0 };
    for _ in 0..n_interim {
        let s = INTERIM[rng.below(INTERIM.len())];
        status_line(&mut out, rng, s);
        if rng.chance(30) {
            line(&mut out, b"Link", b"</s.css>; rel=preload");
        }
        out.extend_from_slice(b"\r\n");
        what.push(format!("{}", s));
    }
    let status = if rng.chance(2) { 101 } else { STATUSES[rng.below(STATUSES.len())] };
    what.push(format!("{}", status));
    status_line(&mut out, rng, status);
    plain_fields(&mut out, rng, what);
    let nobody = method == b"HEAD" || status == 204 || status == 304 || status < 200;
    let content = body(rng);
    // framing choice
    let r = rng.below(100);
    let mut tail = Vec::new();
    if r < 40 {
        let n = if nobody { 5 + rng.below(100) } else { content.len() };
        line(&mut out, b"Content-Length", n.to_string().as_bytes());
        if !nobody {
            tail = content.clone();
        }
        what.push("cl".into());
    } else if r < 65 {
        let lower = rng.chance(20);
        let cap = rng.chance(15);
        line(&mut out, if lower { b"transfer-encoding" } else { b"Transfer-Encoding" }, if cap { b"Chunked" } else { b"chunked" });
        if !nobody {
            tail = chunked(rng, &content, what);
        }
        what.push("chunked".into());
    } else if r < 85 {
        if !nobody {
            tail = content.clone();
        }
        what.push("none".into());
    } else {
        // framing attacks
        let (n, a, b): (&str, &[u8], &[u8]) = [
            ("cl+te", &b"Content-Length: 5\r\nTransfer-Encoding: chunked\r\n"[..], &b"5\r\nhello\r\n0\r\n\r\n"[..]),
            ("dup-cl-same", b"Content-Length: 5\r\nContent-Length: 5\r\n", b"hello"),
            ("dup-cl-diff", b"Content-Length: 5\r\nContent-Length: 6\r\n", b"hello!"),
            ("cl-list", b"Content-Length: 5, 5\r\n", b"hello"),
            ("cl-leading-zero", b"Content-Length: 05\r\n", b"hello"),
            ("cl-plus", b"Content-Length: +5\r\n", b"hello"),
            ("cl-huge", b"Content-Length: 99999999999999999999\r\n", b"hello"),
            ("te-gzip", b"Transfer-Encoding: gzip\r\n", b"hello"),
            ("te-gzip-chunked", b"Transfer-Encoding: gzip, chunked\r\n", b"5\r\nhello\r\n0\r\n\r\n"),
            ("te-twice", b"Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n", b"5\r\nhello\r\n0\r\n\r\n"),
            ("cl0-204", b"Content-Length: 0\r\n", b""),
            ("chunk-ext", b"Transfer-Encoding: chunked\r\n", b"5;x=y\r\nhello\r\n0\r\n\r\n"),
            ("chunk-lf", b"Transfer-Encoding: chunked\r\n", b"5\nhello\r\n0\r\n\r\n"),
            ("chunk-size-short", b"Transfer-Encoding: chunked\r\n", b"3\r\nhello\r\n0\r\n\r\n"),
            ("chunk-overflow", b"Transfer-Encoding: chunked\r\n", b"ffffffffffffffffff\r\nhello\r\n0\r\n\r\n"),
            ("bad-trailer", b"Transfer-Encoding: chunked\r\n", b"5\r\nhello\r\n0\r\nX : y\r\n\r\n"),
        ][rng.below(16)];
        out.extend_from_slice(a);
        tail = b.to_vec();
        what.push(format!("framing[{}]", n));
    }
    out.extend_from_slice(b"\r\n");
    out.extend(tail);
    out
}

/// Byte-level mutations of a response head (applied to the first head of `r`).
pub const RESP_MUTATIONS: &[(&str, fn(&mut Rng, &mut Vec<u8>) -> bool)] = &[
    ("bare-lf", |rng, r| replace_nth(rng, r, b"\r\n", b"\n")),
    ("bare-cr", |rng, r| replace_nth(rng, r, b"\r\n", b"\r")),
    ("obs-fold", |rng, r| replace_nth(rng, r, b"\r\n", b"\r\n folded\r\n")),
    ("ws-before-colon", |rng, r| replace_nth(rng, r, b": ", b" : ")),
    ("http10", |_, r| replace_first(r, b"HTTP/1.1", b"HTTP/1.0")),
    ("lower-version", |_, r| replace_first(r, b"HTTP/1.1", b"http/1.1")),
    ("http2", |_, r| replace_first(r, b"HTTP/1.1", b"HTTP/2.0")),
    ("no-sp-empty-reason", |_, r| {
        // "HTTP/1.1 NNN <reason>\r\n" -> "HTTP/1.1 NNN\r\n"
        if r.len() < 13 {
            return false;
        }
        let Some(e) = r.windows(2).position(|w| w == b"\r\n") else { return false };
        if e < 12 {
            return false;
        }
        r.drain(12..e);
        true
    }),
    ("double-sp", |_, r| replace_first(r, b"HTTP/1.1 ", b"HTTP/1.1  ")),
    ("tab-sep", |_, r| replace_first(r, b"HTTP/1.1 ", b"HTTP/1.1\t")),
    ("status-2digit", |_, r| {
        if r.len() > 12 && r[9..12].iter().all(u8::is_ascii_digit) {
            r.remove(11);
            true
        } else {
            false
        }
    }),
    ("status-4digit", |_, r| {
        if r.len() > 12 {
            r.insert(12, b'0');
            true
        } else {
            false
        }
    }),
    ("status-600", |_, r| set_status(r, b"600")),
    ("status-099", |_, r| set_status(r, b"099")),
    ("status-000", |_, r| set_status(r, b"000")),
    ("ctl-reason", |_, r| {
        if r.len() > 13 {
            r.insert(13, 0x01);
            true
        } else {
            false
        }
    }),
    ("leading-crlf", |_, r| {
        r.splice(0..0, b"\r\n".iter().copied());
        true
    }),
    ("nul-in-value", |rng, r| replace_nth(rng, r, b": ", b": \x00")),
    ("truncate", |rng, r| {
        if r.len() < 2 {
            return false;
        }
        let n = 1 + rng.below(r.len() - 1);
        r.truncate(n);
        true
    }),
    ("extra-after", |rng, r| {
        r.extend_from_slice([&b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"[..], b"\r\n", b"junk"][rng.below(3)]);
        true
    }),
    ("space-in-name", |rng, r| replace_nth(rng, r, b"-", b" ")),
];

fn set_status(r: &mut [u8], s: &[u8; 3]) -> bool {
    if r.len() > 12 && r.starts_with(b"HTTP/1.1 ") {
        r[9..12].copy_from_slice(s);
        true
    } else {
        false
    }
}

fn replace_first(r: &mut Vec<u8>, from: &[u8], to: &[u8]) -> bool {
    match r.windows(from.len()).position(|w| w == from) {
        Some(p) => {
            r.splice(p..p + from.len(), to.iter().copied());
            true
        }
        None => false,
    }
}

/// Replace one random occurrence of `from` within the first head (up to the first CRLF CRLF).
fn replace_nth(rng: &mut Rng, r: &mut Vec<u8>, from: &[u8], to: &[u8]) -> bool {
    let end = r.windows(4).position(|w| w == b"\r\n\r\n").map(|p| p + 4).unwrap_or(r.len());
    let pos: Vec<usize> = (0..end.saturating_sub(from.len() - 1)).filter(|&i| r[i..].starts_with(from)).collect();
    if pos.is_empty() {
        return false;
    }
    let p = pos[rng.below(pos.len())];
    r.splice(p..p + from.len(), to.iter().copied());
    true
}

const METHODS: &[&[u8]] = &[b"GET", b"GET", b"HEAD", b"POST", b"DELETE", b"OPTIONS"];

/// One response-side test input: (request method, request carries `close`, upstream octets,
/// description). Half of the answers are mutated (a fifth of those twice).
pub fn bulk_response(seed: u64) -> (Vec<u8>, bool, Vec<u8>, String) {
    let mut rng = Rng::new(seed ^ 0x3c6e_f372_fe94_f82b);
    let method = METHODS[rng.below(METHODS.len())].to_vec();
    let close = rng.chance(10);
    let mut what = vec![String::from_utf8_lossy(&method).into_owned()];
    if close {
        what.push("req-close".into());
    }
    let mut a = answer(&mut rng, &method, &mut what);
    let n = if rng.chance(50) { 0 } else if rng.chance(20) { 2 } else { 1 };
    for _ in 0..n {
        let (name, f) = RESP_MUTATIONS[rng.below(RESP_MUTATIONS.len())];
        if f(&mut rng, &mut a) {
            what.push(format!("mut[{}]", name));
        }
    }
    (method, close, a, what.join("+"))
}

/// The request a client sends for `bulk_response` (origin-form, Host, no body).
pub fn request_for(method: &[u8], close: bool) -> Vec<u8> {
    let mut r = method.to_vec();
    r.extend_from_slice(b" /r HTTP/1.1\r\nHost: a\r\n");
    if close {
        r.extend_from_slice(b"Connection: close\r\n");
    }
    r.extend_from_slice(b"\r\n");
    r
}
