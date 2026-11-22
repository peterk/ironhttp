//! Structured-random request heads for bulk differential runs.
//!
//! [`valid_head`] builds a head that is valid under the strict policy (see `model`), together
//! with the parse result it must produce. [`mutate`] then damages it with the obfuscations
//! from the attack corpus (bare LF, whitespace before the colon, obs-fold, control bytes,
//! Transfer-Encoding / Content-Length tricks, version games, truncation ...).
//!
//! Deliberately dependency-free and deterministic: a seed fully determines the input, so a
//! disagreement is reproduced with `cargo run -p difftest -- --bulk 1 --seed <seed>`.

use crate::Verdict;

/// SplitMix64: tiny, good enough, and stable across platforms and releases.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform-ish in `0..n` (`n > 0`).
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<'a, T: ?Sized>(&mut self, items: &[&'a T]) -> &'a T {
        items[self.below(items.len())]
    }
}

const TCHARS: &[u8] = b"!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
const METHODS: &[&[u8]] = &[b"GET", b"POST", b"PUT", b"DELETE", b"HEAD", b"OPTIONS", b"PATCH"];
const TARGETS: &[&[u8]] = &[
    b"/",
    b"/index.html",
    b"/a/b/c?x=1&y=2",
    b"/%41%2f?q=%00",
    b"*",
    b"http://localhost/",
    b"http://localhost:8080/p?q",
    b"localhost:443",
    b"/a//b/../c;p=1",
];
const NAMES: &[&[u8]] = &[
    b"Host",
    b"host",
    b"Content-Length",
    b"content-length",
    b"Transfer-Encoding",
    b"Connection",
    b"Accept",
    b"User-Agent",
    b"Cookie",
    b"X-Forwarded-For",
    b"Content-Type",
    b"Expect",
    b"Te",
    b"Trailer",
    b"Upgrade",
];
const VALUES: &[&[u8]] = &[
    b"localhost",
    b"0",
    b"5",
    b"42",
    b"chunked",
    b"keep-alive",
    b"close",
    b"*/*",
    b"text/html; charset=utf-8",
    b"a=1; b=2",
    b"gzip, deflate",
    b"100-continue",
    b"",
];
const OWS: &[&[u8]] = &[b"", b" ", b" ", b" ", b"\t", b"  ", b" \t", b"\t "];

/// Field lines (without CRLF) taken from the attack corpus; injected by [`mutate`].
pub const OBFUSCATED_LINES: &[&[u8]] = &[
    b"Transfer-Encoding: xchunked",
    b"Transfer-Encoding : chunked",
    b"Transfer-Encoding\t: chunked",
    b" Transfer-Encoding: chunked",
    b"Transfer-Encoding: \x0bchunked",
    b"Transfer-Encoding:\tchunked",
    b"Transfer-Encoding: chunked\t",
    b"Transfer-Encoding: chunked, identity",
    b"Transfer-Encoding: identity",
    b"Transfer-Encoding: Chunked",
    b"Transfer-Encoding:",
    b"Transfer_Encoding: chunked",
    b"Transfer-Encoding: chunked\x00",
    b"X: y\nTransfer-Encoding: chunked",
    b"X: y\rTransfer-Encoding: chunked",
    b"X: y\r\n Transfer-Encoding: chunked",
    b"Content-Length: +5",
    b"Content-Length: -5",
    b"Content-Length: 0x5",
    b"Content-Length: 05",
    b"Content-Length: 5, 5",
    b"Content-Length:  5",
    b"Content-Length : 5",
    b"Content-Length: 18446744073709551616",
    b"Content-Length: 5\x00",
    b"Content-Length:",
    b"Host: evil.example",
    b"Host : localhost",
    b"NoColonHere",
    b": empty-name",
];

/// A generated head with the result every correct strict parser must produce for it.
pub struct GenHead {
    pub bytes: Vec<u8>,
    pub expected: Verdict,
}

fn token(rng: &mut Rng, max: usize) -> Vec<u8> {
    (0..1 + rng.below(max)).map(|_| TCHARS[rng.below(TCHARS.len())]).collect()
}

/// A field value with no leading/trailing whitespace: VCHAR, obs-text, inner SP/HTAB.
fn field_value(rng: &mut Rng) -> Vec<u8> {
    let n = rng.below(12);
    let mut v: Vec<u8> = (0..n)
        .map(|_| match rng.below(10) {
            0 => b' ',
            1 => b'\t',
            2 => 0x80 + rng.below(0x80) as u8,
            _ => 0x21 + rng.below(0x7e - 0x21 + 1) as u8,
        })
        .collect();
    while let Some(b' ' | b'\t') = v.first() {
        v.remove(0);
    }
    while let Some(b' ' | b'\t') = v.last() {
        v.pop();
    }
    v
}

/// A head that is valid under the strict M1 policy, optionally followed by body bytes
/// (which a head parser must not look at).
pub fn valid_head(rng: &mut Rng) -> GenHead {
    let method = if rng.chance(85) { rng.pick(METHODS).to_vec() } else { token(rng, 8) };
    let target = if rng.chance(80) {
        rng.pick(TARGETS).to_vec()
    } else {
        let n = 1 + rng.below(16);
        (0..n).map(|_| 0x21 + rng.below(0x7e - 0x21 + 1) as u8).collect()
    };
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&method);
    bytes.push(b' ');
    bytes.extend_from_slice(&target);
    bytes.extend_from_slice(b" HTTP/1.1\r\n");
    let mut headers = Vec::new();
    for _ in 0..rng.below(7) {
        let name = if rng.chance(85) { rng.pick(NAMES).to_vec() } else { token(rng, 10) };
        let value = if rng.chance(70) { rng.pick(VALUES).to_vec() } else { field_value(rng) };
        bytes.extend_from_slice(&name);
        bytes.push(b':');
        bytes.extend_from_slice(rng.pick(OWS));
        bytes.extend_from_slice(&value);
        bytes.extend_from_slice(rng.pick(OWS));
        bytes.extend_from_slice(b"\r\n");
        headers.push((name, value));
    }
    bytes.extend_from_slice(b"\r\n");
    match rng.below(4) {
        0 => bytes.extend_from_slice(b"hello"),
        1 => bytes.extend_from_slice(b"5\r\nhello\r\n0\r\n\r\n"),
        2 => bytes.extend_from_slice(b"GET /next HTTP/1.1\r\nHost: localhost\r\n\r\n"),
        _ => {}
    }
    GenHead { bytes, expected: Verdict::Accept { method, target, headers } }
}

fn positions(hay: &[u8], needle: &[u8]) -> Vec<usize> {
    (0..hay.len().saturating_sub(needle.len() - 1)).filter(|&i| hay[i..].starts_with(needle)).collect()
}

fn head_len(bytes: &[u8]) -> usize {
    positions(bytes, b"\r\n\r\n").first().map_or(bytes.len(), |p| p + 4)
}

fn splice(bytes: &mut Vec<u8>, at: usize, remove: usize, insert: &[u8]) {
    bytes.splice(at..at + remove, insert.iter().copied());
}

type Mutation = (&'static str, fn(&mut Rng, &mut Vec<u8>) -> bool);

/// Every mutation returns `false` if it was not applicable (and then changed nothing).
pub const MUTATIONS: &[Mutation] = &[
    ("lf-for-crlf", |rng, b| {
        let p = positions(&b[..head_len(b)], b"\r\n");
        !p.is_empty() && {
            let at = p[rng.below(p.len())];
            splice(b, at, 2, b"\n");
            true
        }
    }),
    ("cr-for-crlf", |rng, b| {
        let p = positions(&b[..head_len(b)], b"\r\n");
        !p.is_empty() && {
            let at = p[rng.below(p.len())];
            splice(b, at, 2, b"\r");
            true
        }
    }),
    ("ws-before-colon", |rng, b| {
        let p = positions(&b[..head_len(b)], b":");
        !p.is_empty() && {
            let at = p[rng.below(p.len())];
            let ws: &[u8] = rng.pick(&[b" ", b"\t", b"  ", b"\x0b"]);
            splice(b, at, 0, ws);
            true
        }
    }),
    ("obs-fold", |rng, b| {
        let first = positions(b, b"\r\n").first().copied();
        let end = head_len(b);
        match first {
            Some(f) if f + 2 < end => {
                let at = f + 2 + rng.below(end - f - 2);
                let fold: &[u8] = rng.pick(&[b"\r\n ", b"\r\n\t", b"\n "]);
                splice(b, at, 0, fold);
                true
            }
            _ => false,
        }
    }),
    ("insert-ctl", |rng, b| {
        let end = head_len(b);
        let at = rng.below(end + 1);
        let c = [0x00u8, 0x01, 0x08, 0x0b, 0x0c, 0x1b, 0x7f, b'\r', b'\n'][rng.below(9)];
        splice(b, at, 0, &[c]);
        true
    }),
    ("insert-byte", |rng, b| {
        let at = rng.below(head_len(b) + 1);
        let c = rng.next_u64() as u8;
        splice(b, at, 0, &[c]);
        true
    }),
    ("delete-byte", |rng, b| {
        let end = head_len(b);
        end > 0 && {
            let at = rng.below(end);
            splice(b, at, 1, b"");
            true
        }
    }),
    ("duplicate-line", |rng, b| {
        let p = positions(&b[..head_len(b)], b"\r\n");
        p.len() >= 3 && {
            let i = rng.below(p.len() - 2);
            let line = b[p[i] + 2..p[i + 1] + 2].to_vec();
            splice(b, p[i] + 2, 0, &line);
            true
        }
    }),
    ("version", |rng, b| {
        let p = positions(b, b"HTTP/1.1");
        !p.is_empty() && {
            let v: &[u8] = rng.pick(&[
                b"HTTP/1.0", b"HTTP/2.0", b"HTTP/1.10", b"http/1.1", b"HTTP/01.1", b"HTTP/1.1 ", b"HTTP/0.9",
                b"HTTP/1.2", b"HTTP/1,1", b"HTTP/1.", b"HTTP/11", b"",
            ]);
            splice(b, p[0], 8, v);
            true
        }
    }),
    ("request-line-space", |rng, b| {
        let p = positions(&b[..head_len(b)], b" ");
        !p.is_empty() && {
            let at = p[rng.below(p.len().min(2))];
            let ws: &[u8] = rng.pick(&[b"  ", b"\t", b" \t", b""]);
            splice(b, at, 1, ws);
            true
        }
    }),
    ("leading-junk", |rng, b| {
        let junk: &[u8] = rng.pick(&[b"\r\n", b"\n", b" ", b"\r\n\r\n", b"\x00", b"\t"]);
        splice(b, 0, 0, junk);
        true
    }),
    ("truncate", |rng, b| {
        let end = head_len(b);
        end > 0 && {
            b.truncate(rng.below(end));
            true
        }
    }),
    ("inject-obfuscated-line", |rng, b| {
        let p = positions(&b[..head_len(b)], b"\r\n");
        !p.is_empty() && {
            let at = p[rng.below(p.len())] + 2;
            let mut line = rng.pick(OBFUSCATED_LINES).to_vec();
            line.extend_from_slice(b"\r\n");
            splice(b, at, 0, &line);
            true
        }
    }),
    ("obs-text-byte", |rng, b| {
        let end = head_len(b);
        end > 0 && {
            let at = rng.below(end);
            b[at] = 0x80 + rng.below(0x80) as u8;
            true
        }
    }),
];

/// Apply one to three random mutations; returns the damaged bytes and the mutation names.
pub fn mutate(rng: &mut Rng, valid: &[u8]) -> (Vec<u8>, Vec<&'static str>) {
    let mut bytes = valid.to_vec();
    let mut applied = Vec::new();
    let want = 1 + rng.below(3);
    let mut attempts = 0;
    while applied.len() < want && attempts < 20 {
        attempts += 1;
        let (name, f) = MUTATIONS[rng.below(MUTATIONS.len())];
        if f(rng, &mut bytes) {
            applied.push(name);
        }
    }
    (bytes, applied)
}

/// The input for `seed` in a bulk run: (bytes, description). Roughly one in five inputs is
/// left valid so that accept paths are compared as well.
pub fn bulk_input(seed: u64) -> (Vec<u8>, String) {
    let mut rng = Rng::new(seed);
    let head = valid_head(&mut rng);
    if rng.chance(20) {
        (head.bytes, "valid".to_string())
    } else {
        let (bytes, names) = mutate(&mut rng, &head.bytes);
        (bytes, names.join("+"))
    }
}

// =====================================================================================
// M2: whole requests (head + body) for bulk runs of the request invariants R1-R6.
// =====================================================================================

const BENIGN: &[&[u8]] = &[b"Host: localhost", b"Accept: */*", b"User-Agent: gen/1", b"X-Foo: bar", b"Connection: keep-alive", b"Te: trailers", b"Trailer: X-Sum"];
const CL_NAMES: &[&[u8]] = &[b"Content-Length", b"content-length", b"CONTENT-LENGTH", b"Content-length"];
const TE_NAMES: &[&[u8]] = &[b"Transfer-Encoding", b"transfer-encoding", b"TRANSFER-ENCODING"];
const CHUNKED: &[&[u8]] = &[b"chunked", b"Chunked", b"CHUNKED", b"cHuNkEd"];
/// Transfer-Encoding values from the corpus (A03, A04, A06) that are not exactly `chunked`.
const TE_BAD: &[&[u8]] = &[
    b"gzip, chunked", b"chunked, chunked", b"chunked,", b", chunked", b"identity", b"xchunked", b"chunked;q=1",
    b"\"chunked\"", b"chu nked", b"chun\xe2\x84\xaaed", b"\xa0chunked", b"", b"chunked, identity",
];
/// Content-Length values from the corpus (A07, A08) that are not canonical decimal.
const CL_BAD: &[&[u8]] = &[
    b"+5", b"-5", b"-0", b"0x5", b"05", b"010", b"5 5", b"5.0", b"5e0", b"5abc", b"", b"5, 5", b"5,5",
    b"18446744073709551616", b"18446744073709551621", b"\xd9\xa5", b",5", b"00",
];
/// Malformed or interesting trailer lines (A18).
const TRAILER_LINES: &[&[u8]] = &[
    b"X-Trailer : v", b" X-Trailer: v", b"X-Trailer: a\x00b", b"garbage", b": v", b"X-Trailer: v\n",
    b"Transfer-Encoding: chunked", b"Content-Length: 99", b"Host: evil.example", b"X-Empty:", b"X-Ows: \t v \t",
    b"GET /admin HTTP/1.1",
];

fn hex(rng: &mut Rng, n: usize) -> Vec<u8> {
    let s = format!("{:x}", n);
    if rng.chance(20) {
        s.to_uppercase().into_bytes()
    } else {
        s.into_bytes()
    }
}

/// Random content, sometimes containing framing-like octet sequences.
fn content(rng: &mut Rng, max: usize) -> Vec<u8> {
    let n = rng.below(max + 1);
    let mut v: Vec<u8> = (0..n).map(|_| if rng.chance(70) { b'a' + rng.below(26) as u8 } else { rng.next_u64() as u8 }).collect();
    if n > 6 && rng.chance(25) {
        let ins: &[u8] = rng.pick(&[&b"0\r\n\r\n"[..], b"\r\n", b"GET / HTTP/1.1\r\n\r\n", b"5\r\n"]);
        let at = rng.below(n - ins.len().min(n) + 1);
        v[at..at + ins.len().min(n - at)].copy_from_slice(&ins[..ins.len().min(n - at)]);
    }
    v
}

/// A request that is valid under the M2 policy (with `TEST_BODY_LIMITS`), possibly followed
/// by more octets (a pipelined request, garbage). Returns the bytes and the framing used.
pub fn valid_request(rng: &mut Rng) -> (Vec<u8>, &'static str) {
    let method: &[u8] = rng.pick(METHODS);
    let target: &[u8] = rng.pick(&[&b"/"[..], b"/upload", b"/a?b=c", b"http://localhost/x"]);
    let mut lines: Vec<Vec<u8>> = (0..rng.below(4)).map(|_| rng.pick(&BENIGN[1..]).to_vec()).collect();
    // Host in most requests: nginx refuses requests without one (M3 scope), which would hide
    // its framing behaviour.
    if rng.chance(90) {
        lines.insert(rng.below(lines.len() + 1), BENIGN[0].to_vec());
    }
    let ows = |rng: &mut Rng| rng.pick(OWS).to_vec();
    let kind = rng.below(10);
    let mut body = Vec::new();
    let what;
    if kind < 2 {
        what = "nobody";
    } else if kind < 5 {
        what = "length";
        body = content(rng, 40);
        let mut l = rng.pick(CL_NAMES).to_vec();
        l.push(b':');
        l.extend(ows(rng));
        l.extend(body.len().to_string().into_bytes());
        l.extend(ows(rng));
        lines.insert(rng.below(lines.len() + 1), l);
    } else {
        what = "chunked";
        let mut l = rng.pick(TE_NAMES).to_vec();
        l.push(b':');
        l.extend(ows(rng));
        l.extend_from_slice(rng.pick(CHUNKED));
        l.extend(ows(rng));
        lines.insert(rng.below(lines.len() + 1), l);
        for _ in 0..rng.below(5) {
            let c = content(rng, 20);
            if c.is_empty() {
                continue;
            }
            body.extend(hex(rng, c.len()));
            body.extend_from_slice(b"\r\n");
            body.extend(c);
            body.extend_from_slice(b"\r\n");
        }
        body.extend_from_slice(b"0\r\n");
        for _ in 0..if rng.chance(30) { 1 + rng.below(3) } else { 0 } {
            body.extend_from_slice(rng.pick(&[&b"X-Sum: abc"[..], b"X-T:v", b"Expires: 0", b"X-Ows:\t1 \t"]));
            body.extend_from_slice(b"\r\n");
        }
        body.extend_from_slice(b"\r\n");
    }
    let mut out = method.to_vec();
    out.push(b' ');
    out.extend_from_slice(target);
    out.extend_from_slice(b" HTTP/1.1\r\n");
    for l in lines {
        out.extend(l);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"\r\n");
    out.extend(body);
    match rng.below(5) {
        0 => out.extend_from_slice(b"GET /next HTTP/1.1\r\nHost: localhost\r\n\r\n"),
        1 => out.extend_from_slice(b"POST /next HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\nabc"),
        2 => out.extend(content(rng, 10)),
        _ => {}
    }
    (out, what)
}

/// End (index of the CR) of the line containing `s`.
fn eol(b: &[u8], s: usize) -> Option<usize> {
    positions(&b[s..], b"\r\n").first().map(|e| s + e)
}

/// Positions of every `needle` in the body part (after the first CRLF CRLF).
fn body_positions(b: &[u8], needle: &[u8]) -> Vec<usize> {
    let start = head_len(b);
    positions(&b[start..], needle).into_iter().map(|p| p + start).collect()
}

/// Start of each chunk-size line of a (well-formed prefix of a) chunked body, best effort:
/// the body start and every position after "\r\n" that is followed by a hex digit.
fn size_positions(b: &[u8]) -> Vec<usize> {
    let start = head_len(b);
    let mut v = vec![start];
    v.extend(body_positions(b, b"\r\n").into_iter().map(|p| p + 2).filter(|&p| p < b.len() && b[p].is_ascii_hexdigit()));
    v.retain(|&p| p < b.len());
    v
}

/// Framing-header mutations (corpus A01-A08, D-039) and body mutations (A11, A13, A14, A18).
pub const REQUEST_MUTATIONS: &[Mutation] = &[
    ("add-cl", |rng, b| {
        let Some(at) = eol(b, 0).map(|e| e + 2) else { return false };
        let line = format!("Content-Length: {}\r\n", rng.below(30));
        splice(b, at, 0, line.as_bytes());
        true
    }),
    ("add-te", |rng, b| {
        let Some(at) = eol(b, 0).map(|e| e + 2) else { return false };
        let mut line = b"Transfer-Encoding: ".to_vec();
        line.extend_from_slice(if rng.chance(60) { rng.pick(CHUNKED) } else { rng.pick(TE_BAD) });
        line.extend_from_slice(b"\r\n");
        splice(b, at, 0, &line);
        true
    }),
    ("bad-cl-value", |rng, b| {
        let hl = head_len(b);
        let p = positions(&b[..hl], b"ength:");
        !p.is_empty() && {
            let s = p[0] + 6;
            let Some(e) = eol(b, s) else { return false };
            let mut v = b" ".to_vec();
            v.extend_from_slice(rng.pick(CL_BAD));
            splice(b, s, e - s, &v);
            true
        }
    }),
    ("cl-off-by-one", |rng, b| {
        let hl = head_len(b);
        let p = positions(&b[..hl], b"ength:");
        !p.is_empty() && {
            let s = p[0] + 6;
            let Some(e) = eol(b, s) else { return false };
            let v: Option<i64> = std::str::from_utf8(crate::trim_ows(&b[s..e])).ok().and_then(|t| t.parse().ok());
            v.is_some() && {
                let n = (v.unwrap() + if rng.chance(50) { 1 } else { -1 }).max(0);
                splice(b, s, e - s, format!(" {}", n).as_bytes());
                true
            }
        }
    }),
    ("bad-te-value", |rng, b| {
        let hl = head_len(b);
        let p = positions(&b[..hl], b"ncoding:");
        !p.is_empty() && {
            let s = p[0] + 8;
            let Some(e) = eol(b, s) else { return false };
            let mut v = b" ".to_vec();
            v.extend_from_slice(rng.pick(TE_BAD));
            splice(b, s, e - s, &v);
            true
        }
    }),
    ("lookalike-name", |rng, b| {
        let hl = head_len(b);
        let p: Vec<usize> = positions(&b[..hl], b"-")
            .into_iter()
            .filter(|&i| {
                let ls = b[..i].iter().rposition(|&c| c == b'\n').map_or(0, |x| x + 1);
                let name = &b[ls..];
                name.len() > 14 && (name[..14].eq_ignore_ascii_case(b"content-length") || name.len() > 17 && name[..17].eq_ignore_ascii_case(b"transfer-encoding"))
            })
            .collect();
        !p.is_empty() && {
            b[p[rng.below(p.len())]] = b'_';
            true
        }
    }),
    ("drop-framing-line", |rng, b| {
        let hl = head_len(b);
        let p: Vec<usize> = positions(&b[..hl], b"\r\n").into_iter().filter(|&i| {
            let rest = &b[i + 2..];
            rest.len() > 8 && (rest[..8].eq_ignore_ascii_case(b"content-") || rest[..8].eq_ignore_ascii_case(b"transfer"))
        }).collect();
        !p.is_empty() && {
            let s = p[rng.below(p.len())] + 2;
            let Some(e) = eol(b, s).map(|e| e + 2) else { return false };
            splice(b, s, e - s, b"");
            true
        }
    }),
    ("body-lf-for-crlf", |rng, b| {
        let p = body_positions(b, b"\r\n");
        !p.is_empty() && {
            let at = p[rng.below(p.len())];
            let r: &[u8] = rng.pick(&[&b"\n"[..], b"\r", b"\r\r\n", b"\n\r", b""]);
            splice(b, at, 2, r);
            true
        }
    }),
    ("chunk-ext", |rng, b| {
        let p = size_positions(b);
        let p: Vec<usize> = p.into_iter().filter_map(|s| b[s..].iter().position(|c| !c.is_ascii_hexdigit()).map(|k| s + k)).collect();
        !p.is_empty() && {
            let ext: &[u8] = rng.pick(&[&b";x=1"[..], b";", b" ;x", b";a=\"b\r\nc\"", b";\n", b";a=\x00"]);
            splice(b, p[rng.below(p.len())], 0, ext);
            true
        }
    }),
    ("chunk-size-games", |rng, b| {
        let p = size_positions(b);
        !p.is_empty() && {
            let at = p[rng.below(p.len())];
            let ins: &[u8] = rng.pick(&[&b"0"[..], b"00", b" ", b"\t", b"+", b"-", b"0x", b"fffffffffffffffff", b"10000000000000000", b"1", b"F"]);
            splice(b, at, 0, ins);
            true
        }
    }),
    ("chunk-size-trailing-ws", |rng, b| {
        let p = size_positions(b);
        let p: Vec<usize> = p.into_iter().filter_map(|s| b[s..].iter().position(|c| !c.is_ascii_hexdigit()).map(|k| s + k)).collect();
        !p.is_empty() && {
            let ws: &[u8] = rng.pick(&[&b" "[..], b"\t", b"g"]);
            splice(b, p[rng.below(p.len())], 0, ws);
            true
        }
    }),
    ("trailer-line", |rng, b| {
        let p = body_positions(b, b"\r\n0\r\n");
        let start = head_len(b);
        let mut cand: Vec<usize> = p.into_iter().map(|x| x + 5).collect();
        if b[start..].starts_with(b"0\r\n") {
            cand.push(start + 3);
        }
        !cand.is_empty() && {
            let at = cand[rng.below(cand.len())];
            let mut line = rng.pick(TRAILER_LINES).to_vec();
            if rng.chance(20) {
                line.extend(std::iter::repeat_n(b'v', rng.below(40)));
            }
            line.extend_from_slice(b"\r\n");
            for _ in 0..if rng.chance(20) { rng.below(4) } else { 1 } {
                splice(b, at, 0, &line);
            }
            true
        }
    }),
    ("drop-final-crlf", |_, b| {
        let p = body_positions(b, b"\r\n\r\n");
        !p.is_empty() && {
            let at = *p.last().unwrap();
            splice(b, at + 2, 2, b"");
            true
        }
    }),
    ("truncate-body", |rng, b| {
        let hl = head_len(b);
        b.len() > hl && {
            b.truncate(hl + rng.below(b.len() - hl));
            true
        }
    }),
    ("body-byte", |rng, b| {
        let hl = head_len(b);
        b.len() > hl && {
            let at = hl + rng.below(b.len() - hl);
            if rng.chance(50) {
                b[at] = rng.next_u64() as u8;
            } else {
                b.remove(at);
            }
            true
        }
    }),
];

/// The input for `seed` in a request bulk run: (bytes, description). About one in five is
/// left valid; most get 1-3 framing/body mutations; some get a head mutation as well.
pub fn bulk_request(seed: u64) -> (Vec<u8>, String) {
    let mut rng = Rng::new(seed ^ 0x6a09_e667_f3bc_c909);
    let (mut bytes, what) = valid_request(&mut rng);
    if rng.chance(20) {
        return (bytes, format!("valid-{}", what));
    }
    let mut applied = vec![what];
    let want = 1 + rng.below(3);
    let mut attempts = 0;
    while applied.len() <= want && attempts < 20 {
        attempts += 1;
        let (name, f) = if rng.chance(12) { MUTATIONS[rng.below(MUTATIONS.len())] } else { REQUEST_MUTATIONS[rng.below(REQUEST_MUTATIONS.len())] };
        if f(&mut rng, &mut bytes) {
            applied.push(name);
        }
    }
    (bytes, applied.join("+"))
}
