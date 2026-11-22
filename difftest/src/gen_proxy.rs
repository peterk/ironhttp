//! Generator of M3 client streams: 1-4 pipelined requests built from the proxy features
//! (origin- / absolute-form targets with matching, case-differing, mismatching, port and
//! userinfo authorities; Host games; Connection lists with nominations, `close`, empty and
//! non-token elements; hop-by-hop fields; `_` look-alikes; Expect; Max-Forwards; Upgrade;
//! CONNECT / TRACE / OPTIONS *; bodies with CL or chunked, trailers, request-shaped content;
//! GET / HEAD / DELETE with bodies) plus obfuscations (name case, OWS, the M1/M2 mutations of
//! `gen.rs` on one request, truncation, trailing junk). Deterministic per seed.

use crate::gen::{Rng, MUTATIONS, REQUEST_MUTATIONS};

const METHODS: &[(&str, usize)] = &[
    ("GET", 24),
    ("POST", 26),
    ("PUT", 8),
    ("HEAD", 5),
    ("DELETE", 5),
    ("OPTIONS", 6),
    ("PATCH", 4),
    ("get", 3),
    ("Delete", 2),
    ("head", 1),
    ("CONNECT", 2),
    ("TRACE", 2),
    ("connect", 1),
    ("M-SEARCH", 1),
];

const HOSTS: &[&str] = &["localhost", "example.com", "a.b-c.d", "10.0.0.1", "ex.com:8080", "h:1"];
const BAD_HOSTS: &[&str] = &["u@x", "[::1]", "a_b", "", "a:", "x,y", "a:b:c", "%41", "a/b", "a b"];

const EXTRA: &[&str] = &[
    "User-Agent: t/1",
    "Accept: */*",
    "X-Foo: 1",
    "x-bar: 2",
    "Keep-Alive: timeout=5",
    "Proxy-Connection: keep-alive",
    "TE: trailers",
    "Upgrade: websocket",
    "Proxy-Authorization: Basic eA==",
    "Proxy-Authenticate: Basic",
    "Trailer: X-Sum",
    "Via: 1.0 other",
    "X-Forwarded-For: 1.2.3.4",
    "Max-Forwards: 3",
    "Cookie: a=b; c=d",
    "Forwarded: for=x",
    "X_Foo: underscore-but-not-special",
];

const RARE: &[&str] = &[
    "Expect: 100-continue",
    "expect: x",
    "Keep_Alive: 1",
    "Proxy_Authorization: Basic eA==",
    "Max_Forwards: 0",
    "Proxy_Connection: close",
    "Upgrade_: x",
    "X-Transfer_Encoding: harmless",
    "Via_: x",
    "TE_: x",
    "Host_: x",
    "Trailer_: x",
    "Content_Length: 5",
    "Transfer_Encoding: chunked",
];

const CONN_OPTS: &[&str] = &["close", "keep-alive", "X-Foo", "TE", "Upgrade", "Keep-Alive", "x-bar", "", "Close", "CLOSE", "foo"];
const CONN_RARE: &[&str] = &["Transfer-Encoding", "content_length", "Host", "Via", "a b", "\"q\"", "x/y", "Content-Length", "via", "transfer_encoding", "HOST"];

const CONTENTS: &[&[u8]] = &[
    b"hello",
    b"GET /admin HTTP/1.1\r\nHost: localhost\r\n\r\n",
    b"0\r\n\r\n",
    b"5\r\nhello\r\n0\r\n\r\n",
    b"\r\n\r\n",
    b"POST / HTTP/1.1\r\nContent-Length: 3\r\n\r\nabc",
    b"x",
    b"",
];

fn pick_weighted(rng: &mut Rng, items: &[(&'static str, usize)]) -> &'static str {
    let total: usize = items.iter().map(|x| x.1).sum();
    let mut r = rng.below(total);
    for (s, w) in items {
        if r < *w {
            return s;
        }
        r -= w;
    }
    items[0].0
}

fn case_games(rng: &mut Rng, s: &str) -> String {
    match rng.below(6) {
        0 => s.to_ascii_lowercase(),
        1 => s.to_ascii_uppercase(),
        2 => s.chars().map(|c| if rng.chance(50) { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() }).collect(),
        _ => s.to_string(),
    }
}

/// "Name: value" with name-case and OWS games.
fn field(rng: &mut Rng, line: &str) -> Vec<u8> {
    let (n, v) = line.split_once(':').unwrap_or((line, ""));
    let v = v.trim_start();
    let n = if rng.chance(25) { case_games(rng, n) } else { n.to_string() };
    let ows = |rng: &mut Rng| -> &'static str {
        match rng.below(8) {
            0 => "",
            1 => "  ",
            2 => "\t",
            3 => " \t",
            _ => " ",
        }
    };
    let pre = ows(rng);
    let post = if rng.chance(15) { ows(rng) } else { "" };
    format!("{}:{}{}{}", n, pre, v, post).into_bytes()
}

fn chunked_body(rng: &mut Rng, content: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut rest = content;
    while !rest.is_empty() {
        let take = 1 + rng.below(rest.len());
        let size = if rng.chance(20) { format!("{:X}", take) } else { format!("{:x}", take) };
        out.extend_from_slice(size.as_bytes());
        out.extend_from_slice(b"\r\n");
        out.extend_from_slice(&rest[..take]);
        out.extend_from_slice(b"\r\n");
        rest = &rest[take..];
    }
    out.extend_from_slice(b"0\r\n");
    for i in 0..rng.below(3) {
        let t = [&b"X-Sum: 1"[..], b"Content-Length: 99", b"Host: evil", b"Transfer-Encoding: chunked", b"x: y"];
        out.extend_from_slice(t[(i + rng.below(5)) % 5]);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"\r\n");
    out
}

/// One request; `last`: may carry `close` more often.
fn request(rng: &mut Rng, last: bool, what: &mut Vec<String>) -> Vec<u8> {
    // About half of the requests use only features the proxy accepts, so that streams of
    // several forwarded requests (and their bodies) are common.
    let clean = rng.chance(55);
    let method = if clean { ["GET", "POST", "PUT", "PATCH", "OPTIONS", "post", "X-CUSTOM"][rng.below(7)] } else { pick_weighted(rng, METHODS) };
    let host = if !clean && rng.chance(8) { BAD_HOSTS[rng.below(BAD_HOSTS.len())].to_string() } else { HOSTS[rng.below(HOSTS.len())].to_string() };
    let target = match if clean { [0, 5, 14, 15, 18, 19][rng.below(6)] } else { rng.below(20) } {
        0..=10 => ["/", "/p?q=1", "/a/b%20c", "/x?y=/z?", "//x", "/~u/!$&'()*+,;=:@"][rng.below(6)].to_string(),
        11 => ["/%zz", "/#frag", "/a b", "/\"", "/%4"][rng.below(5)].to_string(),
        12 => "*".into(),
        13 => host.clone(), // authority-form
        14 => format!("http://{}", host),
        15 => format!("http://{}?q", case_games(rng, &host)),
        16 => {
            what.push("abs-mismatch".into());
            [format!("http://other{}/", host), format!("http://{}:81/", host), format!("http://u@{}/", host), format!("http://{}.x/", host)][rng.below(4)].clone()
        }
        17 => format!("{}://{}/x", ["HTTP", "https", "ftp", "Http"][rng.below(4)], host),
        _ => format!("http://{}/abs/{}", case_games(rng, &host), rng.below(100)),
    };
    let mut fields: Vec<Vec<u8>> = Vec::new();
    match if clean { 10 } else { rng.below(50) } {
        0 | 1 => {}
        2 | 3 => {
            fields.push(field(rng, &format!("Host: {}", host)));
            let h2 = format!("Host: {}", HOSTS[rng.below(HOSTS.len())]);
            fields.push(field(rng, &h2));
        }
        _ => fields.push(field(rng, &format!("Host: {}", host))),
    }
    for _ in 0..rng.below(5) {
        let l = EXTRA[rng.below(EXTRA.len())];
        fields.push(field(rng, l));
    }
    if !clean && rng.chance(12) {
        let l = RARE[rng.below(RARE.len())];
        what.push(format!("rare[{}]", l));
        fields.push(field(rng, l));
    }
    if rng.chance(40) || (last && rng.chance(30)) {
        let mut opts = Vec::new();
        for _ in 0..1 + rng.below(3) {
            opts.push(if !clean && rng.chance(8) { CONN_RARE[rng.below(CONN_RARE.len())] } else { CONN_OPTS[rng.below(CONN_OPTS.len())] });
        }
        if last && rng.chance(40) {
            opts.push("close");
        }
        let sep = [", ", ",", " , ", ",,"][rng.below(4)];
        let v = opts.join(sep);
        let line = format!("Connection: {}", v);
        what.push(format!("conn[{}]", v));
        let f = field(rng, &line);
        fields.insert(rng.below(fields.len() + 1), f);
        if rng.chance(20) {
            fields.push(field(rng, "Connection: x-bar"));
        }
    }
    // body
    let content: Vec<u8> = if rng.chance(30) {
        CONTENTS[rng.below(CONTENTS.len())].to_vec()
    } else {
        (0..rng.below(40)).map(|i| b"abcdefghijklmnopqrstuvwxyz0123456789\r\n"[(i * 7 + rng.below(3)) % 38]).collect()
    };
    let body_kind = if clean && method.eq_ignore_ascii_case("get") { [0, 1, 4][rng.below(3)] } else { rng.below(10) };
    let body: Vec<u8> = match body_kind {
        0..=3 => Vec::new(),
        4..=6 => {
            let l = if rng.chance(15) || (clean && method.eq_ignore_ascii_case("get")) { 0 } else { content.len() };
            let f = field(rng, &format!("Content-Length: {}", l));
            fields.insert(rng.below(fields.len() + 1), f);
            content[..l].to_vec()
        }
        _ => {
            let f = field(rng, "Transfer-Encoding: chunked");
            fields.insert(rng.below(fields.len() + 1), f);
            chunked_body(rng, &content)
        }
    };
    let mut r = format!("{} {} HTTP/1.1\r\n", method, target).into_bytes();
    for f in &fields {
        r.extend_from_slice(f);
        r.extend_from_slice(b"\r\n");
    }
    r.extend_from_slice(b"\r\n");
    r.extend(body);
    what.push(method.to_string());
    r
}

/// The stream for `seed`: (bytes, description).
pub fn bulk_proxy_stream(seed: u64) -> (Vec<u8>, String) {
    let mut rng = Rng::new(seed ^ 0xbb67_ae85_84ca_a73b);
    let n = 1 + rng.below(4);
    let mut what = vec![format!("{}req", n)];
    let mut out = Vec::new();
    for i in 0..n {
        let mut r = request(&mut rng, i + 1 == n, &mut what);
        if rng.chance(12) {
            let (name, f) = if rng.chance(30) { MUTATIONS[rng.below(MUTATIONS.len())] } else { REQUEST_MUTATIONS[rng.below(REQUEST_MUTATIONS.len())] };
            if f(&mut rng, &mut r) {
                what.push(format!("mut[{}]", name));
            }
        }
        out.extend(r);
    }
    if rng.chance(8) && out.len() > 1 {
        out.truncate(1 + rng.below(out.len() - 1));
        what.push("truncated".into());
    }
    if rng.chance(5) {
        out.extend_from_slice([&b"GET"[..], b"\r\n", b"0\r\n\r\n", b"\x00\xff"][rng.below(4)]);
        what.push("junk".into());
    }
    (out, what.join("+"))
}
