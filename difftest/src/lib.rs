//! Differential test harness for the ironhttp request-head parser.
//!
//! UNVERIFIED TEST CODE. Nothing in this crate is part of the verified core or of its TCB,
//! and nothing here may ever become a dependency of `core/`.
//!
//! The harness feeds the same bytes to several HTTP/1 request parsers and reduces what each
//! of them did to a common [`Verdict`]:
//!
//! * [`ironhttp::Ironhttp`]      - the parser under test (`ironhttp_core`, verified with Verus)
//! * [`model::StrictModel`]      - a small hand-written model of the M1 strictness policy
//! * [`httparse_ref::Httparse`]  - the `httparse` crate
//! * [`hyper_ref::HyperRef`]     - hyper's HTTP/1 server connection on an in-memory stream
//! * [`nginx_ref::Nginx`]        - a locally started nginx (optional, needs a running instance)
//!
//! See docs/TESTING.md for how to run it and for the triage policy.

pub mod conn;
pub mod connrun;
pub mod corpus;
pub mod gen;
pub mod gen_proxy;
pub mod httparse_ref;
pub mod hyper_ref;
pub mod invariants;
pub mod req_invariants;
pub mod reqdiff;
pub mod ironhttp;
pub mod model;
pub mod nginx_conn;
pub mod nginx_ref;
pub mod proxy;
pub mod proxy_invariants;
pub mod proxy_model;
pub mod proxyrun;
pub mod request;
pub mod resp_gen;
pub mod resp_model;
pub mod resp_ref;
pub mod triage;

/// What a parser made of a byte buffer that is supposed to start with a request head.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// A complete head was accepted. Bytes are reported as the parser saw them:
    /// `headers` in wire order, values with surrounding optional whitespace removed.
    Accept {
        method: Vec<u8>,
        target: Vec<u8>,
        headers: Vec<(Vec<u8>, Vec<u8>)>,
    },
    /// The parser refuses the input (it would answer 4xx/5xx or drop the connection).
    Reject,
    /// The parser wants more bytes: no complete head yet and no error so far.
    Incomplete,
    /// Sentinel: the
    /// reference is not reachable. Never produced by a working adapter.
    Unavailable,
}

impl Verdict {
    /// Three-letter kind used in tables.
    pub fn kind(&self) -> &'static str {
        match self {
            Verdict::Accept { .. } => "ACC",
            Verdict::Reject => "REJ",
            Verdict::Incomplete => "INC",
            Verdict::Unavailable => "n/a",
        }
    }

    pub fn is_accept(&self) -> bool {
        matches!(self, Verdict::Accept { .. })
    }
}

/// How much of an accepted head an adapter can report faithfully.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fidelity {
    /// Method, target and all header fields.
    Full,
    /// Only method and target (nginx: observed through response headers).
    MethodTarget,
}

/// A verdict plus a free-form note (what else the reference did: status codes, how many
/// requests it found in the buffer, the error it raised ...). Notes are for humans only.
#[derive(Clone, Debug)]
pub struct Observation {
    pub verdict: Verdict,
    pub note: String,
}

/// The common interface of the parser under test and of every reference implementation.
pub trait HeadParser {
    /// Short column name.
    fn name(&self) -> &'static str;

    /// Parse the request head at the start of `buf` (which may contain further bytes: a body,
    /// pipelined requests, garbage).
    fn parse(&self, buf: &[u8]) -> Verdict;

    /// Like [`HeadParser::parse`], with a human-readable note. Adapters that can observe more
    /// than the head (nginx, hyper) override this.
    fn observe(&self, buf: &[u8]) -> Observation {
        Observation { verdict: self.parse(buf), note: String::new() }
    }

    fn fidelity(&self) -> Fidelity {
        Fidelity::Full
    }
}

/// Result of comparing two verdicts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cmp {
    /// Same kind and, for two accepts, the same head (up to the weaker fidelity).
    Agree,
    /// Different kinds (accept / reject / incomplete).
    KindDiffers,
    /// Both accepted but saw different heads. The string says what differs.
    /// Between ironhttp and a reference this is the most dangerous class of disagreement.
    HeadDiffers(String),
    /// At least one side is [`Verdict::Unavailable`].
    Skipped,
}

/// Field names are case-insensitive and some references (hyper) only report them in lower
/// case, so names are lower-cased before comparing. Relative order is compared per field
/// name only (hyper groups repeated fields), which is the order that carries meaning
/// (RFC 9110 5.3).
pub fn canonical_headers(headers: &[(Vec<u8>, Vec<u8>)]) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut v: Vec<(Vec<u8>, Vec<u8>)> =
        headers.iter().map(|(n, val)| (n.to_ascii_lowercase(), val.clone())).collect();
    v.sort_by(|a, b| a.0.cmp(&b.0)); // stable: keeps wire order among equal names
    v
}

pub fn compare(a: &Verdict, b: &Verdict, fidelity: Fidelity) -> Cmp {
    match (a, b) {
        (Verdict::Unavailable, _) | (_, Verdict::Unavailable) => Cmp::Skipped,
        (
            Verdict::Accept { method: m1, target: t1, headers: h1 },
            Verdict::Accept { method: m2, target: t2, headers: h2 },
        ) => {
            if m1 != m2 {
                return Cmp::HeadDiffers(format!("method {} vs {}", esc(m1), esc(m2)));
            }
            if t1 != t2 {
                return Cmp::HeadDiffers(format!("target {} vs {}", esc(t1), esc(t2)));
            }
            if fidelity == Fidelity::Full {
                let (c1, c2) = (canonical_headers(h1), canonical_headers(h2));
                if c1 != c2 {
                    let what = if c1.len() != c2.len() {
                        format!("{} vs {} header fields", c1.len(), c2.len())
                    } else {
                        let (x, y) = c1.iter().zip(c2.iter()).find(|(x, y)| x != y).unwrap();
                        format!(
                            "field {}: {} vs {}: {}",
                            esc(&x.0),
                            esc(&x.1),
                            esc(&y.0),
                            esc(&y.1)
                        )
                    };
                    return Cmp::HeadDiffers(what);
                }
            }
            Cmp::Agree
        }
        _ if a.kind() == b.kind() => Cmp::Agree,
        _ => Cmp::KindDiffers,
    }
}

/// Printable rendering of raw bytes (`\r`, `\n`, `\t`, `\xNN`), truncated for tables.
pub fn esc(bytes: &[u8]) -> String {
    esc_max(bytes, 60)
}

pub fn esc_max(bytes: &[u8], max: usize) -> String {
    let mut s = String::from("\"");
    for (i, &b) in bytes.iter().enumerate() {
        if i >= max {
            s.push_str(&format!("...({} bytes)", bytes.len()));
            break;
        }
        match b {
            b'\r' => s.push_str("\\r"),
            b'\n' => s.push_str("\\n"),
            b'\t' => s.push_str("\\t"),
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            0x20..=0x7e => s.push(b as char),
            _ => s.push_str(&format!("\\x{:02x}", b)),
        }
    }
    s.push('"');
    s
}

/// Status codes of all HTTP/1.x responses found in `bytes` (a status line at the very start
/// or after a line feed). Good enough for the tiny, fixed responses our references send.
pub fn response_statuses(bytes: &[u8]) -> Vec<u16> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 12 <= bytes.len() {
        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if at_line_start
            && (bytes[i..].starts_with(b"HTTP/1.1 ") || bytes[i..].starts_with(b"HTTP/1.0 "))
            && bytes[i + 9..i + 12].iter().all(u8::is_ascii_digit)
        {
            let code = bytes[i + 9..i + 12].iter().fold(0u16, |a, d| a * 10 + (d - b'0') as u16);
            out.push(code);
            i += 12;
        } else {
            i += 1;
        }
    }
    out
}

/// Remove optional whitespace (SP / HTAB) from both ends.
pub fn trim_ows(mut v: &[u8]) -> &[u8] {
    while let [b' ' | b'\t', rest @ ..] = v {
        v = rest;
    }
    while let [rest @ .., b' ' | b'\t'] = v {
        v = rest;
    }
    v
}

/// The offline references, in table order. nginx is separate because it needs a server.
pub fn offline_references() -> Vec<Box<dyn HeadParser>> {
    vec![Box::new(httparse_ref::Httparse::default()), Box::new(hyper_ref::HyperRef::new())]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn acc(m: &str, t: &str, h: &[(&str, &str)]) -> Verdict {
        Verdict::Accept {
            method: m.into(),
            target: t.into(),
            headers: h.iter().map(|(a, b)| (a.as_bytes().to_vec(), b.as_bytes().to_vec())).collect(),
        }
    }

    #[test]
    fn compare_is_case_insensitive_on_names_only() {
        let a = acc("GET", "/", &[("Host", "x"), ("A", "1"), ("a", "2")]);
        let b = acc("GET", "/", &[("a", "1"), ("a", "2"), ("host", "x")]);
        assert_eq!(compare(&a, &b, Fidelity::Full), Cmp::Agree);
        let c = acc("GET", "/", &[("a", "2"), ("a", "1"), ("host", "x")]);
        assert!(matches!(compare(&a, &c, Fidelity::Full), Cmp::HeadDiffers(_)));
        let d = acc("GET", "/", &[("Host", "X"), ("A", "1"), ("a", "2")]);
        assert!(matches!(compare(&a, &d, Fidelity::Full), Cmp::HeadDiffers(_)));
        assert_eq!(compare(&a, &d, Fidelity::MethodTarget), Cmp::Agree);
        let e = acc("get", "/", &[]);
        assert!(matches!(compare(&a, &e, Fidelity::MethodTarget), Cmp::HeadDiffers(_)));
    }

    #[test]
    fn compare_kinds() {
        let a = acc("GET", "/", &[]);
        assert_eq!(compare(&a, &Verdict::Reject, Fidelity::Full), Cmp::KindDiffers);
        assert_eq!(compare(&Verdict::Incomplete, &Verdict::Reject, Fidelity::Full), Cmp::KindDiffers);
        assert_eq!(compare(&Verdict::Reject, &Verdict::Reject, Fidelity::Full), Cmp::Agree);
        assert_eq!(compare(&a, &Verdict::Unavailable, Fidelity::Full), Cmp::Skipped);
    }

    #[test]
    fn statuses() {
        let raw = b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nok\nHTTP/1.1 400 Bad Request\r\n\r\n";
        assert_eq!(response_statuses(raw), vec![200, 400]);
        assert_eq!(response_statuses(b"<html>HTTP/1.1 200</html>"), Vec::<u16>::new());
    }

    #[test]
    fn trim() {
        assert_eq!(trim_ows(b" \t a b\t "), b"a b");
        assert_eq!(trim_ows(b" \t "), b"");
        assert_eq!(trim_ows(b"\xa0x"), b"\xa0x");
    }
}
