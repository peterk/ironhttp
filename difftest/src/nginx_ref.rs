//! Reference adapter: a locally started nginx (see difftest/nginx/nginx.conf.in and
//! scripts/difftest.sh, which starts and stops the instance).
//!
//! The raw bytes are sent over TCP, the write side is closed and everything nginx answers is
//! read until it closes the connection. The verdict is about the *first* response:
//!
//! * 2xx                               -> `Accept` (method and target as echoed by nginx in the
//!                                        `X-Seen-Method` / `X-Seen-Uri` response headers;
//!                                        header fields are not observable: `Fidelity::MethodTarget`)
//! * any other status                  -> `Reject`
//! * connection closed, no response    -> `Incomplete`
//!
//! The note lists the status of *every* response on the connection: two statuses for one
//! sample mean nginx found two requests in the bytes, which shows how nginx framed the input.
//!
//! Faithfulness notes: like hyper, nginx validates framing headers together with the head, so
//! `Reject` may be about Content-Length / Transfer-Encoding / Host; some methods get 405;
//! `$request_uri` is nginx's view of the target (for absolute-form: without scheme and host).

use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::time::Duration;

use crate::{response_statuses, Fidelity, HeadParser, Observation, Verdict};

/// Environment variable with the address of the test nginx, e.g. `127.0.0.1:18080`.
pub const ADDR_ENV: &str = "IRONHTTP_NGINX_ADDR";

/// Environment variable with the address of the M2 front of the test nginx (proxies to an echo
/// back-end that reports the body length nginx framed), e.g. `127.0.0.1:18081`.
pub const BODY_ADDR_ENV: &str = "IRONHTTP_NGINX_BODY_ADDR";

pub struct Nginx {
    addr: SocketAddr,
    timeout: Duration,
}

impl Nginx {
    pub fn new(addr: SocketAddr) -> Self {
        Nginx { addr, timeout: Duration::from_secs(2) }
    }

    /// `Some` if [`ADDR_ENV`] is set (panics if it is set but not a socket address).
    pub fn from_env() -> Option<Self> {
        Self::from_var(ADDR_ENV)
    }

    /// The M2 front ([`BODY_ADDR_ENV`]).
    pub fn body_from_env() -> Option<Self> {
        Self::from_var(BODY_ADDR_ENV)
    }

    fn from_var(var: &str) -> Option<Self> {
        let v = std::env::var(var).ok()?;
        if v.is_empty() {
            return None;
        }
        Some(Self::new(v.parse().unwrap_or_else(|e| panic!("{}={:?}: {}", var, v, e))))
    }

    fn exchange(&self, buf: &[u8]) -> std::io::Result<Vec<u8>> {
        let mut s = TcpStream::connect_timeout(&self.addr, self.timeout)?;
        s.set_read_timeout(Some(self.timeout))?;
        s.set_write_timeout(Some(self.timeout))?;
        // nginx may answer 400 and close while we are still writing: ignore write errors and
        // read whatever it sent.
        let _ = s.write_all(buf);
        let _ = s.shutdown(Shutdown::Write);
        let mut out = Vec::new();
        let mut chunk = [0u8; 16 * 1024];
        loop {
            match s.read(&mut chunk) {
                Ok(0) => break,
                Ok(n) => out.extend_from_slice(&chunk[..n]),
                // Reset after an early error response, or read timeout: keep what we have.
                Err(_) => break,
            }
        }
        Ok(out)
    }
}

fn response_header<'a>(response: &'a [u8], name: &[u8]) -> Option<&'a [u8]> {
    // First occurrence anywhere: the echo headers are in the first non-1xx response, which
    // may be preceded by `100 Continue`; our response bodies never contain such lines.
    response.split(|&b| b == b'\n').find_map(|line| {
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        if line.len() > name.len() + 1
            && line[..name.len()].eq_ignore_ascii_case(name)
            && line[name.len()] == b':'
        {
            Some(crate::trim_ows(&line[name.len() + 1..]))
        } else {
            None
        }
    })
}

impl HeadParser for Nginx {
    fn name(&self) -> &'static str {
        "nginx"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        self.observe(buf).verdict
    }

    fn observe(&self, buf: &[u8]) -> Observation {
        let out = match self.exchange(buf) {
            Ok(out) => out,
            Err(e) => return Observation { verdict: Verdict::Unavailable, note: format!("connect: {}", e) },
        };
        let statuses = response_statuses(&out);
        let note = statuses.iter().map(u16::to_string).collect::<Vec<_>>().join(",");
        // Interim 1xx responses (100 Continue) are not the answer to the request.
        let verdict = match statuses.iter().find(|c| **c >= 200) {
            Some(code) if (200..300).contains(code) => Verdict::Accept {
                method: response_header(&out, b"X-Seen-Method").unwrap_or(b"").to_vec(),
                target: response_header(&out, b"X-Seen-Uri").unwrap_or(b"").to_vec(),
                headers: Vec::new(),
            },
            Some(_) => Verdict::Reject,
            None if out.is_empty() => Verdict::Incomplete,
            // Bytes but no status line: nginx answered an HTTP/0.9 "simple request".
            None => {
                return Observation {
                    verdict: Verdict::Accept { method: Vec::new(), target: Vec::new(), headers: Vec::new() },
                    note: "HTTP/0.9 response (no status line)".into(),
                }
            }
        };
        Observation { verdict, note }
    }

    fn fidelity(&self) -> Fidelity {
        Fidelity::MethodTarget
    }
}

/// Each HTTP/1.x response in `bytes`: status and header fields (best effort; our responses
/// are small and fixed).
fn responses(bytes: &[u8]) -> Vec<(u16, Vec<(Vec<u8>, Vec<u8>)>)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 12 <= bytes.len() {
        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if at_line_start && bytes[i..].starts_with(b"HTTP/1.") && bytes[i + 9..i + 12].iter().all(u8::is_ascii_digit) {
            let code = bytes[i + 9..i + 12].iter().fold(0u16, |a, d| a * 10 + (d - b'0') as u16);
            let end = bytes[i..].windows(4).position(|w| w == b"\r\n\r\n").map_or(bytes.len(), |p| i + p);
            let headers = bytes[i..end]
                .split(|&b| b == b'\n')
                .skip(1)
                .filter_map(|l| {
                    let l = l.strip_suffix(b"\r").unwrap_or(l);
                    let c = l.iter().position(|&b| b == b':')?;
                    Some((l[..c].to_ascii_lowercase(), crate::trim_ows(&l[c + 1..]).to_vec()))
                })
                .collect();
            out.push((code, headers));
            i = end;
        } else {
            i += 1;
        }
    }
    out
}

impl Nginx {
    /// Whole-request view (M2), for an instance configured like the `@BODY_PORT@` server of
    /// difftest/nginx/nginx.conf.in: first final response 2xx -> Accept with the body length
    /// the echo back-end received; other status -> Reject; no response -> Incomplete.
    /// `requests` counts the 2xx responses on the connection.
    pub fn observe_request(&self, buf: &[u8]) -> crate::reqdiff::RefObservation {
        use crate::reqdiff::{RefObservation, RefVerdict};
        let out = match self.exchange(buf) {
            Ok(out) => out,
            Err(e) => return RefObservation { first: RefVerdict::Unavailable, requests: 0, note: format!("nginx: connect: {}", e) },
        };
        let rs: Vec<_> = responses(&out).into_iter().filter(|(c, _)| *c >= 200).collect();
        let body_len = |h: &[(Vec<u8>, Vec<u8>)]| {
            h.iter()
                .find(|(n, _)| n == b"x-body-len")
                .and_then(|(_, v)| std::str::from_utf8(v).ok()?.strip_prefix("cl=").map(|s| s.parse().unwrap_or(0)))
        };
        let first = match rs.first() {
            Some((c, h)) if (200..300).contains(c) => RefVerdict::Accept { body_len: body_len(h).or(Some(0)) },
            Some(_) => RefVerdict::Reject,
            None => RefVerdict::Incomplete,
        };
        let requests = rs.iter().filter(|(c, _)| (200..300).contains(c)).count();
        let desc: Vec<String> = rs
            .iter()
            .map(|(c, h)| match body_len(h) {
                Some(l) if (200..300).contains(c) => format!("{}({})", c, l),
                _ => c.to_string(),
            })
            .collect();
        RefObservation { first, requests, note: format!("nginx: {}", desc.join(",")) }
    }
}

impl Nginx {
    /// M3 (P2): every final response nginx (the `@BODY_PORT@` proxying front) sent on one
    /// connection for `buf`, as (status, body length the echo back-end received). Err: not
    /// reachable.
    pub fn observe_bodies(&self, buf: &[u8]) -> Result<Vec<(u16, Option<usize>)>, String> {
        let out = self.exchange(buf).map_err(|e| format!("nginx: connect: {}", e))?;
        Ok(responses(&out)
            .into_iter()
            .filter(|(c, _)| *c >= 200)
            .map(|(c, h)| {
                let len = h
                    .iter()
                    .find(|(n, _)| n == b"x-body-len")
                    .and_then(|(_, v)| std::str::from_utf8(v).ok()?.strip_prefix("cl=").map(|s| s.parse().unwrap_or(0)));
                (c, len)
            })
            .collect())
    }
}
