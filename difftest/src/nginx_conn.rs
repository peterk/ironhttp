//! M4 whole-proxy differential with nginx as the UPSTREAM: a tiny test-only driver that
//! connects the verified connection core (`difftest::conn::Harness`, which obeys S-10, S-11,
//! S-14, S-15) to a real TCP connection to nginx (`IRONHTTP_NGINX_CONN_ADDR`, the M4 server of
//! difftest/nginx/nginx.conf.in started by scripts/difftest.sh). The client side is scripted.
//!
//! UNVERIFIED TEST CODE. Blocking std sockets with short read timeouts; no shell, no tokio.
//!
//! For every connection the checks are:
//!   * the harness saw no contract violation and the connection closed;
//!   * what went upstream is well-formed (`connrun::read_upstream`) and is exactly the M3 model's
//!     forwarded requests;
//!   * the client output is read by the strict client reader, one answer per forwarded request,
//!     each equal (heads exactly, content) to the M4 model applied to the octets nginx sent;
//!   * each answer has the status and content nginx gives to the same request sent directly
//!     (a fresh connection, `Connection: close`), compared after decoding.

use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::time::{Duration, Instant};

use crate::conn::{ConnLimits, Harness, PSEUDONYM};
use crate::connrun::{read_upstream, resp_cfg};
use crate::esc_max;
use crate::proxy_model::model_proxy;
use crate::resp_model::{error_response, forward_head, model_answer, read_client, AnswerEnd, RespFraming};

pub const CONN_ADDR_ENV: &str = "IRONHTTP_NGINX_CONN_ADDR";

pub fn addr_from_env() -> Option<SocketAddr> {
    let v = std::env::var(CONN_ADDR_ENV).ok()?;
    if v.is_empty() {
        return None;
    }
    Some(v.parse().unwrap_or_else(|e| panic!("{}={:?}: {}", CONN_ADDR_ENV, v, e)))
}

/// Limits for the nginx runs: the test limits with a 1 MiB response content limit (the big
/// static file is 200 kB).
pub fn nginx_limits() -> ConnLimits {
    let mut l = crate::conn::TEST_CONN;
    l.resp_body.max_content_length = 1 << 20;
    l
}

pub struct NgRun {
    pub h: Harness,
    /// Every octet nginx sent.
    pub from_upstream: Vec<u8>,
    pub upstream_eof: bool,
}

/// Run one client connection through the core with nginx behind it. `requests` are sent one at
/// a time when `pipelined` is false (the next one after the previous answer), else all at once.
pub fn run_connection(addr: SocketAddr, requests: &[Vec<u8>], pipelined: bool, l: &ConnLimits) -> std::io::Result<NgRun> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2))?;
    s.set_read_timeout(Some(Duration::from_millis(20)))?;
    s.set_nodelay(true)?;
    let mut h = Harness::new(l);
    let mut written = 0usize;
    let mut from_upstream = Vec::new();
    let mut upstream_eof = false;
    let mut next = 0usize;
    let mut client_done = false;
    let start = Instant::now();
    let mut idle_rounds = 0;
    let mut buf = vec![0u8; 64 * 1024];
    if pipelined {
        let all: Vec<u8> = requests.concat();
        h.client(&all);
        next = requests.len();
    }
    while !h.closed && start.elapsed() < Duration::from_secs(10) {
        // client side: next request once the previous exchange is over (S-10: only while
        // want_client_read)
        if !pipelined && next < requests.len() && h.want && h.cbuf.is_empty() {
            h.client(&requests[next]);
            next += 1;
        }
        // everything the core wrote toward the upstream goes out
        if written < h.uo.len() {
            if s.write_all(&h.uo[written..]).is_err() {
                // nginx closed; what it sent is still read below
            }
            written = h.uo.len();
        }
        if h.closed {
            break;
        }
        match s.read(&mut buf) {
            Ok(0) => {
                upstream_eof = true;
                h.upstream_eof();
            }
            Ok(n) => {
                idle_rounds = 0;
                from_upstream.extend_from_slice(&buf[..n]);
                h.upstream(&buf[..n]);
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                idle_rounds += 1;
                // nothing outstanding and nothing more to send: the client ends its stream
                if next >= requests.len() && h.want && !client_done && idle_rounds > 3 {
                    client_done = true;
                    h.client_eof();
                }
                if idle_rounds > 200 {
                    break;
                }
            }
            Err(_) => {
                upstream_eof = true;
                h.upstream_eof();
            }
        }
    }
    let _ = s.shutdown(Shutdown::Both);
    Ok(NgRun { h, from_upstream, upstream_eof })
}

/// nginx's own answer to `request` on a fresh connection: (status, decoded content).
pub fn direct(addr: SocketAddr, request: &[u8], method: &[u8]) -> Option<(u16, Vec<u8>)> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2)).ok()?;
    s.set_read_timeout(Some(Duration::from_secs(2))).ok()?;
    // make the request close the connection so that the answer ends with the stream
    let mut req = request.to_vec();
    let end = req.windows(4).position(|w| w == b"\r\n\r\n")? + 2;
    req.splice(end..end, b"Connection: close\r\n".iter().copied());
    s.write_all(&req).ok()?;
    let mut out = Vec::new();
    let _ = s.read_to_end(&mut out);
    // nginx's responses are self-delimiting except the close-delimited /until/ ones: read with
    // the M4 model as an answer delimited by the end of stream
    let cfg = resp_cfg(&nginx_limits());
    let m = model_answer(&out, method, true, &cfg, true);
    match (&m.end, &m.fin) {
        (AnswerEnd::Complete { .. }, Some((h, _))) => Some((h.status, m.content)),
        _ => None,
    }
}

/// All checks on one run. `requests` as sent by the client.
/// Returns the upstream framing of every answer checked.
pub fn check_run(addr: SocketAddr, requests: &[Vec<u8>], r: &NgRun, l: &ConnLimits) -> Result<Vec<RespFraming>, String> {
    let h = &r.h;
    let client: Vec<u8> = requests.concat();
    let ctx = || format!("client {}\n  from nginx {}\n  to client {}", esc_max(&client, 400), esc_max(&r.from_upstream, 600), esc_max(&h.co, 600));
    if !h.violations.is_empty() {
        return Err(format!("harness violations {:?}\n{}", h.violations, ctx()));
    }
    if !h.closed {
        return Err(format!("connection did not close\n{}", ctx()));
    }
    let pm = model_proxy(&client, &l.req_head, &l.req_body, PSEUDONYM);
    let ups = read_upstream(&h.uo).map_err(|e| format!("upstream output: {}\n{}", e, ctx()))?;
    for (i, u) in ups.iter().enumerate() {
        if pm.forwarded.get(i).map(|f| &f.t.head) != Some(&u.head) {
            return Err(format!("request {} differs from the M3 model\n{}", i, ctx()));
        }
    }
    let methods: Vec<Vec<u8>> = ups.iter().map(|u| u.method.clone()).collect();
    let rd = read_client(&h.co, &methods).map_err(|e| format!("client output: {}\n{}", e, ctx()))?;
    let cfg = resp_cfg(l);
    let mut off = 0usize;
    let mut complete = Vec::new();
    for (j, a) in rd.answers.iter().enumerate() {
        if a.head_bytes == error_response(400) || a.head_bytes == error_response(417) || a.head_bytes == error_response(502) {
            if j + 1 != rd.answers.len() {
                return Err(format!("error response is not last\n{}", ctx()));
            }
            continue;
        }
        let up = &r.from_upstream[off.min(r.from_upstream.len())..];
        let m = model_answer(up, &methods[j], pm.forwarded[j].t.closes(), &cfg, r.upstream_eof);
        let interims: Vec<Vec<u8>> = m.interims.iter().map(|ih| forward_head(ih, RespFraming::NoBody, false, PSEUDONYM)).collect();
        if a.head_bytes != m.fin_out || a.interims != interims {
            return Err(format!("answer {}: head {} vs model {}\n{}", j, esc_max(&a.head_bytes, 300), esc_max(&m.fin_out, 300), ctx()));
        }
        if !a.complete || !a.canonical || a.content != m.content {
            return Err(format!("answer {}: content (complete {}, canonical {}) differs from the model ({:?})\n{}", j, a.complete, a.canonical, m.end, ctx()));
        }
        off += m.consumed;
        complete.push(m.fin.as_ref().map(|f| f.1).unwrap_or(RespFraming::NoBody));
        // nginx directly
        let fwd = &pm.forwarded[j];
        let req = &client[fwd.start..fwd.end.unwrap_or(client.len())];
        match direct(addr, req, &methods[j]) {
            Some((st, content)) => {
                if st != a.head.status || content != a.content {
                    return Err(format!("answer {}: via proxy {} ({} octets), direct {} ({} octets)\n{}", j, a.head.status, a.content.len(), st, content.len(), ctx()));
                }
            }
            None => return Err(format!("answer {}: direct request failed\n{}", j, ctx())),
        }
    }
    Ok(complete)
}

// ------------------------------------------------------------------ the request set

const PATHS: &[&[u8]] = &[
    b"/len", b"/empty", b"/204", b"/301", b"/close", b"/static/small.txt", b"/static/big.txt", b"/static/missing", b"/gzip/small.txt", b"/gzip/big.txt",
    b"/until/small.txt", b"/until/big.txt", b"/", b"/x?y=1",
];

/// Request `i` of the set: method x path x extra header, deterministic.
pub fn request(i: usize) -> Vec<u8> {
    let methods: &[&[u8]] = &[b"GET", b"HEAD", b"POST", b"GET", b"DELETE", b"OPTIONS", b"GET"];
    let m = methods[i % methods.len()];
    let p = PATHS[(i / methods.len()) % PATHS.len()];
    let extra: &[u8] = match (i / 7 + i / 3) % 6 {
        0 => b"",
        1 => b"Accept-Encoding: gzip\r\n",
        2 => b"If-Modified-Since: Tue, 01 Jan 2030 00:00:00 GMT\r\n",
        3 => b"Range: bytes=2-9\r\n",
        4 => b"Accept-Encoding: gzip\r\nUser-Agent: t\r\n",
        _ => b"X-Custom: v\r\nConnection: x-custom\r\n",
    };
    let mut r = m.to_vec();
    r.push(b' ');
    r.extend_from_slice(p);
    r.extend_from_slice(b" HTTP/1.1\r\nHost: localhost\r\n");
    r.extend_from_slice(extra);
    if m == b"POST" {
        if i % 2 == 0 {
            r.extend_from_slice(b"Content-Length: 5\r\n\r\nhello");
        } else {
            r.extend_from_slice(b"Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n");
        }
    } else {
        r.extend_from_slice(b"\r\n");
    }
    r
}
