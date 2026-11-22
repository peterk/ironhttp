//! Test helpers: start the shell in-process, test upstreams, and a small HTTP/1.1 response reader.
//! Test code only (unverified, not part of the shell).
#![allow(dead_code)]

use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::oneshot;
use tokio::task::JoinHandle;

use ironhttp_shell::{Config, Server};

/// Limits of difftest `TEST_CONN` (the corpus expectations are stated for them).
pub const TEST_LIMITS_TOML: &str = r#"
[limits.request_head]
max_head_len = 65536
max_fields = 128
max_line_len = 16384
[limits.request_body]
max_content_length = 8192
max_trailer_len = 512
max_trailer_fields = 8
[limits.response_head]
max_head_len = 65536
max_fields = 128
max_line_len = 16384
[limits.response_body]
max_content_length = 8192
max_trailer_len = 512
max_trailer_fields = 8
"#;

pub struct Timeouts {
    pub connect_ms: u64,
    pub header_ms: u64,
    pub idle_ms: u64,
    pub io_ms: u64,
    pub exchange_ms: u64,
    pub linger_ms: u64,
    pub shutdown_grace_ms: u64,
}

pub const T_DEFAULT: Timeouts =
    Timeouts { connect_ms: 2000, header_ms: 5000, idle_ms: 5000, io_ms: 5000, exchange_ms: 20000, linger_ms: 500, shutdown_grace_ms: 3000 };

pub fn config_toml(upstream: &str, limits: &str, t: &Timeouts, max_conns: usize) -> String {
    format!(
        r#"
[[listener]]
listen = "127.0.0.1:0"
upstream = "app"

[[upstream]]
name = "app"
addr = "{upstream}"

[proxy]
via_pseudonym = "ironhttp"
max_connections = {max_conns}
max_interim = 3
{limits}
[timeouts]
connect_ms = {}
header_ms = {}
idle_ms = {}
io_ms = {}
exchange_ms = {}
linger_ms = {}
shutdown_grace_ms = {}
"#,
        t.connect_ms, t.header_ms, t.idle_ms, t.io_ms, t.exchange_ms, t.linger_ms, t.shutdown_grace_ms
    )
}

/// A running shell.
pub struct Proxy {
    pub addr: SocketAddr,
    stop: Option<oneshot::Sender<()>>,
    pub task: JoinHandle<()>,
}

impl Proxy {
    pub async fn start_toml(toml: &str) -> Proxy {
        let cfg = Config::from_toml_str(toml).unwrap_or_else(|e| panic!("config: {:?}", e));
        let server = Server::bind(cfg).await.expect("bind");
        let addr = server.local_addrs()[0];
        let (tx, rx) = oneshot::channel::<()>();
        let task = tokio::spawn(server.run(async move {
            let _ = rx.await;
        }));
        Proxy { addr, stop: Some(tx), task }
    }

    pub async fn start(upstream: SocketAddr) -> Proxy {
        Self::start_toml(&config_toml(&upstream.to_string(), TEST_LIMITS_TOML, &T_DEFAULT, 1024)).await
    }

    pub async fn start_with(upstream: SocketAddr, t: &Timeouts, max_conns: usize) -> Proxy {
        Self::start_toml(&config_toml(&upstream.to_string(), TEST_LIMITS_TOML, t, max_conns)).await
    }

    pub fn shutdown(&mut self) {
        if let Some(tx) = self.stop.take() {
            let _ = tx.send(());
        }
    }
}

impl Drop for Proxy {
    fn drop(&mut self) {
        self.shutdown();
    }
}

// ------------------------------------------------------------------ recording upstream

/// What a recording upstream saw.
#[derive(Default)]
pub struct Seen {
    /// Raw octets received, per upstream connection.
    pub raw: Vec<Vec<u8>>,
    /// Complete requests parsed: (connection index, method, target, head, body).
    pub requests: Vec<SeenReq>,
}

#[derive(Clone, Debug)]
pub struct SeenReq {
    pub conn: usize,
    pub method: String,
    pub target: String,
    pub head: String,
    pub body: Vec<u8>,
}

/// An HTTP/1.1 upstream for the proxy's (canonical) output: Content-Length or chunked bodies.
/// Answers every complete request with 200, `x-req-id` echoed, `x-body-len`, body `ok <n>`.
pub struct Recording {
    pub addr: SocketAddr,
    pub seen: Arc<Mutex<Seen>>,
    pub conns: Arc<AtomicUsize>,
}

impl Recording {
    pub async fn start() -> Recording {
        Self::start_opts(true).await
    }

    /// `record`: keep raw octets and requests (off for the load test).
    pub async fn start_opts(record: bool) -> Recording {
        let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = l.local_addr().unwrap();
        let seen = Arc::new(Mutex::new(Seen::default()));
        let conns = Arc::new(AtomicUsize::new(0));
        let (s2, c2) = (seen.clone(), conns.clone());
        tokio::spawn(async move {
            loop {
                let Ok((sock, _)) = l.accept().await else { return };
                let idx = c2.fetch_add(1, Ordering::SeqCst);
                if record {
                    s2.lock().unwrap().raw.push(Vec::new());
                }
                let s3 = s2.clone();
                tokio::spawn(recording_conn(sock, idx, s3, record));
            }
        });
        Recording { addr, seen, conns }
    }

    pub fn n_requests(&self) -> usize {
        self.seen.lock().unwrap().requests.len()
    }

    pub fn n_conns(&self) -> usize {
        self.conns.load(Ordering::SeqCst)
    }
}

pub fn find(h: &[u8], n: &[u8]) -> Option<usize> {
    h.windows(n.len()).position(|w| w == n)
}

fn header<'a>(head: &'a str, name: &str) -> Option<&'a str> {
    head.split("\r\n").skip(1).find_map(|l| {
        let (n, v) = l.split_once(':')?;
        if n.eq_ignore_ascii_case(name) {
            Some(v.trim())
        } else {
            None
        }
    })
}

/// Parse one complete request at the front of `buf`: (consumed, req) or None if incomplete.
fn parse_request(buf: &[u8], conn: usize) -> Option<(usize, SeenReq)> {
    let he = find(buf, b"\r\n\r\n")? + 4;
    let head = String::from_utf8_lossy(&buf[..he]).to_string();
    let mut rl = head.split("\r\n").next()?.split(' ');
    let method = rl.next()?.to_string();
    let target = rl.next()?.to_string();
    let mut pos = he;
    let mut body = Vec::new();
    if header(&head, "transfer-encoding").map(|v| v.eq_ignore_ascii_case("chunked")).unwrap_or(false) {
        loop {
            let le = find(&buf[pos..], b"\r\n")?;
            let size = usize::from_str_radix(std::str::from_utf8(&buf[pos..pos + le]).ok()?, 16).ok()?;
            pos += le + 2;
            if size == 0 {
                // trailer section
                loop {
                    let le = find(&buf[pos..], b"\r\n")?;
                    pos += le + 2;
                    if le == 0 {
                        break;
                    }
                }
                break;
            }
            if buf.len() < pos + size + 2 {
                return None;
            }
            body.extend_from_slice(&buf[pos..pos + size]);
            pos += size + 2;
        }
    } else if let Some(cl) = header(&head, "content-length") {
        let n: usize = cl.parse().ok()?;
        if buf.len() < pos + n {
            return None;
        }
        body.extend_from_slice(&buf[pos..pos + n]);
        pos += n;
    }
    Some((pos, SeenReq { conn, method, target, head, body }))
}

async fn recording_conn(mut sock: TcpStream, idx: usize, seen: Arc<Mutex<Seen>>, record: bool) {
    let _ = sock.set_nodelay(true);
    let mut buf = Vec::new();
    let mut tmp = vec![0u8; 16384];
    let mut served = 0usize;
    loop {
        let n = match sock.read(&mut tmp).await {
            Ok(0) | Err(_) => return,
            Ok(n) => n,
        };
        buf.extend_from_slice(&tmp[..n]);
        if record {
            seen.lock().unwrap().raw[idx].extend_from_slice(&tmp[..n]);
        }
        let mut out = Vec::new();
        while let Some((used, req)) = parse_request(&buf, idx) {
            buf.drain(..used);
            served += 1;
            let id = header(&req.head, "x-req-id").unwrap_or("-").to_string();
            let body = if req.method == "HEAD" { String::new() } else { format!("ok {}", served) };
            let cl = if req.method == "HEAD" { 0 } else { body.len() };
            out.extend_from_slice(
                format!(
                    "HTTP/1.1 200 OK\r\ncontent-length: {}\r\nx-req-id: {}\r\nx-body-len: {}\r\nx-target: {}\r\n\r\n{}",
                    cl,
                    id,
                    req.body.len(),
                    req.target,
                    body
                )
                .as_bytes(),
            );
            if record {
                seen.lock().unwrap().requests.push(req);
            }
        }
        if !out.is_empty() && sock.write_all(&out).await.is_err() {
            return;
        }
    }
}

// ------------------------------------------------------------------ scripted upstream

/// For every connection: wait for a complete request head, write `script` in ONE write, then
/// (if `eos`) close the write side; afterwards read until the proxy closes.
pub struct Scripted {
    pub addr: SocketAddr,
    pub conns: Arc<AtomicUsize>,
}

impl Scripted {
    pub async fn start(script: Vec<u8>, eos: bool) -> Scripted {
        Self::start_delay(script, eos, Duration::ZERO).await
    }

    pub async fn start_delay(script: Vec<u8>, eos: bool, delay: Duration) -> Scripted {
        let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = l.local_addr().unwrap();
        let conns = Arc::new(AtomicUsize::new(0));
        let c2 = conns.clone();
        let script = Arc::new(script);
        tokio::spawn(async move {
            loop {
                let Ok((mut sock, _)) = l.accept().await else { return };
                c2.fetch_add(1, Ordering::SeqCst);
                let script = script.clone();
                tokio::spawn(async move {
                    let mut buf = Vec::new();
                    let mut tmp = [0u8; 4096];
                    while find(&buf, b"\r\n\r\n").is_none() {
                        match sock.read(&mut tmp).await {
                            Ok(0) | Err(_) => return,
                            Ok(n) => buf.extend_from_slice(&tmp[..n]),
                        }
                    }
                    tokio::time::sleep(delay).await;
                    if sock.write_all(&script).await.is_err() {
                        return;
                    }
                    if eos {
                        let _ = sock.shutdown().await;
                    }
                    loop {
                        match sock.read(&mut tmp).await {
                            Ok(0) | Err(_) => return,
                            Ok(_) => {}
                        }
                    }
                });
            }
        });
        Scripted { addr, conns }
    }
}

/// An address on which nothing listens.
pub async fn dead_addr() -> SocketAddr {
    let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let a = l.local_addr().unwrap();
    drop(l);
    a
}

// ------------------------------------------------------------------ client-side reader

#[derive(Clone, Debug)]
pub struct Resp {
    pub status: u16,
    pub head: String,
    pub body: Vec<u8>,
    /// The body framing was complete.
    pub complete: bool,
}

impl Resp {
    pub fn header(&self, name: &str) -> Option<&str> {
        header(&self.head, name)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReadErr {
    /// End of stream before any octet of a response.
    Eof,
    Timeout,
    Io(String),
}

pub struct Client {
    pub s: TcpStream,
    pub buf: Vec<u8>,
    pub eof: bool,
    pub wait: Duration,
}

impl Client {
    pub async fn connect(addr: SocketAddr) -> Client {
        let s = TcpStream::connect(addr).await.unwrap();
        s.set_nodelay(true).unwrap();
        Client { s, buf: Vec::new(), eof: false, wait: Duration::from_secs(5) }
    }

    pub async fn send(&mut self, b: &[u8]) {
        self.s.write_all(b).await.unwrap();
    }

    async fn fill(&mut self) -> Result<(), ReadErr> {
        if self.eof {
            return Err(ReadErr::Eof);
        }
        let mut tmp = [0u8; 16384];
        match tokio::time::timeout(self.wait, self.s.read(&mut tmp)).await {
            Err(_) => Err(ReadErr::Timeout),
            Ok(Err(e)) => Err(ReadErr::Io(e.to_string())),
            Ok(Ok(0)) => {
                self.eof = true;
                Err(ReadErr::Eof)
            }
            Ok(Ok(n)) => {
                self.buf.extend_from_slice(&tmp[..n]);
                Ok(())
            }
        }
    }

    /// The next final response (interim 1xx heads are skipped). `head_req`: it answers HEAD.
    /// A response cut by end of stream is returned with `complete == false`.
    pub async fn response(&mut self, head_req: bool) -> Result<Resp, ReadErr> {
        loop {
            let he = loop {
                if let Some(p) = find(&self.buf, b"\r\n\r\n") {
                    break p + 4;
                }
                match self.fill().await {
                    Ok(()) => {}
                    Err(ReadErr::Eof) if !self.buf.is_empty() => {
                        let head = String::from_utf8_lossy(&self.buf).to_string();
                        self.buf.clear();
                        return Ok(Resp { status: status_of(&head), head, body: Vec::new(), complete: false });
                    }
                    Err(e) => return Err(e),
                }
            };
            let head = String::from_utf8_lossy(&self.buf[..he]).to_string();
            self.buf.drain(..he);
            let status = status_of(&head);
            if (100..200).contains(&status) {
                continue;
            }
            let bodiless = head_req || status == 204 || status == 304;
            let te_chunked = header(&head, "transfer-encoding").map(|v| v.eq_ignore_ascii_case("chunked")).unwrap_or(false);
            if bodiless {
                return Ok(Resp { status, head, body: Vec::new(), complete: true });
            }
            if te_chunked {
                let mut body = Vec::new();
                loop {
                    let le = loop {
                        if let Some(p) = find(&self.buf, b"\r\n") {
                            break p;
                        }
                        if self.fill().await.is_err() {
                            return Ok(Resp { status, head, body, complete: false });
                        }
                    };
                    let size = usize::from_str_radix(std::str::from_utf8(&self.buf[..le]).unwrap_or("x"), 16).unwrap_or(usize::MAX);
                    if size == usize::MAX {
                        return Ok(Resp { status, head, body, complete: false });
                    }
                    self.buf.drain(..le + 2);
                    if size == 0 {
                        loop {
                            let le = loop {
                                if let Some(p) = find(&self.buf, b"\r\n") {
                                    break p;
                                }
                                if self.fill().await.is_err() {
                                    return Ok(Resp { status, head, body, complete: false });
                                }
                            };
                            self.buf.drain(..le + 2);
                            if le == 0 {
                                return Ok(Resp { status, head, body, complete: true });
                            }
                        }
                    }
                    while self.buf.len() < size + 2 {
                        if self.fill().await.is_err() {
                            let n = self.buf.len().min(size);
                            body.extend_from_slice(&self.buf[..n]);
                            return Ok(Resp { status, head, body, complete: false });
                        }
                    }
                    body.extend_from_slice(&self.buf[..size]);
                    self.buf.drain(..size + 2);
                }
            }
            if let Some(cl) = header(&head, "content-length") {
                let n: usize = cl.parse().unwrap_or(0);
                while self.buf.len() < n {
                    if self.fill().await.is_err() {
                        let body = std::mem::take(&mut self.buf);
                        return Ok(Resp { status, head, body, complete: false });
                    }
                }
                let body = self.buf.drain(..n).collect();
                return Ok(Resp { status, head, body, complete: true });
            }
            // Close-delimited (the proxy never sends this; reported for completeness).
            while self.fill().await.is_ok() {}
            let body = std::mem::take(&mut self.buf);
            return Ok(Resp { status, head, body, complete: self.eof });
        }
    }

    /// Wait for the end of stream; Ok(extra octets) or Err(Timeout).
    pub async fn until_eof(&mut self) -> Result<Vec<u8>, ReadErr> {
        loop {
            match self.fill().await {
                Ok(()) => {}
                Err(ReadErr::Eof) => return Ok(std::mem::take(&mut self.buf)),
                Err(ReadErr::Io(_)) => return Ok(std::mem::take(&mut self.buf)),
                Err(e) => return Err(e),
            }
        }
    }
}

fn status_of(head: &str) -> u16 {
    head.get(9..12).and_then(|s| s.parse().ok()).unwrap_or(0)
}

// ------------------------------------------------------------------ corpus

pub fn corpus_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../corpus")
}

/// Rows of SAMPLES.md: (relative path, cells).
pub fn samples_rows() -> Vec<(String, Vec<String>)> {
    let md = std::fs::read_to_string(corpus_root().join("SAMPLES.md")).unwrap();
    md.lines()
        .filter_map(|line| {
            let cells: Vec<String> = line.split('|').map(|c| c.trim().to_string()).collect();
            if cells.len() < 8 || !cells[1].starts_with('`') {
                return None;
            }
            Some((cells[1].trim_matches('`').to_string(), cells))
        })
        .collect()
}
