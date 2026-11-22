//! End-to-end tests of the shell over real sockets (test code, unverified).

mod common;

use std::time::Duration;

use common::*;
use tokio::io::AsyncWriteExt;

const GET: &[u8] = b"GET /a HTTP/1.1\r\nHost: example\r\nx-req-id: 1\r\n\r\n";

#[tokio::test]
async fn get_basic() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.body, b"ok 1");
    assert_eq!(r.header("x-req-id"), Some("1"));
    let seen = up.seen.lock().unwrap();
    assert_eq!(seen.requests.len(), 1);
    let h = seen.requests[0].head.to_ascii_lowercase();
    assert!(h.starts_with("get /a http/1.1\r\n"), "{}", h);
    assert!(h.contains("via: 1.1 ironhttp\r\n"), "Via added by the core: {}", h);
}

#[tokio::test]
async fn post_content_length() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST /p HTTP/1.1\r\nHost: x\r\nContent-Length: 11\r\n\r\nhello world").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.header("x-body-len"), Some("11"));
    assert_eq!(up.seen.lock().unwrap().requests[0].body, b"hello world");
}

#[tokio::test]
async fn post_chunked_in_pieces() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST /c HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhel").await;
    tokio::time::sleep(Duration::from_millis(30)).await;
    c.send(b"lo\r\n6\r\n world\r\n").await;
    tokio::time::sleep(Duration::from_millis(30)).await;
    c.send(b"0\r\n\r\n").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.header("x-body-len"), Some("11"));
    assert_eq!(up.seen.lock().unwrap().requests[0].body, b"hello world");
}

/// S-1: one client connection, many exchanges, exactly one upstream connection.
#[tokio::test]
async fn keep_alive_one_upstream_connection() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    for i in 0..25 {
        c.send(format!("GET /k{} HTTP/1.1\r\nHost: x\r\nx-req-id: {}\r\n\r\n", i, i).as_bytes()).await;
        let r = c.response(false).await.unwrap();
        assert_eq!(r.header("x-req-id"), Some(i.to_string().as_str()));
        assert_eq!(r.header("x-target"), Some(format!("/k{}", i).as_str()));
    }
    assert_eq!(up.n_conns(), 1);
    // A second client gets its own upstream connection (never shared).
    let mut c2 = Client::connect(px.addr).await;
    c2.send(GET).await;
    c2.response(false).await.unwrap();
    assert_eq!(up.n_conns(), 2);
}

/// S-10: pipelined requests are buffered and re-offered when the core wants them again.
#[tokio::test]
async fn pipelined_requests_answered_in_order() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    let mut all = Vec::new();
    for i in 0..5 {
        all.extend_from_slice(format!("GET /{} HTTP/1.1\r\nHost: x\r\nx-req-id: {}\r\n\r\n", i, i).as_bytes());
    }
    c.send(&all).await;
    for i in 0..5 {
        let r = c.response(false).await.unwrap();
        assert_eq!(r.header("x-req-id"), Some(i.to_string().as_str()));
    }
    assert_eq!(up.n_conns(), 1);
}

/// S-10/S-15: a half-close after pipelined requests: all are answered, then the proxy closes.
#[tokio::test]
async fn half_close_after_pipelined_requests() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    let mut all = Vec::new();
    for i in 0..3 {
        all.extend_from_slice(format!("GET /{} HTTP/1.1\r\nHost: x\r\nx-req-id: {}\r\n\r\n", i, i).as_bytes());
    }
    c.send(&all).await;
    c.s.shutdown().await.unwrap();
    for i in 0..3 {
        let r = c.response(false).await.unwrap();
        assert_eq!(r.header("x-req-id"), Some(i.to_string().as_str()));
    }
    assert_eq!(c.until_eof().await.unwrap(), b"");
}

/// F3 / S-14 / S-15: head + close-delimited body + FIN in one segment arrives complete.
#[tokio::test]
async fn close_delimited_one_segment_is_complete() {
    let up = Scripted::start(b"HTTP/1.1 200 OK\r\ncontent-type: text/plain\r\n\r\nthe whole body, delimited by close".to_vec(), true).await;
    let px = Proxy::start(up.addr).await;
    for _ in 0..20 {
        let mut c = Client::connect(px.addr).await;
        c.send(GET).await;
        let r = c.response(false).await.unwrap();
        assert_eq!(r.status, 200);
        assert!(r.complete, "re-framed answer must be complete");
        assert_eq!(r.body, b"the whole body, delimited by close");
        assert!(r.header("connection").unwrap_or("").contains("close"));
        assert_eq!(c.until_eof().await.unwrap(), b"");
    }
}

/// A large body in a single upstream write: the drain loop (S-14) delivers all of it.
#[tokio::test]
async fn large_content_length_body_one_write() {
    let body = vec![b'z'; 8000];
    let mut script = format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", body.len()).into_bytes();
    script.extend_from_slice(&body);
    let up = Scripted::start(script, false).await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert!(r.complete);
    assert_eq!(r.body, body);
}

/// Upstream down: the core writes 502 (connect failure reported as an upstream end of stream
/// before any octet; the shell writes nothing itself).
#[tokio::test]
async fn upstream_down_is_502() {
    let px = Proxy::start(dead_addr().await).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 502);
    assert_eq!(c.until_eof().await.unwrap(), b"");
}

/// (A head without CRLF CRLF may be waited on until the limit, D-100; the timeout ends that.)
#[tokio::test]
async fn malformed_upstream_is_502() {
    for bad in [&b"HTTP/1.0 200 OK\r\n\r\n"[..], b"garbage\r\n\r\n", b"HTTP/1.1 200 OK\nX: y\r\n\r\n", b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n"] {
        let up = Scripted::start(bad.to_vec(), false).await;
        let px = Proxy::start(up.addr).await;
        let mut c = Client::connect(px.addr).await;
        c.send(GET).await;
        let r = c.response(false).await.unwrap();
        assert_eq!(r.status, 502, "for {:?}", String::from_utf8_lossy(bad));
        assert_eq!(c.until_eof().await.unwrap(), b"");
    }
}

/// Upstream closes before answering: 502; upstream truncates a CL body: client sees it incomplete.
#[tokio::test]
async fn upstream_eof_cases() {
    let up = Scripted::start(Vec::new(), true).await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    assert_eq!(c.response(false).await.unwrap().status, 502);

    let up = Scripted::start(b"HTTP/1.1 200 OK\r\ncontent-length: 10\r\n\r\nabc".to_vec(), true).await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert!(!r.complete, "a truncated body must not look complete");
}

/// S-9: an early 400 with lots of unread client data still reaches the client (lingering close,
/// no RST before the client read the answer).
#[tokio::test]
async fn early_400_survives_unread_client_data() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let s = tokio::net::TcpStream::connect(px.addr).await.unwrap();
    let mut req = b"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
    req.extend(std::iter::repeat(b'A').take(256 * 1024));
    // Write in the background: the proxy stops reading after the 400.
    let (mut rd, mut wr) = s.into_split();
    let w = tokio::spawn(async move {
        let _ = wr.write_all(&req).await;
        wr
    });
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    loop {
        use tokio::io::AsyncReadExt;
        match tokio::time::timeout(Duration::from_secs(5), rd.read(&mut tmp)).await.unwrap() {
            Ok(0) => break,
            Ok(n) => buf.extend_from_slice(&tmp[..n]),
            Err(e) => panic!("client saw {} after {:?}", e, String::from_utf8_lossy(&buf)),
        }
    }
    assert!(buf.starts_with(b"HTTP/1.1 400 "), "{:?}", String::from_utf8_lossy(&buf));
    let _ = w.await;
    assert_eq!(up.n_requests(), 0);
}

/// S-17 / S-7: timeouts close without writing anything.
#[tokio::test]
async fn header_timeout_closes_silently() {
    let up = Recording::start().await;
    let t = Timeouts { header_ms: 300, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, 16).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"GET / HTTP/1.1\r\nHost: x\r\n").await; // never finished
    let t0 = std::time::Instant::now();
    assert_eq!(c.until_eof().await.unwrap(), b"", "no shell-written 408");
    assert!(t0.elapsed() < Duration::from_secs(3));
    assert_eq!(up.n_conns(), 0, "an incomplete head is never forwarded; the upstream is opened lazily");
}

#[tokio::test]
async fn idle_timeout_closes_silently() {
    let up = Recording::start().await;
    let t = Timeouts { idle_ms: 300, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, 16).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    c.response(false).await.unwrap();
    assert_eq!(c.until_eof().await.unwrap(), b"");
}

#[tokio::test]
async fn response_timeout_closes_silently() {
    // An upstream that reads the request and never answers.
    let up = Scripted::start_delay(b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n".to_vec(), false, Duration::from_secs(30)).await;
    let t = Timeouts { io_ms: 300, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, 16).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    assert_eq!(c.until_eof().await.unwrap(), b"", "no shell-written 504");
}

#[tokio::test]
async fn body_inactivity_timeout_closes() {
    let up = Recording::start().await;
    let t = Timeouts { io_ms: 300, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, 16).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 100\r\n\r\npartial").await;
    assert_eq!(c.until_eof().await.unwrap(), b"");
    assert_eq!(up.n_requests(), 0, "an incomplete request is never complete upstream");
}

#[tokio::test]
async fn exchange_timeout_closes() {
    // Upstream trickles a chunked body forever.
    let up = Scripted::start(b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n1\r\na\r\n".to_vec(), false).await;
    let t = Timeouts { exchange_ms: 400, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, 16).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert!(!r.complete);
}

/// S-11 / P-4: upstream data while no request is outstanding closes the connection.
#[tokio::test]
async fn unsolicited_upstream_data_closes() {
    let up = Scripted::start(b"HTTP/1.1 200 OK\r\ncontent-length: 1\r\n\r\nxHTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\nEVIL!".to_vec(), false).await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.body, b"x");
    assert_eq!(c.until_eof().await.unwrap(), b"", "the second response is never forwarded");
}

/// Max concurrent connections: the second client is served only after the first one leaves.
#[tokio::test]
async fn max_connections_limits_concurrency() {
    let up = Recording::start().await;
    let px = Proxy::start_with(up.addr, &T_DEFAULT, 1).await;
    let mut a = Client::connect(px.addr).await;
    a.send(GET).await;
    a.response(false).await.unwrap();
    let mut b = Client::connect(px.addr).await;
    b.send(GET).await;
    b.wait = Duration::from_millis(300);
    assert_eq!(b.response(false).await.unwrap_err(), ReadErr::Timeout);
    drop(a);
    b.wait = Duration::from_secs(5);
    assert_eq!(b.response(false).await.unwrap().status, 200);
}

/// Graceful shutdown: an exchange in progress completes, idle connections close, run returns.
#[tokio::test]
async fn graceful_shutdown() {
    let up = Scripted::start_delay(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi".to_vec(), false, Duration::from_millis(300)).await;
    let mut px = Proxy::start(up.addr).await;
    let mut idle = Client::connect(px.addr).await;
    let mut busy = Client::connect(px.addr).await;
    busy.send(GET).await;
    tokio::time::sleep(Duration::from_millis(100)).await;
    px.shutdown();
    let r = busy.response(false).await.unwrap();
    assert_eq!(r.body, b"hi");
    assert_eq!(busy.until_eof().await.unwrap(), b"");
    assert_eq!(idle.until_eof().await.unwrap(), b"");
    tokio::time::timeout(Duration::from_secs(5), &mut px.task).await.unwrap().unwrap();
    assert!(tokio::net::TcpStream::connect(px.addr).await.is_err(), "no longer accepting");
}

// ------------------------------------------------------------------ client compatibility (D-103 .. D-106)

/// What the 100-continue upstream saw on one request.
#[derive(Clone, Debug, Default)]
struct ContinueSeen {
    head: String,
    body_len: usize,
    sent_100: bool,
}

/// An upstream that answers `Expect: 100-continue` with an interim 100 as soon as the head is
/// complete (before any body octet), then reads the Content-Length body and answers 200 with
/// `x-body-len`. One request per connection is enough for these tests.
async fn continue_upstream() -> (std::net::SocketAddr, std::sync::Arc<std::sync::Mutex<Vec<ContinueSeen>>>) {
    use tokio::io::AsyncReadExt;
    let l = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = l.local_addr().unwrap();
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let s2 = seen.clone();
    tokio::spawn(async move {
        loop {
            let Ok((mut sock, _)) = l.accept().await else { return };
            let s3 = s2.clone();
            tokio::spawn(async move {
                let mut buf = Vec::new();
                let mut tmp = vec![0u8; 65536];
                let he = loop {
                    if let Some(p) = find(&buf, b"\r\n\r\n") {
                        break p + 4;
                    }
                    match sock.read(&mut tmp).await {
                        Ok(0) | Err(_) => return,
                        Ok(n) => buf.extend_from_slice(&tmp[..n]),
                    }
                };
                let head = String::from_utf8_lossy(&buf[..he]).to_string();
                let lower = head.to_ascii_lowercase();
                let cl: usize = lower
                    .split("\r\n")
                    .find_map(|l| l.strip_prefix("content-length:").map(|v| v.trim().parse().unwrap_or(0)))
                    .unwrap_or(0);
                let wants_100 = lower.contains("\r\nexpect: 100-continue\r\n");
                if wants_100 {
                    // the body must not have been sent before the 100 (curl waits for it)
                    if sock.write_all(b"HTTP/1.1 100 Continue\r\n\r\n").await.is_err() {
                        return;
                    }
                }
                let mut have = buf.len() - he;
                while have < cl {
                    match sock.read(&mut tmp).await {
                        Ok(0) | Err(_) => return,
                        Ok(n) => have += n,
                    }
                }
                s3.lock().unwrap().push(ContinueSeen { head, body_len: cl, sent_100: wants_100 });
                let resp = format!("HTTP/1.1 200 OK\r\ncontent-length: 2\r\nx-body-len: {}\r\n\r\nok", cl);
                let _ = sock.write_all(resp.as_bytes()).await;
                let _ = sock.read(&mut tmp).await;
            });
        }
    });
    (addr, seen)
}

/// D-105: a curl-style upload. The head with `Expect: 100-continue` is forwarded at once, the
/// upstream's 100 reaches the client before it sends any body octet, then the body and the
/// final response follow.
#[tokio::test]
async fn expect_100_continue_relays_interim_then_final() {
    use tokio::io::AsyncReadExt;
    let (up, seen) = continue_upstream().await;
    let px = Proxy::start(up).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST /upload HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 11\r\n\r\n").await;
    // the interim head, before any body octet was sent
    let mut raw = Vec::new();
    let mut tmp = [0u8; 4096];
    while find(&raw, b"\r\n\r\n").is_none() {
        let n = tokio::time::timeout(Duration::from_secs(5), c.s.read(&mut tmp)).await.expect("100 within 5 s").unwrap();
        assert!(n > 0, "proxy closed instead of relaying the 100");
        raw.extend_from_slice(&tmp[..n]);
    }
    let he = find(&raw, b"\r\n\r\n").unwrap() + 4;
    assert_eq!(&raw[..he], b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\n");
    c.buf.extend_from_slice(&raw[he..]);
    c.send(b"hello world").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.header("x-body-len"), Some("11"));
    assert_eq!(r.header("connection"), None, "keep-alive");
    let s = seen.lock().unwrap();
    assert_eq!(s.len(), 1);
    assert!(s[0].sent_100);
    assert!(s[0].head.contains("\r\nExpect: 100-continue\r\n"), "Expect forwarded unchanged: {}", s[0].head);
}

/// D-105, contract (iv): any other Expect is answered 417 and nothing goes upstream.
#[tokio::test]
async fn expect_other_is_417() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"POST /p HTTP/1.1\r\nHost: x\r\nExpect: foo\r\nContent-Length: 3\r\n\r\nabc").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 417);
    assert_eq!(r.header("connection"), Some("close"));
    assert_eq!(c.until_eof().await.unwrap(), b"");
    assert_eq!(up.n_requests(), 0);
}

/// D-104: GET with Content-Length content is forwarded with its body; the response announces
/// `connection: close` and both connections close; a pipelined request after it is never
/// forwarded.
#[tokio::test]
async fn get_with_body_forwarded_then_closes() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"GET /search HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: 13\r\n\r\n{\"q\":\"hello\"}GET /next HTTP/1.1\r\nHost: x\r\n\r\n").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.header("x-body-len"), Some("13"));
    assert_eq!(r.header("connection"), Some("close"));
    assert_eq!(c.until_eof().await.unwrap(), b"", "closed after the exchange");
    tokio::time::sleep(Duration::from_millis(20)).await;
    let seen = up.seen.lock().unwrap();
    assert_eq!(seen.requests.len(), 1, "the pipelined GET is not forwarded");
    assert_eq!(seen.requests[0].body, b"{\"q\":\"hello\"}");
    assert!(seen.requests[0].head.to_ascii_lowercase().contains("\r\ncontent-length: 13\r\n"));
}

/// D-103: `[ ] { }` (and the other VCHARs but "#") in the query are forwarded unchanged.
#[tokio::test]
async fn query_brackets_forwarded_unchanged() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(b"GET /?a[]=1&b={x} HTTP/1.1\r\nHost: x\r\n\r\n").await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 200);
    assert_eq!(r.header("x-target"), Some("/?a[]=1&b={x}"));
    assert_eq!(up.seen.lock().unwrap().requests[0].target, "/?a[]=1&b={x}");
}

/// D-106: an upstream 204 with `Content-Length: 0` is forwarded without the Content-Length
/// line, and the connection stays usable.
#[tokio::test]
async fn no_content_with_cl0_forwarded_without_it() {
    let up = Scripted::start(b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nX-A: 1\r\n\r\n".to_vec(), false).await;
    let px = Proxy::start(up.addr).await;
    let mut c = Client::connect(px.addr).await;
    c.send(GET).await;
    let r = c.response(false).await.unwrap();
    assert_eq!(r.status, 204);
    assert_eq!(r.head, "HTTP/1.1 204 No Content\r\nX-A: 1\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert_eq!(r.header("content-length"), None);
    // keep-alive: the connection is still open (a further request is read, not refused)
    c.wait = Duration::from_millis(200);
    assert_eq!(c.response(false).await.unwrap_err(), ReadErr::Timeout);
}

/// The real proxy binary driven by curl (skipped when curl is not installed): `curl -T` and
/// `--data-binary @file` with a 2 MiB file send `Expect: 100-continue` (curl does so above
/// 1 MiB); the upstream's 100 is relayed, curl sends the body, the upload completes.
#[test]
fn curl_upload_100_continue_real_binary() {
    use std::process::{Command, Stdio};
    if Command::new("curl").arg("--version").stdout(Stdio::null()).stderr(Stdio::null()).status().map(|s| !s.success()).unwrap_or(true) {
        eprintln!("curl not installed: skipping curl_upload_100_continue_real_binary");
        return;
    }
    let rt = tokio::runtime::Runtime::new().unwrap();
    let (up, seen) = rt.block_on(continue_upstream());
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("curl-e2e-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let big = dir.join("big.bin");
    let size = 2 * 1024 * 1024 + 17;
    std::fs::write(&big, (0..size).map(|i| (i % 251) as u8).collect::<Vec<u8>>()).unwrap();
    let port = {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        l.local_addr().unwrap().port()
    };
    let limits = TEST_LIMITS_TOML.replacen("max_content_length = 8192", "max_content_length = 8388608", 1);
    let toml = config_toml(&up.to_string(), &limits, &T_DEFAULT, 64).replacen("127.0.0.1:0", &format!("127.0.0.1:{}", port), 1);
    let cfg = dir.join("ironhttp.toml");
    std::fs::write(&cfg, toml).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_ironhttp"))
        .arg("--config")
        .arg(&cfg)
        .env("RUST_LOG", "warn")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("start the proxy binary");
    let t0 = std::time::Instant::now();
    while std::net::TcpStream::connect(("127.0.0.1", port)).is_err() {
        assert!(t0.elapsed() < Duration::from_secs(10), "proxy did not start listening");
        std::thread::sleep(Duration::from_millis(20));
    }
    let url = format!("http://127.0.0.1:{}/upload", port);
    let mut results = Vec::new();
    for args in [vec!["-T".to_string(), big.display().to_string()], vec!["--data-binary".to_string(), format!("@{}", big.display())]] {
        let start = std::time::Instant::now();
        let out = Command::new("curl").args(["-sS", "-v", "--max-time", "20"]).args(&args).arg(&url).output().expect("run curl");
        let elapsed = start.elapsed();
        let stderr = String::from_utf8_lossy(&out.stderr).to_string();
        results.push((args[0].clone(), out.status.success(), String::from_utf8_lossy(&out.stdout).to_string(), stderr, elapsed));
    }
    let _ = child.kill();
    let _ = child.wait();
    let _ = std::fs::remove_dir_all(&dir);
    for (what, ok, body, stderr, elapsed) in &results {
        assert!(ok, "curl {} failed:\n{}", what, stderr);
        assert!(stderr.contains("> Expect: 100-continue"), "curl {} did not send Expect:\n{}", what, stderr);
        assert!(stderr.contains("< HTTP/1.1 100 Continue"), "curl {} did not get the relayed 100:\n{}", what, stderr);
        assert!(stderr.contains("< HTTP/1.1 200 OK"), "curl {}: no final 200:\n{}", what, stderr);
        assert!(stderr.contains(&format!("< x-body-len: {}", size)), "curl {}: upstream body length:\n{}", what, stderr);
        assert_eq!(body, "ok");
        eprintln!("curl {}: {} octets uploaded through the 100-continue path in {:?}", what, size, elapsed);
    }
    let s = seen.lock().unwrap();
    assert_eq!(s.len(), 2);
    assert!(s.iter().all(|x| x.sent_100 && x.body_len == size));
}
