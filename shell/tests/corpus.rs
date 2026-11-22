//! The attack corpus through the whole proxy over real sockets (test code, unverified).
//! Request samples (`*.http`, M3 column of corpus/SAMPLES.md) against a recording upstream;
//! response samples (`*.resp`, M4 table) from a scripted upstream.

mod common;

use std::time::Duration;

use common::*;
use tokio::io::AsyncWriteExt;

fn n_after(s: &str, key: &str) -> Option<usize> {
    let i = s.find(key)? + key.len();
    let d: String = s[i..].chars().take_while(|c| c.is_ascii_digit()).collect();
    d.parse().ok()
}

/// Count of request lines in `raw` (as any strict or lenient back-end would start a request).
fn request_lines(raw: &[u8]) -> usize {
    raw.windows(10).filter(|w| w == b" HTTP/1.1\r").count()
}

/// The first request of `raw` is `GET` or `DELETE` with a non-zero Content-Length (D-104).
fn first_is_get_delete_with_content(raw: &[u8]) -> bool {
    let Some(end) = find(raw, b"\r\n\r\n") else { return false };
    let head = &raw[..end];
    let method = head.split(|&b| b == b' ').next().unwrap_or(b"");
    let cl = head.split(|&b| b == b'\n').skip(1).find_map(|l| {
        let l = l.strip_suffix(b"\r").unwrap_or(l);
        let (n, v) = l.split_at(l.iter().position(|&b| b == b':')?);
        n.eq_ignore_ascii_case(b"content-length").then(|| String::from_utf8_lossy(&v[1..]).trim().parse::<u64>().ok()).flatten()
    });
    (method == b"GET" || method == b"DELETE") && cl.unwrap_or(0) > 0
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn request_corpus_through_the_proxy() {
    let up = Recording::start().await;
    let px = Proxy::start(up.addr).await;
    let (mut n_reject, mut n_forward, mut failures) = (0, 0, Vec::new());
    for (rel, cells) in samples_rows() {
        if !rel.ends_with(".http") {
            continue;
        }
        let expect = cells[5].clone();
        let bytes = std::fs::read(corpus_root().join(&rel)).unwrap();
        let (req0, conn0) = (up.n_requests(), up.n_conns());
        let mut c = Client::connect(px.addr).await;
        c.send(&bytes).await;
        c.s.shutdown().await.unwrap(); // half-close: the proxy answers what it forwarded, then closes
        let mut statuses = Vec::new();
        loop {
            match c.response(false).await {
                Ok(r) => statuses.push(r.status),
                Err(ReadErr::Eof) | Err(ReadErr::Io(_)) => break,
                Err(ReadErr::Timeout) => {
                    statuses.push(0);
                    break;
                }
            }
        }
        // Let the upstream side settle (its connection is closed by the proxy).
        tokio::time::sleep(Duration::from_millis(5)).await;
        let new_reqs = up.n_requests() - req0;
        let new_conns = up.n_conns() - conn0;
        let raw: Vec<u8> = {
            let s = up.seen.lock().unwrap();
            s.raw[conn0..].concat()
        };
        let mut fail = |m: String| failures.push(format!("{}: expected {}: {}", rel, expect, m));
        if new_conns > 1 {
            fail(format!("{} upstream connections", new_conns));
        }
        if expect == "reject" {
            n_reject += 1;
            // The client gets the core's 400, or nothing when the core was still (justifiably)
            // waiting when the stream ended: no complete head (D-017), or a body defect inside
            // the trailer octets a decoder may hold back (D-040; M2 column `reject-body`). The
            // upstream never sees a complete request and at most one request line (a chunked
            // head forwarded before its body failed).
            let may_wait = find(&bytes, b"\r\n\r\n").is_none() || cells[4] == "reject-body";
            if statuses != vec![400] && !(statuses.is_empty() && may_wait) {
                fail(format!("client got {:?}", statuses));
            }
            if new_reqs != 0 {
                fail(format!("upstream received {} complete request(s)", new_reqs));
            }
            if request_lines(&raw) > 1 {
                fail("upstream received a second request line (smuggled)".into());
            }
        } else if let Some(n) = n_after(&expect, "forward(n_requests=") {
            n_forward += 1;
            let mut want = vec![200; n];
            // D-104: after the answer to a GET/DELETE with content the connection closes, so a
            // later refused request (the M3 `+reject`) is never read and gets no 400.
            if expect.ends_with("+reject") && !(n == 1 && first_is_get_delete_with_content(&bytes)) {
                want.push(400);
            }
            if statuses != want {
                fail(format!("client got {:?}, want {:?}", statuses, want));
            }
            if new_reqs != n {
                fail(format!("upstream received {} complete requests", new_reqs));
            }
        }
    }
    assert!(failures.is_empty(), "{} failure(s):\n{}", failures.len(), failures.join("\n"));
    assert!(n_reject >= 200 && n_forward >= 50, "rejects {} forwards {}", n_reject, n_forward);
    eprintln!("request corpus: {} reject samples, {} forward samples, all as expected", n_reject, n_forward);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn response_corpus_through_the_proxy() {
    let mut failures = Vec::new();
    let mut n = 0;
    for (rel, cells) in samples_rows() {
        if !rel.ends_with(".resp") {
            continue;
        }
        n += 1;
        let (method, eos, expect) = (cells[3].clone(), cells[4] == "yes", cells[5].clone());
        let bytes = std::fs::read(corpus_root().join(&rel)).unwrap();
        let up = Scripted::start(bytes, eos).await;
        let px = Proxy::start(up.addr).await;
        let mut c = Client::connect(px.addr).await;
        c.send(format!("{} / HTTP/1.1\r\nHost: x\r\n\r\n", method).as_bytes()).await;
        let head_req = method == "HEAD";
        let got = c.response(head_req).await;
        let mut fail = |m: String| failures.push(format!("{}: expected {}: {}", rel, expect, m));
        match (&got, expect.as_str()) {
            (Ok(r), "502") => {
                if r.status != 502 {
                    fail(format!("status {}", r.status));
                }
                if c.until_eof().await != Ok(Vec::new()) {
                    fail("no close after 502".into());
                }
            }
            (Ok(r), e) if e.starts_with("forward(") => {
                let st = n_after(e, "status=").unwrap() as u16;
                let len = n_after(e, "len=").unwrap();
                if r.status != st || r.body.len() != len || !r.complete {
                    fail(format!("got status {} len {} complete {}", r.status, r.body.len(), r.complete));
                }
                if e.ends_with("+close") || eos {
                    if c.until_eof().await != Ok(Vec::new()) {
                        fail("expected close".into());
                    }
                } else {
                    c.wait = Duration::from_millis(100);
                    if c.until_eof().await != Err(ReadErr::Timeout) {
                        fail("expected the connection to stay open".into());
                    }
                }
            }
            (Ok(r), e) if e.starts_with("abort(") => {
                let st = n_after(e, "status=").unwrap() as u16;
                if r.status != st || r.complete {
                    fail(format!("got status {} complete {}", r.status, r.complete));
                }
            }
            (other, _) => fail(format!("got {:?}", other)),
        }
    }
    assert!(failures.is_empty(), "{} failure(s):\n{}", failures.len(), failures.join("\n"));
    assert!(n >= 50, "{} response samples", n);
    eprintln!("response corpus: {} samples, all as expected", n);
}
