//! Load test (ignored by default; run with scripts/load.sh or
//! `cargo test --release -p ironhttp-shell --test load -- --ignored --nocapture`).
//!
//! IRONHTTP_LOAD_CONNS (default 200) concurrent client connections, each sending
//! IRONHTTP_LOAD_REQS (default 200) keep-alive requests one after the other, through the shell to
//! an in-process upstream that echoes `x-req-id`. Every response must carry the id of its own
//! request (pairing), and every response must arrive. Reports throughput and latency percentiles.

mod common;

use std::time::{Duration, Instant};

use common::*;

fn env_usize(k: &str, d: usize) -> usize {
    std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

#[tokio::test(flavor = "multi_thread")]
#[ignore]
async fn load_keep_alive_pairing() {
    let conns = env_usize("IRONHTTP_LOAD_CONNS", 200);
    let reqs = env_usize("IRONHTTP_LOAD_REQS", 200);
    let up = Recording::start_opts(false).await;
    let t = Timeouts { io_ms: 30_000, header_ms: 30_000, idle_ms: 30_000, ..T_DEFAULT };
    let px = Proxy::start_with(up.addr, &t, conns + 10).await;
    let start = Instant::now();
    let mut tasks = Vec::new();
    for ci in 0..conns {
        let addr = px.addr;
        tasks.push(tokio::spawn(async move {
            let mut c = Client::connect(addr).await;
            c.wait = Duration::from_secs(30);
            let mut lat = Vec::with_capacity(reqs);
            let mut mismatches = 0usize;
            for ri in 0..reqs {
                let id = format!("{}-{}", ci, ri);
                // Alternate GET and a small POST.
                let req = if ri % 2 == 0 {
                    format!("GET /load/{} HTTP/1.1\r\nHost: x\r\nx-req-id: {}\r\n\r\n", ri, id)
                } else {
                    format!("POST /load/{} HTTP/1.1\r\nHost: x\r\nx-req-id: {}\r\nContent-Length: 16\r\n\r\n0123456789abcdef", ri, id)
                };
                let t0 = Instant::now();
                c.send(req.as_bytes()).await;
                let r = c.response(false).await.expect("response");
                lat.push(t0.elapsed());
                if r.status != 200 || r.header("x-req-id") != Some(id.as_str()) || !r.complete {
                    mismatches += 1;
                }
            }
            (lat, mismatches)
        }));
    }
    let mut all = Vec::with_capacity(conns * reqs);
    let mut mismatches = 0;
    for t in tasks {
        let (l, m) = t.await.unwrap();
        all.extend(l);
        mismatches += m;
    }
    let elapsed = start.elapsed();
    all.sort();
    let pct = |p: f64| all[((all.len() as f64 * p) as usize).min(all.len() - 1)];
    let total = all.len();
    println!(
        "LOAD: {} conns x {} reqs = {} responses in {:.2}s: {:.0} req/s, p50 {:.2} ms, p99 {:.2} ms, max {:.2} ms, mismatched {}, upstream conns {}",
        conns,
        reqs,
        total,
        elapsed.as_secs_f64(),
        total as f64 / elapsed.as_secs_f64(),
        pct(0.50).as_secs_f64() * 1e3,
        pct(0.99).as_secs_f64() * 1e3,
        all[total - 1].as_secs_f64() * 1e3,
        mismatches,
        up.n_conns()
    );
    assert_eq!(total, conns * reqs);
    assert_eq!(mismatches, 0, "every response pairs with its request");
    assert_eq!(up.n_conns(), conns, "exactly one upstream connection per client connection (S-1)");
}
