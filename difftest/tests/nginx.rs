//! Tests that need the nginx reference. They are skipped (and pass) unless the environment
//! variable IRONHTTP_NGINX_ADDR points at the instance started by scripts/difftest.sh.

use difftest::corpus::{self, Expect};
use difftest::nginx_ref::{Nginx, ADDR_ENV};
use difftest::{HeadParser, Verdict};

fn nginx() -> Option<Nginx> {
    let n = Nginx::from_env();
    if n.is_none() {
        eprintln!("SKIPPED: {} not set (run scripts/difftest.sh)", ADDR_ENV);
    }
    n
}

#[test]
fn nginx_adapter_basics() {
    let Some(n) = nginx() else { return };
    assert_eq!(
        n.parse(b"GET /x?y=1 HTTP/1.1\r\nHost: localhost\r\n\r\n"),
        Verdict::Accept { method: b"GET".to_vec(), target: b"/x?y=1".to_vec(), headers: vec![] }
    );
    assert_eq!(n.parse(b"GET / HTTP/1.1\r\nHost : localhost\r\n\r\n"), Verdict::Reject);
    assert_eq!(n.parse(b"GET / HTTP/1.1\r\nHost: localhost\r\n"), Verdict::Incomplete);
    let o = n.observe(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\nGET /2 HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert_eq!(o.note, "200,200");
}

/// nginx must at least accept the plainly valid samples, except for documented quirks.
#[test]
fn nginx_on_valid_samples() {
    let Some(n) = nginx() else { return };
    // Documented in docs/TESTING.md ("nginx").
    const QUIRKS: &[&str] = &[
        "valid/08-post-chunked-ows.http",  // 501: TE value compared before trailing OWS is removed
        "valid/15-token-chars.http",       // 400: method must be [A-Z_]+
        "valid/17-options-asterisk.http",  // 400: asterisk-form is not accepted
        "valid/18-connect-authority.http", // 400: authority-form / CONNECT is not accepted
        "valid/20-lowercase-method.http",  // 400: method must be upper case
        "valid/36-trace.http",             // 405: TRACE is not allowed
        "valid/42-connect-lowercase.http", // 400: method must be upper case
    ];
    let mut wrong = Vec::new();
    for s in corpus::load(&corpus::default_root()).unwrap().iter().filter(|s| s.class == "valid") {
        let accepted = n.parse(&s.bytes).is_accept();
        if accepted == QUIRKS.contains(&s.rel.as_str()) {
            wrong.push(format!("{} accepted={}", s.rel, accepted));
        }
    }
    assert!(wrong.is_empty(), "nginx quirk list out of date: {:?}", wrong);
}

/// Every sample gets *some* verdict (the instance stays up, nothing times out).
#[test]
fn nginx_answers_every_sample() {
    let Some(n) = nginx() else { return };
    for s in corpus::load(&corpus::default_root()).unwrap() {
        let v = n.parse(&s.bytes);
        assert_ne!(v, Verdict::Unavailable, "{}", s.rel);
        if s.expect == Expect::HeadOk && s.class == "valid" {
            assert_ne!(v, Verdict::Incomplete, "{}", s.rel);
        }
    }
}

/// M2: the proxying front reports the body length nginx framed and every request it served.
/// Pins the framing quirks the M2 triage relies on (docs/TESTING.md "nginx").
#[test]
fn nginx_body_adapter_and_framing_quirks() {
    use difftest::reqdiff::RefVerdict;
    let Some(n) = Nginx::body_from_env() else {
        eprintln!("SKIPPED: {} not set (run scripts/difftest.sh)", difftest::nginx_ref::BODY_ADDR_ENV);
        return;
    };
    let root = corpus::default_root();
    let obs = |rel: &str| n.observe_request(&std::fs::read(root.join(rel)).unwrap());
    let o = obs("valid/24-pipelined-after-cl.http");
    assert_eq!((o.first, o.requests), (RefVerdict::Accept { body_len: Some(5) }, 2), "{}", o.note);
    let o = obs("attacks/A17-body-on-bodiless/01-get-cl-smuggle.http");
    assert_eq!((o.first, o.requests), (RefVerdict::Accept { body_len: Some(40) }, 1), "{}", o.note);
    // Quirks: malformed trailers are skipped; the request after a `0 CRLF` without the empty
    // line is swallowed as trailer lines; bare LF in chunk framing is accepted.
    for rel in ["attacks/A18-trailers/01-space-before-colon.http", "attacks/A18-trailers/06-missing-final-crlf.http", "attacks/A11-bare-lf-cr/14-chunk-size-lf.http"] {
        let o = obs(rel);
        assert_eq!((o.first, o.requests), (RefVerdict::Accept { body_len: Some(5) }, 1), "{}: {}", rel, o.note);
    }
}

/// M3, P2 with nginx: the proxy's OUTPUT for every corpus sample, sent to nginx (proxying
/// front + echo back-end), is read as exactly the forwarded requests with the same body
/// lengths. nginx may refuse a forwarded request only for its own documented strictness
/// (method not `[A-Z_]+`, a line over its 8 kB header buffer), and then reads nothing more.
#[test]
fn nginx_rereads_proxy_output_of_every_sample() {
    use difftest::ironhttp::TEST_LIMITS;
    use difftest::proxy_invariants::{ProxyChecker, ProxyStats};
    use difftest::request::TEST_BODY_LIMITS;
    let Some(n) = Nginx::body_from_env() else {
        eprintln!("SKIPPED: {} not set (run scripts/difftest.sh)", difftest::nginx_ref::BODY_ADDR_ENV);
        return;
    };
    let c = ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS);
    let mut st = ProxyStats::default();
    let mut refused = Vec::new();
    for s in corpus::load(&corpus::default_root()).unwrap() {
        let r = c.check(&s.bytes, 0, &mut st, None, Some(&n)).unwrap_or_else(|e| panic!("{}: {}", s.rel, e));
        for (_, g, _) in r {
            assert!(g.starts_with("method not [A-Z_]+") || g.starts_with("line > 8 kB"), "{}: {}", s.rel, g);
            refused.push(s.rel.clone());
        }
    }
    assert!(st.reread_nginx > 50, "{:?}", st);
    eprintln!("nginx re-read {} outputs; refused (documented strictness): {:?}", st.reread_nginx, refused);
}

// ---------------------------------------------------------------- M4: nginx as the upstream

/// The whole proxy (verified connection core + the test shell of difftest::conn) in front of
/// nginx on real sockets: 120 client connections, 1-5 requests each (every third one
/// pipelined), over 350 requests in total; see difftest/src/nginx_conn.rs for the checks.
#[test]
fn m4_whole_proxy_with_nginx_upstream() {
    use difftest::nginx_conn::{addr_from_env, check_run, nginx_limits, request, run_connection, CONN_ADDR_ENV};
    let Some(addr) = addr_from_env() else {
        eprintln!("SKIPPED: {} not set (run scripts/difftest.sh)", CONN_ADDR_ENV);
        return;
    };
    let l = nginx_limits();
    let (mut sent, mut answered, mut keepalive_conns) = (0, 0, 0);
    let mut framings: std::collections::BTreeMap<String, usize> = Default::default();
    let mut i = 0;
    let mut failures = Vec::new();
    for c in 0..120 {
        let k = 1 + c % 5;
        let reqs: Vec<Vec<u8>> = (0..k).map(|j| request(i + j * 11)).collect();
        i += 1;
        sent += k;
        let r = run_connection(addr, &reqs, c % 3 == 0, &l).expect("connect to nginx");
        match check_run(addr, &reqs, &r, &l) {
            Ok(fs) => {
                let n = fs.len();
                for f in fs {
                    *framings.entry(format!("{:?}", f)).or_insert(0) += 1;
                }
                answered += n;
                if n >= 2 {
                    keepalive_conns += 1;
                }
            }
            Err(e) => failures.push(format!("connection {} (pipelined {}): {}", c, c % 3 == 0, e)),
        }
    }
    eprintln!("M4 nginx: {} requests sent on 120 connections, {} answers forwarded and checked, {} connections with >= 2 exchanges; upstream framings {:?}", sent, answered, keepalive_conns, framings);
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n\n"));
    assert!(sent >= 350 && answered >= 200 && keepalive_conns >= 30, "too little coverage: {} {} {}", sent, answered, keepalive_conns);
    for f in ["NoBody", "Chunked", "UntilClose"] {
        assert!(framings.keys().any(|k| k.starts_with(f)), "no {} response seen: {:?}", f, framings);
    }
}

/// With the test response content limit (8192) the 200 kB static file is refused with 502
/// (D-027 applied to responses, D-076/D-080), and the client never sees a partial body.
#[test]
fn m4_nginx_response_over_content_limit_is_502() {
    use difftest::conn::TEST_CONN;
    use difftest::nginx_conn::{addr_from_env, run_connection};
    let Some(addr) = addr_from_env() else { return };
    let r = run_connection(addr, &[b"GET /static/big.txt HTTP/1.1\r\nHost: localhost\r\n\r\n".to_vec()], false, &TEST_CONN).unwrap();
    assert!(r.h.violations.is_empty() && r.h.closed);
    assert_eq!(r.h.co, difftest::resp_model::error_response(502));
    // close-delimited over the limit: head forwarded, then the connection closes incomplete
    let r = run_connection(addr, &[b"GET /until/big.txt HTTP/1.1\r\nHost: localhost\r\nAccept-Encoding: gzip\r\n\r\n".to_vec()], false, &TEST_CONN).unwrap();
    assert!(r.h.violations.is_empty() && r.h.closed);
    let rd = difftest::resp_model::read_client(&r.h.co, &[b"GET".to_vec()]).unwrap();
    // gzip of the big file is about 10.6 kB > 8192: what was forwarded while within the limit
    // stays an INCOMPLETE chunked response (no last chunk), never a complete truncated one.
    let a = &rd.answers[0];
    assert!(!a.complete && a.content.len() <= 8192, "complete {} len {}", a.complete, a.content.len());
}
