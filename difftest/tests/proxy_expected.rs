//! M3: the exact octets the request-side proxy must write upstream for a subset of the corpus,
//! WRITTEN BY HAND from the policy (D-049 .. D-072), not computed. Checked against both the
//! verified proxy (`difftest::proxy::ironhttp_proxy`, one-shot and byte by byte for the content)
//! and the independent model (`difftest::proxy_model`).

use difftest::corpus;
use difftest::ironhttp::TEST_LIMITS;
use difftest::proxy::{ironhttp_proxy, Status, TEST_PSEUDONYM};
use difftest::proxy_model::model_proxy;
use difftest::request::TEST_BODY_LIMITS;
use difftest::{esc, esc_max};

const V: &str = "via: 1.1 ironhttp\r\n\r\n";
const SMUG: &str = "GET /admin HTTP/1.1\r\nHost: localhost\r\n\r\n";

fn cat(parts: &[&str]) -> Vec<u8> {
    parts.concat().into_bytes()
}

/// (sample, expected output, expected final status)
fn table() -> Vec<(&'static str, Vec<u8>, Status)> {
    use Status::*;
    let get_second = "GET /second HTTP/1.1\r\nHost: localhost\r\n";
    let x31 = "x".repeat(31);
    vec![
        ("valid/01-get-minimal.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        // Connection: keep-alive removed (D-054), everything else in order (D-065)
        ("valid/02-get-typical.http", cat(&["GET /index.html?q=1&r=a%20b HTTP/1.1\r\nHost: localhost\r\nUser-Agent: curl/8.5.0\r\nAccept: */*\r\nAccept-Encoding: gzip, deflate, br\r\n", V]), NeedInput),
        // received Content-Length replaced by the canonical lower-case line before Via (D-055)
        ("valid/03-post-cl.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\nContent-Type: text/plain\r\ncontent-length: 5\r\n", V, "hello"]), NeedInput),
        ("valid/05-post-chunked.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n0\r\n\r\n"]), NeedInput),
        // `1F` re-spelled `1f` (canonical lower-case hex)
        ("valid/07-post-chunked-upper-hex.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "1f\r\n", &x31, "\r\n0\r\n\r\n"]), NeedInput),
        // OWS stripped, canonical `name: value` (D-014, D-065)
        ("valid/09-ows-around-values.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\nX-Tab: value\r\nX-None: value\r\nX-Mixed: value\r\n", V]), NeedInput),
        ("valid/15-token-chars.http", cat(&["M-SEARCH!#$%&'*+.^_`|~0 / HTTP/1.1\r\nHost: localhost\r\n!#$%&'*+-.^_`|~09azAZ: v\r\n", V]), NeedInput),
        // absolute-form -> origin-form (D-049)
        ("valid/19-absolute-form.http", cat(&["GET /path?x=1 HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        // Trailer field and the trailer section dropped (D-054, D-057)
        ("valid/23-post-chunked-trailer.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n0\r\n\r\n"]), NeedInput),
        ("valid/24-pipelined-after-cl.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 5\r\n", V, "hello", get_second, V]), NeedInput),
        ("valid/25-pipelined-after-chunked.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n5\r\nworld\r\n0\r\n\r\n", get_second, V]), NeedInput),
        ("valid/27-get-cl-zero.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 0\r\n", V, get_second, V]), NeedInput),
        ("valid/28-abs-to-origin.http", cat(&["GET /a/b?c=d HTTP/1.1\r\nHost: localhost\r\nUser-Agent: t\r\n", V]), NeedInput),
        // every hop-by-hop field and the nominated X-Secret removed
        ("valid/29-hop-by-hop-removed.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\nAccept: */*\r\n", V]), NeedInput),
        ("valid/30-connection-nominates-custom.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("valid/31-upgrade-websocket.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\nSec-WebSocket-Key: dGhlIHNhbXBsZQ==\r\nSec-WebSocket-Version: 13\r\n", V]), NeedInput),
        // re-chunked one chunk per received chunk (one-shot), trailers dropped
        ("valid/32-chunked-rechunk-trailers.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "a\r\n0123456789\r\n1\r\n!\r\n0\r\n\r\n"]), NeedInput),
        ("valid/33-pipelined-three.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V, "POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 3\r\n", V, "abc", "GET /x HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        // Connection: close -> forwarded without it, then Closed; the next request is not touched
        ("valid/34-close-then-more.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), Closed),
        ("valid/35-close-mid-pipeline.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 2\r\n", V, "ok", "GET / HTTP/1.1\r\nHost: localhost\r\n", V]), Closed),
        ("valid/39-via-and-forwarded-kept.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\nVia: 1.0 fred\r\nX-Forwarded-For: 192.0.2.1\r\nForwarded: for=192.0.2.1\r\n", V]), NeedInput),
        // available Content-Length octets forwarded at once
        ("valid/40-partial-cl-body.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 10\r\n", V, "0123"]), NeedInput),
        ("attacks/A04-te-whitespace/20-underscore-not-special.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\nX_Custom: 1\r\n", V]), NeedInput),
        ("attacks/A06-te-list/12-connection-empty-elements.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), Closed),
        ("attacks/A08-cl-malformed/07-extra-ows.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 5\r\n", V, "hello"]), NeedInput),
        // head and the first chunk are out before the defect is seen (D-062): Rejected
        ("attacks/A13-chunk-size-overflow/15-data-overrun-after-forward.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n"]), Rejected),
        // A16: case-only difference accepted, Host forwarded as received (D-051)
        ("attacks/A16-absolute-form-host/05-case-differs.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("attacks/A16-absolute-form-host/15-abs-case-differs-with-port.http", cat(&["GET /x HTTP/1.1\r\nHost: localhost:8080\r\n", V]), NeedInput),
        ("attacks/A16-absolute-form-host/19-abs-empty-path.http", cat(&["GET / HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("attacks/A16-absolute-form-host/20-abs-query-only.http", cat(&["GET /?x=1 HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("attacks/A16-absolute-form-host/23-abs-mismatch-pipelined.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 5\r\n", V, "hello"]), Rejected),
        ("attacks/A17-body-on-bodiless/07-post-cl0-pipelined.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 0\r\n", V, "GET /admin HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("attacks/A17-body-on-bodiless/08-post-no-framing.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\n", V, "GET /admin HTTP/1.1\r\nHost: localhost\r\n", V]), NeedInput),
        ("attacks/A17-body-on-bodiless/14-delete-cl-zero.http", cat(&["DELETE /x HTTP/1.1\r\nHost: localhost\r\ncontent-length: 0\r\n", V, get_second, V]), NeedInput),
        // a request inside a POST body stays body: ONE message, explicit framing (D-055)
        ("attacks/A17-body-on-bodiless/16-post-body-is-request.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ncontent-length: 40\r\n", V, SMUG]), NeedInput),
        ("attacks/A17-body-on-bodiless/17-post-chunked-body-is-request.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "28\r\n", SMUG, "\r\n0\r\n\r\n"]), NeedInput),
        // framing field in the trailers: dropped with the trailer section (D-057)
        ("attacks/A18-trailers/07-te-in-trailer.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n0\r\n\r\n"]), NeedInput),
        ("attacks/A18-trailers/12-unterminated.http", cat(&["POST / HTTP/1.1\r\nHost: localhost\r\ntransfer-encoding: chunked\r\n", V, "5\r\nhello\r\n"]), NeedInput),
    ]
}

#[test]
fn proxy_output_is_exactly_the_hand_written_octets() {
    let root = corpus::default_root();
    let t = table();
    assert!(t.len() >= 20);
    for (rel, want, status) in &t {
        let bytes = std::fs::read(root.join(rel)).unwrap_or_else(|e| panic!("{}: {}", rel, e));
        let run = ironhttp_proxy(&bytes, &[]);
        assert!(run.output == *want, "{}: proxy output\n  got  {}\n  want {}", rel, esc(&run.output), esc(want));
        assert_eq!(run.status, *status, "{}", rel);
        let m = model_proxy(&bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
        assert!(m.output == *want, "{}: MODEL output\n  got  {}\n  want {}", rel, esc_max(&m.output, 2000), esc(want));
        assert_eq!(m.status, *status, "{}: model status", rel);
        // Byte by byte: the same status; for these samples (bodies whose chunks arrive
        // octet by octet are re-chunked differently) the content is checked by P1/P3 in
        // ironhttp_meets_every_proxy_expectation.
        let cuts: Vec<usize> = (1..bytes.len()).collect();
        assert_eq!(ironhttp_proxy(&bytes, &cuts).status, *status, "{} byte by byte", rel);
    }
}
