//! M4 connection-level scenarios: the verified `Conn` driven by the test shell of
//! `difftest::conn` (S-10, S-11, S-14, S-15), one test per attack of docs/M4_ADVERSARIAL_REVIEW.md
//! and per connection event of D-085..D-090, each asserting the EXACT octets the client receives,
//! what went upstream, and whether the connection closed.

use difftest::conn::{Ev, Harness, TEST_CONN, TINY_CONN};
use difftest::connrun::{conn_property, read_upstream, ConnStats};
use difftest::esc;
use difftest::resp_model::read_client;

const GET: &[u8] = b"GET / HTTP/1.1\r\nHost: a\r\n\r\n";
const GET_FWD: &[u8] = b"GET / HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\n";
const E400: &[u8] = b"HTTP/1.1 400 Bad Request\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";
const E502: &[u8] = b"HTTP/1.1 502 Bad Gateway\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";

fn h() -> Harness {
    Harness::new(&TEST_CONN)
}

fn cat(parts: &[&[u8]]) -> Vec<u8> {
    parts.concat()
}

#[track_caller]
fn assert_bytes(got: &[u8], want: &[u8]) {
    assert!(got == want, "\n got  {}\n want {}", esc(got), esc(want));
}

#[track_caller]
fn clean(h: &Harness) {
    assert!(h.violations.is_empty(), "harness violations: {:?}", h.violations);
}

/// After close the core must ignore everything (S-9 says the shell never calls again).
#[track_caller]
fn closed_for_good(mut h: Harness) {
    assert!(h.closed);
    let (u, c) = (h.uo.len(), h.co.len());
    h.probe_after_close();
    clean(&h);
    assert_eq!((h.uo.len(), h.co.len()), (u, c));
}

// ---------------------------------------------------------------- F1 (D-094)

#[test]
fn f1_no_400_for_a_forwarded_request_get() {
    let mut h = h();
    // the complete request and garbage in ONE read (the review's counterexample is a lone
    // NUL, on which the head parser waits for CRLF CRLF, D-017: see the end of this test)
    h.client(&cat(&[GET, b"\x00\r\n\r\n"]));
    clean(&h);
    assert_bytes(&h.uo, GET_FWD);
    assert!(h.co.is_empty(), "nothing may be written to the client before the answer: {}", esc(&h.co));
    assert!(!h.closed && !h.want, "awaiting the answer");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi");
    clean(&h);
    // the answer first, then the 400 for the garbage (which was never forwarded)
    assert_bytes(&h.co, &cat(&[b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\nhi", E400]));
    assert_bytes(&h.uo, GET_FWD);
    closed_for_good(h);
    // the exact counterexample of the review: GET + NUL
    let mut h = Harness::new(&TEST_CONN);
    h.client(&cat(&[GET, b"\x00"]));
    assert!(h.co.is_empty() && !h.closed);
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\nhi");
    assert!(!h.closed && h.want, "the NUL is offered again and waited on (D-017)");
}

#[test]
fn f1_no_400_for_a_forwarded_request_post_body_then_garbage() {
    let mut h = h();
    h.client(b"POST /p HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabcGARBAGE\x00\r\n\r\n");
    clean(&h);
    assert_bytes(&h.uo, b"POST /p HTTP/1.1\r\nHost: a\r\ncontent-length: 3\r\nvia: 1.1 ironhttp\r\n\r\nabc");
    assert!(h.co.is_empty() && !h.closed);
    h.upstream(b"HTTP/1.1 201 Created\r\nContent-Length: 0\r\n\r\n");
    assert_bytes(&h.co, &cat(&[b"HTTP/1.1 201 Created\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n", E400]));
    closed_for_good(h);
}

#[test]
fn f1_400_while_body_in_progress_is_allowed() {
    // D-094: a 400 for the request in progress (chunked body refused) is allowed; the upstream
    // holds an incomplete request and the connection closes.
    let mut h = h();
    h.client(b"POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n");
    assert!(!h.closed && h.want);
    h.client(b"zz\r\n");
    clean(&h);
    assert_bytes(&h.co, E400);
    let up = read_upstream(&h.uo).unwrap();
    assert_eq!(up.len(), 1);
    assert!(!up[0].complete, "the chunked request was not completed upstream");
    closed_for_good(h);
}

// ---------------------------------------------------------------- F2 (D-095)

#[test]
fn f2_case_variants_of_bodiless_methods_are_refused() {
    for m in [&b"head"[..], b"Head", b"hEAD", b"get", b"Get", b"delete", b"DELETe"] {
        let mut h = h();
        h.client(&cat(&[m, b" / HTTP/1.1\r\nHost: a\r\n\r\n"]));
        clean(&h);
        assert!(h.uo.is_empty(), "{} forwarded", esc(m));
        assert_bytes(&h.co, E400);
        closed_for_good(h);
    }
}

#[test]
fn f2_head_exact_keeps_content_length_and_no_body() {
    let mut h = h();
    h.client(&cat(&[b"HEAD / HTTP/1.1\r\nHost: a\r\n\r\n", GET]));
    assert_bytes(&h.uo, b"HEAD / HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\n");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n");
    clean(&h);
    // the HEAD answer has no body; the pipelined GET is forwarded only now (D-087)
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert_bytes(&h.uo, &cat(&[b"HEAD / HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\n", GET_FWD]));
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello");
    let r = read_client(&h.co, &[b"HEAD".to_vec(), b"GET".to_vec()]).unwrap();
    assert_eq!(r.answers.len(), 2);
    assert_eq!(r.answers[1].content, b"hello");
    assert!(!h.closed && h.want);
}

// ---------------------------------------------------------------- F3 (S-14, S-15)

#[test]
fn f3_close_delimited_body_in_the_same_read_is_drained_before_eof() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBB");
    h.upstream_eof();
    clean(&h);
    assert_bytes(
        &h.co,
        b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\ntransfer-encoding: chunked\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\n4\r\nBBBB\r\n0\r\n\r\n",
    );
    closed_for_good(h);
}

/// Documents WHY S-14 / S-15 are needed: a shell that makes one step per read and then
/// reports the end of stream with octets still buffered gets a complete, truncated response.
/// (Allowed by the contract, review F3; it is the shell's obligation not to do this.)
#[test]
fn f3_non_draining_shell_truncates_close_delimited_body() {
    let mut h = h();
    h.client(GET);
    let r = h.step_raw(Ev::U, b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBB");
    assert_eq!(r.consumed, 29, "one action per step: only the head");
    let r = h.step_raw(Ev::UE, b"");
    assert!(r.close);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\ntransfer-encoding: chunked\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\n0\r\n\r\n");
}

#[test]
fn f3_head_and_body_split_anywhere() {
    let up = b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBBCCCC";
    for cut in 1..up.len() {
        let mut h = h();
        h.client(GET);
        h.upstream(&up[..cut]);
        h.upstream(&up[cut..]);
        h.upstream_eof();
        clean(&h);
        let r = read_client(&h.co, &[b"GET".to_vec()]).unwrap();
        assert_eq!(r.answers.len(), 1);
        assert!(r.answers[0].complete && r.answers[0].canonical);
        assert_eq!(r.answers[0].content, b"BBBBCCCC", "cut {}", cut);
        assert!(h.closed);
    }
}

// ---------------------------------------------------------------- F4 (D-088, D-096)

#[test]
fn f4_early_answer_completes_before_request_closes() {
    let mut h = h();
    h.client(b"POST /up HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc");
    assert_bytes(&h.uo, b"POST /up HTTP/1.1\r\nHost: a\r\ncontent-length: 10\r\nvia: 1.1 ironhttp\r\n\r\nabc");
    assert!(h.want, "request in progress: the client is read");
    h.upstream(b"HTTP/1.1 413 Payload Too Large\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    // forwarded without "connection: close" (unknown when the head was written), then close
    assert_bytes(&h.co, b"HTTP/1.1 413 Payload Too Large\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn f4_early_final_head_then_request_completes_still_closes() {
    let mut h = h();
    h.client(b"POST /up HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\n\r\nab");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nxy");
    assert!(!h.closed);
    // the rest of the body, plus a pipelined request
    h.client(&cat(&[b"cd", GET]));
    assert!(!h.closed);
    h.upstream(b"zw");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 4\r\nvia: 1.1 ironhttp\r\n\r\nxyzw");
    // D-096: closes, and the pipelined GET never reaches this upstream connection
    assert_bytes(&h.uo, b"POST /up HTTP/1.1\r\nHost: a\r\ncontent-length: 4\r\nvia: 1.1 ironhttp\r\n\r\nabcd");
    closed_for_good(h);
}

#[test]
fn f4_normal_order_keeps_the_connection() {
    let mut h = h();
    h.client(b"POST /up HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\n\r\nabcd");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
    clean(&h);
    assert!(!h.closed && h.want);
}

// ---------------------------------------------------------------- unsolicited upstream data (D-089)

#[test]
fn unsolicited_upstream_data_on_an_idle_connection_closes() {
    let mut h = h();
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert!(h.co.is_empty() && h.uo.is_empty());
    closed_for_good(h);
}

#[test]
fn unsolicited_upstream_data_after_an_answer_closes() {
    let mut h = h();
    h.client(&cat(&[GET, GET]));
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nxHTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 1\r\nvia: 1.1 ironhttp\r\n\r\nx");
    assert_bytes(&h.uo, GET_FWD); // the second GET is never forwarded
    closed_for_good(h);
}

#[test]
fn unsolicited_data_after_an_idle_answer_later_closes() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 204 No Content\r\n\r\n");
    assert!(!h.closed);
    h.upstream(b"\r\n"); // even a lone CRLF (D-089 (b))
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 204 No Content\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

// ---------------------------------------------------------------- 1xx (D-081, D-083)

#[test]
fn interims_then_final_keep_alive() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx");
    clean(&h);
    assert_bytes(
        &h.co,
        b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\nvia: 1.1 ironhttp\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 1\r\nvia: 1.1 ironhttp\r\n\r\nx",
    );
    assert!(!h.closed && h.want);
    h.client(GET);
    assert_bytes(&h.uo, &cat(&[GET_FWD, GET_FWD]));
}

#[test]
fn interims_split_byte_by_byte() {
    let up: &[u8] = b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\nX-T: 1\r\n\r\n";
    let mut h = h();
    h.client(GET);
    for b in up.chunks(1) {
        h.upstream(b);
    }
    clean(&h);
    let r = read_client(&h.co, &[b"GET".to_vec()]).unwrap();
    assert_eq!(r.answers.len(), 1);
    assert_eq!(r.answers[0].interims, vec![b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\n".to_vec()]);
    assert_eq!(r.answers[0].content, b"abcde");
    assert!(r.answers[0].complete && r.answers[0].canonical, "trailers dropped (D-082), canonical chunks");
    assert!(!h.closed);
}

#[test]
fn too_many_interims_502_after_the_forwarded_ones() {
    let mut h = h(); // max_interim 3
    h.client(GET);
    let i = b"HTTP/1.1 100 Continue\r\n\r\n";
    h.upstream(&cat(&[i, i, i, i, b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"]));
    clean(&h);
    let fi: &[u8] = b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\n";
    assert_bytes(&h.co, &cat(&[fi, fi, fi, E502]));
    closed_for_good(h);
}

#[test]
fn switching_protocols_is_502() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, E502);
    closed_for_good(h);
}

// ---------------------------------------------------------------- HEAD / 204 / 304 with a body

#[test]
fn head_response_with_body_octets_closes() {
    let mut h = h();
    h.client(&cat(&[b"HEAD / HTTP/1.1\r\nHost: a\r\n\r\n", GET]));
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert_bytes(&h.uo, b"HEAD / HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn no_content_with_body_octets_closes() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 204 No Content\r\n\r\nabc");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 204 No Content\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn not_modified_with_body_octets_closes() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 304 Not Modified\r\nETag: \"x\"\r\nContent-Length: 100\r\n\r\nabc");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 304 Not Modified\r\nETag: \"x\"\r\ncontent-length: 100\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn no_content_with_content_length_zero_forwarded_without_it() {
    // D-106 (amends D-077): exactly "Content-Length: 0" on a 204 is accepted and removed; the
    // connection stays open.
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nX-A: 1\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 204 No Content\r\nX-A: 1\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert!(!h.closed);
    h.client(GET);
    assert_bytes(&h.uo, &cat(&[GET_FWD, GET_FWD]));
    clean(&h);
}

#[test]
fn no_content_with_other_framing_is_502() {
    // D-106 keeps every other framing line on a 204 (and any on a 1xx) refused
    for up in [
        &b"HTTP/1.1 204 No Content\r\nContent-Length: 1\r\n\r\nx"[..],
        b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nContent-Length: 0\r\n\r\n",
        b"HTTP/1.1 204 No Content\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        b"HTTP/1.1 100 Continue\r\nContent-Length: 0\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n",
    ] {
        let mut h = h();
        h.client(GET);
        h.upstream(up);
        assert_bytes(&h.co, E502);
        closed_for_good(h);
    }
}

// ---------------------------------------------------------------- client compatibility (D-103 .. D-105)

const E417: &[u8] = b"HTTP/1.1 417 Expectation Failed\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";

#[test]
fn get_with_content_closes_after_answer() {
    // D-104: GET with Content-Length content is forwarded; after its answer both connections
    // close, and the pipelined request after it is never forwarded.
    let mut h = h();
    h.client(b"GET /s HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhelloGET / HTTP/1.1\r\nHost: a\r\n\r\n");
    assert_bytes(&h.uo, b"GET /s HTTP/1.1\r\nHost: a\r\ncontent-length: 5\r\nvia: 1.1 ironhttp\r\n\r\nhello");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\nok");
    assert_bytes(&h.uo, b"GET /s HTTP/1.1\r\nHost: a\r\ncontent-length: 5\r\nvia: 1.1 ironhttp\r\n\r\nhello");
    closed_for_good(h);
}

#[test]
fn delete_with_content_length_zero_keeps_the_connection() {
    let mut h = h();
    h.client(b"DELETE /x HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n");
    h.upstream(b"HTTP/1.1 204 No Content\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 204 No Content\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert!(!h.closed);
}

#[test]
fn chunked_get_is_400() {
    let mut h = h();
    h.client(b"GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n");
    assert_bytes(&h.co, E400);
    assert!(h.uo.is_empty());
    closed_for_good(h);
}

#[test]
fn expect_other_than_100_continue_is_417() {
    // D-105, contract (iv): 417 is required for a refused head with any other Expect.
    for req in [
        &b"POST / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\nContent-Length: 1\r\n\r\nx"[..],
        b"GET / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\n\r\n",
        b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue, foo\r\nContent-Length: 1\r\n\r\nx",
        b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\nx",
        // refused for another reason too (TRACE): still 417
        b"TRACE / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\n\r\n",
    ] {
        let mut h = h();
        h.client(req);
        assert_bytes(&h.co, E417);
        assert!(h.uo.is_empty());
        closed_for_good(h);
    }
    // after a complete exchange, too
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    h.client(b"GET / HTTP/1.1\r\nHost: a\r\nExpect: x\r\n\r\n");
    assert_bytes(&h.co, &cat(&[b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n", E417]));
    closed_for_good(h);
}

#[test]
fn expect_100_continue_without_content_is_400() {
    let mut h = h();
    h.client(b"GET / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\n\r\n");
    assert_bytes(&h.co, E400);
    closed_for_good(h);
}

#[test]
fn expect_100_continue_relays_the_upstream_interim() {
    // D-105: the head is forwarded at once (with Expect), the upstream's 100 reaches the client
    // while the body is still outstanding, then the body and the final answer.
    let mut h = h();
    let fwd = b"POST /up HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\ncontent-length: 5\r\nvia: 1.1 ironhttp\r\n\r\n";
    h.client(b"POST /up HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n");
    assert_bytes(&h.uo, fwd);
    h.upstream(b"HTTP/1.1 100 Continue\r\n\r\n");
    assert_bytes(&h.co, b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert!(h.want, "the client is read while the body is outstanding");
    h.client(b"hello");
    assert_bytes(&h.uo, &cat(&[fwd, b"hello"]));
    h.upstream(b"HTTP/1.1 201 Created\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\nHTTP/1.1 201 Created\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n");
    assert!(!h.closed);
}

#[test]
fn expect_100_continue_early_final_answer_closes() {
    // The upstream refuses before the body (417 / 401 / 413): the answer is forwarded and,
    // as the request is still in progress, both connections close (D-088, D-096).
    let mut h = h();
    h.client(b"POST /up HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n");
    h.upstream(b"HTTP/1.1 413 Content Too Large\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 413 Content Too Large\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn target_brackets_and_braces_forwarded_unchanged() {
    // D-103
    let mut h = h();
    h.client(b"GET /?a[]=1&b={x}|^`\"<>\\ HTTP/1.1\r\nHost: a\r\n\r\n");
    assert_bytes(&h.uo, b"GET /?a[]=1&b={x}|^`\"<>\\ HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\n");
    let mut h2 = Harness::new(&TEST_CONN);
    h2.client(b"GET /a#b HTTP/1.1\r\nHost: a\r\n\r\n");
    assert_bytes(&h2.co, E400);
}

// ---------------------------------------------------------------- ends of stream (D-090)

#[test]
fn upstream_eof_inside_content_length_body() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nabcd");
    h.upstream_eof();
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 10\r\nvia: 1.1 ironhttp\r\n\r\nabcd");
    let r = read_client(&h.co, &[b"GET".to_vec()]).unwrap();
    assert!(!r.answers[0].complete, "the client sees it incomplete");
    closed_for_good(h);
}

#[test]
fn upstream_eof_inside_chunked_body() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nabcd\r\n");
    h.upstream_eof();
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\nvia: 1.1 ironhttp\r\n\r\n4\r\nabcd\r\n");
    assert!(!read_client(&h.co, &[b"GET".to_vec()]).unwrap().answers[0].complete);
    closed_for_good(h);
}

#[test]
fn upstream_eof_before_the_head_is_502() {
    for up in [&b""[..], b"HTTP/1.1 200 OK\r\nContent-Le"] {
        let mut h = h();
        h.client(GET);
        h.upstream(up);
        h.upstream_eof();
        clean(&h);
        assert_bytes(&h.co, E502);
        closed_for_good(h);
    }
}

#[test]
fn upstream_eof_while_idle_closes_silently() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    h.upstream_eof();
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn client_eof_mid_request_closes_without_response() {
    let mut h = h();
    h.client(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc");
    h.client_eof();
    clean(&h);
    assert!(h.co.is_empty());
    assert!(!read_upstream(&h.uo).unwrap()[0].complete);
    closed_for_good(h);
}

#[test]
fn client_eof_mid_head_closes_without_response() {
    let mut h = h();
    h.client(b"GET / HTTP/1.1\r\nHost:");
    h.client_eof();
    clean(&h);
    assert!(h.co.is_empty() && h.uo.is_empty());
    closed_for_good(h);
}

#[test]
fn client_half_close_while_awaiting_still_gets_the_answer() {
    let mut h = h();
    h.client(GET);
    h.client_eof();
    assert!(!h.closed, "RFC 9112 §9.6: a half-close does not end interest in the response");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\nok");
    closed_for_good(h);
}

// ---------------------------------------------------------------- 502 on a bad upstream head

#[test]
fn bad_upstream_heads_are_502() {
    let bad: &[&[u8]] = &[
        b"HTTP/1.0 200 OK\r\n\r\n",
        b"HTTP/1.1 200\r\n\r\n",
        b"HTTP/1.1 600 X\r\n\r\n",
        b"HTTP/1.1 200 OK\nContent-Length: 0\r\n\r\n",
        b"\r\nHTTP/1.1 200 OK\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nX : y\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nX: y\r\n z\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 5\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer_Encoding: chunked\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nConnection: Content-Length\r\nContent-Length: 0\r\n\r\n",
    ];
    for up in bad {
        let mut h = h();
        h.client(GET);
        h.upstream(up);
        clean(&h);
        assert!(h.co == E502, "{}: {}", esc(up), esc(&h.co));
        closed_for_good(h);
    }
}

#[test]
fn bad_head_after_an_interim_is_502_after_it() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.0 200 OK\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, &cat(&[b"HTTP/1.1 100 Continue\r\nvia: 1.1 ironhttp\r\n\r\n", E502]));
    closed_for_good(h);
}

#[test]
fn bad_chunked_body_after_forwarded_head_closes_without_502() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3;ext\r\nabc\r\n0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn hopeless_head_waits_until_crlfcrlf_d100() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"\x00garbage");
    clean(&h);
    assert!(!h.closed && h.co.is_empty(), "D-100: waiting on hopeless input is allowed");
    h.upstream(b"\r\n\r\n");
    assert_bytes(&h.co, E502);
    closed_for_good(h);
}

// ---------------------------------------------------------------- keep-alive and close (D-085, D-087)

#[test]
fn pipelined_requests_are_serialised() {
    let mut h = h();
    h.client(&cat(&[GET, b"POST /x HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nhi", GET]));
    assert_bytes(&h.uo, GET_FWD);
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n1");
    assert_bytes(&h.uo, &cat(&[GET_FWD, b"POST /x HTTP/1.1\r\nHost: a\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\nhi"]));
    h.upstream(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\n2\r\n0\r\n\r\n");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n3");
    clean(&h);
    let r = read_client(&h.co, &[b"GET".to_vec(), b"POST".to_vec(), b"GET".to_vec()]).unwrap();
    let contents: Vec<&[u8]> = r.answers.iter().map(|a| &a.content[..]).collect();
    assert_eq!(contents, vec![&b"1"[..], b"2", b"3"]);
    assert!(!h.closed && h.want);
}

#[test]
fn request_close_is_announced_and_closes() {
    let mut h = h();
    h.client(&cat(&[b"GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n", GET]));
    assert_bytes(&h.uo, GET_FWD); // Connection removed
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn response_close_and_nominated_fields_are_handled() {
    let mut h = h();
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nConnection: close, X-Hop\r\nX-Hop: 1\r\nKeep-Alive: t=1\r\nX-End: 2\r\nContent-Length: 0\r\n\r\n");
    clean(&h);
    assert_bytes(&h.co, b"HTTP/1.1 200 OK\r\nX-End: 2\r\ncontent-length: 0\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\n");
    closed_for_good(h);
}

#[test]
fn want_client_read_follows_the_exchange() {
    let mut h = h();
    assert!(h.want);
    h.client(b"GET / HTTP/1.1\r\n");
    assert!(h.want, "head in progress");
    h.client(b"Host: a\r\n\r\n");
    assert!(!h.want, "awaiting the answer");
    h.upstream(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\na");
    assert!(!h.want, "answer in progress");
    h.upstream(b"bc");
    assert!(h.want);
    clean(&h);
}

#[test]
fn tiny_limits_over_limit_heads_are_502() {
    let mut h = Harness::new(&TINY_CONN);
    h.client(GET);
    h.upstream(b"HTTP/1.1 200 OK\r\nA: 1\r\nB: 2\r\nC: 3\r\nD: 4\r\n\r\n"); // 4 fields > 3
    clean(&h);
    assert_bytes(&h.co, E502);
}

// ---------------------------------------------------------------- the property, a short run

#[test]
fn connection_property_short_run() {
    let mut st = ConnStats::default();
    let mut st2 = ConnStats::default();
    for seed in 0..400 {
        conn_property(seed, &TEST_CONN, &mut st).unwrap();
        conn_property(seed, &TINY_CONN, &mut st2).unwrap();
    }
    assert!(st.answers_read > 150 && st.errors_502 > 20 && st.errors_400 > 20, "{:?}", st);
}

// ---------------------------------------------------------------- M4 response corpus (A19-A23)

/// Every `*.resp` sample: ironhttp == the M4 model (one-shot exact, byte by byte loose), and
/// the client-side outcome is the hand-written `Expect (M4 client)` of SAMPLES.md.
#[test]
fn ironhttp_meets_every_response_expectation() {
    use difftest::connrun::check_exchange;
    let samples = difftest::corpus::load_responses(&difftest::corpus::default_root()).unwrap();
    assert!(samples.len() >= 50, "{} response samples", samples.len());
    let mut wrong = Vec::new();
    for s in &samples {
        let cuts: Vec<usize> = (1..s.bytes.len()).collect();
        let (v, _m, h) = check_exchange(s.method.as_bytes(), false, &s.bytes, s.eos, &cuts, &TEST_CONN);
        let got = if h.co.ends_with(E502) {
            "502".to_string()
        } else {
            match read_client(&h.co, &[s.method.as_bytes().to_vec()]) {
                Ok(r) if r.answers.len() == 1 && r.answers[0].complete => {
                    format!("forward(status={},len={}){}", r.answers[0].head.status, r.answers[0].content.len(), if h.closed && !s.eos { "+close" } else { "" })
                }
                Ok(r) if r.answers.len() == 1 => format!("abort(status={})", r.answers[0].head.status),
                other => format!("unreadable {:?}", other.map(|r| r.answers.len())),
            }
        };
        if got != s.expect || !v.is_empty() {
            wrong.push(format!("{}: expected {}, got {} {:?}", s.rel, s.expect, got, v));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The checkers are not vacuous: they see the differences they exist for.
#[test]
fn m4_checkers_detect_differences() {
    use difftest::resp_model::{model_answer, RespCfg};
    // the strict client reader frames by method (F2): the same octets, two readings
    let out = b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\nvia: 1.1 p\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 0\r\nvia: 1.1 p\r\n\r\n";
    assert_eq!(read_client(out, &[b"HEAD".to_vec(), b"GET".to_vec()]).unwrap().answers.len(), 2);
    // read as a GET the first answer swallows "HTTP/" and the rest is no response: desync seen
    assert!(read_client(out, &[b"GET".to_vec()]).is_err());
    // a close-delimited response is not readable by the strict client (D-084)
    assert!(read_client(b"HTTP/1.1 200 OK\r\n\r\nabc", &[b"GET".to_vec()]).is_err());
    // the upstream reader insists on our Via and on well-formed requests
    assert!(read_upstream(b"GET / HTTP/1.1\r\nHost: a\r\n\r\n").is_err());
    assert!(read_upstream(b"GET / HTTP/1.1\r\nHost: a\r\nvia: 1.1 ironhttp\r\n\r\nGET").is_err());
    assert!(read_upstream(GET_FWD).is_ok());
    // the model is pinned to hand-written octets (F3 shape) and differs by method
    let cfg = RespCfg { head_limits: TEST_CONN.resp_head, body_limits: TEST_CONN.resp_body, max_interim: 3, pseudonym: b"ironhttp" };
    let up = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
    assert_eq!(model_answer(up, b"GET", false, &cfg, false).out, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\nok");
    assert_eq!(model_answer(up, b"HEAD", false, &cfg, false).out, b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\nvia: 1.1 ironhttp\r\n\r\n");
    let m = model_answer(b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBB", b"GET", false, &cfg, true);
    assert_eq!(m.out, b"HTTP/1.1 200 OK\r\nX-Foo: 1\r\ntransfer-encoding: chunked\r\nconnection: close\r\nvia: 1.1 ironhttp\r\n\r\n4\r\nBBBB\r\n0\r\n\r\n");
}

/// A short bulk run of the response differential (heads H1-H3, exchange vs model, hyper and
/// httparse triage): no violation and no unexplained disagreement.
#[test]
fn response_bulk_short_run() {
    assert!(difftest::connrun::run_bulk_responses(600, 0, false, true));
}
