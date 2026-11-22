//! Fuzz target for the M4 connection core (`ironhttp_core::conn::machine::Conn`), driven by
//! `difftest::conn::Harness::step_raw`. UNVERIFIED TEST CODE.
//!
//! The input is an arbitrary interleaving of events and byte chunks, NOT restricted to what a
//! compliant shell does (no S-10 / S-14 / S-15 discipline): the contract of `step` has no
//! precondition beyond the invariant, so every guarantee must hold for every call sequence.
//!
//! Input format: byte 0 bit 0 picks the limits (test / tiny). Then records:
//!   op byte: bits 0-1 event (0 ClientData, 1 UpstreamData, 2 ClientEof, 3 UpstreamEof);
//!            bit 2: the chunk is a template (next byte picks it) instead of raw octets;
//!   len byte (raw chunks): the next `len` octets are appended to that side's buffer.
//! Every event steps with the whole unconsumed buffer of its side.
//!
//! Asserted after every step (panics on violation):
//!   no panic; consumed <= input; ends of stream consume 0; only ClientData writes upstream;
//!   after close nothing is consumed or written and every step answers close;
//!   uo <= (8 + p) * ci and co <= (8 + p) * ui + 73 (cumulative, contract (ii));
//!   want_client_read implies open and no client end; a ClientData step made while the last
//!   step said !want_client_read (and the connection is open) consumes nothing and writes
//!   nothing upstream; UpstreamEof always closes.
#![no_main]

use difftest::conn::{Ev, Harness, TEST_CONN, TINY_CONN};
use libfuzzer_sys::fuzz_target;

const TEMPLATES: &[&[u8]] = &[
    b"GET / HTTP/1.1\r\nHost: a\r\n\r\n",
    b"HEAD / HTTP/1.1\r\nHost: a\r\n\r\n",
    b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\n",
    b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n",
    b"GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n",
    b"hello",
    b"5\r\nhello\r\n",
    b"0\r\n\r\n",
    b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n",
    b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n",
    b"HTTP/1.1 200 OK\r\n\r\n",
    b"HTTP/1.1 100 Continue\r\n\r\n",
    b"HTTP/1.1 204 No Content\r\n\r\n",
    b"HTTP/1.1 304 Not Modified\r\nContent-Length: 9\r\n\r\n",
    b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n",
    b"HTTP/1.0 200 OK\r\n\r\n",
    b"\r\n",
    // client compatibility (D-104 .. D-106)
    b"POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n",
    b"POST / HTTP/1.1\r\nHost: a\r\nExpect: foo\r\nContent-Length: 5\r\n\r\n",
    b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\n",
    b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\n\r\n",
];

fuzz_target!(|data: &[u8]| {
    let Some((&first, mut rest)) = data.split_first() else { return };
    let l = if first & 1 == 0 { &TEST_CONN } else { &TINY_CONN };
    let mut h = Harness::new(l);
    let mut last_want = true;
    let mut steps = 0;
    while let Some((&op, r)) = rest.split_first() {
        rest = r;
        let ev = [Ev::C, Ev::U, Ev::CE, Ev::UE][(op & 3) as usize];
        let chunk: &[u8] = if matches!(ev, Ev::CE | Ev::UE) {
            b""
        } else if op & 4 != 0 {
            let Some((&t, r)) = rest.split_first() else { break };
            rest = r;
            TEMPLATES[t as usize % TEMPLATES.len()]
        } else {
            let Some((&n, r)) = rest.split_first() else { break };
            let n = (n as usize).min(r.len());
            rest = &r[n..];
            &r[..n]
        };
        let was_closed = h.closed;
        let rec = h.step_raw(ev, chunk);
        if ev == Ev::C && !last_want && !was_closed {
            assert!(rec.consumed == 0 && rec.up_written == 0, "ClientData consumed/wrote while !want_client_read: {:?}", rec);
        }
        last_want = rec.want;
        assert!(h.violations.is_empty(), "{:?}\nlog {:?}", h.violations, h.log);
        steps += 1;
        if steps > 4096 {
            break;
        }
    }
});
