# M5 shell notes (the unverified tokio shell)

`shell/` (crate `ironhttp-shell`, binary `ironhttp`) is the byte pump around the verified
`ironhttp_core::conn::machine::Conn`. It parses no HTTP and makes no forwarding decision. It is
unverified and trusted (TCB.md section 2).

| File | Contents |
|---|---|
| `shell/src/config.rs` | TOML config (serde, `deny_unknown_fields`), upstream allowlist, static routes, limits, timeouts, start-up validation |
| `shell/src/conn.rs` | One client connection: `Pump` (the core, the two side buffers, the two output buffers, EOF flags), `Pump::process` (offer order), `serve` (event loop, lazy upstream connect, timeouts, close sequence), `linger_close` |
| `shell/src/lib.rs` | `Server::bind` / `Server::run`: listeners, max-connections semaphore, graceful shutdown |
| `shell/src/main.rs` | CLI (`--config`, `--check`), tracing setup, SIGTERM / SIGINT |
| `shell/ironhttp.example.toml` | Example configuration with every key |
| `core/src/conn/config.rs` | VERIFIED (inside `verus!`, nothing trusted): `conn_config_ok(&ConnConfig) -> r ensures r == conn_config_wf(cfg.view())`, and `proxy_config_ok`, `limits_ok`, `resp_limits_ok`, `body_limits_ok`, `is_token_exec`, each `ensures` equality with its spec predicate |

## Architecture

- One tokio task per client connection. All four socket directions are driven by one `select!`
  loop, so the order in which octets are offered to the core is decided in one place
  (`Pump::process`).
- `Pump::step` calls `Conn::step(ev, input, &mut out_up, &mut out_cl)`. `input` is the whole
  unconsumed buffer of that side. The consumed prefix is dropped and the rest is kept in front. The
  output buffers are the shell's pending-write buffers: the core only appends to them, and the
  loop writes their front to the socket and drops what was written.
- The upstream connection is opened **lazily**, when the core first appends octets for it (the
  first forwarded request head). It is opened once per client connection and never reused,
  pooled or shared. Lazy opening is chosen so that a connect failure can produce the core's 502
  (next section). Eager opening would turn a connect failure into a silent close.
- Close sequence: `close` from the core (or an upstream read error): flush both outputs, drop
  the upstream socket, then lingering close of the client. On a timeout or SIGTERM at an idle
  point there is no flush; it is only a lingering close. On a client I/O error both sockets are
  dropped at once.

### Upstream connect failure → 502 (please confirm)

`ConnEvent` has no "connect failed" event. The shell reports a failed connect (refused,
unreachable, or connect timeout) as **`UpstreamEof` with no upstream octets**: an upstream
connection that ended before it sent anything. The core's existing contract then decides. In
phase Head (a request outstanding, no final head), `step` (iv) forces `error = 502` and close
(`error_justified` covers "close on an upstream event while the outstanding request has no final
head"). With no request outstanding it only closes. The shell writes no octets of its own (S-17).
The octets the core appended for the upstream are discarded, because the connection does not
exist. This matches the model's histories: `ui` is empty, `ueof` is true, and `uo` holds octets
that the dead peer never read, which is the same as a peer that closed without reading. **The
lead should confirm that this mapping is acceptable.** Otherwise the alternative is a new
`ConnEvent::UpstreamUnavailable` in the frozen contract. Test: `e2e::upstream_down_is_502`.

### Proposed decision for the lead: static routing (for SPEC_DECISIONS / the log)

**PROPOSED D-1xx: routing is static per listener.** Each `[[listener]]` names exactly one
upstream from the `[[upstream]]` allowlist. The shell never reads the Host header or the
request-target to choose an upstream. Validation refuses a listener that names an upstream not
in the allowlist, as well as duplicate names or listen addresses, unknown keys, and unresolvable
upstream addresses. The reasons:
1. Routing on Host would need the shell to parse HTTP, which puts unverified parsing back on the
   path the core verifies. It would also need the parsed head *before* the core forwards it.
   The core API gives no such hook.
2. With one upstream per listener, S-1 (one upstream connection per client connection) cannot
   be weakened by a mid-connection route change. Today a keep-alive connection could carry
   requests for different hosts, which would need per-request upstream switching.
3. Upstream host names are resolved **once at start-up** and pinned (all resolved addresses are
   tried in order on connect), so DNS changes cannot redirect traffic outside the allowlist at
   run time. Changing a route needs a restart.

If Host routing is wanted later, it should become a verified core output (for example, the
accepted `Host` value exposed with the forwarded head), not shell parsing.

## Timeouts (S-7) as implemented

The shell can only observe the core from outside, so the phase is approximated, and this is
used only to choose *which* timeout applies. Closing is always permitted.
- **AwaitHead** (at accept, and again when `want_client_read` turns from false to true, which
  means an answer completed and the connection stays open). With no octet yet:
  `header_ms` for the first request, `idle_ms` for keep-alive. Once an octet has arrived:
  `header_ms` from that octet.
- **Exchange** (from the first ClientData step that made the core append octets for the
  upstream, i.e. a head was forwarded): close when there is no octet read or written on either
  connection for `io_ms`, or `exchange_ms` after the exchange started.
- While output is pending in either direction, `io_ms` from the last progress also applies
  (this covers a client that does not read and an upstream that does not read).
- `connect_ms` per connect attempt. `linger_ms` and `LINGER_MAX_OCTETS` (1 MiB) bound the
  lingering close. `shutdown_grace_ms` bounds SIGTERM.
On every timeout the shell writes nothing (no 408 or 504) and does a lingering close (S-17).

## Buffers and back-pressure (S-13)

- Client buffer capacity `max(wait_bound, 16 KiB)` with `wait_bound` = request `max_head_len +
  max_trailer_len`. Upstream buffer capacity `max(resp max_head_len, resp max_trailer_len, 16
  KiB)`. The shell reads only into the free room of a buffer.
- Output high-water mark 256 KiB. While `out_cl` is above it, the shell reads neither the upstream
  nor the client, and offers no client octets. While `out_up` is above it, it does not read the
  client. Memory per connection is therefore bounded by about 2 × 256 KiB plus the two buffer
  capacities plus one step's output.

## S-row compliance

Legend: **met** = implemented and tested; **partial** = implemented with a stated deviation;
**deployment** = an assumption about the environment that the shell cannot enforce (documented
for operators); **n/a** = does not apply to this build.

| S | Status | Where (shell/src) | Tests (shell/tests) |
|---|---|---|---|
| S-1 one upstream per client, never pooled; close upstream on reject / EOF mid-request | met | `conn.rs serve`: `up: Option<..>` is local to the task, `up_connect_tried` allows one connect per client connection; `drop(up.take())` in every close path; no pool exists | `e2e::keep_alive_one_upstream_connection` (25 exchanges → 1 upstream connection; a second client → a second one), `corpus::request_corpus_through_the_proxy` (≤ 1 upstream connection per sample), `load` (200 clients → exactly 200 upstream connections) |
| S-2 exact relay of all four streams | met | `Pump::step` (input = whole side buffer, `drain(..consumed)`); `out_up` / `out_cl` written front-first by the `ClientWrote` / `UpstreamWrote` branches; no other writes exist | all e2e / corpus / nginx tests (byte-exact bodies vs direct nginx: `nginx::nginx_upstream`); `load` (40 000 paired responses) |
| S-3 nothing forwarded after Closed / Rejected | met | `serve`: loop exits on `p.closed`; the close sequence flushes only octets already appended; buffers are dropped | `corpus` reject samples (upstream gets 0 complete requests and ≤ 1 request line), `e2e::early_400_survives_unread_client_data` (0 requests upstream) |
| S-4 upstream speaks HTTP/1.1 + chunked | deployment | documented in `ironhttp.example.toml`; the core refuses HTTP/1.0 response heads with 502 | `e2e::malformed_upstream_is_502` (HTTP/1.0 head → 502) |
| S-5 upstream limits ≥ proxy output limits | deployment | not checkable by the shell (the upstream's limits are unknown); documented | — |
| S-6 upstream strict or modelled-lenient | deployment | documented | — |
| S-7 timeouts | met | `serve` deadline computation (`Phase`), `connect_upstream`, `linger_close` | `e2e::header_timeout_closes_silently`, `idle_timeout_closes_silently`, `response_timeout_closes_silently`, `body_inactivity_timeout_closes`, `exchange_timeout_closes` |
| S-8 limits validated at start-up | met | `config.rs validate` → verified `conn_config_ok` (= `conn_config_wf`, which includes `proxy_config_wf`, `limits_wf`, `resp_limits_wf`, `body_limits_wf`, D-097 bounds); `Config` cannot be built without `validate` (private field); `main.rs` exits 1 | `config::limits_checked_by_the_verified_checker`, `binary_refuses_invalid_config`, the allowlist / address / duplicate / unknown-key tests |
| S-9 on close: flush, close both, never step again; lingering close | met | `serve` close sequence (`CloseReason::Core`): `write_all` of both outputs (bounded by `io_ms`), upstream dropped, `linger_close` (shutdown(write), discard reads ≤ `linger_ms` / 1 MiB; discarded octets never reach `step`) | `e2e::early_400_survives_unread_client_data` (256 KiB unread after a 400: the client still reads the 400, no RST), `close_delimited_one_segment_is_complete`, `unsolicited_upstream_data_closes` |
| S-10 read client only while `want_client_read`; re-offer buffered octets; ClientEof once | met | `serve` `can_read_cl` guard; `Pump::process` step 3 re-offers `cbuf` when `want_client_read` (with `c_last_zero` reset when the other side made progress); `c_eof_reported` makes ClientEof happen once and stops ClientData after it | `e2e::pipelined_requests_answered_in_order`, `half_close_after_pipelined_requests`, corpus `forward(n_requests=N)` samples (pipelined, half-closed) |
| S-11 always read upstream; upstream before client | partial | `Pump::process` offers upstream octets and EOF before client octets, and does a non-blocking `try_read` of the upstream before every ClientData step; `select!` is `biased` with the upstream read before the client read. **Deviation:** for bounded memory the upstream is not read while `ubuf` is full or `out_cl` ≥ 256 KiB. While that holds, the shell also reads and offers no client octets, so the ordering is kept. Only "read whenever open" is relaxed into back-pressure. The inherent in-flight race (TCB S-11) remains | `e2e::unsolicited_upstream_data_closes`, corpus A22 samples (`two-responses-one-read`, `1xx-after-final` → close) |
| S-12 TLS clean close | n/a | no TLS. In the same spirit, an upstream **read error** (e.g. RST) is never reported as `UpstreamEof`: the shell closes without it, so a reset can never complete a close-delimited answer | `e2e::upstream_eof_cases` (FIN cases) |
| S-13 buffer sizes | met | `Config::client_buf_cap` (≥ `wait_bound`), `Config::upstream_buf_cap` (≥ max(resp head, resp trailer)) | `config::defaults_are_valid`; the corpus A15 oversize samples |
| S-14 drain until consumed == 0 or close | met | `Pump::process` loop: `continue` after every step that consumed octets; `u_last_zero` / `c_last_zero` stop only after a 0-consumption step | `e2e::close_delimited_one_segment_is_complete` (×20), `large_content_length_body_one_write`, corpus `.resp` samples (each written in one write) |
| S-15 EOF only after draining | met | `Pump::process` steps 2 and 4: UpstreamEof only when `ubuf` is empty or the last upstream step consumed 0. ClientEof only when `cbuf` is empty or (the last client step consumed 0 while `want_client_read`). Otherwise it waits until the core wants the buffered octets | `e2e::close_delimited_one_segment_is_complete` (F3), `half_close_after_pipelined_requests`, corpus A23 |
| S-16 one user per client connection | deployment | documented in `ironhttp.example.toml` | — |
| S-17 no shell-written octets | met | the only socket writes are of `p.out_cl` / `p.out_up` (select branches and the close flush); timeouts and errors write nothing; connect failure → `UpstreamEof` (the core writes the 502) | `e2e::*_timeout_*` (client reads 0 octets before EOF), `upstream_down_is_502` (the 502 is the core's `error_response(502)`) |

Summary: met 11 (S-1, 2, 3, 7, 8, 9, 10, 13, 14, 15, 17), partial 1 (S-11, back-pressure), deployment 4
(S-4, 5, 6, 16), n/a 1 (S-12), unmet 0.

## Other behaviour

- Upstream **write** error (for example, the upstream closed after an early answer): the shell
  stops writing, discards pending and later upstream-bound octets, and keeps reading the upstream
  so that its answer and its end of stream still reach the core. This never writes anything that
  the core did not emit, and nothing more is written to that connection.
- Graceful shutdown (SIGTERM / SIGINT): accepting stops at once. Each connection closes at its
  next idle point (AwaitHead, no octet buffered or pending), so exchanges in progress complete.
  After `shutdown_grace_ms` the process exits and drops what remains.
- Max connections: a semaphore permit is taken *before* `accept`, so excess clients wait in the
  kernel backlog.
- Logging (`tracing`, `RUST_LOG`): per connection `accepted` (id, peer, upstream name) and `closed`
  (reason, octet counts per direction, number of steps, duration). Connect failures and I/O errors
  are logged at warn / debug. No request or response octets, header values or bodies are ever
  logged.
- TCP_NODELAY on both sockets.

## Tests and load

`cargo test -p ironhttp-shell`: `e2e` 26, `corpus` 2 (226 reject + 73 forward request samples,
57 response samples), `config` 11, `nginx` 1 (spawns a private nginx 1.26.3 on 127.0.0.1:18090+
from /usr/sbin/nginx and skips if it is absent; the system service stays disabled), `load` 1
(ignored). `scripts/load.sh` runs the load test in release mode. Result on this machine (4 cores, client,
proxy and upstream in one process):
`200 conns x 200 reqs = 40000 responses in 1.23s: 32588 req/s, p50 1.12 ms, p99 1.87 ms, max 34.11 ms, mismatched 0, upstream conns 200`.

## Client compatibility (D-103 .. D-106, 2026-11-20)

No shell code changed: every decision is the core's. What the shell tests now show
(`shell/tests/e2e.rs`): `expect_100_continue_relays_interim_then_final` (the head with
`Expect: 100-continue` is forwarded at once, the upstream's 100 reaches the client before any
body octet is sent, then body and final response; keep-alive), `expect_other_is_417`,
`get_with_body_forwarded_then_closes` (GET with Content-Length content: forwarded,
`connection: close`, both connections close, the pipelined request is not forwarded),
`query_brackets_forwarded_unchanged` (`/?a[]=1&b={x}`), `no_content_with_cl0_forwarded_without_it`,
and `curl_upload_100_continue_real_binary`: the real `ironhttp` binary (`CARGO_BIN_EXE_ironhttp`)
with `curl -T` and `curl --data-binary @file` of 2 MiB + 17 octets (curl sends
`Expect: 100-continue` above 1 MiB); curl's trace shows the relayed `HTTP/1.1 100 Continue` and the
upload completes in about 35 ms (well under curl's 1 s expect timeout). The test returns early
(passes, with a message) when curl is not installed. The corpus test accounts for D-104: after the
answer to a GET/DELETE with content the connection closes, so a later refused request of the same
sample gets no 400 (`A17/09-get-cl-partial`).

## Open points

- Upstream connect failure → `UpstreamEof` (see above): needs the lead's confirmation.
- S-11 back-pressure deviation (see the table).
- The phase used for timeouts is inferred, not reported by the core. A `ConnStep` field
  "awaiting head / in exchange" would make S-7 exact.
- A head that arrives in several pieces is timed by `header_ms`. A head that is never completed
  but stays below the limit (D-017) is ended only by that timeout.
