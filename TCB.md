# Trusted Computing Base

Everything listed here is **trusted but not verified**. A bug in any of it can invalidate
the guarantees stated in the milestone reports. Keep this list short.

## 1. Tools and platform (always trusted)

| Component | Version | Why it is trusted |
|---|---|---|
| Verus (verifier, VIR→AIR encoding, `verus!` macro erasure) | 0.2026.11.02.8bf68ee (pinned in `VERUS_VERSION`) | The proof checker. Unsoundness in Verus invalidates every theorem. |
| Z3 | 4.16.0 (bundled with the pinned Verus) | SMT solver discharging the verification conditions. |
| `vstd` | =0.0.0-2026-11-01-0251 | Verus standard library; its `external_body`/`assume_specification` specs for `Vec`, slices, integers etc. are axioms about Rust's std. |
| rustc / LLVM / Rust `core`+`alloc` | 1.99.1 (`rust-toolchain.toml`) | Compiles the erased exec code. Verified properties hold of the source semantics as modelled by Verus. |
| OS, hardware, allocator | – | Out-of-memory aborts are outside the model (allocation sizes are proven bounded, allocation success is not). |

## 2. Unverified project code (trusted)

| Component | Why it is trusted |
|---|---|
| `shell/` (crate `ironhttp-shell`, binary `ironhttp`; M5): `src/conn.rs` (per-connection byte pump, timeouts, lingering close), `src/config.rs` (TOML config, upstream allowlist, start-up validation), `src/lib.rs` (listeners, connection limit, graceful shutdown), `src/main.rs` (CLI, SIGTERM, logging) | Moves bytes between sockets and the core. Must feed the core exactly the bytes read and write exactly the bytes the core emits, in order, and meet every obligation of section 2a (compliance table: docs/M5_SHELL_NOTES.md). Not verified. The only verified piece it relies on for configuration is `core/src/conn/config.rs::conn_config_ok` (ensures `r == conn_config_wf(cfg.view())`). |
| Shell dependencies (crates.io, exact versions in `Cargo.lock`): `tokio` 1.54 (runtime, TCP, timers, signals), `serde` 1.0 + `serde_derive`, `toml` 1.2 (+ `toml_parser`, `toml_datetime`, `serde_spanned`), `tracing` 0.1.44 + `tracing-core`, `tracing-subscriber` 0.3.23 (fmt, env-filter; pulls in `matchers`, `regex-automata`, `sharded-slab`, `thread_local`, `nu-ansi-term`, `tracing-log`), and their transitive dependencies (`mio`, `libc`, `socket2`, `bytes`, `pin-project-lite`, …) | Trusted to deliver socket octets unchanged and in order, to report end of stream only on a FIN, and to parse the configuration file faithfully. None of them sees a decision the core makes; a bug in them can still break S-2 / S-15. |
| Shell test code (`shell/tests/**`, `scripts/load.sh`) | Not part of the product; evidence only. |
| `scripts/check.sh` | The gate that enforces the rules below. Textual scans; a bug here could let an unlisted escape hatch through. |
| The specification itself (`core/src/spec/`) | Proofs are only as good as the spec. Human-audited; every definition cites its RFC section. Interpretation choices are in `SPEC_DECISIONS.md`. |

## 2a. Deployment assumptions and shell obligations (trusted; the theorems are conditional on them)

Raised by the M3 adversarial review (M-2, m-3). None of these is proven; the M5 shell must implement
the obligations and its tests must exercise them.

| ID | Assumption / obligation | Why the proofs need it | Source |
|---|---|---|---|
| S-1 | **One upstream connection per client connection; never pooled or shared between clients** while a request is in progress. After the core reports `Rejected`, or the client stream ends while the core is not at a message boundary, the shell MUST close the upstream connection without reuse. | A partially forwarded request (head plus part of a Content-Length body) makes any following octets on that upstream connection part of that request (`adversarial::m3_chain::witness_partial_absorbs_next`). | D-041, D-062 |
| S-2 | All four streams (amended after the M4 review, F6). The shell feeds the core exactly the octets read from the client and exactly the octets read from the upstream, each in order, re-presenting unconsumed octets of a side in front of newer ones of that side, and writes exactly the octets the core appends to `out_upstream` to the upstream and exactly those it appends to `out_client` to the client, each in order. It writes no other octets to either connection (S-17). | The ghost histories (`consumed()` / `emitted()`, M4 `ConnHist` ci/uo/ui/co) are tied to the `input` / output arguments of `step`, not to sockets. | proxy_contract.rs, conn_contract.rs, D-099 |
| S-3 | After `Closed` or `Rejected` the shell forwards nothing more from that client connection. | D-041, D-060: the core emits nothing further, but only the shell can stop reading. | D-041, D-060 |
| S-4 | **The upstream speaks HTTP/1.1** and understands `Transfer-Encoding: chunked`. | An HTTP/1.0 or TE-ignoring upstream would read a chunked body as further requests. Not covered by the lenient recipient model. | D-063 |
| S-5 | The upstream's own size limits are at least the proxy's output limits (`out_limits_ok`), or the upstream fails closed (rejects and closes) on over-limit input. | T2 is stated for output limits satisfying the growth rule. | D-019, D-061 |
| S-6 | The upstream is either strict or lenient **only in the ways modelled** in `core/src/spec/recipient.rs` (D-064). Recipients outside that model (e.g. bare CR as a line terminator, not checking the CRLF after chunk data, method-dependent framing beyond what D-066 excludes) are not covered by the no-smuggling theorem. | T3/T4 quantify over the strict grammar and the lenient model only. | D-064 |
| S-7 | Timeouts (head read, body read, idle) are enforced by the shell. | The core may wait on doomed input up to its limits (D-017, D-040). | D-017 |
| S-8 | Limits configuration is validated at start-up (`limits_wf`, `body_limits_wf`, `proxy_config_wf`, `conn_config_wf`). | These are Verus preconditions, erased in a plain build. | limits.rs |

| S-9 | On the `close` directive of `ConnectionCore::step` the shell flushes both outputs, closes BOTH connections and never calls `step` again. The upstream connection is closed at once and never reused or pooled (restates S-1 for M4). The client connection is closed in stages (lingering close, amended after the M4 review, F7): flush `out_client`, shut down the write side, then read and discard client input until the client closes or a bounded time / octet count has passed, then close fully. Discarded octets are never offered to `step`. | After `close` the core emits nothing, but only the shell can close sockets. A reused upstream connection could carry a stale or unsolicited response to another client. An immediate close with unread client data makes the TCP stack send RST, which can erase the early 413/400/502 or the last response before the client reads it (RFC 9112 §9.6). | D-085, D-089, D-092, D-099 |
| S-10 | The shell reads from the client only while `want_client_read` is true; when it turns true and client octets are already buffered, it calls `ClientData` with them without waiting for new ones. `ClientEof` is reported exactly once. | Strict serialisation of exchanges (no pipelining upstream, D-087) is enforced by the core refusing to consume, and relies on the shell re-offering buffered octets. | D-087, D-090 |
| S-11 | The shell reads the upstream whenever it is open, including while no request is outstanding, and delivers all upstream octets and the upstream end of stream to the core BEFORE any further client octets. | Unsolicited upstream data must reach the core so that it closes instead of pairing it with the next request (P-4). Octets still in flight when the next request is forwarded cannot be distinguished from its answer; this race is inherent to HTTP/1.1 and is not excluded by any proof. | D-089 |
| S-12 | With TLS toward the upstream (if added), `UpstreamEof` is reported only on a clean TLS close. | A close-delimited response is ended by end of stream (RFC 9112 §9.8); a truncating attacker must not be able to fake it. | D-084, D-090 |
| S-13 | The shell's upstream buffer holds at least max(response head limit, response trailer limit) octets; its client buffer at least `wait_bound`. | The core consumes a head or trailer section only in one piece. | conn_contract.rs |
| S-14 | **Drain.** After a `step` that consumed octets (`consumed > 0`) and did not close while unconsumed octets remain buffered on that side, the shell calls `step` again with the remaining octets (same event) before it waits for more input on that side, and keeps doing so until a call consumes 0 octets or closes. | One step may do one action (e.g. consume only a response head and leave its body octets in the buffer); progress clauses constrain only `consumed == 0`. Without draining, a request or answer can hang, or (with S-15 violated) be completed truncated. | D-099 (M4 review F3, F8) |
| S-15 | **End of stream last.** The shell reports `UpstreamEof` (resp. `ClientEof`) only after every octet received on that side before the end of stream has been offered to `step` (S-14), i.e. its buffer for that side is empty or the last `step` on that side's data consumed nothing. S-12 is the TLS case of this. | A close-delimited (rule 8) response ends exactly where `UpstreamEof` is reported, and the contract then forces its completion (`step` (iv)): reporting it with body octets still buffered makes the client read a complete, truncated response (`adversarial::m4_eof_order`). | D-090, D-099 (M4 review F3) |
| S-16 | **The client connection belongs to one user.** The proxy's guarantees are per client connection: the client side is not a front-end (CDN, load balancer, pooling forward proxy) that multiplexes requests of different users onto one connection to the proxy. Such deployments are outside the guarantee. | Upstream octets still in flight when the next request is forwarded (U-4 race: a body on a 204/304/HEAD response, a late answer to a request the upstream parsed from an ignored body, a 1xx after the final response) pair with that next request. With S-1 and this assumption the damage stays within one user's connection. D-096 closes the early-answer (CL.0) case; the race itself is inherent to HTTP/1.1. | D-096, D-099 (M4 review F4) |
| S-17 | **No shell-written octets.** The shell never writes octets of its own to the client or to the upstream (no shell-generated 504, 408, error page or keep-alive probe). On a timeout (S-7) it closes both connections (with S-9's lingering close) without writing anything. A timeout response, if wanted, must be added to the core as an event with its own `error_justified` case. | Octets written inside a forwarded Content-Length body are counted as body: the client reads a complete response with forged content, breaking `thm_incomplete_never_read`; at a boundary they make the core's pairing of later answers unspecified. | D-099 (M4 review F6) |

## 3. Escape hatches inside `core/` (`assume`, `external_body`, `external`, `assume_specification`, `axiom`)

Every occurrence in `core/src` must carry a `TCB-<n>` tag in a comment on the same line or
within the 3 lines above it, and have a row here. `scripts/check.sh` fails on any untagged
or unlisted occurrence, and on stale rows.

| ID | Location | Construct | Justification |
|---|---|---|---|

*(none)*
