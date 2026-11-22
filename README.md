# ironhttp

**An experiment: an HTTP/1.1 reverse proxy whose core is machine-checked to be immune to
HTTP request smuggling.**

ironhttp is a research prototype, not production software. It asks a narrow question: how far
can a proof assistant take an everyday piece of infrastructure? It also asks what is left to
trust once the proofs pass. The protocol logic is written in Rust and verified with
[Verus](https://github.com/verus-lang/verus) against a formal specification derived from
RFC 9110 and RFC 9112. A thin, unverified [tokio](https://tokio.rs) shell moves bytes between
sockets.

The project was built as an AI-orchestrated experiment. A lead agent planned the work and
delegated it to separate agents in the roles of spec author, prover, adversarial reviewer,
tester and shell integrator. A human made every specification decision that was not
obviously forced by the RFCs. Treat it accordingly: the proofs are checked by a machine, but
the specification is only as good as its review.

> Status: first draft. All milestones (M0–M5) are complete. `scripts/check.sh` passes with
> 1183 verified items, 0 errors, and **zero** `assume`/`external_body` escape hatches in the
> verified core. Nothing has been deployed or externally audited.

## Architecture

```
client ──TCP──▶ shell/ (tokio, unverified) ──bytes──▶ core/ (Verus, verified, sans-IO)
                     ▲                                          │
                     └────────── bytes to write, close? ◀───────┘
upstream ◀──TCP──┘
```

| Part | What | Trust |
|---|---|---|
| `core/` | Pure, synchronous, sans-IO state machine: parsing, framing, request/response transformation, connection pairing. No `unsafe`, no panics, no I/O, depends only on `vstd`. | **Verified** by Verus |
| `core/src/spec/` | The formal specification: grammars, framing rules, theorem statements. Frozen by `SPEC.lock`. | Must be **reviewed** (it defines what "correct" means) |
| `shell/` | tokio event loop, config (static upstream allowlist), timeouts, logging. It parses no HTTP and only writes octets the core produced. | Unverified, tested. Obligations listed in `TCB.md` |
| `difftest/`, `fuzz/`, `corpus/` | Differential tests (httparse, hyper, nginx), cargo-fuzz targets, Kani harnesses, attack corpus | Test code |

Everything that is trusted rather than proved is listed in [`TCB.md`](TCB.md): the toolchain,
the shell, and the deployment assumptions S-1…S-17. Every choice the RFCs left open is logged
in [`SPEC_DECISIONS.md`](SPEC_DECISIONS.md) (D-001…D-106), with the RFC reference, the options
and the rationale.

## What is proven

The theorems are stated as closed propositions in `core/src/spec/theorems*.rs` and proved in
`core/src/theorems*.rs`. In plain language:

**Parsing (M1)**
- A request head has at most one parse. No valid head is a proper prefix of another, so a
  message boundary can never be ambiguous.
- The parser accepts exactly the specified grammar. That includes rejecting obs-fold, bare
  LF/CR, NUL/CTLs, whitespace before the colon, and oversized lines under explicit,
  configurable limits.

**Framing (M2)**
- `thm_request_boundary`: if two complete requests are read from byte strings where one is a
  prefix of the other, they are the same request with the same bytes. In other words, a
  request has exactly one end.
- Content-Length and chunked framing are mutually exclusive. TE+CL, duplicate or signed or
  whitespace-padded CL values, obfuscated `Transfer-Encoding` values and `_` look-alike names
  are all rejected. Chunk sizes cannot overflow.

**No smuggling (M3), the headline theorem `thm_end_to_end`**
- Whatever the client sends, the client bytes the proxy consumed are complete requests R1…Rk
  followed by the start of at most one more. The bytes it wrote upstream are their forwarded
  forms E1…Ek plus a prefix of the request in progress.
- **Every** strict recipient, under **any** size limits, reads E1…Ek as exactly those requests
  with exactly the proxy's boundaries. The same holds for a modelled *lenient* recipient that
  accepts bare LF, case- and `_`-folded names, and similar laxities (`core/src/spec/recipient.rs`).
  So the proxy and the back-end cannot disagree about where a request ends.

**Responses and connections (M4)**
- Response framing follows RFC 9112 §6.3: responses to HEAD and 1xx/204/304 responses never
  have a body, and ambiguous response framing leads to 502 or a close.
- `thm_pairing`: the bytes written to the client read, uniquely, as exactly one forwarded
  answer per forwarded request, in order. There is no response queue poisoning.
- `thm_error_paired`: proxy-generated 400/417/502 responses are always read as the answer to
  the right request.
- `thm_incomplete_never_read`: when a response is cut off, the client always sees an
  *incomplete* message, never a complete truncated one.
- The executable connection state machine is verified against the full step contract. That
  includes memory and output bounds, and the rule that every close or error has a justified
  cause.

**What is *not* proven:** the shell, liveness beyond the step contract, running time,
behaviour of back-ends outside the two recipient models, and the deployment assumptions in
`TCB.md` §2a. For example, the upstream must speak HTTP/1.1 and a client connection must not
be shared between users by a front-end. Each milestone's limits are written up in
`docs/M*_PROOF_NOTES.md` and in the adversarial reviews `docs/M*_ADVERSARIAL_REVIEW.md`.

## Deliberate strictness

Where the RFCs leave room, ironhttp chooses to reject. The guiding rule is to follow the RFC,
and to relax only when popular clients such as curl demonstrably need it. Examples:

- Only `HTTP/1.1`. HTTP/1.0 requests get 400; HTTP/1.0 upstream responses get 502.
- No chunk extensions, no trailers forwarded, no CONNECT/TRACE/`OPTIONS *`.
- Every request is forwarded in origin-form, and an absolute-form target must agree with
  Host.
- No pipelining toward the upstream: one upstream connection per client connection, never
  pooled.
- `Expect: 100-continue` is supported, so curl uploads work. Any other `Expect` gets 417.

See `SPEC_DECISIONS.md` for the full list and the reasons.

## Running it

Requirements: Linux x86_64, Rust via `rustup` (the toolchain is pinned in
`rust-toolchain.toml`), and `curl` and `unzip` for the Verus installer.

```bash
# 1. Install the pinned Verus release (checksum-verified) into ~/.local/verus
scripts/install-verus.sh
export PATH="$HOME/.local/verus/verus-x86-linux:$PATH"   # provides verus, cargo-verus and z3

# 2. Run the gate: verify the whole core, check the TCB and spec freeze, build and test everything
scripts/check.sh            # must end with "CHECK PASSED"

# 3. Run the proxy
cargo build --release -p ironhttp-shell
cp shell/ironhttp.example.toml ironhttp.toml          # edit listener/upstream
target/release/ironhttp --config ironhttp.toml --check # validate the config only
target/release/ironhttp --config ironhttp.toml
```

The example config listens on `127.0.0.1:8080` and forwards to `127.0.0.1:8081`. Routing is
static: each listener names exactly one upstream from the allowlist, and the shell never routes
on the Host header. Logging uses `tracing`; set `RUST_LOG=info` or `debug`.

### Further testing

```bash
scripts/difftest.sh          # differential tests vs httparse, hyper and a private nginx (needs nginx installed)
scripts/difftest.sh --proxy  # the same through the request-side proxy
scripts/fuzz.sh              # cargo-fuzz targets (nightly): fuzz_head, fuzz_request, fuzz_proxy, fuzz_conn
scripts/load.sh              # load test: 200 connections × 200 keep-alive requests, checks pairing
```

The attack corpus (`corpus/INDEX.md`) covers 23 classes: CL.TE, TE.CL, TE.TE obfuscation,
duplicate CL, obs-fold, bare LF/CR, chunk-size overflow, absolute-form vs Host, requests hidden
in a GET body, malformed upstream responses, and more. Each class is covered by a proof, a
test, or both.

## Repository guide

| Path | Contents |
|---|---|
| `core/src/spec/` | The specification (start with `theorems_m3.rs::thm_end_to_end`) |
| `core/src/theorems*.rs`, `core/src/proofs/` | The proofs |
| `core/src/adversarial/` | Reviewer lemmas: witnesses of found holes, and proofs that they are closed |
| `TCB.md` | Everything trusted, and the shell's obligations S-1…S-17 |
| `SPEC_DECISIONS.md` | Every decision where the RFCs allowed a choice |
| `docs/` | Per-milestone spec, proof and exec notes, adversarial reviews, testing and triage |
| `scripts/check.sh` | The gate: nothing counts as verified unless it passes |

## License

No license has been chosen yet. Until one is added, all rights are reserved.
