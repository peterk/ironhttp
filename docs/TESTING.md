# Testing ironhttp (unverified test infrastructure)

Everything described here is **unverified test code**. It is not part of the verified core
(`core/`), not part of the TCB, and must never become a dependency of `core/`
(`scripts/check.sh` enforces "core depends on vstd only"). Its job is to catch what proofs
cannot: a spec that says the wrong thing, and behaviour that differs from real-world parsers
in ways nobody decided on purpose.

**Status: the ironhttp adapter is wired** (`difftest/src/ironhttp.rs` calls the verified
`ironhttp_core::parse::head::parse_request_head` and `serialize::serialize_request_head`).
The differential tests run it with the limits `TEST_LIMITS` = max_head_len 65536,
max_line_len 16384 (CRLF not counted), max_fields 128 (D-015 leaves the values to
configuration; these are the test values, and corpus class A15 has boundary samples at exactly
these numbers), and additionally with `TINY_LIMITS` = 96 / 40 / 3 so that short generated
inputs hit every limit path. Results of the last full run and all triaged disagreements:
docs/TRIAGE.md.

**M2 (framing + body) is wired as well**: `difftest/src/request.rs` drives the verified head
parser, `RequestFraming::request_framing_exec` and the body `Decoder` over a whole request,
one-shot or in arbitrary fragments, with body limits `TEST_BODY_LIMITS` = max_content_length
8192, max_trailer_len 512, max_trailer_fields 8 and `TINY_BODY_LIMITS` = 16 / 24 / 2. See
"M2: whole requests" below.

**M3 (request-side proxy) is wired**: `difftest/src/proxy.rs` drives the verified
`ironhttp_core::proxy::machine::Proxy` over a client stream with the caller protocol, pseudonym
`ironhttp`, the same limits. See "M3: the request-side proxy" below.

**M4 (response side and connection) is wired**: `difftest/src/conn.rs` drives the verified
`ironhttp_core::conn::machine::Conn` (`ConnectionCore::new/step`) with a test shell that obeys
TCB.md S-10, S-11, S-14, S-15; `RespHeadParser::parse_response_head` is compared directly. See
"M4: response side and connection" below.

## Layout

| Path | What |
|---|---|
| `corpus/gen.py` | Generator of all raw samples (exact bytes) and of `corpus/SAMPLES.md`. Edit this, never the outputs. |
| `corpus/attacks/A01-*/ .. A18-*/` | Raw request samples per attack class of `corpus/INDEX.md`. |
| `corpus/valid/` | Plainly valid requests. |
| `corpus/SAMPLES.md` | One row per sample: class, expected M1 verdict (`reject-head` / `head-ok` / `limit`), expected M2 whole-request verdict, what it does. Generated. |
| `difftest/` | Workspace crate: adapters, policy model, generator, runner, tests. |
| `difftest/nginx/nginx.conf.in` | Config of the private nginx reference instance (M1 server on PORT; M2 proxying front on PORT+1 with an echo back-end on PORT+2). |
| `difftest/src/request.rs` | M2 driver: `ironhttp_request(stream)`, `drive`, `drive_split` (fragments), `pipeline`. |
| `difftest/src/req_invariants.rs` | M2 invariants R1-R6 (`ReqChecker`), shared by tests, bulk runs and `fuzz_request`. |
| `difftest/src/reqdiff.rs` | M2 comparison with hyper / nginx on whole requests and triage grouping. |
| `difftest/src/proxy.rs` | M3 driver: `ironhttp_proxy(stream, cuts) -> ProxyRun`, `drive_proxy_fragments`, `out_limits` (D-061). |
| `difftest/src/proxy_model.rs` | M3 independent model: transformation + stream -> exact one-shot output, status, consumed range, boundaries. |
| `difftest/src/proxy_invariants.rs` | M3 invariants P1-P7 (`ProxyChecker`) incl. the P2 re-readers (ironhttp, httparse+framer, hyper, nginx). |
| `difftest/src/gen_proxy.rs`, `difftest/src/proxyrun.rs` | M3 stream generator; M3 runner (`--proxy`, `--bulk-proxy`) with the input-side triage. |
| `difftest/tests/proxy_expected.rs` | Hand-written exact proxy output octets for 38 corpus samples. |
| `difftest/src/conn.rs` | M4 test shell: `Harness` drives the verified `Conn` obeying S-2, S-9, S-10, S-11, S-14, S-15 and checks the observable contract after every step. |
| `difftest/src/resp_model.rs` | M4 independent model: response-head grammar, RFC 9112 §6.3 framing, forwarded heads, one answer (`model_answer`), strict client reader (`read_client`). |
| `difftest/src/resp_ref.rs` | M4 references: httparse response mode, hyper's client connection (`HyperClient`). |
| `difftest/src/resp_gen.rs`, `difftest/src/connrun.rs` | M4 answer generator + mutations; runners `--bulk-responses`, `--bulk-conn`, head invariants H1-H3, exchange check, connection property, triage. |
| `difftest/src/nginx_conn.rs` | M4 whole proxy on real sockets with nginx as the upstream. |
| `difftest/tests/conn.rs` | M4 scripted scenarios (exact octets), response corpus test, property short run. |
| `fuzz/` | cargo-fuzz project (NOT a workspace member; nightly only): `fuzz_head` (M1), `fuzz_request` (M2, with `fuzz/request.dict`), `fuzz_proxy` (M3, with `fuzz/proxy.dict`), `fuzz_conn` (M4, with `fuzz/conn.dict`). |
| `scripts/difftest.sh`, `scripts/fuzz.sh` | Entry points that need nginx / nightly. |
| `docs/TRIAGE.md` | Log of triaged ironhttp-vs-reference disagreements. |

## How to run

    export PATH="$HOME/.cargo/bin:$PATH"

    python3 corpus/gen.py              # regenerate samples + SAMPLES.md
    python3 corpus/gen.py --check      # verify the files on disk match the generator

    cargo test -p difftest             # offline tests; no nginx, no network; ~1 s after build
    cargo run -p difftest -- corpus/   # every sample through every offline parser; disagreement table
    cargo run -p difftest -- corpus/attacks/A11-bare-lf-cr -v     # one class, with full heads
    cargo run --release -p difftest -- --bulk 300000              # structured-random heads + invariants I1-I4
    cargo run --release -p difftest -- --quiet --triage corpus/ --bulk 300000   # grouped rows for docs/TRIAGE.md
    cargo run -p difftest -- --bulk 1 --seed 1234                 # reproduce one bulk input
    cargo run --release -p difftest -- --bulk-requests 250000     # M2: generated whole requests, R1-R6 + hyper
    cargo run --release -p difftest -- --bulk-requests 1 --seed 7 # reproduce one, with all verdicts

    cargo run --release -p difftest -- --proxy corpus/ --bulk-proxy 250000   # M3: P1-P7, P2 with hyper
    cargo run --release -p difftest -- --bulk-proxy 1 --seed 7      # reproduce one M3 stream, verbosely

    scripts/difftest.sh                # the same corpus run incl. nginx + nginx-gated tests
    scripts/difftest.sh --bulk 2000    # ... plus a bulk run through nginx as well
    scripts/difftest.sh --bulk-requests 30000   # ... M2 whole requests through hyper and nginx
    scripts/fuzz.sh 20                 # libFuzzer on fuzz_head for 20 s, corpus as seeds
    scripts/fuzz.sh 330 fuzz_request   # M2 fuzz target (R1-R6)
    scripts/difftest.sh --bulk-proxy 30000      # M3 corpus + N streams, P2 also through nginx
    scripts/fuzz.sh 330 fuzz_proxy     # M3 fuzz target (P1-P7)

    cargo run --release -p difftest -- --bulk-responses 200000   # M4: response heads + one exchange, H1-H3, model, hyper
    cargo run --release -p difftest -- --bulk-conn 300000        # M4: connection property on random client/upstream streams
    cargo run --release -p difftest -- --bulk-responses 1 --seed 7 -v   # reproduce one M4 response input
    scripts/fuzz.sh 660 fuzz_conn      # M4 fuzz target (arbitrary event interleavings)

    cargo kani -p difftest             # four Kani harnesses (see "Kani"); ~1 min, < 3.5 GB

On the shared machine prefer `CARGO_TARGET_DIR=$PWD/target/difftest` for your own iterations
(the scripts above do that by default) so that you do not fight `cargo verus` for the lock.
`scripts/check.sh` runs `cargo build --workspace` and `cargo test --workspace`, which include
`difftest` (offline tests only; the nginx tests skip themselves unless `IRONHTTP_NGINX_ADDR`
is set).

### Reading the runner output

Columns are verdicts: `ACC` (complete head accepted), `REJ`, `INC` (wants more input), `n/a`
(reference unreachable). Column 0 is ironhttp; every other column is compared with it. The
notes column shows what the full-stack references did with the *whole* buffer:
`hyper: 2 req -> 200,200` means hyper found two requests in the bytes; `nginx: 200,400` lists
the status of every response nginx sent. That is framing information (M2/M3) and the most
direct view of "where smuggling lives": the same bytes, different numbers of requests.

After the table the runner prints the invariant statistics, the agreement count per reference
and the grouped disagreements (`difftest/src/triage.rs`): class, count, group, examples. It
exits 1 if an invariant or a SAMPLES.md expectation fails or a group is labelled `BUG?` /
`MISSING-DECISION?`. `DIFFTEST_EXAMPLES=N` keeps N example inputs per group.

### Invariants (`difftest/src/invariants.rs`)

Checked on every corpus sample, every bulk input and every fuzz input, under both limit sets:

- **I1** ironhttp Complete => httparse accepts the *identical* head (method, target, field names with case and order, OWS-trimmed values) and the same consumed length.
- **I2** ironhttp == policy model with the same limits (verdict, head, consumed), except ironhttp Incomplete where the model rejects (D-017; counted separately). The excuse applies only under the contract's own conditions for Incomplete (`model::incomplete_permitted`): buffer shorter than max_head_len and no CRLF CRLF in it. Any Incomplete outside them is a violation, in the invariants, in the triage (`BUG?`) and in `corpus::expectation_met`.
- **I3** streaming: for prefixes (empty, half, all-but-one, the head boundary +-1, three random cuts) parse(prefix) is Incomplete or equal to the final answer; Reject is permanent; a prefix containing the whole head gives the same Complete.
- **I4** serialize(parse(x)) re-parses (without limits) to the same head consuming all of it, and is a byte-level fixed point. Under the *original* limits the canonical spelling may be rejected for size - counted as `canonical_over_limit`, see docs/TRIAGE.md M-1.
- **I5** no panic.

SAMPLES.md expectations for ironhttp (`corpus::expectation_met`): `head-ok` -> Accept,
`limit` -> Reject, `reject-head` -> Reject, or Incomplete if the sample has no CRLF CRLF
(D-017: the parser only decides at the end of the head or at max_head_len).

## M2: whole requests

### Driver (`difftest/src/request.rs`)

`drive_fragments(frags, head_limits, body_limits)` is what a connection loop does with one
request: re-parse the buffered head until Complete/Reject; `request_framing_exec`; Invalid ->
`Reject(Framing)` (the decoder is never created for it); otherwise `Decoder::new` and
`decode` on everything after the head. A `NeedMore` that consumed something is followed by
another call on the rest; one that consumed nothing means "waiting": only then is the next
fragment appended; unconsumed octets are always presented again in front of new ones; nothing
is called after `Done` / `Reject`; end of input while waiting is `Incomplete`. Result:
`RequestVerdict::{Accept{head, head_len, framing, body, trailers, consumed}, Reject(Head |
Framing | Body), Incomplete{stage, consumed}}`. For a chunked Accept the driver also re-emits
the body with the verified `ChunkSerializer` (one chunk per data piece, then the last chunk
with the decoded trailers). `ironhttp_request(stream)` = one-shot with the test limits;
`drive_split(stream, cuts)` = arbitrary fragmentation; `pipeline` = requests back to back.

### Policy model (`difftest/src/model.rs`, second half)

`model_framing` (D-021, D-022, D-024..D-027, D-035, D-039), `model_body` (CL, NoBody, and a
byte-at-a-time chunked decoder: D-027..D-033) and `model_request`. Written from the policy
text, not from core/. The chunked model is *prompt*: it rejects at the first octet after
which no continuation can be accepted (including the limits: e.g. a trailer octet after which
even `CRLF CRLF` would exceed max_trailer_len) and reports that offset `reject_at`.

### Invariants R1-R6 (`difftest/src/req_invariants.rs`)

Checked on every corpus sample, every generated request and every `fuzz_request` input, under
test and tiny limits:

- **R1** ironhttp == model: verdict, stage, consumed, head, framing, body, trailers. Two
  permitted differences, each only under the contract's own conditions: head stage (D-017):
  ironhttp Incomplete, model Reject(Head), `incomplete_permitted`; body stage (D-040):
  ironhttp Incomplete after consuming `c` octets of the stream, model Reject(Body) at offset
  `a` with **`a >= c`** (no hopeless octet was consumed) and **`len - c < max_trailer_len`**
  (what the decoder holds back without consuming is bounded). Every other Incomplete is a
  violation.
- **R2** fragmentation: 1-3 random cuts, cuts at head end +-1 and at `consumed`, and (every
  8th seed, inputs <= 512 octets) byte by byte: the answer satisfies R1 and equals the one-shot
  answer whenever that is Accept or Reject(Head/Framing). (The data *pieces*, and hence the
  canonical chunk spelling, legitimately depend on fragmentation, D-032.)
- **R3** Done is exact: an Accept is unchanged on `stream[..consumed]` and on
  `stream[..consumed] + garbage` (pipelined requests, `0 CRLF CRLF`, random octets up to
  2 x max_trailer_len); any input with garbage appended still satisfies R1, and a
  Reject(Head/Framing) stays one.
- **R4** chunked re-serialization decodes (fresh decoder, unbounded trailer length) to the
  same body and trailers, consuming all of it, and re-emitting is a byte-level fixed point.
  Rejection of the canonical spelling under the original max_trailer_len is counted
  (`canonical_over_limit`, D-032), not a violation.
- **R5** no panic. **R6** (checked by the driver on every step): no `NeedMore` consuming 0
  octets of an input >= max_trailer_len; content handed out never exceeds
  max_content_length; consumed <= input, data span within the consumed octets, Reject consumes
  nothing; at most max_trailer_fields trailers.

### Corpus expectations

The `Expect (M2 request)` column of SAMPLES.md (written in `corpus/gen.py`: the verdict kind
by hand, `consumed`/`body_len` computed from the bytes and cross-checked by hand for the
pipelining / A17 samples) is checked by `ironhttp_meets_every_request_expectation`, which
also requires the model to produce exactly the column and runs R1-R6 on every sample. A
`reject-body` sample may be answered `incomplete` only under R1's D-040 conditions; the
permitted cases are pinned in the test (A11/01, 04, 07, 10, 11 by D-017; A18/03 by D-040).

### Generator (`gen::bulk_request`)

A policy-valid request (no body / CL / chunked with 0-4 chunks, data containing framing-like
octets, 0-3 trailers, name/value case and OWS variations, Host in 90 %), optionally followed by
a pipelined request or junk; 80 % then get 1-3 of 15 framing/body mutations (add CL / TE,
corpus TE and CL values, CL off by one, look-alike `_` names, dropped framing line, bare
LF/CR in chunk framing, chunk extensions, chunk-size games incl. leading zeros and overflow,
malformed / framing-named / many trailers, dropped final CRLF, truncation, body octet
flips), and 12 % of mutations are the M1 head mutations.

### References on whole requests (`difftest/src/reqdiff.rs`)

- hyper: the service records, per request, the body length and number of trailers
  (`collect()`), or whether the body failed because the input ended (`Incomplete`) or was
  malformed (`Reject`).
- nginx: the `@BODY_PORT@` server proxies every request to an echo back-end that reports the
  Content-Length it received; nginx reads and de-chunks the whole body first, so that is the
  body length nginx framed. `requests` = 2xx responses on the connection.
- Compared with ironhttp: accept/reject of the first request, the framed body length, and the
  number of requests served from the whole buffer vs `request::pipeline`. `BOTH ACCEPT,
  DIFFERENT BODY LENGTH` is `BUG?`. The runner prints every input on which a reference
  accepts a request that ironhttp refuses in framing/body, with the reference's framing.

## M3: the request-side proxy

### Driver (`difftest/src/proxy.rs`)

`drive_proxy_fragments(frags, pseudonym, hl, bl)` creates `Proxy::new(&ProxyConfig{..})` and
calls `step(buffer, &mut out)` as the M5 shell would: unconsumed octets are presented again
in front of newer ones; a `NeedInput` step that consumed nothing means "waiting" and only
then is the next fragment appended; a `NeedInput` step that consumed something is followed by
another step; after `Rejected` / `Closed` the loop stops and makes ONE probing step on all
remaining octets (P5: it must consume and emit nothing and answer `Closed`; its effect is not
reported). `ProxyRun { output, consumed, status, idle_at_end, log: Vec<StepLog>, after_stop }`,
each `StepLog` = stream offset, octets presented, consumed, emitted, status, `idle()` after.
`ironhttp_proxy(stream, cuts)` = test limits, pseudonym `ironhttp`.
`out_limits(hl, p)` = the smallest limits allowed by D-061 (`out_limits_ok`).

### Model (`difftest/src/proxy_model.rs`)

Written from the policy text (D-049..D-072), not from core/; heads, framing and bodies are read
with the M1/M2 models. `transform` applies, in this order: M2 framing, CONNECT/TRACE (any
case, D-058), `_` look-alikes of the 14 special names (D-067), exactly one Host with a D-050
authority (D-051), origin-form or `http://` absolute-form with authority == Host ignoring case
(D-049..D-051), OPTIONS + empty absolute path (D-058), Connection list syntax and refused
options (D-052, D-053), Expect (D-059), OPTIONS + Max-Forwards (D-058), GET/HEAD/DELETE with
content (D-066); then builds the head (kept fields in order, one canonical framing line, `via:
1.1 <pseudonym>`). `model_proxy` walks the stream request by request and returns the exact
one-shot output (one chunk per received chunk whose data is present - that is the one-shot
granularity of the decoder, D-032), the status, the range the proxy may have consumed (exact
except inside a chunked body), the D-017 / D-040 waiting excuses, and the request boundaries.
`read_output` re-reads an output against the model's heads (canonical chunks required).

### Invariants P1-P7 (`difftest/src/proxy_invariants.rs`)

Checked on every corpus sample (seed 0, and seed 8 = also byte by byte), every generated
stream and every `fuzz_proxy` input, under (TEST_LIMITS, TEST_BODY_LIMITS) and (TINY_LIMITS,
TINY_BODY_LIMITS):

- **P1** one-shot output == model output byte for byte; status equal (or the permitted
  D-017 head wait / D-040 body wait under their conditions); consumed within the model's range.
  Fragmented: same heads, canonical chunks, same contents (prefix for the partial last request;
  Content-Length octets never withheld).
- **P2 (no smuggling)** the one-shot OUTPUT re-read by (a) ironhttp's M2 request reader with
  `out_limits`, (b) httparse + a simple CL/chunked framer, (c) hyper (corpus test, runner), (d)
  nginx behind its proxying front (`scripts/difftest.sh`, nginx-gated test): exactly the
  complete forwarded requests with identical bodies (lengths for hyper / nginx), then at most
  the partial last one. A reference that REFUSES a forwarded request and reads nothing after it
  is counted as "stricter" (grouped by cause: method not `[A-Z_]+`, line > 8 kB, > 100 fields,
  partial body at EOF); reading more or other requests is a failure.
- **P3** 1-3 random cuts, cuts around every request start / body start / end, and byte by
  byte (every 8th seed, streams <= 400 octets): P1 (fragmented form), P5-P7, same status.
- **P4** the output through a second proxy (limits `out_limits`, pseudonym `second-hop`):
  P1/P5-P7 for it, never Rejected/Closed, the same requests with the same contents and framing,
  heads equal up to the framing line and its own trailing Via line.
- **P5** probing step after Rejected/Closed consumes/emits nothing; after every step `idle()`
  == "consumed ends at a model request boundary".
- **P6** after every step: output <= (8 + 8) x consumed.
- **P7** no panic; a `NeedInput` step that consumed nothing saw fewer than max_head_len +
  max_trailer_len octets and: at a boundary, no complete head (model Accept, or Reject outside
  D-017) in them; inside a Content-Length body, nothing; inside a chunked body, no complete
  body.

### Corpus

`Expect (M3 proxy)` column of SAMPLES.md (hand-written in `corpus/gen.py`: `M3_HAND` for the
46 M3 samples, `M3_OLD` for every older sample the M2 column accepts; M2-rejected samples are
`reject`). `ironhttp_meets_every_proxy_expectation` requires model == column, runs P1-P7 (with
hyper) on every sample and pins the permitted waits (A11/01, 04, 07, 10, 11: D-017; A18/03:
D-040) and the one hyper refusal (A15/30: 129 fields > hyper's 100). Exact output octets of 38
samples are written by hand in `difftest/tests/proxy_expected.rs`.
`proxy_checker_detects_differences` guards against a vacuous P1/P2.

### Generator (`gen_proxy::bulk_proxy_stream`)

1-4 pipelined requests; 55 % "clean" (only accepted features), the rest drawn from: 14
methods incl. `get`, CONNECT, TRACE; origin targets incl. `//x` and pchar edge cases, bad
octets, `*`, authority-form, absolute-form with equal / case-differing / mismatching / port /
userinfo / `HTTP:` / `https:` authorities, empty path, query only; Host missing / duplicated /
invalid; 17 ordinary + hop-by-hop fields, 14 rare ones (Expect, look-alikes); Connection lists
with nominations, `close` in any case, empty and non-token elements, refused options; bodies
none / CL (incl. 0) / chunked (upper-hex sizes, trailers incl. framing names) with
request-shaped content; name-case and OWS games; 12 % of requests get one M1/M2 mutation of
`gen.rs`; 8 % truncated, 5 % trailing junk.

### Fuzzing (`fuzz_proxy`)

`fuzz_proxy` runs `ProxyChecker::check` (P1-P7; P2 with the two offline readers) under both
limit sets; the first two input octets pick the cuts; dictionary `fuzz/proxy.dict`. Last run
(2026-11-14, `scripts/fuzz.sh 330 fuzz_proxy`): 510 508 executions in 331 s (about 1 540/s),
cov 3485, peak RSS 524 MB, **no crash, no invariant violation**. Results of the bulk and nginx
runs: docs/TRIAGE.md "M3".

## M4: response side and connection

### Test shell (`difftest/src/conn.rs`)

`Harness::new(&ConnLimits)` creates `Conn::new` with `TEST_CONN` (request side as M3; response
heads `TEST_LIMITS`, response bodies `TEST_BODY_LIMITS`, `max_interim` 3) or `TINY_CONN`
(response heads 120 / 3 / 48, `TINY_BODY_LIMITS`, `max_interim` 1). `client(bytes)`,
`upstream(bytes)`, `client_eof()`, `upstream_eof()` buffer what arrives and `pump()` delivers it
the way a compliant M5 shell must: upstream octets and the upstream end before client octets
(S-11); client octets only while `want_client_read`, re-offered at once when it turns true
(S-10); after a step that consumed something, the same side again until a step consumes 0 or
closes (S-14); an end of stream only once that side's buffer is empty or its last step
consumed nothing (S-15); nothing after `close` except one probing step (`probe_after_close`)
that must do nothing (S-9). After EVERY step it checks: consumed <= input, ends of stream
consume 0, only ClientData writes upstream, nothing happens after close, UpstreamEof closes,
`want_client_read` false when closed or after the client end, `uo <= (8+p) ci` and
`co <= (8+p) ui + 73` (contract (ii)). `step_raw` bypasses the discipline (fuzzer, F3 demo).

### Model (`difftest/src/resp_model.rs`)

From RFC 9112 §2.1, §4, §5, §6.3 and D-073..D-100, not from core/. `model_resp_head` (status
line by the ABNF, M1 field lines, M1 limits; decides at the first CRLF CRLF or at the limit,
with a `hopeless` label for waiting heads), `model_resp_framing` (rule 1 with D-077/D-078,
rule 2 D-079, rules 3-6 via the M2 `model_framing`, rule 8), `model_resp_acceptable` (+101,
Connection syntax / refused options, look-alikes), `forward_head` (kept fields, kept CL for
HEAD/304, `transfer-encoding: chunked` for chunked and close-delimited, `connection: close`
when `closes_after`, Via), `error_response`, `model_answer` (one answer delivered in one piece:
exact client octets, upstream octets consumed, end = Complete / Wait / Bad502 / Abort), and
`read_client`: a strict RFC 9112 client reader that pairs responses with request methods in
order and requires self-delimiting, canonical output.

### Invariants and checks (`difftest/src/connrun.rs`)

- **H1** ironhttp's response head Complete => httparse (response mode) Complete with the same
  status, fields and consumed length (reason too when UTF-8).
- **H2** ironhttp head verdict == model (Incomplete vs Incomplete regardless of the hopeless label, D-100).
- **H3** streaming: prefixes are Incomplete or the final answer; Reject is permanent.
- **Exchange** one request + generated upstream octets through the core: one-shot client octets
  == `model_answer` exactly (loose for aborted / waiting chunked bodies: heads exact, content a
  prefix); fragmented (1-3 cuts, every 4th seed byte by byte) heads exact, content equal,
  chunks canonical; close iff the model says so; both limit sets.
- **Connection property** (`conn_property`): client stream from `gen_proxy::bulk_proxy_stream`,
  one generated answer per request the M3 model forwards (15 % mutated), both cut at random
  points and released in a random order a network allows (an answer only after its request
  head went upstream; 3 % release one early = unsolicited), ends of stream at the end. Checks:
  harness clean and closed; upstream output re-read by httparse + a CL/chunked framer
  (`read_upstream`) is well-formed and equal to the M3 model's forwarded heads; client output
  read by `read_client` with those methods is exactly one answer per forwarded request in
  order, each equal (interims, final head, content) to `model_answer` on the octets the
  upstream sent; a 400 only for a request never forwarded or one whose body is refused while in
  progress (D-094), a 502 only for the outstanding request when the model says so; no answer
  follows one that closes (D-085); an incomplete answer only last.

### References

- httparse 1.10.1 `Response::parse`, default config. Lenient (observed): HTTP/1.0, any 3-digit
  status (000..999), missing SP before an empty reason, multiple SP / HTAB separators, bare LF,
  leading empty lines. Strict: obs-fold, whitespace before colon, CTL.
- hyper 1.12.0 client (`client::conn::http1::handshake`, defaults), on a duplex. Parses with
  httparse, so the same head leniencies; additionally accepts (observed): TE+CL (chunked wins),
  identical duplicate CL, CL with leading zeros, TE lists ending in chunked, CL/TE on 1xx/204,
  chunk extensions, 101 (reported as a response), any number of 1xx (skipped), look-alike names,
  Connection nominating framing fields. Rejects: invalid / huge / signed CL at the head.
- nginx 1.26.3 as the UPSTREAM (`difftest/nginx/nginx.conf.in`, server on PORT+3;
  `difftest/src/nginx_conn.rs`): real TCP, `return` (CL), static files (CL, 206, 304 via
  `if_modified_since before`, 404, 405), gzip with unknown length (chunked; `gzip_proxied any`
  because nginx does not compress requests that carry Via), gzip with
  `chunked_transfer_encoding off` (close-delimited), `keepalive_timeout 0` (Connection: close).

### Fuzzing (`fuzz_conn`)

Input = event program (see the target's doc comment): ClientData / UpstreamData / ClientEof /
UpstreamEof in ANY order with raw or template chunks, not restricted to the shell discipline.
Asserts no panic, every per-step harness check, and that a ClientData step after a step that
said `!want_client_read` (connection open) consumes and writes nothing. Last run (2026-11-19,
`scripts/fuzz.sh 660 fuzz_conn`): 4 320 371 executions in 661 s (about 6 500/s), cov 2134,
peak RSS 923 MB, **no crash, no assertion failure**.

### Kani

`resp_model::kani_proofs::status_line_matches_model` (the compiled `parse_status_line` equals
an independent allocation-free model on every line of up to 15 octets, status value included)
and `parse_response_head_short_inputs` (every buffer of up to 6 octets: never Complete, Reject
exactly with CRLF CRLF). Verified 2026-11-19 with the two earlier harnesses in 57 s.

## The pieces

### Verdict and the `HeadParser` trait (`difftest/src/lib.rs`)

    enum Verdict { Accept { method, target, headers: Vec<(Vec<u8>, Vec<u8>)> }, Reject, Incomplete, Unavailable }
    trait HeadParser { fn name(&self) -> &'static str; fn parse(&self, buf: &[u8]) -> Verdict; ... }

`Unavailable` is the sentinel of nginx when it cannot be reached.
Comparison (`compare`) lower-cases field names and compares field order per name only,
because hyper reports names in lower case and groups repeated fields; values, method and
target are compared byte for byte. nginx is compared on method and target only.

### The policy model (`difftest/src/model.rs`)

A hand-written state machine for the M1 policy (HTTP/1.1 only, token method, target
`1*(%x21-7E)`, single SP, CRLF only, no leading empty line, token name directly followed by
`:`, value bytes SP/HTAB/VCHAR/obs-text with OWS stripped), written before the spec existed
and independent of it. It is **not** the spec. `diagnose` rejects at the first bad octet and
says which rule was violated, labelled with the SPEC_DECISIONS entry (this label is what the
triage groups by); `diagnose_limited` adds the three limits of D-015. It is cross-checked
against the hand-written `Expect` column of SAMPLES.md (`model_agrees_with_samples_md`) and,
by I2, against ironhttp on every input.

### Generator (`difftest/src/gen.rs`)

`valid_head(rng)` builds a policy-valid head plus the parse it must yield; `mutate` applies
1-3 of 14 corpus-derived mutations (bare LF/CR, whitespace before colon, obs-fold, control
bytes, random byte, deletion, duplicated line, version games, request-line whitespace,
leading junk, truncation, injected obfuscated TE/CL/Host lines, obs-text byte). It is
dependency-free and deterministic per seed (SplitMix64) rather than proptest-based: a
disagreement is reproduced by its seed alone; there is no shrinking (mutations are small).

### Fuzzing (`fuzz/`, `scripts/fuzz.sh`)

`fuzz_request` (M2) runs `req_invariants::ReqChecker::check` (R1-R6) under (TEST_LIMITS,
TEST_BODY_LIMITS) and (TINY_LIMITS, TINY_BODY_LIMITS); seeds: the corpus; dictionary
`fuzz/request.dict` (CRLF, framing names and look-alikes, `0 CRLF CRLF`, extensions, big hex
sizes). Last run (2026-11-14, `scripts/fuzz.sh 330 fuzz_request`): 1 008 489 executions in
331 s (about 3 000/s), cov 1484, peak RSS 520 MB, **no crash, no invariant violation**.

`fuzz_head` runs `invariants::Checker::check` (I1-I5) on each input under `TEST_LIMITS` and
`TINY_LIMITS`; a violation panics with the input. Seeds: the whole corpus; inputs are capped
at 4096 bytes (`-max_len`), so the big-limit paths are covered by the corpus/boundary tests
and the tiny limits cover the limit logic under fuzzing. Last long run
(2026-11-13, `scripts/fuzz.sh 660`): 5 938 481 executions in 661 s (about 9 000/s), coverage
plateaued (cov 854, 775 corpus units), peak RSS 539 MB, **no crash, no invariant violation**.

### Kani

`cargo install --locked kani-verifier && cargo kani setup` works on this machine (Kani 0.68.0,
CBMC 6.11.0; it installs its own toolchain `nightly-2026-08-21` next to the pinned 1.99.1 and
does not change the default). Two harnesses (four since M4, see "M4" above), both verified on 2026-11-13 (about 1 minute in
total, run under `ulimit -v 3500000`):

- `ironhttp::kani_proofs::parse_request_head_short_inputs` - the *compiled* verified parser
  (ghost code erased, vstd built by Kani's toolchain) on every buffer of up to 6 octets with
  limits 16/12/2: no panic or out-of-bounds access, never Complete, Reject exactly when the
  buffer contains CRLF CRLF. A small independent cross-check of Verus' erasure, nothing more.
- `model::kani_proofs::model_is_panic_free_on_short_inputs` - the policy model.

Kani is not part of `scripts/check.sh`. Keep harnesses tiny: an earlier version that looped
over a 15-byte table made CBMC use more than 5 GB on this 7 GB machine and was stopped.

## Reference implementations: what they are and what they are lenient about

All three are *more than head parsers*: hyper and nginx validate framing headers
(Content-Length, Transfer-Encoding, Host) while reading the head, so a `Reject` from them on a
`head-ok` sample is normally an M2/M3-level rejection, not a head-syntax one. Statements below
marked *(observed)* are what the corpus run shows with the versions pinned in Cargo.lock /
installed here (httparse 1.10.1, hyper 1.12.0, nginx 1.26.3); the tests
`reference_leniencies_are_exactly_the_known_ones`, `references_accept_the_valid_samples` and
`nginx_on_valid_samples` pin them so that an upgrade which changes behaviour is noticed.

### httparse (`difftest/src/httparse_ref.rs`)

Used with `ParserConfig::default()`: all opt-in leniencies off
(`allow_spaces_after_header_name_in_responses`, `allow_obsolete_multiline_headers_in_responses`,
`allow_multiple_spaces_in_request_line_delimiters`, `ignore_invalid_headers_in_requests`, ...;
see https://docs.rs/httparse/latest/httparse/struct.ParserConfig.html). Still lenient:

- **Bare LF as line terminator** everywhere in the head *(observed: A11/01-05)*. httparse 1.10.1
  `src/lib.rs` accepts `\n` wherever it accepts `\r\n` (request line, header lines, final line).
- **Empty lines before the request line** are skipped, CRLF or bare LF *(observed: A11/12, 13)*
  (`skip_empty_lines`; RFC 9112 2.2 "SHOULD ignore at least one empty line").
- **HTTP/1.0** is accepted like 1.1; only the minor version is reported *(observed: A02/05)*.
  Other versions are rejected (`Error::Version`).
- **Bytes >= 0x80 in the request-target** are accepted *(observed: A12/15)* (its URI byte map
  allows them); the target is otherwise any run of visible ASCII.
- Field count is limited only by the array the caller passes (the adapter passes 100, hyper's
  default; more is `TooManyHeaders`) *(observed: A15/05, 06)*. No length limits at all.
- Does not interpret any header: every Content-Length / Transfer-Encoding trick is `Accept`.
- Strict where it matters for M1 *(observed)*: whitespace before the colon, obs-fold, bare CR,
  NUL/CTL/DEL in names and values, non-token names, multiple spaces in the request line are
  all rejected.
- Adapter normalisation: values are passed through `trim_ows` (httparse itself already strips
  leading and trailing SP/HTAB in current versions).

Over 20 000 bulk inputs and the whole corpus, httparse was never stricter than the policy
model and never accepted a head the model accepts with different contents. That is the basis
of fuzz invariant F1/I1.

### hyper (`difftest/src/hyper_ref.rs`)

hyper 1.12.0 `server::conn::http1::Builder` with defaults (plus `half_close(true)` and no header
read timer), on `tokio::io::duplex`. It parses with httparse, so it inherits **bare LF,
leading empty lines and obs-text in the target** *(observed)*. On top of that
(hyper `src/proto/h1/role.rs`, `Server::parse`):

- **Content-Length together with Transfer-Encoding is accepted**; chunked wins and the
  Content-Length field is *removed* from the header map *(observed: all of A01/A02; shows up
  as `BOTH ACCEPT ... 3 vs 2 header fields`)*. RFC 9112 6.3 allows this for a server but says
  it "ought to be handled as an error"; a strict proxy rejects (INDEX A01/A02).
- **Repeated identical Content-Length fields are collapsed into one** *(observed: A07/01)*;
  differing values and comma lists are rejected (`invalid content-length parsed`).
- Content-Length must be 1*DIGIT fitting u64: `+5`, `-5`, `0x5`, empty, overflow rejected;
  **leading zeros accepted** *(observed: A08/05, 06)*.
- Transfer-Encoding: accepted when the *last* comma-separated element of the *last* TE field
  is `chunked`, case-insensitively *(observed: `gzip, chunked`, `identity, chunked`,
  `chunked, chunked`, `, chunked`, two TE lines ending in chunked are all accepted - A05/02,
  03, 05, A06/02-04, 06-08)*; otherwise 400. TE in an HTTP/1.0 request is rejected.
- **Field names are lower-cased**, original spelling and inter-name order are not observable
  (the comparison accounts for this).
- **The target goes through `http::Uri`**: a `#fragment` is dropped *(observed:
  valid/16 reports only `/!"`)*, the scheme is lower-cased *(observed: A16/22 `HTTP://`)*, some byte sequences are `invalid URI`; a target longer than
  65 534 bytes (`MAX_URI_LEN`) is `URI too long` / 414 (A15/01).
- Limits: 100 header fields (`max_headers`), total head buffer about 400 kB (`max_buf_size`);
  beyond that `message head is too large` (431) *(observed: A15/03, 05, 06; 70 kB values and
  methods are accepted)*.
- No Host validation at all: missing, duplicate, empty, mismatching Host are accepted
  *(observed: all of A16)*.
- Chunked body *(notes column)*: chunk extensions are accepted and ignored, including a NUL
  inside one (A14/11); a quoted extension value does not protect a CRLF (A14/05: 2 requests);
  bare LF in chunk framing, overflowing sizes and malformed trailers make the *body* fail
  (`1 req -> 400`), i.e. after the head was already handed to the application.
- M2 run *(observed)*: **chunk-size with leading zeros (A13/07) and with trailing SP
  (`5 SP CRLF`, A13/11, A14/03) is accepted as 5**; **a trailer line ended by a bare LF
  (`X-Trailer: v LF CRLF`) is accepted** (httparse's LF leniency, generated inputs); trailer
  sections and content are not limited (A15/22-29 accepted); look-alike names
  (`Transfer_Encoding`, `Content_Length`) are ordinary fields (A04/14, 15, A07/09, 10: framed by
  the real CL or as no body, A07/10 serves the smuggled GET as a second request); a body cut
  short by the end of input is a body error, which the adapter reports as Incomplete.

### nginx (`difftest/src/nginx_ref.rs`, `difftest/nginx/nginx.conf.in`)

nginx 1.26.3 (Debian package), stock parsing settings, `location / { return 200; }`.
Parser: `src/http/ngx_http_parse.c`; request validation: `src/http/ngx_http_request.c`.

- **Bare LF as line terminator** in request line and header lines *(observed: A11/01, 02, 04,
  05 - the last one yields two responses)*, and **leading empty lines** (A11/12, 13).
- **A line without a colon is silently ignored** *(observed: A09/09 -> 200)*, as is any
  header line nginx considers invalid: `ignore_invalid_headers on` is the default
  (https://nginx.org/en/docs/http/ngx_http_core_module.html#ignore_invalid_headers).
  **Bytes >= 0x80 in a field name** are accepted likewise (A12/14).
- **Control bytes in field values are accepted** except NUL and (as line structure) CR/LF
  *(observed: DEL, 0x01, ESC -> 200: A12/08-10)*.
- **HTTP/0.9**: a request line without a version is answered as a "simple request" without a
  status line *(observed: A11/09, where a bare LF in the target ends the request line)*.
- Stricter than the policy in places *(observed)*: the method must match `[A-Z_]+` (lower-case
  and exotic token methods -> 400: valid/15, 20); asterisk-form and authority-form are refused
  (valid/17, 18); TRACE -> 405; Host is validated (missing, duplicate, list, empty -> 400:
  A16/04, 06-11), userinfo in an absolute-form target -> 400.
- Framing: Content-Length with Transfer-Encoding -> 400; duplicate Content-Length -> 400;
  a Transfer-Encoding value other than exactly `chunked` (case-insensitive) -> 501, and that
  comparison happens **before trailing whitespace is removed**: `chunked<TAB>` and
  `<TAB>chunked`-style values are 501 *(observed: valid/08, A04/08, 09)* - nginx is *stricter*
  than RFC 9110 OWS rules there. **Leading zeros in Content-Length accepted** (A08/05, 06).
- absolute-form: scheme and authority are split off; `$request_uri` (what the adapter reports
  as target) is the path and query only, so every absolute-form sample shows up as
  `BOTH ACCEPT ... target "http://..." vs "/"` (a reporting difference). A Host/authority
  mismatch is **not rejected** *(observed: A16/01, 02 -> 200)*.
- Chunked body: **chunk extensions accepted**; **bare LF accepted in chunk-size lines, after
  chunk data and in the last chunk** *(observed: A11/14-16, A14/08, 09 -> 200 where hyper
  answers 400)*; **malformed trailers are skipped without validation** *(observed: all of
  A18 -> 200)*; a 2^32+5 chunk size is treated as "more data to come" (A13/04).
- M2 run through the proxying front *(observed)*: nginx **reads and accepts malformed
  trailer sections without validating them** (A18/01-06, 10, 11 -> 200), and A18/06
  (`0 CRLF` followed directly by `GET /admin ...`) is answered with ONE response: nginx
  swallows the following request as trailer lines; bare LF in chunk framing accepted
  (A11/14-16) and `2; LF` extension accepted (A14/09: frames a 47-octet body where hyper
  rejects); leading-zero chunk sizes and `5 SP` accepted; look-alike names are dropped as
  invalid headers (`underscores_in_headers off`) so A07/10 is served as two requests;
  `client_max_body_size` (1 MB) is its only content limit; **end of input inside a body is
  answered 400** (ironhttp: Incomplete, D-037 - the same outcome for the client).
- **HTAB is not optional whitespace for nginx around `Host`, `Content-Length` and
  `Transfer-Encoding` values**: `Host:<TAB>localhost`, `Host: localhost<TAB>`,
  `Content-Length:<TAB>0`, `Content-Length: 0<TAB>` are 400 (error log: "client sent invalid
  host header" / "invalid Content-Length"), SP in the same places is fine; an unknown field
  with tabs is accepted *(confirmed with direct probes, 2026-11-13)*. RFC 9110 5.6.3 defines
  OWS as SP / HTAB, and ironhttp (D-013), httparse and hyper strip both - so
  `Content-Length:<TAB>5` is a length for them and an error for nginx.
- With `Expect: 100-continue` nginx sends `100 Continue` first; the adapter skips 1xx responses.
- Limits: request line and each header line must fit `large_client_header_buffers`
  (4 x 8 kB): 414 for the request line, 400 for header lines (A15).
- A `Reject` from the adapter means "first response was not 2xx": 400, 405, 413, 414, 501
  are all mapped to `Reject`; the status is in the notes column.

### Where the references disagree with each other (corpus run, 2026-11-13)

These are the concrete smuggling-relevant gaps between real parsers that the corpus shows;
each is an input that one widely used implementation frames differently from another:

| Input | httparse | hyper | nginx |
|---|---|---|---|
| CL + TE (A01, A02) | accept (no opinion) | accept, TE wins, CL dropped | 400 |
| `gzip, chunked` / `chunked, chunked` / two TE lines (A05, A06) | accept | accept as chunked | 400 / 501 |
| TE `chunked<TAB>` or `<TAB>chunked` alone (valid/08) | accept | accept as chunked | 501 |
| Identical duplicate CL (A07/01) | accept | accept, collapsed | 400 |
| Bare LF inside chunk framing (A11/14-16, A14/08-09) | n/a | head ok, body 400 | 200 |
| Malformed trailers (A18/01-06, 10-12) | n/a | head ok, body 400 | 200 |
| Line without colon (A09/09) | reject | reject | 200 (line ignored) |
| CTL (DEL, 0x01, ESC) in a value (A12/08-10) | reject | reject | 200 |
| obs-text in a field name (A12/14) | reject | reject | 200 |
| LF inside the target (A11/09) | reject | reject | HTTP/0.9 response |
| Missing / duplicate / empty Host (A16) | accept | accept | 400 |
| Lower-case or exotic method, `OPTIONS *`, CONNECT | accept | accept | 400 |
| HTTP/1.0 with TE (A02/05) | accept | reject | 400 |
| 70 kB value / method / OWS (A15/02, 04, 07) | accept | accept | 400 / 414 |

All three accept bare-LF line terminators in the head, leading empty lines and raw bytes
>= 0x80 in the target - precisely the inputs ironhttp rejects by D-001, D-003, D-009/D-010.

## Triage policy

Every disagreement between **ironhttp** and a reference (including the policy model), from
the corpus run, a bulk run, the fuzzer or manual testing, is classified as exactly one of:

1. **Spec decision** - ironhttp differs on purpose. There MUST be an entry in
   SPEC_DECISIONS.md that covers it (`D-<nnn>`); if there is none, the disagreement is not a
   spec decision yet: report it to the lead, who either adds the entry or reclassifies. The
   tester never edits SPEC_DECISIONS.md.
2. **Bug** - ironhttp, its spec, or the test infrastructure is wrong. Report to the lead with
   the reproducing input (corpus file or `--bulk 1 --seed N`); add the input to `corpus/gen.py`
   if it is a new shape. A proven theorem does not make a disagreement a non-bug: the spec
   itself may be wrong.
3. **Reference-implementation quirk** - the reference is lenient, stricter on something outside
   M1's scope (framing, URI syntax, Host), or lossy in what it reports. Cite the reference's
   documentation or source, add it to the section above, and - if the pinned-quirk tests
   need it - to the lists in `difftest/tests/*.rs`.

Rules of thumb:
- `BOTH ACCEPT, DIFFERENT HEAD` between ironhttp and httparse is a **bug** by default.
- ironhttp `ACC` on a `reject-head` sample, or on anything the policy model rejects, is a
  **bug** by default (either in ironhttp/spec or in the model - both must be resolved).
- ironhttp `REJ` where a reference accepts needs a `D-<nnn>`; one row in docs/TRIAGE.md per
  *kind* of input (not per seed).
- ironhttp `INC` where the model says `REJ` is allowed by D-017 and needs no row; ironhttp
  `INC` where a reference `ACC`s is a bug by default.
- Nothing is closed without a row in docs/TRIAGE.md.

## Known gaps / follow-ups

- docs/TRIAGE.md M-1 (canonical spelling can exceed the limits) and M-2 need a decision.
- nginx is used as an origin (`return 200`). For M3 it should also run as a *proxy* in front
  of an echo back-end so that what it forwards can be compared with what ironhttp forwards.
- The nginx adapter cannot see header fields; hyper cannot show name case or cross-name order.
- The reason labels for nginx rejections in the triage are heuristics.
- The fuzzer's inputs are capped at 4 kB; the 64 kB limit paths are only covered by the
  corpus boundary samples, `ironhttp_limit_boundaries` and the tiny-limit runs.
- M2: references are compared on body *length* and request count only; body content and
  trailers are compared with the model only (hyper could report them; nginx cannot).
- M2: nginx's body length is observed through a proxy (de-chunked, Content-Length to the
  back-end); trailers nginx drops are invisible.
- R2 fragments the stream at random/boundary cuts and (for short inputs, every 8th seed)
  byte by byte, not at every possible pair of cuts.
