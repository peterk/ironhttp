# M4 exec notes (part 2: verified exec code)

Both exec traits of `core/src/spec/conn_contract.rs` are implemented and verified against the
frozen contracts. No contract was changed. Nothing is trusted: no assume, no external_body, no
rlimit changes. `scripts/check.sh` prints CHECK PASSED.

| File | Contents |
|---|---|
| `core/src/conn/resp_head.rs` | `RespHeadParser: ResponseHeadParser` (`parse_status_line`, `parse_resp_head_exact`, `parse_response_head`) |
| `core/src/conn/resp_transform.rs` | `RespFramingExec`, `ReqInfo`, `req_info`, `response_framing_exec`, `head_acceptable_exec`, `emit_forward_head`, `emit_error`, and the small writers they use |
| `core/src/conn/machine.rs` | `Conn: ConnectionCore` (state, invariant, one function per transition, one lemma per post-state) |
| `core/src/proofs/m4_exec_head.rs` | The status line read by position, splitting a response head at its first CR, the field loop step, the Reject/Incomplete lemmas |
| `core/src/proofs/m4_exec_hope.rs` | `answer_hopeless` lemmas: `lemma_strip`, `lemma_answer_after`, and the lemmas for head Reject, bad head / too many interims, chunked Reject, close-delimited body over the limit |
| `core/src/proofs/m4_exec_conn.rs` | Bookkeeping lemmas: pushing an answer or an interim head, the end-of-stream flag, and `lemma_fwd_len` (forwarded head <= (8+p) x received) |
| `core/src/proxy/machine.rs` (extended) | `Proxy::reqs_v`, `cur_v`, `lemma_requests_sent`, `in_head`, `new_empty`, `step_shaped` (`step_ok` + `shape_ok`). The trait methods `new` and `step` now delegate to these; the `RequestProxy` impl still verifies. |

## Exec API

```rust
pub struct RespHeadParser;
impl ResponseHeadParser for RespHeadParser {
    fn parse_response_head(buf: &[u8], limits: &Limits) -> ResponseParseResult;
}

pub struct Conn { /* private */ }
impl ConnectionCore for Conn {
    fn new(cfg: &ConnConfig) -> Conn;
    fn step(&mut self, ev: ConnEvent, input: &[u8], out_upstream: &mut Vec<u8>,
            out_client: &mut Vec<u8>) -> ConnStep;
}

// conn/resp_transform.rs (each ensures equality with its spec fn)
pub fn response_framing_exec(fh: &HeadSpans, buf: &[u8], status: u16, info: ReqInfo,
    limits: &BodyLimits, Ghost(req): Ghost<RequestHead>, Ghost(g): Ghost<ResponseHead>) -> RespFramingExec;
pub fn head_acceptable_exec(fh: &HeadSpans, buf: &[u8], status: u16, f: RespFramingExec) -> bool;
pub fn emit_forward_head(fh: &HeadSpans, buf: &[u8], status: u16, reason: &Span, f: RespFramingExec,
    info: ReqInfo, cfg: &ConnConfig, Ghost(req): Ghost<RequestHead>, Ghost(g): Ghost<ResponseHead>,
    out: &mut Vec<u8>) -> bool;  // appends serialize_response_head(forward_response_head(req, g, cfg)); returns closes_after for a final head
pub fn emit_error(s: u16, out: &mut Vec<u8>);  // appends error_response(s), s in {400, 417, 502}
```
The pre- and postconditions of the two trait implementations are exactly the frozen ones. A
response head is handled as a `HeadSpans` with empty method and target (`fields_head`), so the
M2/M3 field-line helpers (framing, Connection scanning, kept fields, look-alikes) apply unchanged.

## Response-head parser

This is the M1 algorithm. The parser finds the first CR LF CR LF that ends within
`max_head_len`. If there is none, it answers Incomplete, or Reject once the buffer has reached the
limit. Otherwise it parses that prefix strictly: first the status line, by position (`"HTTP/1.1 "`,
three digits with a value of 100..599, SP, reason octets), then the field lines with the M1
`parse_field_line`. The answer is Complete or Reject. The contract needs no `resp_limits_wf`.

## The connection state machine

Exec state: `cfg` (a copy), `req: Proxy` (the M3 request side), `rphase` (Idle | Head | Length
| Chunked | Until), `remaining: u64` (Length), `taken: u64` (Until: body octets so far), `dec:
Decoder` (Chunked), `ninterim`, `info: ReqInfo` (whether the outstanding request is HEAD or
CONNECT, and whether it carries "close"), `close_after` (`closes_after` of the final head),
`early` (the final head arrived while the request body was still being forwarded, D-096),
`ceof`, `closed`. All of these are counters or flags, and none of them holds octets. The ghost
fields are the histories `ui` and `co`, `ueof`, the complete answers (`answers`, `ubs`, `aps`),
and the answer in progress (`ib`, `interim`, `hb`, `fin`, `bb`, `pcs`, `pb`, `error`, `cb`).
`hist()` takes `ci` and `uo` from the proxy (`consumed()`, `emitted()`). `view()` takes `reqs` and
`cur` from the proxy (`reqs_v`, `cur_v`).

One `step` does one action:

| state / event | action |
|---|---|
| closed, any | Consume 0, write nothing, record the EOF flag, return close |
| ClientEof | Set ceof. Close unless `awaiting_response` |
| UpstreamEof, Idle / Length / Chunked | Close |
| UpstreamEof, Head | Write 502 and close |
| UpstreamEof, Until | Write `0 CRLF CRLF`, which completes the answer (eos), then close |
| UpstreamData, Idle | Empty input: nothing. Otherwise close (unsolicited, P-4) |
| UpstreamData, Head | Parse the response head. Incomplete: wait. Reject: 502 and close (`lemma_hopeless_head`). Unacceptable head, or more than `max_interim` interim heads: 502 and close (`lemma_hopeless_bad_head`). 1xx: forward it and stay in Head. Final head: forward it, then go to Length / Chunked / Until, and set `early` if the request is still in progress (`cur` Some); for NoBody or CL 0 the answer is complete at once (and the exchange closes anyway, because `cur` is Some) |
| UpstreamData, Length | Forward `min(remaining, len)` octets. At 0 remaining the answer is complete |
| UpstreamData, Chunked | Run the M2 decoder. NeedMore: write the piece as one chunk. Done: write the chunk and `0 CRLF CRLF`, which completes the answer. Reject: close (`lemma_hopeless_chunked`; no 502, because a final head has already been written) |
| UpstreamData, Until | Forward the whole input as one chunk. Over the content limit: close (`lemma_hopeless_until`) |
| answer complete (upstream) | Close if the request is still in progress (early answer), if `early`, if `close_after`, if ceof, or if upstream octets are left over. Otherwise go to Idle |
| ClientData, `awaiting_response` | Consume 0 (back-pressure, D-087) |
| ClientData, otherwise | One `Proxy::step_shaped`. Rejected: 400 if no final head yet, else plain close. A head consumed while Idle: go to Head (the request is outstanding), with `info` from parsing the same prefix again (`lemma_accepts_same`). Body octets, or the body completed: the response side is unchanged |

The M3 `Proxy` already stops at every request boundary. `shape_ok` makes this explicit: a step
either changes no request, or starts exactly one head (the consumed octets), or completes one
request. On the upstream side, one step also does one thing: one head, or one run of body octets.
After a step that consumed some upstream octets, the shell should call `step` again with the
rest. The contract does not require this, but nothing else delivers those octets.

**Invariant** (`inv_c`, five opaque parts):
- `base_ok`: `conn_config_wf`, `req.inv()`, the same proxy configuration, `uo <= (8+p) ci`.
- `done_ok`: the `conn_inv` witnesses: `answers_read`, `pieces_fit_answers`,
  `ui = concat(ubs) + ub`, `co = concat(emit_answers) + cb`, error status, `k <= |heads| <= k+1`.
- `cur_ok`: per phase. Idle: nothing in progress, `cb` is `error_octets` (400/417), and
  `early ==> k >= 1`. Otherwise the outstanding request is `heads[k]`, `info` matches it, and its
  interims are accepted and forwarded. Head: `cb = emit_interims + error_octets`, `!early`, and
  a generated response is a 502 or a 400 while `cur` is Some (D-094). Body: `fin`, the accepted
  final head, `close_after`, and `cb = emit_interims + forwarded head + pb`.
- `body_ok`: Length: `rf = CL(|bb| + remaining)`. Chunked: the M3 decoder facts. Until:
  `taken = |bb| <= max`, and `pb` is canonical chunks of `bb`.
- `open_ok`:
  - always: `co <= (8+p) ui + 73`;
  - while open: no ueof, no error, `!(ceof && !awaiting)`, `!exchange_closes`, and "the proxy is
    closed only while awaiting the answer to a `close` request";
  - while open, the output bound: `co + (8+p)|bb| <= (8+p) ui + |pb|` and `|pb| <= 6|bb|`.

`lemma_inv` derives `conn_inv` and the bounds from these. Every transition ensures `step_ens`,
which is all the trait ensures as one opaque predicate, and the trait `step` only dispatches.

## Amendments after the M4 review (D-094 .. D-098)

- **Case variants (D-095).** `ProxyTransform::transform_head_exec` refuses a method that equals
  GET, HEAD or DELETE ignoring case but is not the exact token (`is_bodiless_case_variant_span`,
  built on `is_bodiless_span` and the new exact comparison `eq_exact_span`). The check sits
  right after the D-066 bodiless-content check; the request is refused with 400 like every other
  unacceptable head.
- **Early close (D-096).** The exec flag `early` is set by `final_body` to "the request is still
  in progress" (`!req.in_head()`) when a final head with a body follows. `close_after_answer`
  closes when `early` is set, so `exchange_closes` (which now includes `v.early`) always closes.
  `early` is never cleared; `cur_ok` keeps it out of the Head phase and requires an answer in
  Idle, which gives `conn_inv` (f). A final head without a body completes the answer in the same
  step, so `fin` is None afterwards and `early` stays false, as (vii) requires; that exchange
  closes anyway because `cur` is Some.
- **400 only while the request is in progress (D-094).** A 400 is written in the Head phase only
  by `client_reject`, which runs only when the proxy is not `awaiting_response`, so `cur` is Some.
  `cur_ok` records this for the Head phase; `lemma_inv` turns it into the new `current_ok` clause.
- **Monotone view (D-098).** `step_ens` gains `view_mono(ov, nv)` (opaque: (vi) and (vii)),
  established by `lemma_mono` in every transition from "requests unchanged or one pushed"
  (`shape_ok`), "answers unchanged or one pushed", and the `early` update.
- **Hardening.** The extra conjunct of `request_acceptable` made `Proxy::chunk_done` exceed its
  rlimit (every `transform_request_head` term unfolds it). `proxy/machine.rs` now passes the
  transform facts as the opaque `head_maps` / `req_maps` and unfolds them only in
  `lemma_head_maps_req`, `lemma_req_maps` and `complete`; the last-chunk literal is written by
  `push_last_chunk`. `theorems_m4::lemma_cur_not_answer_some` was split (see
  M4_ADVERSARIAL_REVIEW.md, post-amendment appendix).
- Tests outside core: the difftest proxy model (`difftest/src/proxy_model.rs`, `R_CASE_VARIANT`)
  refuses case variants too, and the corpus expectation of `valid/20-lowercase-method.http`
  (`get`) is now `reject` (`corpus/gen.py`, SAMPLES.md regenerated).
- `prove_thm_client_limits_exist` (theorems_m4.rs): the witness limits are the bounds of
  `client_limits_ok` taken exactly (`witness_client_head_limits`), and the proxy's response body
  limits.

## Amendment (D-104 .. D-106, client compatibility, 2026-11-20)

- **GET/DELETE with content closes (D-104).** `ReqInfo` gained `gd` (`matches_gd(req, bl)`:
  `content_on_get_delete` for the proxy's request body limits), computed in `req_info` from the
  exact method (`eq_exact_span`) and `request_framing_exec`. `emit_forward_head` closes (and
  writes "connection: close") when `info.gd`, so `close_after == closes_after(..)` as before and
  `exchange_closes` closes. conn_inv (g) is the new `done_ok` conjunct
  `no_gd_before_last(heads, bl)` (opaque; revealed in `lemma_inv`, `Conn::new` and the growing
  case of `lemma_client_progress`, where the previous request cannot be `gd` because its
  completed exchange would `exchange_closes` and the connection is open). `complete_answer` takes
  it as a precondition; callers supply it with `lemma_gd_carry` (same started heads).
- **417 required (D-105, contract (iv)).** `t_client` already parses the head when no request is
  outstanding (for `ReqInfo`); it now also computes `ebad = expect_bad_exec(..)` and proves
  `ebad == expect_head(input, hl)` (`lemma_expect_head_at` with the M1 uniqueness
  `lemma_accepts_same`; `lemma_no_expect_head` for Incomplete / Reject). `client_reject` writes
  417 instead of 400 when the phase is Idle and `ebad` (Idle is exactly `cur is None` there);
  `lemma_add_400` takes the status (400, or 417 in Idle); `step_ens` has the new 417 clause.
- **204 + "Content-Length: 0" (D-106).** `response_framing_exec`: ContentLength(0) on a 204 is
  NoBody. `emit_resp_framing_field` takes the status and writes nothing for NoBody on 1xx/204.
- **Theorems.** `prove_thm_resp_framing_1xx_204` (restated), new
  `prove_thm_forward_1xx_204_no_framing` (via `lemma_forward_1xx_204`: kept fields are never
  TE/CL, the framing part is empty, "connection" and "via" are not framing names) and
  `prove_thm_get_delete_content_last` (conn_inv (g) plus `closes_after`).
- **Hardening (no rlimit raised).** `lemma_length_done`, `lemma_final_nobody`,
  `lemma_chunk_more`, `lemma_length_more` and `lemma_until_a` `hide(closes_after)` (they only
  carry the equality `close_after == closes_after(..)`); `lemma_length_done`,
  `lemma_length_more` and `t_up_length` also `hide(content_on_get_delete)`, and
  `lemma_length_done` delegates its two sequence facts to `lemma_length_done_wire` /
  `lemma_length_done_emit` (it exceeded its rlimit after the amendment). `emit_forward_head`
  takes the close decision from the new exec fn `close_decision` and hides `closes_after`.
  Survey with `--rlimit 7` over the whole crate (default 10): still above 70 % of the default
  are `lemma_length_done` (conn/machine.rs; the remaining cost is vstd sequence axioms on the
  heads/answers sequences), `emit_error` (unchanged code) and `adversarial::m2_chunked::lemma_after_chunks`
  (unchanged).

## Memory

The proxy keeps the following besides the output vectors:
- one copy of the configuration (in `Conn`, and again inside `Proxy`);
- the constant-size M3 proxy, and one constant-size response `Decoder`;
- scalars.

The calls it makes allocate only spans:
- the field-span Vecs of a parsed request or response head (at most `max_fields`);
- the trailer spans of a decoder Done.

Each is dropped within the step. No client or upstream octet is stored. A step that consumes 0
and does not close leaves fewer than `wait_bound` client octets or `max(resp max_head_len,
max_trailer_len)` upstream octets in the shell's buffers (the progress clauses).

## Spec concerns and observations

- No contract clause was found unsatisfiable. The suspected case, a close-delimited body over the
  limit (M4_SPEC_NOTES U-10), is satisfiable as frozen. Consume 0 and close: `answer_hopeless`
  holds because an UntilClose answer must have `eos`, so it ends at the end of the octets
  considered, and its body then exceeds the limit (`lemma_hopeless_until`).
- 417 is never generated. Every rejected request gets 400, which `error_justified` always allows.
  The contract permits 417 for a head with Expect but does not require it.
- Pairing a request head with its `info` needs the request head to be parsed twice: once by the
  connection and once inside the proxy. The cost is bounded by the head limit.

## What is NOT proven

- Liveness beyond the progress clauses: for example, that the shell calls again while
  unconsumed upstream octets remain after a step that consumed some.
- O(input) running time. Recursion depth of the decimal and hex writers (as M3).
- The shell obligations S-9 .. S-11 (M4_SPEC_NOTES 3.5) and everything listed as UNSURE there.
