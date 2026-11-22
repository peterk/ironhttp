# M3 exec notes (part 2: verified exec code)

Both exec traits of `core/src/spec/proxy_contract.rs` are implemented. They are verified against the
frozen contracts with no changes to the contracts. Nothing is trusted: no assume, no external_body,
no rlimit changes. `scripts/check.sh` prints CHECK PASSED: 876 verified, 0 errors, about 1 min
(after the spec amendment D-066..D-072, see "Amendment" below).

| File | Contents |
|---|---|
| `core/src/proxy/helpers.rs` | Exec helpers, each with an `ensures` that equates it with its spec fn: name literals, `push_lit`, `emit_decimal` (`decimal_digits`), `is_token_span`, `is_path_query_span`, `is_authority_span`, `eq_ic_spans`, `count_named` (`field_values` count and first value), `trim_span` (`trim_ows`), `elem_query` / `value_query` / `conn_query` (questions about `list_elements` / `conn_options`) |
| `core/src/proxy/transform.rs` | `ProxyTransform: HeadTransform`, `absolute_parts`, `is_hop_by_hop_span`, `emit_kept`, `emit_framing_field`, `emit_via`, `emit_request_line`, `emit_transformed` |
| `core/src/proxy/machine.rs` | `Proxy: RequestProxy` (state machine, invariant, step functions) |
| `core/src/proofs/m3_exec_lists.rs` | Lemmas for list scanning (`comma_pos`, `list_elements`, `trim_ows`), `authority_len`, `elements_of`, `kept_fields` push, `qholds` / `any_q` |
| `core/src/proofs/m3_exec_machine.rs` | Lemmas for the machine: appending a request, chunked start, the Reject lemmas, `lemma_not_ended`, the amplification lemmas |

## Exec API

```rust
pub struct ProxyTransform;
impl HeadTransform for ProxyTransform {
    fn transform_head_exec(head: &HeadSpans, buf: &[u8], cfg: &ProxyConfig, out: &mut Vec<u8>)
        -> Option<HeadVerdict>;
}

pub struct Proxy { /* private */ }
impl RequestProxy for Proxy {
    fn idle(&self) -> bool;   // ensures b == at_boundary(consumed(), config())
    fn new(cfg: &ProxyConfig) -> Proxy;
    fn step(&mut self, input: &[u8], out: &mut Vec<u8>) -> ProxyStep;
}
```
The pre- and postconditions are exactly the frozen ones in `proxy_contract.rs`.

## HeadTransform

Every conjunct of `request_acceptable` is checked first, on spans of the caller's buffer, and
nothing is written during the checks. The checks run in this order: framing (the M2
`RequestFraming`), CONNECT/TRACE, exactly one valid Host, origin-form or absolute-form (whose
authority must equal Host up to case, and an OPTIONS target must have "/"), the Connection list,
no Expect, and no OPTIONS with Max-Forwards. If any check fails the result is `None` and `out` is
unchanged.

The Connection option checks scan each Connection value from comma to comma and trim OWS from
each item. They prove `found == any_q(elements_of(field_values(fields.take(i), "connection")))`
over the field lines. `connection_ok`, `nominated(fields, name)` and `has_close` are three
instances of that one scan (`lemma_conn_queries`). When every check passes, the forwarded head is
written in one pass: the request line, then the kept fields, then the framing line, then Via, then
CRLF.

Memory: the only allocation is the growth of `out`. Name literals are fixed-size arrays on the
stack, and no Vec is created.

## The state machine

Exec state of `Proxy`:

| Field | Meaning |
|---|---|
| `cfg` | A copy of the configuration (the pseudonym octets and the limits) |
| `phase` | `Head`, `Length` or `Chunked` |
| `remaining: u64` | The Content-Length octets still to come |
| `dec: Decoder` | The M2 decoder. Its state is counters only. |
| `close` | The request in progress carries "close" |
| `closed` | `Rejected` or `Closed` has been answered |

None of these fields holds client octets, so U-5 (chunked withholding) does not arise. Every
decoded piece is written as one canonical chunk in the same step that consumes it. Ghost fields
(erased): `bs`, `reqs`, `outs` and `pieces` are the complete requests. `hb`, `bb`, `head`, `h2`
and `cur` are the request in progress: its head octets, the body octets consumed, its head, the
forwarded head, and the pieces written.

`consumed()` is `concat(bs) + tail` and `emitted()` is `concat(emits(outs, pieces)) + partial`.
Both are derived from the ghost state; they are not stored separately.

One `step` does one action:
- **Closed:** consume 0, write nothing, return `Closed`.
- **Head:** call `parse_request_head(input)`.
  - `Incomplete`: consume 0 and return `NeedInput`. The parser contract gives
    `input.len() < max_head_len`, which is at most `wait_bound`.
  - `Reject`: consume 0 and return `Rejected` (`lemma_reject_head`).
  - `Complete`, but `transform_head_exec` returns None: consume 0 and return `Rejected`
    (`lemma_reject_transform`).
  - `Complete` and accepted: write the transformed head and consume the head. Then:
    - NoBody or Content-Length 0: the request is complete.
    - Content-Length n > 0: go to `Length`.
    - Chunked: create a decoder and go to `Chunked`.
- **Length:** consume `min(remaining, input.len())` octets and copy them to `out` verbatim. When
  `remaining` reaches 0 the request is complete.
- **Chunked:** call `dec.decode(input)`.
  - `NeedMore`: write `serialize_chunk(data)`.
  - `Done`: write `serialize_chunk(data)`, then `0 CRLF CRLF`. Trailers are dropped (D-057). The
    request is complete.
  - `Reject`: consume 0 and return `Rejected` (`lemma_reject_body`).
- **Request complete:** go back to `Head`. If the request carried "close", set `closed` and return
  `Closed`. Otherwise return `NeedInput`.

The invariant is `inv_impl`, made of the following, all checked by Verus:
- `proxy_config_wf(cfg)`.
- `done_ok`: `wire_messages(concat(bs), bs, reqs)`, `proxy_maps`, `pieces_fit` and
  `close_only_last`; `|concat(emits)| <= (8+p) * |concat(bs)|`; while open, no request has "close";
  and after a "close" request the phase is `Head`.
- `body_ok`, in a body phase:
  - the head `hb` is accepted, `transform == Some(h2)`, `close == has_close(head)` and
    `|serialize_request_head(h2)| <= (8+p) |hb|`.
  - Length: `framing == ContentLength(|bb| + remaining)` and `remaining > 0`.
  - Chunked: the decoder's progress is `(bb, concat(cur))`; `!has_complete_body_prefix(bb)`,
    `can_still_complete(bb)` and `data_is_committed` hold; `|serialize_chunks(cur)| <= 6|concat(cur)|`
    and `|concat(cur)| <= |bb|`.

`lemma_inv_facts` turns the invariant into `proxy_inv`, with `bs, reqs, outs, pieces, tail,
partial` as witnesses. It also gives the amplification bound, and `!ends_with_close` while open
(`lemma_not_ended`, a request cannot end inside an incomplete tail).

**Why Rejected is justified.** Let `p` be any accepted stream comparable with
`seen = consumed + input`. Then `p` is a prefix of `seen + ext` for some `ext` (`lemma_ext_of`).
Suppose `p` were longer than the complete requests `bs`. Then T1 (`lemma_stream_prefix2`) puts an
accepted request exactly after `bs` (`lemma_next_request`). Its head is then:
- an accepted prefix of `input + ext`, which contradicts parser Reject; or
- the same head as the one consumed (`lemma_same_head`), which the transform rejects, which
  contradicts `proxy_maps`; or
- its body is a complete body prefix of `bb + input + ext`, which contradicts decoder Reject.

**The amplification bound** `(8 + p) * consumed` holds per step:
- Head: `|out head| <= |hb| + #fields + 49 + p`, with `3 #fields + 14 <= |hb|` (from `lemma_in_head`),
  so the head output is at most `(8+p)|hb|` (`lemma_head_amp`).
- Content-Length: 1 output octet per input octet.
- Chunks: `|serialize_chunk(d)| <= 6|d|` (`hex_digits(n).len() <= n`), and `|d| <=` the octets
  consumed in that step.
- End of a chunked body: `6D + 5 <= 6|bb|`, because a chunked body is at least 5 octets longer than
  its content (`lemma_chunked_body_len`).

The hand-computed factor in M3_SPEC_NOTES U-6 is correct, and the proof needs no slack beyond it.

## Memory

Besides `out`, the proxy keeps the following:
- a copy of the pseudonym, made once in `new`;
- a constant-size `Decoder`;
- a few scalars.

The calls it makes allocate only spans:
- `parse_request_head` allocates the field-span Vec of one head, with at most `max_fields`
  entries. It is dropped at the end of the step.
- `Decoder::decode` allocates the trailer-span Vec on Done, with at most `max_trailer_fields`
  entries. It is dropped at once because trailers are not forwarded.

No client octet is copied into the proxy's own storage. The caller's buffer holds fewer than
`wait_bound` unconsumed octets whenever the proxy answers `NeedInput` with 0 consumed (contract
item iv).

## Amendment (D-066..D-072)

- **HeadTransform.** Two more checks, both before anything is written: after the framing check,
  `is_bodiless_span` (GET/HEAD/DELETE ignoring case) with `framing_is_empty_exec` (D-066); last,
  `has_special_lookalike_exec` (D-067), a scan over the field lines that calls
  `special_lookalike_span` (each of the 14 special names: `eq_folded` and not `eq_ignore_case`).
  Each helper `ensures` equality with its spec fn (`lookalike_of_special` is the per-name
  existential; `lemma_special_lookalike_at` links it to `has_special_lookalike`). New literals
  `lit_get`, `lit_head`, `lit_delete` in helpers.rs.
- **idle().** Returns `phase == Head`. `Proxy::lemma_boundary_iff`: in Head the consumed octets
  are `concat(bs)` (witnesses `bs, reqs, outs`); in a body phase `m3_exec_machine::lemma_not_boundary`
  (via `lemma_no_parse_incomplete`: T1 puts the next request of any reading right after `bs`,
  M1 prefix-freeness gives it the head `hb`, and its body would be a complete body inside `bb`,
  contradicting `body_ok`).
- **Progress clause.** `step_ok` and `lemma_step_ok` carry `waiting_is_justified`. Head phase,
  parser Incomplete: case 2 (`lemma_boundary_iff` + the M1 contract's `!has_accepted_prefix`).
  Length phase: 0 consumed only on empty input (case 1). Chunked phase, decoder NeedMore with 0
  consumed: case 3 from the M2 contract (`!has_complete_body_prefix(bb + input)`), witnesses
  `bs, reqs, hb, head, bb`. All other NeedInput answers consume at least one octet.
- `chunk_done` exceeded its rlimit after the amendment (solver noise from the larger spec). Fixes,
  no rlimit change: the "cn == 0 is impossible" argument moved into `lemma_chunk_done` (new
  ensures `run.len() > 0`), the literal `0 CRLF CRLF` comes from `lit_last_chunk`, and the final
  proof block states `r.consumed > 0` and `!(r.status is Rejected)` before `lemma_step_ok`.

## Amendment (D-103 .. D-105, client compatibility, 2026-11-20)

- **Target octets (D-103).** `helpers::is_path_query_span` now accepts every VCHAR except "#"
  (`0x21 <= b <= 0x7E && b != 0x23`); "%" still needs two HEXDIG. `emit_request_line` hides
  `is_path_query` (it only needs `is_origin_form` as a boolean): with the new octet set the
  unfolded quantifiers had pushed it over its rlimit.
- **Bodiless methods (D-104).** `transform_head_exec`: HEAD (any case) needs `framing_is_empty_exec`;
  GET/HEAD/DELETE (any case) must not be chunked (`framing_is_chunked_exec`). GET/DELETE with
  Content-Length content are accepted; the M3 proxy does not close for them (the connection core
  does, M4 notes).
- **Expect (D-105).** `expect_bad_exec(head, buf)` (`ensures r == !expect_value_ok(..)`): via
  `count_named`, two or more Expect lines, or one whose value is not "100-continue" ignoring case
  (`eq_ignore_case_exec` against `lit_100_continue`). With an Expect line the framing must not be
  empty. The Expect line is forwarded as any kept field.
- **Proofs.** `thm_bodiless_methods` and `thm_transform_clean` re-proved for the restated
  clauses; new `m3_transform::lemma_out_fv_expect` (the forwarded Expect values equal the
  received ones, or there are none when Connection nominates "expect") and `lemma_eq_ic_sym`.
  `lemma_out_fields_facts` lost its "no Expect" conjunct.
- **Hardening.** `m3_exec_machine::lemma_not_ended` exceeded its rlimit after the amendment;
  its longer-reading case moved to `lemma_not_ended_longer` (no rlimit change).

## Solver notes

- `done_ok`, `body_ok` and `step_ok` are `#[verifier::opaque]`. Small fact lemmas reveal them:
  `lemma_head_facts`, `lemma_length_facts`, `lemma_chunk_facts` and `lemma_done_ok_transfer`.
- The step functions are `#[verifier::spinoff_prover]`.
- `proofs/m3_prefix.rs::lemma_partial_chunked` (part 1) now also has `#[verifier::spinoff_prover]`.
  After the new modules were added it exceeded its rlimit when verified inside its module's
  shared solver instance, although it verifies alone. Only the attribute was added; the statement
  and proof are unchanged.

## What is NOT proven

- Liveness beyond contract item (iv) (now including `waiting_is_justified`). For example, that the
  shell eventually offers enough octets.
  That is the caller's job (D-062).
- That exec performance is O(input). The Connection check is O(#fields × |Connection values|)
  per head, which is bounded by the head limit but is not linear.
- Recursion depth: `emit_decimal` recurses at most 20 deep and `emit_hex` at most 16 deep. This
  is clear from the code but not stated as a theorem.
- The 400/close behaviour after `Rejected`, and the upstream handling. Both belong to the shell
  (M5).
- Everything listed as UNSURE in M3_SPEC_NOTES §5 (model scope of T3/T4, HTTP/1.0 upstreams, and so
  on).
