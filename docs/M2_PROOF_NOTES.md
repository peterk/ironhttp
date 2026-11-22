# M2 proof notes (message framing)

Gate: `scripts/check.sh` -> CHECK PASSED (428 verified, 0 errors; every function also
verifies at `--rlimit 5`, i.e. at half the default resource limit).

## Architecture

| file | content |
|---|---|
| `core/src/framing.rs` | exec framing: `RequestFraming: FramingDecision` |
| `core/src/body/decoder.rs` | exec streaming decoder: `Decoder: BodyDecoder` |
| `core/src/body/serialize.rs` | exec chunk serializer: `ChunkSerializer: BodySerializer` |
| `core/src/proofs/framing.rs` | `field_values` lemmas (none / one / two entries, push) |
| `core/src/proofs/numbers.rs` | hex/decimal prefix lemmas, `hex_digits` correctness, 16-digit bound |
| `core/src/proofs/chunked.rs` | chunked-body grammar: decomposition (`chunked_rest`), uniqueness, prefix-freeness, building bodies |
| `core/src/proofs/decoder.rs` | decoder grammar position `ChunkPos`, reading lemma, viability, trailer scan lemmas |
| `core/src/theorems_m2.rs` | `prove_thm_xxx() ensures thm_xxx()` for every statement of `spec/theorems_m2.rs` |

## Exec API

```rust
impl FramingDecision for RequestFraming {
    fn request_framing_exec(head: &HeadSpans, buf: &[u8], limits: &BodyLimits) -> (f: FramingExec);
}
impl BodyDecoder for Decoder {
    fn new(framing: FramingExec, limits: &BodyLimits) -> (d: Self);
    fn decode(&mut self, input: &[u8]) -> (r: StepResult);
}
impl BodySerializer for ChunkSerializer {
    fn serialize_chunk_exec(data: &[u8], out: &mut Vec<u8>);
    fn serialize_last_chunk_exec(trailers: &Vec<FieldSpans>, buf: &[u8], out: &mut Vec<u8>);
}
```
Contracts are exactly the frozen trait contracts in `spec/body_contract.rs`.

## Framing

One pass over the field lines: counts exact Transfer-Encoding / Content-Length names
(remembering the first index of each) and detects look-alike names (`eq_folded` with one of
the two names but not an exact case-insensitive match, D-039). Look-alike -> Invalid first,
then the decision of `request_framing`. Content-Length parsing compares against the limit
before each multiply/add, so no overflow for any digit count.

## Decoder state machine and invariant

`Decoder` holds `kind` (NoBody / Length / Chunked), `phase`, two u64 counters (`acc`,
`total`), three limit words, `done`, and ghost `framing`, `progress`, `pos`.

- NoBody: Done at once, nothing consumed.
- Length: `acc` = octets still to come; hands out `min(acc, input.len())` octets as data;
  Done when `acc` hits 0. Invariant: consumed == data, consumed.len() + acc == n.
- Chunked, phases Start -> Size -> SizeCr -> Data -> DataLf -> Start (one chunk), or
  Start -> Zero -> ZeroCr -> Trailer (last-chunk line). Framing octets are consumed one at
  a time; a run of chunk-data is handed out in one stretch and the step returns.
  The ghost `ChunkPos` (whole chunks `p` with their data, the current size digits, the
  current chunk's data so far) is the grammar position; `pos_wf` is the invariant:
  `p` is whole strict chunks, digits form a strict chunk-size, and
  **content so far + size of the current chunk <= max_content_length**. A size digit is
  only consumed if the new value keeps that bound (checked before multiplying), so the
  limit is checked before any size line completes and before any data is handed out.
- Trailer phase: the whole trailer section incl. the final CRLF must be in one input; it is
  scanned (M1 `parse_field_line`) only up to `max_trailer_len` octets, consumed in one
  piece and answered Done; otherwise wait (consume nothing) while input < max_trailer_len,
  else Reject.

Why the contract holds (`lemma_pos_reading`): every chunked body that agrees with the
consumed octets of a well-formed position is longer than them, has the handed-out data as
a prefix of its content, and its next octet satisfies `pos_next_ok`. This gives
"no complete prefix" and "data committed" for NeedMore and justifies every Reject
(an octet failing `pos_next_ok`). Viability (`can_still_complete`, new in the amended
contract) is `lemma_pos_can_complete`: from every well-formed position an explicit
completion exists — fill the current chunk's remaining data with zero octets, CRLF, then
`0 CRLF CRLF` (needs `body_limits_wf`: max_trailer_len >= 2), using the content bound in
`pos_wf`. For Length the witness is `n - consumed` zero octets.

A NeedMore step that consumes nothing only happens on empty input (Length / chunk framing)
or in the Trailer phase while input < max_trailer_len (bounded waiting, D-040).

## Memory bound

O(1) decoder state (no buffers). The only allocation is the trailer `Vec<FieldSpans>`,
at most `max_trailer_fields` entries, returned with Done; the trailer scan reads at most
`max_trailer_len` octets of the input. Data and trailer values are spans into the caller's
input (zero copy). `emit_hex` recursion depth <= 16.

## Theorems proven (all of spec/theorems_m2.rs)

framing: no_body_iff, chunked_iff, content_length_iff, lookalike_invalid, te_and_cl_invalid,
te_not_chunked_invalid, duplicate_te_invalid, duplicate_cl_invalid, bad_cl_invalid;
chunked: chunked_unambiguous, chunked_prefix_free, chunked_structure, chunk_size_line_strict,
trailers_valid; request: request_boundary, first_request_unique, a17_request_end;
serializer: hex_digits_correct, serialize_chunked_correct, serialize_body_correct,
serialize_body_roundtrip; decoder: decode_done_unique.

## Not proven / open

Nothing in the M2 brief is left unproven. Composition "M1 head parse + framing + decoder
Done = `wire_request`" is not a frozen statement (the adversarial review has it as
`lemma_head_then_body_is_request`); it is M3 work.
