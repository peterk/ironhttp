# M3 proof notes (part 1: theory)

All 16 statements of `core/src/spec/theorems_m3.rs` (12 original, 4 added by the amendment
D-066..D-072) are proved in `core/src/theorems_m3.rs`
(`prove_thm_xxx()`, `ensures thm_xxx()`, no `requires`). Supporting lemmas are in
`core/src/proofs/m3_*.rs`. Nothing trusted, no assume, no rlimit changes. The proofs do not depend
on `core/src/adversarial/`.

| Theorem | Where | Key lemmas |
|---|---|---|
| thm_decimal_digits_correct | theorems_m3 | `m3_numbers::lemma_decimal_digits`, `lemma_decimal_digits_len` (n < 10^k gives at most k digits), `lemma_pow10_20` |
| thm_transform_valid | theorems_m3 | `m3_transform::lemma_out_fields_facts` (each forwarded field is a kept field, the framing field or Via), `lemma_origin_target` (origin-form, VCHAR, not longer than the received target) |
| thm_transform_framing | theorems_m3 | `m3_transform::lemma_out_fv` (field values of the forwarded head for host / TE / CL; no look-alike), `lemma_out_framing` |
| thm_transform_clean | theorems_m3 | `lemma_out_fields_facts`, `lemma_out_fv`, `lemma_not_nominated` (a name that folds to CL/TE/Host/Via is never nominated by an accepted Connection list; uses eq_ignore_case => eq_folded) |
| thm_stream_unique, thm_stream_prefix (T1) | theorems_m3 | `m3_stream::lemma_stream_prefix2`, `lemma_stream_unique2` |
| thm_output_wellformed (T2) | theorems_m3 | `m3_output::lemma_forwarded` (body via `thm_serialize_body_correct`), `m3_limits::lemma_out_accepts` |
| thm_no_smuggling_strict (T3) | theorems_m3 | `m3_output::lemma_output_loose` + `m3_stream::lemma_stream_unique2` |
| thm_lenient_superset | theorems_m3 | `m3_lenient::lemma_lenient_superset`, `lemma_lenient_framing_iff` |
| thm_no_smuggling_lenient (T4) | theorems_m3 | `m3_lenient_out::lemma_emit_canon`, `lemma_lenient_stream`; `m3_lenient_lines::lemma_line_det` |
| thm_emitted_is_prefix (T5) | theorems_m3 | `m3_prefix::lemma_emitted_is_prefix` (split / psk / assemble), `lemma_partial` |
| thm_head_then_body | theorems_m3 | direct: Done gives `wire_body` of the consumed octets |
| thm_bodiless_methods | theorems_m3 | the D-066 conjunct of `request_acceptable` + `lemma_out_framing` |
| thm_boundary_output | theorems_m3 | `m3_boundary::lemma_no_request_in_tail`, `lemma_partial_empty` |
| thm_close_is_final | theorems_m3 | `lemma_no_request_in_tail` (c2 cannot reach into the tail), `lemma_stream_prefix2` (c2 is a prefix run of `bs`), `close_only_last` (so c2 = all of `bs`), the "no tail after close" clause, `lemma_partial_empty` |
| thm_end_to_end | theorems_m3 | `lemma_end_to_end` (moved from the reviewer's m3_chain.rs): `proxy_inv` witnesses (`lemma_inv_parts`) + T3 + T4 |

**Amendment.** Proofs that unfold `request_acceptable` needed no change (the two new
conjuncts are only extra hypotheses for them). `m3_boundary::lemma_no_request_in_tail` is the
one new idea: complete requests `bs`, then a `partial_ok` tail; a run of complete requests that
is a prefix of `concat(bs) + tail` cannot be longer than `concat(bs)`, because its next request
would start at the tail, have the tail's head (`lemma_req_at`, M1 prefix-freeness), and then a
complete body inside the body in progress (Content-Length: too short; chunked:
`!has_complete_body_prefix`).

## Architecture

**Boundaries do not depend on limits (T1, T3).** `m3_stream` defines `loose_request` /
`loose_messages`: `wire_request` / `wire_messages` without head limits. Every `wire_*` is
loose. `lemma_boundary2` compares two loose requests under DIFFERENT body limits `a`, `b`: the heads
agree by M1 prefix-freeness; a framing that is not Invalid is the same under larger limits
(`lemma_framing_mono`); a body stays a body under larger limits (`lemma_body_mono`); so both
readings are bodies under `max_bl(a, b)`, where M2 `lemma_wire_body_unique` applies.
`lemma_stream_prefix2` is induction on the shorter list of messages. T1 instantiates it with equal
limits; T3 compares the proxy's output (loose under the proxy's body limits, `lemma_output_loose`)
with the recipient's reading under arbitrary `hl2`, `bl2`. T3 does not use T2 or `out_limits_ok`.

**T2 limits** (`m3_limits`). `sw(b, max)` is clause 3 of `within_limits`. `lemma_sw_join` glues
two stretch-bounded pieces around a CR LF. `lemma_in_head` reads off an accepted head: request
line <= max_line_len, every field `name ":" value` <= max_line_len, and
`|request-line| + 14 + |serialize_fields(fields)| <= |head| + #fields`. The forwarded head then has
lines <= max_line_len + 1 (kept fields), <= 36 (framing line, using `decimal_digits(n) <= 20` for
n <= u64 max), 9 + p (Via); at most #fields + 2 fields; length <= |head| + #fields + 49 + p.

**T4** (`m3_lenient_lines`, `m3_lenient`, `m3_lenient_out`). Everything rests on
`lemma_line_det`: a lenient line read at a position where the octets hold `L` CR LF (L free of CR
and LF) is exactly `L` CR LF with content `L` (LF ends the line at the first LF; the content may
not end in CR, so the CR goes to the terminator). From it: no leading empty lines before a
canonical request-line (`lemma_no_empties`), the lines of a canonical head are read exactly
(`lemma_lines_canon`), canonical chunks and the last-chunk are read exactly (`lemma_chunks_canon`,
with `lemma_size_full`: a size line whose content is all hex digits has that value), no trailer
lines before the final CR LF (`lemma_no_lines_at_crlf`). The lenient framing decision on field
lines of the strict grammar is exactly `request_framing` when the latter is not Invalid
(`lemma_lenient_framing_iff`; a line is `line_named` iff its field name folds to the name, and the
fold equals case-insensitive equality because there is no look-alike). `canon_msg(e, body)`
packages "every lenient reading of a prefix of a stream starting with `e` is `e` with content
`body`"; `lemma_lenient_stream` is the induction over the stream. The same framing lemma gives
`thm_lenient_superset`.

**T5** (`m3_prefix`). From `proxy_inv`: the complete requests consumed are the first requests of
any accepted continuation (`lemma_stream_prefix2`), so their forwarded spellings agree. For the
request in progress (`lemma_partial`): same head by prefix-freeness; Content-Length: the written
octets are a prefix of the body; chunked: the consumed body is not complete, hence strictly
shorter than the completed body, so `data_is_committed` applies and the written chunks
`serialize_chunks(ps)` extend by one more piece (the rest of the content) to a cutting of the
whole content. Later requests use one piece each.

## Observations / doubts about the statements

- None of the statements turned out false. No restatement needed.
- `out_limits_ok` is about `usize` fields: for very large input limits
  (`max_head_len + max_fields + 49 + p > usize::MAX`) no output limits satisfy it and T2 is vacuous
  for that configuration. T3 and T4 do not depend on it (they hold for any recipient limits /
  no limits).
- `thm_head_then_body` follows directly from the Done clause of `decode_step_contract` (which
  already states `wire_body` of all consumed octets); it is a sanity link, not a deep fact.
- `thm_emitted_is_prefix` does not need `close_only_last` or the "close" clause of `proxy_inv`.
