# M4 proof notes

All 18 theorems of `core/src/spec/theorems_m4.rs` are proved in `core/src/theorems_m4.rs`.
Each one is a `prove_thm_xxx()` with `ensures thm_xxx()` and no `requires`. No trusted
constructs. Whole crate: 992 verified, 0 errors (910 before M4). `scripts/check.sh`: CHECK PASSED.

## Files
- `proofs/m4_head.rs`: status-line facts (`lemma_status_digits`: the three digits determine the
  status), the CR/LF shape of a response head (`lemma_gen_head_shape`, the M1 argument for any
  line-like first line), uniqueness, prefix-freeness, validity, the serializer, and
  `lemma_resp_ser_accepts` (a canonical head whose lines fit is accepted).
- `proofs/m4_transform.rs`: the forwarded head = kept ++ framing field ++ close ++ Via
  (`lemma_fwd_fields`); `lemma_rf_facts` (the framing field the proxy writes, per framing);
  `lemma_fwd_field` (facts for each forwarded field); `lemma_fwd_fv` (the forwarded TE/CL values
  are those of the proxy's framing field; no look-alike).
- `proofs/m4_error.rs`: generated responses: `lemma_error_framing` (ContentLength(0) under any
  limits), `lemma_error_head`, `lemma_error_answer`.
- `proofs/m4_answer.rs`: prefix helpers; `loose_interims` / `loose_answer` (an answer with
  `wire_response_head` in place of `resp_accepts`, so no head limits); `lemma_heads_prefix` (two
  readings that start the same stream have the same heads, by induction over the interim heads,
  using head prefix-freeness and uniqueness); `lemma_resp_framing_same` (framing under two body
  limits, neither Invalid, is the same); `lemma_resp_body_prefix` (via M3 `max_bl` /
  `lemma_body_mono` and M2 `lemma_wire_body_unique`); `lemma_loose_answer_prefix`,
  `lemma_answer_prefix`, `lemma_answers_unique`.
- `proofs/m4_output.rs`: `lemma_cl_value_len` (a canonical CL value <= u64 max has <= 20
  digits); `lemma_resp_in_head`; `lemma_fwd_accepts` (forwarded head accepted under
  `client_limits_ok`); `lemma_emit_body`, `lemma_emit_answer_wire`, `lemma_emit_answer_loose`,
  `lemma_emit_interims_wire/_loose`.
- `proofs/m4_incomplete.rs`: `lemma_chunks_never_body` (canonical chunks without the last-chunk
  are never a chunked body, induction with M2 `lemma_chunk_same`); `lemma_interims_not_answer`;
  `lemma_stream_prefix_loose`; `lemma_progress_not_body`.

## Per theorem
- head unique / prefix_free / valid / serialize_correct: M1 structure with the status line.
- resp_framing_bodiless: by unfolding. 1xx_204, pinned, attacks: from the M2 framing theorems
  applied to `fields_only(h.fields)` (attacks: also under `any_length` for HEAD/304).
- forward_response_valid / framing / clean: `lemma_fwd_field`, `lemma_fwd_fv`; framing by cases
  on the branch of `response_framing`.
- error_responses: `lemma_error_head`, `lemma_error_answer`.
- answer_boundary: `lemma_answer_prefix` with the first eos flag false. answers_unique:
  `lemma_answers_unique` (induction; only the last answer may carry eos and it then ends at the
  end of the same stream).
- conn_proxy_inv: `tail_ok` gives `partial_ok`.
- pairing: witnesses from `conn_inv`; `lemma_emitted_answers` (each emitted answer is a wire
  answer of the forwarded one under the client limits, then uniqueness).
- error_paired: the k emitted answers, then the forwarded interims and the error response as one
  answer (`lemma_error_last`).
- incomplete_never_read: any reading of `h.co` as k+1 answers starts with the emitted k answers
  (`lemma_stream_prefix_loose`, done with loose answers because `client_limits_ok` is not a
  premise and may be unsatisfiable in usize); the remaining octets (interims only, or interims +
  final head + body in progress) are not one answer.

## Checked doubts (M4_SPEC_NOTES U-9)
- `client_limits_ok` constants (+1 line, >= 36, >= 9 + p, +3 fields, head growth
  `max_fields + 68 + p`) suffice: proved in `lemma_fwd_accepts` (framing line <= 38 octets incl.
  CRLF, "connection: close" 19, Via 11 + p).
- the 73-octet bound and the 31-octet line of the error responses: proved (`lemma_error_head`).
- Not checked: the output bound `(8 + p) * ui + 73` (not used by any M4 theorem) and the
  uniqueness of the `ConnView` decomposition (U-2; not stated as a theorem).

## Notes
- In `prove_thm_error_responses` the `len() <= 73` conjunct needed a separate quantified assert
  (trigger detail); no spec issue.
- `lemma_forward_valid` / `lemma_forward_framing` live in `theorems_m4.rs` and are used by the
  proof files (crate-internal paths).
- No counterexamples found; no frozen statement needed changing.
