# M2 adversarial spec review

Reviewer's brief: show that the M2 spec (message framing: `core/src/spec/body_limits.rs`,
`framing.rs`, `chunked.rs`, `request.rs`, `body_contract.rs`, `theorems_m2.rs`, frozen by
SPEC.lock) is too weak, wrong, vacuous or unfaithful to RFC 9110 / RFC 9112, and where it is
not, pin that down with machine-checked obligations.

Result in one paragraph: **no CRITICAL defect in the grammar or in the framing function.**
The message-boundary property holds: I proved it independently of the implementer, from the
definitions, for the whole request (`m2_request::lemma_request_boundary`). Every M2 attack
class is refused for all inputs, and 17 of the 19 statements in `theorems_m2.rs` are proved
provable. **The weak part is the decoder contract.** It never forces a Reject, it does not
constrain the data handed out once the input is invalid, and it does not enforce
`max_content_length` on data handed out (three machine-checked witnesses). The other real
gaps are at the edge to M3: near-miss field names, no "connection is dead" obligation for
`Framing::Invalid`, and a body serializer without a frozen precondition.

| Kind | Meaning in this report |
|---|---|
| **proved** | a Verus lemma in `core/src/adversarial/m2_*.rs`, verified in the isolated copy |
| **read** | I read the text or code and reasoned about it; nothing machine-checked |
| **not checked** | stated so explicitly |

How it was verified (isolated copy, pinned Verus):

- Per module, `cargo verus focus -p ironhttp-core -- --verify-module adversarial::<m>`:
  `m2_framing` 24 verified, `m2_chunked` 23, `m2_request` 9, `m2_decoder` 13, `m2_samples` 46.
  Total 115 items, 0 errors.
- Whole crate, `cargo verus verify -p ironhttp-core`: 384 verified, 1 error. The one error
  is the known rlimit failure of `proofs::lines::lemma_field_line_unique` (not my file, not a
  spec issue). `scripts/check.sh` therefore does not print CHECK PASSED in the copy.
- The textual sections of `scripts/check.sh` (banned constructs, TCB cross-check,
  code outside `verus!`) are clean for my files; SPEC.lock matches; `cargo build` passes;
  `scripts/check-corpus.sh` passes.
- No statement of `spec/theorems_m2.rs` is used as a fact. I do use the proved examples in
  `spec/sanity_m2.rs` and the proved M1 review lemmas.

---

## 1. Findings, ranked

### CRITICAL

None. No ambiguity in `request_framing`, `wire_chunked_body` or `wire_request`; no vacuous
theorem statement.

### MAJOR

**M-1. The decoder contract never forces Reject, and stops constraining data once the input
is invalid.** (proved)
`decode_step_contract`, NeedMore case: clause 1 (`!has_complete_body_prefix(post.consumed)`)
and clause 2 (`data_is_committed`) are both vacuously true once no completion exists, and
clause 3 applies only when nothing was consumed. So on doomed input a step that consumes at
least one octet may answer NeedMore with any data, for ever.

- `m2_decoder::witness_doomed_step_unconstrained`: general form. If the consumed octets are
  doomed, "consumed c >= 1, NeedMore, data = x" satisfies the contract for every `x`, and the
  history stays doomed. By induction a decoder that never rejects is admitted.
- `m2_decoder::witness_u5_arbitrary_data(x)`: Chunked, fresh decoder, input `5;`:
  "consumed 2, NeedMore, data = x" satisfies the contract for every octet string `x`.
- `m2_decoder::witness_content_limit_not_enforced`: content limit 9, input
  `a CRLF 0123456789 CRLF`: "consumed 15, NeedMore, data = the ten octets" satisfies the
  contract. `max_content_length` only makes a later Done impossible; it does not bound what
  is handed out. An endless chunked stream may be passed on without limit.

Is it smuggling-relevant? Not by itself. Done stays exact (`audit_done_is_exact`), and at exec
level the data is a stretch of client-sent input (`StepResult::wf`). But the proxy may
forward a body prefix that is not content of any request, and A15 (bounded body) is not
implied by the contract. The spec author flagged the data half as U5; the "never Reject" and
"limit not enforced" halves are not in the notes.

Suggested change, in `decode_step_contract`, NeedMore case, add a viability clause:

```
&&& (out.consumed > 0 || out.data.len() > 0) ==> exists|ext: Seq<u8>|
        #[trigger] has_complete_body_prefix(framing, limits, post.consumed + ext)
```

(a step may consume or hand out only while the consumed octets can still become a body).
This makes rejection prompt for consumed octets, makes `data_is_committed` non-vacuous, and
enforces the content limit at the chunk-size line. Cost: one completion witness per step.
D-034 must be rewritten; it currently chooses the lax option.

**M-2. Near-miss framing field names are framed as "no framing field".** (proved; D-023, U2)
`samples::witness_underscore_te_is_ignored` (corpus A04/14): the head
`Content-Length: 13` + `Transfer_Encoding: chunked` is `ContentLength(13)`, and
`Transfer_Encoding: chunked` alone is `NoBody`. A back-end that maps `_` to `-` (CGI, WSGI,
PHP conventions) reads both as chunked. `audit_framing_names_exact` proves the match is
exact up to ASCII case: no `_`/`-` folding, no octet >= 0x80, so this is the only near-miss
family left (names with whitespace, CTL or obs-text cannot pass M1).
This is deferred to M3 with status NEEDS-USER-REVIEW. Blunt assessment: if M3 forwards such
a field unchanged, the headline theorem is false against that class of back-end. It becomes
CRITICAL at M3 unless closed.

Suggested change (strict option (b) of D-023, in M2): add to `request_framing` a first branch
"some field name equals `content-length` or `transfer-encoding` after mapping `_` to `-` and
ASCII lower-casing, but is not exactly that name -> Invalid". Alternatively an explicit M3
obligation "such fields are never emitted", stated as a theorem, not a note.
Same family, M3 only: `Connection: Transfer-Encoding` / `Connection: Content-Length`
(a conforming next hop deletes the framing field, RFC 9110 §7.6.1). Not checked here.

**M-3. `Framing::Invalid` carries no "stop reading this connection" obligation.** (read)
RFC 9112 §6.1: "Regardless, the server MUST close the connection after responding to such a
request" (CL + TE). §6.3 rule 4: "MUST respond with the 400 (Bad Request) status code and
then close the connection". §6.3 rule 5: "MUST respond with a 400 ... and then close the
connection". D-037 states the obligation only for a decoder Reject ("After Reject no later
octet of the connection is parsed"). For `Framing::Invalid` no decoder exists and no
statement says the octets after the head are never parsed as a request. That is the classic
smuggling path (answer 400, keep the connection, parse the "body" as the next request).
`m2_request::lemma_a17_request_end` proves the spec side: with Invalid framing there is no
accepted request at the start of the stream at all. Nothing binds the exec loop to it.
D-016 defers status codes; closing is not a status code.

Suggested change: a decision entry (D-039) and a frozen caller obligation in
`body_contract.rs`, next to the D-037 comment: after `FramingExec::Invalid`, after decoder
Reject, and after head-parser Reject, no further octet of the connection is consumed. M3's
state machine theorem must include it.

**M-4. No satisfiability statement for the decoder contract, and the naive one is false.**
(proved for the second half; U6)
M1 had `thm_contract_exhaustive`. M2 has nothing: "for every reachable history and input
some outcome satisfies the contract" is argued by hand only. The naive form (for every
history) is false: `m2_decoder::witness_withholding_step_allowed` plus
`audit_withholding_decoder_gets_stuck` show a history that the contract itself allows
(ContentLength(5), 3 octets consumed, no data handed out, then one more) from which no
`StepResult` satisfies `decode_step_ok`. So implementability depends on the implementer's
`inv`, and the trait gives no evidence that any `inv` works for chunked with trailers and
the `max_trailer_len` waiting bound. I did not machine-check satisfiability (it needs a
spec-level reference decoder).

Suggested change: add a spec-level reference decoder state predicate `reachable(framing,
limits, p)` (histories of the hand-argued decoder in U6) and the statement
`thm_decode_exhaustive`: `reachable(p) ==> exists out. decode_step_contract(.., p, input, out)
&& reachable(advance(p, input, out))`. The implementer then cannot discover late that the
contract is unimplementable.

**M-5. The body serializer has no frozen precondition (M1 finding M-2 again).** (proved)
- `m2_request::witness_serialize_trailer_injection`: `serialize_last_chunk` on the trailer
  (`a`, `CR LF CR LF X`) emits `0 CRLF a: SP CRLF CRLF X CRLF CRLF`; the first 9 octets are a
  complete chunked body and `X CRLF CRLF` is left over as the start of the next message.
- `m2_request::witness_serialize_cl_length_mismatch`: `serialize_body(ContentLength(5), ..)`
  emits six octets when the pieces hold six; no octet string of length 6 is a
  ContentLength(5) body.
- `request.rs` refers to `thm_serialize_body_correct`, which does not exist in
  `theorems_m2.rs`. The existing `thm_serialize_body_roundtrip` covers only pieces that come
  from an accepted body.

Suggested change: add to the frozen spec an exec serializer trait (as `FramingDecision`) whose
`requires` are: every trailer is a `valid_field`; for `ContentLength(n)` the total length of
the pieces is `n` and there are no trailers; framing is not Invalid. And add the missing
`thm_serialize_body_correct`: under exactly those premises
`wire_body(framing, limits, serialize_body(framing, pieces, trailers), concat(pieces), trailers)`.

### MINOR

**m-1. "No withholding of content" rests on `StepResult::wf`, not on the contract.** (proved)
See M-4 lemmas. The contract allows a NeedMore step that consumes and hands out nothing. It
is the zero-copy span (`data.wf(consumed)`) that makes such a decoder unverifiable later. If
the data ever becomes an owned buffer, a decoder may hold back all content until Done.
Suggested: state it in the contract, e.g. for ContentLength in the NeedMore case
`post.data == post.consumed`, or generally "data handed out is maximal up to the octets
consumed" as a comment plus a theorem.

**m-2. Theorem statements: gaps and near-tautologies.** (read, parts proved)
- `thm_framing_method_independent` is true by congruence (`request_framing` reads only
  `head.fields`). It does not state A17. The A17 property ("the request ends exactly at the
  head / exactly n octets later") has no statement. Proved here:
  `m2_request::lemma_a17_request_end`.
- `thm_trailers_valid` restates the conjunct `t.len() <= max_trailer_fields` of the
  definition, cannot yield it for an empty trailer list (no `i`), and says nothing about
  `max_trailer_len`.
- No stream-form boundary statement ("the first request of a stream is unique"). Proved
  here: `lemma_first_request_unique`.
- No statement composes head parser + `FramingDecision` + decoder Done into `wire_request`.
  Proved here: `lemma_head_then_body_is_request`. Nothing ties the `framing` argument of
  `BodyDecoder::new` to `request_framing` of the parsed head (caller obligation, unstated).
- Decoder: only Done-uniqueness is stated. No statement that Reject is final, none that Done
  is exact against other cut points (proved here: `audit_done_is_exact`), none for M-1.
- Attack classes with no statement of their own: A17 (above), A15 body part, near-miss
  names (M-2).
- `thm_serialize_body_roundtrip` requires `trailers_fit` also for NoBody / ContentLength
  (U12; harmless).
- Trigger shape: `thm_framing_content_length_iff` has the single trigger
  `framed_by_content_length(head.fields, n, limits)`. The direction "framing is
  ContentLength(n), so the head is framed by a Content-Length" does not fire unless the
  caller writes that term. Usable, but awkward. No statement loops.

**m-3. Trailer lines are not bound by the head's `max_line_len`.** (read)
`BodyLimits` has only `max_trailer_len`. A trailer field may be longer than any header line
the proxy accepts. If M3 forwards or merges trailers, state the bound there. Also U11: the
canonical trailer spelling can exceed `max_trailer_len`.

**m-4. Documents contradict the frozen spec.** (read)
`docs/M2_SPEC_NOTES.md` §3.5 and U1 and D-036 say the decoder obligation is a predicate plus
a comment; D-038 and `body_contract.rs` have the trait. The module comment of
`body_contract.rs` still says "There are no exec function bodies" (true) but D-037 points to
"comment at the end" which is now the trait doc. `corpus/INDEX.md` lists A17 as
`pending(M3)` although its framing half is M2.

**m-5. RFC latitude points without a decision entry.** (read)
- §6.1 / §6.3 rules 3 to 5: close the connection after a framing error (M-3).
- §7.1.3: after decoding, "Content-Length := length; Remove chunked from Transfer-Encoding".
  How the forwarded head announces the framing is deferred to M3 in a code comment only.
- §6.3: "A server MAY reject a request that contains a message body but not a
  Content-Length by responding with 411". D-035 mentions it in passing; no option list.
- §6.1: 501 for an unknown transfer coding vs 400 (D-022 quotes it; D-016 defers codes).
- §6.1: Transfer-Encoding in an HTTP/1.0 message. Covered in effect by D-007 (only HTTP/1.1
  is accepted); worth one line in D-022.
- RFC 9110 §8.6: "a sender MUST NOT forward a message with a Content-Length header field
  value that is known to be incorrect". M3.
- RFC 9110 §6.5.1 / §6.5.2: `TE: trailers`, forbidden trailer names (D-031 defers; U10).
- CONNECT and Upgrade: after a 2xx to CONNECT or a 101 the stream stops being HTTP
  messages. D-035 makes framing method-independent, which is right for parsing; M3 must
  refuse or special-case them.

Choices that are not the strict option: D-023 (M-2), D-034 (M-1), D-031 option (b) instead
of (c). D-026, D-028, D-030 are stricter than the RFC and correctly flagged.

### NOTE

- **n-1.** `eq_ignore_case` / `ascii_lower` are exact (proved: `audit_eq_ignore_case_exact`,
  `audit_framing_names_exact`): a Content-Length name is 14 octets, each a letter of
  `content-length` in either case, with `-` at position 7. No octet >= 0x80 matches.
- **n-2.** `decimal_value` is a `nat`; nothing wraps. A value of 21 or more digits is above
  every limit (proved: `lemma_a08_long_cl_invalid`). `max_content_length == 0` accepts only
  `0`; `u64::MAX` accepts up to `18446744073709551615`; `18446744073709551616` is Invalid
  under every limits (proved: `samples_cl_values_above_u64`).
- **n-3.** A chunk of size 0 does not exist in `wire_chunks`; every chunk is at most the
  content, so `data.len() <= max_content_length` bounds every chunk-size (proved:
  `lemma_hex_lower`, `lemma_chunks_nonempty_bounded`).
- **n-4.** `hex_value` checked against positional notation by bounds
  (`16^(k-1) <= value < 16^k`, `lemma_hex_lower`, `lemma_hex_upper`) and by the inverse pair
  with `hex_digits` (`lemma_hex_digits_correct`). Not checked against a second, left-fold
  definition.
- **n-5.** Chunk-data containing `0 CRLF CRLF` or a whole request is harmless (proved:
  `lemma_chunked_prefix`, which holds even across different limits).
- **n-6.** Corpus A13/04, 05, 06 (sizes 2^32+5, 2^64-1, 2^63) are not malformed. They are
  refused only when the limit is below the size (the sample lemmas say so in `requires`).
  With `max_content_length = u64::MAX` the proxy starts reading a 16 EiB chunk. Correct, but
  the default limit matters.
- **n-7.** Corpus A18/07, 08, 09 (Transfer-Encoding / Content-Length / Host as trailers) are
  accepted by M2 (U10). A18/12 (unterminated) is incomplete, not invalid. A18/11 (huge) is
  refused only by `max_trailer_len`.
- **n-8.** A04 variants that never reach framing because M1 rejects the head: 01, 02
  (whitespace before the colon: `m1_attacks::lemma_a09_no_ws_before_colon`), 03 (line
  starting with SP: `lemma_a10_no_obs_fold`, `lemma_after_lf`), 04, 05, 06 (VT / FF:
  `lemma_a12_no_ctl`), 07 (CR before CRLF: `lemma_a11_no_bare_cr_lf`). 08, 09, 10 are plain
  OWS around the value, stripped by M1 (D-013), and legitimately Chunked (proved:
  `samples_te_values_chunked`). 11, 12, 13 (inner SP, `x chunked`, NBSP) are Invalid.
- **n-8b.** Corpus A08/07 (`Content-Length:  <HT> 5 <HT>`) is ContentLength(5): M1 strips the
  OWS (D-013). `corpus/INDEX.md` says "whitespace ... reject" for A08 without that exception
  (A04 has it). docs/TRIAGE.md records that nginx rejects HTAB there. Proved:
  `samples_cl_values_numbers`. Decide whether HTAB around a Content-Length is acceptable
  when the back-end is nginx-like; strict option: reject any Content-Length / Transfer-Encoding
  line whose raw value had HTAB.
- **n-9.** Trait cheating (read, not machine-checked): `inv` cannot be `false` because `new`
  must establish it and exec code cannot diverge or panic under the hard rules; `progress()`
  cannot be a constant or a free ghost because `decode` ties `final.progress` to
  `advance(old.progress, input@, r.view(input@))`; an implementation cannot strengthen
  `requires`. I found no way to satisfy the trait with a history disconnected from the
  inputs. Caller-side obligations (re-present unconsumed octets, end of stream, D-037) are
  comments only.
- **n-10.** `wire_body(ContentLength(n), ..)` does not re-check `n <= max_content_length`;
  `request_framing` does. Fine for `wire_request`; a direct user of `wire_body` gets no limit.

---

## 2. Attack class -> lemmas

All in `core/src/adversarial/`. "general" = quantified over all heads / bodies / limits.

| Class | Lemma (module::name) | Says | Status |
|---|---|---|---|
| A01, A02 | `m2_framing::lemma_a01_a02_te_and_cl_invalid(head, limits, i, j)` | TE line at i and CL line at j, any order, case, values, count: Invalid | proved, general |
| A03 | `m2_framing::lemma_a03_chunked_any_case(head, limits, i)` | only framing field is TE with value `chunked` in any ASCII case: Chunked | proved, general |
| A03, A04, A06 | `m2_framing::lemma_a03_te_not_chunked_invalid(head, limits, i)` | TE line whose value is not `chunked`: Invalid | proved, general |
| A03, A04, A06 | `m2_framing::lemma_te_value_shapes(v)` | length != 7, or any non-letter octet: not `chunked` | proved, general |
| A03, A04, A06 | `m2_samples::samples_te_values_chunked`, `samples_te_values_not_chunked` | 8 corpus values are `chunked`; 19 are not (`xchunked`, `chunkedx`, `chunk`, `"chunked"`, Kelvin, `identity`, `chunked;q=1`, inner SP, NBSP, all lists) | proved, concrete |
| A05 | `m2_framing::lemma_a05_duplicate_te_invalid(head, limits, i, j)` | two TE lines: Invalid | proved, general |
| A07 | `m2_framing::lemma_a07_duplicate_cl_invalid(head, limits, i, j)` | two CL lines: Invalid | proved, general |
| A07, A08 | `m2_framing::lemma_a08_bad_cl_invalid(head, limits, i)` | CL line not canonical decimal within the limit: Invalid | proved, general |
| A08 | `m2_framing::lemma_a08_bad_cl_shapes(v)`, `lemma_a08_long_cl_invalid(head, limits, i)`, `lemma_decimal_lower(s)` | empty, any non-digit, leading zero; 21+ digits Invalid under any limits | proved, general |
| A08 | `m2_framing::lemma_a08_good_cl(head, limits, i)` | canonical value within the limit: exactly ContentLength(value) | proved, general |
| A07, A08 | `m2_samples::samples_cl_values_malformed`, `samples_cl_values_above_u64`, `samples_cl_values_numbers` | 16 corpus values malformed (`+5`, `-5`, `-0`, `0x5`, `05`, `010`, `5 5`, `5.0`, `5e0`, `5abc`, empty, Arabic digit, `,5`, `5, 5`, `5, 6`, `5,5`); 3 above 2^64-1; 3 exact numbers (`5` after OWS stripping, 2^32+5, 2^63) | proved, concrete |
| A11, A13, A14 | `m2_chunked::lemma_body_step(b, d, t, limits, j)` | first non-hex octet: 1..16 digits before it, it is CR, LF follows, no leading zero, value <= limit; then data, CR LF, and the rest is again a body | proved, general |
| A11, A13, A14 | `m2_chunked::lemma_a11_a13_a14_size_line(p, chunks, s, d, t, limits, j)` | the same at every chunk boundary | proved, general |
| A13 | `m2_chunked::lemma_a13_long_size(s)` | 17+ digit strict size >= 2^64 | proved, general |
| A11, A13, A14 | `m2_chunked::lemma_stream_step(s, o, n, d, t, limits, j)` | step lemma for a body at `o..n` of a stream | proved, general |
| A18 | `m2_chunked::lemma_a18_end_is_head(e, t)` | end of a chunked body with a request-line in place of `0 CRLF` is an M1 head: all M1 lemmas apply to trailers | proved, general |
| A18 | `m2_chunked::lemma_a18_trailer_octets(e, t, i)` | no CTL, no bare CR / LF, no obs-fold, final CRLF CRLF present, first octet a tchar | proved, general |
| A18 | `m2_chunked::lemma_body_step` (ensures) | `b.len() - 3 <= max_trailer_len`, `t.len() <= max_trailer_fields` | proved, general |
| A11 | `m2_samples::sample_a11_14_..` to `_18_..` (5) | corpus bodies: no prefix of any continuation is a chunked body; doomed | proved, concrete |
| A13 | `m2_samples::sample_a13_01_..` to `_14_..` (14; 04, 05, 06 under `max_content_length < size`) | same | proved, concrete |
| A14 | `m2_samples::sample_a14_01_..` to `_11_..` (11, incl. 05 quoted CRLF, 09 LF smuggle) | same | proved, concrete |
| A18 | `m2_samples::sample_a18_01_..` to `_06_..`, `_10_..` (7) | same | proved, concrete |
| A11..A18, decoder | `m2_decoder::lemma_doomed_reject_only(framing, limits, pre, input, o)` | on doomed input Done violates the contract and Reject satisfies it | proved, general |
| A17 | `m2_request::lemma_a17_request_end(s, hb, head, n, r, head_limits, limits)` | stream starting with accepted head: NoBody ends at the head; ContentLength(k) ends exactly k octets later with those octets as content; Invalid: no request; any method | proved, general |
| boundary | `m2_request::lemma_request_boundary(b1, r1, b2, r2, head_limits, limits)`, `lemma_first_request_unique`, `lemma_body_prefix`, `m2_chunked::lemma_chunked_prefix` | prefix-freeness and unambiguity of `wire_request`, `wire_body`, `wire_chunked_body` | proved, general, independent |

Theorem statements of `theorems_m2.rs` proved provable (`ensures thm_xxx()`):
`m2_framing::audit_framing_theorems_provable` (9 framing statements),
`m2_chunked::audit_chunked_unique_provable` (`thm_chunked_unambiguous`,
`thm_chunked_prefix_free`), `audit_chunked_structure_provable` (`thm_chunked_structure`,
`thm_chunk_size_line_strict`), `audit_trailers_hex_provable` (`thm_trailers_valid`,
`thm_hex_digits_correct`), `m2_request::audit_request_boundary_provable`
(`thm_request_boundary`), `m2_decoder::audit_decode_done_unique_provable`
(`thm_decode_done_unique`). That is 17 of 19; the two serializer statements are not proved (section 3).

Decoder contract, excluded degenerate decoders (all proved):
`audit_idle_decoder_excluded` (always NeedMore, nothing consumed),
`audit_spurious_reject_excluded`, `audit_fresh_decoder` (always Reject; and NoBody /
ContentLength(0) must be Done at once), `audit_done_is_exact` (Done too early, too late,
over-consuming), `lemma_done_unique`.
Admitted (proved witnesses): see M-1, M-4, m-1.

---

## 3. Stated, unproven

- `thm_serialize_chunked_correct`, `thm_serialize_body_roundtrip`: not attempted. I see no
  reason they fail (read).
- Satisfiability of `decode_step_contract` on reachable histories (M-4, U6).
- Trait-level cheating analysis (n-9): by reading, no throw-away implementation built.
- Whole-file corpus samples (head and body together) for A01 to A08 and A17: the framing
  lemmas are proved on abstract heads and on the field values taken from the files; I did not
  generate per-file proofs that the head octets parse to that head.
- A04/01 to 07 as M1 rejections: general M1 lemmas cited; no per-file lemma written here.
- A18/11 (trailer over the limit) as a concrete sample; the general bound is in
  `lemma_body_step`.
- `hex_value` against a second independent definition (n-4).

## 4. Files

- `core/src/adversarial/m2_framing.rs`, `m2_chunked.rs`, `m2_request.rs`, `m2_decoder.rs`,
  `m2_samples.rs` (generated), five `pub mod` lines in `core/src/adversarial/mod.rs`.
- Generator: `corpus/gen_verus_m2_samples.py` with its hand-written prelude
  `corpus/m2_samples_header.rs.txt`. Run from the repo root:
  `python3 -I corpus/gen_verus_m2_samples.py . > core/src/adversarial/m2_samples.rs`.
  The script is not trusted; it only chooses which lemma to call.

---

## Appendix: status after spec amendment (D-039..D-048)

The review files were written against the spec before D-039..D-048. After the amendment
they were adapted so that the crate verifies again (`scripts/check.sh`: CHECK PASSED,
549 verified, 0 errors). No spec file and no implementer file was changed; no statement of
`spec/theorems_m2.rs` is used as a fact in `core/src/adversarial/m2_*.rs`.

### Findings

| Finding | Status | Evidence |
|---|---|---|
| M-1 (decoder contract never forces Reject; data unconstrained on doomed input) | CLOSED by D-040 | `m2_decoder::closed_m1_needmore_implies_viable` (every NeedMore step satisfying the contract leaves the consumed octets completable, not `doomed`, and its data is the start of the content of a real accepted body that extends the consumed octets); `closed_m1_needmore_data_bounded` (chunked: data handed out <= `max_content_length`); `closed_doomed_step_excluded`, `closed_u5_arbitrary_data` (and Reject is valid there), `closed_content_limit_enforced` (the three old witness scenarios now violate the contract). Unchanged from D-034 and still admitted: offered but unconsumed octets may be hopeless without an immediate Reject. |
| M-2 (look-alike framing names, e.g. `Transfer_Encoding`) | CLOSED by D-039 (for `_`/`-` folding) | `m2_samples::closed_underscore_te_invalid` (both corpus A04/14 heads are now Invalid); `m2_framing::lemma_a04_lookalike_invalid` (general). Still open as M3 obligation per D-039: `Connection: Transfer-Encoding` / `Connection: Content-Length`. |
| M-3 (Invalid framing carries no "stop reading" obligation) | PARTLY CLOSED: decided as caller obligation (D-041), text only; OPEN as a theorem until M3/M4 | Spec side unchanged: `m2_request::lemma_a17_request_end` (Invalid framing: no accepted request at the start of the stream). Not machine-checkable at M2. |
| M-4 (no satisfiability statement for the decoder contract) | OPEN (U6, U21 by hand) | `m2_decoder::witness_withholding_step_allowed` (now additionally proves `can_still_complete`) and `audit_withholding_decoder_gets_stuck` still hold unchanged: the naive "every history" form remains false. |
| M-5 (serializer had no frozen precondition) | CLOSED by D-042 | `BodySerializer` trait with `valid_field` precondition; `thm_serialize_body_correct` with premise `body_parts_fit` (proven by the implementer). `m2_request::witness_serialize_cl_length_mismatch` and `witness_serialize_trailer_injection` are kept (still true of the spec fns) and now also prove that their inputs violate `body_parts_fit`, i.e. they are exactly the cases the new premise excludes. |
| m-1 (no withholding rests on `wf`) | OPEN, unchanged | see M-4 lemmas. |

### Lemmas changed

- `m2_framing::lemma_a03_chunked_any_case`, `lemma_a08_good_cl`,
  `lemma_no_framing_field_no_body`: added hypothesis `!has_framing_lookalike(head.fields)`
  (positive results; a look-alike makes the head Invalid). All "... is Invalid" lemmas keep
  their statements unchanged (A01/A02, A03, A05, A07, A08).
- `m2_framing::audit_framing_theorems_provable`: now ensures the five unchanged Invalid
  statements plus the new `thm_framing_lookalike_invalid`; the `thm_framing_no_body_iff`,
  `thm_framing_chunked_iff`, `thm_framing_content_length_iff` conjuncts (reshaped) and
  `thm_framing_method_independent` (removed from the spec) were dropped.
- `m2_chunked::lemma_after_chunks`: same statement; proof restructured (sequence arithmetic
  moved to the new helper `lemma_split_prefix`) because it exceeded the rlimit in the new
  context.
- `m2_chunked::audit_trailers_hex_provable` -> `audit_hex_digits_provable` (only
  `thm_hex_digits_correct`; `thm_trailers_valid` was reshaped and is proven by the
  implementer). Its trailer part became the lemma `lemma_a18_trailers_valid_fields`.
- `m2_decoder::witness_withholding_step_allowed`: same statement; proof now shows
  `can_still_complete` (continuation `lo`).
- `m2_request::witness_serialize_cl_length_mismatch`, `witness_serialize_trailer_injection`:
  one added `ensures` each (`!body_parts_fit(..)` for the witness input).
- `m2_decoder::lemma_doomed_reject_only`: unchanged statement, comment updated.

### Lemmas removed (turned around into closure lemmas, same scenario)

| Old (witness of weakness) | New (closure) |
|---|---|
| `m2_samples::witness_underscore_te_is_ignored` (ContentLength(13) / NoBody) | `m2_samples::closed_underscore_te_invalid` (both heads Invalid) |
| `m2_decoder::witness_doomed_step_unconstrained` (NeedMore with any data admitted on doomed consumed octets) | `m2_decoder::closed_doomed_step_excluded` (that step violates the contract, for every data `x`) |
| `m2_decoder::witness_u5_arbitrary_data(x)` | `m2_decoder::closed_u5_arbitrary_data(x)` (NeedMore violates, Reject satisfies the contract) |
| `m2_decoder::witness_content_limit_not_enforced` | `m2_decoder::closed_content_limit_enforced` |

No lemma had to be dropped without replacement (nothing listed as "could not be repaired").
The amended `*_iff` theorem statements, `thm_trailers_valid`, `thm_serialize_body_roundtrip`,
`thm_a17_request_end`, `thm_serialize_body_correct` were not re-proved here (proven by the
implementer); `lemma_a17_request_end` (stream form) remains an independent cross-check of
`thm_a17_request_end`.

### Lemmas added

- `m2_framing::lemma_a04_lookalike_invalid(head, limits, i)` (A04, general).
- `m2_chunked::lemma_split_prefix(d, x, y)` (helper), `lemma_a18_trailers_valid_fields(b, d, t, limits)`.
- `m2_request::audit_first_request_unique_provable()` (`thm_first_request_unique`, independent of the implementer's proof).
- `m2_decoder::closed_m1_needmore_implies_viable`, `closed_m1_needmore_data_bounded`,
  `closed_doomed_step_excluded`, `closed_u5_arbitrary_data`, `closed_content_limit_enforced`.
- `m2_samples::closed_underscore_te_invalid` (hand-written part, `corpus/m2_samples_header.rs.txt`;
  `m2_samples.rs` regenerated with `python3 corpus/gen_verus_m2_samples.py .`).

Theorem statements proved provable here, independently: the six framing Invalid statements
(incl. `thm_framing_lookalike_invalid`), `thm_chunked_unambiguous`, `thm_chunked_prefix_free`,
`thm_chunked_structure`, `thm_chunk_size_line_strict`, `thm_hex_digits_correct`,
`thm_request_boundary`, `thm_first_request_unique`, `thm_decode_done_unique`.

### Final signatures of the attack-class lemmas (A01-A08, A11, A13, A14, A17, A18)

```rust
// m2_framing
pub proof fn lemma_a01_a02_te_and_cl_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < head.fields.len(),
        0 <= j < head.fields.len(),
        is_te_field(head.fields[i]),
        is_cl_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a03_chunked_any_case(head: RequestHead, limits: BodyLimits, i: int)
    requires
        only_framing_field_at(head.fields, i),
        is_te_field(head.fields[i]),
        eq_ignore_case(head.fields[i].value, coding_chunked()),
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) is Chunked,

// m2_framing
pub proof fn lemma_a03_te_not_chunked_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_te_field(head.fields[i]),
        !eq_ignore_case(head.fields[i].value, coding_chunked()),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a04_lookalike_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_framing_lookalike(head.fields[i]),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_te_value_shapes(v: Seq<u8>)
    ensures
        v.len() != 7 ==> !eq_ignore_case(v, coding_chunked()),
        (exists|k: int| 0 <= k < v.len() && !is_alpha(#[trigger] v[k])) ==> !eq_ignore_case(v, coding_chunked()),

// m2_framing
pub proof fn lemma_a05_duplicate_te_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < j < head.fields.len(),
        is_te_field(head.fields[i]),
        is_te_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a07_duplicate_cl_invalid(head: RequestHead, limits: BodyLimits, i: int, j: int)
    requires
        0 <= i < j < head.fields.len(),
        is_cl_field(head.fields[i]),
        is_cl_field(head.fields[j]),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a08_bad_cl_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_cl_field(head.fields[i]),
        !(is_content_length_value(head.fields[i].value) && decimal_value(head.fields[i].value)
            <= limits.max_content_length),
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a08_long_cl_invalid(head: RequestHead, limits: BodyLimits, i: int)
    requires
        0 <= i < head.fields.len(),
        is_cl_field(head.fields[i]),
        head.fields[i].value.len() >= 21,
    ensures
        request_framing(head, limits) is Invalid,

// m2_framing
pub proof fn lemma_a08_bad_cl_shapes(v: Seq<u8>)
    ensures
        v.len() == 0 ==> !is_content_length_value(v),
        (exists|k: int| 0 <= k < v.len() && !is_digit(#[trigger] v[k])) ==> !is_content_length_value(v),
        v.len() >= 2 && v[0] == 0x30 ==> !is_content_length_value(v),

// m2_framing
pub proof fn lemma_a08_good_cl(head: RequestHead, limits: BodyLimits, i: int)
    requires
        only_framing_field_at(head.fields, i),
        is_cl_field(head.fields[i]),
        is_content_length_value(head.fields[i].value),
        decimal_value(head.fields[i].value) <= limits.max_content_length,
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) == Framing::ContentLength(decimal_value(head.fields[i].value)),

// m2_framing
pub proof fn lemma_no_framing_field_no_body(head: RequestHead, limits: BodyLimits)
    requires
        no_framing_field(head.fields),
        !has_framing_lookalike(head.fields),
    ensures
        request_framing(head, limits) is NoBody,

// m2_chunked
pub proof fn lemma_body_step(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, j: int)
    requires
        wire_chunked_body(b, d, t, limits),
        0 <= j < b.len(),
        forall|i: int| 0 <= i < j ==> is_hexdig(#[trigger] b[i]),
        !is_hexdig(b[j]),
    ensures
        1 <= j <= 16,
        j + 2 <= b.len(),
        b[j] == CR,
        b[j + 1] == LF,
        j >= 2 ==> b[0] != 0x30,
        hex_value(b.subrange(0, j)) <= limits.max_content_length,
        b[0] == 0x30 ==> j == 1 && d.len() == 0 && is_chunked_end(b, t) && b.len() - 3 <= limits.max_trailer_len
            && t.len() <= limits.max_trailer_fields,
        b[0] != 0x30 ==> ({
            let n = hex_value(b.subrange(0, j)) as int;
            &&& n >= 1
            &&& is_chunk_size(b.subrange(0, j))
            &&& b.len() >= j + 4 + n + 5
            &&& b[j + 2 + n] == CR
            &&& b[j + 3 + n] == LF
            &&& d.len() >= n
            &&& d.subrange(0, n) == b.subrange(j + 2, j + 2 + n)
            &&& wire_chunked_body(b.subrange(j + 4 + n, b.len() as int), d.subrange(n, d.len() as int), t, limits)
        }),

// m2_chunked
pub proof fn lemma_a11_a13_a14_size_line(
    p: Seq<u8>,
    chunks: Seq<Seq<u8>>,
    s: Seq<u8>,
    d: Seq<u8>,
    t: Seq<Field>,
    limits: BodyLimits,
    j: int,
)
    requires
        wire_chunks(p, chunks),
        wire_chunked_body(p + s, d, t, limits),
        0 <= j < s.len(),
        forall|i: int| 0 <= i < j ==> is_hexdig(#[trigger] s[i]),
        !is_hexdig(s[j]),
    ensures
        1 <= j <= 16,
        j + 2 <= s.len(),
        s[j] == CR,
        s[j + 1] == LF,
        j >= 2 ==> s[0] != 0x30,
        hex_value(s.subrange(0, j)) <= limits.max_content_length,
        s[0] != 0x30 ==> ({
            let n = hex_value(s.subrange(0, j)) as int;
            n >= 1 && s.len() >= j + 4 + n + 5 && s[j + 2 + n] == CR && s[j + 3 + n] == LF
        }),

// m2_chunked
pub proof fn lemma_a13_long_size(s: Seq<u8>)
    requires
        is_chunk_size(s),
        s.len() >= 17,
    ensures
        hex_value(s) > u64::MAX,

// m2_chunked
pub proof fn lemma_stream_step(s: Seq<u8>, o: int, n: int, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits, j: int)
    requires
        0 <= o <= n <= s.len(),
        wire_chunked_body(s.subrange(o, n), d, t, limits),
        o <= j < s.len(),
        forall|i: int| o <= i < j ==> is_hexdig(#[trigger] s[i]),
        !is_hexdig(s[j]),
    ensures
        o + 1 <= j <= o + 16,
        j + 2 <= n,
        s[j] == CR,
        s[j + 1] == LF,
        j >= o + 2 ==> s[o] != 0x30,
        hex_value(s.subrange(o, j)) <= limits.max_content_length,
        s[o] == 0x30 ==> j == o + 1 && d.len() == 0 && is_chunked_end(s.subrange(o, n), t) && n - o - 3
            <= limits.max_trailer_len,
        s[o] != 0x30 ==> ({
            let k = hex_value(s.subrange(o, j)) as int;
            &&& k >= 1
            &&& j + 4 + k + 5 <= n
            &&& s[j + 2 + k] == CR
            &&& s[j + 3 + k] == LF
            &&& d.len() >= k
            &&& wire_chunked_body(s.subrange(j + 4 + k, n), d.subrange(k, d.len() as int), t, limits)
        }),

// m2_chunked
pub proof fn lemma_a18_end_is_head(e: Seq<u8>, t: Seq<Field>) -> (h: Seq<u8>)
    requires
        is_chunked_end(e, t),
    ensures
        e.len() >= 5,
        e[0] == 0x30 && e[1] == CR && e[2] == LF,
        e[e.len() - 2] == CR && e[e.len() - 1] == LF,
        h == fake_request_line() + e.subrange(3, e.len() as int),
        h.len() == e.len() + 11,
        h[13] == LF,
        forall|k: int| 14 <= k < h.len() ==> #[trigger] h[k] == e[k - 11],
        wire_request_head(h, RequestHead { method: seq![b'X'], target: seq![b'/'], fields: t }),
        forall|i: int| 0 <= i < t.len() ==> valid_field(#[trigger] t[i]),

// m2_chunked
pub proof fn lemma_a18_trailer_octets(e: Seq<u8>, t: Seq<Field>, i: int)
    requires
        is_chunked_end(e, t),
        3 <= i < e.len(),
    ensures
        byte_ok(e[i]),
        e[i] == CR ==> i + 1 < e.len() && e[i + 1] == LF,
        e[i] == LF ==> e[i - 1] == CR,
        e[i - 1] == LF ==> !is_ows_byte(e[i]),
        e.len() == 5 || (e.len() >= 9 && e[e.len() - 4] == CR && e[e.len() - 3] == LF),
        e.len() > 5 ==> is_tchar(e[3]),

// m2_chunked
pub proof fn lemma_a18_trailers_valid_fields(b: Seq<u8>, d: Seq<u8>, t: Seq<Field>, limits: BodyLimits)
    requires
        wire_chunked_body(b, d, t, limits),
    ensures
        all_valid_fields(t),
        t.len() <= limits.max_trailer_fields,

// m2_request
pub proof fn lemma_a17_request_end(
    s: Seq<u8>,
    hb: Seq<u8>,
    head: RequestHead,
    n: int,
    r: Request,
    head_limits: Limits,
    limits: BodyLimits,
)
    requires
        accepts(hb, head, head_limits),
        hb.is_prefix_of(s),
        0 <= n <= s.len(),
        wire_request(s.subrange(0, n), r, head_limits, limits),
    ensures
        r.head == head,
        !(request_framing(head, limits) is Invalid),
        request_framing(head, limits) is NoBody ==> n == hb.len() && r.body.len() == 0 && r.trailers.len() == 0,
        forall|k: nat|
            request_framing(head, limits) == Framing::ContentLength(k) ==> n == hb.len() + k && r.body == s.subrange(
                hb.len() as int,
                hb.len() as int + k as int,
            ) && r.trailers.len() == 0,
```
