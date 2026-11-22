# M1 adversarial spec review

Reviewer's brief: show that the M1 spec (`core/src/spec/`, frozen by SPEC.lock) is too weak,
wrong, vacuous or unfaithful to RFC 9110 / RFC 9112, and where it is not, pin that down with
machine-checked obligations.

Result in one paragraph: **I found no CRITICAL defect.** The grammar refuses every M1 attack
class, at the level of the whole head and for all inputs, and this is now machine-checked
(`core/src/adversarial/`, 168 items verified together with the spec, 0 errors, no trusted
constructs). The spec's two hand-argued equivalences (`is_field_value` vs the ABNF, line limit
vs CR/LF-free stretches) are proved. All 13 statements of `spec/theorems.rs` are provable from
the definitions (I proved them independently of the implementer). The real weaknesses are at
the edges of the spec, not inside the grammar: the bridge from exec results to the spec is
outside the frozen files, the exec serializer has no validity precondition, the contract has
no promptness or end-of-stream clause, and three documents contradict the frozen contract.

What was checked, and how:

| Kind | Meaning in this report |
|---|---|
| **proved** | a Verus lemma in `core/src/adversarial/`, verified by `scripts/check.sh` in the isolated copy |
| **read** | I read the text or code and reasoned about it; nothing machine-checked |
| **not checked** | stated so explicitly |

The lemmas depend only on `core/src/spec` (the grammar, limits, contract, and the proved
examples in `sanity.rs`). No statement of `spec/theorems.rs` is used as a fact.

---

## 1. Findings, ranked

### CRITICAL

None. No smuggling-relevant ambiguity in the grammar, and no vacuous theorem.

### MAJOR

**M-1. The link from exec results to the spec is outside the frozen spec.** (read)
`contract.rs` says the parser "must return a result whose spec-level meaning `out` satisfies
this predicate", but the spec defines neither the exec result type nor that meaning. They are
in `core/src/parse/types.rs` (`Span::view`, `FieldSpans::view`, `fields_view`,
`HeadSpans::view`, `ParseResult::view`) and the top-level obligation is the `ensures` of
`parse::head::parse_request_head`. None of this is covered by SPEC.lock, so it can change
without a re-freeze. I read the current `view` functions: they are honest (plain `subrange`
of the buffer, no `choose`, no case that maps a result to something other than its octets),
and `ParseResult::wf` keeps every span inside the consumed prefix. The defect is that nothing
protects them. A view of the form "if an accepted prefix exists, the head chosen by the
spec" would satisfy the contract for a parser that returns garbage spans.
- Suggested change: move `parse/types.rs` (types, `view`, `wf`) and a one-line statement of
  the exec obligation into `core/src/spec/` and freeze them; or add `core/src/parse/types.rs`
  to SPEC.lock.

**M-2. The serializer is safe only on well-formed heads, and the exec serializer does not
require one.** (spec part proved; exec part read)
`spec::grammar::serialize_request_head` is total. On a head that is not
`valid_request_head` it emits octets that can be a valid head of a different message:
`witness_serialize_of_invalid_head_injects_a_field` proves that
`{GET, /, [(X, "a CR LF Y: b")]}` serializes to exactly the octets of
`{GET, /, [(X, "a"), (Y, "b")]}`. The exec `serialize::serialize_request_head(head, buf, out)`
requires only `head.wf(buf@.len())`. `HeadSpans` has public fields and is not tied to the
buffer it was parsed from, so a caller that passes a different buffer (for example after
compacting or refilling it), or hand-built spans, gets header injection with every proof
still green. Today the only producer of `HeadSpans` is the parser, so nothing is exploitable
in M1; the hazard is for M3, where fields are added, removed and rewritten before
forwarding.
- Suggested change: add `requires valid_request_head(head.view(buf@))` to the exec
  serializer (the parser's postcondition gives it for free via `thm_wire_implies_valid`), and
  add an end-to-end exec statement to the spec: parse then serialize of the same buffer
  emits `serialize_request_head(m)` for the unique `m` with `accepts(buf[..consumed], m)`.
- Not checked: I did not machine-check a witness against the implementer's exec code.

### MINOR

**m-1. The contract has no promptness clause, and three documents say it has.** (proved + read)
`audit_d017_lazy_parser_allowed`: on any non-empty buffer shorter than `max_head_len` whose
first octet is not a tchar (NUL, CR, SP ...), both `Incomplete` and `Reject` satisfy the
contract. A conforming parser may buffer garbage up to `max_head_len - 1` octets. Nothing
unsafe follows: `Complete` stays sound and unique (`audit_complete_head_unique`), `Reject` is
final (`audit_reject_is_final`), buffering is bounded and `Incomplete` is impossible at the
limit (`lemma_a15_full_buffer_must_reject`). The cost is liveness only (a client sending
`GARBAGE CRLF CRLF` gets no answer until it sends more or a timer fires). But:
- `SPEC_DECISIONS.md` D-015 says an over-limit head is "rejected as early as it is certain
  that the limit will be exceeded". The contract does not require that.
- `docs/M1_SPEC_NOTES.md` section 3.4 (table and "Exactly one applies to any `buf`") and U2
  still describe the exact `Incomplete` of the draft, which D-017 replaced.
- Suggested change: correct D-015 and notes 3.4 / U2 to match D-017. If promptness is wanted
  cheaply, add two clauses that need no viable-prefix automaton, both already proved correct
  as *permitted* rejections: reject when `buf[0]` is not a tchar, and reject when the first
  `max_line_len + 1` octets hold no CR (`lemma_a15_long_first_line_is_rejectable`).

**m-2. `limits_wf` is dead in the spec; with absurd limits "always Reject" is a correct
parser.** (proved)
`audit_degenerate_limits_reject_everything`: if `max_line_len < 12` or `max_head_len < 16`,
nothing is accepted and `Reject` satisfies the contract on every buffer.
`audit_wf_limits_accept_min_head` and `audit_always_reject_excluded`: under `limits_wf` the
16-octet head `X / HTTP/1.1 CRLF CRLF` is accepted and "always Reject" violates the contract
on the empty buffer. So `limits_wf` is what makes the contract non-degenerate, yet no
theorem and no contract clause mentions it; only the implementer's exec signature requires
it. `max_fields = 0` is fine (heads without fields). `usize::MAX` values are fine at spec
level (all arithmetic is on `int`); overflow is an exec concern. `limits_wf` is slightly
stronger than needed (`max_line_len + 4 <= max_head_len` is not required for anything).
- Suggested change: state in the spec that the exec parser requires `limits_wf`, and add the
  non-vacuity statement `forall limits. limits_wf(limits) ==> exists b, m. accepts(b, m, limits)`
  to `theorems.rs`.

**m-3. A09 and A10 have no theorem statement in the spec.** (read)
`theorems.rs` states A11 (`thm_no_bare_cr_lf`) and A12 (`thm_no_ctl_bytes`) only. A grammar
that allowed `name SP ":"` or obs-fold would still satisfy all 13 theorems (they are
hygiene properties: one parse, one boundary, round trip). The only thing that pins A09 / A10
is the text of `grammar.rs` and now the lemmas of section 2.
- Suggested change: add statements equivalent to `lemma_after_lf` and
  `lemma_every_field_line_has_name` to `theorems.rs`, or cite the adversarial lemmas in
  `corpus/INDEX.md` as the disposition for A09 / A10.

**m-4. Trigger shape of `thm_no_bare_cr_lf`.** (read; consistent with what I observed)
The quantifier is triggered on `b[i]` and its body mentions `b[i + 1]` and `b[i - 1]`, so each
instantiation creates a new term that matches the trigger again. The statement is true and
provable, but using it as a hypothesis can send the solver into a matching loop. My first
version of the structure lemma used the same shape and ran out of resource limit; with a
wrapper predicate (`head_pos_ok(b, i)`) as trigger it verifies in seconds. I changed other
things in the same step, so this is an indication, not a measurement.
- Suggested change: none to the frozen statement; later milestones should consume
  `m1_structure::head_props` / `lemma_a11_no_bare_cr_lf` instead of the `thm_` quantifier.

**m-5. Missing decision entry: Host.** (read)
RFC 9112 section 3.2: "A server MUST respond with a 400 (Bad Request) status code to any
HTTP/1.1 request message that lacks a Host header field and to any request message that
contains more than one Host header field line or a Host header field with an invalid field
value." M1 accepts heads without Host and with several. This is deferred in
`M1_SPEC_NOTES.md` 3.7 / U10 but has no entry in `SPEC_DECISIONS.md`.
- Suggested change: add a D-entry "Host checks deferred to M2/M3", status NEEDS-USER-REVIEW.

**m-6. End of stream and connection close are not modelled.** (read)
The contract describes one call on one buffer. It does not say what happens when the stream
ends while the answer is `Incomplete` (must be treated as a rejection, never as a head), nor
that after `Reject` the connection is closed and no later octet is parsed as a request (RFC
9112 section 2.2: "SHOULD respond with a 400 ... and close the connection"). Relevant
because of N-1 below.
- Suggested change: record both as obligations of the M5 shell in `TCB.md`, or model the
  connection state machine in the spec when it is introduced.

### NOTE

**N-1. A proper suffix of a head can be a head.** (proved)
`witness_suffix_of_head_is_head`: `GET / HTTP/1.1 CRLF X: GET / HTTP/1.1 CRLF CRLF` is a
head and so are its last 18 octets. What does hold: no proper prefix of a head is a head
(`lemma_prefix_free`), no head inside a head ends before its end
(`lemma_no_inner_head_end`), and CR LF CR LF occurs only at the end
(`lemma_crlfcrlf_only_at_end`). Consequence: the proxy must never resynchronise by scanning
forward after an error.

**N-2. Decisions that are not the strictest option.** (read)
- D-012 accepts obs-text (0x80..0xFF) in field values and forwards it unchanged. That is the
  ABNF, not the strictest choice. Some back-end runtimes treat 0x85 or 0xA0 as whitespace
  when they trim a decoded value, so `Transfer-Encoding: <A0>chunked` can mean "chunked"
  downstream. M1 has no framing semantics, so nothing is wrong yet; M2 must compare
  Transfer-Encoding and Content-Length values octet for octet and reject anything else
  (corpus A04-13 already expects this).
- D-009 accepts any VCHAR run as request-target (`witness_odd_targets_accepted`: `/HTTP/1.1`
  and `#?@//` are accepted). The head boundary is not affected: the request-line of every
  head has exactly two SP and no HTAB (`lemma_request_line_two_sp`), so first-SP and last-SP
  splitters agree. Routing is affected and is M3's job.
- D-007 is stricter than the RFC (rejects HTTP/1.0 and HTTP/1.2..1.9, against a SHOULD). D-001
  is stricter than a SHOULD. Both are logged.
- All other entries are the strict option. D-014 (empty value emitted as `name: CRLF` with a
  trailing SP, `audit_empty_value_spelling`) is valid OWS and creates no ambiguity.

**N-3. Serializer output, strict or lenient downstream.** (proved, given a well-formed head)
`audit_serialized_head_discipline`: the emitted head has only CRLF line ends, no bare CR or
LF, no CTL but HTAB, no DEL, exactly two SP and no HTAB in the request-line, every later
line starts with a tchar run directly followed by ":", and CR LF CR LF only at the end. A
recipient that also accepts bare LF, bare CR, obs-fold, or whitespace before the colon has
nothing to apply that leniency to. Not covered: a recipient that decodes octets as
characters before splitting lines (RFC 9112 section 2.2 warns about this), and field names
kept verbatim (case variants, `Transfer_Encoding`), both M2 topics.

**N-4. The emitted head can exceed the input limits** by one octet per field (notes U6).
(read) A second ironhttp hop with the same limits can reject what the first accepted. It
fails closed. No theorem bounds `serialize_request_head(m).len()`.

**N-5. Redundant theorem statements.** (proved) `thm_roundtrip` follows from
`thm_wire_implies_valid` and `thm_serialize_correct`; `thm_serialize_fixed_point` and
`thm_serialize_injective` follow from `thm_serialize_correct` and `thm_unambiguous`. Not
harmful. None is vacuous: see section 3.

**N-6. Stale corpus text.** (read) `corpus/INDEX.md` lists A09, A10, A11, A12, A15 as
`pending(M1)` with no evidence; `corpus/SAMPLES.md` says the size bound "is not specified
yet". The evidence now exists (section 2).

**N-7. `limits_wf` allows a 12-octet line limit.** (read) RFC 9112 section 3 recommends
supporting request-lines of at least 8000 octets. The spec leaves the values to
configuration (D-015); the default configuration should respect the recommendation.

**N-8. Closed doubts of the spec author.** U1 (field-value vs ABNF): proved equal. U3 (line
limit phrasing): proved equal. U12 (theorems possibly false): all 13 proved. U13 (trigger in
`wire_field_lines`): worked as is in every proof here.

---

## 2. Attack classes: lemmas and status

All lemmas below are **proved**. Unless noted, each has the hypothesis
`wire_request_head(b, m)` and is quantified over all `b: Seq<u8>` and `m: RequestHead`.
"Line start" means an index just after an LF.

### 2.1 The structure lemma (`m1_structure.rs`)

```rust
pub proof fn lemma_head_anatomy(b: Seq<u8>, m: RequestHead)
    requires wire_request_head(b, m),
    ensures  request_line_at(b, m), head_props(b),
pub proof fn lemma_first_cr(b: Seq<u8>, m: RequestHead, e: int)
    requires wire_request_head(b, m), first_cr(b, e),
    ensures  e == m.method.len() + m.target.len() + 10,
```

`head_props(b)`: length at least 16; first octet a tchar; last four octets CR LF CR LF; at
every index the octet is allowed, a CR is followed by LF, an LF is preceded by CR and
followed by the end, a tchar, or the final CR LF; every line start other than the final
empty line begins a non-empty tchar run directly followed by a colon.
`request_line_at(b, m)`: positions of method, SP, target, SP, `HTTP/1.1`, CR LF; no CR, LF,
HTAB before the first CR and SP only at the two separators; the field block spells
`m.fields`.

### 2.2 General lemmas (`m1_attacks.rs`)

| Class | Lemma (exact signature, `requires wire_request_head(b, m)` omitted) | Says |
|---|---|---|
| A09 | `lemma_a09_name_runs_to_first_colon(b, m, i: int, c: int)` requires `0 < i <= c < b.len()`, `b[i-1] == LF`, `b[c] == COLON`, `forall k. i <= k < c ==> b[k] != COLON`; ensures `i < c`, `forall k. i <= k < c ==> is_tchar(b[k])`, `!is_ows_byte(b[c-1])` | octets from a line start to the line's first colon are a non-empty token; no SP / HTAB before the colon |
| A09 | `lemma_a09_no_ws_before_colon(b, m, i: int, j: int)` requires `0 < i <= j < b.len()`, `b[i-1] == LF`, `forall k. i <= k < j ==> b[k] != COLON`; ensures `!is_ows_byte(b[j])` | no SP / HTAB anywhere in a line before its first colon |
| A09, bad names | `lemma_name_octets_are_tchar(b, m, i: int, j: int)` requires as above with `i <= k <= j`, and `b[j] != CR && b[j] != LF`; ensures `is_tchar(b[j])` | no VT, NUL, DEL, "(", "@", obs-text in or after a name |
| empty name, colon-less line | `lemma_every_field_line_has_name(b, m, i: int)` requires `0 < i < b.len()`, `b[i-1] == LF`, `i + 2 != b.len()`; ensures `has_name_at(b, i)`, `is_tchar(b[i])` | every line but the last is `token ":" ...` |
| colon-less line | `lemma_no_colonless_line(b, m, i: int, e: int)` requires `0 < i <= e < b.len()`, `b[i-1] == LF`, `b[e] == CR`, no colon in `i..e`; ensures `e == i`, `i + 2 == b.len()` | a line without a colon is the final empty line |
| A09 (abstract side) | `lemma_wire_implies_valid(b, m)` ensures `valid_request_head(m)` | every name of `m` is a token |
| A10 | `lemma_a10_no_obs_fold(b, m, i: int)` requires `0 <= i`, `i + 2 < b.len()`, `b[i] == CR`, `b[i+1] == LF`; ensures `!is_ows_byte(b[i+2])` | no CR LF followed by SP / HTAB |
| A10 | `lemma_after_lf(b, m, i: int)` requires `0 <= i < b.len()`, `b[i] == LF`; ensures `i + 1 == b.len() \|\| is_tchar(b[i+1]) \|\| (i + 3 == b.len() && b[i+1] == CR && b[i+2] == LF)` | what can follow an LF |
| A11 | `lemma_a11_no_bare_cr_lf(b, m, i: int)` requires `0 <= i < b.len()`; ensures `b[i] == CR ==> i + 1 < b.len() && b[i+1] == LF`, `b[i] == LF ==> i >= 1 && b[i-1] == CR` | no bare CR, no bare LF |
| A12 | `lemma_a12_no_ctl(b, m, i: int)` requires `0 <= i < b.len()`; ensures `byte_ok(b[i])`, `b[i] != 0x00`, `b[i] != 0x7F`, `b[i] != 0x0B`, `b[i] != 0x0C` | no NUL, CTL (but HTAB, CR, LF), DEL anywhere |
| A12 | `lemma_a12_request_line_bytes(b, m, e: int, k: int)` requires `first_cr(b, e)`, `0 <= k < e`; ensures `is_vchar(b[k]) \|\| b[k] == SP` | request-line: only VCHAR and SP (no HTAB, no obs-text) |
| leading CRLF / whitespace, empty method | `lemma_head_starts_with_tchar(b, m)` ensures `b.len() >= 16`, `is_tchar(b[0])` | |
| version | `lemma_version_is_http_1_1(b, m, e: int)` requires `first_cr(b, e)`; ensures `e >= 12`, `b.subrange(e-8, e) == http_version_1_1()`, `b[e-9] == SP`, the eight octets individually, `b[e+1] == LF` | only ` HTTP/1.1` before the first CR |
| SP / HTAB in request-line, empty target | `lemma_request_line_two_sp(b, m, e: int)` requires `first_cr(b, e)`; ensures `exists p, q` with `0 < p`, `p + 1 < q`, `q + 9 == e`, SP exactly at `p` and `q`, tchar before `p`, VCHAR between, no HTAB before `e`, `b.subrange(0, p) == m.method`, `b.subrange(p+1, q) == m.target` | |
| extra SP | `lemma_request_line_no_extra_sp(b, m, e, k1, k2, k3: int)` requires `first_cr(b, e)`, `0 <= k1 < k2 < k3 < e`; ensures not three SP, not two adjacent SP, `b[0] != SP`, `b[e-1] != SP` | |
| head boundary | `lemma_crlfcrlf_only_at_end(b, m, i: int)`; `lemma_head_ends_crlfcrlf(b, m)`; `lemma_no_inner_head_end(b, m, i, j: int, m2)`; `lemma_prefix_free(b1, m1, b2, m2)`; `lemma_stream_boundary_unique(buf, n1, m1, n2, m2)` | CR LF CR LF only at the end; no head ends inside a head; prefix-free |
| A15 | `lemma_a15_head_too_long(b, m, limits)` requires `b.len() > limits.max_head_len`; ensures `!accepts(b, m, limits)` (no `wire` hypothesis) | |
| A15 | `lemma_a15_line_too_long(b, m, limits, i, j: int)` requires `0 <= i <= j <= b.len()`, no CR / LF in `i..j`, `j - i > limits.max_line_len`; ensures `!accepts(b, m, limits)` (no `wire` hypothesis) | |
| A15 | `lemma_field_count_is_lf_count(b, m)` ensures `count_byte(b, LF) == m.fields.len() + 2`; `lemma_a15_too_many_fields(b, m, limits)` requires `count_byte(b, LF) > limits.max_fields + 2`; ensures `!accepts(b, m, limits)` | field limit as a property of the octets |
| A15 | `lemma_a15_request_line_bounded(b, m, limits)` requires `accepts(b, m, limits)`; ensures the three bounds and `max_line_len >= 12`, `max_head_len >= 16` | |
| A15, streaming | `lemma_a15_long_first_line_is_rejectable(buf, limits)` requires `buf.len() > limits.max_line_len`, no CR in `buf[0..=max_line_len]`; ensures `parse_request_head_contract(buf, limits, ParseOutcome::Reject)` | over-long method / target, missing terminator |
| A15, streaming | `lemma_a15_full_buffer_must_reject(buf, limits, out)` requires `buf.len() >= limits.max_head_len`, `!has_accepted_prefix(buf, limits)`; ensures Reject satisfies the contract and `parse_request_head_contract(buf, limits, out) ==> out == ParseOutcome::Reject` | the contract forces Reject at the limit |
| A15, streaming | `lemma_a15_incomplete_is_bounded(buf, limits)` | Incomplete only below `max_head_len` |

### 2.3 Concrete samples

`m1_samples.rs` (generated from the raw corpus files) proves for each sample `s`

```rust
pub proof fn reject_<name>()
    ensures no_head_prefix(<name>()),                      // no prefix of s is a head
            forall|m: RequestHead| !wire_request_head(<name>(), m),
```

where `no_head_prefix(s)` is
`forall|n: int, m: RequestHead| 0 <= n <= s.len() ==> !wire_request_head(s.subrange(0, n), m)`.

| Class | Samples (corpus file under `corpus/attacks/`) |
|---|---|
| A09 (7) | `a09_cl_space` 01, `a09_cl_tab` 02, `a09_host_space` 05, `a09_x_tab` 06, `a09_space_in_name` 08, `a09_no_colon` 09, `a09_empty_name` 10 |
| A10 (4) | `a10_simple` 01, `a10_tab` 02, `a10_cl_folded` 04, `a10_after_request_line` 06 |
| A11 (9) | `a11_all_lf` 01, `a11_lf_request_line` 02, `a11_lf_final` 04, `a11_all_cr` 07, `a11_cr_in_target` 08, `a11_crcrlf` 11, `a11_leading_crlf` 12, `a11_leading_lf` 13, `value_bare_cr` (own) |
| A12 (11) | `a12_nul_in_value` 01, `a12_nul_in_name` 02, `a12_nul_in_target` 03, `a12_nul_in_method` 04, `a12_del_in_value` 08, `a12_vt_in_name` 12, `a12_del_in_target` 13, `a12_obs_text_in_name` 14, `a12_obs_text_in_target` 15, `a12_tab_in_target` 16, `a12_nul_before_request` 17 |
| request-line (11, own) | `rl_http_1_0`, `rl_http_lowercase`, `rl_http_1_10`, `rl_http_2`, `rl_no_version`, `rl_double_sp`, `rl_three_words`, `rl_htab_separator`, `rl_leading_sp`, `rl_empty_method`, `rl_trailing_sp` |
| field-name (4, own) | `name_vt_after_te` (`Transfer-Encoding<0B>:`), `name_nul_after_cl` (`Content-Length<00>:`), `name_paren`, `name_at_sign` |

A15 (`m1_limit_samples.rs`): the corpus files are 10 to 100 kB, too large to embed, so the
samples are small heads against small limits, one per corpus shape.

| Lemma | Says |
|---|---|
| `reject_a15_head_too_long(limits)` requires `limits.max_head_len == 26` | the valid 27-octet head of `sanity::pos_get_host` has no accepted prefix, for every `m` |
| `reject_a15_too_many_fields(limits)` requires `limits.max_fields == 0` | same head (one field) |
| `reject_a15_request_line_too_long(limits)` requires `limits.max_line_len == 13` | same head (14-octet request-line) |
| `reject_a15_field_line_too_long(limits)` requires `limits.max_line_len == 20` | a head with a 27-octet field line |
| `reject_a15_no_terminator(limits, ext)` requires `limits.max_line_len == 20` | 32 octets without CR: Reject satisfies the contract and no continuation is accepted |

### 2.4 Stated, unproven

1. **Streaming rejection of the syntax samples.** For the A09 to A12 samples I proved that no
   prefix of the sample is a head, not that `Reject` satisfies the contract for every
   continuation. Intended statement, for each sample `s` whose first CR LF CR LF lies inside
   it: `forall|limits: Limits| parse_request_head_contract(s, limits, ParseOutcome::Reject)`.
   I believe it holds (a longer accepted prefix would contain CR LF CR LF before its end).
2. **The anatomy is a necessary condition only.** Not proved: the converse
   `head_props(b) && <request-line shape> ==> exists m. wire_request_head(b, m)`. Without it
   the lemmas show what heads cannot contain, not that every string of that shape is a head.
   Non-vacuity is covered by examples instead (section 3.5).
3. **Length of the canonical spelling.** Intended:
   `wire_request_head(b, m) ==> serialize_request_head(m).len() <= b.len() + m.fields.len()`.
4. **Exec witness for M-2** against the implementer's code.

---

## 3. Audit

### 3.1 Octet classes (proved)

- `audit_tchar_matches_table`: `is_tchar` agrees with an independently written 77-octet
  table of RFC 9110 section 5.6.2 on all 256 octet values (checked by evaluation).
- `audit_tchar_is_vchar_minus_delimiters`: `is_tchar` is "any VCHAR, except delimiters"
  (DQUOTE and `(),/:;<=>?@[\]{}`), the RFC's own gloss.
- `audit_octet_classes(x: u8)`: CTL, SP, VCHAR, obs-text partition the octets; field-vchar is
  "not CTL, not SP"; OWS octets are 0x20 and 0x09; DIGIT and ALPHA ranges; SP, HTAB, CR, LF
  and ":" are not tchar; constants and the `HTTP/1.1` literal have their ASCII values.

### 3.2 `is_field_value` versus the ABNF (proved; closes U1 and the open point of D-012)

`abnf_field_content` and `abnf_field_value` transcribe RFC 9110 section 5.5 literally.
`audit_field_value_equals_abnf`: `forall|s: Seq<u8>| is_field_value(s) <==> abnf_field_value(s)`.
`audit_field_value_examples`: `""`, `a`, `ab`, `a b`, `a  b`, `a HTAB b`, `0xFF` are values;
` a`, `a `, `HTAB`, `a NUL b`, `a VT b`, `a DEL` are not. No counterexample exists.

### 3.3 `within_limits` clause 3 (proved; closes U3)

`audit_line_limit_equivalence(b, m, max)`: for a head, "every CR/LF-free stretch is at most
`max`" holds exactly when every line (from a line start to its first CR) is at most `max`.
`audit_accepts_iff_line_limits` restates `accepts` that way. There is no gap. Limits are
measured on received octets, OWS included.

### 3.4 The contract (proved unless marked)

| Degenerate parser | Verdict | Evidence |
|---|---|---|
| always Reject | excluded under `limits_wf`; **allowed** otherwise (m-2) | `audit_always_reject_excluded`, `audit_degenerate_limits_reject_everything` |
| always Incomplete | excluded | `audit_must_complete`, `lemma_a15_incomplete_is_bounded` |
| never Complete | excluded | `audit_must_complete` |
| Complete with a wrong `consumed` | excluded | `audit_complete_consumed_unique` |
| Complete with a wrong head | excluded at spec level; depends on the `view` (M-1) | `audit_complete_head_unique` |
| Incomplete forever | excluded | `lemma_a15_full_buffer_must_reject` |
| never rejects before `max_head_len` | **allowed** (D-017, m-1) | `audit_d017_lazy_parser_allowed` |
| Reject, then Complete after more input | excluded | `audit_reject_is_final` |

Also proved: some outcome always satisfies the contract, for any limits
(`audit_contract_exhaustive`); Complete and Reject are stable under more input
(`audit_contract_stable`).

### 3.5 Theorem statements: vacuity

| Question | Answer |
|---|---|
| Would the set hold if the grammar accepted nothing? | No. `thm_serialize_correct` fails as soon as one well-formed head exists (`sanity::pos_serialize`). |
| If it accepted everything? | No. `thm_unambiguous` and `thm_prefix_free` fail. |
| If `serialize` returned garbage or a constant? | No. `thm_serialize_correct` requires it to spell `m`. |
| Do accepted heads exist, with fields and OWS variants? | Yes, proved at whole-head level: `witness_head_with_ows_variants` (two fields, HTAB and SP on both sides, an empty value), `lemma_min_head_is_head`, `sanity::pos_get_host`. For every wf limit: `audit_wf_limits_accept_min_head`. |
| Is any antecedent unsatisfiable or any trigger useless? | No antecedent is unsatisfiable. Triggers are usable; see m-4 for one costly shape. |
| Are the statements true? | All 13 proved independently: `audit_theorem_statements_provable` (8) and `m1_unique::audit_theorem_statements_provable_2` (5, via `lemma_unambiguous`). |
| What do they not pin down? | That the grammar is the RFC's (m-3), and anything about exec values (M-1, M-2). |

### 3.6 RFC text in scope that the spec does not express

| RFC text | Status |
|---|---|
| 9112 2.2 "MUST parse ... as a sequence of octets" | met: the spec is over `Seq<u8>` |
| 9112 2.2 "A sender MUST NOT generate a bare CR" | met for the serializer, proved (N-3) |
| 9112 2.2 "SHOULD ignore at least one empty line" | deliberately not done, D-001 |
| 9112 2.2 bare LF MAY; bare CR MUST invalid-or-replace | strict, D-003, D-004 |
| 9112 2.2 whitespace-preceded line; 5.2 obs-fold | rejected, D-006 |
| 9112 2.2 "SHOULD respond with a 400 ... and close the connection" | status code deferred D-016; **close not recorded** (m-6) |
| 9112 2.3 version, "MUST send their own HTTP-version" | D-007, D-014 |
| 9112 3 lenient whitespace MAY | strict, D-002 |
| 9112 3 501 / MUST 414, 8000-octet recommendation | deferred D-016; values are configuration (N-7) |
| 9112 3.2 four target forms | over-approximated, D-009 |
| 9112 3.2 Host MUST 400 | deferred, **no decision entry** (m-5) |
| 9112 5.1 whitespace before colon MUST 400 | rejected, D-005 |
| 9110 5.1 names case-insensitive; proxy MUST forward unrecognized fields | names kept verbatim, all fields kept in order, D-011 |
| 9110 5.4 over-size MUST 4xx | rejected D-015; code deferred D-016 |
| 9110 5.5 CR / LF / NUL MUST reject-or-replace; other CTL MAY retain | rejected, D-010 |
| 9110 5.6.3 OWS; "SHOULD generate ... a single SP" | D-013, D-014 |

---

## 4. Files

- `core/src/adversarial/mod.rs`
- `core/src/adversarial/m1_structure.rs`: anatomy of a head
- `core/src/adversarial/m1_attacks.rs`: general attack lemmas
- `core/src/adversarial/m1_sample_tools.rs`, `m1_samples.rs`: 46 concrete samples
- `core/src/adversarial/m1_limit_samples.rs`: 5 concrete A15 samples
- `core/src/adversarial/m1_audit.rs`: tables, ABNF, limits, contract, witnesses, serializer
- `core/src/adversarial/m1_unique.rs`: uniqueness of the parse and the theorems resting on it
- `core/src/lib.rs`: one line, `pub mod adversarial;`
- `docs/M1_ADVERSARIAL_REVIEW.md`: this report

Proof code only (proof fns and spec helper fns). No exec code, no trusted construct, no
change under `core/src/spec/`.
