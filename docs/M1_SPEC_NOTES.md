# M1 spec notes: the request head

Scope: the request-line and the field lines of an HTTP/1.1 request, up to and including the
empty line that ends the header section. Not in M1: the message body and framing, the meaning
of any individual field (Host, Content-Length, Transfer-Encoding, Connection), responses, the
structure of the request-target.

The spec is in `core/src/spec/` (about 260 lines of code without comments and `sanity.rs`).
Read the files in this order: `chars.rs`, `message.rs`, `grammar.rs`, `limits.rs`,
`contract.rs`, `theorems.rs`. `sanity.rs` holds verified examples and is not part of the spec.

Nothing in `theorems.rs` is proved yet. Each theorem is a statement; the prover's job is to
prove it. If one turns out to be unprovable, that is a spec bug and comes back to the lead.

## 1. The idea in five lines

- `RequestHead { method, target, fields }` is what a request head *means*.
- `wire_request_head(bytes, m)` says "`bytes` is a valid spelling of `m`". It is a relation
  written to follow the ABNF, not a parser.
- `serialize_request_head(m)` is the one spelling the proxy emits.
- `accepts(bytes, m, limits)` = valid spelling and within the size limits.
- `parse_request_head_contract(buf, limits, out)` says what the exec parser may answer on a
  buffer that is still growing.

## 2. ABNF rule to spec item

| RFC rule | Source | Spec item |
|---|---|---|
| `HTAB = %x09`, `LF = %x0A`, `CR = %x0D`, `SP = %x20` | RFC 5234 B.1 | `chars::HTAB`, `LF`, `CR`, `SP` |
| `CRLF = CR LF` | RFC 5234 B.1 | `chars::crlf()` |
| `DIGIT = %x30-39` | RFC 5234 B.1 | `chars::is_digit` |
| `ALPHA = %x41-5A / %x61-7A` | RFC 5234 B.1 | `chars::is_alpha` |
| `VCHAR = %x21-7E` | RFC 5234 B.1 | `chars::is_vchar` |
| `obs-text = %x80-FF` | RFC 9110 §5.5 | `chars::is_obs_text` |
| `tchar = "!" / "#" / ... / DIGIT / ALPHA` | RFC 9110 §5.6.2 | `chars::is_tchar` |
| `token = 1*tchar` | RFC 9110 §5.6.2 | `chars::is_token` |
| `OWS = *( SP / HTAB )` | RFC 9110 §5.6.3 | `chars::is_ows_byte`, `chars::is_ows` |
| `field-vchar = VCHAR / obs-text` | RFC 9110 §5.5 | `chars::is_field_vchar` |
| `field-value = *field-content`, `field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]` | RFC 9110 §5.5 | `chars::is_field_value` (restated, see 3.1) |
| `request-target = origin-form / absolute-form / authority-form / asterisk-form` | RFC 9112 §3.2 | `chars::is_request_target` (over-approximation, D-009) |
| `HTTP-version = HTTP-name "/" DIGIT "." DIGIT`, `HTTP-name = %s"HTTP"` | RFC 9112 §2.3 | `chars::http_version_1_1()` (one literal, D-007) |
| `method = token` | RFC 9112 §3.1 | `is_token(m.method)` in `grammar::wire_request_line` and `message::valid_request_head` |
| `field-name = token` | RFC 9110 §5.1 | `is_token(f.name)` in `grammar::wire_field_line` and `message::valid_field` |
| `request-line = method SP request-target SP HTTP-version` | RFC 9112 §3 | `grammar::wire_request_line` |
| `field-line = field-name ":" OWS field-value OWS` | RFC 9112 §5 | `grammar::wire_field_line` |
| `*( field-line CRLF )` | RFC 9112 §2.1 | `grammar::wire_field_lines` |
| `HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]`, `start-line = request-line / status-line` | RFC 9112 §2.1 | `grammar::wire_request_head` (request-line only, no body) |
| `obs-fold = OWS CRLF RWS` | RFC 9112 §5.2 | no item: not accepted (D-006) |

Not from the ABNF: `message::Field`, `RequestHead`, `valid_field`, `valid_request_head`;
`grammar::serialize_field`, `serialize_fields`, `serialize_request_head`; everything in
`limits.rs`, `contract.rs`, `theorems.rs`.

## 3. Points that need a careful read

### 3.1 `is_field_value` is a restatement of two ABNF rules

The RFC says `field-value = *field-content` and
`field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]`.
The spec says: every octet is SP, HTAB or field-vchar, and a non-empty value starts and ends
with a field-vchar.

Why these are the same set of strings. A `field-content` is a string over SP / HTAB /
field-vchar that starts and ends with a field-vchar and has length 1 or at least 3. A
concatenation of such strings again starts and ends with a field-vchar, so every ABNF value
satisfies the spec. In the other direction, a string that starts and ends with a field-vchar
is one `field-content` if its length is 1 or at least 3, and two one-octet `field-content`s
if its length is 2; the empty string is zero `field-content`s.

This argument is by hand. It is not machine-checked (UNSURE U1).

### 3.2 The grammar is a relation with "there exist" in three places

- `wire_request_head`: there exist `request_line` and `field_lines` with
  `bytes == request_line + CRLF + field_lines + CRLF`.
- `wire_field_lines`: there exist `line` and `rest` with `bytes == line + CRLF + rest`, the
  line spelling the first field and the rest spelling the remaining fields.
- `wire_field_line`: there exist `ows1`, `ows2` (the whitespace around the value).

The split points look free, but they are not: no line can contain CR or LF (method and
field name are tokens, the target is VCHAR, the version is a literal, OWS is SP / HTAB, the
value is SP / HTAB / field-vchar), so each line ends at the first CR. And `ows1`, `ows2` are
fixed because a non-empty value starts and ends with a non-whitespace octet. (For an empty
value the split of the whitespace between `ows1` and `ows2` is free, but the resulting field
is the same.) That this really gives one parse is `thm_unambiguous`.

### 3.3 Limits

`within_limits(bytes, m, limits)`:
- `bytes.len() <= max_head_len` (whole head, final CRLF CRLF included),
- `m.fields.len() <= max_fields`,
- every stretch of `bytes` that contains neither CR nor LF is at most `max_line_len` long.

The third clause is how "no line is longer than `max_line_len`" is said without naming the
lines: in a valid head the maximal CR/LF-free stretches are exactly the lines. The clause is
only ever used together with `wire_request_head` (in `accepts`).

`limits_wf` (12 <= max_line_len, max_line_len + 4 <= max_head_len) only says the limits are
not absurd. The contract does not depend on it.

Limits are measured on received octets. The canonical spelling can be longer than what was
received: `Host:a` (6 octets) is emitted as `Host: a` (7). So the emitted head can exceed
`max_head_len` by up to one octet per field, and an emitted line can exceed `max_line_len` by
one octet. Whoever sizes output buffers needs `max_head_len + max_fields`.

### 3.4 The streaming contract

> **Superseded in part by D-017 (lead review):** `Incomplete` now means "no accepted prefix and `buf.len() < max_head_len`", not the exact form described below; `thm_contract_deterministic` is stated for Complete only. U2 is thereby resolved.


`has_accepted_prefix(buf, limits)`: some prefix of `buf` is an accepted head.

| Outcome | Condition |
|---|---|
| `Complete { head, consumed }` | `consumed <= buf.len()` and `accepts(buf[..consumed], head, limits)` |
| `Incomplete` | not `has_accepted_prefix(buf)`, and there is an `ext` with `has_accepted_prefix(buf + ext)` |
| `Reject` | for all `ext`: not `has_accepted_prefix(buf + ext)` |

Exactly one applies to any `buf`:

- Let P(x) mean `has_accepted_prefix(x, limits)`. Complete holds for some head and count
  exactly when P(buf). Incomplete is "not P(buf) and P(buf + ext) for some ext". Reject is
  "P(buf + ext) for no ext", which includes ext = empty, i.e. not P(buf). These three cases
  are exhaustive and pairwise exclusive by logic alone (`thm_contract_exhaustive`).
- When Complete applies, `consumed` is unique by `thm_prefix_free` and `head` is unique by
  `thm_unambiguous`. So the whole outcome is determined (`thm_contract_deterministic`).

What this means for the parser: it is sound (Complete only for real heads), complete (it may
not answer Incomplete or Reject when a head is there), never rejects something that could
still become a head, and never waits on something that cannot. The last part is demanding;
see UNSURE U2.

`thm_contract_stable`: Complete and Reject do not change when more octets arrive.

### 3.5 What the round-trip theorems say

- `thm_serialize_correct`: a well-formed head's canonical spelling spells that head.
- `thm_parse_of_serialize`: and spells no other head.
- `thm_roundtrip`: anything parsed can be re-emitted, and the re-emitted octets mean the
  same head.
- `thm_serialize_fixed_point`: parsing canonical output and serializing again changes nothing.
- `thm_serialize_injective`: different heads have different canonical spellings.

"Two wire spellings of the same head serialize identically" needs no theorem:
`serialize_request_head` is a function of the head only.

### 3.6 Strictness and the M1 attack classes

| Class | Why the grammar refuses it | Evidence in the spec files |
|---|---|---|
| A09 whitespace before colon | `wire_field_line`: the colon follows the name token directly; SP and HTAB are not tchar | `sanity::neg_space_before_colon` |
| A10 obs-fold | every line after the request-line is a field-line (starts with a tchar) or the final empty line | `sanity::neg_obs_fold_continuation_line` |
| A11 bare LF / bare CR | no element admits CR or LF; they occur only in `crlf()` | `theorems::thm_no_bare_cr_lf` (statement), `sanity::neg_bare_lf_terminators`, `neg_bad_bytes_in_field_value` |
| A12 NUL / CTL | no element admits an octet below 0x20 except HTAB, nor 0x7F | `theorems::thm_no_ctl_bytes` (statement), `sanity::neg_bad_bytes_in_field_value`, `neg_bad_bytes_in_token_and_target` |
| A15 oversized | `accepts` requires `within_limits` | `sanity::neg_over_limits` |

The adversarial reviewer writes the full obligations for these classes.

### 3.7 Deferred, not decided here

- RFC 9112 §3.2: "A server MUST respond with a 400 ... to any HTTP/1.1 request message that
  lacks a Host header field" or has more than one. M1 gives fields no meaning, so an M1-accepted
  head may lack Host. Due with field semantics (M2/M3).
- Case-insensitive comparison of field names (RFC 9110 §5.1). M1 stores names as received.
- The four request-target forms (RFC 9112 §3.2.1 to §3.2.4). M3.
- Status codes for rejections (D-016).

## 4. Verified examples (`sanity.rs`)

Positive: P1 `GET / HTTP/1.1 CRLF CRLF`; P2 `Host: a`, `Host:a`, `Host: HTAB SP a SP HTAB` all
spell (Host, a); P3 empty value and obs-text value; P4 a full head with one field; P5 the
serializer output for that head, octet for octet; P6 contract Complete with trailing octets
left unconsumed; P7 contract Incomplete on `GET`.

Negative: N1 `Host : a`; N2 lines starting with SP / HTAB, and the empty line, are not field
lines; N3 `GET / HTTP/1.1 LF LF`; N4 CR, LF, NUL, VT, DEL inside and SP at the start of a
field value; N5 NUL, DEL, SP, ":" in a token, NUL, SP, DEL in a target, empty token / target;
N6 two SP in the request-line; N7 `HTTP/1.0`; N8 any buffer starting with CRLF is rejected
at once by the contract; N9 the three limits.

N1, N2, N4, N5, N6, N7 are at the level of one line or one element, not a whole head.

## 5. UNSURE

- **U1. `is_field_value` vs the ABNF.** The restatement in 3.1 is argued by hand only. A
  machine-checked equivalence with a literal transcription of `*field-content` would remove
  the doubt; it needs an induction, so it was left to the reviewer / prover.
- **U2. `Incomplete` is exact, and that is costly.** The parser may answer Incomplete only
  if the buffer can still be completed to an accepted head *within the limits*. So it must
  reject at the first octet at which no completion fits, e.g. when the octets still needed
  (at least a colon, CRLF, CRLF after a partial field name) no longer fit under
  `max_line_len` or `max_head_len`, or when a new field line starts while `max_fields` fields
  are already present. The implementer has to track a "minimum octets still needed" figure
  per state and prove a completion exists. This gives the determinism theorem. A weaker,
  cheaper alternative: Incomplete only requires "no accepted prefix yet and
  `buf.len() < max_head_len`"; then the parser may wait on input that is already doomed
  (bounded by `max_head_len`), and the outcome is no longer unique. The lead should confirm
  the exact version is wanted.
- **U3. Line limit phrasing.** `max_line_len` is expressed through CR/LF-free stretches
  (3.3), not through the lines of the parse. The two agree for valid heads by the argument
  in 3.2; this is not stated as a theorem.
- **U4. `limits_wf`.** The constants 12 and 4 are my choice of "not absurd"; nothing in the
  spec depends on them. It is unclear whether the lead wants `limits_wf` stronger (for
  example an upper bound to help overflow proofs) or absent.
- **U5. Canonical spelling of an empty value** is `name: CRLF` with one SP before the CRLF
  (D-014). The brief asked for "single SP, no trailing whitespace"; for an empty value these
  two conflict and I chose the uniform rule.
- **U6. Emitted head can exceed the limits** by one octet per field (3.3). Not a spec
  error, but easy to overlook downstream.
- **U7. HTTP/1.0 and higher minor versions rejected** (D-007). Rejecting `HTTP/1.2`..`1.9`
  goes against a SHOULD in RFC 9110 §6.2; rejecting `HTTP/1.0` shuts out some real clients.
- **U8. request-target over-approximation** (D-009). M1 accepts targets that are not URIs.
  Anything built on M1 before M3 must not treat "accepted" as "target is well-formed".
- **U9. obs-text is forwarded unchanged** (D-012). Correct per the ABNF; a back-end that
  mishandles octets 0x80..0xFF in header values would see them.
- **U10. No Host check in M1** (3.7), although RFC 9112 §3.2 makes it a MUST for a server.
- **U11. No status codes** (D-016): the MUST for 414 on an over-long target is not covered.
- **U12. Theorems are unproved statements.** I checked each by hand argument only. The ones
  I consider most likely to hide a slip are `thm_prefix_free` and `thm_contract_deterministic`
  (which depends on it).
- **U13. Trigger choice in `wire_field_lines`.** The existential is triggered on the term
  `line + crlf() + rest`. A trigger on the recursive call did not fire in my examples. This
  affects only how proofs supply witnesses, not the meaning.
- **U14. Negative examples are mostly per line / per element** (section 4). Whole-head
  versions of A09, A10, A12 need the "a line contains no CR" lemma and were left to the
  reviewer.
- **U15. RFC 5234 is quoted for the core rules** (SP, HTAB, CR, LF, DIGIT, ALPHA, VCHAR). It
  was not on the brief's list; RFC 9110 §2.1 imports these rules from it.
