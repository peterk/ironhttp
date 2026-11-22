# M1 proof notes: request-head parser, serializer and theorems

Everything described here is machine-checked by Verus (`scripts/check.sh`). There are no
trusted escape hatches in the implementation or the proofs: no assumptions, no external
bodies, no axioms, no rlimit changes, no `spinoff_prover`, no nonlinear arithmetic, no
bit-vector reasoning. The frozen spec in `core/src/spec/` was not modified.

## 1. Files

| File | Contents |
|---|---|
| `core/src/proofs/lines.rs` | One line: positional reading of a request-line / field-line, uniqueness, construction |
| `core/src/proofs/head.rs` | Whole head: CR/LF shape, CRLF CRLF only at the end, split at first CR, uniqueness, serializer lemmas |
| `core/src/proofs/contract.rs` | Limits (`stretch_ok`), "a head ends at the first CRLF CRLF", Reject justifications, the loop-step lemma |
| `core/src/theorems.rs` | `prove_thm_*` for all 13 theorem statements |
| `core/src/parse/types.rs` | `Span`, `FieldSpans`, `HeadSpans`, `ParseResult` and their spec views |
| `core/src/parse/line.rs` | exec `parse_request_line`, `parse_field_line`, octet classifiers |
| `core/src/parse/head.rs` | exec `find_cr`, `parse_head_exact`, `parse_request_head` |
| `core/src/serialize.rs` | exec `push_span`, `serialize_request_head` |

## 2. Exec API

Zero-copy: results are spans (offset pairs) into the caller's buffer. Owned copies were not
needed; spans caused no proof difficulty.

```rust
pub struct Span { pub start: usize, pub end: usize }
    spec fn wf(&self, len: nat) -> bool            // start <= end <= len
    spec fn view(&self, buf: Seq<u8>) -> Seq<u8>   // buf.subrange(start, end)
pub struct FieldSpans { pub name: Span, pub value: Span }
    spec fn wf(&self, len: nat) -> bool
    spec fn view(&self, buf: Seq<u8>) -> spec::message::Field
pub struct HeadSpans { pub method: Span, pub target: Span, pub fields: Vec<FieldSpans> }
    spec fn wf(&self, len: nat) -> bool            // every span is wf(len)
    spec fn view(&self, buf: Seq<u8>) -> spec::message::RequestHead
pub enum ParseResult { Complete { head: HeadSpans, consumed: usize }, Incomplete, Reject }
    spec fn view(&self, buf: Seq<u8>) -> spec::contract::ParseOutcome
    spec fn wf(&self, len: nat, limits: Limits) -> bool
        // Complete: consumed <= len, consumed <= max_head_len, head.wf(consumed),
        //           head.fields.len() <= max_fields

pub fn parse_request_head(buf: &[u8], limits: &Limits) -> (r: ParseResult)
    requires limits_wf(*limits),
    ensures  parse_request_head_contract(buf@, *limits, r.view(buf@)),
             r.wf(buf@.len(), *limits),

pub fn serialize_request_head(head: &HeadSpans, buf: &[u8], out: &mut Vec<u8>)
    requires head.wf(buf@.len()),
    ensures  final(out)@ == old(out)@ + spec::grammar::serialize_request_head(head.view(buf@)),
```

`final(out)` is this Verus release's spelling of "the value of `out` after the call" (the
brief wrote `out@`; the pinned Verus rejects a bare `out@` in a postcondition of a `&mut`
parameter and requires `old` / `final`). The meaning is the one asked for.

`limits_wf` is required as the brief asked, but no proof uses it: the parser is correct
for arbitrary limits.

The serializer needs no validity precondition: the equality with the spec serializer holds
for any in-bounds spans. That its output is a wire spelling of the same head follows from
the parser postcondition plus `thm_roundtrip`.

Internal exec functions (public, verified, usable but not the intended entry points):
`parse_head_exact(h, limits) -> Option<HeadSpans>` decides whether the *whole* slice `h` is
an accepted head (`Some(hs)` ⇒ `accepts(h@, hs.view(h@), limits)`; `None` ⇒ no `m` with
`accepts(h@, m, limits)`), with no precondition; `parse_request_line`, `parse_field_line`,
`find_cr`, `is_tchar_exec`, `is_ows_exec`, `push_span`.

## 3. Proof architecture

### 3.1 Lines (`proofs/lines.rs`)

The relational grammar hides positions behind existentials. The first step turns each line
relation into a positional predicate without existentials:

- `request_line_at(line, a)`: `line[0..a)` are tchars, `line[a]` is SP, `line[a+1..len-9)`
  are VCHARs, `line[len-9]` is SP, the last eight octets are `HTTP/1.1`.
- `field_line_at(line, n, o, e)`: `line[0..n)` tchars, `line[n]` is ":", `line(n..o)` OWS,
  `line[o..e)` SP / HTAB / field-vchar starting and ending with a field-vchar when
  non-empty, `line[e..)` OWS.

Lemmas: `lemma_request_line_facts` / `lemma_field_line_split` (relation ⇒ positional),
`lemma_request_line_build` / `lemma_field_line_build` (positional ⇒ relation),
`lemma_request_line_unique` / `lemma_field_line_unique` (one reading per line: a tchar is
neither SP nor ":", and a field-vchar is not OWS, so all split points are forced; for an
empty value the OWS split is free but the field is the same). Both kinds of line are
`line_like`: non-empty, start with a tchar, and contain only `line_byte`s (>= 0x20 and not
0x7F, or HTAB), hence no CR and no LF.

### 3.2 Head structure (`proofs/head.rs`)

- `lemma_field_lines_shape`: by induction, `*( field-line CRLF )` contains only line
  octets, CR, LF; each CR is followed by LF; each LF is preceded by CR; the octet after a
  CRLF, and the first octet, is a tchar (so never CR).
- `lemma_head_shape`: for a head `b`: `b.len() >= 16`, the CR/LF discipline above
  (`crlf_shape`), **CR LF CR LF occurs at `b.len() - 4` and nowhere earlier**. This single
  lemma gives `thm_no_ctl_bytes`, `thm_no_bare_cr_lf`, `thm_prefix_free`, and is the basis
  of the streaming parser's framing.
- `wire_tail(t, fields)`: `t` is `*( field-line CRLF ) CRLF` (existential-free restatement
  of the second half of `wire_request_head`).
- `lemma_head_split` / `lemma_head_build`: a head splits at its first CR into a request-line
  and a tail, and conversely.
- `lemma_tail_step`: a tail whose first CR is at offset `q` is either the final empty line
  (`q == 0`, no fields, length 2) or starts with a field-line `t[0..q)` for `fields[0]`
  followed by CRLF and a tail for `fields.drop_first()`.
- `lemma_field_lines_push`: appending `line CRLF` to field lines appends one field.
- `lemma_field_lines_unique`, `lemma_head_unique`: one reading per octet string
  (`thm_unambiguous`).
- `lemma_field_lines_valid` (⇒ `thm_wire_implies_valid`), `lemma_serialize_fields_wire`,
  `lemma_serialize_wire` (⇒ `thm_serialize_correct`), `lemma_serialize_fields_push` (used by
  the exec serializer loop).

I did not need a separate functional spec parser: the positional predicates plus the
"first CR" lemmas play that role.

### 3.3 Contract level (`proofs/contract.rs`)

- `lemma_head_ends_at_first_dcrlf`: if the first CR LF CR LF of `buf` starts at `d`, then for
  every `ext`, the only prefix of `buf + ext` that can be a head is `buf[0..d+4)`.
- `lemma_reject_after_dcrlf`: hence, if `buf[0..d+4)` is not accepted for any `m`, the
  Reject clause holds.
- `lemma_no_dcrlf_no_accept`: if no CR LF CR LF ends within the first `lim` octets, where
  `lim` is `max_head_len` (buffer at least that long) or the whole buffer (with `ext`
  empty), then there is no accepted prefix. This gives Reject at the head limit and the
  first clause of Incomplete.
- `stretch_ok(h, p, max)`: the third clause of `within_limits` restricted to `h[0..p)`.
  `lemma_stretch_extend` extends it over one line and its CRLF: a CR/LF-free stretch cannot
  cross the LF before a line start nor the CR at the line end, so it lies inside one line.
- `lemma_loop_step`: `lemma_tail_step` lifted to "for every reading `m` of the head".

### 3.4 How the exec parser connects to the grammar

`parse_request_head` scans for the first `i` with CR LF CR LF at `i` and `i + 4 <=
min(buf.len(), max_head_len)` (invariant: no `dcrlf_at(buf@, k)` for `k < i`).

- None found, `buf.len() >= max_head_len`: Reject by `lemma_no_dcrlf_no_accept`.
- None found, otherwise: Incomplete by the same lemma with `ext` empty.
- Found: `parse_head_exact(buf[0..i+4))`. `Some` ⇒ Complete (the view is moved from the
  prefix to `buf` by `lemma_view_prefix`); `None` ⇒ Reject by `lemma_reject_after_dcrlf`.

`parse_head_exact(h)` is total and decides `exists m. accepts(h@, m, limits)`:

1. `h.len() > max_head_len` ⇒ None.
2. `q0` = first CR. For every reading `m`, `lemma_head_split` says the request-line is
   `h[0..q0)`, `h[q0+1]` is LF and `h[q0+2..)` is a tail for `m.fields`. So each failed
   check (no CR, no LF, `parse_request_line` fails, line too long) refutes every `m`.
3. Field loop with position `p` (a line start) and the span vector `fields`. Invariants:
   - soundness: `wire_field_lines(h@[p0..p), fields_view(fields@, h@))`;
   - completeness: for every `m` with `wire_request_head(h@, m)`:
     `fields.len() <= m.fields.len()` and `wire_tail(h@[p..), m.fields.skip(fields.len()))`;
   - limits: `fields.len() <= max_fields`, `stretch_ok(h@, p, max_line_len)`;
   - spans in bounds; `h@[p-1] == LF`.
   Each iteration finds the first CR `q >= p` and applies `lemma_loop_step`. If `q == p`
   the tail must be exactly CRLF: return `Some` (soundness invariant + `lemma_head_build`
   give `wire_request_head`; `stretch_ok` at `h.len()` is the third limits clause).
   Otherwise `h[p..q)` must be a field-line for `m.fields[k]` for every reading `m`: a
   failing `parse_field_line`, a missing LF, a field count that would exceed `max_fields`,
   or a line longer than `max_line_len` each refute every `m`. Then push and continue at
   `q + 2` (`lemma_field_lines_push`, `lemma_stretch_extend`).

`parse_request_line` / `parse_field_line` scan the maximal leading tchar run; a lemma
(`lemma_request_line_method_len`, `lemma_field_line_name_len`) shows that every reading of
the line has exactly that method / name length, so each failed check refutes every reading;
on success the positional predicate is established and the `*_build` lemma gives the
relation.

Some rejections in `parse_head_exact` are dead code when called from `parse_request_head`
(e.g. "no CR in the rest", "empty line not at the end"): they are kept as cheap runtime
checks because that is simpler than proving them unreachable, and each is justified as a
correct `None`.

### 3.5 Theorems (`core/src/theorems.rs`)

Each `prove_thm_xxx()` has `ensures thm_xxx()` and no `requires`.

| Theorem | Proof |
|---|---|
| `thm_wire_implies_valid` | `lemma_field_lines_valid` |
| `thm_unambiguous` | `lemma_head_unique` |
| `thm_prefix_free` | `lemma_head_shape` twice: the shorter head's final CRLF CRLF sits inside the longer one |
| `thm_serialize_correct` | `lemma_serialize_wire` |
| `thm_parse_of_serialize` | serialize_wire + head_unique |
| `thm_roundtrip` | wire_implies_valid + serialize_wire |
| `thm_serialize_fixed_point` | wire_implies_valid + serialize_wire + head_unique |
| `thm_serialize_injective` | serialize_wire twice + head_unique |
| `thm_no_ctl_bytes`, `thm_no_bare_cr_lf` | `lemma_head_shape` (`crlf_shape`) |
| `thm_contract_exhaustive` | case split: accepted prefix / shorter than the limit / at the limit (an accepted head of an extension would already lie inside `buf`) |
| `thm_contract_deterministic` | prefix_free + head_unique; Incomplete and Reject contradict the accepted prefix |
| `thm_contract_stable` | subrange of an extension; associativity of `+` |

## 4. Resource bounds

- Memory: the only heap allocation in `parse_request_head` is the `Vec<FieldSpans>` inside
  `HeadSpans`. Postcondition `r.wf(..)` states `head.fields.len() <= limits.max_fields`; in
  the code the check `fields.len() >= max_fields ⇒ reject` precedes every `push`, so the
  vector never holds more than `max_fields` elements at any time (loop invariant). Each
  element is four `usize`. Caveat: this bounds the *length*; `Vec`'s capacity growth policy
  (amortised doubling) is std's and not modelled by Verus, so capacity may be up to about
  twice that. The parser never copies input octets.
- The parser reads at most `min(buf.len(), max_head_len)` octets (it never looks past the
  head limit).
- Time: linear in the octets read: one pass to find CR LF CR LF, then each line is
  scanned a constant number of times. This is argued by inspection, NOT machine-checked
  (Verus proves termination via `decreases` on all eleven loops, not complexity). Note that a
  caller that re-invokes the parser after every received octet does O(n^2) work in total
  up to `max_head_len`, since each call rescans from the start; the API is stateless.
- No panics / overflow: Verus checks every index and every arithmetic operation.
- `serialize_request_head` appends exactly `serialize_request_head(view).len()` octets;
  it does not check an output limit (see M1_SPEC_NOTES 3.3: up to one octet per field longer
  than the input).

## 5. Verifier settings

Default rlimit everywhere. No `spinoff_prover`, no `nonlinear_arith`, no `bit_vector`.
`#[verifier::loop_isolation(false)]` on `parse_request_line`, `parse_field_line` and
`parse_head_exact` (this only makes facts established before a loop visible inside it; it
is a proof-convenience setting, not a trust assumption). Whole-crate verification takes a
few seconds.

Vacuity check (done once, in a scratch copy, not part of the tree): `assert(false)` probes
at eight reachable points (after each success path of the three parsers, at the Complete /
Reject / Incomplete returns, at the end of `lemma_head_shape`) all fail to verify, so the
proofs do not rest on contradictory hypotheses or invariants.

## 6. Not proven / trusted / suspicious

Not proven:
- Linear running time (section 4): argued, not verified.
- Vec capacity (section 4): only the length bound is verified.
- U1 of the spec notes (equivalence of `is_field_value` with the literal `*field-content`
  ABNF) is still not machine-checked; it was not part of this brief.
- U3 of the spec notes ("CR/LF-free stretches are exactly the pieces of lines") is not
  stated as a standalone theorem, but the direction that matters is used and proved inside
  the parser (`lemma_stretch_extend`): the parser accepts exactly when every line is at most
  `max_line_len`, and proves this equals the spec's stretch formulation.

Trusted (pre-existing, not added by me): Verus, Z3, rustc, and vstd's specifications of
`Vec::new`, `Vec::push`, `Vec::len`, slice indexing, `slice::len` and
`vstd::slice::slice_subrange`.

Observations about the spec (none blocked the proofs; no workaround was applied):
1. `limits_wf` is not needed by anything (as the spec notes say). With limits that are not
   wf (e.g. `max_head_len < 16`) nothing can be accepted and the contract is still
   satisfiable; the parser handles that correctly too.
2. Under D-017 the parser answers Incomplete for doomed input below the head limit (e.g.
   `GET / HTTP/1.1 LF LF`, or a first line with a NUL) until either CR LF CR LF arrives or
   the buffer reaches `max_head_len`. This is what the contract permits; the brief said
   earlier rejection is optional and I did not implement it. A peer can therefore hold a
   connection with up to `max_head_len - 1` buffered octets of garbage; timeouts are the
   shell's job.
3. An emitted (canonical) head can exceed the input limits by one octet per field (spec
   notes U6): relevant to whoever sizes `out`.
4. The Complete clause of the contract does not by itself say the spans are inside the
   consumed prefix; I added that as the extra conjunct `r.wf(..)`.
