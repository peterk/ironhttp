# M2 spec notes: request message framing

Scope: how the body of a request is delimited (RFC 9112 §6, §6.1, §6.2, §6.3 for requests,
§7.1 chunked coding with §7.1.1 to §7.1.3; RFC 9110 §5.1, §6.5, §8.6), the whole-request wire
relation, body limits, and what the exec framing function and streaming decoder must
guarantee. Not in M2: responses (M4), what the proxy forwards and how it rewrites the head
(M3), Host / request-target (M3), status codes (D-016).

The M2 spec is seven new files in `core/src/spec/`, about 510 lines of code without comments
and without `sanity_m2.rs` (the target was about 450; see U13). Read them in this order:
`body_limits.rs`, `framing.rs`, `chunked.rs`, `request.rs`, `body_contract.rs`,
`theorems_m2.rs`. `sanity_m2.rs` holds verified examples and is not part of the spec.
No M1 file was changed except `spec/mod.rs` (seven `pub mod` lines and comments).

> **Amended after the M2 adversarial review** (D-038 to D-048). Changed since the first
> version: look-alike names are Invalid (D-039, 3.1); NeedMore requires `can_still_complete`
> (D-040, 3.5); the decoder contract is the frozen trait `BodyDecoder` (D-038) and there is a
> frozen `BodySerializer` trait (D-042); theorem list (3.3, 3.6, 3.7). U1, U2 and U5 below are
> closed and kept only as a record.

Nothing in `theorems_m2.rs` is proved yet. Each theorem is a statement for the prover. If one
turns out to be unprovable, that is a spec bug and comes back to the lead.

## 1. The idea in eight lines

- `request_framing(head, limits)` answers `NoBody`, `ContentLength(n)`, `Chunked` or `Invalid`.
  It is a spec function of the head's field lines: total and deterministic by construction.
- `wire_chunked_body(bytes, data, trailers, limits)` says "`bytes` is a chunked body with
  content `data` and trailer fields `trailers`, within the limits". A relation that follows
  the ABNF of §7.1, not a parser.
- `wire_body(framing, limits, bytes, body, trailers)` picks the rule for the framing.
- `Request { head, body, trailers }` is what a whole request means.
  `wire_request(bytes, r, head_limits, limits)` = accepted head (M1 `accepts`) directly
  followed by the body its framing calls for.
- `serialize_chunk`, `serialize_chunks`, `serialize_last_chunk`, `serialize_body` are the
  spellings the proxy emits.
- `decode_step_contract` says what one step of the streaming decoder may answer.

## 2. ABNF rule to spec item

| RFC rule / sentence | Source | Spec item |
|---|---|---|
| "Field names are case-insensitive" | RFC 9110 §5.1 | `framing::ascii_lower`, `eq_ignore_case`, `is_cl_field`, `is_te_field`, `field_values` |
| "All transfer-coding names are case-insensitive" | RFC 9112 §7 | `eq_ignore_case(value, coding_chunked())` in `request_framing` |
| `Content-Length = 1*DIGIT` | RFC 9110 §8.6 | `framing::is_content_length_value` (stricter: no leading zero, D-026), `decimal_value`, `digit_value` |
| `Transfer-Encoding = #transfer-coding` | RFC 9112 §6.1 | no list grammar: only the single value `chunked` is accepted (D-022) |
| Message body length rules 3, 4, 5, 6, 7 | RFC 9112 §6.3 | `framing::request_framing`, `request::wire_body` (rules 1, 2, 8 are about responses: M4) |
| `message-body = *OCTET` | RFC 9112 §6 | the `bytes` argument of `request::wire_body` |
| `HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]` | RFC 9112 §2.1 | `request::wire_request` |
| `HEXDIG = DIGIT / "A" / ... / "F"` (either case) | RFC 5234 B.1, RFC 9110 §2.1 | `chunked::is_hexdig`, `all_hexdig`, `hexdig_value`, `hex_value` |
| `chunk-size = 1*HEXDIG` | RFC 9112 §7.1 | `chunked::is_chunk_size` (stricter: first digit not `0`, D-030) |
| `chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF` | RFC 9112 §7.1 | one step of `chunked::wire_chunks` (no chunk-ext, D-028) |
| `chunk-data = 1*OCTET ; a sequence of chunk-size octets` | RFC 9112 §7.1 | `hex_value(size) == chunks[0].len()` in `wire_chunks`; non-empty because the size is at least 1 |
| `*chunk` | RFC 9112 §7.1 | `chunked::wire_chunks`, `concat` |
| `last-chunk = 1*("0") [ chunk-ext ] CRLF` | RFC 9112 §7.1 | `chunked::last_chunk()` = the three octets `0 CR LF` (D-028, D-030) |
| `trailer-section = *( field-line CRLF )` | RFC 9112 §7.1.2 | M1 `grammar::wire_field_lines`, used in `chunked::wire_chunked_body` |
| `chunked-body = *chunk last-chunk trailer-section CRLF` | RFC 9112 §7.1 | `chunked::wire_chunked_body` |
| `chunk-ext`, `chunk-ext-name`, `chunk-ext-val` | RFC 9112 §7.1.1 | no item: not accepted (D-028) |
| decoding pseudo-code | RFC 9112 §7.1.3 | no item; `theorems_m2::thm_chunked_structure` is the step-by-step reading of the relation |

Not from the ABNF: `Framing`, `Request`, `BodyLimits`, the serializers (`hexdig_of`,
`hex_digits`, `serialize_chunk`, `serialize_chunks`, `serialize_last_chunk`,
`serialize_body`), everything in `body_contract.rs` and `theorems_m2.rs`.

## 3. Points that need a careful read

### 3.1 The framing function

```
te = values of all field lines named transfer-encoding (case-insensitive), in order
cl = values of all field lines named content-length   (case-insensitive), in order

te empty, cl empty                                           -> NoBody
te has one entry, cl empty, entry is "chunked" (any case)    -> Chunked
te empty, cl has one entry, entry is a canonical decimal
   number not above max_content_length                       -> ContentLength(that number)
anything else                                                -> Invalid
```

Before all of this: if any field name is a look-alike of one of the two names (not the
name itself, but equal to it after ASCII lower-casing and reading `_` as `-`, for example
`Transfer_Encoding`), the answer is Invalid (D-039, `is_framing_lookalike`,
`thm_framing_lookalike_invalid`). The three "exactly when" statements carry the extra
condition "and no look-alike name".

- It is a function, so "total" and "deterministic" need no theorem. What needs checking is
  that it is the *intended* function. For that `theorems_m2.rs` pins it from a second side
  with statements that do not use `field_values`: three "exactly when" statements
  (`thm_framing_no_body_iff`, `_chunked_iff`, `_content_length_iff`, written with field
  indices) and one statement per attack class (`_te_and_cl_invalid`, `_te_not_chunked_invalid`,
  `_duplicate_te_invalid`, `_duplicate_cl_invalid`, `_bad_cl_invalid`).
- `field_values` does not split at commas and does not merge lines. `Content-Length: 5, 5`
  is one entry with the value `5, 5`, which is not a number, so Invalid.
- `eq_ignore_case` folds only A-Z. `chunKed` with U+212A KELVIN SIGN is not `chunked`.
- The value seen here is the M1 field value: OWS (SP / HTAB) around it is already stripped
  (D-013). `Transfer-Encoding:<TAB>chunked<SP>` is Chunked. `chunked` preceded by VT, FF or
  NBSP is not (VT / FF never pass M1; NBSP is obs-text and part of the value).
- The method is not consulted (D-035, A17). `thm_a17_request_end` says what that means for
  where a request ends.
- `ContentLength(0)` and `NoBody` are different answers with the same (empty) body. M3 needs
  the difference to decide what to emit.
- The limit is part of the function: a Content-Length above `max_content_length` is Invalid.
  That is why `request_framing` and `wire_request` take `BodyLimits`. Since the limit is a
  u64, an accepted length always fits a u64 (`FramingExec::ContentLength(u64)`).

### 3.2 The chunked relation

`wire_chunks(bytes, chunks)`: `bytes` is `size CRLF data CRLF` once per element of `chunks`.
`size` is hex digits, first digit not `0`, value equal to the length of that element.

`wire_chunked_body(bytes, data, trailers, limits)`: there exist `chunks`, `cb`, `tb` with
`bytes == cb + "0 CR LF" + tb + CR LF`, `wire_chunks(cb, chunks)`, `wire_field_lines(tb,
trailers)`, `data == concat(chunks)`, and the three limits hold
(`data.len() <= max_content_length`, `tb.len() + 2 <= max_trailer_len`,
`trailers.len() <= max_trailer_fields`).

The split points look free, as in M1, but they are not:
- a size is hex digits only, so it ends at the first CR, and the data length is then fixed;
- a chunk starts with a non-zero hex digit and the end starts with `0`, so the number of
  chunks is fixed;
- the trailer section is M1 field lines (each starts with a tchar) and the final CRLF starts
  with CR, exactly the situation of the M1 head.

That this really gives one reading and one end is `thm_chunked_unambiguous`,
`thm_chunked_prefix_free` and, in step-by-step form, `thm_chunked_structure`.

The chunk-data itself is arbitrary octets (it may contain CR, LF, `0 CRLF CRLF`, a whole
request). Only its length matters.

### 3.3 The whole request and THE boundary theorem

`wire_request(bytes, r, head_limits, limits)`: `bytes == hb + bb`, `accepts(hb, r.head,
head_limits)` (M1), and `wire_body(request_framing(r.head, limits), limits, bb, r.body,
r.trailers)`. For `Invalid` framing no `bb` exists, so the request is not accepted.

`thm_request_boundary`: if `b1` and `b2` are accepted requests (same limits) and `b1` is a
prefix of `b2`, then `b1 == b2` and they are the same `Request`. Taking `b1 == b2` this is
unambiguity; taking a proper prefix it is prefix-freeness. `thm_first_request_unique` is the
same fact for two prefixes of one stream. M3's no-smuggling argument rests
on this statement. Hand argument: heads are prefix-free and unambiguous (M1), so both have
the same head and the same framing; NoBody and ContentLength(n) bodies have a fixed length;
chunked bodies are prefix-free and unambiguous (3.2).

### 3.4 Limits

`BodyLimits { max_content_length: u64, max_trailer_len: usize, max_trailer_fields: usize }`.

- `max_content_length` bounds the content under both framings (D-027). There is no
  `max_chunk_size`: a chunk is never larger than the content.
- `max_trailer_len` counts the received octets after the `0 CRLF` line: the trailer section
  plus the final CRLF. The minimum is 2 (`body_limits_wf`).
- What a decoder must buffer: nothing for Content-Length; for chunked a size accumulator
  (at most 16 digits, `thm_chunk_size_line_strict`) and, because trailer spans must point
  into one contiguous input, the trailer section (at most `max_trailer_len`).
- `sanity_m2::pos_min_chunked_body`: under any well-formed limits `0 CRLF CRLF` is accepted,
  so the limits never make the chunked relation empty.

### 3.5 The streaming decoder contract

Ghost history `BodyProgress { consumed, data }`: all body octets consumed so far and all
content handed out so far. One step gets `input` and returns
`StepResult { consumed, data: Span, status }`; its meaning is
`StepOutcome { consumed, data, status }`; the history advances by the consumed prefix of the
input and the step's data (`advance`).

| Status | Condition on the history after the step (`post`) |
|---|---|
| `Done { trailers }` | `wire_body(framing, limits, post.consumed, post.data, trailers)` |
| `NeedMore` | no prefix of `post.consumed` is a complete body; `can_still_complete(post.consumed)`; `data_is_committed(post)`; and if the step consumed nothing: no prefix of `pre.consumed + input` is a complete body and `input.len() < max_trailer_len` |
| `Reject` | consumed 0, no data, and for every `ext` no prefix of `pre.consumed + input + ext` is a complete body |

What each clause buys:
- Done is boundary exactness: the octets consumed over all steps are exactly one body. Not
  one octet of the next request is consumed. With `thm_request_boundary` the end is unique.
- NeedMore, first clause: the decoder has not run past an end.
- NeedMore, `can_still_complete` (D-040): some continuation of the consumed octets is a
  complete accepted body. The decoder may not consume an octet that makes the body
  impossible; it must Reject. This also makes the next clause mean something on every
  NeedMore answer, and bounds the data handed out by `max_content_length`
  (`sanity_m2::neg_contract_content_limit`).
- NeedMore, next clause (`data_is_committed`): whatever complete body the consumed octets
  grow into, its content starts with the data handed out. For ContentLength this forces the
  data to be a prefix of the consumed octets; for chunked, a prefix of the chunk-data seen.
- NeedMore, third clause (progress): a step may consume nothing only if there is really no
  complete body in what it was shown, and only while the input is shorter than
  `max_trailer_len`. A caller whose buffer holds `max_trailer_len` octets can therefore
  always either get progress or supply more octets: no livelock. In practice "consumed
  nothing" happens only while waiting for the rest of the trailer section.
- Reject is never spurious. Octets offered but not yet consumed may be hopeless without the
  decoder having to say so at once (D-040).
- `NeedMore` means "not finished, call again", not "the input was exhausted": a step hands
  out one contiguous stretch of content, so after one chunk it returns with the rest of the
  input unconsumed and the caller calls again with that rest.
- A fresh decoder for `NoBody` or `ContentLength(0)` must answer Done at once with nothing
  consumed (the empty string is the complete body, so NeedMore and Reject are excluded).
- The decoder is created only for a framing other than `Invalid`.

`thm_decode_done_unique`: when Done satisfies the contract, Reject does not, and Done is
unique (same count, data, trailers). Done and NeedMore can both be allowed for one input
(the decoder may stop early and finish in the next step).

Not modelled, stated as caller obligations in the doc comment of `BodyDecoder`: end of
stream, use after Done / Reject (D-037); nothing more is read from the connection after
Invalid framing or Reject (D-041); the framing given to `new` is that of the parsed head.

Exec side, all frozen in `body_contract.rs`: `FramingExec` and the trait `FramingDecision`
(`f.view() == request_framing(head.view(buf@), *limits)`); `StepResult` / `StepStatus` with
`view` and `wf`; the trait `BodyDecoder` (`new`, `decode`, with `decode_step_ok` as the
obligation of a step; D-038); the trait `BodySerializer` (D-042).

### 3.6 Serializer statements

- `thm_hex_digits_correct`: the canonical hex spelling of n >= 1 is a strict chunk-size of
  value n.
- `thm_serialize_chunked_correct`: any pieces (empty ones allowed, they emit nothing) and any
  well-formed trailers that fit the limits serialize to a chunked body with exactly that
  content and those trailers.
- `thm_serialize_body_correct`: when the pieces and trailers fit the framing
  (`body_parts_fit`: exactly n octets and no trailers for ContentLength(n); content within
  the limit and valid, fitting trailers for Chunked) the canonical spelling is a body of that
  framing with that content and those trailers.
- `thm_serialize_body_roundtrip`: content and trailers of an accepted body, re-emitted under
  the same framing with the content cut in any way, are an accepted body with the same
  content and trailers. For Chunked the premise `trailers_fit` is needed: the canonical trailer section
  can be longer than the received one (one SP per field, as D-019).
- `serialize_chunk(empty)` is empty on purpose: `0 CRLF CRLF` would end the body.
  `serialize_last_chunk` on trailers that are not `valid_field` is as unsafe as the M1
  serializer on an invalid head (M1 review M-2); the frozen `BodySerializer` trait requires
  validity (D-042).

### 3.7 Strictness and the M2 attack classes

| Class | Why it is refused | Statement / example |
|---|---|---|
| A01, A02 CL+TE | both present is Invalid | `thm_framing_te_and_cl_invalid`; `neg_cl_and_te` |
| A03 TE case / near-miss values | only `chunked` up to ASCII case | `thm_framing_chunked_iff`, `thm_framing_te_not_chunked_invalid`; `pos_chunked_framing`, `neg_te_not_exactly_chunked` |
| A04 TE whitespace | M1 strips OWS, rejects VT/FF/space-before-colon; inner whitespace is not `chunked` | `thm_framing_te_not_chunked_invalid` |
| A05 duplicate TE | two TE lines is Invalid | `thm_framing_duplicate_te_invalid`; `neg_duplicates` |
| A06 TE lists | a value with a comma is not `chunked` | `thm_framing_te_not_chunked_invalid`; `neg_te_not_exactly_chunked` |
| A07 duplicate CL / list | two CL lines is Invalid; `5, 5` is not a number | `thm_framing_duplicate_cl_invalid`, `thm_framing_bad_cl_invalid`; `neg_duplicates`, `neg_cl_malformed` |
| A08 malformed CL | canonical decimal within the limit only | `thm_framing_bad_cl_invalid`, `thm_framing_content_length_iff`; `neg_cl_malformed`, `neg_cl_over_limit` |
| A11 bare LF / CR in chunk framing | CRLF after size, after data, at the end | `thm_chunked_structure`, `thm_chunk_size_line_strict`; `neg_chunk_bare_lf` |
| A13 chunk-size overflow | size <= `max_content_length` (a u64), at most 16 digits, no sign / prefix / whitespace | `thm_chunk_size_line_strict`; `neg_chunk_size_too_large`, `neg_chunk_size_leading_zero` |
| A14 chunk extensions | after the digits comes CR LF | `thm_chunk_size_line_strict`; `neg_chunk_extension`, `neg_contract_reject` |
| A15 oversized (body part) | limits are in the relations | `wire_chunked_body`; `neg_cl_over_limit` |
| A17 body on GET etc. | framed exactly, method ignored (forwarding is M3) | `thm_a17_request_end`; `pos_content_length` |
| look-alike names (A04/14) | `_` read as `-` gives a framing name: Invalid | `thm_framing_lookalike_invalid`; `neg_framing_lookalike` |
| A18 trailers | M1 field-line grammar, limits | `thm_chunked_structure`, `thm_trailers_valid`; `neg_malformed_trailer` |

Trigger shapes: no statement indexes `b[i]` together with `b[i + 1]`. Positions are named
through `subrange` or through concatenations (`starts_with_chunk`, `is_chunked_end`,
`starts_with_size_line`), following M1 review m-4.

## 4. Verified examples (`sanity_m2.rs`, 33 items, all verified)

Positive: P1 numbers (`3495`, `1aF` = 431, `hex_digits(431)` = `1af`); P2 no body, as a
whole `wire_request`; P3 `Content-Length: 5` on POST and on GET, body `hello`, six octets are
not that body, upper-case name; P4 `Transfer-Encoding: chunked` and
`transfer-encoding: CHUNKED`; P5 chunked body with two chunks; P6 with a trailer field; P7
`0 CRLF CRLF` accepted under any well-formed limits; P8 serializer outputs octet for octet;
P9 contract Done with trailing octets left unconsumed, and over-consuming Done refused; P10
contract NeedMore, and Reject refused there.

Negative: N1 CL+TE in both orders; N2 `chunked, identity`, `identity`, `xchunked`, empty TE
(any value whose length is not 7); N3 duplicate TE, duplicate CL with equal values; N4 `+5`,
`-5`, `05`, `5 5`, `5, 5`, `0x5`, empty, and any non-canonical value gives Invalid; N5 `10`
over a limit of 9; N6 `5;x` chunk extension; N7 bare LF after the size and after the data;
N8 a 17-digit size (2^64) under any limits, and size ten over a limit of 9; N9 `05` as a
size and `00` as last-chunk; N10 trailer `Host : a`; N11 contract Reject on `5;`; N12 `Transfer_Encoding` look-alike
(with Content-Length and alone: Invalid; `X-Transfer-Encoding`: unaffected, NoBody); N13 a
ten-octet chunk under a content limit of 9 may not be consumed and handed out as NeedMore.

Helper lemmas there (`lemma_chunked_start`, `lemma_size_is`, `lemma_field_line_name`) are
general and may be reused by the prover.

## 5. UNSURE

- **U1. (CLOSED by D-038: the lead added the trait; hardening the M1 proof is with the
  prover. Original text follows.)** Decoder contract is not a frozen trait; an M1 proof is brittle. I wrote the
  decoder interface as a trait in `body_contract.rs` (text below). With it, the M1 proof
  `core/src/proofs/lines.rs::lemma_field_line_unique` (not my file) exceeds its resource
  limit when the crate or its module is verified; verified alone
  (`--verify-only-module proofs::lines --verify-function lemma_field_line_unique`) it passes.
  The profile shows only vstd sequence-concatenation quantifiers and that proof's own
  quantifiers, none of mine. Narrowed down: it happens exactly when a trait method's
  `ensures` mentions `decode_step_contract` (by `&mut self` or by value, directly or through a
  wrapper, opaque or not); the `FramingDecision` trait and a decoder trait without that clause
  do not trigger it. I read this as an unstable M1 proof that is sensitive to the size of the
  context, not as an interaction with the M2 definitions, but I did not prove that. To meet
  "0 errors" without touching files I do not own, the decoder obligation is the predicate
  `decode_step_ok` plus a comment with the required signatures (D-036). Consequences: (1) the
  decoder's `requires`/`ensures` are again outside the freeze, the gap M1 review M-1 named;
  (2) the same M1 proof may fall over again when the implementer adds code. Suggested: the
  prover hardens `lemma_field_line_unique`, then the lead adds this trait and re-freezes:

  ```rust
  pub trait BodyDecoder: Sized {
      spec fn inv(&self) -> bool;
      spec fn framing(&self) -> Framing;
      spec fn limits(&self) -> BodyLimits;
      spec fn progress(&self) -> BodyProgress;
      spec fn finished(&self) -> bool;

      fn new(framing: FramingExec, limits: &BodyLimits) -> (d: Self)
          requires !(framing.view() is Invalid), body_limits_wf(*limits),
          ensures d.inv(), d.framing() == framing.view(), d.limits() == *limits,
              d.progress() == progress_start(), !d.finished();

      fn decode(&mut self, input: &[u8]) -> (r: StepResult)
          requires old(self).inv(), !old(self).finished(),
          ensures final(self).inv(),
              final(self).framing() == old(self).framing(),
              final(self).limits() == old(self).limits(),
              decode_step_ok(old(self).framing(), old(self).limits(), old(self).progress(), input@, r),
              final(self).progress() == advance(old(self).progress(), input@, r.view(input@)),
              final(self).finished() == !(r.status is NeedMore);
  }
  ```
  A throw-away implementation showed that the trait is accepted by Verus and that an
  "always Reject" decoder is refused by it.
- **U2. (CLOSED for the `_`/`-` family by D-039: such heads are now Invalid. The
  `Connection:` nomination case remains an M3 obligation. Original text follows.)** Near-miss framing field names (D-023). M2 treats these as ordinary fields; a
  lenient hop after the proxy may read them as framing fields:
  `Transfer_Encoding` / `Content_Length` (CGI, WSGI, PHP, some nginx/Apache setups map both
  `-` and `_` to the same variable name); and, not a near-miss name but the same effect,
  `Connection: Transfer-Encoding` or `Connection: Content-Length`, which tells the next
  conforming intermediary to delete the framing field (RFC 9110 §7.6.1). Names with spaces,
  control octets or obs-text cannot occur (M1). I found no other token that a recipient
  plausibly reads as these two names, but that is a judgement, not a proof. M3 must decide:
  reject or drop such fields before forwarding.
- **U3. `Transfer-Encoding: gzip, chunked` and `chunked,` are rejected (D-022).** The first
  is legal HTTP. The second is malformed for a sender but RFC 9110 §5.6.1 requires
  recipients to tolerate empty list elements; I reject it as the brief says.
- **U4. Three grammar choices are stricter than the RFC:** leading zero in Content-Length
  (D-026), leading zeros in chunk-size and a multi-zero last-chunk (D-030), any chunk
  extension (D-028, against "A recipient MUST ignore unrecognized chunk extensions").
- **U5. (CLOSED by D-040: NeedMore now requires `can_still_complete`. Original text
  follows.)** `data_is_committed` is vacuous on input that can no longer become a body (D-034).
  If the consumed octets have no completion, the clause constrains nothing, so a decoder
  that keeps answering NeedMore on such input may hand out arbitrary data until it rejects.
  Framing is not affected (Done is impossible there), but "the proxy only forwards octets the
  client sent as content" is then not implied for a request that ends in Reject. A cheap
  strengthening if wanted: in the NeedMore case add
  `out.data.len() > 0 ==> exists ext, body, trailers. wire_body(framing, limits, post.consumed + ext, body, trailers)`
  (data is handed out only while a completion exists). It costs the implementer a completion
  witness at each hand-out.
- **U6. The step contract's satisfiability is argued by hand only.** There is no theorem
  "for every reachable history and input some outcome satisfies the contract". My argument:
  consume chunk framing octet by octet; hand out chunk-data as it comes; at the trailer
  section consume nothing until the section is complete in the input; reject when the
  pending section reaches `max_trailer_len` without being complete. One consequence I want
  the lead to see: the decoder must consume the `0 CRLF` line before it starts waiting for
  the trailer section, otherwise the bound `input.len() < max_trailer_len` is off by three.
- **U7. Progress is bounded, not prompt.** With consumed > 0 a step may still be "lazy"
  (one octet at a time). The contract excludes livelock, not slowness.
- **U8. One content limit, no `max_chunk_size` (D-027).** Deviation from the brief.
- **U9. `max_content_length` also caps chunked content.** A chunked upload larger than the
  limit is rejected mid-stream, after part of it may have been forwarded. M3 must handle
  that (abort the upstream request).
- **U10. Trailers named Content-Length / Transfer-Encoding / Host are accepted by M2
  (D-031)** as inert trailer fields. RFC 9110 §6.5.1 forbids senders to generate them. M3 must
  not forward them blindly.
- **U11. Trailer limits are on received octets; the canonical spelling can be longer**
  (3.6). Same situation as D-019.
- **U12. Theorems are unproved statements.** Checked by hand argument only. Most likely to
  hide a slip: `thm_chunked_structure`, `thm_chunk_size_line_strict` (the bound of 16
  digits relies on `max_content_length` being a u64 and on no leading zeros),
  `thm_decode_done_unique` (needs prefix-freeness of `wire_body` for every framing),
  `thm_serialize_body_roundtrip` (its `trailers_fit` premise is needlessly required for
  ContentLength and NoBody too; harmless but not tight).
- **U13. Size.** About 510 code lines against a target of about 450. `theorems_m2.rs` (154)
  and the exec types in `body_contract.rs` are the bulk; I did not find a cut that keeps one
  statement per attack class.
- **U14. `wire_request` takes two limit structs** (`Limits` for the head, `BodyLimits`). I
  could not extend the frozen `Limits`.
- **U15. `spec/body_contract.rs` imports `crate::parse::types`** (`Span`, `FieldSpans`,
  `HeadSpans`, `fields_view`). That file is in SPEC.lock but lives outside `spec/`.
- **U16. Hex digits in either case are accepted; lower case is emitted (D-032).** Not an RFC
  question, noted because the proxy's output differs from its input here.
- **U17. Status codes** (400 vs 501 for an unknown transfer coding, 411, 413) are not
  modelled (D-016).
- **U18. End of stream (D-037) and close-after-reject (D-041) are caller obligations,**
  stated only in the doc comment of `BodyDecoder`; nothing machine-checks them before M3.
- **U19. Look-alike folding is `_` to `-` only (D-039).** That this is the only near-miss
  family is the reviewer's proved claim about names that pass M1 plus a judgement about what
  real gateways fold; other foldings (for example dropping `-` entirely) are not covered.
- **U20. The amended statements are unproved.** New or changed: `thm_framing_*_iff` (extra
  conjunct), `thm_framing_lookalike_invalid`, `thm_trailers_valid`, `thm_first_request_unique`,
  `thm_a17_request_end`, `thm_serialize_body_correct`, `thm_serialize_body_roundtrip`. The
  shapes follow the reviewer's proved lemmas, but the implementer's existing proofs of the old
  statements (`core/src/theorems_m2.rs`) no longer match and must be updated;
  `thm_framing_method_independent` no longer exists.
- **U21. Satisfiability of the amended step contract is still argued by hand** (U6). With
  `can_still_complete` the implementer needs a completion witness in every NeedMore state; I
  believe one exists in every state my U6 strategy reaches (digits so far within the
  remaining allowance, inside chunk-data, after `0 CRLF` with `max_trailer_len >= 2`), not
  proved.
