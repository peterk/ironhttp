# M4 spec notes: responses and persistent connections

Files (all under `core/src/spec/`, reading order): `response.rs`, `response_framing.rs`,
`response_transform.rs`, `connection.rs`, `conn_contract.rs`, `theorems_m4.rs`; verified
examples in `sanity_m4.rs`. Decisions: SPEC_DECISIONS.md D-073 .. D-093 and the M4 closure table.
Size: 996 non-blank, non-comment lines excluding `sanity_m4.rs` (about 150 of them are `use` /
`#[allow]` lines; `conn_contract.rs` carries about 60 lines of exec parser types). This is over
the 750-line target; see section 6.

Verification: whole crate `cargo verus verify -p ironhttp-core`: 910 verified, 0 errors
(876 before M4; `spec::sanity_m4` contributes 32). None of the M4 theorem statements is proved
here; that is the prover's job.

No frozen definition was changed. Reused unchanged: M1 `wire_field_lines`, `serialize_fields`,
`within_limits`, `accepts`, `Limits`; M2 `request_framing` (applied to the response field lines
through `fields_only`), `wire_body`, `serialize_body`, `concat`, `serialize_chunks`, `BodyLimits`,
`has_complete_body_prefix`, `framed_by_*`, `no_framing_field`; M3 `connection_ok`, `nominated`,
`has_close`, `kept_fields`, `framing_fields`, `has_special_lookalike`, `via_field`,
`decimal_digits`, `body_in_progress`, `proxy_inv`'s building blocks, `nothing_more_accepted`,
`waiting_is_justified`, `wait_bound`, `ProxyConfig(View)`.

## 1. The idea in twelve lines

1. A response head is "HTTP/1.1" SP three digits (100..599) SP reason-phrase CRLF, then field lines
   exactly as M1, then CRLF (`wire_response_head`). The reason is forwarded as received.
2. `response_framing(method, head, limits)` follows RFC 9112 §6.3 rules 1..8 in order. 1xx/204:
   no body, and no TE/CL allowed. HEAD/304: no body, TE/CL allowed but checked. 2xx to CONNECT:
   refused. Otherwise exactly the M2 request decision, with "no framing field" meaning
   "until close" instead of "no body".
3. An answer = interim (1xx) heads, then one final head and its body (`wire_answer`).
4. The proxy refuses 101, invalid framing, a bad Connection list, look-alike names, more than
   `max_interim` interim heads (`response_acceptable`, `answer_ok`) and answers 502.
5. It forwards each head with the M3 field cleaning, one canonical framing field, "connection:
   close" when it will close afterwards, and Via (`forward_response_head`). A close-delimited
   body is re-framed as chunked; trailers are dropped.
6. Its own responses are three fixed octet strings: 400, 417, 502, with "content-length: 0"
   and "connection: close" (`error_response`).
7. One request at a time: the proxy does not read the next client request until the answer
   to the current one is completely forwarded (D-087).
8. The connection state is four octet histories (`ConnHist`: client in/out, upstream in/out) and
   their meaning (`ConnView`: requests, answers, the answer in progress, the error written).
9. `conn_inv` ties them together: the request side is M3's `proxy_inv`; answers are read in
   request order with at most one request outstanding; the client gets exactly the forwarded
   answers in the same order; nothing is read from the upstream while no request is outstanding.
10. `ConnectionCore::step(event, input, out_upstream, out_client)` is the frozen exec contract:
    it keeps `conn_inv`, closes only for listed reasons (and always for some), writes error
    responses only for listed reasons, and cannot sit on input it could process.
11. `thm_pairing`: every client reading of the complete answers, under any limits, has exactly
    the proxy's boundaries and the forwarded answers, paired with the requests in order.
12. `thm_incomplete_never_read`: an answer the proxy had to cut short is never read as complete.

## 2. RFC rule to spec item

| RFC | Rule / sentence | Spec item |
|---|---|---|
| 9112 §4 | `status-line = HTTP-version SP status-code SP [ reason-phrase ]` | `wire_status_line` |
| 9112 §4 | `status-code = 3DIGIT` | `status_digits`, `is_valid_status` (100..599, 9110 §15) |
| 9112 §4 | `reason-phrase = 1*( HTAB / SP / VCHAR / obs-text )` | `is_reason_phrase` (also empty: the brackets) |
| 9112 §4 | "A server MUST send the space ... even when the reason-phrase is absent" | `wire_status_line` (SP required), `serialize_response_head` (always written), D-075 |
| 9112 §4 | lenient whitespace parsing MAY, "can result in response splitting" | not done: exactly one SP (D-075) |
| 9112 §2.1, §2.2, §5 | message format, CRLF, field lines | `wire_response_head` (reuses `wire_field_lines`), D-076 |
| 9110 §15.2 | 1xx interim; "A proxy MUST forward 1xx responses" | `is_interim_status`, `wire_interims`, `interims_ok`, `emit_interims`, D-081 |
| 9112 §9.2 | "associate each received response ... to the first outstanding request that has not yet received a final (non-1xx) response" | `wire_answer`, `wire_answers`, `answers_read` |
| 9112 §6.3 rule 1 | HEAD, 1xx, 204, 304: no body | `response_framing` branches 1, 2; `thm_resp_framing_bodiless` |
| 9112 §6.1, 9110 §8.6 | MUST NOT send TE / CL in 1xx or 204 | `response_framing` branch 1 (Invalid), D-077; `thm_resp_framing_1xx_204` |
| 9112 §6.1, 9110 §8.6 | TE / CL MAY be sent on HEAD / 304 | `response_framing` branch 2, `any_length`, `kept_cl`, D-078 |
| 9112 §6.3 rule 2 | 2xx to CONNECT is a tunnel | `response_framing` branch 3 (Invalid), D-079 |
| 9112 §6.3 rules 3..6 | TE+CL, chunked final, invalid CL, valid CL | M2 `request_framing` on `fields_only(fields)`; `thm_resp_framing_attacks`, `thm_resp_framing_pinned` |
| 9112 §6.3 rule 8, §8 | close-delimited response | `RespFraming::UntilClose`, `wire_resp_body` (`eos`), D-080 |
| 9112 §6.3 rule 5 | invalid response at a proxy: close, discard, 502 | `response_acceptable` -> `error_justified` (502), D-086 |
| 9110 §15.2.2 | 101 answers Upgrade | refused, D-083 |
| 9110 §7.6.1 | remove Connection, nominated fields, hop-by-hop set; own options | M3 `kept_fields`, `connection_ok`; `close_field`, `closes_after`, D-085, D-091 |
| 9110 §7.6.3 | Via in each forwarded message | `forward_response_head` (also on 1xx); not on generated responses (D-086) |
| 9112 §6.1 | recipient MUST parse chunked; MAY apply codings | UntilClose -> chunked (`emitted_framing`), D-084 |
| 9110 §15.5.1, §15.5.18, §15.6.3 | 400, 417, 502 | `error_reason`, `error_head`, `error_response`, D-086 |
| 9112 §9.3 | persistence; "close" | `closes_after`, `exchange_closes`, D-085 |
| 9112 §9.3.2 | pipelining MAY | not done toward the upstream: D-087, `conn_inv` (b), `awaiting_response` |
| 9112 §9.5 | early responses while sending a body | D-088: read and forwarded; close if complete first (`exchange_closes`) |
| 9112 §9.2, §6.3 (end) | data with no outstanding request; extra data after a response | `rest_ok` (P-4), `close_justified`, D-089 |
| 9112 §8, §6.3 rule 6, §9.6 | incomplete messages; half-close | `ConnEvent::*Eof`, `ConnHist::ueof/ceof`, D-090; `thm_incomplete_never_read` |
| 9110 §10.1.1 | 417 for Expect | `expect_head`, `error_justified`, D-093 |

## 3. Points that need a careful read

### 3.1 `response_framing` (response_framing.rs)
The order of the branches is the order of the RFC rules. `f` is M2's `request_framing` applied to
a head that has only the response's field lines (`fields_only`): M2's decision only ever looked
at the field lines (RFC 9112 §6: request framing is method-independent), so this is exactly
"rules 3..6 as for requests" and all M2 framing theorems carry over. Differences from a request:
(i) "no framing field" means UntilClose (rule 8) instead of NoBody (rule 7); (ii) the HEAD/304
branch checks the fields with the content limit lifted to u64 max (`any_length`); (iii) a 2xx to
CONNECT is Invalid. HEAD is compared ignoring case (D-079).

### 3.2 What is forwarded (response_transform.rs)
`forward_response_head` is total; it is only meaningful for acceptable heads, and `answer_ok`
guards every use. The framing field: CL(n) -> "content-length: n" (canonical); Chunked and
UntilClose -> "transfer-encoding: chunked"; NoBody -> the received Content-Length of a HEAD/304
response, or nothing. "connection: close" only on a final head after which the proxy closes
(`closes_after`). The body is M2 `serialize_body` of the emitted framing; for chunked one chunk
per non-empty piece, the pieces being however the implementation cut the content
(`pieces_fit_answers`).

### 3.3 The connection model (connection.rs)
`ConnHist` is the ground truth (octets). `ConnView` is the meaning; it is a spec function of the
exec state (`ConnectionCore::view`), constrained by `conn_inv` to be a decomposition of the
histories. `started_heads(v)` = complete requests then the one in progress; `answers[i]` answers
`started_heads(v)[i]`. `conn_inv` clause by clause:
- `requests_sent` is `proxy_inv` with the requests named (so `thm_conn_proxy_inv` is a direct
  consequence and M3's `thm_end_to_end` applies to `ci`/`uo`);
- `k <= |heads| <= k+1`: strict alternation. Because this holds in every state and histories
  only grow, the octets of answer i were consumed while request i was the only outstanding one;
- `answers_read` + `h.ui == concat(ubs) + v.ub`: the upstream octets are the answers, in order;
- `h.co == concat(emit_answers(..)) + cb`: the client octets are the forwarded answers, in order;
- `rest_ok`: while nothing is outstanding, nothing of a further answer is consumed (P-4) and `cb` is
  empty or one 400/417; while a request is outstanding, `current_ok`: complete interim heads
  (each written at once), then possibly the final head (written at once) and a body in progress
  (`resp_body_in_progress`: CL octets written at once, chunked as M2/M3, UntilClose written at
  once as chunk data), or, before any final head, one error response.

### 3.4 The exec contract (conn_contract.rs)
One `step` per event. Clauses (i)..(v) of the doc comment are the ensures, in that order. The
three "never spurious" predicates are `close_justified`, `error_justified` (connection.rs) and the
M3 `nothing_more_accepted`; `answer_hopeless` is the response-side analogue of M1 Reject. The
progress clauses are shaped after M3's `waiting_is_justified`: for client octets the only new
excuse is `awaiting_response` (back-pressure); for upstream octets `resp_waiting_justified`
allows waiting only for an incomplete head or an incomplete chunked body (bounded by the response
head limit and the trailer limit). The "must" clauses exclude the obvious degenerate
implementations: one that never closes after "close" (`exchange_closes ==> close`), one that
truncates a close-delimited body (`UpstreamEof` completes it), one that closes silently where a
502/400 is due, one that keeps unsolicited upstream octets.

### 3.5 Shell obligations (new rows for TCB.md section 2a; I did not edit TCB.md)
- **S-9** After a step returns `close`, write out everything appended to `out_client` and
  `out_upstream` so far, then close both connections (graceful close of the client side, RFC 9112
  §9.6 half-close, is recommended), and call `step` no more. The upstream connection is never
  reused, pooled or shared (S-1 becomes unconditional: the core closes it whenever it is not safe).
- **S-10** Read from the client only while the last `want_client_read` was true; when it becomes
  true and the shell already holds unconsumed client octets, call `step(ClientData, ..)` with them
  without waiting for new octets. Report the client end of stream once (`ClientEof`) and no
  client octets after it.
- **S-11** Read from the upstream whenever the upstream connection is open (also while no request
  is outstanding), and deliver every upstream octet read (`UpstreamData`) and the upstream end of
  stream (`UpstreamEof`) before delivering further client octets (`ClientData`). This is what
  makes P-4 effective: octets that arrive before the next request is forwarded close the
  connection instead of being taken for its answer.
- Buffers: the shell's upstream buffer must hold at least max(`resp_head_limits.max_head_len`,
  `resp_body_limits.max_trailer_len`) octets (progress clause bounds), its client buffer
  `wait_bound` (as M3). Configuration validation (S-8) extends to `conn_config_wf`.
- S-4 (upstream speaks HTTP/1.1) is now checked on every response (D-073) but stays an assumption
  for the request forwarded before the first response.

## 4. Verified examples (`sanity_m4.rs`, 32 items, all verified)

Positive: P1 `pos_200_content_length` (200 + CL 5: ContentLength(5), forwarded with canonical CL
and Via); P2 `pos_200_chunked`; P3 `pos_204` (empty reason); P4/P5 `pos_304_and_head_with_cl`
(no body, CL forwarded); P6 `pos_until_close_reframed` (UntilClose -> chunked + connection: close;
the octets "2\r\nhi\r\n0\r\n\r\n"; complete only at end of stream); P7 `pos_100_then_200` (one
answer with one interim head; the literal octets of the 100); P8 `pos_error_octets` (the literal
502, the 417 has 73 octets); P9 `pos_error_heads`; P10 `pos_error_answer` (the 502 is one complete
answer to GET and to HEAD); P11 `pos_conn_start` (`conn_inv` of the empty connection, any
configuration: `new` is satisfiable); P12 `pos_two_exchanges` (`conn_inv` on the concrete
two-exchange history GET -> 204, GET -> 204, plus `conn_config_wf` and `client_limits_ok`: the
premises of `thm_pairing` are satisfiable with k = 2).
Negative: N1 `neg_http_1_0`; N2 `neg_two_digit_status`; N3 `neg_missing_sp_after_status`; N4
`neg_bare_lf`; N5 `neg_te_and_cl` (GET, HEAD, 304); N6 `neg_duplicate_cl` (5 and 6; GET, HEAD,
304); N7 `neg_te_lookalike` ("Transfer_Encoding", on 200 and 204); N8 `neg_101`; N9
`neg_framing_on_204_and_1xx` (TE on 204, "Content-Length: 0" on 204, TE on 100); N10
`neg_status_range_and_interims` (600, 99, three interim heads with max 2); N11
`neg_connection_cl` ("Connection: content-length" in a response).

## 5. UNSURE

- **U-1 What the pairing theorems claim and do not claim.** They claim: given the methods of the
  requests the client sent, the client-side octets have exactly one reading (any limits, stream
  ending there or not), and it is the forwarded form of the upstream's answers, the i-th answer
  being what the upstream sent while request i was the only outstanding request. They do NOT
  claim that the upstream meant that answer for that request: pairing is positional (RFC 9112
  §9.2), so an upstream that is itself desynchronised (e.g. a back-end behind it that was
  smuggled into) produces answers the proxy pairs faithfully but wrongly. They do not claim
  anything about content, caching, or the meaning of status codes. They do not model a lenient
  client (there is no response-side analogue of the M3 lenient recipient, T4); the argument for
  lenient clients is only that every head the proxy writes is canonical (CRLF, single SP, no
  obs-fold, one framing field), which is not a theorem here.
- **U-2 `ConnView` uniqueness is not stated.** The contract's "must"/"only if" clauses refer to the
  view, which the implementer supplies; `conn_inv` pins it to the histories, and I believe the
  decomposition is unique (T1 for requests, `thm_answers_unique` for answers, prefix-freeness for
  heads, `error_octets` at the end), but I did not state or check a `thm_view_unique`. If the
  decomposition were not unique in some corner, an implementer could pick the more convenient
  view (e.g. to excuse waiting).
- **U-3 Composition with M3's `RequestProxy`.** The frozen M3 trait lets a step consume past a
  request boundary (a NoBody request followed by the next head in one call). The connection core
  must stop at each request boundary (D-087), so its implementer needs a request side that does
  (its own concrete `Proxy` with an extra ensures, or feeding the request side octet ranges it can
  bound). No spec change is needed, since `ConnectionCore`'s contract is stated on `proxy_inv`
  only, but this is a likely implementation hurdle.
- **U-4 The unsolicited-data race.** Upstream octets that are in flight (not yet read by the shell)
  when the next request is forwarded are indistinguishable from its answer. Inherent to HTTP/1.1;
  S-11 narrows it to octets the shell has not read yet.
- **U-5 Early answer (D-088).** The close is not announced in the early final response, and the
  client may keep sending body octets that are forwarded until the answer completes. A client end
  of stream while an early answer streams truncates it (close both).
- **U-6 Interim "Connection: close".** A "close" option on a 1xx is removed and ignored; only the
  final response's "close" counts for persistence.
- **U-7 Interoperability of strict choices:** HTTP/1.0 upstreams (D-073), "HTTP/1.1 200" without
  the trailing SP (D-075), "Content-Length: 0" on 204 (D-077), Transfer-Encoding codings other
  than chunked (D-080), case variants of HEAD (D-079), Proxy-Authenticate dropped from responses
  (fixed hop-by-hop set, D-054: a challenge from a proxy behind the upstream does not reach the
  client).
- **U-8 Behaviours of real upstreams and clients not modelled:** 1xx responses sent after the
  final response; a 100 Continue arriving for a request that is not using Expect (forwarded,
  harmless per RFC 9110 §15.2.1); responses to requests the proxy refused (none: a refused request
  is never forwarded); servers that send a body on 304 or HEAD (left in the buffer, the connection
  closes, D-089); TLS close_notify vs. TCP FIN for close-delimited bodies (RFC 9112 §9.8: an
  "incomplete close" must make the response incomplete; the shell must report `UpstreamEof` only
  for a clean close, otherwise treat it as an error and close without `UpstreamEof` -- this is
  another shell obligation, not modelled); timeouts (S-7) on the response side; clients that
  pipeline and expect parallelism; HTTP/2 or WebSocket upgrades (refused).
- **U-9 Hand-computed constants.** `client_limits_ok` (68 + pseudonym octets of growth, 3 extra
  fields, line length 36), the output bound `(8 + p) * ui + 73`, and the 73-octet maximum of an
  error response are computed by hand (the 73 is checked in `pos_error_octets`).
- **U-10 `answer_hopeless` for an over-limit close-delimited body** relies on `answer_possible`
  allowing the end of stream only at the end of the octets considered; this was fixed during
  writing (without it the contract would have been unsatisfiable in that state). No sanity lemma
  exercises this case.
- **U-11 Size.** 996 non-comment lines (about 850 without imports), above the 750 target. The
  largest parts are the contract (exec parser types, event enum, many clauses) and `connection.rs`.
- **U-12 Pseudonym and Via on 1xx.** RFC 9110 §7.6.3 says "each message that it forwards"; I read
  that as including interim responses.

## 6. Amendments after review (docs/M4_ADVERSARIAL_REVIEW.md)

Approved by the lead; every change only strengthens the spec. Decision entries D-094 .. D-100
(D-079, D-092, D-093 amended in place); TCB.md S-2 and S-9 amended, S-14 .. S-17 added.

| Finding | Change | Where |
|---|---|---|
| F1 (High) | `current_ok`, `fin: None`: `v.error matches Some(s) ==> s == 502 \|\| (s == 400 && v.cur is Some)`. A 400/417 can no longer answer a completely forwarded request; 417 is never written while a request is outstanding. Chosen over `!awaiting_response(nv)` in `error_justified` because it is a state invariant (part of `conn_inv`), usable by the theorems, and `error_justified` has no `nv`. D-094. | connection.rs |
| F2 (High) | New `is_bodiless_case_variant(m)`; `request_acceptable` gains `!is_bodiless_case_variant(head.method)`: "head", "Get", "delete", ... are refused with 400. `response_framing`'s case-insensitive HEAD test now only sees "HEAD" for forwarded requests. D-095; D-079 decided. | transform.rs (M3) |
| F3 (High) | Shell obligations S-14 (drain) and S-15 (end of stream last); module doc of conn_contract.rs. No contract change. D-099. | TCB.md |
| F4 (Medium) | New ghost field `ConnView::early` (false in `view_start`); `step` (vii) sets it exactly when a final head is consumed while `cur` is Some; `exchange_closes` gains `\|\| v.early`; `conn_inv` (f) `early ==> (outstanding && fin is Some) \|\| (k >= 1 && heads.len() == k)`. S-16 (one user per client connection). D-096. | connection.rs, conn_contract.rs |
| F5 (Medium) | `conn_config_wf` gains the three `usize` bounds of `client_limits_ok`; new statement `thm_client_limits_exist`. D-097. | response_transform.rs, theorems_m4.rs |
| F6 (Medium) | S-2 covers all four streams; S-17 forbids shell-written octets (timeouts close silently). | TCB.md |
| F7 (Medium) | S-9: lingering close of the client connection. | TCB.md |
| F8 (Low) | Not amended (requiring 502 on `answer_hopeless` needs an exact exec decision procedure); recorded as D-100, NEEDS-USER-REVIEW. | SPEC_DECISIONS.md |
| F9 (Low) | `step` (vi): `old.view().reqs` / `answers` are prefixes of the final ones. D-098. | conn_contract.rs |
| F10 (Low) | D-093 corrected: 417 permitted, not produced; the M4 exec sends 400. | SPEC_DECISIONS.md |

New sanity items (all verified): sanity_m3 `pos_head_exact` (P11: exact "HEAD" still accepted
and forwarded; GET/HEAD/DELETE/POST are not case variants), `neg_case_variant_methods` (N16:
"head", "Head", "get" refused without content); sanity_m4 `pos_rc_client_limits_exist` (the
example configuration still satisfies `conn_config_wf`, client limits exist),
`neg_huge_resp_head_limit` (the F5 counterexample configuration is no longer well-formed),
`neg_400_417_after_forwarded` (no `current_ok` with a 400/417 when `cur` is None),
`pos_early_closes` (the `early` mark makes a completed exchange close; without it the same state
does not). `pos_two_exchanges`, `pos_conn_start` still verify with the new field.

Expected to break (for the implementer/prover to adapt): `conn/machine.rs` (ConnView literal
needs `early`; new ensures (vi), (vii); `exchange_closes` and `conn_inv` changed), the M4 proofs
of `conn_inv` and the theorems that unfold `conn_config_wf`, `current_ok` or `exchange_closes`,
M3 exec/proofs of `request_acceptable` (the request-head check must refuse case variants), and
`adversarial/m4_error_pairing.rs` (its witness is now excluded, as intended), `m4_head_case`,
`m4_vacuity`.

## 7. Amendments 2026-11-20 (client compatibility)

User principle (2026-11-20): do not restrict the behaviour of common clients such as curl
unless it is clearly outside the RFC. M3 side: M3 notes §6. The pairing theorems
(`thm_pairing`, `thm_answers_unique`, `thm_answer_boundary`, `thm_error_paired`,
`thm_incomplete_never_read`, `thm_conn_proxy_inv`) are unchanged and stated exactly as before.

| Decision | Change | Where |
|---|---|---|
| D-104 | `closes_after(req, h, cfg)` gains `content_on_get_delete(req, cfg.proxy.body_limits)`: after the final response to a GET/DELETE with Content-Length content both connections close (via `exchange_closes`, contract (iii)), and that response carries "connection: close". `conn_inv` (g): `forall i < |heads| - 1. !content_on_get_delete(heads[i])` (no request is started after such a request). | response_transform.rs, connection.rs |
| D-105 | `expect_head(input, hl)` now means: a prefix of `input` is an M1-accepted head with `!expect_value_ok` (an Expect other than exactly "100-continue"). Contract (iv) new clause: a close on ClientData with `cur` None, not `awaiting_response`, and `expect_head(input)` must write 417 (was: 417 permitted, 400 written by the exec). A refused head with a valid "100-continue" gets 400. | connection.rs, conn_contract.rs |
| D-106 | `response_framing`: a 204 whose M2 framing is ContentLength(0) (exactly one "Content-Length: 0", no TE, no look-alike) is NoBody. `resp_framing_fields`: nothing for 1xx and 204 (the received CL 0 is removed; `kept_fields` already drops CL). | response_framing.rs, response_transform.rs |

Theorem statements:
- `thm_resp_framing_1xx_204` (changed for 204 only). Old: for 1xx and 204, NoBody <==>
  `no_framing_field && !has_framing_lookalike`. New: for 1xx the same; for 204 NoBody <==>
  `(no_framing_field || framed_by_content_length(fields, 0, bl)) && !has_framing_lookalike`;
  for both, the framing is NoBody or Invalid (so never a body).
- New `thm_forward_1xx_204_no_framing`: the forwarded head of an accepted 1xx/204 has no
  Content-Length and no Transfer-Encoding line.
- New `thm_get_delete_content_last`: in every `conn_inv` state no started request follows a
  GET/DELETE with content, and once its answer is complete `exchange_closes` holds. With
  contract (iii) (`exchange_closes(final) ==> r.close`) the connection then closes. This is the
  machine-checkable form of "a connection never forwards another request after a GET/DELETE
  with non-zero content".

100-continue walk-through (curl `-T`/`-d @big` with "Expect: 100-continue", D-105):
1. The head is complete and acceptable: the step consumes it and writes the forwarded head
   (with the Expect line) at once (M3 progress clause). `cur` is Some.
2. The upstream answers "100 Continue": `cur` is Some, so the proxy is not `awaiting_response`;
   upstream octets are read (S-11) and the interim head is accepted (`response_acceptable`) and
   written at once with Via (`current_ok`: `cb == emit_interims(..)`, D-081). This is how the
   upstream's 100 reaches the client. The proxy never generates a 100 itself.
3. curl sends the body (after the 100, or after its own timeout); the body is forwarded as it
   arrives (`want_client_read` is true while `cur` is Some).
4. The final response is forwarded; if it arrives before the body is complete (e.g. 401, 413,
   417 from the upstream), its head is consumed with `cur` Some, `early` is set (D-096), and
   when that answer completes both connections close (`exchange_closes`; D-088 early-answer
   case). The response does not announce "connection: close" (the proxy did not know it when
   it wrote the head).
A proxy-generated 417 is only ever written for a refused, not-started head (D-094 unchanged:
`current_ok` excludes 417 while a request is outstanding).

New and changed sanity items (all verified, `--verify-module spec::sanity_m4`: 39 verified):
P13 `pos_204_cl0` (204 + "Content-Length: 0": NoBody, accepted, forwarded with Via only), N9
`neg_framing_on_204_and_1xx` (rewritten: TE on 204, "Content-Length: 5" on 204, "Content-Length:
0" on 100, TE on 100 all Invalid), P14 `pos_expect_foo_417` (the 40 octets "GET / HTTP/1.1" CRLF
"Host: a" CRLF "Expect: foo" CRLF CRLF are M1-accepted, refused by the proxy, and an
`expect_head` whatever follows, so the contract requires 417), P15 `pos_get_content_closes` (GET
with Content-Length 5 answered by 204: `closes_after`; the forwarded 204 is "connection: close"
+ Via). `lemma_get_no_close` additionally shows the plain GET has no content.
`pos_two_exchanges` and `pos_conn_start` still verify with `conn_inv` (g).
