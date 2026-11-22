# M4 adversarial spec review

Reviewer's brief: find inputs or implementations that satisfy the frozen M4 spec
(`core/src/spec/response.rs`, `response_framing.rs`, `response_transform.rs`, `connection.rs`,
`conn_contract.rs`, `theorems_m4.rs`, `sanity_m4.rs`; D-070..D-093; TCB.md S-1..S-13) and are
still vulnerable or useless. Exec code in `core/src/conn/` was read, not edited.

| Kind | Meaning |
|---|---|
| **proved** | a Verus lemma in `core/src/adversarial/m4_*.rs`, verified |
| **UNCHECKED** | I read the text or code and reasoned about it; nothing machine-checked |

No spec file was changed. Findings are ranked Critical / High / Medium / Low / Info.

Result: no CRITICAL defect; three HIGH (F1 contract hole, F2 RFC mismatch in the client model, F3 missing shell obligation). Summary table at the end.

---

## F1 (HIGH). The contract allows a 400 to answer a request that was completely forwarded

**What.** `conn_inv` / `current_ok` allow a proxy-generated 400 or 417 while a request is
outstanding and *completely forwarded* (`awaiting_response`). `error_justified(400, ..)` checks
`!awaiting_response(ov)` on the state *before* the step only. So one ClientData step may do three
things. It consumes a complete request and forwards it. It then sees garbage after that request.
It then writes 400 and closes. Clause (iv) even *requires* the 400 once the step closes before
any final head. By the frozen `thm_error_paired`, the client reads that 400 as the final answer
to the forwarded request. Meanwhile S-9 makes the shell flush `out_upstream`, so the upstream
receives the request and runs it. The client is told "400 Bad Request" for a request that was
executed. A client or front-end that retries non-idempotent requests after a 4xx then runs it
twice. The answer is also misattributed: the 400 belongs to the garbage, not to the request.

**Counterexample (bytes).** Client sends `GET / HTTP/1.1\r\nHost: a\r\n\r\n\x00` in one read.
Allowed step from the empty connection: consume 27 octets, write `GET / HTTP/1.1\r\nHost: a\r\nvia: 1.1 p\r\n\r\n`
upstream, write `HTTP/1.1 400 Bad Request\r\ncontent-length: 0\r\nconnection: close\r\n\r\n` to
the client, close. A POST whose last body octets come before the garbage in the same read
gives the same result.

**Permitting clauses.** `connection.rs::current_ok` (the `fin: None` branch allows
`error_octets(v.error)` for any error status, whether or not `v.cur` is Some);
`connection.rs::error_justified` (400/417 checked against `ov`, not `nv`);
`conn_contract.rs::step` (iv) (`r.close && ClientData && fin is None ==> error is Some`).

**Machine-checked.** `adversarial::m4_error_pairing::witness_400_answers_forwarded_request`
(proved). It shows `hist_step`, `conn_inv`, `close_justified`, `error_justified(400)`, the
73-octet bound, `awaiting_response` of the post-state, and `error_reading(.., GET)` (the 400 read
as the answer to the forwarded GET) for every client that satisfies `client_limits_ok`.

**Exec.** Not affected. `Proxy::step_shaped` has `Rejected ==> consumed == 0`
(`proxy/machine.rs::shape_ok`), and while awaiting, the connection consumes nothing. So the exec
writes a 400 only before the refused octets' request starts. The hole is in the frozen contract:
another implementation, or a later refactor, can pass verification and still have this bug.

**RFC.** RFC 9110 §15.5.1 (a 400 is about *the* request it answers); RFC 9112 §9.2 (responses
pair with requests in order); RFC 9110 §9.2.2 (idempotent retry; a retry after a 4xx is
legitimate for the client).

**Fix (strengthening only).** In `current_ok`, `fin: None` branch: add
`v.error matches Some(s) ==> s == 502 || v.cur is Some`. A client-side error may then be
written for an outstanding request only while that request is still in progress, i.e. not
completely forwarded, so the upstream holds an incomplete request and the connection closes. Or,
equivalently for the step, add `!awaiting_response(nv)` to the 400 and 417 disjuncts of
`error_justified`. The exec already satisfies both.

## F2 (HIGH). "head" in lower case: the proxy frames the response as HEAD, an RFC client does not

**What.** The request side (M3 `request_acceptable`) accepts any method token. It forwards
`head` unchanged, since `transform_request_head` keeps the method. `response_framing` (D-079)
treats a response to `head` as a response to HEAD: NoBody, with the Content-Length line kept
(`kept_cl`). RFC 9110 §9.1 says "The method token is case-sensitive". So for an RFC-conformant
client, and for the upstream, `head` is an *unknown* method, not HEAD. For them RFC 9112 §6.3
rule 1 does not apply, and rule 6 does: the forwarded `content-length: 5` announces 5 body
octets. The proxy writes no body. The client then reads the first 5 octets of the *next* answer
on the connection as this response's body. Every later response is shifted. That is response
queue poisoning on the client connection. When the client side is a shared front-end (CDN, load
balancer, or any pooling forward proxy that keeps unknown method tokens), the next answer
belongs to another user. The reverse direction also exists. A case-sensitive upstream answers
`head` like any unknown method, e.g. 405 or 501 *with* a body. The proxy (NoBody) leaves that
body in the buffer. It closes when the body arrives in the same read (D-089). When the body
arrives later, after the next request was forwarded (S-10 forwards a buffered request at once;
the U-4 race), the body is consumed as the next answer.

**Counterexample (bytes).** Front-end to proxy: `head / HTTP/1.1\r\nHost: a\r\n\r\n` then
`GET /victim HTTP/1.1\r\nHost: a\r\n\r\n`. An upstream that compares methods ignoring case answers
the first with `HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n`. The proxy forwards
`HTTP/1.1 200 OK\r\ncontent-length: 5\r\nvia: 1.1 p\r\n\r\n` and then the victim's answer. The
front-end takes `HTTP/` from the victim's answer as the 5-octet body, then fails to parse or
misframes everything after it.

**Permitting clauses.** `transform.rs::request_acceptable` (no restriction on case variants of
HEAD); `response_framing.rs::response_framing` (`eq_ignore_case(req_method, m_head())`);
`response_transform.rs::kept_cl`. The pairing theorems do not catch this. `wire_answers` (the
client model of `thm_pairing`, `thm_answers_unique`, `client_reading_unique`) uses the same
`response_framing`, so the model client shares the proxy's case-insensitive reading of HEAD.
The theorem is self-consistent but describes a non-RFC client.

**Machine-checked.** `adversarial::m4_head_case::witness_lower_head_desync` and
`lemma_lower_head_accepted` (proved). `head` is accepted and forwarded as `head`. The proxy frames
the 200 + CL 5 as NoBody and forwards `[content-length: 5, via: 1.1 p]`. The *same forwarded
head*, read as the answer to a non-HEAD method (GET), frames as ContentLength(5) (computed
directly on the forwarded fields).

**RFC.** RFC 9110 §9.1 (method case-sensitive), §9.3.2 (HEAD); RFC 9112 §6.3 rules 1 and 6;
RFC 9112 §9.2 (pairing).

**Fix (strengthening only).** On the request side, refuse with 400 a method that equals HEAD
ignoring case but is not exactly `HEAD`. This adds one conjunct to `request_acceptable` and is
the option D-079 already names. Then `response_framing`'s case-insensitive comparison only ever
sees `HEAD`. Doing the same for `GET` and `DELETE` (D-066) is harmless and removes the last
case-variant methods. Change D-079 from NEEDS-USER-REVIEW to this choice.

## F3 (HIGH). Missing shell obligation: drain the upstream buffer before reporting `UpstreamEof`, and re-call `step` until it makes no progress

**What.** A close-delimited (rule 8) answer has no end in its octets. Its end is wherever the
shell reports `UpstreamEof`. `conn_inv` records that event as `ueof`. `upstream_ended(h, v) = ueof
&& ub.len() == 0` then lets the last answer carry `eos`, meaning "the stream ends right after
these octets". Nothing stops the shell from reporting `UpstreamEof` while upstream octets that
`step` has not consumed are still in its buffer. In that case the contract does not let the
proxy wait or refuse. Clause (iv) (`UpstreamEof && fin is UntilClose ==> answers.len() + 1`)
*forces* it to complete the answer with the content consumed so far and write the last chunk.
The client then reads a **complete, truncated** response: an integrity failure.
`thm_incomplete_never_read` does not apply, because the answer is complete.

The exec makes this the *natural* outcome for a careless shell. One upstream step does one
action. For a final head it consumes **only the head** (`conn/machine.rs`, final-head
transition: `consumed: n` = head length, phase -> Until) and leaves the body octets in the
shell's buffer. A shell that calls `step` once per socket read behaves like this. Read 1
returns `HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBB`. Read 2 returns 0 (FIN). The shell calls
`UpstreamData` (head consumed, `BBBB` left), then `UpstreamEof`. The client receives a complete
`200` with empty content. This happens for every small close-delimited response that arrives in
one segment. For Content-Length and chunked bodies the same shell causes only a hang or a
truncation the client can see. For requests (ClientData, the same one-action design: head first,
body on the next call) it causes a hang, or a dropped request on `ClientEof`.

TCB.md S-2 says only "re-presenting unconsumed octets in front of new ones", i.e. on the next
read. S-11 says "deliver ... the upstream end of stream ... before any further client octets".
Neither says *octets before end of stream*, nor *call again until consumed == 0*. M4_EXEC_NOTES
admits: "The contract does not require this, but nothing else delivers those octets."

**Counterexample.** Upstream bytes `HTTP/1.1 200 OK\r\nX-Foo: 1\r\n\r\nBBBB` + FIN, to a GET. A shell
that complies with S-1..S-13 as written, step sequence `UpstreamData(all) -> consumed 29;
UpstreamEof`. The client gets `HTTP/1.1 200 OK\r\nX-Foo: 1\r\ntransfer-encoding: chunked\r\nconnection: close\r\nvia: 1.1 p\r\n\r\n0\r\n\r\n`.

**Permitting clauses.** `conn_contract.rs` module doc and TCB.md S-2/S-11 (no ordering of
buffered octets relative to EOF, no "call until no progress"); `conn_contract.rs::step` (iv)
(completion forced at `UpstreamEof`); `connection.rs::upstream_ended`.

**Machine-checked.** `adversarial::m4_eof_order::witness_until_close_any_cut` (proved). For the
close-delimited `200 OK` + `X-Foo: 1`, the head followed by *any* content within the limit is a
complete, accepted answer with `eos`, and not one without `eos`.
`witness_two_cuts` (proved): the head alone and the head + `BBBB` are both complete answers,
one a proper prefix of the other, with different content. Which one the client receives is
decided only by where the shell puts the end of stream. The exec's "head only" step is read
from the code (UNCHECKED as a lemma).

**RFC.** RFC 9112 §8 ("A response that has neither chunked transfer coding nor Content-Length is
terminated by closure of the connection"; the recipient must tell incomplete messages apart),
§6.3 rule 8, §9.8.

**Fix (new shell obligations; add as TCB.md S-14, S-15, decision-log entry amending D-092).**
- **S-14 (drain).** After any `step` that returned `!close` and `consumed > 0` while unconsumed
  octets remain on that side, the shell MUST call `step` again with the remaining octets
  (same event) before it waits for more input on that side, and keep doing so until a call
  consumes 0 or closes.
- **S-15 (EOF last).** The shell MUST report `UpstreamEof` (or `ClientEof`) only when its buffer
  for that side is empty, or the last `step` on that side's data consumed nothing. That is,
  every octet received before the end of stream is offered (S-14) before the end is reported.
  (S-12 for TLS is a special case.)
- Contract-side strengthening that removes the shell dependence for UntilClose: state the
  progress clause for `UntilClose` and `ContentLength` as "consumes all of the input that
  belongs to the body", or make the exec consume the body octets that follow a head in the same
  step. Neither replaces S-15, because only the shell knows what is buffered.

## F4 (MEDIUM). Unsolicited or late upstream octets still pair with the next request (U-4 race), and several upstream faults feed it

**What.** P-4 closes the connection only on upstream octets that the core *sees* while no
request is outstanding. S-10 requires the shell to forward a buffered pipelined request at once
when `want_client_read` turns true. Any upstream octets still in flight at that moment become
the next request's answer. The notes treat this as an inherent race (U-4). It is the delivery
mechanism for several concrete upstream faults that the spec otherwise calls "closed":
- a body sent on a 204, a 304 or a HEAD response (U-8), or on `head` (F2);
- an upstream that answers early and ignores the request body (CL.0 / "server ignores body"
  desync). If the request is completely forwarded before the early answer arrives, `cur` is
  None and the exchange does not close (D-088 closes only if the answer completes *first*). The
  server then parses the body as a new request, and its second response arrives later;
- a 1xx sent after the final response.

**Counterexample.** Front-end connection: `POST /ignores-body` with `Content-Length: 34` and body
`GET /evil HTTP/1.1\r\nHost: a\r\n\r\n` (sent in one write), then a victim's `GET /`. The upstream
answers `301` + `content-length: 0` without reading the body, keeps the connection, and parses
the body as a request. The proxy forwards the 301. The exchange is complete and persistent, so
the proxy forwards `GET /` at once. The upstream's answer to `/evil` arrives and is read as the
answer to `GET /`.

**Permitting clauses.** `connection.rs::exchange_closes` (closes after an early answer only if
`v.cur is Some`); `conn_contract.rs::step` (v) `want_client_read`; TCB.md S-10/S-11; the
disclaimer in `thm_pairing` ("Nothing about which answer the UPSTREAM meant").
**Machine-checked.** No (UNCHECKED). The race is outside the model, since the model has no time.

**RFC.** RFC 9112 §9.2 (data without an outstanding request), §9.3 (server MUST read the body or
close), §6.3 (extra data after a response).

**Fix.**
- Decision-log entry: with S-1 the blast radius is one client connection. State explicitly that a
  client connection shared by several users (front-end pooling) is outside the guarantee, and
  make it a deployment assumption (TCB.md S-16).
- Optional strengthening (exec plus contract): close after any exchange whose request had a
  body and whose final response head was consumed before the request was completely forwarded
  (record "early" when the final head arrives while `cur is Some`, not only when the answer
  completes). This removes the CL.0 case.
- Optional shell obligation: after an exchange completes, read the upstream for a short
  quiescence window before forwarding a pipelined request. This narrows the race but does not
  remove it.

## F5 (MEDIUM). `thm_pairing` and `thm_error_paired` are vacuous for some well-formed configurations

**What.** Both theorems take `client_limits_ok(cfg, ohl, obl)` as a premise, and its head-length
clause is `ohl.max_head_len >= inl.max_head_len + inl.max_fields + 68 + p` with `ohl.max_head_len:
usize`. `conn_config_wf` does not bound `inl.max_head_len`. So for a well-formed configuration
whose response-head limit is near `usize::MAX`, no client limits exist, and the theorems say
nothing at all for it: not the decomposition, and not `client_reading_unique`, which itself
needs no limits. M4_PROOF_NOTES saw the problem ("`client_limits_ok` ... may be unsatisfiable
in usize") and worked around it only for `thm_incomplete_never_read`.

**Counterexample.** `rc()` with `resp_head_limits = { max_head_len: usize::MAX, max_fields: 20,
max_line_len: 200 }`.

**Machine-checked.** `adversarial::m4_vacuity::witness_pairing_vacuous_config` (proved):
`conn_config_wf` holds, and `forall ohl obl. !client_limits_ok`.

**Fix (strengthening).** Add to `conn_config_wf` that the response growth fits:
`inl.max_head_len + inl.max_fields + 68 + p <= usize::MAX`, `inl.max_line_len + 1 <= usize::MAX`,
`inl.max_fields + 3 <= usize::MAX`. Then add a theorem
`thm_client_limits_exist: conn_config_wf(cfg) ==> exists ohl obl. client_limits_ok(cfg, ohl, obl)`.
Alternatively, state `client_reading_unique` in `thm_pairing` without the premise. S-8 (validate
the configuration at start-up) then covers the new bound.

## F6 (MEDIUM). TCB.md S-2 covers only the upstream direction; nothing forbids shell-written client octets

**What.** S-2 says the shell "writes exactly the octets the core emits, in order, *to the
upstream*". M4 adds `out_client` and upstream input. The `conn_contract.rs` module doc states the
client direction, but TCB.md does not. Nothing forbids the shell from writing its *own* octets
to the client, and S-7 (timeouts in the shell) invites exactly that: a shell-generated
`504 Gateway Timeout`. Written in the middle of a forwarded Content-Length body, its octets are
counted as body. The client reads a *complete* response with forged trailing content, which
breaks `thm_incomplete_never_read`. Written at a boundary while a request is outstanding, the
504 is a correct answer, but the core does not know of it, so pairing for later requests is
unspecified.

**Counterexample.** `200` + `Content-Length: 100` is forwarded; 30 body octets are forwarded;
the upstream stalls; the shell's timer writes a 504 of about 80 octets and closes. The client
sees 100 body octets: 30 real, then 70 octets of the 504.

**Machine-checked.** No (UNCHECKED; shell behaviour is outside the model).
**RFC.** RFC 9112 §8 (incomplete messages), §6.3 rule 6.
**Fix (shell obligation; amend S-2, add S-17).** S-2 applies to all four streams. The shell
writes to either connection *only* octets appended by `step`, and on timeout (S-7) it closes
both connections without writing anything. If a timeout response is wanted, add a
`ConnEvent::Timeout` to the contract, with `error_justified(504)` only before a final head,
exactly like 502.

## F7 (MEDIUM). Graceful (lingering) close is not an obligation

**What.** The proxy closes right after a 400, 417 or 502, after an early answer (D-088, while
the client is still sending its body), and on `exchange_closes`. RFC 9112 §9.6 warns that closing
with unread client data in the receive buffer makes the TCP stack send RST. The RST can make
the client discard the response it has not read yet. So the client loses exactly the early
413, 400 or 502 the spec takes care to pair correctly. S-9 only "recommends" a half-close (spec
notes 3.5); TCB.md S-9 says "closes BOTH connections".

**Machine-checked.** No (UNCHECKED).
**RFC.** RFC 9112 §9.6 ("close in stages ... half-close ... continue reading from the connection
until it receives a corresponding close ... or a reasonable time").
**Fix (shell obligation; amend S-9).** On `close`, flush `out_client`, shut down the write side
of the client connection, and drain (discard) client input for a bounded time or octet count
before closing fully. The upstream connection closes immediately.

## F8 (LOW). Degenerate implementations: what the contract excludes and what it allows

Checked (closures, all proved in `adversarial::m4_degenerate`):
- **Always close / always 400 / 417 / 502 on a good request**:
  `closed_close_on_good_request`. On `GET / HTTP/1.1\r\nHost: a\r\n\r\n` from the empty connection,
  any step that reads no upstream octet and leaves the client stream open has neither
  `close_justified` nor `error_justified(s)` for any `s`. Helpers: `lemma_get_continues` (the
  request can be followed by another accepted one, so `nothing_more_accepted` fails for every
  cut) and `lemma_no_upstream_no_answer` (with `ui` empty there is no complete answer, so no
  `exchange_closes`).
- **Sit on a complete response head**: `closed_sit_on_response_head`.
  `resp_waiting_justified` is false when the input starts with an accepted head.
- **502 for a good answer**: `closed_502_on_good_answer`. The 204 head is not `answer_hopeless`.
- **Never forward a complete request**: excluded by M3's progress clause (already proved in M3
  `m3_chain::closed_withhold_complete_request`; `awaiting_response` is the only new excuse).

Allowed (weaknesses, liveness and latency only):
- **Wait on hopeless upstream input**: `witness_wait_on_garbage` (proved). One NUL octet can
  never start a response head, yet `resp_waiting_justified` holds. The proxy may sit with the
  connection open until `max_head_len` octets or the upstream end (502 is *allowed*,
  `answer_hopeless`, but not *required*). The exec does the same: it rejects only on CRLFCRLF or
  at the limit. An HTTP/1.0 or garbage upstream that keeps the connection open makes the client
  hang until the S-7 timeout. Fix: require 502 when `answer_hopeless(ov.ub + input)` and
  nothing was consumed (an M1-style "Reject when hopeless" progress clause), or accept and
  document this as D-017.
- **Withhold chunked content** (UNCHECKED). `body_in_progress(Chunked, ..)` requires only that the
  written data is *committed* (a prefix of the content), so an implementation may consume a
  chunked body and forward nothing until the last chunk. The same holds for waiting on chunk
  data below `max_trailer_len` octets (`resp_waiting_justified`). Server-sent events and
  long-polling responses can be delayed indefinitely. The exec forwards each decoded run at
  once. Fix: require the committed data to equal the data of every complete chunk consumed.
- **Consume 1 octet per step** (UNCHECKED). The progress clauses only constrain `consumed == 0`.
  Harmless only with the S-14 drain obligation (F3).

## F9 (LOW). The contract does not tie successive views together (ConnView uniqueness, U-2)

**What.** Each step ensures `conn_inv(final.hist(), final.view())`, but nothing relates
`final.view()` to `old.view()`. The temporal reading of P-2/P-3 ("answer i was consumed while
request i was the only outstanding one") relies on the view at every time being *the*
decomposition of the history. I believe it is unique: requests by M1/M2 uniqueness and
`body_in_progress` requiring incompleteness; answers by `thm_answers_unique`; CL(0) cannot be "in
progress" (`bb.len() < n`); UntilClose in progress is distinguished from complete by the
last-chunk `0\r\n\r\n` in `co`; an error response has no Via, so it is never a forwarded head. I
did not prove a `thm_view_unique` (UNCHECKED).
**Fix (cheap strengthening).** Add to `step`'s ensures: `old.view().reqs.is_prefix_of(final.view().reqs)`
and `old.view().answers.is_prefix_of(final.view().answers)` (and `error` monotone, which already
holds). The exec satisfies these by construction. Then U-2 no longer matters for the temporal
claims.

## F10 (LOW). 417 is allowed but never produced; D-093 text overstates it

The exec answers every refused request with 400 (M4_EXEC_NOTES). D-093's title and choice say
"now with 417". Curl-style clients that send `Expect: 100-continue` get 400 and fail instead of
retrying. The contract cannot force 417, because (iv) accepts either. Fix: decision-log
correction ("417 MAY; the M4 exec sends 400"), or require 417 when `expect_head(input)` and
`ov.cur is None`. Note: `expect_head` accepts any M1-accepted head with Expect, even one refused
for other reasons (e.g. TE+CL). Such a client retries without Expect and then gets 400.
Harmless.

## F11 (INFO). Checked and found sound

- **Strict alternation / queue.** `conn_inv` (b) together with `tail_ok(None) ==> tail empty`
  means that while awaiting an answer no client octet can be consumed, not even a partial
  head. No second request can be started (read).
- **Error inside a forwarded response.** `current_ok`'s `Some(f)` branch requires `v.error is None`.
  A 400, 417 or 502 can never be written after a final head (read).
- **Leftover octets in the same step.** `ev is UpstreamData && !outstanding(nv) && consumed <
  input.len() ==> close`. The exec closes when an answer completes with octets left (read).
- **Framing.** TE+CL, duplicate or invalid CL, TE other than `chunked`, look-alikes are refused
  for every status and method, including HEAD/304 under `any_length`. 1xx and 204 with any
  framing field are refused; 101 is refused; 2xx to CONNECT is refused; HTTP/1.0 status lines,
  bare LF, a missing SP and status codes out of range are all refused (frozen theorems plus
  sanity). The reason phrase cannot carry CR/LF. Close-delimited bodies are re-framed, so every
  forwarded response is self-delimiting.
- **Interop costs of strict choices** (D-073, D-075, D-077 `Content-Length: 0` on 204, CRLF after
  a response closing the connection, 502 when the upstream closes an idle persistent connection
  just as a request is sent, with no retry): accepted as decisions, listed only.

---

## Summary

| # | Severity | One line | Check |
|---|---|---|---|
| F1 | High | 400/417 may answer a completely forwarded request (upstream runs it; client told 400) | proved `m4_error_pairing` |
| F2 | High | `head` framed as HEAD by proxy, as GET-like by RFC clients: response desync | proved `m4_head_case` |
| F3 | High | No obligation to drain before `UpstreamEof` / re-call `step`: close-delimited body truncated yet complete | proved `m4_eof_order` (+ exec read) |
| F4 | Medium | Late upstream octets (HEAD/204 body, CL.0 early answer) pair with the next request | UNCHECKED |
| F5 | Medium | `thm_pairing` / `thm_error_paired` vacuous for wf configs with huge head limit | proved `m4_vacuity` |
| F6 | Medium | S-2 does not cover client writes; a shell 504 forges body octets | UNCHECKED |
| F7 | Medium | No lingering-close obligation; RST loses early/error responses | UNCHECKED |
| F8 | Low | Degenerate impls: 4 excluded (proved), wait-on-garbage allowed (proved), withholding chunked allowed | proved `m4_degenerate` |
| F9 | Low | Views of successive steps not related; add prefix monotonicity | UNCHECKED |
| F10 | Low | 417 never produced; D-093 wording | read |
| F11 | Info | Sound points checked | read |

Lemmas: `m4_error_pairing` 4, `m4_head_case` 2, `m4_eof_order` 3, `m4_degenerate` 8,
`m4_vacuity` 1, a total of 18 verified proof functions. No assume, admit or external_body.

Gate: `scripts/check.sh` prints CHECK PASSED (1129 verified, 0 errors; 1111 before this review).
Note for the prover: `crate::theorems_m4::lemma_cur_not_answer_some` is close to its rlimit. An
earlier version of `m4_head_case` that only *called* `prove_thm_forward_response_framing` made
it time out in the whole-crate run. I removed the call, and the module now computes the framing
directly. Consider giving that lemma more room or splitting it.

## Post-amendment status (after D-094 .. D-100, SPEC.lock re-frozen)

The witnesses of the three machine-checked spec findings are now excluded by the frozen spec.
Each was converted into a CLOSURE lemma that proves the attack is ruled out (`witness_*` renamed
to `closed_*`). Gate after the amendment: `scripts/check.sh` prints CHECK PASSED (1151 verified,
0 errors).

| Finding | Status | Machine-checked closure |
|---|---|---|
| F1 | CLOSED (D-094, `current_ok`) | `m4_error_pairing::closed_no_400_while_awaiting`: under `conn_inv`, while a completely forwarded request awaits its answer, a generated response is a 502. `closed_400_answers_forwarded_request`: the former witness step still satisfies `hist_step`, `close_justified` and `error_justified`, but its post-state violates `conn_inv`. |
| F2 | CLOSED (D-095, `request_acceptable`) | `m4_head_case::closed_lower_head_refused`: "head" is a case variant and is refused. `closed_forwarded_head_is_exact`: every forwarded method that equals HEAD ignoring case is exactly "HEAD" (and is the client's method). `closed_lower_head_desync`: the response-side disagreement still exists in isolation, but its request is never forwarded. Exec: `proxy/transform.rs` `is_bodiless_case_variant_span`. |
| F3 | Shell obligations S-14, S-15 (TCB.md) | `m4_eof_order` unchanged; it still shows why the obligation is needed. |
| F4 | PARTLY CLOSED (D-096, `early`) | The exchange now closes when the final head arrived while the request body was still being forwarded (exec `Conn::early`, step ensures (vii)). The race of the counterexample remains when the request is completely forwarded before the early answer arrives (the model has no time): S-16 (one user per client connection) bounds it. |
| F5 | CLOSED (D-097, `conn_config_wf`) | `m4_vacuity::closed_pairing_vacuous_config`: the huge-limit configuration is no longer well-formed. `closed_pairing_never_vacuous`: every well-formed configuration admits client limits (`theorems_m4::prove_thm_client_limits_exist`). |
| F6, F7 | Shell obligations S-2, S-17, S-9 (TCB.md) | none (shell) |
| F8 | Open, D-100 NEEDS-USER-REVIEW | `m4_degenerate` unchanged |
| F9 | CLOSED (D-098, step ensures (vi)) | Proved for the exec `Conn` (`conn/machine.rs` `view_mono`, `lemma_mono`). |
| F10 | D-093 corrected | the exec still sends 400, never 417 |

The rlimit note above: `theorems_m4::lemma_cur_not_answer_some` was split into
`lemma_body_after_heads` (the head matching), `lemma_cur_body_reading` (the facts about the
forwarded head) and a two-line remainder. Each now verifies with `rlimit(4)`, i.e. with more than
2x headroom under the default.

## Post-amendment status (after D-103 .. D-106, client compatibility, SPEC.lock re-frozen)

`scripts/check.sh`: CHECK PASSED (1183 verified, 0 errors).

| Finding | Status |
|---|---|
| F10 (417 allowed but never produced) | CLOSED by D-105: contract (iv) now REQUIRES 417 when the step closes on client data with no request in progress and the input starts with an M1-accepted head whose Expect is not exactly one "100-continue" (`expect_head`). The exec computes this from the head it already parses for `ReqInfo` (`proxy::transform::expect_bad_exec`, `conn::machine::lemma_expect_head_at` / `lemma_no_expect_head`) and writes 417 in `client_reject`; a head refused for another reason too (e.g. TRACE + "Expect: foo") also gets 417. Tests: `difftest/tests/conn.rs::expect_other_than_100_continue_is_417`, shell `e2e::expect_other_is_417`. |
| A17 at connection level (D-104) | New statement `thm_get_delete_content_last` (`theorems_m4::prove_thm_get_delete_content_last`), from the new exec invariant conjunct `no_gd_before_last` (conn_inv (g)) in `Conn::done_ok`. See M3 review appendix for the converted adversarial lemmas. |
| A21 204 + "Content-Length: 0" (D-106) | Accepted and forwarded without the line: `thm_forward_1xx_204_no_framing`; corpus `A21/05-204-cl0.resp` now `forward(status=204,len=0)`. |
