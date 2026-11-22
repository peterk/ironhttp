# M3 adversarial spec review

Reviewer's brief: show where the M3 headline claim ("the proxy is provably immune to HTTP
request smuggling ...") is weaker than it sounds: vacuous or weak statements, a recipient model
that is unfaithful or too narrow, contract holes, RFC mismatches. Where possible each point has a
machine-checked witness. Spec under review: `core/src/spec/target.rs`, `transform.rs`,
`stream.rs`, `recipient.rs`, `proxy_contract.rs`, `theorems_m3.rs` (frozen), D-049..D-065.

Result in one paragraph: **no CRITICAL defect.** T1 to T5 are not vacuous, and they compose.
For every state of a verified `RequestProxy`, the octets written so far are complete forwarded
messages plus at most one forwarded prefix. Every strict reading and every lenient reading of
the complete part has exactly the proxy's boundaries and the client's content. I proved this
composed statement here (`m3_chain::thm_end_to_end`). The claim is weaker than its wording in
three places, all MAJOR:
**(1)** the recipient models are method-blind. A back-end that frames GET/HEAD/DELETE as
bodiless (not RFC-compliant, but deployed) reads a smuggled second request out of a forwarded
GET body (A17). The proxy forwards such bodies against an RFC SHOULD NOT.
**(2)** the guarantee covers only the proxy's own output. After a Reject in mid-body, or at the
end of the client stream, the upstream connection holds a partial message. Any octets the shell
puts after it are swallowed as body by every recipient. The trait gives the shell no
exec-visible way to know this.
**(3)** the step contract has no real progress clause. It admits a proxy that never forwards a
complete request shorter than `wait_bound`.

| Kind | Meaning |
|---|---|
| **proved** | a Verus lemma in `core/src/adversarial/m3_*.rs`, verified |
| **read** | I read the text or code and reasoned about it; nothing machine-checked |

Verification: `m3_chain` 8 verified, `m3_recipient` 10, `m3_transform` 15 (33 items, 0 errors).
Whole crate: `scripts/check.sh` CHECK PASSED, 843 verified, 0 errors. Facts used: the proved
`crate::theorems_m3::prove_thm_*` (T2..T5, transform), `proofs/m3_*` helpers, sanity examples.
No spec file was changed.

---

## 1. The composed end-to-end statement (task 1)

Chain: `RequestProxy::new` requires `proxy_config_wf(cfg)` and fixes `config() == cfg.view()`.
`step` preserves `config()` and ensures `proxy_inv(consumed(), emitted(), config())`. The empty
state satisfies `proxy_inv` (`m3_chain::lemma_inv_start`). `proxy_inv` names the decomposition
`bs, reqs, outs, pieces, tail, partial`. That decomposition is exactly the premise of T3 / T4,
with `s = concat(bs)`. So T3 and T4 quantify over what the proxy really wrote (task 1a: yes),
not over an idealised output. `emitted()` is tied to the real growth of `out` by the `ensures`
(`fe == oe + fout[old..]`).

**Plain language.** At every moment, for every client byte stream: the client octets the
proxy consumed are complete requests R1..Rk plus the start of at most one more. The upstream
octets it wrote are E1..Ek plus P. Ei is the canonical spelling of the forwarded form of Ri,
with Ri's content octets. P is empty, or the forwarded head of the request in progress
followed by a prefix of its body (Content-Length: exactly the body octets consumed; chunked:
complete canonical chunks of committed content). Every M1/M2-grammar reading of E1..Ek, under
any limits, has exactly the boundaries E1..Ek and the forwarded requests. Every reading by the
lenient recipient model has exactly those boundaries and the client's content. Nothing is
consumed or written after Rejected or Closed. After a request with "close" the proxy is
Closed.

**Verus (proved, `core/src/adversarial/m3_chain.rs`):**

```rust
pub open spec fn end_to_end(consumed: Seq<u8>, emitted: Seq<u8>, cfg: ProxyConfigView) -> bool {
    exists|bs, reqs, outs, pieces, tail, partial|
        wire_messages(concat(bs), bs, reqs, cfg.head_limits, cfg.body_limits)
        && proxy_maps(reqs, outs, cfg) && pieces_fit(reqs, pieces) && partial_ok(tail, partial, cfg)
        && consumed == concat(bs) + tail
        && emitted == concat(emits(outs, pieces, cfg.body_limits)) + partial
        && strict_reading_unique(emits(outs, pieces, cfg.body_limits), outs, reqs)   // T3, any limits
        && lenient_reading_unique(emits(outs, pieces, cfg.body_limits), reqs)        // T4
}
pub proof fn thm_end_to_end(cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>)
    requires proxy_config_wf(cfg), proxy_inv(consumed, emitted, cfg),
    ensures end_to_end(consumed, emitted, cfg),
```

Suggested: move `end_to_end` / `thm_end_to_end` into `theorems_m3.rs` as the top-level theorem.
It is the sentence a user should read.

What it does **not** say. Each item is a finding below.
- (1b) How a recipient reads `partial` followed by octets that are not this proxy's: M-2.
- Recipients outside the two models, especially method-dependent framing: M-1.
- Liveness: M-3.
- (1c) "After close nothing is forwarded". This holds through the `ensures` of `step`:
  `ends_with_close(fc) ==> fclosed`, and `oclosed ==> consumed 0, out unchanged`. A step that
  consumes a close request plus further octets is excluded by the close clauses of
  `proxy_inv`, together with T1 prefix uniqueness and the fact that a complete request cannot be
  a `partial_ok` tail. That is read, not machine-checked: m-4.
- (1d) Premises. `proxy_config_wf` is satisfiable (sanity P9). `pieces_fit` and `close_only_last`
  are produced by `proxy_inv`, not assumed. `out_limits_ok` is used only by T2. It is
  unsatisfiable when `max_head_len + max_fields + 49 + p > usize::MAX`. T3 and T4 do not need it
  (n-1).

---

## 2. Findings, ranked

### CRITICAL

None. Both recipient models are non-vacuous. `thm_lenient_superset` holds, and the lenient
model admits the leniencies it claims (positive witnesses below). The composed theorem is real.

### MAJOR

**M-1. A17 downstream: the recipient models cannot express method-dependent framing, and the
proxy forwards bodies on GET / HEAD / DELETE.** (proved)
`lenient_head` never interprets the request-line. `lenient_framing` takes only the field
lines. So no reading of the form "GET is bodiless" exists in the model. Such back-ends are
not RFC-compliant (RFC 9112 §6: "Request message framing is independent of method
semantics"), but they are what corpus class A17 is about.
`m3_recipient::witness_a17_method_blind` takes the client request GET + "Content-Length: 18"
with body "GET / HTTP/1.1\r\n\r\n". The proxy forwards exactly
`serialize_request_head(out) + s_inner()`, one message for T3 and T4. For a GET-is-bodiless
reader (`get_bodiless_reading`), the forwarded head is a complete request. The remaining 18
octets are a strictly well-formed second request (`wire_request_head`, and `lenient_request`
with empty content). The proxy never treated them as a request.
`m3_transform::lemma_a17_forwarded_once` is the positive half, for any method: one message,
`content-length: n`, the n client octets, read as one message by both models.
The RFC is against forwarding here. RFC 9110 §9.3.1 (GET), §9.3.2 (HEAD), §9.3.5 (DELETE):
"content received in a GET request has no generally defined semantics ... might lead some
implementations to reject the request and close the connection because of its potential as a
request smuggling attack ... A client SHOULD NOT generate content in a GET request unless it is
made directly to an origin server that has previously indicated ... that such a request has a
purpose". The proxy is the client toward the upstream. D-055 picked "forward with explicit
framing", which is not the strict option.
Suggested change, new decision D-066, strict option: add a conjunct to `request_acceptable`:

```
&&& !(is_no_content_method(head.method) && !(request_framing(head, cfg.body_limits) is NoBody
        || request_framing(head, cfg.body_limits) == Framing::ContentLength(0)))
```

Here `is_no_content_method(m)` = `m` equals "GET", "HEAD" or "DELETE", compared
case-insensitively like D-058. Add the statement `thm_no_content_methods_have_no_body`: the
forwarded head of such a method frames NoBody or Content-Length(0). With that, T3 and T4
extend to method-blind recipients for these methods. The alternative is to document "upstream
frames requests independently of the method" as a deployment assumption in TCB.md, and to
state in the headline that the claim is for method-independent recipients.

**M-2. Partial output: the guarantee stops at the proxy's own octets, and the shell cannot tell
when a request is in progress.** (proved, plus read)
`m3_chain::witness_partial_absorbs_next` is general. Take an accepted head `hb` with framing
Content-Length(n), n >= 1. The state (consumed = `hb`, emitted = forwarded head) satisfies
`proxy_inv`. For EVERY `z` of length n, every strict reading (any limits) of
`emitted + z` is ONE request with head `h2` and content `z`. So if the client stops (end of
stream, timeout) or the proxy rejects in a chunked body, and the shell lets other octets follow
on that upstream connection, those octets are swallowed as body. A pooled connection reused for
the next client is the case. Whatever follows them is parsed as a new request: the
connection-reuse desync.
D-062 / the module doc of `proxy_contract.rs` state the obligation: "after Rejected or at the
end of the client stream while a request is incomplete: close the upstream connection". But:
- it is prose, and TCB.md does not list it (TCB.md has one generic shell row);
- `ProxyStep { consumed, status }` does not say whether a request is in progress. `NeedInput`
  is returned both between messages and mid-body. A shell that wants to reuse or pool upstream
  connections after a clean client close has no exec-visible fact to decide on;
- nothing says whether an upstream connection may be shared between client connections. It is
  safe only at message boundaries of every `RequestProxy` writing to it (and M4 response
  matching adds more conditions).

Suggested change. Add to `RequestProxy`:

```
spec fn at_boundary(&self) -> bool;          // tail and partial both empty
fn idle(&self) -> (b: bool) ensures b == self.at_boundary();
```

Add to `proxy_inv` (or a wrapper) the link
`at_boundary <==> exists bs reqs outs pieces. consumed == concat(bs) && emitted == concat(emits(..))`.
Add caller obligations to TCB.md: "an upstream connection is reused, or shared with another
client connection, only while the proxy that wrote to it is `idle()`; otherwise it is closed".
Optionally split `Rejected` into `Rejected { mid_message: bool }`.

**M-3. The step contract admits a proxy that never forwards a complete request (no
liveness).** (proved)
Clause (iv) bounds only `NeedInput` with nothing consumed: `input.len() < wait_bound`, where
`wait_bound = max_head_len + max_trailer_len`. It does not force consuming what can be consumed.
- `m3_chain::witness_idle_step_admitted`, general: from ANY open state (`proxy_inv`,
  amplification bound, not ended with close), on ANY input shorter than `wait_bound`, the
  answer "consumed 0, nothing written, NeedInput" satisfies every clause of `step`. That is
  `step_ensures`, the `ensures` transcribed clause by clause. The state is unchanged, so the same
  answer is admitted for ever.
- `m3_chain::witness_withhold_complete_request`, concrete: a fresh proxy (config P9,
  `wait_bound` = 200) is given the complete, acceptable 27-octet request
  "GET / HTTP/1.1\r\nHost: a\r\n\r\n". The idle answer is admitted. A client that sends one GET and
  waits is never served. Content-Length body octets below `wait_bound` can be held back the
  same way.
- The implemented `Proxy` does not do this (its head phase forwards a complete head at once,
  per docs/M3_EXEC_NOTES.md). The frozen trait does not demand it, so a re-implementation or
  refactor could regress silently.

Excluded (proved): `closed_always_reject_excluded`. Answering Rejected on that request, or on
any prefix of it, violates `nothing_more_accepted`.

Suggested change, a progress clause in `step`:

```
r.status is NeedInput ==> forall|k: int| r.consumed < k <= input@.len() ==>
    !(exists|e: Seq<u8>| proxy_inv(final(self).consumed() + input@.subrange(r.consumed as int, k), e, final(self).config()))
```

That is: NeedInput only when no longer prefix of the input could have been consumed. For the
head this means "no complete accepted head in the input"; for Content-Length "no body octet
left in the input". UNSURE: for chunked this also forces consuming incomplete chunk-size
lines. I did not check that the M2 decoder does that. If it does not, restrict the clause to
the head and Content-Length phases. Delete the 2nd half of (ii) ("keeps no client octets") or
make it a clause (m-2).

### MINOR

**m-1. Hop-by-hop removal and routing fields: exact names only.** (proved)
- `m3_transform::witness_hop_lookalikes_kept`: "Proxy_Authorization", "Keep_Alive" and
  "Max_Forwards" are not hop-by-hop, not framing look-alikes and not dropped. They are forwarded.
  "Max_Forwards" also passes the D-058 "OPTIONS with Max-Forwards" refusal, since `field_values`
  does not count it. A CGI-style back-end ("_" = "-", the very reason for D-039) reads them as
  the real fields. D-054 says ironhttp does not relay credentials; a client can still relay
  them with this spelling.
- `witness_x_forwarded_host_kept`: a client's "X-Forwarded-Host" (and likewise "Forwarded")
  is forwarded unchanged. A back-end that trusts these from "its proxy" again gets a second,
  client-chosen authority next to Host. That is the A16 confusion, one header further.
- `witness_httpoxy_kept`: "Proxy: ..." is forwarded (httpoxy, CVE-2016-5385 family).

Suggested change: in `is_hop_by_hop_name`, compare with `eq_folded` instead of
`eq_ignore_case`, or reject such look-alikes as D-039 does for framing names. Add a decision
(D-067) that removes or overwrites Forwarded / X-Forwarded-* / Proxy (an M5 configuration item
at the latest). Make `nominated` use `eq_folded` too, so `Connection: X-Foo` also removes
`X_Foo` (NOTE level).

**m-2. Chunked withholding and memory are prose (U-5).** (read)
`body_in_progress` for Chunked requires only that the written content is committed, not that
it is maximal. Clause (ii) "keeps no client octets of its own beyond O(1)" is in the doc
comment, not in the `ensures`. A trait implementation may buffer a whole chunked body. The
present `Proxy` holds counters only (M3_EXEC_NOTES). Suggested: state it, e.g.
`concat(pieces)` is the full decodable content of `bb` (the data a decoder could hand out
for the consumed octets), or a ghost bound `self.held().len() <= C`.

**m-3. Deployment assumptions are missing from TCB.md.** (read)
D-061 (upstream limits must satisfy `out_limits_ok`, otherwise fail-closed), D-062 (M-2), and
D-063 are not in TCB.md. D-063 matters most: the upstream must be HTTP/1.1, and RFC 9112 §6.1
says "A client MUST NOT send a request containing Transfer-Encoding unless it knows the server
will handle HTTP/1.1 requests". An HTTP/1.0 or TE-ignoring upstream reads a forwarded chunked
body as the next request. TCB.md is where a deployer looks. Add one row per assumption.

**m-4. The "nothing after close" property relies on an unproved argument.** (read)
`thm_emitted_is_prefix` does not use the close clauses (prover's note). No lemma shows that
`proxy_inv` excludes "close request + non-empty tail" under every decomposition. I believe it
does (section 1). Suggested: a theorem `thm_close_is_final`:
`proxy_inv(c, e) && wire_messages(c', ..) && c'.is_prefix_of(c) && last of c' has close ==> c == c'`.

**m-5. Routing hazards accepted by the target grammar (for M5's allowlist, not smuggling).**
(proved)
- `m3_transform::witness_odd_origin_forms`: "//e/x" (U-7), "/../x", "/%00", "/%2F" and
  "/?%0D%0A" are origin-form and forwarded byte for byte (RFC 9110 §7.7 forbids changing them).
- `witness_odd_authorities`: "-", "a.", "0x7f.1" (127.0.0.1 for inet_aton), "2130706433" (also
  127.0.0.1) and "a:99999" are accepted Host / authority values. "a." vs "a" is a mismatch for
  A16 but the same name for DNS.

Suggested: D-049 option (c) (reject a leading "//"). Add to D-050: no all-numeric or 0x-labels
unless a dotted quad, port <= 65535, no empty label, no trailing dot. Or decide explicitly
that M5 matches routes on raw octets only.

**m-6. RFC points without a decision entry.** (read)
- RFC 9110 §9.3.1/§9.3.2/§9.3.5 client "SHOULD NOT generate content" (M-1).
- RFC 9110 §7.2 "A user agent that sends Host SHOULD send it as the first field". The proxy
  keeps Host at its received position. Arguably not binding on a proxy; one line in D-051.
- RFC 9110 §15.5.14 (413) "the server MAY close the connection". A recipient with smaller limits
  rejects the forwarded head (T3 is vacuous for it). That is safe only if it then closes or
  still frames by the announced length. One line in D-061.
- Integer width at recipients: the proxy forwards Content-Length values and chunk sizes up to
  `max_content_length` (u64). Recipients with 32-bit lengths are non-compliant but exist.
  Suggest a default `max_content_length < 2^31` and a note in D-061.

### NOTE

- **n-1.** T2 is vacuous for configurations where `out_limits_ok` cannot hold in `usize`
  (prover's note). T3 and T4 are not affected.
- **n-2.** Positive witnesses that the lenient model really admits its leniencies (task 2), all
  proved in `m3_recipient`:
  - `pos_lenient_bare_lf_leading_empty`: LF "G" LF LF, a leading empty line and bare-LF line
    ends, read as one request with no content;
  - `pos_lenient_duplicate_cl05` (with `lemma_cl05_framing`): "Content-Length: 05" and
    "content-length: 5" with bare LFs, read as Content-Length(5) with content "hello"; any
    all-equal value is forced to 5;
  - `pos_lenient_chunk_extension`: "1;x" CRLF "a" CRLF "0" CRLF CRLF, read as content "a".

  The "anything goes" branches cannot make T4 vacuous. T4 is proved over all readings, and by
  T2 + superset at least one reading exists.
- **n-3.** Closure (proved, `m3_recipient::closed_emitted_lines_plain`). Every line of a
  forwarded head is non-empty, has no CR or LF, and starts with a tchar, so there is never an
  obs-fold and never a line starting with SP/HTAB. Every field line is the token name followed
  directly by ":" SP. So the "not modelled" items of U-3 cannot be triggered by the head:
  bare CR as a line end or CR replaced by SP, whitespace or CTL before the colon, obs-fold.
  An empty value is "name: " CRLF, read as empty by both models. Bodies are read by length.
- **n-4.** Fold set. `witness_dot_lookalike_kept`: "Transfer.Encoding" (with "." as a tchar) is
  forwarded next to the canonical content-length. Both models, and every recipient I know of,
  ignore it. It is listed because the fold set ({case, "_"}) is a modelling choice; U-3
  already says so.
- **n-5.** A16 (proved). The general lemmas `lemma_a16_mismatch_rejected` and
  `lemma_a16_userinfo_rejected` show rejection. Samples A16/01 (other host), 02 (added port)
  and 03 (userinfo) are rejected (`samples_a16_rejected`). A16/05 (case only) passes the
  agreement check (`sample_a16_05_case_only`), and the forwarded Host is the client's spelling
  (`closed_a16_accepted_shape`: exactly one Host, value unchanged, target origin-form). Port and
  trailing-dot differences are rejected (no normalisation).
- **n-6.** Connection (proved). `lemma_connection_refused`: any option that is CL/TE/Host/Via in
  any case, or a "_" look-alike, rejects the request. Concrete samples are in sanity N5..N8. The
  proxy emits no Connection field of its own, so the upstream connection is persistent
  (HTTP/1.1 default), and "close" is not forwarded (D-060). This is correct; it is the reason
  M-2 matters.
- **n-7.** Recipient latitude classification (task 2), by reading:

| Latitude point | Status | Why it cannot change boundaries of the proxy's output |
|---|---|---|
| bare LF / leading empty lines (RFC 9112 §2.2) | modelled | positive witness n-2 |
| bare CR as invalid / replaced by SP (RFC 9112 §2.2) | irrelevant | no CR in heads except CRLF (n-3) |
| bare CR as line end (not RFC) | not modelled, irrelevant | same |
| whitespace before colon, obs-fold (RFC 9112 §5.1, §5.2) | modelled (any framing) | never emitted (n-3) |
| `_`/`-` names (D-039) | modelled for CL/TE | look-alikes rejected; hop-by-hop look-alikes forwarded (m-1, not framing) |
| other name folds (".", Unicode, trailing junk) | not modelled | n-4 |
| CL lists, leading zeros (RFC 9112 §6.3 r.5) | modelled | proxy emits one canonical value |
| TE + CL, TE lists (RFC 9112 §6.1, §6.3 r.3/4) | modelled (any framing) | never emitted |
| chunk-ext, leading zeros, LF-only chunk lines (§7.1, §7.1.1) | modelled | canonical chunks |
| 32-bit chunk-size / CL overflow (not RFC) | not modelled | m-6 |
| method-dependent framing (not RFC) | **not modelled** | **M-1, witnessed** |
| HTTP/1.0 or TE-ignoring upstream (not 1.1) | not modelled | D-063, m-3 |
| POST without CL read until close (not RFC for requests, §6.3 r.7) | not modelled | the proxy never emits a body without CL/TE; such a recipient would swallow the next pipelined request (response desync, M4) |
| pipelining unsupported / discarded (RFC 9112 §9.3.2) | not modelled | not a framing difference; M4 |
| trailer merge (RFC 9110 §6.5.1) | irrelevant | no trailers forwarded (D-057) |

- **n-8.** Transformation against RFC (task 3), by reading:
  - §7.6.1 "Intermediaries MUST parse a received Connection header field ... remove ... and
    then remove the Connection header field itself": done, by exact name (m-1).
  - §7.6.3 Via MUST: done.
  - §7.6.2 Max-Forwards MUST (TRACE/OPTIONS): TRACE rejected, OPTIONS + Max-Forwards rejected
    (look-alike m-1).
  - §10.1.4 TE: always removed.
  - §7.8 Upgrade: always removed.
  - §10.1.1 Expect: rejected (D-059).
  - RFC 9112 §3.2.2 "MUST ignore the received Host ... and instead replace it": rejected on
    mismatch instead (D-051). When the authority differs only in case, the client's Host
    spelling is forwarded and the target's spelling is dropped (n-5).
  - Every D-049..D-065 choice is the strict option except D-055 for GET/HEAD/DELETE bodies
    (M-1) and D-054 (exact names, m-1).
- **n-9.** Degenerate trait implementations (task 4), proved or read:
  - "always Rejected" is excluded (`closed_always_reject_excluded`);
  - "lying ghost `emitted`" is excluded by the `ensures` (emitted = old + real `out` growth);
  - "consume the head, write nothing" is excluded by `partial_ok` (the forwarded head is
    written when the head is consumed);
  - "Content-Length octets consumed but not written" is excluded (`pb == bb`);
  - "step after Rejected/Closed" is excluded (consumed 0, `out` unchanged);
  - "never consuming" is admitted (M-3);
  - "buffer chunked content" is admitted at trait level (m-2).

---

## 3. Attack class -> lemmas

| Class | Lemma (`core/src/adversarial/`) | Says | Status |
|---|---|---|---|
| headline | `m3_chain::thm_end_to_end(cfg, consumed, emitted)` | composed T5 + T3 + T4 for the real proxy state | proved, general |
| A16 | `m3_transform::lemma_a16_mismatch_rejected(head, cfg)` | absolute-form authority != Host up to case: None | proved, general |
| A16 | `m3_transform::lemma_a16_userinfo_rejected(head, cfg, k)` | "@" in the authority: None | proved, general |
| A16 | `m3_transform::closed_a16_accepted_shape(head, cfg, h2)` | accepted: one valid Host, forwarded unchanged; abs-form agrees with it; target origin-form | proved, general |
| A16 | `m3_transform::samples_a16_rejected()`, `sample_a16_05_case_only()` | corpus 01, 02, 03 rejected; 05 accepted (case) | proved, concrete |
| A17 (forwarding) | `m3_transform::lemma_a17_forwarded_once(cfg, x, r, o, n)` | any method, CL(n): one message `content-length: n` + the n octets, for every strict and lenient reading | proved, general |
| A17 (downstream) | `m3_recipient::witness_a17_method_blind()` | a GET-is-bodiless recipient reads a 2nd request | proved witness (M-1) |
| A17 / D-062 | `m3_chain::witness_partial_absorbs_next(cfg, hb, head, h2, n, z)` | after a forwarded CL head, any next n octets are body for every strict recipient | proved witness (M-2) |
| D-039/D-053 | `m3_transform::lemma_connection_refused(head, cfg, i)` | Connection: CL/TE/Host/Via (case, `_`): None | proved, general |
| contract | `m3_chain::witness_idle_step_admitted(..)`, `witness_withhold_complete_request(oout)` | idle NeedInput admitted for ever | proved witness (M-3) |
| contract | `m3_chain::closed_always_reject_excluded(k)` | rejecting a good request or prefix is excluded | proved |
| recipient | `m3_recipient::pos_lenient_bare_lf_leading_empty`, `pos_lenient_duplicate_cl05`, `pos_lenient_chunk_extension`, `lemma_cl05_framing` | the lenient model admits its leniencies | proved |
| recipient | `m3_recipient::closed_emitted_lines_plain(h)` | forwarded head lines: tchar first, no CR/LF, `name ":" SP` | proved, general |
| semantics | `m3_transform::witness_hop_lookalikes_kept`, `witness_x_forwarded_host_kept`, `witness_httpoxy_kept`, `witness_dot_lookalike_kept`, `lemma_kept_complete` | what is forwarded although it looks like something else | proved (m-1, n-4) |
| routing | `m3_transform::witness_odd_origin_forms`, `witness_odd_authorities` | accepted targets / authorities that are routing hazards | proved (m-5) |

Main signatures:

```rust
// m3_chain
pub proof fn thm_end_to_end(cfg: ProxyConfigView, consumed: Seq<u8>, emitted: Seq<u8>)
    requires proxy_config_wf(cfg), proxy_inv(consumed, emitted, cfg),
    ensures end_to_end(consumed, emitted, cfg);
pub proof fn witness_partial_absorbs_next(cfg: ProxyConfigView, hb: Seq<u8>, head: RequestHead,
        h2: RequestHead, n: nat, z: Seq<u8>)
    requires proxy_config_wf(cfg), accepts(hb, head, cfg.head_limits),
        transform_request_head(head, cfg) == Some(h2),
        request_framing(head, cfg.body_limits) == Framing::ContentLength(n), n >= 1, z.len() == n,
    ensures proxy_inv(hb, serialize_request_head(h2), cfg),
        forall|bs2, parsed, hl2, bl2| wire_messages(serialize_request_head(h2) + z, bs2, parsed, hl2, bl2)
            ==> bs2 == seq![serialize_request_head(h2) + z] && parsed.len() == 1
                && parsed[0].head == h2 && parsed[0].body == z;
pub proof fn witness_idle_step_admitted(cfg: ProxyConfigView, oc: Seq<u8>, oe: Seq<u8>, input: Seq<u8>, oout: Seq<u8>)
    requires proxy_inv(oc, oe, cfg), oe.len() <= (8 + cfg.pseudonym.len()) * oc.len(),
        !ends_with_close(oc, cfg), input.len() < wait_bound(cfg),
    ensures step_ensures(cfg, oc, oe, false, input, oout, oout,
        ProxyStep { consumed: 0, status: ProxyStatus::NeedInput }, oc, oe, false);
// m3_transform
pub proof fn lemma_a17_forwarded_once(cfg: ProxyConfigView, x: Seq<u8>, r: Request, o: Request, n: nat)
    requires proxy_config_wf(cfg), wire_request(x, r, cfg.head_limits, cfg.body_limits),
        proxy_request(r, cfg) == Some(o), request_framing(r.head, cfg.body_limits) == Framing::ContentLength(n),
    ensures request_framing(o.head, cfg.body_limits) == Framing::ContentLength(n), r.body.len() == n,
        framing_fields(request_framing(r.head, cfg.body_limits)) == seq![Field { name: name_content_length(), value: decimal_digits(n) }],
        emit_request(o, seq![r.body], cfg.body_limits) == serialize_request_head(o.head) + r.body,
        /* every strict reading: one message, parsed == [o]; every lenient reading: one message, content r.body */;
pub proof fn lemma_a16_mismatch_rejected(head: RequestHead, cfg: ProxyConfigView)
    requires !is_origin_form(head.target), field_values(head.fields, n_host()).len() == 1,
        !eq_ignore_case(abs_authority(head.target), field_values(head.fields, n_host())[0]),
    ensures transform_request_head(head, cfg) is None;
pub proof fn lemma_connection_refused(head: RequestHead, cfg: ProxyConfigView, i: int)
    requires 0 <= i < conn_options(head.fields).len(), refused_option(conn_options(head.fields)[i]),
    ensures transform_request_head(head, cfg) is None;
// m3_recipient
pub proof fn witness_a17_method_blind()   // see file; ensures proxy_request(..) == Some(o),
    // emit == serialize_request_head(out) + s_inner(), get_bodiless_reading(serialize_request_head(out)),
    // wire_request_head(s_inner(), GET / no fields), lenient_request(s_inner(), empty)
```

---

## 4. Stated, unproven

- `thm_close_is_final` (m-4): no decomposition of a `proxy_inv` state has a close request
  followed by a non-empty tail. Argued in section 1, not machine-checked.
- Satisfiability of the suggested progress clause (M-3) by the existing `Proxy`, especially in
  the chunked phase (it depends on whether the M2 decoder consumes incomplete size lines).
- A spec-level witness for chunked withholding (m-2): `proxy_inv` with consumed
  "5\r\nhello\r\n" and nothing written. Not built; it needs `can_still_complete` /
  `!has_complete_body_prefix` for concrete chunked octets.
- A witness for an HTTP/1.0 / TE-ignoring upstream (D-063). Not built (same shape as M-1, with
  `transfer-encoding: chunked` ignored).
- A trait-generic form of `thm_end_to_end` over states reachable by `new` / `step` (needs a
  reachability predicate). The plain-language chain in section 1 is by reading of the
  `ensures`.
- Lenient positive witnesses for a Content-Length list "5, 5" and for leading-zero chunk sizes
  in a full message. `lenient_size` with leading zero is sanity P8.

## 5. Unsure

- M-1 severity: MAJOR rather than CRITICAL because the headline is worded for compliant
  recipients. If the user reads "any recipient that a deployment might put behind the proxy",
  it is CRITICAL until D-066 or a TCB assumption exists.
- M-3 suggested clause vs the chunked decoder (see section 4).
- Whether pooling or sharing upstream connections is planned for M5 at all. If every client
  connection gets its own upstream connection that is closed with it, M-2 shrinks to "close
  upstream after Rejected", which D-062 already says (but still only in prose).

## 6. Files and verification

- New: `core/src/adversarial/m3_chain.rs`, `m3_recipient.rs`, `m3_transform.rs`; three
  `pub mod` lines in `core/src/adversarial/mod.rs`; this report.
- Per module (`cargo verus focus -p ironhttp-core -- --verify-module adversarial::m3_xxx`):
  m3_chain 8 verified, m3_recipient 10, m3_transform 15; 0 errors.
- `scripts/check.sh`: CHECK PASSED, `verification results:: 843 verified, 0 errors` (810 before
  plus 33 here); `cargo build --workspace` and `cargo test --workspace` ok; the review modules
  use glob imports of the sanity files and fully qualified paths, so the ghost-erased plain build
  compiles.
- Not mine to change: `corpus/INDEX.md` still lists A16 and A17 as `pending(M3)`. Suggested
  entries: A16 -> `m3_transform::lemma_a16_mismatch_rejected`, `lemma_a16_userinfo_rejected`,
  `samples_a16_rejected`; A17 forwarding -> `m3_transform::lemma_a17_forwarded_once`; A17
  downstream -> open (M-1).

## Appendix: status after spec amendment (D-066..D-072)

Written by the implementer/prover after the frozen M3 spec was amended. `scripts/check.sh`:
CHECK PASSED, 876 verified, 0 errors.

| Finding | Status | Closed by |
|---|---|---|
| M-1 (A17 downstream, method-dependent framing) | **closed** for GET/HEAD/DELETE (any letter case) | D-066 conjunct of `request_acceptable`; `thm_bodiless_methods` (`theorems_m3::prove_thm_bodiless_methods`); `m3_recipient::closed_a17_get_body_rejected` (the former witness head is now rejected), `closed_bodiless_methods_no_body` (general form). Method-dependent framing for other methods stays outside the models (TCB.md S-6). |
| M-2 (partial output, shell cannot tell) | **closed in the core**; the shell side stays an obligation (TCB.md S-1) | `RequestProxy::idle()` (exec, `ensures b == at_boundary(consumed, config)`), `thm_boundary_output`. `m3_chain::witness_partial_absorbs_next` is still true and kept: it shows why S-1 is needed. |
| M-3 (no liveness: idle steps admitted) | **closed** | progress clause `waiting_is_justified` of `step`; `m3_chain::step_ensures` gained it; `closed_idle_step_excluded` (general: at a boundary, an input with an accepted head prefix cannot be answered "0 consumed, NeedInput"), `closed_withhold_complete_request` (the former concrete scenario). `closed_always_reject_excluded` kept. |
| m-1 (hop-by-hop look-alikes) | **closed** for the 14 special names; **open** for X-Forwarded-*/Forwarded (D-068), httpoxy and non-"_" foldings (D-067 scope) | D-067 conjunct `!has_special_lookalike`; `m3_transform::closed_hop_lookalikes_rejected`. Kept as documentation of the open points: `witness_x_forwarded_host_kept`, `witness_httpoxy_kept`, `witness_dot_lookalike_kept`. |
| m-4 (nothing after close unproved) | **closed** | `thm_close_is_final` (`theorems_m3::prove_thm_close_is_final`, via `proofs::m3_boundary::lemma_no_request_in_tail`). |

Lemmas changed / removed / added in `core/src/adversarial/`:
- m3_recipient.rs: removed `witness_a17_method_blind`, `get_bodiless_reading`, `s_get_sp`; added
  `closed_a17_get_body_rejected`, `closed_bodiless_methods_no_body`.
- m3_transform.rs: removed `witness_hop_lookalikes_kept`; added `closed_hop_lookalikes_rejected`;
  `lemma_a17_forwarded_once` unchanged in statement (no extra premise needed: for a bodiless
  method an accepted Content-Length is 0), doc comment updated.
- m3_chain.rs: removed the local `strict_reading_unique`, `lenient_reading_unique`,
  `end_to_end` and the proof `thm_end_to_end` (moved to `crate::theorems_m3::lemma_end_to_end`
  / `prove_thm_end_to_end`; cross-reference `xref_thm_end_to_end`); `step_ensures` gained the
  progress clause; removed `witness_idle_step_admitted`, `witness_withhold_complete_request`;
  added `lemma_complete_prefix_mono`, `closed_idle_step_excluded`,
  `closed_withhold_complete_request`.


## Appendix: status after the client-compatibility amendment (D-103 .. D-106, 2026-11-20)

Written by the implementer/prover after SPEC.lock was re-frozen. `scripts/check.sh`: CHECK
PASSED (1183 verified, 0 errors).

| Finding | Status | Machine-checked statement |
|---|---|---|
| M-1 (A17 downstream, method-dependent framing) | **re-opened by design for GET/DELETE with Content-Length content (D-104, user-approved)**; still closed for HEAD, for chunked GET/HEAD/DELETE and for case variants | The witness head of the former `closed_a17_get_body_rejected` (GET + Content-Length) is now ACCEPTED. `m3_recipient::a17_get_content_closes` states the new guarantee on a concrete GET ("Content-Length: 5"): accepted, forwarded with the same framing `ContentLength(5)`, `content_on_get_delete`, and `closes_after` for every response, i.e. the connection closes after the exchange. `bodiless_methods_after_d104` (general form, replaces `closed_bodiless_methods_no_body`): an accepted GET/HEAD/DELETE is the exact token, forwarded with the same framing, never chunked; HEAD has empty framing; GET/DELETE with non-empty framing are `content_on_get_delete` and close after every final response; plus `thm_get_delete_content_last` (no request is started after such a request, and its completed exchange `exchange_closes`). A body-ignoring back-end may still read the content as a request on that one connection (the D-104 weakening, M3 notes §6). |

Lemmas changed in `core/src/adversarial/`:
- m3_recipient.rs: removed `closed_a17_get_body_rejected`, `closed_bodiless_methods_no_body`
  (their statements became false by design); added `a17_get_content_closes` (with helpers
  `lemma_get5_framing`, `lemma_cl5_values`) and `bodiless_methods_after_d104`.
- m3_transform.rs: `lemma_a17_forwarded_once` unchanged in statement; doc comment updated
  (GET/DELETE may now carry n > 0).
- Nothing else in `core/src/adversarial/` changed; the generated sample files
  (`m1_samples.rs`, `m2_samples.rs`) were not regenerated: the sample octets and their M1/M2
  verdicts are unchanged by D-103 .. D-106 (only M3/M4 expectations moved).
