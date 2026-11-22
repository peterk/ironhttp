# M3 spec notes: proxy transformation and the no-smuggling theorem

> **Amended after the adversarial review** (docs/M3_ADVERSARIAL_REVIEW.md; decisions D-066 ..
> D-072). Changes: GET/HEAD/DELETE with content are rejected (D-066, `thm_bodiless_methods`);
> "_" look-alikes of every specially treated field name are rejected (D-067); the exec trait
> gains `idle()` (= `at_boundary`) and a progress clause (`waiting_is_justified`) (D-072);
> new statements `thm_boundary_output`, `thm_close_is_final` and the headline
> `thm_end_to_end` (moved from `adversarial::m3_chain`). Sections 1, 3.1, 3.5, 3.7, 4 and 5
> are updated; new section 3.8.

Files (all under `core/src/spec/`, reading order): `target.rs`, `transform.rs`, `stream.rs`,
`recipient.rs`, `proxy_contract.rs`, `theorems_m3.rs`; verified examples in `sanity_m3.rs`.
Decisions: SPEC_DECISIONS.md D-049 .. D-072 and the closure table.
Size: 868 non-blank, non-comment lines (excluding `sanity_m3.rs`; counted with grep).

Verification (amendment): the spec modules were verified in a spec-only copy of the crate
(`spec` + `parse::types`), because the exec and proof modules are adapted afterwards:
121 verified, 0 errors; `spec::sanity_m3` alone 42 verified. None of the M3 theorem statements
is proved here; that is the prover's job.

## 1. The idea in ten lines

1. `transform_request_head(head, cfg)` is `None` (reject) or the head the proxy forwards.
2. Accepted: exactly one valid Host; origin-form or `http://authority/...` agreeing with Host;
   a framing every recipient agrees on (M2); no CONNECT/TRACE/Expect; a clean Connection list;
   no content on GET/HEAD/DELETE (D-066); no "_" look-alike of a special field name (D-067).
3. Forwarded: same method; origin-form target; the received fields minus the hop-by-hop ones
   and minus everything Connection names, unchanged and in order; then ONE canonical framing
   line; then `via: 1.1 <pseudonym>`. Same content; no trailers.
4. A stream of requests is `wire_messages(s, bs, reqs)`: `s = bs[0] + bs[1] + ...`, each
   `bs[i]` an M2 `wire_request`. The `bs[i]` ARE the message boundaries.
5. The proxy writes `emits(outs, pieces)`: canonical head + canonical body of each forwarded
   request (`pieces` = any cutting of the content: one output chunk per piece).
6. T1: a stream has at most one `bs` and one `reqs`.
7. T2: the proxy's output is a valid stream whose messages are exactly `emits(..)`.
8. T3: any strict reading of the output, under any limits, has boundaries `emits(..)` and
   requests `outs` (the transforms, with the client's body octets).
9. T4: same for a deliberately liberal recipient model (`recipient.rs`).
10. T5: the running proxy has always written a prefix of that output (`proxy_inv`), and nothing
    after Rejected / Closed (`RequestProxy::step`).
11. Headline `thm_end_to_end`: for every state of the running proxy, T3 and T4 hold for the
    complete part of what it wrote; the rest is at most one partial message, which the shell
    must not follow with other octets (`idle()`, TCB.md S-1).

## 2. RFC rule to spec item

| RFC text | Spec item |
|---|---|
| RFC 3986 §2.3 unreserved, §2.2 sub-delims | `target.rs::is_unreserved`, `is_sub_delim` |
| RFC 3986 §3.3 pchar, §3.4 query, §2.1 pct-encoded | `is_path_query_octet`, `pct_encoded_at`, `is_path_query` |
| RFC 9112 §3.2.1 origin-form; RFC 9110 §4.1 absolute-path | `is_origin_form` |
| RFC 9110 §4.2.1 http-URI; RFC 9112 §3.2.2 absolute-form | `http_prefix`, `is_absolute_form` |
| RFC 3986 §3.2 authority termination | `authority_len`, `after_scheme`, `abs_authority`, `abs_path_query` |
| RFC 3986 §3.2, RFC 9110 §7.2 Host (subset, D-050) | `is_authority` |
| RFC 9112 §3.2.1 "MUST send "/"", RFC 9110 §7.7 | `origin_target` |
| RFC 9110 §5.6.1 lists, §5.6.3 OWS | `transform.rs::comma_pos`, `list_items`, `trim_ows`, `list_elements` |
| RFC 9110 §7.6.1 Connection | `elements_of`, `conn_options`, `nominated`, `connection_ok`, `refused_option` |
| RFC 9112 §9.6 close | `has_close`, `stream.rs::close_only_last` |
| RFC 9110 §7.6.1, §10.1.4, §7.8, §11.7, §6.6.2 hop-by-hop | `is_hop_by_hop_name`, `dropped_field`, `kept_fields` |
| RFC 9112 §7.1.3, §6.1, §6.2 framing rewrite | `decimal_digits`, `framing_fields` |
| RFC 9110 §7.6.3 Via | `ProxyConfigView`, `proxy_config_wf`, `via_field` |
| RFC 9112 §3.2 Host MUST 400; RFC 9110 §9.3.6, §9.3.8, §10.1.1, §7.6.2 | `request_acceptable` (one conjunct per decision) |
| RFC 9110 §9.3.1, §9.3.2, §9.3.5 content on GET/HEAD/DELETE | `is_bodiless_method`, `framing_is_empty` (D-066) |
| RFC 9110 §5.1 names; D-039 folding | `is_special_name`, `has_special_lookalike` (D-067) |
| RFC 9112 §7.1.2, RFC 9110 §6.5.1 trailers MAY discard | `proxy_request` (trailers empty) |
| RFC 9112 §9.3 persistence / pipelining | `stream.rs::wire_messages`, `wire_requests` |
| (proxy output) | `proxy_maps`, `pieces_fit`, `emit_request`, `emits`, `out_limits_ok` |
| RFC 9112 §2.2, §6.3, §7.1, §7.1.1 recipient latitude | `recipient.rs` (all items) |
| exec contract | `proxy_contract.rs` |

## 3. Points that need a careful read

### 3.1 `request_acceptable` (transform.rs)
One conjunct per decision, each commented with its D-number. Two things to check:
- The absolute-form conjunct also requires the authority to equal `hosts[0]` up to case; it
  relies on `hosts.len() == 1` from the conjunct above (if there is no Host, `hosts[0]` is
  meaningless but the request is rejected anyway).
- `valid_request_head(head)` is included so that the transformation never needs a premise;
  for a parsed head it is always true (M1 `thm_wire_implies_valid`).
- Amendment: `is_bodiless_method(head.method) ==> framing_is_empty(request_framing(..))`
  (D-066; methods compared ignoring case, see the doc comment) and
  `!has_special_lookalike(head.fields)` (D-067). `has_special_lookalike` quantifies over a
  field index and a special name `s`; names without "-" (host, via, ...) cannot have a
  look-alike, they are listed only so that the list is the plain list of special names.

### 3.2 Lists (`list_items`, `trim_ows`)
`list_items` cuts at every comma (so `"a,,b"` gives `"a"`, `""`, `"b"`; `""` gives one empty
item). `trim_ows` strips SP/HTAB from both ends. An option is "empty or a token"; quoted
strings never occur in Connection (it is `#token`), so a `"` makes the request rejected.

### 3.3 What is forwarded, exactly
`kept_fields(head.fields, head.fields) + framing_fields(request_framing(head, bl)) + [via]`.
`dropped_field(f, all)` = hop-by-hop name, or Content-Length, or named by Connection. The Host
line, Max-Forwards (non-OPTIONS), the client's Via lines and every unknown field are kept.

### 3.4 Streams and boundaries (stream.rs)
`wire_messages(s, bs, reqs, hl, bl)` is not recursive: `s == concat(bs)` (M2 `concat`) and
each `bs[i]` is a `wire_request`. T1 says `bs` is unique; so the boundaries in T3 are the
`bs2[i]`, and T3 says `bs2 == emits(..)`.

### 3.5 The theorems (theorems_m3.rs)
- `thm_transform_valid`, `thm_transform_framing`, `thm_transform_clean`,
  `thm_decimal_digits_correct`: one request.
- `thm_head_then_body`: the M2 gap (head parser + decoder Done = `wire_request`).
- T1 `thm_stream_unique`, `thm_stream_prefix`.
- T2 `thm_output_wellformed` (under `out_limits_ok`).
- T3 `thm_no_smuggling_strict` (recipient limits `hl2`, `bl2` arbitrary).
- `thm_lenient_superset`, T4 `thm_no_smuggling_lenient`.
- T5 `thm_emitted_is_prefix` (+ the step contract).
- Amendment: `thm_bodiless_methods` (D-066); `thm_boundary_output` (at a boundary the output
  is exactly complete forwarded messages: what `idle()` means for the upstream connection);
  `thm_close_is_final` (review m-4: a run of complete requests ending with "close" that is a
  prefix of the consumed octets IS the consumed octets, and the output is exactly their
  forwarded spellings; follows from the close clauses of `proxy_inv` plus T1 and the fact that
  a complete request cannot be a prefix of a `partial_ok` tail); the headline
  `thm_end_to_end` with `end_to_end`, `strict_reading_unique`, `lenient_reading_unique`
  copied verbatim from `adversarial::m3_chain` (proved there by the reviewer).
T2..T4 have the premise `wire_messages(s, bs, reqs, cfg limits)`: the client requests must be
real parsed requests (otherwise a `Request` value could have a body that disagrees with its
framing). Non-vacuity: `sanity_m3::pos_stream_premises` shows all premises for a concrete
one-request stream.

### 3.6 The lenient recipient (recipient.rs)
The trick is `lenient_framing`: on "plain" field lines it is the RFC 9112 §6.3 decision
(with `_`-folding); on anything else it allows EVERY framing. That over-approximates every
recipient behaviour on shapes the proxy never emits, so T4 can be true while the model stays
small. `thm_lenient_superset` shows the model accepts every strict request with the same
content, so it is a genuine superset on valid input.

### 3.7 The exec contract (proxy_contract.rs)
- `HeadTransform::transform_head_exec`: writes exactly `serialize_request_head(transform(..))`
  or nothing.
- `RequestProxy`: ghost `consumed()`, `emitted()`, tied to `input` and `out` by `step`'s
  `ensures` (the implementer cannot choose them freely). `proxy_inv` is T5: complete
  requests fully forwarded, at most one in progress, the in-progress head consumed only when
  complete and accepted, Content-Length bodies forwarded octet for octet as consumed,
  chunked content handed out only when committed (M2 `data_is_committed`).
- `nothing_more_accepted`: Rejected only when no continuation of what was seen can produce
  another accepted request (so a proxy cannot reject good traffic and cannot keep going after
  doomed input: progress (iv) forces a decision once `wait_bound` octets are offered).
- Amendment (D-072): `idle()` returns exactly `at_boundary(consumed(), config())`.
  `step` ensures `waiting_is_justified(old consumed, input, cfg)` whenever it answers NeedInput
  having consumed nothing. See 3.8.

### 3.8 `at_boundary`, `idle()` and `waiting_is_justified` (proxy_contract.rs)
- `at_boundary(c, cfg)`: `c` is complete requests, all accepted. It is defined on the consumed
  octets only; with `proxy_inv`, T1 and head uniqueness it implies that nothing partial was
  written (`thm_boundary_output`). For the implementer: the machine's phase is Head exactly at
  boundaries. Proving `idle() == false` in a body phase needs: if `concat(bs) + hb + bb` were
  complete requests, then (T1 prefix) `bs` is a prefix of them, the next one starts with the
  same head `hb` (heads are prefix-unique), and its body would be a complete body that is a
  prefix of `bb`, which `body_in_progress` excludes. I believe this is provable; it is the
  exact form the review asked for, so I kept it exact.
- `waiting_is_justified(pre, input, cfg)`: one of (1) `input` empty; (2) `at_boundary(pre)` and
  `!has_accepted_prefix(input)` (the head parser's Incomplete); (3) `pre` = complete requests,
  then an accepted head with Chunked framing, then body octets `bb`, and
  `!has_complete_body_prefix(Chunked, bl, bb + input)` (the decoder's "consumed nothing"
  NeedMore case, which M2 `decode_step_contract` already guarantees). Inside a Content-Length
  body only (1) can hold, so available body octets must be consumed. Satisfiability by the
  current machine: head phase Incomplete -> (2); Length phase consumes 0 only when `input` is
  empty -> (1); Chunked phase NeedMore with 0 consumed -> (3) directly from the decoder
  contract. The clause is about the history BEFORE the step (`old(self).consumed()`).
- What it excludes: the review's `witness_idle_step_admitted` (any open state, any short
  input) and `witness_withhold_complete_request` (a fresh proxy sitting on a complete GET).
  What it does not demand: consuming a complete chunked body in one step, or a whole
  Content-Length body in one step (any progress of at least one octet is enough).

## 4. Verified examples (`sanity_m3.rs`, 34 items, all verified)

Positive: P1 `pos_get_host` (GET + Host -> + Via), P2 `pos_post_content_length` (CL replaced
by canonical line), P3 `pos_post_chunked`, P4 `pos_absolute_form` (http://a/x + Host a ->
GET /x), P5 `pos_connection_nominates` (`Connection: close, X-Foo` removes Connection and
X-Foo, keeps X-Bar, sets close), P6 `pos_a17_get_with_body` (A17: GET with CL 18 whose body is
"GET / HTTP/1.1\r\n\r\n": one forwarded request with `content-length: 18`, output = canonical
head + the 18 octets), P7 `pos_proxy_inv_start` (T5 invariant holds initially), P8
`pos_lenient_lines`, P9 `pos_stream_premises` (T2..T4 premises for a real stream).
Amendment: P6 is now `pos_a17_post_with_body` (the same A17 example with POST: one forwarded
message); P10 `pos_get_content_length_zero` (GET with "Content-Length: 0" accepted).
Negative (all `transform_request_head(..) == None`): `neg_no_host`, `neg_two_hosts`,
`neg_bad_host_value` (`a@b`, `a:`, empty), `neg_a16_host_mismatch` (A16; also https, userinfo,
fragment), `neg_connection_te`, `neg_connection_cl`, `neg_connection_host`,
`neg_connection_te_lookalike`, `neg_connect`, `neg_asterisk`, `neg_expect`, `neg_trace`,
`neg_invalid_framing`; amendment: N14 `neg_get_with_body` (GET + "Content-Length: 18" -- the old
P6 --, "get" + the same, GET + "Transfer-Encoding: chunked"), N15 `neg_special_lookalikes`
("Proxy_Authorization", "Keep_Alive", "Proxy_Connection" on GET, "Max_Forwards: 0" on
OPTIONS). Helpers: `no_underscore`, `lemma_folded_plain`, `lemma_special_plain`,
`lemma_no_special_lookalike`, `lemma_plain_names`, `lemma_lookalike_refused`.
42 verified items in all.

## 5. UNSURE

**U-0 (amendment). Method-dependent recipients.** D-066 removes the case the review witnessed
(content on GET/HEAD/DELETE). A back-end that frames OTHER methods as bodiless (e.g. OPTIONS,
or an unknown method) is still outside both models (TCB.md S-6). Rejecting content on every
method except POST/PUT/PATCH would be stricter; I did not do it (it breaks legitimate APIs).

**U-1. What T3 and T4 claim about real recipients, and what not.** T3 is about a recipient
that implements exactly the M1/M2 grammar (any limits). T4 is about the lenient model of
`recipient.rs`. Neither says anything about a recipient outside both models. "Immune to
smuggling against any spec-compliant recipient" holds to the extent that every RFC-compliant
recipient's framing behaviour on the proxy's output is captured by the lenient model; I
believe it is for the sections in scope, but that is an argument, not a proof.

**U-2. HTTP/1.0 upstreams are not covered** (D-063). An upstream that does not understand
`transfer-encoding: chunked` would read a chunked request as bodiless. Deployment assumption.

**U-3. Latitude NOT modelled by the lenient recipient:**
- request-line whitespace latitude (RFC 9112 §3: SP/HTAB/VT/FF/bare CR as separators): the
  request-line is not interpreted at all, which covers framing, but a recipient that treats
  a bare CR in the request-line as a line END is not modelled (the proxy never emits bare CR
  in a head, so this could only matter for bodies, which are read by length);
- bare CR as a line terminator anywhere (not RFC-sanctioned);
- a recipient that does not check the CRLF after chunk-data, or skips a fixed two octets;
- chunk-size parsing that is not "maximal run of hex digits" (e.g. stopping at a size limit
  and reading on, signed or overflowing sizes; the proxy's sizes are canonical and at most 16
  digits);
- name foldings other than ASCII case and `_`/`-` (e.g. trailing whitespace in names,
  Unicode case folding, NUL truncation): the proxy never emits such names, but the model
  would not catch a recipient that folds a kept field name into a framing name by another
  rule;
- HTTP/1.0 semantics (keep-alive, no chunked), HTTP/0.9;
- a recipient that merges trailers into headers (the proxy sends none);
- recipients with different behaviour on a pipelined second request (e.g. discarding it):
  not a framing difference, but not modelled.

**U-4. The lenient model is a superset on valid input but its "any framing" branches make it
non-deterministic by design.** If the user prefers a deterministic second grammar, T4 would
need restating.

**U-5. Withholding inside a chunked body** (partly addressed: the new progress clause forbids
answering NeedInput with nothing consumed while a complete chunked body is available; it still
does not forbid consuming chunked octets while handing out less content than decodable). `proxy_inv` forces Content-Length bodies to be
forwarded as consumed, but for chunked bodies it only requires the written content to be
committed, not maximal (as in M2, review m-1). A proxy that copies decoded data into its own
storage and forwards it later is not excluded by the contract; memory is bounded only if the
implementer's state holds O(1) client octets. The auditor should check the implementer's
state type.

**U-6. Amplification factor `8 + pseudonym`** is an over-approximation I computed by hand
(head growth <= 2n + 49 + p for an n >= 24-octet head; worst chunk re-encoding 6 output octets
per content octet when the decoder hands out one octet at a time). If it turns out too tight
for a sensible implementation, it can be loosened without affecting safety.

**U-7. Origin-form starting with "//"** (e.g. `GET //evil.example/x`) is RFC-valid and
accepted. Some back-ends treat it as a network-path reference. Not a framing issue; could
be added to D-049 as a further strictness.

**U-8. Host forwarding** (D-051): we keep the received Host line instead of generating one
from the absolute-form target; they agree up to ASCII case. RFC 9112 §3.2.2 literally asks to
ignore and replace Host; we reject on disagreement instead.

**U-9. `thm_transform_framing` for other limits** is stated for recipients whose
`max_content_length` is at least the proxy's; for smaller limits the forwarded head is
Invalid there (fail closed), which T3 also covers.

**U-10. `nothing_more_accepted` and "close"**: the definition ignores `close_only_last`; a
continuation after a "close" request could still be "accepted" in that sense. This is fine
because after a "close" request the proxy is Closed, not Rejected.

**U-11. Status codes** (400 / 417 / 501) are still not specified (D-016, D-045, D-059).

**U-12 (amendment). `waiting_is_justified` case (3) is existential** over the decomposition of
`pre`. By T1 and head prefix-uniqueness the decomposition of a `proxy_inv` state is unique, so
this is not a loophole, but a reader must know that to see that case (3) cannot be claimed
in a Content-Length body.

**U-13 (amendment). `at_boundary` ignores `close_only_last`.** After a "close" request the
proxy is at a boundary and `idle()` is true; the shell closes anyway (RFC 9112 §9.6, S-3).
After a Rejected head (nothing of it consumed) `idle()` is also true: the upstream holds
only complete messages. Reusing that upstream connection for another client is then safe as
far as request framing goes (M4 response matching is a separate question).

**U-14 (amendment). `thm_end_to_end` is stated over `proxy_inv` states**, not over a
reachability predicate of `new`/`step`; the link "every reachable state satisfies
`proxy_inv`" is the `ensures` of `new` (empty history, `pos_proxy_inv_start`) and `step`.

## 6. Amendments 2026-11-20 (client compatibility)

User principle (2026-11-20): do not restrict the behaviour of common clients such as curl
unless it is clearly outside the RFC. Three of the four approved relaxations touch the M3
request side (the fourth, D-106, is response-side: see M4 notes §7). T1 .. T5,
`thm_request_boundary` and `thm_end_to_end` are unchanged and still stated exactly as before.

| Decision | Change | Where |
|---|---|---|
| D-103 (amends D-049) | `is_path_query_octet(b) = is_vchar(b) && b != 0x23`: every VCHAR except "#" in origin-form and in the path/query of absolute-form; "%" still only as pct-encoded. Newly accepted: `[ ] { } \| ^ `` ` `` " < > \`. Authority (D-050) and Host comparison (D-051) unchanged. Forwarded unchanged. | target.rs |
| D-104 (amends D-066) | `request_acceptable`: HEAD needs `framing_is_empty`; GET/DELETE need `!(framing is Chunked)` (was `framing_is_empty` for all three). New `content_on_get_delete(head, bl)`: method exactly GET or DELETE, framing ContentLength(n), n > 0. The M3 RequestProxy is unchanged: closing is decided at the connection level (M4 `closes_after`, `conn_inv` (g)); D-087 already guarantees that no further client request is consumed before the answer completes. | transform.rs |
| D-105 (supersedes D-059) | `expect_value_ok(fields)`: no Expect, or exactly one Expect line whose value is "100-continue" ignoring case; with Expect the framing must announce content. The Expect line is forwarded unchanged. | transform.rs |

Theorem statements changed:
- `thm_bodiless_methods` (WEAKER for GET/DELETE). Old: for GET/HEAD/DELETE (any case),
  `framing_is_empty` of the received and of the forwarded framing. New: the method is one of
  the exact tokens and is forwarded unchanged; for HEAD `framing_is_empty` of both; for all three
  the received and forwarded framing are equal and not Chunked. The guarantee lost: a back-end
  that ignores content on GET/DELETE no longer reads the forwarded message as T3/T4 do; it may
  read the content as a further request. The compensating M4 statement is
  `thm_get_delete_content_last` (no request is forwarded after it on that connection; the
  exchange closes).
- `thm_transform_clean`: the clause "no Expect in the forwarded head" becomes
  `expect_value_ok(h.fields) && (has_expect(h.fields) ==> !framing_is_empty(framing of h))`:
  at most one Expect line, "100-continue", and only on a request with content.

What the D-104 weakening means in practice (A17, review M-1). A body-ignoring back-end (not
RFC-compliant, RFC 9112 §6) that receives "GET /a" + "content-length: 30" + a body that spells
"GET /admin ..." may execute "/admin". Before D-104 the proxy never emitted that message. Now:
(1) the upstream connection carries no further request of the proxy (`conn_inv` (g),
`thm_get_delete_content_last`); (2) the connection belongs to one client (TCB.md S-1, S-16), so
nothing of another user is involved; (3) the back-end's answer to the hidden request is never
forwarded (it arrives after the close, or as upstream data with no request outstanding, P-4,
D-089). What remains is that the hidden request bypasses the proxy's own head checks (TRACE,
CONNECT, look-alikes, Host/target agreement): to such a back-end it is as if the client had
sent a request the proxy would have refused. Deployments with such back-ends that rely on the
proxy's filtering should not use D-104 (it is not configurable in the spec).

D-103 deployment note (U-7 extended). The new octets cannot affect framing (M1 cuts the target
only at SP; D-009), but a back-end that maps "\" to "/" or percent-decodes before routing may
see a different path than a path-based ACL in front of it. Path ACLs are not part of the
proxy's guarantee. "#" stays refused so no component cuts the target at a fragment.

Proxy obligation for 100-continue (RFC 9110 §10.1.1: "a proxy MUST either: send an immediate
response with a final status code ... or forward the request toward the origin server by
sending a corresponding request-line and header section"): met by the M3 progress clause; a
complete acceptable head in the input must be consumed in that step (`waiting_is_justified`
does not allow waiting on it), and consuming it writes the forwarded head (`partial_ok`). The
body is forwarded as it arrives.

New and changed sanity items (all verified, `--verify-module spec::sanity_m3`: 49 verified):
P12 `pos_post_expect_continue` (curl-style POST, Content-Length 5, Expect: 100-continue:
accepted, Expect forwarded at its position), N11 `neg_expect` (rewritten: "Expect: foo" refused;
"Expect: 100-continue" on a GET without content refused), P13 `pos_target_brackets`
("/?a[]=1&b={x}" accepted and forwarded unchanged; also `| ^ `` ` `` " < > \ %41`), N17
`neg_target_chars` ("#", bare "%", "%zz", obs-text, DEL, SP, HTAB still refused; "#" in the
absolute-form path too), P14 `pos_get_with_content` (GET with Content-Length 5 accepted,
`content_on_get_delete`; Content-Length 0 is not), N14 `neg_get_with_body` (rewritten: GET
chunked refused, "get" with content refused).

Note on D-067 and "Expect_": the look-alike folding maps "_" to "-" only, and "expect" has no
"-", so "Expect_" or "Exp_ect" are not look-alikes of anything; they are ordinary unknown
fields, forwarded (as before this amendment). Nothing changed here.
