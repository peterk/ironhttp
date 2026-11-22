# Differential-test triage log

Every disagreement between **ironhttp** (verified M1 head parser, `ironhttp_core::parse::head::parse_request_head`;
from M2 on also the whole-request pipeline, section "M2" at the end)
and a reference (httparse 1.10.1, hyper 1.12.0, nginx 1.26.3, the tester's policy model) is
classified here. Policy and class definitions: docs/TESTING.md, "Triage policy".

- `spec-decision` - ironhttp differs on purpose; the last column names the `D-<nnn>` entry of SPEC_DECISIONS.md.
- `bug` - ironhttp (or its spec, or the harness) is wrong.
- `reference-quirk` - the reference is lenient/lossy, or stricter about something outside M1 (framing headers: M2; Host and URI syntax: M3).

Rows are *groups* with counts, produced by `difftest --triage` (`difftest/src/triage.rs`
proposes class and group; a group it cannot explain is labelled `BUG?` / `MISSING-DECISION?`
and makes the runner exit 1). Reproduce a seed with `cargo run -p difftest -- --bulk 1 --seed N`.

## Run of 2026-11-13 (M1 parser as landed; limits max_head_len 65536, max_line_len 16384, max_fields 128)

| What | Inputs | Result |
|---|---|---|
| Corpus (`corpus/`, 237 samples) | 237 | every `SAMPLES.md` expectation met; 5 `reject-head` samples without CRLF CRLF are answered Incomplete (D-017), never accepted |
| Offline bulk, seeds 0..300000 | 300 000 | invariants I1-I4: 0 violations (also under tiny limits 96/40/3) |
| nginx bulk, seeds 0..30000 (`scripts/difftest.sh --bulk 30000`) | 30 000 | 0 unexplained disagreements |
| Fuzzing (`scripts/fuzz.sh 660`), I1-I5 under both limit sets | 5 938 481 executions in 661 s | no crash, no invariant violation |

**Bugs found in ironhttp: none.** No input was found on which ironhttp accepts a head that a
reference accepts with different contents (other than documented rewrites by hyper/nginx),
and none on which it differs from the policy model except by D-017.

### Findings that need the lead / user (not ironhttp-vs-reference disagreements)

| ID | Class | Finding |
|---|---|---|
| M-1 | MISSING DECISION | **The canonical spelling of an accepted head can exceed the limits the head was accepted under.** D-014 emits `name: value` with one SP; an accepted field line `name:value` (no OWS) of exactly `max_line_len` octets is serialized as `max_line_len + 1` octets, and a head of exactly `max_head_len` grows likewise (one octet per field without OWS; an empty value gains the SP too). The output is still a valid head (I4 holds with unlimited limits) but a second ironhttp with the same limits rejects it. Pinned by `ironhttp_canonical_spelling` in difftest/tests/offline.rs; 2 hits in 300k bulk inputs under the tiny limits. Neither D-014 nor D-015 says whether limits apply to the received octets only (current behaviour) or must also hold for the forwarded spelling. Relevant for M3 (what the back-end receives) and for chains of proxies. |
| M-2 | MISSING DECISION (minor) | **A field line without a colon** (`Foo CRLF`) is rejected by ironhttp and by the RFC grammar, but nginx silently drops such lines (`ignore_invalid_headers`). No D-entry mentions it (D-011 only covers the empty name; D-005/D-006 cover whitespace cases). The RFC leaves no latitude, so this is arguably not a decision; a one-line entry would close the gap with corpus sample A09/09. |
| N-1 | note (D-017) | ironhttp decides only when it sees CRLF CRLF or when the buffer reaches `max_head_len`. Input that every reference rejects at the first octet (e.g. a request terminated with bare LFs, `GET / HTTP/1.0`, binary junk) is answered **Incomplete** until 65 536 octets have arrived. This is exactly what D-017 permits and it is safe (never accepted), but the shell (M5) needs a header read timeout, and a peer that speaks bare-LF HTTP will see a hang instead of a 400. 37 214 of 300 237 inputs (12 %) were of this kind. |
| N-2 | note | `limits_wf` (max_line_len >= 12, max_line_len + 4 <= max_head_len) is a Verus precondition only; a plain build does not check it. The difftest adapter asserts it; the shell must too. |

### Grouped disagreements

Counts for model / httparse / hyper are over the corpus plus 300 000 bulk inputs (300 237);
counts for nginx over the corpus plus 30 000 bulk inputs (30 237).

- httparse: agrees with ironhttp on 249311 of 300237
- hyper: agrees with ironhttp on 218399 of 300237
- model: agrees with ironhttp on 263023 of 300237
- nginx: agrees with ironhttp on 17429 of 30237

| ID | Reference | Class | Count | Group (ironhttp vs reference: why) | Examples | D-nnn / citation |
|---|---|---|---|---|---|---|
| T-001 | httparse | spec-decision | 250 | neither accepts: ironhttp rejects, reference waits for more input or closes silently: D-001 empty line (CR/LF) before the request-line | seed 5091 [lf-for-crlf+truncate+leading-junk]; seed 5421 [obs-fold+truncate+leading-junk]; seed 8437 [obs-fold+truncate+leading-junk] | D-001 |
| T-002 | httparse | spec-decision | 2 | neither accepts: ironhttp rejects, reference waits for more input or closes silently: D-015 size limit exceeded | attacks/A15-oversized/08-no-terminator.http; attacks/A15-oversized/20-unterminated-at-limit.http | D-015 |
| T-003 | httparse | spec-decision | 31319 | neither accepts: reference rejects, ironhttp answers Incomplete (D-017) | attacks/A11-bare-lf-cr/07-all-cr.http; attacks/A11-bare-lf-cr/10-lfcr.http; attacks/A11-bare-lf-cr/11-crcrlf.http | D-017 |
| T-004 | httparse | spec-decision | 158 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-001 empty line (CR/LF) before the request-line | seed 448 [lf-for-crlf+leading-junk]; seed 961 [duplicate-line+lf-for-crlf+leading-junk]; seed 1266 [leading-junk+lf-for-crlf+insert-byte] | D-001, D-017 |
| T-005 | httparse | spec-decision | 3316 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; seed 93 [obs-text-byte+lf-for-crlf] | D-003, D-017 |
| T-006 | httparse | spec-decision | 39 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-007 version is not exactly HTTP/1.1 | seed 504 [version+duplicate-line+lf-for-crlf]; seed 13538 [version+lf-for-crlf]; seed 14162 [obs-text-byte+version+lf-for-crlf] | D-007, D-017 |
| T-007 | httparse | spec-decision | 1 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-009 octet >= 0x80 in the request-target | seed 23237 [obs-text-byte+lf-for-crlf+obs-text-byte] | D-009, D-017 |
| T-008 | httparse | spec-decision | 5345 | reference accepts, ironhttp rejects: D-001 empty line (CR/LF) before the request-line | attacks/A11-bare-lf-cr/12-leading-crlf.http; attacks/A11-bare-lf-cr/13-leading-lf.http; seed 103 [inject-obfuscated-line+leading-junk] | D-001 |
| T-009 | httparse | spec-decision | 9527 | reference accepts, ironhttp rejects: D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/02-lf-request-line.http; attacks/A11-bare-lf-cr/03-lf-field-hides-te.http; attacks/A11-bare-lf-cr/05-lf-final-then-request.http | D-003 |
| T-010 | httparse | spec-decision | 952 | reference accepts, ironhttp rejects: D-007 version is not exactly HTTP/1.1 | attacks/A02-te-cl/05-http10-te.http; seed 894 [version]; seed 916 [version+lf-for-crlf] | D-007 |
| T-011 | httparse | spec-decision | 4 | reference accepts, ironhttp rejects: D-009 octet >= 0x80 in the request-target | attacks/A12-nul-ctl/15-obs-text-in-target.http; seed 237380 [insert-byte+obs-text-byte]; seed 263083 [obs-text-byte+obs-text-byte] | D-009 |
| T-012 | httparse | spec-decision | 13 | reference accepts, ironhttp rejects: D-015 size limit exceeded | attacks/A15-oversized/01-long-target.http; attacks/A15-oversized/02-long-value.http; attacks/A15-oversized/03-long-name.http | D-015 |
| T-013 | hyper | reference-quirk | 103 | both accept, hyper reports a rewritten head: hyper collapses repeated identical Content-Length fields (M2 scope: A07) | attacks/A07-cl-duplicate/01-same.http; seed 24 [duplicate-line]; seed 6237 [duplicate-line] | docs/TESTING.md "hyper" |
| T-014 | hyper | reference-quirk | 10 | both accept, hyper reports a rewritten head: hyper drops the #fragment of the target (http::Uri) | valid/16-target-all-vchar.http; seed 6574 [duplicate-line]; seed 126329 [valid] | docs/TESTING.md "hyper" |
| T-015 | hyper | reference-quirk | 15 | both accept, hyper reports a rewritten head: hyper re-serialises an absolute-form target without path with an added `/` (http::Uri) | seed 5247 [delete-byte]; seed 27474 [delete-byte]; seed 60830 [delete-byte+insert-byte] | docs/TESTING.md "hyper" |
| T-016 | hyper | reference-quirk | 216 | both accept, hyper reports a rewritten head: hyper removes Content-Length when Transfer-Encoding is present (M2 scope: A01/A02) | attacks/A01-cl-te/01-classic.http; attacks/A01-cl-te/02-te-first.http; attacks/A01-cl-te/03-full-request.http | docs/TESTING.md "hyper" |
| T-017 | hyper | reference-quirk | 11562 | ironhttp accepts, reference rejects: invalid URI | seed 36 [valid]; seed 64 [valid]; seed 92 [valid] | docs/TESTING.md "hyper" |
| T-018 | hyper | reference-quirk | 16632 | ironhttp accepts, reference rejects: invalid content-length parsed | attacks/A07-cl-duplicate/02-differ-short-first.http; attacks/A07-cl-duplicate/03-differ-long-first.http; attacks/A07-cl-duplicate/04-differ-5-6.http | docs/TESTING.md "hyper" |
| T-019 | hyper | reference-quirk | 9489 | ironhttp accepts, reference rejects: invalid transfer-encoding parsed | attacks/A03-te-case/06-xchunked.http; attacks/A03-te-case/07-chunkedx.http; attacks/A03-te-case/08-chunk.http | docs/TESTING.md "hyper" |
| T-020 | hyper | reference-quirk | 1 | ironhttp accepts, reference rejects: message head is too large | attacks/A15-oversized/14-fields-at-limit.http | docs/TESTING.md "hyper" |
| T-021 | hyper | spec-decision | 250 | neither accepts: ironhttp rejects, reference waits for more input or closes silently: D-001 empty line (CR/LF) before the request-line | seed 5091 [lf-for-crlf+truncate+leading-junk]; seed 5421 [obs-fold+truncate+leading-junk]; seed 8437 [obs-fold+truncate+leading-junk] | D-001 |
| T-022 | hyper | spec-decision | 2 | neither accepts: ironhttp rejects, reference waits for more input or closes silently: D-015 size limit exceeded | attacks/A15-oversized/08-no-terminator.http; attacks/A15-oversized/20-unterminated-at-limit.http | D-015 |
| T-023 | hyper | spec-decision | 32545 | neither accepts: reference rejects, ironhttp answers Incomplete (D-017) | attacks/A11-bare-lf-cr/07-all-cr.http; attacks/A11-bare-lf-cr/10-lfcr.http; attacks/A11-bare-lf-cr/11-crcrlf.http | D-017 |
| T-024 | hyper | spec-decision | 102 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-001 empty line (CR/LF) before the request-line | seed 961 [duplicate-line+lf-for-crlf+leading-junk]; seed 1266 [leading-junk+lf-for-crlf+insert-byte]; seed 2486 [lf-for-crlf+lf-for-crlf+leading-junk] | D-001, D-017 |
| T-025 | hyper | spec-decision | 2163 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; seed 121 [obs-fold+lf-for-crlf] | D-003, D-017 |
| T-026 | hyper | spec-decision | 23 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-007 version is not exactly HTTP/1.1 | seed 38992 [version+lf-for-crlf+lf-for-crlf]; seed 47637 [version+lf-for-crlf+lf-for-crlf]; seed 59062 [obs-text-byte+version+lf-for-crlf] | D-007, D-017 |
| T-027 | hyper | spec-decision | 2974 | reference accepts, ironhttp rejects: D-001 empty line (CR/LF) before the request-line | attacks/A11-bare-lf-cr/12-leading-crlf.http; attacks/A11-bare-lf-cr/13-leading-lf.http; seed 103 [inject-obfuscated-line+leading-junk] | D-001 |
| T-028 | hyper | spec-decision | 5230 | reference accepts, ironhttp rejects: D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/02-lf-request-line.http; attacks/A11-bare-lf-cr/03-lf-field-hides-te.http; attacks/A11-bare-lf-cr/05-lf-final-then-request.http | D-003 |
| T-029 | hyper | spec-decision | 510 | reference accepts, ironhttp rejects: D-007 version is not exactly HTTP/1.1 | seed 894 [version]; seed 1033 [version]; seed 1302 [version] | D-007 |
| T-030 | hyper | spec-decision | 3 | reference accepts, ironhttp rejects: D-009 octet >= 0x80 in the request-target | attacks/A12-nul-ctl/15-obs-text-in-target.http; seed 237380 [insert-byte+obs-text-byte]; seed 285226 [obs-text-byte+obs-text-byte] | D-009 |
| T-031 | hyper | spec-decision | 8 | reference accepts, ironhttp rejects: D-015 size limit exceeded | attacks/A15-oversized/02-long-value.http; attacks/A15-oversized/04-long-method.http; attacks/A15-oversized/07-long-ows.http | D-015 |
| T-032 | model | spec-decision | 37214 | D-017 ironhttp answers Incomplete (no CRLF CRLF yet, below max_head_len) where the model rejects at the first bad octet | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; attacks/A11-bare-lf-cr/07-all-cr.http | D-017 |
| T-033 | nginx | reference-quirk | 39 | both accept, nginx reports only path+query of an absolute-form target ($request_uri) | attacks/A16-absolute-form-host/01-mismatch.http; attacks/A16-absolute-form-host/02-mismatch-port.http; attacks/A16-absolute-form-host/05-case-differs.http | docs/TESTING.md "nginx" |
| T-034 | nginx | reference-quirk | 2 | ironhttp accepts, reference rejects: nginx 400: CONNECT / TRACE not allowed | attacks/A16-absolute-form-host/13-connect-mismatch.http; valid/18-connect-authority.http | docs/TESTING.md "nginx" |
| T-035 | nginx | reference-quirk | 32 | ironhttp accepts, reference rejects: nginx 400: Content-Length together with Transfer-Encoding (M2 scope) | attacks/A01-cl-te/01-classic.http; attacks/A01-cl-te/02-te-first.http; attacks/A01-cl-te/03-full-request.http | docs/TESTING.md "nginx" |
| T-036 | nginx | reference-quirk | 44 | ironhttp accepts, reference rejects: nginx 400: Transfer-Encoding is not exactly `chunked` (M2 scope) | attacks/A05-te-duplicate/03-chunked-chunked.http; attacks/A05-te-duplicate/04-chunked-empty.http; attacks/A05-te-duplicate/05-gzip-chunked.http | docs/TESTING.md "nginx" |
| T-037 | nginx | reference-quirk | 129 | ironhttp accepts, reference rejects: nginx 400: duplicate Host field (M3 scope) | attacks/A16-absolute-form-host/06-duplicate-host.http; attacks/A16-absolute-form-host/07-duplicate-host-same.http; seed 352 [duplicate-line] | docs/TESTING.md "nginx" |
| T-038 | nginx | reference-quirk | 114 | ironhttp accepts, reference rejects: nginx 400: invalid Host value (M3 scope) | attacks/A16-absolute-form-host/08-host-list.http; attacks/A16-absolute-form-host/10-empty-host.http; attacks/A16-absolute-form-host/11-host-with-path.http | docs/TESTING.md "hyper" |
| T-039 | nginx | reference-quirk | 120 | ironhttp accepts, reference rejects: nginx 400: invalid or duplicate Content-Length (M2 scope) | attacks/A07-cl-duplicate/01-same.http; attacks/A07-cl-duplicate/02-differ-short-first.http; attacks/A07-cl-duplicate/03-differ-long-first.http | docs/TESTING.md "hyper" |
| T-040 | nginx | reference-quirk | 1131 | ironhttp accepts, reference rejects: nginx 400: method is not [A-Z_]+ (nginx accepts only upper-case letters and underscore) | valid/15-token-chars.http; valid/20-lowercase-method.http; seed 6 [valid] | docs/TESTING.md "nginx" |
| T-041 | nginx | reference-quirk | 2385 | ironhttp accepts, reference rejects: nginx 400: nginx validates/normalises the URI (bad %-escape, `..` above root, absolute-form authority syntax) | attacks/A16-absolute-form-host/03-userinfo.http; attacks/A16-absolute-form-host/04-no-host.http; seed 3 [valid] | docs/TESTING.md "nginx" |
| T-042 | nginx | reference-quirk | 1363 | ironhttp accepts, reference rejects: nginx 400: no Host field (M3 scope) | attacks/A15-oversized/14-fields-at-limit.http; attacks/A16-absolute-form-host/09-missing-host.http; seed 15 [valid] | docs/TESTING.md "nginx" |
| T-043 | nginx | reference-quirk | 85 | ironhttp accepts, reference rejects: nginx 400: other | attacks/A08-cl-malformed/07-extra-ows.http; attacks/A08-cl-malformed/13-u64-plus-1.http; attacks/A08-cl-malformed/14-u64-wrap-5.http | docs/TESTING.md "nginx" |
| T-044 | nginx | reference-quirk | 2750 | ironhttp accepts, reference rejects: nginx 400: request-target is not origin-form or http(s) absolute-form (asterisk/authority-form, other schemes, arbitrary VCHAR runs: D-009 is deliberately loose) | attacks/A17-body-on-bodiless/04-options-cl.http; valid/17-options-asterisk.http; seed 0 [valid] | docs/TESTING.md "nginx" |
| T-045 | nginx | reference-quirk | 1 | ironhttp accepts, reference rejects: nginx 405: CONNECT / TRACE not allowed | attacks/A17-body-on-bodiless/06-trace-cl.http | docs/TESTING.md "nginx" |
| T-046 | nginx | reference-quirk | 1 | ironhttp accepts, reference rejects: nginx 413: other | attacks/A08-cl-malformed/15-u32-wrap-5.http | docs/TESTING.md "nginx" |
| T-047 | nginx | reference-quirk | 1 | ironhttp accepts, reference rejects: nginx 414: other | attacks/A15-oversized/09-request-line-at-limit.http | docs/TESTING.md "nginx" |
| T-048 | nginx | reference-quirk | 6 | ironhttp accepts, reference rejects: nginx 501: Content-Length together with Transfer-Encoding (M2 scope) | attacks/A04-te-whitespace/08-tab-value.http; attacks/A04-te-whitespace/09-trailing-tab.http; attacks/A04-te-whitespace/11-inner-space.http | docs/TESTING.md "nginx" |
| T-049 | nginx | reference-quirk | 24 | ironhttp accepts, reference rejects: nginx 501: Transfer-Encoding is not exactly `chunked` (M2 scope) | attacks/A03-te-case/06-xchunked.http; attacks/A03-te-case/07-chunkedx.http; attacks/A03-te-case/08-chunk.http | docs/TESTING.md "nginx" |
| T-050 | nginx | reference-quirk | 12 | ironhttp accepts, reference rejects: nginx 501: nginx validates/normalises the URI (bad %-escape, `..` above root, absolute-form authority syntax) | seed 1917 [valid]; seed 6766 [valid]; seed 7525 [inject-obfuscated-line] | docs/TESTING.md "nginx" |
| T-051 | nginx | reference-quirk | 1 | ironhttp accepts, reference rejects: nginx 501: other | valid/08-post-chunked-ows.http | docs/TESTING.md "nginx" |
| T-052 | nginx | reference-quirk | 658 | neither accepts: reference rejects a still-valid head prefix at end of input: nginx 400 | seed 11 [truncate+duplicate-line]; seed 14 [truncate+version+truncate]; seed 22 [truncate] | docs/TESTING.md "nginx" |
| T-053 | nginx | spec-decision | 14 | neither accepts: ironhttp rejects, reference waits for more input or closes silently: D-001 empty line (CR/LF) before the request-line | seed 8437 [obs-fold+truncate+leading-junk]; seed 12593 [duplicate-line+cr-for-crlf+leading-junk]; seed 14160 [truncate+leading-junk] | D-001 |
| T-054 | nginx | spec-decision | 3444 | neither accepts: reference rejects, ironhttp answers Incomplete (D-017) | attacks/A11-bare-lf-cr/07-all-cr.http; attacks/A11-bare-lf-cr/10-lfcr.http; attacks/A11-bare-lf-cr/11-crcrlf.http | D-017 |
| T-055 | nginx | spec-decision | 1 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-001 empty line (CR/LF) before the request-line | seed 9084 [leading-junk+request-line-space+truncate] | D-001, D-017 |
| T-056 | nginx | spec-decision | 1 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | seed 29654 [delete-byte+request-line-space+cr-for-crlf] | D-002, D-017 |
| T-057 | nginx | spec-decision | 5 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; seed 1164 [lf-for-crlf] | D-003, D-017 |
| T-058 | nginx | spec-decision | 32 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-007 request-line without HTTP-version (HTTP/0.9 style) or line break inside the target | seed 314 [truncate+inject-obfuscated-line+request-line-space]; seed 375 [request-line-space+lf-for-crlf+cr-for-crlf]; seed 2528 [lf-for-crlf+request-line-space+lf-for-crlf] | D-007, D-017 |
| T-059 | nginx | spec-decision | 16 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-007 version is not exactly HTTP/1.1 | seed 6435 [truncate+version]; seed 6452 [version+cr-for-crlf+truncate]; seed 8406 [version+truncate+obs-fold] | D-007, D-017 |
| T-060 | nginx | spec-decision | 4 | reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): D-009 octet >= 0x80 in the request-target | seed 8653 [obs-fold+truncate+obs-text-byte]; seed 14408 [version+obs-text-byte+lf-for-crlf]; seed 20256 [truncate+insert-ctl+insert-byte] | D-009, D-017 |
| T-061 | nginx | spec-decision | 27 | reference accepts, ironhttp rejects: D-001 empty line (CR/LF) before the request-line | attacks/A11-bare-lf-cr/12-leading-crlf.http; attacks/A11-bare-lf-cr/13-leading-lf.http; seed 462 [leading-junk] | D-001 |
| T-062 | nginx | spec-decision | 10 | reference accepts, ironhttp rejects: D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | seed 1923 [insert-ctl+request-line-space+obs-fold]; seed 9249 [request-line-space+obs-text-byte+version]; seed 10058 [request-line-space+version] | D-002 |
| T-063 | nginx | spec-decision | 17 | reference accepts, ironhttp rejects: D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/02-lf-request-line.http; attacks/A11-bare-lf-cr/05-lf-final-then-request.http; seed 1271 [insert-byte+lf-for-crlf] | D-003 |
| T-064 | nginx | spec-decision | 2 | reference accepts, ironhttp rejects: D-004 bare CR | seed 11395 [insert-ctl]; seed 28394 [insert-ctl+duplicate-line+obs-text-byte] | D-004 |
| T-065 | nginx | spec-decision | 167 | reference accepts, ironhttp rejects: D-007 request-line without HTTP-version (HTTP/0.9 style) or line break inside the target | attacks/A11-bare-lf-cr/09-lf-in-target.http; seed 60 [request-line-space]; seed 85 [delete-byte] | D-007 |
| T-066 | nginx | spec-decision | 125 | reference accepts, ironhttp rejects: D-007 version is not exactly HTTP/1.1 | seed 233 [obs-text-byte+version+obs-fold]; seed 512 [insert-ctl+version]; seed 528 [inject-obfuscated-line+version] | D-007 |
| T-067 | nginx | spec-decision | 31 | reference accepts, ironhttp rejects: D-009 octet >= 0x80 in the request-target | attacks/A12-nul-ctl/15-obs-text-in-target.http; seed 646 [obs-text-byte]; seed 1891 [duplicate-line+insert-byte+request-line-space] | D-009 |
| T-068 | nginx | spec-decision | 6 | reference accepts, ironhttp rejects: D-010 control octet in a field value | attacks/A12-nul-ctl/08-del-in-value.http; attacks/A12-nul-ctl/09-soh-in-value.http; attacks/A12-nul-ctl/10-esc-in-value.http | D-010 |
| T-069 | nginx | spec-decision | 1 | reference accepts, ironhttp rejects: D-011 field line without colon | attacks/A09-space-before-colon/09-no-colon.http | D-011 (nearest; see M-2) |
| T-070 | nginx | spec-decision | 7 | reference accepts, ironhttp rejects: D-011 field name is not a token | attacks/A12-nul-ctl/14-obs-text-in-name.http; seed 3021 [inject-obfuscated-line+inject-obfuscated-line+insert-byte]; seed 4732 [insert-byte] | D-011 |

Totals by reference and class: httparse spec-decision: 50926; hyper reference-quirk: 38028; hyper spec-decision: 43810; model spec-decision: 37214; nginx reference-quirk: 8898; nginx spec-decision: 3910.

Reading guide:
- "reference accepts, ironhttp rejects / never accepts" rows are the leniencies of real parsers that ironhttp refuses on purpose: bare LF (D-003), leading empty lines (D-001), versions other than HTTP/1.1 (D-007), request-line whitespace (D-002), bare CR (D-004), raw octets >= 0x80 in the target (D-009), control octets in values (D-010), non-token names (D-011), size limits (D-015).
- "ironhttp accepts, reference rejects" rows are all outside M1: hyper and nginx validate Content-Length / Transfer-Encoding (M2), Host and URI syntax (M3) and methods while reading the head. M1 deliberately accepts these heads (D-008, D-009) - **M2/M3 must reject them**; the corpus classes A01-A08, A16, A17 are the regression samples.
- The nginx groups labelled `other` were inspected by hand (all 85 + 3 inputs listed with `DIFFTEST_EXAMPLES=100`). Causes: (1) **nginx does not treat HTAB as optional whitespace around `Host` and `Content-Length` values** - `Host:<TAB>localhost`, `Host: localhost<TAB>`, `Content-Length:<TAB>0`, `Content-Length: 0<TAB>` are all 400 ("client sent invalid host header" / "invalid Content-Length" in its error log; confirmed with direct probes), while SP is stripped; ironhttp strips both per D-013 / RFC 9110 5.6.3. This covers every generated input in the group and A08/07, and is the same mechanism as the 501 for `Transfer-Encoding: <TAB>chunked<TAB>` (valid/08). (2) Content-Length values that overflow nginx's off_t (A08/13, 14, 16, 17; 413 for A08/15). (3) Chunk-size errors in the body that nginx reads before answering (A11/17, 18; A13). (4) nginx's own 8 kB header buffers (A15/09, 11, 16, 18: 400/414). The other nginx reason labels are heuristics (`triage.rs::nginx_reason`), not nginx's own error messages.

Invariant statistics of the offline run (difftest::invariants):

    Stats { inputs: 300237, complete: 82864, reject: 165146, incomplete: 52227, d017_incomplete_where_model_rejects: 37214, prefixes: 1929232, canonical_over_limit: 0 }
    Stats { inputs: 300237, complete: 38712, reject: 219401, incomplete: 42124, d017_incomplete_where_model_rejects: 28881, prefixes: 1851641, canonical_over_limit: 2 }

## M2: whole requests (head + framing + body decoder), run of 2026-11-14

ironhttp here is the whole pipeline of `difftest::request` (verified head parser,
`RequestFraming::request_framing_exec`, body `Decoder`, driven as described in docs/TESTING.md
"M2: whole requests"), limits TEST_LIMITS + TEST_BODY_LIMITS (max_content_length 8192,
max_trailer_len 512, max_trailer_fields 8); invariants also under TINY_LIMITS +
TINY_BODY_LIMITS (16 / 24 / 2). References: hyper 1.12.0 (body length and trailers per
request), nginx 1.26.3 behind its own proxy front (body length it framed, requests served).

| What | Inputs | Result |
|---|---|---|
| Corpus (253 samples, 16 new for M2) | 253 | every `Expect (M2 request)` met; the model produces exactly the column; R1-R6 hold on every sample (both limit sets, incl. byte-by-byte fragmentation). Permitted waiting answers: A11/01, 04, 07, 10, 11 (D-017), A18/03 (D-040) |
| Offline bulk `--bulk-requests 250000 --seed 0` (+ corpus), hyper | 250 253 | R1-R6: **0 violations** (985 119 fragmented drives, 805 489 truncated/extended drives, 31 834 chunked re-serializations; tiny limits: 864 043 / 623 875 / 5 842). 576 + 147 permitted D-040 answers, 3 446 + 2 438 D-017. 0 `BUG?` / `MISSING-DECISION?` groups |
| Earlier offline bulk `--bulk-requests 250000 --seed 1000000` (generator before the Host change) | 250 000 | R1-R6: 0 violations, 0 `BUG?` |
| nginx + hyper bulk `scripts/difftest.sh -- --triage corpus/ --bulk-requests 30000 --seed 2000000` | 30 253 | 0 invariant failures, 0 unexplained disagreements; table below |
| Fuzzing `scripts/fuzz.sh 330 fuzz_request` (R1-R6, both limit sets) | 1 008 489 executions in 331 s (about 3 000/s) | **no crash, no invariant violation**; cov 1484, ft 6980, 1423 corpus units (4 883 new), peak RSS 520 MB, with `fuzz/request.dict` |

**Bugs found in ironhttp (M2): none.** No input on which ironhttp and the model differ outside
the two permitted waiting cases; no input on which ironhttp and a reference both accept the
first request with a different body length; no R2-R6 violation in about 530 000 generated
requests, the corpus and the fuzz run.

### Findings for the lead / user

| ID | Class | Finding |
|---|---|---|
| M2-1 | open (M-1) | The canonical chunked spelling (D-032: `name: value` with one SP) of an accepted trailer section can exceed `max_trailer_len` - 3 of 250 253 bulk inputs under the tiny limits (`canonical_over_limit`); D-032 states this explicitly, so it is decided for M2, but it is the same open question as M-1 for the forwarded spelling (M3). |
| M2-2 | note (D-040) | The decoder holds an unterminated trailer section back unconsumed (< max_trailer_len octets) and only decides at CRLF CRLF: a trailer section terminated by bare LFs (A18/03, `0 CRLF X-Trailer: v LF LF`) is answered *waiting* - hyper rejects it, nginx accepts it. Safe (never accepted), permitted by D-040, but like N-1 the client sees a hang instead of a 400; the shell needs a body read timeout. The 250k bulk run had 576 (test limits) + 147 (tiny limits) permitted D-040 answers of this kind. |
| M2-3 | note (D-037) | nginx answers **400** when the input ends inside a body (truncated CL or chunked body, 125 inputs, U-069); hyper reports a body error. ironhttp reports Incomplete, which by D-037 the caller must turn into "close the connection, never forward". Equivalent for the client; nothing to decide in M2, but M5 must pick the status (or none). |
| M2-4 | MISSING DECISION? (minor, M3) | No D-entry covers **what a later request in the same buffer may look like after an accepted one**: the request-count differences (U-003, U-070-U-072) are all M1 leniencies of the references applied to the *second* request (`nGET` / `1POST` methods that nginx refuses but D-008 allows; nginx ignoring an invalid `C;x=1ontent-Length` line; hyper skipping a leading LF after a body, D-001). They are explained by existing M1 decisions; recorded only because they are where a front-end and a back-end disagree on the *number* of requests even though they agree on the first. |

### Where a reference ACCEPTS and frames differently - the smuggling vectors the strict policy closes

Every corpus input on which hyper or nginx accepts the first request while ironhttp refuses
it in framing or body (the runner prints the full list, including the generated inputs).
"frames" = the body length the reference used; a second hop that reads the same bytes
another way (the other reference, a CL reader, a CGI gateway) gets a different request
boundary.

| Inputs | hyper | nginx | Different framing in the wild | ironhttp |
|---|---|---|---|---|
| CL + TE: A01/01-06, A02/01-03, A04/08-10, A05/02 | accepts, chunked wins, CL dropped: bodies of 0, 5, 8, 40, 92 octets | 400 / 501 | a CL reader frames by CL (classic CL.TE / TE.CL) | reject-framing, D-021 |
| TE lists, two TE lines: A05/03, 05; A06/02-04, 06-08 | accepts as chunked (last element `chunked`): 5 | 400 / 501 | a first-element / first-line reader sees identity or gzip | reject-framing, D-022 |
| Identical duplicate CL: A07/01 | collapses: 5 | 400 | - (consistent here; differing duplicates are refused by all) | reject-framing, D-024 |
| Look-alike names: A04/14, 15; A07/09, 10 | ignores the look-alike: frames by the real CL or as no body | drops the look-alike: same; **A07/10 is served as two requests** (CL 0 + the smuggled `GET /admin`) by both | a CGI/WSGI-style back-end maps `_` to `-` and sees chunked / a second Content-Length | reject-framing, D-039 |
| CL with leading zero: A08/05, 06 | decimal: 5, 10 | decimal: 5, 10 | an octal reader sees 8 for `010` | reject-framing, D-026 |
| Chunk-size `000...05`, `5 SP`, `5 ; ext`: A13/07, 11; A14/03 | accepts as 5 | accepts as 5 | digit-count-limited readers truncate `000...05`; `5 SP` is not HEXDIG | reject-body, D-030 |
| Chunk extensions: A14/01, 02, 04-07, 10, 11 | ignored; **A14/05 (quoted CRLF): served as two requests** | ignored; **A14/05: two requests** | a quote-aware reader keeps reading the extension past the CRLF | reject-body, D-028 |
| Bare LF in chunk framing: A11/14-16, A14/08, 09 | 400 (body error) | **accepts**: 5, and A14/09 (`2; LF`) frames **47** octets | hyper and nginx disagree with each other on the same bytes | reject-body, D-029 / D-028 |
| Malformed / oversized trailers: A18/01-06, 10, 11 | 400 | **accepts, skips the trailer lines**; A18/06: the following `GET /admin` is **swallowed as trailers** (one response) | a reader that stops at the bad trailer line, or rejects it, sees a different end of the body | reject-body, D-031 / D-033 |
| Over the body limits: A15/22, 24, 25, 27, 29 | accepts (8193 octets / longer trailers) | accepts | none: same framing, the limits are configuration | reject, D-027 / D-033 |

(Head-level rows - bare LF, leading empty lines, ... - are the M1 groups above; at request
level they appear as `ref accepts, ironhttp refuses in the head (M1, ...)`.)

Bulk counts of the same mechanism, generated inputs + corpus (30 253, both references):
hyper accepts what ironhttp refuses in framing/body in 3 811 inputs, nginx in 2 109 (rows
U-039..U-050, U-107..U-121 below).

### Grouped disagreements (M2)

Counts over the corpus plus 30 000 generated requests (seeds 2000000..2030000):

- hyper: agrees with ironhttp on 24 626 of 30 253 whole requests
- nginx: agrees with ironhttp on 20 546 of 30 253 whole requests

`spec-decision` rows cite the D-entry of the rule the model reports for the first refused
octet; rows marked "(M1 ...)" are head-level and covered by the M1 table above.
`reference-quirk` rows are explained in docs/TESTING.md under the reference's name; the
request-count rows (U-003, U-070..U-072) were inspected by hand (examples reproduced with
`scripts/difftest.sh -- --bulk-requests 1 --seed N`): every one is a later request in the
buffer that the reference judges by its M1 leniency or strictness (see M2-4).

| ID | Reference | Class | Count | Group (ironhttp vs reference: why) | Examples | D-nnn / citation |
|---|---|---|---|---|---|---|
| U-001 | hyper | reference-quirk | 3 | ironhttp accepts, hyper rejects: invalid URI | req-seed 2001651 [chunked+delete-byte]; req-seed 2012450 [nobody+delete-byte+chunk-size-trailing-ws]; req-seed 2022384 [chunked+insert-byte] | docs/TESTING.md "hyper" |
| U-002 | hyper | reference-quirk | 1 | ironhttp accepts, hyper rejects: message head is too large | attacks/A15-oversized/14-fields-at-limit.http | docs/TESTING.md "hyper" |
| U-003 | hyper | reference-quirk | 77 | same first request, different number of requests in the buffer (hyper 2 vs ironhttp 1): a later request is judged differently (see its own head/framing class) | req-seed 2000112 [length+chunk-ext]; req-seed 2000594 [length+cl-off-by-one+chunk-ext+body-lf-for-crlf]; req-seed 2000606 [nobody+body-byte] | docs/TESTING.md "hyper" |
| U-004 | hyper | spec-decision | 9 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-001 empty line (CR/LF) before the request-line | req-seed 2004083 [chunked+truncate+obs-text-byte+leading-junk]; req-seed 2005291 [nobody+leading-junk+cr-for-crlf]; req-seed 2006676 [length+leading-junk+lf-for-crlf+bad-cl-value] | D-001, D-017, D-040 |
| U-005 | hyper | spec-decision | 20 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | req-seed 2001187 [nobody+request-line-space+obs-fold+lf-for-crlf]; req-seed 2003369 [chunked+inject-obfuscated-line+version+truncate]; req-seed 2007134 [length+lf-for-crlf+lf-for-crlf+request-line-space] | D-002, D-017, D-040 |
| U-006 | hyper | spec-decision | 10 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-002 whitespace before the method | req-seed 2001239 [nobody+leading-junk+cr-for-crlf+add-cl]; req-seed 2002825 [nobody+cr-for-crlf+leading-junk+obs-fold]; req-seed 2003448 [length+leading-junk+chunk-ext+truncate] | D-002, D-017, D-040 |
| U-007 | hyper | spec-decision | 30 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/10-lfcr.http; req-seed 2002271 [length+lf-for-crlf+lookalike-name+add-te]; req-seed 2002272 [nobody+lf-for-crlf+obs-fold+add-cl] | D-003, D-017, D-040 |
| U-008 | hyper | spec-decision | 133 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-004 bare CR | attacks/A11-bare-lf-cr/07-all-cr.http; attacks/A11-bare-lf-cr/11-crcrlf.http; req-seed 2000064 [length+insert-ctl] | D-004, D-017, D-040 |
| U-009 | hyper | spec-decision | 20 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-005 whitespace between field name and colon | req-seed 2000410 [length+truncate+add-te+ws-before-colon]; req-seed 2006470 [length+truncate+ws-before-colon+add-te]; req-seed 2008618 [chunked+body-byte+truncate+inject-obfuscated-line] | D-005, D-017, D-040 |
| U-010 | hyper | spec-decision | 2 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-006 line starting with SP/HTAB (obs-fold) | req-seed 2003325 [length+obs-fold+cr-for-crlf+lookalike-name]; req-seed 2005684 [length+truncate-body+cr-for-crlf+inject-obfuscated-line] | D-006, D-017, D-040 |
| U-011 | hyper | spec-decision | 3 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-007 request-line without HTTP-version (HTTP/0.9 style) or line break inside the target | req-seed 2000464 [chunked+truncate+obs-text-byte+insert-byte]; req-seed 2003137 [chunked+truncate+delete-byte+insert-ctl]; req-seed 2026397 [nobody+request-line-space+truncate+obs-fold] | D-007, D-017, D-040 |
| U-012 | hyper | spec-decision | 40 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-007 version is not exactly HTTP/1.1 | req-seed 2001574 [nobody+obs-text-byte+request-line-space]; req-seed 2001750 [chunked+truncate+request-line-space+add-te]; req-seed 2002475 [chunked+truncate+obs-text-byte] | D-007, D-017, D-040 |
| U-013 | hyper | spec-decision | 21 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-008 method is not a token | req-seed 2000098 [chunked+lookalike-name+truncate+request-line-space]; req-seed 2001075 [nobody+truncate+insert-byte]; req-seed 2002074 [chunked+truncate+obs-text-byte+truncate] | D-008, D-017, D-040 |
| U-014 | hyper | spec-decision | 9 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-009 octet >= 0x80 in the request-target | req-seed 2003825 [nobody+obs-text-byte+truncate+add-cl]; req-seed 2010596 [chunked+truncate+insert-byte]; req-seed 2011426 [length+truncate+obs-text-byte] | D-009, D-017, D-040 |
| U-015 | hyper | spec-decision | 12 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in a field name | req-seed 2004344 [nobody+cr-for-crlf+insert-ctl+delete-byte]; req-seed 2007581 [nobody+add-te+insert-ctl]; req-seed 2008056 [chunked+truncate+add-cl+insert-ctl] | D-010, D-017, D-040 |
| U-016 | hyper | spec-decision | 2 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in a field value | req-seed 2026171 [nobody+lf-for-crlf+insert-ctl]; req-seed 2028563 [chunked+truncate+insert-ctl] | D-010, D-017, D-040 |
| U-017 | hyper | spec-decision | 12 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in the method | req-seed 2001992 [chunked+truncate+insert-ctl]; req-seed 2003347 [length+leading-junk+obs-text-byte]; req-seed 2004257 [nobody+truncate+insert-ctl] | D-010, D-017, D-040 |
| U-018 | hyper | spec-decision | 5 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in the request-target | req-seed 2004020 [chunked+truncate+insert-ctl]; req-seed 2008661 [nobody+truncate+insert-ctl]; req-seed 2011094 [length+insert-byte+truncate] | D-010, D-017, D-040 |
| U-019 | hyper | spec-decision | 1 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-011 empty field name | req-seed 2017509 [nobody+obs-fold+inject-obfuscated-line+inject-obfuscated-line] | D-011, D-017, D-040 |
| U-020 | hyper | spec-decision | 15 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-011 field line without colon | req-seed 2008763 [chunked+body-lf-for-crlf+obs-text-byte+insert-ctl]; req-seed 2011281 [chunked+truncate+obs-fold]; req-seed 2012023 [length+cr-for-crlf+obs-fold] | D-011, D-017, D-040 |
| U-021 | hyper | spec-decision | 16 | neither accepts: hyper rejects, ironhttp still waiting (D-017/D-040): D-011 field name is not a token | req-seed 2006534 [nobody+ws-before-colon+insert-byte+cr-for-crlf]; req-seed 2008772 [length+insert-byte]; req-seed 2008829 [chunked+truncate+duplicate-line+obs-text-byte] | D-011, D-017, D-040 |
| U-022 | hyper | spec-decision | 6 | neither accepts: ironhttp rejects in the body, hyper waits / closes silently: D-027 chunked content above max_content_length (incl. chunk-size overflow) | attacks/A13-chunk-size-overflow/04-2-pow-32-plus-5.http; attacks/A13-chunk-size-overflow/05-u64-max.http; attacks/A13-chunk-size-overflow/06-i64-min.http | D-027 |
| U-023 | hyper | spec-decision | 62 | neither accepts: ironhttp rejects in the body, hyper waits / closes silently: D-028 chunk extension | req-seed 2001012 [chunked+chunk-ext+drop-final-crlf]; req-seed 2001485 [chunked+chunk-ext+chunk-size-trailing-ws+truncate-body]; req-seed 2002847 [chunked+truncate-body+chunk-ext+body-byte] | D-028 |
| U-024 | hyper | spec-decision | 119 | neither accepts: ironhttp rejects in the body, hyper waits / closes silently: D-030 chunk-size is not canonical HEXDIG (leading zero, whitespace, sign, non-hex, empty) | req-seed 2000083 [chunked+truncate-body+chunk-size-trailing-ws+chunk-size-trailing-ws]; req-seed 2000444 [chunked+truncate-body+chunk-size-games+chunk-ext]; req-seed 2001369 [chunked+truncate-body+chunk-size-trailing-ws] | D-030 |
| U-025 | hyper | spec-decision | 67 | neither accepts: ironhttp rejects in the body, hyper waits / closes silently: D-031 malformed trailer field line (M1 field-line grammar) | req-seed 2000136 [chunked+drop-final-crlf+drop-final-crlf]; req-seed 2001534 [chunked+drop-final-crlf+trailer-line+body-byte]; req-seed 2002018 [chunked+drop-final-crlf] | D-031 |
| U-026 | hyper | spec-decision | 202 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-021 Content-Length together with Transfer-Encoding | req-seed 2000290 [chunked+add-cl+drop-final-crlf]; req-seed 2000341 [nobody+add-cl+add-te]; req-seed 2000344 [chunked+truncate-body+add-cl+bad-te-value] | D-021 |
| U-027 | hyper | spec-decision | 41 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-022 Transfer-Encoding value is not exactly `chunked` (lists, other codings, parameters, empty) | req-seed 2001159 [chunked+bad-te-value+truncate-body+chunk-ext]; req-seed 2001337 [chunked+truncate-body+bad-te-value]; req-seed 2001605 [nobody+add-te] | D-022 |
| U-028 | hyper | spec-decision | 176 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-022 more than one Transfer-Encoding field line | req-seed 2000000 [chunked+add-te+truncate-body]; req-seed 2000448 [chunked+add-te+drop-final-crlf]; req-seed 2000488 [chunked+add-te+chunk-size-games+body-byte] | D-022 |
| U-029 | hyper | spec-decision | 10 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-024 more than one Content-Length field line (even equal values) | req-seed 2001733 [nobody+add-cl+add-cl+chunk-size-trailing-ws]; req-seed 2002395 [length+add-cl+truncate-body]; req-seed 2003721 [length+body-byte+body-byte+duplicate-line] | D-024 |
| U-030 | hyper | spec-decision | 5 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-026 Content-Length with a leading zero | req-seed 2001307 [nobody+add-cl+delete-byte+bad-cl-value]; req-seed 2005234 [nobody+add-cl+bad-cl-value]; req-seed 2022340 [nobody+add-cl+bad-cl-value] | D-026 |
| U-031 | hyper | spec-decision | 3 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-027 Content-Length above max_content_length (incl. u64 overflow) | attacks/A08-cl-malformed/15-u32-wrap-5.http; attacks/A08-cl-malformed/16-i64-plus-1.http; req-seed 2004399 [length+bad-cl-value+delete-byte] | D-027 |
| U-032 | hyper | spec-decision | 58 | neither accepts: ironhttp rejects in the framing, hyper waits / closes silently: D-039 look-alike framing field name (`_` for `-`, e.g. Transfer_Encoding / Content_Length) | req-seed 2001061 [length+lookalike-name+add-te]; req-seed 2001484 [nobody+add-cl+add-te+lookalike-name]; req-seed 2002865 [length+chunk-size-trailing-ws+lookalike-name+add-cl] | D-039 |
| U-033 | hyper | spec-decision | 35 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), hyper waits / closes silently: D-001 empty line (CR/LF) before the request-line | req-seed 2000706 [chunked+truncate-body+leading-junk]; req-seed 2001302 [nobody+add-te+delete-byte+leading-junk]; req-seed 2002033 [chunked+truncate+leading-junk+body-byte] | D-001 (M1, see M1 section) |
| U-034 | hyper | spec-decision | 40 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), hyper waits / closes silently: D-003 bare LF as line terminator | req-seed 2000131 [nobody+lf-for-crlf+truncate-body+add-cl]; req-seed 2000779 [nobody+inject-obfuscated-line+add-cl]; req-seed 2001077 [length+truncate-body+duplicate-line+lf-for-crlf] | D-003 (M1, see M1 section) |
| U-035 | hyper | spec-decision | 1 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), hyper waits / closes silently: D-007 version is not exactly HTTP/1.1 | req-seed 2000993 [nobody+version+add-cl] | D-007 (M1, see M1 section) |
| U-036 | hyper | spec-decision | 2 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), hyper waits / closes silently: D-015 size limit exceeded | attacks/A15-oversized/08-no-terminator.http; attacks/A15-oversized/20-unterminated-at-limit.http | D-015 (M1, see M1 section) |
| U-037 | hyper | spec-decision | 61 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; req-seed 2001223 [nobody+body-byte+lf-for-crlf] | D-003, D-017, D-040 (M1, see M1 section) |
| U-038 | hyper | spec-decision | 1 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-007 version is not exactly HTTP/1.1 | req-seed 2009819 [nobody+delete-byte+version] | D-007, D-017, D-040 (M1, see M1 section) |
| U-039 | hyper | spec-decision | 2 | ref accepts, ironhttp refuses in the body: D-027 chunked content above max_content_length (incl. chunk-size overflow) | attacks/A15-oversized/24-body-chunked-over-limit.http; attacks/A15-oversized/25-body-chunk-size-over-limit.http | D-027 |
| U-040 | hyper | spec-decision | 183 | ref accepts, ironhttp refuses in the body: D-028 chunk extension | attacks/A14-chunk-ext/01-ext-value.http; attacks/A14-chunk-ext/02-ext-name-only.http; attacks/A14-chunk-ext/04-ext-quoted.http | D-028 |
| U-041 | hyper | spec-decision | 333 | ref accepts, ironhttp refuses in the body: D-030 chunk-size is not canonical HEXDIG (leading zero, whitespace, sign, non-hex, empty) | attacks/A13-chunk-size-overflow/07-leading-zeros.http; attacks/A13-chunk-size-overflow/11-trailing-space.http; attacks/A14-chunk-ext/03-ext-bws.http | D-030 |
| U-042 | hyper | spec-decision | 33 | ref accepts, ironhttp refuses in the body: D-031 malformed trailer field line (M1 field-line grammar) | req-seed 2000355 [chunked+trailer-line]; req-seed 2002596 [chunked+trailer-line+trailer-line]; req-seed 2002644 [chunked+trailer-line] | D-031 |
| U-043 | hyper | spec-decision | 2 | ref accepts, ironhttp refuses in the body: D-033 trailer section over max_trailer_len or max_trailer_fields | attacks/A15-oversized/27-trailers-over-limit.http; attacks/A15-oversized/29-trailer-fields-over-limit.http | D-033 |
| U-044 | hyper | spec-decision | 603 | ref accepts, ironhttp refuses in the framing: D-021 Content-Length together with Transfer-Encoding | attacks/A01-cl-te/01-classic.http; attacks/A01-cl-te/02-te-first.http; attacks/A01-cl-te/03-full-request.http | D-021 |
| U-045 | hyper | spec-decision | 98 | ref accepts, ironhttp refuses in the framing: D-022 Transfer-Encoding value is not exactly `chunked` (lists, other codings, parameters, empty) | attacks/A06-te-list/02-identity-chunked.http; attacks/A06-te-list/03-gzip-chunked.http; attacks/A06-te-list/04-chunked-chunked.http | D-022 |
| U-046 | hyper | spec-decision | 566 | ref accepts, ironhttp refuses in the framing: D-022 more than one Transfer-Encoding field line | attacks/A05-te-duplicate/03-chunked-chunked.http; attacks/A05-te-duplicate/05-gzip-chunked.http; req-seed 2000006 [chunked+add-te] | D-022 |
| U-047 | hyper | spec-decision | 37 | ref accepts, ironhttp refuses in the framing: D-024 more than one Content-Length field line (even equal values) | attacks/A07-cl-duplicate/01-same.http; req-seed 2000036 [length+duplicate-line+chunk-size-games]; req-seed 2000711 [length+add-cl+body-byte+body-byte] | D-024 |
| U-048 | hyper | spec-decision | 54 | ref accepts, ironhttp refuses in the framing: D-026 Content-Length with a leading zero | attacks/A08-cl-malformed/05-leading-zero.http; attacks/A08-cl-malformed/06-octal-010.http; req-seed 2000823 [nobody+inject-obfuscated-line+bad-cl-value+chunk-ext] | D-026 |
| U-049 | hyper | spec-decision | 1 | ref accepts, ironhttp refuses in the framing: D-027 Content-Length above max_content_length (incl. u64 overflow) | attacks/A15-oversized/22-body-cl-over-limit.http | D-027 |
| U-050 | hyper | spec-decision | 1899 | ref accepts, ironhttp refuses in the framing: D-039 look-alike framing field name (`_` for `-`, e.g. Transfer_Encoding / Content_Length) | attacks/A04-te-whitespace/14-underscore-name.http; attacks/A04-te-whitespace/15-te-lookalike-alone.http; attacks/A07-cl-duplicate/09-cl-lookalike-alone.http | D-039 |
| U-051 | hyper | spec-decision | 170 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-001 empty line (CR/LF) before the request-line | attacks/A11-bare-lf-cr/12-leading-crlf.http; attacks/A11-bare-lf-cr/13-leading-lf.http; req-seed 2000432 [chunked+leading-junk] | D-001 (M1, see M1 section) |
| U-052 | hyper | spec-decision | 287 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/02-lf-request-line.http; attacks/A11-bare-lf-cr/03-lf-field-hides-te.http; attacks/A11-bare-lf-cr/05-lf-final-then-request.http | D-003 (M1, see M1 section) |
| U-053 | hyper | spec-decision | 20 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-007 version is not exactly HTTP/1.1 | req-seed 2000227 [length+version+drop-framing-line+chunk-size-trailing-ws]; req-seed 2000774 [chunked+lookalike-name+version+trailer-line]; req-seed 2001925 [nobody+version+chunk-ext] | D-007 (M1, see M1 section) |
| U-054 | hyper | spec-decision | 1 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-009 octet >= 0x80 in the request-target | attacks/A12-nul-ctl/15-obs-text-in-target.http | D-009 (M1, see M1 section) |
| U-055 | hyper | spec-decision | 8 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-015 size limit exceeded | attacks/A15-oversized/02-long-value.http; attacks/A15-oversized/04-long-method.http; attacks/A15-oversized/07-long-ows.http | D-015 (M1, see M1 section) |
| U-056 | nginx | reference-quirk | 2 | ironhttp accepts, nginx 400: CONNECT / TRACE not allowed | attacks/A16-absolute-form-host/13-connect-mismatch.http; valid/18-connect-authority.http | docs/TESTING.md "nginx" |
| U-057 | nginx | reference-quirk | 2272 | ironhttp accepts, nginx 400: HTAB as OWS around a Host / Content-Length / Transfer-Encoding value (nginx-specific, see the M1 section) | attacks/A08-cl-malformed/07-extra-ows.http; req-seed 2000013 [length+body-lf-for-crlf]; req-seed 2000019 [valid-length] | docs/TESTING.md "nginx" |
| U-058 | nginx | reference-quirk | 60 | ironhttp accepts, nginx 400: duplicate Host field (M3 scope) | attacks/A16-absolute-form-host/06-duplicate-host.http; attacks/A16-absolute-form-host/07-duplicate-host-same.http; req-seed 2000518 [length+duplicate-line+body-byte+cl-off-by-one] | docs/TESTING.md "nginx" |
| U-059 | nginx | reference-quirk | 4 | ironhttp accepts, nginx 400: invalid Host value (M3 scope) | attacks/A16-absolute-form-host/08-host-list.http; attacks/A16-absolute-form-host/10-empty-host.http; attacks/A16-absolute-form-host/11-host-with-path.http | docs/TESTING.md "nginx" |
| U-060 | nginx | reference-quirk | 2 | ironhttp accepts, nginx 400: method is not [A-Z_]+ (nginx accepts only upper-case letters and underscore) | valid/15-token-chars.http; valid/20-lowercase-method.http | docs/TESTING.md "nginx" |
| U-061 | nginx | reference-quirk | 187 | ironhttp accepts, nginx 400: nginx validates/normalises the URI (bad %-escape, `..` above root, absolute-form authority syntax) | attacks/A16-absolute-form-host/03-userinfo.http; attacks/A16-absolute-form-host/04-no-host.http; req-seed 2000209 [nobody+body-byte] | docs/TESTING.md "nginx" |
| U-062 | nginx | reference-quirk | 619 | ironhttp accepts, nginx 400: no Host field (M3 scope) | attacks/A15-oversized/14-fields-at-limit.http; attacks/A16-absolute-form-host/09-missing-host.http; req-seed 2000005 [nobody+add-cl+chunk-size-games] | docs/TESTING.md "nginx" |
| U-063 | nginx | reference-quirk | 3 | ironhttp accepts, nginx 400: other | attacks/A15-oversized/11-field-line-at-limit.http; attacks/A15-oversized/16-head-at-limit.http; attacks/A15-oversized/18-head-at-limit-with-body.http | docs/TESTING.md "nginx" |
| U-064 | nginx | reference-quirk | 6 | ironhttp accepts, nginx 400: request-target is not origin-form or http(s) absolute-form (asterisk/authority-form, other schemes, arbitrary VCHAR runs: D-009 is deliberately loose) | attacks/A17-body-on-bodiless/04-options-cl.http; valid/17-options-asterisk.http; req-seed 2001651 [chunked+delete-byte] | docs/TESTING.md "nginx" |
| U-065 | nginx | reference-quirk | 1 | ironhttp accepts, nginx 405: CONNECT / TRACE not allowed | attacks/A17-body-on-bodiless/06-trace-cl.http | docs/TESTING.md "nginx" |
| U-066 | nginx | reference-quirk | 1 | ironhttp accepts, nginx 414: other | attacks/A15-oversized/09-request-line-at-limit.http | docs/TESTING.md "nginx" |
| U-067 | nginx | reference-quirk | 2156 | ironhttp accepts, nginx 501: HTAB as OWS around a Host / Content-Length / Transfer-Encoding value (nginx-specific, see the M1 section) | valid/08-post-chunked-ows.http; req-seed 2000014 [valid-chunked]; req-seed 2000016 [valid-chunked] | docs/TESTING.md "nginx" |
| U-068 | nginx | reference-quirk | 563 | neither accepts: nginx rejects (HTAB as OWS around a Host / Content-Length / Transfer-Encoding value), ironhttp still waiting for the body | req-seed 2000090 [length+truncate-body]; req-seed 2000092 [chunked+body-lf-for-crlf]; req-seed 2000120 [chunked+truncate-body] | docs/TESTING.md "nginx" |
| U-069 | nginx | reference-quirk | 125 | neither accepts: nginx rejects what ironhttp and the model still find valid (waiting for more): nginx: 400 | req-seed 2000250 [chunked+add-cl+drop-framing-line+truncate-body]; req-seed 2000485 [nobody+add-cl]; req-seed 2000945 [chunked+truncate+bad-te-value+add-te] | docs/TESTING.md "nginx" |
| U-070 | nginx | reference-quirk | 125 | same first request, different number of requests in the buffer (nginx 1 vs ironhttp 2): a later request is judged differently (see its own head/framing class) | req-seed 2000043 [length+cl-off-by-one]; req-seed 2000074 [length+cl-off-by-one]; req-seed 2000338 [nobody+chunk-size-games] | docs/TESTING.md "nginx" |
| U-071 | nginx | reference-quirk | 1 | same first request, different number of requests in the buffer (nginx 1 vs ironhttp 3): a later request is judged differently (see its own head/framing class) | req-seed 2025866 [length+drop-framing-line] | docs/TESTING.md "nginx" |
| U-072 | nginx | reference-quirk | 78 | same first request, different number of requests in the buffer (nginx 2 vs ironhttp 1): a later request is judged differently (see its own head/framing class) | req-seed 2000429 [chunked+chunk-ext]; req-seed 2000469 [nobody+body-lf-for-crlf]; req-seed 2000606 [nobody+body-byte] | docs/TESTING.md "nginx" |
| U-073 | nginx | spec-decision | 30 | neither accepts: ironhttp rejects in the body, nginx waits / closes silently: D-028 chunk extension | req-seed 2001485 [chunked+chunk-ext+chunk-size-trailing-ws+truncate-body]; req-seed 2003330 [chunked+chunk-ext+truncate-body]; req-seed 2003355 [chunked+chunk-ext+body-lf-for-crlf+chunk-size-games] | D-028 |
| U-074 | nginx | spec-decision | 12 | neither accepts: ironhttp rejects in the body, nginx waits / closes silently: D-029 bare LF / bare CR in chunk framing | req-seed 2000769 [chunked+drop-final-crlf+body-lf-for-crlf+body-byte]; req-seed 2001941 [chunked+truncate-body+body-lf-for-crlf]; req-seed 2005017 [chunked+trailer-line+body-lf-for-crlf+drop-final-crlf] | D-029 |
| U-075 | nginx | spec-decision | 44 | neither accepts: ironhttp rejects in the body, nginx waits / closes silently: D-030 chunk-size is not canonical HEXDIG (leading zero, whitespace, sign, non-hex, empty) | req-seed 2002462 [chunked+chunk-size-trailing-ws+drop-final-crlf]; req-seed 2002823 [chunked+drop-final-crlf+chunk-ext]; req-seed 2002949 [chunked+chunk-size-trailing-ws+truncate-body] | D-030 |
| U-076 | nginx | spec-decision | 17 | neither accepts: ironhttp rejects in the body, nginx waits / closes silently: D-031 malformed trailer field line (M1 field-line grammar) | req-seed 2002510 [chunked+trailer-line+drop-final-crlf]; req-seed 2008048 [chunked+chunk-ext+drop-final-crlf+trailer-line]; req-seed 2009354 [chunked+drop-final-crlf+trailer-line] | D-031 |
| U-077 | nginx | spec-decision | 4 | neither accepts: ironhttp rejects in the framing, nginx waits / closes silently: D-026 Content-Length with a leading zero | req-seed 2001307 [nobody+add-cl+delete-byte+bad-cl-value]; req-seed 2005234 [nobody+add-cl+bad-cl-value]; req-seed 2026502 [chunked+inject-obfuscated-line+truncate-body+drop-framing-line] | D-026 |
| U-078 | nginx | spec-decision | 46 | neither accepts: ironhttp rejects in the framing, nginx waits / closes silently: D-039 look-alike framing field name (`_` for `-`, e.g. Transfer_Encoding / Content_Length) | req-seed 2001061 [length+lookalike-name+add-te]; req-seed 2001484 [nobody+add-cl+add-te+lookalike-name]; req-seed 2002865 [length+chunk-size-trailing-ws+lookalike-name+add-cl] | D-039 |
| U-079 | nginx | spec-decision | 24 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-001 empty line (CR/LF) before the request-line | req-seed 2001302 [nobody+add-te+delete-byte+leading-junk]; req-seed 2002033 [chunked+truncate+leading-junk+body-byte]; req-seed 2002934 [nobody+delete-byte+leading-junk+add-cl] | D-001 (M1, see M1 section) |
| U-080 | nginx | spec-decision | 9 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | req-seed 2000624 [length+version+body-byte+cl-off-by-one]; req-seed 2001065 [nobody+obs-fold+request-line-space+request-line-space]; req-seed 2002690 [chunked+truncate-body+request-line-space] | D-002 (M1, see M1 section) |
| U-081 | nginx | spec-decision | 22 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-003 bare LF as line terminator | req-seed 2000131 [nobody+lf-for-crlf+truncate-body+add-cl]; req-seed 2002539 [nobody+add-cl+lf-for-crlf]; req-seed 2002835 [nobody+add-te+delete-byte+lf-for-crlf] | D-003 (M1, see M1 section) |
| U-082 | nginx | spec-decision | 1 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-004 bare CR | req-seed 2029089 [chunked+lookalike-name+cr-for-crlf+add-te] | D-004 (M1, see M1 section) |
| U-083 | nginx | spec-decision | 90 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-007 request-line without HTTP-version (HTTP/0.9 style) or line break inside the target | attacks/A11-bare-lf-cr/09-lf-in-target.http; req-seed 2000086 [chunked+request-line-space+add-cl+chunk-size-trailing-ws]; req-seed 2000666 [chunked+request-line-space] | D-007 (M1, see M1 section) |
| U-084 | nginx | spec-decision | 49 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-007 version is not exactly HTTP/1.1 | req-seed 2000609 [chunked+body-lf-for-crlf+version]; req-seed 2000993 [nobody+version+add-cl]; req-seed 2001054 [chunked+body-lf-for-crlf+version] | D-007 (M1, see M1 section) |
| U-085 | nginx | spec-decision | 10 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-009 octet >= 0x80 in the request-target | req-seed 2003550 [chunked+obs-text-byte+drop-final-crlf]; req-seed 2007249 [nobody+add-te+obs-text-byte]; req-seed 2008285 [chunked+obs-text-byte+chunk-size-games] | D-009 (M1, see M1 section) |
| U-086 | nginx | spec-decision | 3 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-010 control octet in a field value | req-seed 2012468 [length+insert-ctl+truncate-body]; req-seed 2020677 [nobody+add-te+insert-ctl]; req-seed 2022581 [nobody+insert-byte+add-cl] | D-010 (M1, see M1 section) |
| U-087 | nginx | spec-decision | 7 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-011 field line without colon | req-seed 2003728 [chunked+insert-ctl+drop-final-crlf]; req-seed 2004260 [nobody+add-cl+insert-ctl]; req-seed 2009220 [chunked+insert-ctl+add-cl] | D-011 (M1, see M1 section) |
| U-088 | nginx | spec-decision | 7 | neither accepts: ironhttp rejects in the head (M1, see the M1 section), nginx waits / closes silently: D-011 field name is not a token | req-seed 2002598 [nobody+obs-text-byte+add-te]; req-seed 2004365 [nobody+obs-text-byte+add-te]; req-seed 2004825 [length+truncate-body+obs-text-byte+add-cl] | D-011 (M1, see M1 section) |
| U-089 | nginx | spec-decision | 6 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-001 empty line (CR/LF) before the request-line | req-seed 2004083 [chunked+truncate+obs-text-byte+leading-junk]; req-seed 2006676 [length+leading-junk+lf-for-crlf+bad-cl-value]; req-seed 2007623 [chunked+truncate+request-line-space+leading-junk] | D-001, D-017, D-040 |
| U-090 | nginx | spec-decision | 15 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | req-seed 2003369 [chunked+inject-obfuscated-line+version+truncate]; req-seed 2007134 [length+lf-for-crlf+lf-for-crlf+request-line-space]; req-seed 2007731 [chunked+request-line-space+chunk-size-trailing-ws+truncate] | D-002, D-017, D-040 |
| U-091 | nginx | spec-decision | 10 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-002 whitespace before the method | req-seed 2001239 [nobody+leading-junk+cr-for-crlf+add-cl]; req-seed 2002825 [nobody+cr-for-crlf+leading-junk+obs-fold]; req-seed 2003448 [length+leading-junk+chunk-ext+truncate] | D-002, D-017, D-040 |
| U-092 | nginx | spec-decision | 62 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/10-lfcr.http; req-seed 2002271 [length+lf-for-crlf+lookalike-name+add-te]; req-seed 2002272 [nobody+lf-for-crlf+obs-fold+add-cl] | D-003, D-017, D-040 |
| U-093 | nginx | spec-decision | 99 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-004 bare CR | attacks/A11-bare-lf-cr/07-all-cr.http; attacks/A11-bare-lf-cr/11-crcrlf.http; req-seed 2000064 [length+insert-ctl] | D-004, D-017, D-040 |
| U-094 | nginx | spec-decision | 20 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-005 whitespace between field name and colon | req-seed 2000410 [length+truncate+add-te+ws-before-colon]; req-seed 2006470 [length+truncate+ws-before-colon+add-te]; req-seed 2008618 [chunked+body-byte+truncate+inject-obfuscated-line] | D-005, D-017, D-040 |
| U-095 | nginx | spec-decision | 2 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-006 line starting with SP/HTAB (obs-fold) | req-seed 2003325 [length+obs-fold+cr-for-crlf+lookalike-name]; req-seed 2005684 [length+truncate-body+cr-for-crlf+inject-obfuscated-line] | D-006, D-017, D-040 |
| U-096 | nginx | spec-decision | 32 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-007 version is not exactly HTTP/1.1 | req-seed 2002475 [chunked+truncate+obs-text-byte]; req-seed 2005290 [chunked+drop-framing-line+insert-ctl+truncate]; req-seed 2005870 [nobody+version+cr-for-crlf] | D-007, D-017, D-040 |
| U-097 | nginx | spec-decision | 21 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-008 method is not a token | req-seed 2000098 [chunked+lookalike-name+truncate+request-line-space]; req-seed 2001075 [nobody+truncate+insert-byte]; req-seed 2002074 [chunked+truncate+obs-text-byte+truncate] | D-008, D-017, D-040 |
| U-098 | nginx | spec-decision | 2 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-009 octet >= 0x80 in the request-target | req-seed 2024151 [nobody+delete-byte+obs-text-byte+cr-for-crlf]; req-seed 2024291 [nobody+truncate+add-cl+obs-text-byte] | D-009, D-017, D-040 |
| U-099 | nginx | spec-decision | 12 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in a field name | req-seed 2004344 [nobody+cr-for-crlf+insert-ctl+delete-byte]; req-seed 2007581 [nobody+add-te+insert-ctl]; req-seed 2008056 [chunked+truncate+add-cl+insert-ctl] | D-010, D-017, D-040 |
| U-100 | nginx | spec-decision | 1 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in a field value | req-seed 2026171 [nobody+lf-for-crlf+insert-ctl] | D-010, D-017, D-040 |
| U-101 | nginx | spec-decision | 12 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in the method | req-seed 2001992 [chunked+truncate+insert-ctl]; req-seed 2003347 [length+leading-junk+obs-text-byte]; req-seed 2004257 [nobody+truncate+insert-ctl] | D-010, D-017, D-040 |
| U-102 | nginx | spec-decision | 5 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-010 control octet in the request-target | req-seed 2004020 [chunked+truncate+insert-ctl]; req-seed 2008661 [nobody+truncate+insert-ctl]; req-seed 2011094 [length+insert-byte+truncate] | D-010, D-017, D-040 |
| U-103 | nginx | spec-decision | 1 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-011 empty field name | req-seed 2017509 [nobody+obs-fold+inject-obfuscated-line+inject-obfuscated-line] | D-011, D-017, D-040 |
| U-104 | nginx | spec-decision | 13 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-011 field line without colon | req-seed 2008763 [chunked+body-lf-for-crlf+obs-text-byte+insert-ctl]; req-seed 2011281 [chunked+truncate+obs-fold]; req-seed 2012023 [length+cr-for-crlf+obs-fold] | D-011, D-017, D-040 |
| U-105 | nginx | spec-decision | 6 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-011 field name is not a token | req-seed 2006534 [nobody+ws-before-colon+insert-byte+cr-for-crlf]; req-seed 2008772 [length+insert-byte]; req-seed 2010302 [nobody+chunk-size-trailing-ws+insert-byte] | D-011, D-017, D-040 |
| U-106 | nginx | spec-decision | 54 | neither accepts: nginx rejects, ironhttp still waiting (D-017/D-040): D-031 malformed trailer field line (M1 field-line grammar) | req-seed 2000703 [chunked+drop-final-crlf+trailer-line]; req-seed 2000846 [chunked+truncate-body+drop-final-crlf+body-byte]; req-seed 2003025 [chunked+drop-final-crlf] | D-017, D-031, D-040 |
| U-107 | nginx | spec-decision | 11 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the body: D-031 malformed trailer field line (M1 field-line grammar) | attacks/A18-trailers/03-bare-lf.http; req-seed 2000326 [chunked+body-lf-for-crlf]; req-seed 2005213 [chunked+body-byte] | D-017, D-031, D-040 |
| U-108 | nginx | spec-decision | 1 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | req-seed 2001187 [nobody+request-line-space+obs-fold+lf-for-crlf] | D-002, D-017, D-040 (M1, see M1 section) |
| U-109 | nginx | spec-decision | 43 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/01-all-lf.http; attacks/A11-bare-lf-cr/04-lf-final.http; req-seed 2001223 [nobody+body-byte+lf-for-crlf] | D-003, D-017, D-040 (M1, see M1 section) |
| U-110 | nginx | spec-decision | 2 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-007 version is not exactly HTTP/1.1 | req-seed 2001574 [nobody+obs-text-byte+request-line-space]; req-seed 2009819 [nobody+delete-byte+version] | D-007, D-017, D-040 (M1, see M1 section) |
| U-111 | nginx | spec-decision | 1 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-009 octet >= 0x80 in the request-target | req-seed 2020620 [nobody+obs-text-byte+lf-for-crlf] | D-009, D-017, D-040 (M1, see M1 section) |
| U-112 | nginx | spec-decision | 1 | ref accepts, ironhttp refuses (ironhttp still waiting, permitted: D-017/D-040) in the head (M1, see the M1 section): D-011 field name is not a token | req-seed 2022155 [nobody+obs-text-byte+obs-text-byte] | D-011, D-017, D-040 (M1, see M1 section) |
| U-113 | nginx | spec-decision | 2 | ref accepts, ironhttp refuses in the body: D-027 chunked content above max_content_length (incl. chunk-size overflow) | attacks/A15-oversized/24-body-chunked-over-limit.http; attacks/A15-oversized/25-body-chunk-size-over-limit.http | D-027 |
| U-114 | nginx | spec-decision | 98 | ref accepts, ironhttp refuses in the body: D-028 chunk extension | attacks/A14-chunk-ext/01-ext-value.http; attacks/A14-chunk-ext/02-ext-name-only.http; attacks/A14-chunk-ext/04-ext-quoted.http | D-028 |
| U-115 | nginx | spec-decision | 52 | ref accepts, ironhttp refuses in the body: D-029 bare LF / bare CR in chunk framing | attacks/A11-bare-lf-cr/14-chunk-size-lf.http; attacks/A11-bare-lf-cr/15-chunk-data-lf.http; attacks/A11-bare-lf-cr/16-chunk-last-lf.http | D-029 |
| U-116 | nginx | spec-decision | 141 | ref accepts, ironhttp refuses in the body: D-030 chunk-size is not canonical HEXDIG (leading zero, whitespace, sign, non-hex, empty) | attacks/A13-chunk-size-overflow/07-leading-zeros.http; attacks/A13-chunk-size-overflow/11-trailing-space.http; attacks/A14-chunk-ext/03-ext-bws.http | D-030 |
| U-117 | nginx | spec-decision | 123 | ref accepts, ironhttp refuses in the body: D-031 malformed trailer field line (M1 field-line grammar) | attacks/A18-trailers/01-space-before-colon.http; attacks/A18-trailers/02-obs-fold.http; attacks/A18-trailers/04-nul.http | D-031 |
| U-118 | nginx | spec-decision | 3 | ref accepts, ironhttp refuses in the body: D-033 trailer section over max_trailer_len or max_trailer_fields | attacks/A15-oversized/27-trailers-over-limit.http; attacks/A15-oversized/29-trailer-fields-over-limit.http; attacks/A18-trailers/11-huge.http | D-033 |
| U-119 | nginx | spec-decision | 46 | ref accepts, ironhttp refuses in the framing: D-026 Content-Length with a leading zero | attacks/A08-cl-malformed/05-leading-zero.http; attacks/A08-cl-malformed/06-octal-010.http; req-seed 2000823 [nobody+inject-obfuscated-line+bad-cl-value+chunk-ext] | D-026 |
| U-120 | nginx | spec-decision | 1 | ref accepts, ironhttp refuses in the framing: D-027 Content-Length above max_content_length (incl. u64 overflow) | attacks/A15-oversized/22-body-cl-over-limit.http | D-027 |
| U-121 | nginx | spec-decision | 1632 | ref accepts, ironhttp refuses in the framing: D-039 look-alike framing field name (`_` for `-`, e.g. Transfer_Encoding / Content_Length) | attacks/A04-te-whitespace/14-underscore-name.http; attacks/A04-te-whitespace/15-te-lookalike-alone.http; attacks/A07-cl-duplicate/09-cl-lookalike-alone.http | D-039 |
| U-122 | nginx | spec-decision | 106 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-001 empty line (CR/LF) before the request-line | attacks/A11-bare-lf-cr/12-leading-crlf.http; attacks/A11-bare-lf-cr/13-leading-lf.http; req-seed 2000069 [nobody+insert-ctl] | D-001 (M1, see M1 section) |
| U-123 | nginx | spec-decision | 46 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP) | req-seed 2001248 [nobody+request-line-space]; req-seed 2001385 [chunked+request-line-space]; req-seed 2004800 [length+version] | D-002 (M1, see M1 section) |
| U-124 | nginx | spec-decision | 179 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-003 bare LF as line terminator | attacks/A11-bare-lf-cr/02-lf-request-line.http; attacks/A11-bare-lf-cr/05-lf-final-then-request.http; req-seed 2000251 [chunked+delete-byte+drop-final-crlf] | D-003 (M1, see M1 section) |
| U-125 | nginx | spec-decision | 1 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-004 bare CR | req-seed 2006271 [chunked+cr-for-crlf] | D-004 (M1, see M1 section) |
| U-126 | nginx | spec-decision | 82 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-007 version is not exactly HTTP/1.1 | req-seed 2000227 [length+version+drop-framing-line+chunk-size-trailing-ws]; req-seed 2000774 [chunked+lookalike-name+version+trailer-line]; req-seed 2001139 [nobody+request-line-space+lf-for-crlf] | D-007 (M1, see M1 section) |
| U-127 | nginx | spec-decision | 13 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-009 octet >= 0x80 in the request-target | attacks/A12-nul-ctl/15-obs-text-in-target.http; req-seed 2002141 [chunked+lookalike-name+obs-text-byte]; req-seed 2002480 [length+obs-text-byte+drop-framing-line] | D-009 (M1, see M1 section) |
| U-128 | nginx | spec-decision | 21 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-010 control octet in a field value | attacks/A12-nul-ctl/08-del-in-value.http; attacks/A12-nul-ctl/09-soh-in-value.http; attacks/A12-nul-ctl/10-esc-in-value.http | D-010 (M1, see M1 section) |
| U-129 | nginx | spec-decision | 17 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-011 field line without colon | attacks/A09-space-before-colon/09-no-colon.http; req-seed 2000449 [length+inject-obfuscated-line+bad-cl-value]; req-seed 2001082 [nobody+add-te+insert-ctl+drop-framing-line] | D-011 (M1, see M1 section) |
| U-130 | nginx | spec-decision | 132 | ref accepts, ironhttp refuses in the head (M1, see the M1 section): D-011 field name is not a token | attacks/A12-nul-ctl/14-obs-text-in-name.http; req-seed 2000046 [nobody+insert-byte]; req-seed 2000067 [nobody+duplicate-line+obs-text-byte] | D-011 (M1, see M1 section) |

Totals by reference and class: hyper spec-decision 5 546, hyper reference-quirk 81, nginx
spec-decision 3 502, nginx reference-quirk 6 205.

Reading guide (M2):
- "ref accepts, ironhttp refuses in the framing/body" are the vectors of the table above
  (D-021, D-022, D-024, D-026..D-031, D-033, D-039).
- "neither accepts: ironhttp rejects, ref waits / closes silently" - the reference has not
  decided yet when the input ends (hyper: a body error only once the stream ends; nginx:
  answers nothing); not a framing difference.
- "neither accepts: ref rejects, ironhttp still waiting (D-017/D-040)" - permitted by R1's
  conditions (checked on every input).
- nginx `HTAB as OWS ...` (U-057, U-067, U-068) is the nginx-specific strictness of the M1
  section (T-043 cause 1): the generator emits HTAB as OWS around Content-Length and
  Transfer-Encoding values.

## M3: the request-side proxy, run of 2026-11-14

ironhttp here is the verified `Proxy` state machine (`difftest::proxy`, driven with the caller
protocol, pseudonym `ironhttp`), limits TEST_LIMITS + TEST_BODY_LIMITS and TINY_LIMITS +
TINY_BODY_LIMITS. Invariants P1-P7 of docs/TESTING.md "M3". References re-read the proxy
**output** (P2); differential behaviour of hyper/nginx *as proxies* is M5 material and not
tested.

| What | Inputs | Result |
|---|---|---|
| Corpus (299 samples, 46 new for M3), `cargo test -p difftest` | 299 | every `Expect (M3 proxy)` met and equal to the model; exact hand-written output octets for 38 samples (`tests/proxy_expected.rs`) match proxy and model; P1-P7 on every sample, both limit sets, seed 0 and byte-by-byte. Permitted waits: A11/01, 04, 07, 10, 11 (D-017), A18/03 (D-040) |
| Offline bulk `--proxy corpus/ --bulk-proxy 250000` (hyper as P2 reader) | 250 598 streams, 244 628 requests forwarded (test limits; 44 692 under tiny limits) | **0 failures**. 931 066 + 816 550 fragmented drives, 1 034 358 + 568 449 proxy steps, 158 872 + 44 356 outputs through a second proxy (P4) and re-read by ironhttp and httparse+framer, 158 872 by hyper; 58 226 streams ended Closed, 50 617 Rejected after forwarding something; 1 892 + 698 D-017 and 14 + 5 D-040 permitted waits |
| nginx + hyper `scripts/difftest.sh --bulk-proxy 30000` | 30 598 streams, 29 562 requests forwarded | **0 failures**; 19 251 outputs re-read by all four readers; nginx-gated test `nginx_rereads_proxy_output_of_every_sample` passes |
| Fuzzing `scripts/fuzz.sh 330 fuzz_proxy` (P1-P7, P2 with ironhttp + httparse+framer, both limit sets) | 510 508 executions in 331 s (about 1 540/s) | **no crash, no invariant violation**; cov 3485, ft 14752, 2539 corpus units (4 832 new), peak RSS 524 MB, with `fuzz/proxy.dict` |

**Bugs found in ironhttp (M3): none.** On every input the proxy's output equals the
independent model's byte for byte (one-shot), status and consumed agree, and the
fragmented runs give the same heads and contents.

**P2 (no smuggling): no disagreement.** No reader ever saw more requests than the proxy
forwarded, fewer without refusing, or a different body (length). The only differences are
references *refusing* a forwarded request and reading nothing after it (stricter, not a
smuggling vector; D-061/D-070 require exactly that behaviour from a recipient with smaller
limits):

| Reference | Count (30k nginx run) | Cause | Decision |
|---|---|---|---|
| nginx | 3 524 (+71 where the refused request is the partial last one) | method not `[A-Z_]+` (`get`, `post`, `X-CUSTOM`, `M-SEARCH...`): 400 | D-008 (methods are tokens); nginx quirk, docs/TESTING.md |
| nginx | 6 (A15/09, 11, 16) | a request-line / field line over nginx's 8 kB `large_client_header_buffers`: 414 / 400 | D-015 / D-061 (output limits are configuration; S-5) |
| hyper | 2 (A15/30) | 129 field lines (128 received incl. Host + Via) > hyper's `max_headers` 100: 431 | D-061, D-070 |

### Input classes the proxy refuses that hyper / nginx would serve

The first request of the client stream is refused by the proxy (model reason) but served
(2xx) by hyper or nginx *as a server*. Counts from the 250k run (hyper) and the 30k run
(nginx). Every class is a recorded decision; **no MISSING DECISION**.

| Class (model reason) | hyper (250k) | nginx (30k) | Decision | Note |
|---|---|---|---|---|
| target not origin-form / `http://` absolute-form: `https://`, `HTTP://`, `ftp://`, `*`, authority-form, `#`, `"`, `<`, SP-free bad octets, bare `%` | 14 787 | 392 | D-049 | nginx refuses `*` and authority-form itself |
| absolute-form authority invalid: userinfo, `[::1]`, `a_b`, `a:`, `%41` | 1 253 | 0 | D-050 | nginx refuses userinfo too |
| authority differs from Host (host, port `:80` vs none) | 2 282 | 168 | D-051 (A16) | case-only differences are accepted (A16/05, 15) |
| not exactly one Host / invalid Host value | 13 165 | 207 | D-050, D-051 | hyper has no Host check at all |
| Connection element not a token (`a b`, `"close"`, `x/y`) | 1 174 | 89 | D-052 | |
| Connection nominates Content-Length / Transfer-Encoding / Host / Via (incl. `content_length`) | 2 798 | 174 | D-053 | both references serve `Connection: Transfer-Encoding`; a next hop honouring it would delete the framing |
| CONNECT / TRACE (any case) | 5 435 | 0 | D-058 | nginx refuses them itself (400 / 405) |
| OPTIONS with Max-Forwards | 1 640 | 135 | D-058 | |
| OPTIONS with an absolute-form target without path | 6 403 | 478 | D-058 | |
| Expect (any value) | 958 | 71 | D-059 | NEEDS-USER-REVIEW: curl sends `Expect: 100-continue` for large bodies |
| GET / HEAD / DELETE (any case) with content (A17) | 13 402 | 696 | D-066 | both serve `GET` with a body; `HEAD` with chunked `0` too |
| `_` look-alike of a special name (`Proxy_Authorization`, `Keep_Alive`, `Max_Forwards`, `Proxy_Connection`) | 3 151 | 162 | D-067 | nginx drops `_` names (`underscores_in_headers off`), hyper treats them as ordinary fields |
| M1 head (bare LF, leading empty line, ...) | 1 043 | 127 | D-001..D-017 | M1 table above |
| M2 framing (CL+TE, TE lists, CL leading zeros, ...) | 3 492 | 155 | D-021..D-039 | M2 table above |
| M2 chunked body (leading-zero sizes, `5 SP`, extensions, bare LF, trailers) | 320 | 68 | D-027..D-033 | M2 table above; the head (and earlier chunks) were already forwarded: the shell must close the upstream (D-062, S-1) |

### Findings for the lead / user

| ID | Class | Finding |
|---|---|---|
| M3-1 | note (D-062, S-1) | 50 617 of 250 598 generated streams end **Rejected after something was forwarded** (a later pipelined request refused, or a chunked body failing after its head and earlier chunks were written, e.g. A13/15). The output is then a prefix of a request; P5 confirms `idle()` is false exactly then. Safe only if the M5 shell closes the upstream connection as TCB.md S-1 requires - a test for that belongs to M5. |
| M3-2 | note (D-061, D-070) | The forwarded head can exceed the input limits (A15/30: 128 fields in, 129 out; A15/16: 65 536-octet head in, 65 556 out). ironhttp's own reader with `out_limits` accepts all of them; hyper (100 fields) and nginx (8 kB lines) refuse and close. Stated by D-061/D-070; recorded because it is the only place where a stock back-end refuses what the proxy forwards for a non-method reason. |
| M3-3 | note (D-008, D-066) | Lower-case / non-`[A-Z_]` methods (`get`, `post`, `X-CUSTOM`) are forwarded as received and nginx refuses them (400). D-066 rejects `get` *with content* because a lenient back-end may fold it to GET; without content it is forwarded. Not a smuggling vector (nginx refuses and closes), but a deployment behind nginx serves none of these. |
| M3-4 | note (D-067 "NOT covered") | Names with `_` that are not look-alikes of the 14 special names (`X_Custom`) are forwarded; a CGI-style back-end maps `X_Custom` and `X-Custom` to the same variable. Not framing; D-067 lists it as not covered. |

## M4: response side and connection, run of 2026-11-19

ironhttp here is the verified `RespHeadParser::parse_response_head` (heads) and the verified
connection core `Conn` (`ConnectionCore::new/step`) driven by the test shell
`difftest::conn::Harness` (S-10, S-11, S-14, S-15). Configurations `TEST_CONN` / `TINY_CONN`
(docs/TESTING.md "M4"). The independent model is `difftest/src/resp_model.rs` (RFC 9112 §4,
§6.3 and D-073..D-100). References: httparse (response mode), hyper's client connection, nginx
as the upstream on real sockets.

| What | Inputs | Result |
|---|---|---|
| Scripted scenarios `difftest/tests/conn.rs` (exact client octets, upstream octets, close) | 42 tests: F1 (3), F2 (2), F3 (3), F4 (3), unsolicited (3), 1xx / 101 (4), HEAD/204/304 with body (4), ends of stream (7), bad upstream heads (4, 16 heads), keep-alive / close / want_client_read (4), limits (1); plus property short run (400 seeds), response corpus, checker sensitivity, response bulk short run (600) | **all pass** |
| Response corpus A19-A23 (57 `*.resp` samples, new) | 57, one-shot and byte by byte | every `Expect (M4 client)` met; ironhttp == model on each |
| `--bulk-responses 200000` (H1-H3 under both limit sets, exchange one-shot + fragmented under both limit sets, hyper client + httparse triage) | 200 000 answers (111 446 -> 502, 81 264 forwarded, 3 899 aborted after the head, 3 391 waiting) | **0 invariant violations, ironhttp == model on every input, 0 unexplained groups** |
| `--bulk-conn 300000` (connection property, both limit sets) | 300 000 streams x 2; test limits: 224 842 requests forwarded, 147 642 answers read and compared, 125 107 x 400, 67 145 x 502, 7 700 incomplete answers, 22 337 runs with >= 2 complete exchanges, 3.0 M steps | **0 failures** |
| nginx as the upstream (`m4_whole_proxy_with_nginx_upstream`, real sockets) | 120 connections, 360 requests (40 pipelined connections), 310 answers forwarded and checked: 219 Content-Length, 82 no body (HEAD / 204 / 304), 4 chunked, 5 close-delimited, 89 connections with >= 2 exchanges | **all equal to the model and to nginx's direct answer (status, content)**; `m4_nginx_response_over_content_limit_is_502` passes |
| Fuzzing `scripts/fuzz.sh 660 fuzz_conn` (arbitrary event interleavings, both limit sets) | 4 320 371 executions in 661 s (about 6 500/s) | **no crash, no assertion failure**; cov 2134, ft 9560, 1776 corpus units, 10 449 new units, peak RSS 923 MB, with `fuzz/conn.dict` |
| Kani (`cargo kani -p difftest`) | 4 harnesses (2 new: `status_line_matches_model`, `parse_response_head_short_inputs`) | all verified, 57 s |

**Bugs found in ironhttp (M4): none.** On every generated answer the client octets equal the
model's byte for byte (one-shot) and in heads and content when fragmented; every connection
stream satisfies the pairing property; nothing in the scripted attacks behaves differently from
the decision log.

**Bugs found in the test infrastructure while building it (fixed, not ironhttp):** (1) the
property checker first required a 400 to be preceded by no interim head; D-094 / `current_ok`
allow the interim heads already forwarded for the request whose body is then refused
(seeds 28258, 79862 of `--bulk-conn`); (2) the model first fed the property only the CONSUMED
upstream octets, but a 502 consumes nothing; (3) nginx compresses no request that carries Via
(`gzip_proxied off`), so the first nginx run had no chunked / close-delimited answers:
`gzip_proxied any` in the M4 server.

### Disagreements, grouped (200 000 generated answers; head-level groups are about the FIRST head)

Every group below is either a recorded decision (ironhttp is stricter on purpose) or a
reference reading more than the head grammar. **No group is ironhttp accepting what a reference
or the model refuses, and no "both accept, different head / different content" group exists.**

| ID | Reference | Class | Count | Group (ironhttp vs reference) | D-nnn |
|---|---|---|---|---|---|
| T4-01 | httparse, hyper | spec-decision | 4 541 / 3 451 | reference accepts, ironhttp rejects: version not exactly `HTTP/1.1` (HTTP/1.0 accepted by both, `HTTP/2.0` / lower case rejected by them too) | D-073 |
| T4-02 | httparse, hyper | spec-decision | 12 729 / 4 242 | status not 3 digits in 100..599 (httparse accepts 000..999; hyper 100..999) | D-074 |
| T4-03 | httparse, hyper | spec-decision | 4 252 / 4 147 | separators not exactly SP: `HTTP/1.1 200` CRLF (no SP before an empty reason), two SP, HTAB | D-075 |
| T4-04 | httparse, hyper | spec-decision | 3 601 + 939 / 3 363 + 871 | bare LF as line terminator (rejected at CRLF CRLF, or waited on without one, D-100) | D-076 (D-003) |
| T4-05 | httparse, hyper | spec-decision | 4 656 / 4 431 | empty line(s) before the status line | D-076 (D-001) |
| T4-06 | httparse, hyper | spec-decision | 1 621 / 1 686 | reference rejects at once, ironhttp waits for CRLF CRLF or the head limit (bare CR, NUL, obs-fold, bad version / status in a head without CRLF CRLF); 68 of them labelled "(model accepts)": the defect is in the unterminated last line, which the model's label pass does not judge (labelling gap of the model, not a disagreement of verdicts: both are "not accepted") | D-100, D-017 |
| T4-07 | hyper | spec-decision | 29 | hyper waits (1xx skipped, final head truncated), ironhttp already rejected the defective first head | D-073, D-075, D-076 |
| T4-08 | hyper (head) | reference-quirk | 1 803 | ironhttp accepts the HEAD grammar, hyper refuses at the head because of the Content-Length value (`+5`, 20 digits); ironhttp then refuses the framing with 502: same outcome | docs/TESTING.md "M4" |
| T4-09 | hyper (framing) | spec-decision | 3 019 | hyper reads a complete response, ironhttp 502: CL+TE (hyper: chunked wins), identical duplicate CL (collapsed), CL leading zero, look-alike `Transfer_Encoding`, CL over the content limit | D-021, D-024..D-027, D-039 |
| T4-10 | hyper (framing) | spec-decision | 5 848 | Content-Length or Transfer-Encoding on a 1xx / 204 (hyper ignores them; incl. `Content-Length: 0` on 204) | D-077 (NEEDS-USER-REVIEW) |
| T4-11 | hyper (framing) | spec-decision | 1 896 | invalid framing fields on a HEAD / 304 response | D-078 |
| T4-12 | hyper (framing) | spec-decision | 1 721 | TE `gzip, chunked`, two TE lines, `gzip` (hyper: chunked if last / close-delimited) | D-080, D-022 |
| T4-13 | hyper (framing) | spec-decision | 689 | more than `max_interim` 1xx heads (hyper skips any number) | D-081 |
| T4-14 | hyper (framing) | spec-decision | 344 | 101 Switching Protocols (hyper returns it as the response) | D-083 |
| T4-15 | hyper (framing) | spec-decision | 437 + 1 108 + 351 | response Connection element not a token; Connection nominating CL / TE / Host / Via; `_` look-alike names | D-091 (D-052, D-053, D-067) |
| T4-16 | hyper (framing) | spec-decision | 595 | chunk extension in a response body: ironhttp forwards the head, then closes (client sees it incomplete); hyper ignores extensions | D-028 |
| T4-18 | hyper (M1 corpus run, request side) | reference-quirk | 1 | `attacks/A16-absolute-form-host/22-abs-upper-scheme.http`: both accept, hyper reports the target `http://localhost/` for `HTTP://localhost/` (http::Uri lower-cases the scheme). Was the one `BUG?` group of `scripts/difftest.sh` (corpus run); now a rule in `difftest/src/triage.rs::hyper_rewrite`. Not an ironhttp difference (the M3 proxy refuses `HTTP://`, D-049) | docs/TESTING.md "hyper" |
| T4-17 | (model only) | spec-decision | - | 2xx to CONNECT (D-079): not reachable through the connection core, CONNECT requests are refused (D-058); covered by `resp_model::tests::framing` only | D-079, D-058 |

### Findings for the lead / user

| ID | Class | Finding |
|---|---|---|
| M4-1 | note (S-14, S-15) | Confirmed in the exec (`tests/conn.rs::f3_non_draining_shell_truncates_close_delimited_body`): a shell that makes one `UpstreamData` step per read (the core consumes only the 29-octet head) and then reports `UpstreamEof` delivers `HTTP/1.1 200 OK ... transfer-encoding: chunked ... 0 CRLF CRLF` - a COMPLETE response with the body `BBBB` lost. The test shell (drain + end of stream last) never does this. M5 must implement S-14 / S-15 exactly; a shell test should repeat this scenario. |
| M4-2 | note (D-017 / D-100) | The review's F1 counterexample (`GET ... CRLF CRLF` + one NUL in one read) does not even produce a 400 after the answer: the NUL is re-offered once `want_client_read` turns true and the head parser waits for CRLF CRLF (D-017). With `NUL CRLF CRLF` the 400 comes after the forwarded answer, never before it (`f1_*`). |
| M4-3 | note (D-077, NEEDS-USER-REVIEW) | `Content-Length: 0` on a 204 is a 502 (`no_content_with_content_length_zero_is_502`, corpus A21/05). nginx does not send it for `return 204`; other servers do. |
| M4-4 | note (D-086) | 417 is never produced (as D-093 says); every refused request gets 400. |
| M4-5 | note (coverage) | The nginx run exercises chunked and close-delimited answers only through gzip (4 + 5 answers); everything else in those framings comes from the generated answers and the corpus. |

## Client-compatibility amendment (D-103 .. D-106), run of 2026-11-20

`scripts/difftest.sh` (corpus, M2, nginx-gated tests incl. nginx as M4 upstream) and
`scripts/difftest.sh --proxy` (M3 corpus, P1-P7, P2 with hyper and nginx): exit 0,
`RESULT: 0 invariant/expectation failures, 0 disagreements classified BUG?/MISSING-DECISION?`,
`M3 RESULT: 0 failures`. No new disagreement class; the refusal groups moved:

| Group (M3 corpus) | Before | Now | Decision |
|---|---|---|---|
| Expect (any value) | refused (D-059, NEEDS-USER-REVIEW above) | exactly `Expect: 100-continue` on a request with content is forwarded; any other Expect refused (417 at M4); `Expect: 100-continue` without content refused (400): 1 sample (valid/41) per reference | D-105 |
| GET / HEAD / DELETE with content (A17) | refused (D-066) | GET/DELETE with Content-Length content forwarded (the exchange then closes); HEAD content and chunked GET/HEAD/DELETE refused: 3 samples per reference | D-104 |
| target octets | `[ ] { } \| ^ `` ` `` " < > \` refused (D-049) | accepted; `#`, bad `%`, non-VCHAR still refused (valid/16 still refused, now for its `#`) | D-103 |
| T4-10 / M4-3: `Content-Length: 0` on a 204 | 502 (D-077) | accepted, forwarded without the line (`A21/05`, `no_content_with_content_length_zero_forwarded_without_it`) | D-106 |

Checker fix (test code, not a disagreement): `proxy_invariants::hyper_frame` counted hyper's
automatic `100 Continue` as a further (refusing) response; interim statuses are now ignored
there, as `nginx_ref::observe_bodies` already did. The difftest models follow the amended
spec: `proxy_model::transform` (D-103 octets, D-104, D-105, `Transformed::gd` / `closes()`,
`ProxyModel::expect_417`), `resp_model` (D-106 framing and forwarded head), `connrun` /
`nginx_conn` (417 for a refused head with a bad Expect; closing after GET/DELETE content).
