# Spec decisions

Where RFC 9110 / RFC 9112 leave room for interpretation (SHOULD / MAY / "lenient" parsing /
recipient-side tolerance), this project chooses the **strict option and rejects**. Every such
choice is logged here. A decision is never changed silently: superseding entries reference
the entry they replace.

Format of an entry:

    ## D-<nnn>: <short title>
    - RFC: <document> §<section> (<ABNF rule or quoted sentence>)
    - Options: (a) ... (b) ...
    - Choice: ...
    - Rationale: ...
    - Spec location: core/src/spec/<file>::<item>
    - Status: decided | NEEDS-USER-REVIEW (unsure whether the spec matches the RFC)

---

# Milestone M1: request-line and field lines of a request head

## D-001: No empty lines before the request-line
- RFC: RFC 9112 §2.2 ("In the interest of robustness, a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received prior to the request-line.")
- Options: (a) skip one or more leading CRLF (b) reject any head that does not start with the method
- Choice: (b). The first octet of a head must be a tchar of the method.
- Rationale: Skipping octets that another recipient might count is a parser differential. This deviates from a SHOULD; the only clients affected are old HTTP/1.0 agents that append a CRLF after a POST body.
- Spec location: core/src/spec/grammar.rs::wire_request_head, wire_request_line (sanity.rs::neg_leading_empty_line)
- Status: decided

## D-002: Exactly one SP between request-line components
- RFC: RFC 9112 §3 (request-line = method SP request-target SP HTTP-version; "recipients MAY instead parse on whitespace-delimited word boundaries and ... treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace; such whitespace includes one or more of the following octets: SP, HTAB, VT (%x0B), FF (%x0C), or bare CR")
- Options: (a) lenient whitespace splitting (b) the ABNF exactly
- Choice: (b). One SP (0x20) in each of the two places; no HTAB/VT/FF/CR as separator; no whitespace before the method or after the version.
- Rationale: The RFC itself warns that the lenient option "can result in request smuggling security vulnerabilities".
- Spec location: core/src/spec/grammar.rs::wire_request_line (sanity.rs::neg_double_space_in_request_line)
- Status: decided

## D-003: Line terminator is CRLF only; bare LF rejected
- RFC: RFC 9112 §2.2 ("Although the line terminator for the start-line and fields is the sequence CRLF, a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR.")
- Options: (a) accept LF alone as a terminator (b) CRLF only
- Choice: (b). LF occurs in a head only as the second octet of a CRLF.
- Rationale: Attack class A11. Two recipients that disagree about where a line ends disagree about the fields.
- Spec location: core/src/spec/grammar.rs::wire_request_head, wire_field_lines; core/src/spec/theorems.rs::thm_no_bare_cr_lf
- Status: decided

## D-004: Bare CR rejected everywhere
- RFC: RFC 9112 §2.2 ("A recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP before processing the element or forwarding the message.")
- Options: (a) replace bare CR with SP (b) treat the element, and so the head, as invalid
- Choice: (b). CR occurs in a head only as the first octet of a CRLF.
- Rationale: Attack class A11. Rewriting octets silently changes what was received; rejecting does not.
- Spec location: core/src/spec/chars.rs::is_token, is_request_target, is_field_value, is_ows; core/src/spec/theorems.rs::thm_no_bare_cr_lf
- Status: decided

## D-005: No whitespace between field name and colon
- RFC: RFC 9112 §5.1 ("A server MUST reject, with a response status code of 400 (Bad Request), any received request message that contains whitespace between a header field name and colon.")
- Options: none for a request (MUST reject). Logged because it is attack class A09.
- Choice: reject. The colon follows the field-name token directly.
- Rationale: Required by the RFC.
- Spec location: core/src/spec/grammar.rs::wire_field_line (sanity.rs::neg_space_before_colon)
- Status: decided

## D-006: obs-fold and whitespace-preceded lines rejected
- RFC: RFC 9112 §5.2 (obs-fold = OWS CRLF RWS; "A server that receives an obs-fold in a request message ... MUST either reject the message by sending a 400 (Bad Request) ... or replace each received obs-fold with one or more SP octets"); RFC 9112 §2.2 ("A recipient that receives whitespace between the start-line and the first header field MUST either reject the message as invalid or consume each whitespace-preceded line without further processing of it")
- Options: (a) unfold / ignore such lines (b) reject
- Choice: (b). Every line after the request-line is either a field-line, which starts with a tchar, or the empty line that ends the head. A line starting with SP or HTAB is neither.
- Rationale: Attack class A10.
- Spec location: core/src/spec/grammar.rs::wire_field_line, wire_field_lines (sanity.rs::neg_obs_fold_continuation_line)
- Status: decided

## D-007: Only the version "HTTP/1.1" is accepted
- RFC: RFC 9112 §2.3 (HTTP-version = HTTP-name "/" DIGIT "." DIGIT; HTTP-name = %s"HTTP"; "HTTP-version is case-sensitive"); RFC 9110 §6.2 ("A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant.")
- Options: (a) accept any HTTP/1.x and record the version (b) accept HTTP/1.0 and HTTP/1.1 (c) accept exactly the eight octets "HTTP/1.1"
- Choice: (c). HTTP/1.0, HTTP/1.2 .. HTTP/1.9, other major versions and any other spelling ("http/1.1", "HTTP/1.10", "HTTP/01.1") are rejected. Because one version is accepted, the abstract message has no version component.
- Rationale: HTTP/1.0 has different defaults (connection persistence, Host not required, no chunked coding), each a source of proxy/back-end disagreement. Consequences the user should weigh: HTTP/1.0 clients (some health checkers, old tools, `ab`) cannot use the proxy; and rejecting HTTP/1.2..1.9 deviates from the SHOULD in RFC 9110 §6.2 (no such version exists in practice).
- Spec location: core/src/spec/chars.rs::http_version_1_1; core/src/spec/grammar.rs::wire_request_line (sanity.rs::neg_http_1_0)
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW)

## D-008: Method is any token, case-sensitive, kept as received
- RFC: RFC 9112 §3.1 (method = token; "The request method is case-sensitive."); RFC 9112 §3 ("A server that receives a method longer than any that it implements SHOULD respond with a 501")
- Options: (a) fixed list of known methods (b) any token
- Choice: (b) in M1. No case folding, no list of known methods, no method-specific length limit (the line limit of D-015 applies).
- Rationale: The grammar says token. Which methods the proxy forwards is policy for a later milestone, not syntax.
- Spec location: core/src/spec/grammar.rs::wire_request_line; core/src/spec/message.rs::valid_request_head
- Status: decided

## D-009: request-target is treated lexically (deliberate over-approximation)
- RFC: RFC 9112 §3.2 (request-target = origin-form / absolute-form / authority-form / asterisk-form; "No whitespace is allowed in the request-target.")
- Options: (a) the four forms with the full RFC 3986 URI grammar now (b) M1: a non-empty run of VCHAR (%x21-7E); M3 refines
- Choice: (b). M1 accepts every string the four forms can produce and more: for example "GET # HTTP/1.1" or a target containing "<", "\"" or "\\" is accepted by M1.
- Rationale: The lead's decision. The M1 theorems (one parse, one boundary) only need the target to contain no SP, CR, LF or control octets. M3 must tighten this before anything is forwarded; until then acceptance by M1 does not mean the target is a valid URI.
- Spec location: core/src/spec/chars.rs::is_request_target
- Status: decided

## D-010: Control octets rejected (NUL, CR, LF, other CTL, DEL)
- RFC: RFC 9110 §5.5 ("a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP ... Field values containing other CTL characters are also invalid; however, recipients MAY retain such characters for the sake of robustness when they appear within a safe context")
- Options: (a) replace CR/LF/NUL with SP, retain other CTLs (b) reject every octet the ABNF does not allow
- Choice: (b). The only octets below 0x20 in a head are HTAB (as OWS around or whitespace inside a field value) and the CR LF line terminators. 0x7F (DEL) is rejected everywhere.
- Rationale: Attack class A12.
- Spec location: core/src/spec/chars.rs::is_field_value, is_token, is_request_target; core/src/spec/theorems.rs::thm_no_ctl_bytes
- Status: decided

## D-011: Field names kept as received; order and duplicates preserved
- RFC: RFC 9110 §5.1 (field-name = token; "Field names are case-insensitive"); RFC 9110 §5.3 (order of field lines with the same name is significant)
- Options: (a) lower-case names when parsing (b) keep the received octets (c) merge duplicates into one combined value
- Choice: (b), and no merging. The abstract message holds one entry per field line, in wire order. An empty field name is rejected (token = 1*tchar).
- Rationale: M1 gives no meaning to individual fields. Case-insensitive lookup is defined in M2 on top of the unmodified names; folding or merging here would hide duplicates that M2 must see (A05, A07).
- Spec location: core/src/spec/message.rs::Field, RequestHead
- Status: decided

## D-012: Field value follows the ABNF, including obs-text; empty value allowed
- RFC: RFC 9110 §5.5 (field-value = *field-content; field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]; field-vchar = VCHAR / obs-text; obs-text = %x80-FF; "A recipient SHOULD treat other allowed octets in field content (i.e., obs-text) as opaque data.")
- Options: (a) restrict values to VCHAR / SP / HTAB (b) the ABNF as written
- Choice: (b). Octets 0x80..0xFF are accepted in field values and kept unchanged. The empty value is accepted. SP and HTAB inside a value are kept exactly (not collapsed). The spec states the rule as: every octet is SP / HTAB / field-vchar, and a non-empty value begins and ends with a field-vchar.
- Rationale: obs-text is in the grammar, so accepting it is not leniency; rejecting it would break fields that carry UTF-8 in practice. The restatement is equivalent to the two ABNF rules (argument in docs/M1_SPEC_NOTES.md) but that equivalence is argued by hand, not machine-checked.
- Spec location: core/src/spec/chars.rs::is_field_value, is_field_vchar, is_obs_text
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-013: OWS around the field value is stripped and not remembered
- RFC: RFC 9112 §5 (field-line = field-name ":" OWS field-value OWS); RFC 9112 §5.1 ("The field line value does not include that leading or trailing whitespace"); RFC 9110 §5.6.3 (OWS = *( SP / HTAB ))
- Options: none on acceptance (the ABNF allows any amount of SP / HTAB on both sides). Logged because it is the one place where different octets yield the same abstract message.
- Choice: Any amount of SP / HTAB before and after the value is accepted and excluded from the value. No other octet counts as whitespace (not VT, FF, CR, NBSP).
- Rationale: Required by the RFC. Consequence: the proxy's output is the canonical spelling (D-014), not a byte-for-byte copy of the input.
- Spec location: core/src/spec/grammar.rs::wire_field_line; core/src/spec/chars.rs::is_ows
- Status: decided

## D-014: Canonical output spelling
- RFC: RFC 9112 §5.1 ("a single SP preceding the field line value is preferred for consistent readability by humans"); RFC 9110 §5.6.3 ("a sender SHOULD generate the optional whitespace as a single SP"); RFC 9112 §2.3 (intermediaries "MUST send their own HTTP-version in forwarded messages")
- Options: (a) "name: value" for every field (b) as (a) but "name:" with no SP when the value is empty
- Choice: (a). Request-line "method SP target SP HTTP/1.1 CRLF"; each field "name ":" SP value CRLF"; then CRLF. Names and values are emitted as stored.
- Rationale: One rule without a special case. Consequence the user should see: a field with an empty value is emitted as "name: " followed by CRLF, i.e. with one SP before the CRLF. This is valid (the SP is OWS) but it means "no trailing whitespace" holds only for non-empty values. Option (b) removes that at the cost of one case split.
- Spec location: core/src/spec/grammar.rs::serialize_field, serialize_fields, serialize_request_head
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-015: Size limits are part of acceptance
- RFC: RFC 9112 §3 ("HTTP does not place a predefined limit on the length of a request-line ... It is RECOMMENDED that all HTTP senders and recipients support, at a minimum, request-line lengths of 8000 octets."); RFC 9110 §5.4 ("A server that receives a request header field line, field value, or set of fields larger than it wishes to process MUST respond with an appropriate 4xx (Client Error) status code.")
- Options: (a) no limits in the spec, left to the implementation (b) limits are a parameter of acceptance
- Choice: (b). Three limits: octets in the whole head including the final CRLF CRLF; number of field lines; octets in any one line excluding its CRLF. A head over any limit is rejected. (When exactly a doomed partial head is rejected is governed by D-017: at the latest when the buffer reaches max_head_len.) Limits are measured on the received octets. The values are configuration; the spec does not fix them (the RFC's 8000-octet recommendation is for whoever configures them).
- Rationale: Attack class A15; bounded memory.
- Spec location: core/src/spec/limits.rs::Limits, limits_wf, within_limits; core/src/spec/contract.rs::accepts
- Status: decided

## D-016: Rejection carries no reason or status code in M1
- RFC: RFC 9112 §2.2 (SHOULD respond 400), §3 (501 for an over-long method, MUST 414 for an over-long request-target), §5.1 (400); RFC 9110 §5.4 (4xx)
- Options: (a) the outcome distinguishes 400 / 414 / 431 / 501 / 505 (b) a single Reject
- Choice: (b) for M1. Which status code the proxy sends is not specified yet.
- Rationale: The M1 guarantee is about what is accepted. The MUST for 414 is therefore not yet covered and has to be picked up when responses are specified.
- Spec location: core/src/spec/contract.rs::ParseOutcome
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-017: Incomplete does not require earliest-possible rejection
- RFC: none (RFC 9112 §2.2 does not say when a recipient must give up on a partial message)
- Options: (a) exact: Incomplete only if some extension of the buffer can still be accepted (parser must reject at the first doomed octet; outcome fully deterministic) (b) relaxed: Incomplete iff no accepted prefix yet and buffer shorter than max_head_len
- Choice: (b). Decided by the lead when reviewing the spec author's draft, which had (a).
- Rationale: The security-relevant guarantees are unchanged: Complete is sound and unique, Reject is never spurious, and buffering is bounded by max_head_len. (a) only adds promptness of rejection, at the cost of a much larger proof (a viable-prefix automaton with explicit completion witnesses under all three limits). Consequence: Incomplete and Reject can both satisfy the contract for doomed input below the limit; `thm_contract_deterministic` is stated for Complete only.
- Spec location: core/src/spec/contract.rs::parse_request_head_contract; core/src/spec/theorems.rs::thm_contract_deterministic
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW) (say so if you want the exact form (a))

## D-018: Host header requirements are deferred to M3
- RFC: RFC 9112 §3.2 ("A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value.")
- Options: (a) enforce in the M1 head grammar (b) M1 is syntax only; Host presence/uniqueness/validity and absolute-form agreement are enforced in M3 (proxy transformation)
- Choice: (b). Until M3 is done the core accepts heads with zero or several Host fields.
- Rationale: Host handling needs field-name case-insensitivity and target structure, which belong with M3's authority handling. Raised by the adversarial review (m-5).
- Spec location: none yet (M3)
- Status: decided (open obligation for M3)

## D-019: Limits apply to received octets only, not to the canonical output
- RFC: none (RFC 9110 §5.4 / RFC 9112 §3 leave limits to the implementation)
- Options: (a) limits are checked on input only; the canonical spelling may be longer (one SP per field written as `name:value`; later also fields the proxy adds) (b) additionally reject any head whose canonical spelling exceeds the limits (c) emit the received spelling verbatim
- Choice: (a) for M1. Consequence: an accepted head of exactly max_line_len / max_head_len can serialize to a head that a second ironhttp instance with identical limits rejects (fails closed; found by differential testing, pinned by difftest test `ironhttp_canonical_spelling`). The growth is at most one octet per field (stated, not yet proven).
- Rationale: Rejecting is always safe; the downstream sees either a valid head or rejects. (b) would make acceptance depend on the serializer. To be revisited in M3 when the proxy adds Via etc.
- Spec location: core/src/spec/limits.rs::within_limits (input side only)
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-020: A field line without a colon is rejected
- RFC: RFC 9112 §5 (field-line = field-name ":" OWS field-value OWS)
- Options: (a) reject the head (b) ignore the line (nginx does this)
- Choice: (a). It follows from the grammar; recorded because a widely used reference silently drops such lines.
- Rationale: A line that one hop drops and another interprets is a classic desync vector.
- Spec location: core/src/spec/grammar.rs::wire_field_line; proof: adversarial::m1_attacks::lemma_no_colonless_line
- Status: decided

---

# Milestone M2: request message framing

## D-021: Content-Length together with Transfer-Encoding is rejected
- RFC: RFC 9112 §6.3 rule 3 ("If a message is received with both a Transfer-Encoding and a Content-Length header field, the Transfer-Encoding overrides the Content-Length. Such a message might indicate an attempt to perform request smuggling ... and ought to be handled as an error."); §6.1 ("A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone.")
- Options: (a) Transfer-Encoding wins, Content-Length removed before forwarding (b) reject
- Choice: (b). Any Transfer-Encoding field line together with any Content-Length field line gives `Framing::Invalid`, whatever the values and the order, also when the two would agree.
- Rationale: Attack classes A01, A02. The RFC allows rejecting and calls the message an error.
- Spec location: core/src/spec/framing.rs::request_framing; theorems_m2.rs::thm_framing_te_and_cl_invalid; sanity_m2.rs::neg_cl_and_te
- Status: decided

## D-022: Transfer-Encoding must be exactly one field line with the value "chunked"
- RFC: RFC 9112 §6.1 (Transfer-Encoding = #transfer-coding; "Transfer-Encoding: gzip, chunked" is the RFC's own example); §6.3 rule 4 ("If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding ... the server MUST respond with the 400"); §6.1 ("A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501"); §7 ("All transfer-coding names are case-insensitive"); §7.1 ("The chunked coding does not define any parameters. Their presence SHOULD be treated as an error."); RFC 9110 §5.3 (several field lines with one name are equivalent to one comma-separated line)
- Options: (a) parse the #transfer-coding list over all Transfer-Encoding lines, accept when chunked is last, decode the other codings (b) as (a) but accept only lists that consist of `chunked` once (c) exactly one field line whose whole value is the seven octets `chunked` in any ASCII letter case
- Choice: (c). Rejected: other codings (`gzip`, `identity`), every comma list including the RFC-legal `gzip, chunked` and the degenerate `chunked,` / `, chunked` (which the `#rule` of RFC 9110 §5.6.1 lets a recipient read as `chunked`), two Transfer-Encoding lines (also two identical `chunked` lines), parameters (`chunked;q=1`), quotes, inner whitespace, obs-text (so no Unicode case folding: only A-Z are folded), the empty value. Accepted: `chunked`, `Chunked`, `CHUNKED`, with any OWS around it (stripped by M1, D-013).
- Rationale: Attack classes A03 to A06. The proxy implements no coding other than chunked, and list handling is where recipients disagree. Consequence: a client that sends `Transfer-Encoding: gzip, chunked` (legal, rare in requests) is refused.
- Spec location: core/src/spec/framing.rs::request_framing, eq_ignore_case, coding_chunked; theorems_m2.rs::thm_framing_chunked_iff, thm_framing_te_not_chunked_invalid, thm_framing_duplicate_te_invalid
- Status: decided

## D-023: Framing field names are matched by ASCII case-insensitive equality only; near-miss names are ordinary fields
- RFC: RFC 9110 §5.1 ("Field names are case-insensitive")
- Options: (a) exact match up to ASCII case; any other name is an unrelated field (b) additionally reject heads that contain a name a lenient recipient might take for a framing field (`Transfer_Encoding`, `Content_Length`, ...)
- Choice: (a) in M2. `Transfer_Encoding: chunked` (corpus A04/14) is an unknown field: M2 frames that request by its Content-Length or as NoBody. (`Transfer-Encoding : chunked` and names containing VT/NUL/obs-text never reach M2: M1 rejects them.)
- Rationale: The RFC defines the name exactly. Whether such fields may be forwarded is a question about the proxy's output, which is M3. Risk until then: a back-end that maps `_` to `-` (CGI-style) would see a framing field the proxy did not (see UNSURE U2 in docs/M2_SPEC_NOTES.md).
- Spec location: core/src/spec/framing.rs::ascii_lower, eq_ignore_case, is_te_field, is_cl_field, field_values
- Status: superseded by D-039

## D-024: Two Content-Length field lines are rejected, even with equal values
- RFC: RFC 9112 §6.3 rule 5 (invalid Content-Length is an unrecoverable error "unless the field value can be successfully parsed as a comma-separated list ..., all values in the list are valid, and all values in the list are the same"); RFC 9110 §8.6 ("a recipient of a Content-Length header field value consisting of the same decimal value repeated as a comma-separated list ... MAY either reject the message as invalid or replace that invalid field value with a single instance")
- Options: (a) collapse duplicates with equal values (b) reject any head with more than one Content-Length line
- Choice: (b).
- Rationale: Attack class A07. The RFC allows rejecting.
- Spec location: core/src/spec/framing.rs::request_framing (`cl.len() == 1`); theorems_m2.rs::thm_framing_duplicate_cl_invalid; sanity_m2.rs::neg_duplicates
- Status: decided

## D-025: Content-Length value is DIGIT octets only; comma lists rejected
- RFC: RFC 9110 §8.6 (Content-Length = 1*DIGIT); same MAY as D-024 for `42, 42`
- Options: (a) accept a list of identical numbers (b) 1*DIGIT only
- Choice: (b). No sign (`+5`, `-0`), no whitespace inside (`5 5`), no comma (`5, 5`, `,5`), no hex (`0x5`), no `5.0`, `5e0`, `5abc`, no non-ASCII digits, not empty.
- Rationale: Attack classes A07, A08.
- Spec location: core/src/spec/framing.rs::is_content_length_value; theorems_m2.rs::thm_framing_bad_cl_invalid; sanity_m2.rs::neg_cl_malformed
- Status: decided

## D-026: Content-Length with a leading zero is rejected
- RFC: RFC 9110 §8.6 (Content-Length = 1*DIGIT; "Any Content-Length field value greater than or equal to zero is valid.")
- Options: (a) the ABNF: `05`, `010`, `000` are valid and mean 5, 10, 0 (b) canonical decimal only: the value zero is the one octet `0`, every other value starts with `1`..`9`
- Choice: (b). This is STRICTER THAN THE RFC GRAMMAR: `Content-Length: 05` is a valid field value per RFC 9110 and is rejected here.
- Rationale: Lead's preference; corpus A08/05, A08/06 (a recipient that reads a leading zero as octal sees 8 where another sees 10). Consequence: a conforming client that pads its Content-Length is refused. None is known to do so.
- Spec location: core/src/spec/framing.rs::is_content_length_value (third clause)
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW)

## D-027: One content limit for both framings; no separate chunk-size limit
- RFC: RFC 9110 §8.6 ("a recipient MUST anticipate potentially large decimal numerals and prevent parsing errors due to integer conversion overflows"); RFC 9112 §7.1 ("recipients MUST anticipate potentially large hexadecimal numerals and prevent parsing errors due to integer conversion overflows")
- Options: (a) `max_content_length` for Content-Length and a separate `max_chunk_size`, chunked content unbounded in total (b) one limit `max_content_length` (a u64) on the content length: the Content-Length value, or the sum of all chunk sizes
- Choice: (b). A Content-Length above the limit gives `Framing::Invalid`. A chunked body whose content exceeds the limit is not accepted. Every chunk-size is therefore at most `max_content_length`, fits a u64, and (having no leading zeros, D-030) has at most 16 hex digits.
- Rationale: Attack classes A08 (overflow), A13. One number bounds the body under either framing; a separate chunk limit would add nothing that buffering needs (chunk-data is streamed, not buffered). This departs from the lead's brief, which listed `max_chunk_size`.
- Spec location: core/src/spec/body_limits.rs::BodyLimits; framing.rs::request_framing; chunked.rs::wire_chunked_body; theorems_m2.rs::thm_chunk_size_line_strict
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (deviation from the brief)

## D-028: Chunk extensions are rejected
- RFC: RFC 9112 §7.1.1 (chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] ); "A recipient MUST ignore unrecognized chunk extensions.")
- Options: (a) parse and ignore extensions (b) parse, ignore, with a length limit (c) no extension: the chunk-size is followed directly by CRLF
- Choice: (c). This DEVIATES FROM A MUST-LEVEL RECIPIENT REQUIREMENT: a body with any chunk extension (`5;ext=1`, `5;`, `0;ext`) is legal HTTP and is rejected here.
- Rationale: Attack class A14; the 2025 chunk-extension desync family comes from recipients disagreeing on how an extension ends. Extensions are rare in practice (the RFC: "generally limited to specialized HTTP services"). Consequence: such a client cannot use the proxy.
- Spec location: core/src/spec/chunked.rs::wire_chunks, last_chunk; theorems_m2.rs::thm_chunk_size_line_strict; sanity_m2.rs::neg_chunk_extension
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW)

## D-029: CRLF only in chunk framing
- RFC: RFC 9112 §7.1 (chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF); RFC 9112 §2.2 allows a recipient to accept a bare LF only for "the start-line and fields"
- Options: (a) accept bare LF after chunk-size / chunk-data / last-chunk (b) CRLF only
- Choice: (b). After the size digits comes CR LF; after chunk-data comes CR LF; the body ends with CR LF. Trailer lines follow M1 (D-003, D-004).
- Rationale: Attack class A11 (chunk framing part). Nothing in the RFC permits the lenient reading here.
- Spec location: core/src/spec/chunked.rs::wire_chunks, last_chunk, wire_chunked_body; theorems_m2.rs::thm_chunked_structure, thm_chunk_size_line_strict; sanity_m2.rs::neg_chunk_bare_lf
- Status: decided

## D-030: chunk-size has no leading zeros; last-chunk is the single digit "0"; no whitespace
- RFC: RFC 9112 §7.1 (chunk-size = 1*HEXDIG; last-chunk = 1*("0") [ chunk-ext ] CRLF); RFC 5234 B.1 (HEXDIG) with RFC 9110 §2.1 ("HEXDIG (hexadecimal 0-9/A-F/a-f)")
- Options: (a) the ABNF: any number of leading zeros, `000` as last-chunk (b) canonical: first digit of a chunk-size is not `0`; last-chunk is exactly `0`
- Choice: (b). STRICTER THAN THE RFC GRAMMAR: `005` as a size and `00` as last-chunk are valid per the ABNF and rejected here. Hex digits are accepted in either letter case. No SP/HTAB before or after the size (the ABNF has none either; BWS exists only inside chunk-ext).
- Rationale: Attack class A13 (sample 07: digit-count-limited parsers truncate a long zero-padded size). With no leading zeros the number of digits is bounded by the value, so a decoder needs no separate line-length limit.
- Spec location: core/src/spec/chunked.rs::is_chunk_size, last_chunk; sanity_m2.rs::neg_chunk_size_leading_zero
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-031: Trailer fields are parsed strictly and exposed; what happens to them is M3
- RFC: RFC 9112 §7.1.2 (trailer-section = *( field-line CRLF ); "A recipient that removes the chunked coding from a message MAY selectively retain or discard the received trailer fields."); RFC 9110 §6.5.1 ("A sender MUST NOT generate a trailer field unless the sender knows the corresponding header field name's definition permits the field to be sent in trailers."; "A recipient MUST NOT merge a trailer field into a header section unless ...")
- Options: (a) skip the trailer section up to the empty line without parsing (b) parse with the M1 field-line grammar, reject if malformed, expose the fields (c) as (b) and also reject forbidden names (Content-Length, Transfer-Encoding, Host, ...) in M2
- Choice: (b). The trailer section must be `wire_field_lines` exactly as in a head (D-003 to D-006, D-010, D-012, D-020 apply), within `max_trailer_len` / `max_trailer_fields`. The trailers are part of the abstract `Request`. M2 gives them no meaning and never merges them into the head. Trailers named Content-Length / Transfer-Encoding / Host (corpus A18/07 to 09) are accepted by M2 as trailer fields; they do not affect framing.
- Rationale: Attack class A18. Whether trailers are forwarded, filtered or dropped is a statement about the proxy's output (M3).
- Spec location: core/src/spec/chunked.rs::wire_chunked_body; request.rs::Request; theorems_m2.rs::thm_trailers_valid, thm_chunked_structure; sanity_m2.rs::neg_malformed_trailer
- Status: decided (open obligation for M3: forbidden trailer names)

## D-032: Canonical chunk spelling
- RFC: RFC 9112 §7.1 (chunk, last-chunk); no SHOULD on spelling
- Options: letter case of hex digits (a) lower (b) upper; empty piece (c) emits a zero-size chunk (d) emits nothing
- Choice: (a) and (d). `serialize_chunk(data)` = size in lower-case hex without leading zeros, CRLF, data, CRLF; for empty data it is the empty string, because a zero-size chunk is the last-chunk and would end the body. `serialize_last_chunk(trailers)` = `0` CRLF, each trailer as `name: value` CRLF (D-014), CRLF. Content may be cut into pieces in any way; each non-empty piece is one chunk.
- Rationale: One spelling; the empty-piece rule makes the serializer safe on every input (lesson of M1 review M-2). As in D-014/D-019 the canonical trailer section can be longer than the received one (one SP per field).
- Spec location: core/src/spec/chunked.rs::hex_digits, serialize_chunk, serialize_chunks, serialize_last_chunk; request.rs::serialize_body
- Status: decided

## D-033: Body limits are part of acceptance
- RFC: RFC 9112 §7.1.1 ("A server ought to limit the total length of chunk extensions ... in the same way that it applies length limitations and timeouts for other parts of a message, and generate an appropriate 4xx"); RFC 9110 §5.4 (4xx for fields larger than the server wishes to process)
- Options: (a) limits left to the implementation (b) limits are a parameter of the relations
- Choice: (b), as D-015. `BodyLimits`: `max_content_length` (D-027), `max_trailer_len` (octets after the `0 CRLF` line: trailer section plus the final CRLF, measured on received octets), `max_trailer_fields`. `body_limits_wf`: `max_trailer_len >= 2`. No separate limit on a trailer line (the section limit bounds it).
- Rationale: Bounded memory: the only thing a decoder must hold contiguously is the trailer section.
- Spec location: core/src/spec/body_limits.rs; chunked.rs::wire_chunked_body; sanity_m2.rs::pos_min_chunked_body
- Status: decided

## D-034: Decoder contract: rejection need not be prompt; waiting is bounded
- RFC: none
- Options: (a) NeedMore only while some continuation can still be accepted (b) NeedMore whenever the decoder has not run past the end of a body and its data so far is committed; if it consumed nothing it must really be waiting and the input must be shorter than `max_trailer_len`
- Choice: (b), following D-017. Done is exact and unique; Reject is never spurious; a step that consumes nothing is only allowed below `max_trailer_len` octets of input.
- Rationale: Same trade-off as D-017. Consequence: on input that can no longer become a body the decoder may keep answering NeedMore while it consumes; the clause "data handed out is a prefix of every completion's content" is then vacuous (no completion exists), so data handed out after the stream became invalid is not constrained by the contract (UNSURE U5).
- Spec location: core/src/spec/body_contract.rs::decode_step_contract, data_is_committed
- Status: superseded by D-040

## D-035: Request framing ignores the method
- RFC: RFC 9112 §6 ("Request message framing is independent of method semantics."); §6.3 rule 7 and the Note ("Request messages are never close-delimited"); RFC 9112 §6.3 ("A server MAY reject a request that contains a message body but not a Content-Length by responding with 411")
- Options: (a) reject bodies on GET / HEAD / DELETE / OPTIONS / TRACE, require a length on POST (b) method-independent
- Choice: (b) in M2. `GET` with `Content-Length: 5` has a 5-octet body; `POST` with no framing field has no body and the next octet starts the next request. Chunked requests are not answered with 411.
- Rationale: Required by §6. Attack class A17 is about what the proxy forwards (M3: explicit framing or reject), not about how the request is delimited.
- Spec location: core/src/spec/framing.rs::request_framing; theorems_m2.rs::thm_framing_method_independent
- Status: decided (open obligation for M3)

## D-036: Form of the exec contracts
- RFC: none (M1 adversarial review, finding M-1: the link from exec results to the spec must be inside the frozen spec)
- Options: (a) contract predicates only, exec signatures in the implementer's files (b) exec result types and views in spec/, contracts as predicates (c) as (b), and the exec interfaces declared as traits in spec/ so their requires/ensures are frozen too
- Choice: (c) for the framing function (`FramingDecision`), (b) for the decoder: its required signature is written as a comment next to `decode_step_ok`. A `BodyDecoder` trait was written and works, but its presence makes the unrelated M1 proof `proofs::lines::lemma_field_line_unique` exceed its resource limit when its module is verified as a whole (the proof passes alone; details in docs/M2_SPEC_NOTES.md U1). The trait text is kept in the notes for when that proof is hardened.
- Rationale: Freeze as much of the exec/spec link as possible without touching files the spec author does not own.
- Spec location: core/src/spec/body_contract.rs::FramingExec, FramingDecision, StepResult, StepStatus, decode_step_ok
- Status: superseded by D-038 (decoder trait); the rest stands

## D-037: End of stream and use after the end are obligations of the caller
- RFC: RFC 9112 §8 ("A message body that uses the chunked transfer coding is incomplete if the zero-sized chunk that terminates the encoding has not been received. A message that uses a valid Content-Length is incomplete if the size of the message body received (in octets) is less than the value given by Content-Length."); §6.3 rule 6 ("the recipient MUST consider the message to be incomplete and close the connection")
- Options: (a) model end-of-stream as a decoder input (b) leave it to the caller and state the obligation
- Choice: (b) in M2. If the stream ends while the last answer was NeedMore, the request is incomplete: it must never be treated as complete, and the connection is closed. After Reject no later octet of the connection is parsed. Unconsumed octets are presented again in front of newer ones.
- Rationale: M1 review m-6. These are properties of the loop that drives the decoder (M3 state machine / M5 shell); M3 must state them.
- Spec location: core/src/spec/body_contract.rs (doc comment of `BodyDecoder`)
- Status: decided (open obligation for M3/M5)

## D-038: The decoder contract IS frozen as a trait (supersedes the form chosen in D-036)
- RFC: none (project structure)
- Options: (a) decoder obligation as a predicate plus a signature in a comment (D-036; the requires/ensures then sit outside the freeze) (b) a `BodyDecoder` trait in spec/body_contract.rs
- Choice: (b), applied by the lead at review. The M1 proof `proofs::lines::lemma_field_line_unique` that became unstable (rlimit) when the trait is present is to be hardened by the M2 prover; it is proof engineering, not a spec issue.
- Rationale: M1 adversarial finding M-1: contracts outside the frozen spec can be weakened silently.
- Spec location: core/src/spec/body_contract.rs::BodyDecoder
- Status: decided

## D-039: A head with a look-alike framing field name is rejected (supersedes D-023)
- RFC: RFC 9110 §5.1 (field-name = token; "Field names are case-insensitive"). The RFC makes `Transfer_Encoding` a different, unknown field.
- Options: (a) D-023: such names are ordinary fields; whether they may be forwarded is left to M3 (b) `request_framing` is Invalid when any field name is not Content-Length / Transfer-Encoding but becomes one of them after ASCII lower-casing and reading `_` as `-`
- Choice: (b), on the lead's instruction after M2 adversarial review M-2. Examples rejected: `Transfer_Encoding`, `transfer_encoding`, `Content_Length`, `CONTENT_LENGTH`. Not affected: `X-Transfer-Encoding`, `Content-Length-Hint` (different length), and the real names in any letter case. STRICTER THAN THE RFC: a request carrying such a field is legal HTTP.
- Rationale: Gateways in the CGI tradition (CGI, WSGI, PHP, some nginx/Apache configurations) map `-` and `_` to the same variable, so a back-end may read the look-alike as the framing field (corpus A04/14). The review proved `_`/`-` is the only near-miss family that passes M1 (names with whitespace, control octets or obs-text do not). Still open, M3 OBLIGATION: `Connection: Transfer-Encoding` / `Connection: Content-Length` (RFC 9110 §7.6.1: a conforming next hop deletes the nominated field) must be rejected or the nomination removed before forwarding.
- Spec location: core/src/spec/framing.rs::fold_name_octet, eq_folded, is_framing_lookalike, has_framing_lookalike, request_framing; theorems_m2.rs::thm_framing_lookalike_invalid; sanity_m2.rs::neg_framing_lookalike
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (stricter than the RFC; M3 obligation for the Connection case)

## D-040: Decoder contract: consumed octets must stay completable (supersedes D-034)
- RFC: none
- Options: (a) D-034: NeedMore only requires "not past the end" and "data committed", both vacuous once no completion exists (b) NeedMore additionally requires `can_still_complete`: some continuation of the consumed octets is a complete, accepted body (c) fully prompt: also the offered but unconsumed octets must be completable
- Choice: (b), on the lead's instruction after M2 adversarial review M-1. A decoder may not consume an octet that makes the body impossible; it answers Reject (consuming nothing) instead. With `data_is_committed` the data handed out is always the start of the content of a real accepted body, so it never exceeds `max_content_length` (a chunk-size that would exceed the limit must be rejected at the size line, before any of its data is handed out). Unchanged from D-034: octets offered but not consumed may be hopeless without immediate rejection; a step that consumes nothing is only allowed while there is no complete body in what it was shown and the input is shorter than `max_trailer_len`.
- Rationale: Review witnesses `witness_doomed_step_unconstrained`, `witness_u5_arbitrary_data`, `witness_content_limit_not_enforced` were all valid steps under D-034. Cost: the implementer shows a completion witness for every NeedMore answer.
- Spec location: core/src/spec/body_contract.rs::can_still_complete, decode_step_contract; sanity_m2.rs::neg_contract_content_limit, pos_contract_need_more
- Status: decided

## D-041: After Invalid framing or a decoder Reject nothing more is read from the connection
- RFC: RFC 9112 §6.1 ("Regardless, the server MUST close the connection after responding to such a request to avoid the potential attacks."); §6.3 rule 4 ("the server MUST respond with the 400 (Bad Request) status code and then close the connection"); §6.3 rule 5 ("the server MUST respond with a 400 (Bad Request) status code and then close the connection")
- Options: none (MUST). Logged because the M2 spec describes one request, not a connection.
- Choice: Caller obligation, frozen as text in body_contract.rs next to D-037: after `Framing::Invalid` for a head, or after a decoder Reject, no further octet of that connection is interpreted as a request or a body, and the connection is closed. To be discharged, as a theorem, by the M3/M4 connection state machine.
- Rationale: M2 adversarial review M-3. Without it "Invalid" could be followed by parsing the next octets as a new request, which is the smuggling scenario itself.
- Spec location: core/src/spec/body_contract.rs (doc comment of `BodyDecoder`)
- Status: decided (open obligation for M3/M4)

## D-042: The exec body serializer has frozen preconditions
- RFC: none (M1 review M-2, M2 review M-5)
- Options: (a) serializer signatures left to the implementer (b) a trait in spec/ with `requires`
- Choice: (b). `BodySerializer::serialize_chunk_exec` appends `serialize_chunk(data)`; `serialize_last_chunk_exec` requires every trailer span to be well-formed and to denote a `valid_field`, and appends `serialize_last_chunk`. At spec level `thm_serialize_body_correct` states exactly when `serialize_body` is a body of its framing (`body_parts_fit`: for ContentLength(n) the pieces hold exactly n octets and there are no trailers; for Chunked the content is within the limit and the trailers are valid and fit). ContentLength content is emitted verbatim by the caller; that the number of octets emitted equals the announced length is an M3 obligation.
- Rationale: On an invalid trailer the spec spelling can end the body early (review witness `witness_serialize_trailer_injection`); six octets are no ContentLength(5) body (`witness_serialize_cl_length_mismatch`).
- Spec location: core/src/spec/body_contract.rs::BodySerializer; theorems_m2.rs::body_parts_fit, thm_serialize_body_correct
- Status: decided

## D-043: Rewriting the head when a chunked body is re-encoded is M3
- RFC: RFC 9112 §7.1.3 ("Content-Length := length; Remove "chunked" from Transfer-Encoding")
- Options: (a) forward chunked as chunked (b) buffer and forward with Content-Length
- Choice: not decided in M2. M2 only defines the body spellings. M3 OBLIGATION: the forwarded head announces exactly the framing of the forwarded body.
- Rationale: It is a statement about the proxy's output.
- Spec location: none yet (M3); core/src/spec/request.rs::serialize_body
- Status: decided (open obligation for M3)

## D-044: 411 (Length Required) is not used
- RFC: RFC 9112 §6.3 ("A server MAY reject a request that contains a message body but not a Content-Length by responding with 411 (Length Required).")
- Options: (a) refuse chunked requests with 411 (b) accept chunked requests
- Choice: (b). A request with neither field has no body (rule 7), whatever its method.
- Rationale: Chunked is mandatory to parse (§6.1); refusing it adds nothing to safety.
- Spec location: core/src/spec/framing.rs::request_framing
- Status: decided

## D-045: Unknown transfer coding: no status code chosen in M2
- RFC: RFC 9112 §6.1 ("A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented).") versus §6.3 rule 4 (400 when chunked is not the final coding)
- Options: (a) distinguish 501 from 400 in `Framing` (b) one `Invalid`
- Choice: (b), as D-016. Status codes are specified with responses (M4/M5). HTTP/1.0 messages with Transfer-Encoding (§6.1) cannot occur: only HTTP/1.1 heads are accepted (D-007).
- Rationale: The M2 guarantee is about what is accepted.
- Spec location: core/src/spec/framing.rs::Framing
- Status: decided (open obligation for M4/M5)

## D-046: CONNECT and Upgrade are out of scope of M2
- RFC: RFC 9112 §6.3 rule 2 (a 2xx response to CONNECT turns the connection into a tunnel); RFC 9110 §7.8 (Upgrade), §9.3.6 (CONNECT)
- Options: (a) special-case them in framing (b) frame them like any request; M3 decides whether to refuse them or to tunnel
- Choice: (b). M2 frames a CONNECT request like any other. M3 OBLIGATION: refuse CONNECT and Upgrade, or specify tunnelling; until then no octet after such a request may be treated as anything but HTTP requests.
- Rationale: Request framing is method-independent (D-035); what follows a successful CONNECT depends on the response.
- Spec location: none yet (M3)
- Status: decided (open obligation for M3)

## D-047: A message with an incorrect or duplicated Content-Length is never forwarded
- RFC: RFC 9110 §8.6 ("a sender MUST NOT forward a message with a Content-Length header field value that is known to be incorrect"; "a sender MUST NOT forward a message with a Content-Length header field value that does not match the ABNF above")
- Options: none (MUST)
- Choice: Follows from rejection: a head with a duplicated, listed or non-canonical Content-Length is Invalid (D-024 to D-026) and nothing of it is forwarded (D-041); an accepted ContentLength(n) body is exactly n octets (`thm_a17_request_end`). That the forwarded head carries the right value is M3.
- Rationale: Recorded for completeness (review m-5).
- Spec location: core/src/spec/framing.rs::request_framing; theorems_m2.rs::thm_a17_request_end
- Status: decided (open obligation for M3)

## D-048: `TE: trailers` and forbidden trailer names are M3
- RFC: RFC 9110 §6.5.1 ("The presence of the keyword "trailers" in the TE header field ... indicates that the client is willing to accept trailer fields"; "A sender MUST NOT generate a trailer field unless ... permits the field to be sent in trailers"); RFC 9110 §10.1.4 (TE)
- Options: (a) interpret TE and filter trailer names in M2 (b) M3
- Choice: (b). M2 gives the `TE` request field no meaning (it is not Transfer-Encoding and not a look-alike) and exposes request trailers unfiltered (D-031). M3 OBLIGATION: decide whether request trailers are forwarded, and never forward framing or routing fields as trailers.
- Rationale: Statements about the proxy's output.
- Spec location: none yet (M3)
- Status: decided (open obligation for M3)

---

# Milestone M3: proxy transformation and the no-smuggling theorem

## D-049: Only origin-form and a restricted absolute-form are accepted; the proxy always emits origin-form (refines D-009)
- RFC: RFC 9112 §3.2 ("request-target = origin-form / absolute-form / authority-form / asterisk-form"; "Recipients of an invalid request-line SHOULD respond with either a 400 (Bad Request) error or a 301 (Moved Permanently) redirect"); §3.2.1 ("origin-form = absolute-path [ "?" query ]"; "If the target URI's path component is empty, the client MUST send "/" as the path"); §3.2.2 ("absolute-form = absolute-URI"; "A server MUST accept the absolute-form in requests"); §3.2.3 (authority-form "is only used for CONNECT requests"); §3.2.4 (asterisk-form "is only used for a server-wide OPTIONS request"); RFC 9110 §4.1 ("absolute-path = 1*( "/" segment )"), §4.2.1 ("http-URI = "http" "://" authority path-abempty [ "?" query ]"), §7.7 ("A proxy MUST NOT modify the "absolute-path" and "query" parts of the received target URI ... except as required by that forwarding protocol"); RFC 3986 §2.1 (pct-encoded), §3.3 (pchar, segment, path-abempty), §3.4 (query)
- Options: (a) the full RFC 3986 grammar for all four forms (b) origin-form exactly as the ABNF, absolute-form restricted to lower-case "http://" + the D-050 authority + path-abempty [ "?" query ], authority-form and asterisk-form rejected (c) as (b) and also reject origin-form starting with "//"
- Choice: (b). The path and query octets are exactly pchar / "/" / "?" (unreserved, sub-delims, ":", "@", "/", "?", and "%" only as the start of "%" HEXDIG HEXDIG); everything else (SP, "#", DQUOTE, "<", ">", "\", "^", "`", "{", "|", "}", obs-text, a bare "%") is rejected. Scheme "HTTP://" (upper case, legal per RFC 3986 §3.1) and "https://" are rejected. The emitted target is always origin-form: unchanged for origin-form, the path and query for absolute-form, with "/" put in front when the path is empty. An origin-form like "//x" is RFC-valid and accepted (see U-7).
- Rationale: Closes D-009 before anything is forwarded. Asterisk-form and authority-form need method-specific handling (OPTIONS *, CONNECT) that is out of scope (D-058). Emitting only origin-form means the upstream never has to choose between target authority and Host.
- Spec location: core/src/spec/target.rs::is_path_query_octet, pct_encoded_at, is_path_query, is_origin_form, is_absolute_form, origin_target; transform.rs::request_acceptable; theorems_m3.rs::thm_transform_valid; sanity_m3.rs::pos_absolute_form, neg_asterisk, neg_a16_host_mismatch
- Status: decided (user-approved 2026-11-20) for the forms; the path/query octet set is amended by D-103 (all VCHAR except "#"; "%" only as pct-encoded). Still stricter than the RFC: upper-case scheme, https absolute-form and the two other forms are refused.
- Amended by D-103 (2026-11-20, client compatibility): the octets "[", "]", "{", "}", "|", "^", "`", DQUOTE, "<", ">", "\" are now accepted in path and query.

## D-050: A deliberately small authority grammar for absolute-form and Host
- RFC: RFC 3986 §3.2 ("authority = [ userinfo "@" ] host [ ":" port ]"), §3.2.2 ("host = IP-literal / IPv4address / reg-name"; "reg-name = *( unreserved / pct-encoded / sub-delims )"), §3.2.3 ("port = *DIGIT"); RFC 9110 §7.2 ("Host = uri-host [ ":" port ]"), §4.2.1 ("A sender MUST NOT generate an "http" URI with an empty host identifier. A recipient that processes such a URI reference MUST reject it as invalid."), §4.2.4 ("a recipient SHOULD parse for userinfo and treat its presence as an error")
- Options: (a) the RFC 3986 authority (b) host = 1*( ALPHA / DIGIT / "-" / "." ), optional ":" 1*DIGIT
- Choice: (b). Rejected: userinfo ("u@a"), IP-literal ("[::1]"), "_" and other unreserved/sub-delims in a reg-name, pct-encoded, an empty host, an empty port ("a:"), more than one ":". IPv4 addresses ("10.0.0.1") are accepted (they match the reg-name subset). No length limit beyond the head limits.
- Rationale: The authority is routing data (RFC 9110 §7.2: "a frequent target for malware"). A small grammar leaves no room for parser differentials (userinfo confusion, percent-decoding, IPv6 zone ids).
- Spec location: core/src/spec/target.rs::is_authority; sanity_m3.rs::neg_bad_host_value
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW) (IPv6 literals and host names with "_" are refused)

## D-051: Exactly one valid Host; absolute-form authority must equal Host; Host forwarded unchanged (closes D-018, A16)
- RFC: RFC 9112 §3.2 ("A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value."; "If the target URI includes an authority component, then a client MUST send a field value for Host that is identical to that authority component"); §3.2.2 ("When a proxy receives a request with an absolute-form of request-target, the proxy MUST ignore the received Host header field (if any) and instead replace it with the host information of the request-target. A proxy that forwards such a request MUST generate a new Host field value based on the received request-target rather than forward the received Host field value."); RFC 3986 §3.2.2 ("Although host is case-insensitive")
- Options: for absolute-form: (a) ignore Host and replace it with the target authority (RFC) (b) reject unless Host equals the authority up to ASCII case, and then forward the received Host line
- Choice: Host lines are found by case-insensitive name (as Content-Length). Missing, duplicated (even with equal values) or invalid (D-050) Host: reject. Absolute-form: (b). The forwarded Host is the received Host line, name and value as received, at its received position. "a" vs "a:80" is a mismatch (no port normalisation).
- Rationale: A16: a client that sends a Host different from its target is either broken or attacking a component that routes on one and authorises on the other; rejecting removes the question. Deviation from the letter of §3.2.2: we do not "ignore" Host, we reject on disagreement; when they agree up to case the forwarded value can differ from the target authority only in letter case.
- Spec location: core/src/spec/transform.rs::request_acceptable (Host lines), target.rs::abs_authority; theorems_m3.rs::thm_transform_clean (exactly the received single Host line); sanity_m3.rs::neg_no_host, neg_two_hosts, neg_bad_host_value, neg_a16_host_mismatch, pos_absolute_form
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW) (reject instead of replace)

## D-052: Connection is parsed as a list; empty elements are ignored; anything else than tokens is rejected
- RFC: RFC 9110 §7.6.1 ("Connection = #connection-option"; "connection-option = token"; "Connection options are case-insensitive."; "Intermediaries MUST parse a received Connection header field before a message is forwarded"); §5.6.1.2 ("a recipient MUST accept lists that satisfy the following syntax: #element => [ element ] *( OWS "," OWS [ element ] )"; "Empty elements do not contribute to the count of elements present.")
- Options: (a) reject empty elements (sender syntax) (b) accept and ignore empty elements (recipient syntax, a MUST)
- Choice: (b). Every Connection line value is cut at every ",", each piece stripped of OWS; a piece that is neither empty nor a token (e.g. contains SP inside, a quote, "/") rejects the request. Options from all Connection lines are taken together, in order. No bound on the number of empty elements other than the line limit.
- Rationale: Accepting empty elements is required and harmless (commas cannot occur in a token). A non-token element would be read differently by different recipients.
- Spec location: core/src/spec/transform.rs::comma_pos, list_items, trim_ows, list_elements, elements_of, conn_options, connection_ok; sanity_m3.rs::lemma_close_xfoo, pos_connection_nominates
- Status: decided

## D-053: A Connection option naming Content-Length, Transfer-Encoding, Host or Via (or a look-alike) rejects the request (closes the D-039 obligation)
- RFC: RFC 9110 §7.6.1 ("for each connection-option in this field, remove any header or trailer field(s) from the message with the same name as the connection-option"; "A sender MUST NOT send a connection option corresponding to a field that is intended for all recipients of the content.")
- Options: (a) remove the nominated fields like any other (b) reject when the option names a field that framing or routing depends on, or a field the proxy generates
- Choice: (b). Refused options, compared with ASCII case folding AND "_" read as "-" (D-039): content-length, transfer-encoding, host, via. Example: "Connection: Transfer-Encoding", "Connection: content_length", "Connection: Host". Any other option removes the fields of that name.
- Rationale: If the proxy forwarded "Connection: Content-Length" a conforming next hop would delete the framing field (smuggling); the proxy removes Connection, but nominating these fields is a sender error with no legitimate use (§7.6.1 MUST NOT). Via is included so that the proxy's own Via line is never a field the client asked to delete; that gives `thm_transform_clean` its plain form.
- Spec location: core/src/spec/transform.rs::refused_option, connection_ok; sanity_m3.rs::neg_connection_te, neg_connection_cl, neg_connection_host, neg_connection_te_lookalike
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (stricter than the RFC)

## D-054: Fixed set of fields removed whether nominated or not
- RFC: RFC 9110 §7.6.1 ("then remove the Connection header field itself"; "intermediaries SHOULD remove or replace fields that are known to require removal before forwarding, whether or not they appear as a connection-option, after applying those fields' semantics. This includes but is not limited to: Proxy-Connection ..., Keep-Alive ..., TE ..., Transfer-Encoding ..., Upgrade"); §10.1.4 ("A sender of TE MUST also send a "TE" connection option"); §7.8 ("A sender of Upgrade MUST also send an "Upgrade" connection option"; "A server MAY ignore a received Upgrade header field"); §11.7.1 (Proxy-Authenticate "applies only to the next outbound client"); §11.7.2 ("the Proxy-Authorization header field is consumed by the first inbound proxy that was expecting to receive credentials. A proxy MAY relay the credentials ..."); §6.6.2 (Trailer)
- Options: per field: forward / remove / reject
- Choice: removed (names compared case-insensitively): Connection, Keep-Alive, Proxy-Connection, TE, Transfer-Encoding (replaced, D-055), Upgrade (the proxy never switches protocols; closes the Upgrade half of D-046), Proxy-Authenticate (a response field), Proxy-Authorization (ironhttp does not authenticate and does not relay credentials), Trailer (no trailer section is forwarded, D-057). Content-Length is also removed (replaced, D-055). Every other field is forwarded unchanged, in the received order.
- Rationale: The listed fields are about the client connection; TE: trailers is moot because trailers are dropped (closes the TE half of D-048).
- Spec location: core/src/spec/transform.rs::is_hop_by_hop_name, dropped_field, kept_fields; theorems_m3.rs::thm_transform_clean; sanity_m3.rs::pos_connection_nominates, pos_post_chunked
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (dropping Proxy-Authorization and Trailer)

## D-055: The forwarded head carries exactly one canonical framing field (closes D-043, D-047, D-035/A17 forwarding half)
- RFC: RFC 9112 §7.1.3 ("Content-Length := length; Remove "chunked" from Transfer-Encoding"); §6.1 ("Any recipient along the request/response chain MAY decode the received transfer coding(s) or apply additional transfer coding(s) to the message body, assuming that corresponding changes are made to the Transfer-Encoding field value."); §6.2 ("A sender MUST NOT send a Content-Length header field in any message that contains a Transfer-Encoding header field."); RFC 9110 §8.6 ("a sender MUST NOT forward a message with a Content-Length header field value that is known to be incorrect")
- Options: (a) forward the received framing lines (b) remove all received Content-Length and Transfer-Encoding lines and emit one canonical line for `request_framing` (c) buffer chunked bodies and forward them with Content-Length
- Choice: (b). NoBody: no framing line. ContentLength(n): "content-length: " + `decimal_digits(n)`. Chunked: "transfer-encoding: chunked", body re-chunked one chunk per decoded piece, then "0" CRLF CRLF. The line is placed after the kept fields and before Via. Generated names are lower case.
- Rationale: The output says, in one spelling, exactly what the proxy itself read (`thm_transform_framing`); A17 (GET with a body that looks like a request) is forwarded as one message with explicit framing (sanity P6). (c) needs unbounded buffering.
- Spec location: core/src/spec/transform.rs::decimal_digits, framing_fields, transform_request_head; stream.rs::emit_request; theorems_m3.rs::thm_transform_framing, thm_decimal_digits_correct; sanity_m3.rs::pos_post_content_length, pos_post_chunked, pos_a17_post_with_body
- Status: decided (amended by D-066: GET/HEAD/DELETE with content are now rejected, so the A17 example P6 is a POST)

## D-056: Via is appended as "via: 1.1 <pseudonym>"
- RFC: RFC 9110 §7.6.3 ("A proxy MUST send an appropriate Via header field ... in each message that it forwards"; "Via = #( received-protocol RWS received-by [ RWS comment ] )"; "pseudonym = token"; "the protocol-name is omitted when the received protocol is HTTP"; "Each intermediary appends its own information")
- Options: (a) merge into an existing Via line (b) append a new field line at the end
- Choice: (b). The pseudonym comes from the configuration and must be a token (`proxy_config_wf`); no port, no comment. Received Via lines are forwarded unchanged (a new line is allowed: Via is a list, RFC 9110 §5.3). Max-Forwards is not touched except as in D-058.
- Rationale: Simplest compliant form; the pseudonym avoids leaking host names.
- Spec location: core/src/spec/transform.rs::via_field, proxy_config_wf
- Status: decided

## D-057: Request trailer fields are dropped (closes D-031, the trailer half of D-048)
- RFC: RFC 9112 §7.1.2 ("A recipient that removes the chunked coding from a message MAY selectively retain or discard the received trailer fields."); RFC 9110 §6.5.1 ("However, in most cases, the trailers are simply discarded."; "A recipient MUST NOT merge a trailer field into a header section unless ..."); §6.6.2 ("If an intermediary discards the trailer section in transit, the Trailer field could provide a hint of what metadata was lost")
- Options: (a) forward trailers (filtering framing/routing names) (b) drop all trailers and emit an empty trailer section; drop the Trailer header field (c) as (b) but keep the Trailer header as a hint
- Choice: (b). The forwarded request has no trailer fields; a chunked body ends with "0" CRLF CRLF. Trailer limits do not grow (D-019 is moot for trailers).
- Rationale: Removes A18 from the output entirely; no trailer name can reach a recipient that might merge it. (c) would announce fields that never come.
- Spec location: core/src/spec/transform.rs::proxy_request, is_hop_by_hop_name (Trailer)
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW) (applications relying on request trailers, e.g. gRPC-style checksums, lose them)

## D-058: CONNECT, TRACE, OPTIONS * and OPTIONS with Max-Forwards are rejected (closes the CONNECT half of D-046)
- RFC: RFC 9110 §9.3.6 (CONNECT: "thereafter restrict its behavior to blind forwarding of data"); §9.3.8 (TRACE: "A client MUST NOT generate fields in a TRACE request containing sensitive data"); §7.6.2 ("Each intermediary that receives a TRACE or OPTIONS request containing a Max-Forwards header field MUST check and update its value prior to forwarding the request. If the received value is zero (0), the intermediary MUST NOT forward the request"; "A recipient MAY ignore a Max-Forwards header field received with any other request methods."); RFC 9112 §3.2.4 ("the last proxy on the request chain MUST send a request-target of "*""); RFC 9110 §9.1 ("The method token is case-sensitive")
- Options: (a) support (tunnel, decrement Max-Forwards, emit "*") (b) reject
- Choice: (b). Methods compared ASCII case-insensitively for this purpose (so "connect" is refused too, although it is a different method by the RFC). OPTIONS with an absolute-form target whose path is empty is refused (the correct forwarding form would be "*"). Max-Forwards on other methods is forwarded unchanged.
- Rationale: Tunnels and Max-Forwards arithmetic are out of scope; refusing keeps the forwarded stream pure HTTP requests (D-046) and avoids reflection of credentials via TRACE.
- Spec location: core/src/spec/transform.rs::request_acceptable, m_connect, m_trace, m_options; sanity_m3.rs::neg_connect, neg_trace, neg_asterisk
- Status: decided (user-approved 2026-11-19; was NEEDS-USER-REVIEW) (TRACE and OPTIONS * are legitimate)

## D-059: Any Expect field rejects the request in M3
- RFC: RFC 9110 §10.1.1 ("Expect = #expectation"; "A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed)"; "Upon receiving an HTTP/1.1 (or later) request that has a method, target URI, and complete header section that contains a 100-continue expectation and indicates a request content will follow, a proxy MUST either: send an immediate response with a final status code ... or forward the request toward the origin server"; client side: "A client that receives a 417 (Expectation Failed) status code in response to a request containing a 100-continue expectation SHOULD repeat that request without a 100-continue expectation")
- Options: (a) forward Expect and relay 100 (Continue) (b) reject
- Choice: (b) in M3. 100-continue relaying is response-side (M4). M4/M5 should answer 417 so that clients retry without it.
- Rationale: Forwarding Expect while the proxy streams the body regardless is legal but couples request and response handling; deferred.
- Spec location: core/src/spec/transform.rs::request_acceptable; sanity_m3.rs::neg_expect
- Status: superseded by D-105 (2026-11-20): exactly "Expect: 100-continue" on a request with content is accepted and forwarded; every other Expect is refused with 417.

## D-060: After a request with "Connection: close" nothing more is read
- RFC: RFC 9112 §9.6 ("A server that receives a "close" connection option MUST initiate closure of the connection ... after it sends the final response to the request that contained the "close" connection option. ... The server MUST NOT process any further requests received on that connection."); RFC 9110 §7.6.1 (Connection is removed)
- Options: (a) keep reading (b) forward that request, then consume nothing more
- Choice: (b). The "close" option is not forwarded (the Connection field is removed); the upstream connection's fate is the shell's (D-062).
- Rationale: MUST.
- Spec location: core/src/spec/transform.rs::has_close; stream.rs::close_only_last; proxy_contract.rs::proxy_inv, ends_with_close, RequestProxy::step
- Status: decided

## D-061: Output-side limits (closes the M3 part of D-019)
- RFC: none (RFC 9110 §5.4 leaves limits to implementations)
- Options: (a) reject requests whose forwarded head would exceed the input limits (b) no rejection; state T2 for every recipient whose limits exceed the input limits by the proxy's maximal growth
- Choice: (b). `out_limits_ok`: max_line_len >= in + 1, >= 36, >= 9 + pseudonym; max_fields >= in + 2; max_head_len >= in.max_head_len + in.max_fields + 49 + pseudonym. Body limits are unchanged (content unchanged, trailers dropped). T3 and T4 hold for recipients with ANY limits (a recipient with smaller limits can only reject, never read differently).
- Rationale: Rejection based on the canonical spelling would make acceptance depend on the serializer (D-019). Deployment must configure the upstream accordingly (fail-closed otherwise).
- Spec location: core/src/spec/stream.rs::out_limits_ok; theorems_m3.rs::thm_output_wellformed
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (as D-019)

## D-062: Form of the M3 exec contract; caller obligations (closes D-041 as a theorem obligation)
- RFC: RFC 9112 §6.1, §6.3 rules 4 and 5 (close after a framing error), §8 (incomplete messages), §9.6
- Options: (a) the proxy buffers client octets internally (b) the caller owns the buffer; the proxy consumes a head only when it is complete and accepted, and body octets as it forwards them
- Choice: (b), as M1/M2. `RequestProxy::step` guarantees: `proxy_inv` (T5) after every step; nothing consumed or written once closed; Rejected only when no continuation of the octets seen can yield another accepted request (`nothing_more_accepted`); Closed only after, and always after, a request with "close"; a step that consumes nothing and asks for input saw fewer than `wait_bound` = max_head_len + max_trailer_len octets; at most 8 + pseudonym-length output octets per consumed octet overall. A body may be rejected after its head was forwarded (chunked decode error), and the client stream may end mid-request: CALLER OBLIGATION (M5 shell): after Rejected, or at the end of the client stream with a request incomplete, close the upstream connection and never reuse it; after Rejected answer 400 and close the client connection (D-041).
- Rationale: Bounded memory without trusting an implementer-defined buffer size; the shell obligation is unavoidable for a streaming proxy.
- Spec location: core/src/spec/proxy_contract.rs (module doc, ProxyConfig, HeadTransform, body_in_progress, partial_ok, proxy_inv, nothing_more_accepted, ends_with_close, wait_bound, ProxyStatus, ProxyStep, RequestProxy); theorems_m3.rs::thm_emitted_is_prefix; sanity_m3.rs::pos_proxy_inv_start
- Status: decided (shell part: open obligation for M5; amended by D-072: `idle()` and the `waiting_is_justified` progress clause)

## D-063: The upstream must be an HTTP/1.1 server
- RFC: RFC 9112 §6.1 ("A client MUST NOT send a request containing Transfer-Encoding unless it knows the server will handle HTTP/1.1 requests (or later minor revisions); such knowledge might be in the form of specific user configuration"; "forwarding such a message can lead to vulnerabilities regarding request smuggling ... particularly when a downstream recipient only implements HTTP/1.0")
- Options: (a) configuration assumption (b) buffer chunked bodies into Content-Length (c) reject chunked requests
- Choice: (a). The proxy forwards chunked bodies as chunked. Not expressible in the spec; recorded as a deployment assumption.
- Rationale: An HTTP/1.0-only upstream would read "transfer-encoding: chunked" as no framing and treat the body as the next request; neither T3 nor T4 covers such a recipient.
- Spec location: none (deployment); docs/M3_SPEC_NOTES.md U-2
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-064: The lenient recipient model (T4) and what it covers
- RFC: RFC 9112 §2.2 ("a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR"; "SHOULD ignore at least one empty line (CRLF) received prior to the request-line"; bare CR: "MUST consider that element to be invalid or replace each bare CR with SP"), §5.2 (obs-fold: reject or replace by SP), §6.1 ("MAY reject ... or process such a request in accordance with the Transfer-Encoding alone"), §6.3 rules 3 to 7, §7.1.1 ("A recipient MUST ignore unrecognized chunk extensions"); RFC 9110 §8.6 / RFC 9112 §6.3 rule 5 (identical Content-Length lists)
- Options: (a) a second full grammar (b) a liberal, partly nondeterministic model: lenient line splitting, the RFC framing decision on plain field lines, ANY framing on anything else, a lenient chunked grammar, no limits
- Choice: (b). Modelled: LF or CR LF line ends; leading empty lines; field names compared case-insensitively and with "_" as "-"; OWS anywhere around values; TE with any number of lines/values (anything but exactly one "chunked" line -> any framing); TE and CL together -> any framing; CL lists of equal values with leading zeros -> that value, otherwise any framing; lines that are not  token ":" ..., contain CR, or start with whitespace (obs-fold) -> any framing; chunk-size with leading zeros and arbitrary octets after the digits; LF-only chunk lines; any trailer lines. The request-line is not interpreted. Not modelled: see docs/M3_SPEC_NOTES.md (UNSURE).
- Rationale: "Any framing" on everything not plain is a sound over-approximation of every recipient behaviour we did not want to enumerate; T4 still holds because the proxy never emits such shapes.
- Spec location: core/src/spec/recipient.rs; theorems_m3.rs::thm_lenient_superset, thm_no_smuggling_lenient; sanity_m3.rs::pos_lenient_lines
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-065: Field-name spelling in the output
- RFC: RFC 9110 §5.1 ("Field names are case-insensitive"); §5.3 ("a proxy MUST NOT change the order of these field line values when forwarding a message")
- Options: (a) normalise all names (b) forwarded names exactly as received; generated names in lower case
- Choice: (b). Kept fields: name and value as received (the value without its OWS, canonical "name: value" spelling, D-014), received order. Generated: "content-length", "transfer-encoding", "via".
- Rationale: Minimal change; lower case is what HTTP/2 and HTTP/3 use.
- Spec location: core/src/spec/transform.rs::kept_fields, framing_fields, via_field
- Status: decided

# M3 amendment after the adversarial review (docs/M3_ADVERSARIAL_REVIEW.md)

## D-066: No content on GET, HEAD or DELETE (amends D-055; review M-1, A17 downstream half)
- RFC: RFC 9110 §9.3.1 ("Although request message framing is independent of the method used, content received in a GET request has no generally defined semantics, cannot alter the meaning or target of the request, and might lead some implementations to reject the request and close the connection because of its potential as a request smuggling attack (Section 11.2 of [HTTP/1.1]). A client SHOULD NOT generate content in a GET request unless it is made directly to an origin server that has previously indicated, in or out of band, that such a request has a purpose and will be adequately supported."); the same two sentences for HEAD in §9.3.2 and for DELETE in §9.3.5; §9.1 ("The method token is case-sensitive"); RFC 9112 §6 ("Request message framing is independent of method semantics")
- Options: (a) forward with explicit framing (D-055 as it was) (b) reject a GET/HEAD/DELETE whose framing announces content (c) keep (a) and add a deployment assumption "the upstream frames requests independently of the method"
- Choice: (b). If the method equals "GET", "HEAD" or "DELETE" ignoring ASCII case, `request_framing` must be NoBody or ContentLength(0); otherwise the request is rejected (Transfer-Encoding: chunked is rejected even if the body would be empty). The comparison ignores case although methods are case-sensitive: "get" is a different method by the RFC, but a lenient back-end may fold it to GET and then frame it as bodiless.
- Rationale: The proxy is the client toward the upstream; forwarding such content is against the SHOULD NOT. A back-end that ignores content on these methods (not RFC-compliant, but deployed) would read the body as the next request (`adversarial::m3_recipient::witness_a17_method_blind`). The recipient models of T3/T4 are method-blind, so the proxy must not emit these messages. Clients that send content with GET (some search APIs) are refused.
- Spec location: core/src/spec/transform.rs::m_get, m_head, m_delete, is_bodiless_method, framing_is_empty, request_acceptable; theorems_m3.rs::thm_bodiless_methods; sanity_m3.rs::pos_get_content_length_zero, neg_get_with_body, pos_a17_post_with_body (P6, now POST)
- Status: amended by D-104 (decided, user-approved 2026-11-20): HEAD keeps (b); GET and DELETE with Content-Length content are accepted and forwarded, and their exchange closes both connections; chunked content on GET/DELETE stays refused.
- Amended by D-095 (M4 review F2): case variants of GET, HEAD and DELETE ("get", "Head", ...) are now refused outright, with or without content.

## D-067: "_" look-alikes of every name the proxy treats specially are rejected (extends D-039, D-053; review m-1)
- RFC: RFC 9110 §5.1 ("Field names are case-insensitive"); §5.6.2 (token: "_" and "-" are distinct tchar); §7.6.1 (hop-by-hop removal), §7.6.2 (Max-Forwards), §10.1.1 (Expect), §11.7.2 (Proxy-Authorization)
- Options: (a) exact names only (as before) (b) remove look-alikes like the real field (c) reject the request
- Choice: (c). Special names: host, connection, keep-alive, proxy-connection, te, transfer-encoding, upgrade, proxy-authenticate, proxy-authorization, trailer, expect, max-forwards, via, content-length. A field name that equals one of them after ASCII case folding and reading "_" as "-" (`eq_folded`), but not up to case alone, rejects the request. Examples: "Proxy_Authorization", "Keep_Alive", "Proxy_Connection", "Max_Forwards" (also on OPTIONS, where D-058 checks only the exact name), "Transfer_Encoding" (already Invalid framing by D-039). NOT covered: other foldings ("." as in "Transfer.Encoding", trailing junk, Unicode case), see U-3; client-supplied Forwarded / X-Forwarded-* / Proxy (D-068); `nominated` still compares connection options up to case only ("Connection: X-Foo" does not remove "X_Foo"; not a framing issue).
- Rationale: A back-end in the CGI tradition maps "_" to "-" (HTTP_PROXY_AUTHORIZATION); it would see a field the proxy removed (credentials relayed against D-054) or did not check (Max-Forwards). Rejecting is simpler and stricter than removing.
- Spec location: core/src/spec/transform.rs::is_special_name, has_special_lookalike, request_acceptable; sanity_m3.rs::lemma_no_special_lookalike, lemma_lookalike_refused, neg_special_lookalikes
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (stricter than the RFC)

## D-068: Forwarded, X-Forwarded-* and Proxy are forwarded as received (review m-1)
- RFC: RFC 7239 §4 (Forwarded); RFC 9110 §7.6.3 (Via is the only standard trace field a proxy MUST add); httpoxy (CVE-2016-5385) for "Proxy"
- Options: (a) forward unchanged (b) remove (c) overwrite with the proxy's own values
- Choice: (a) in M3. These are ordinary fields for the framing question: they never change message boundaries, so the no-smuggling theorem is unaffected. A back-end that trusts them from "its proxy" gets client-chosen values (a second authority next to Host, A16 one header further; httpoxy). M5 may strip or overwrite them as a configuration item.
- Rationale: Not a framing issue; the right policy depends on the deployment.
- Spec location: none (transform.rs::kept_fields forwards them); `adversarial::m3_transform::witness_x_forwarded_host_kept`, `witness_httpoxy_kept`
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-069: Host is forwarded at its received position (review m-6)
- RFC: RFC 9110 §7.2 ("A user agent that sends Host SHOULD send it as the first field in the header section of a request.")
- Options: (a) move Host to the first position (b) keep the received order
- Choice: (b). The proxy is not a user agent; RFC 9110 §5.3 forbids reordering only same-name lines, but D-051/D-065 keep every kept field in the received order. Host is not moved.
- Rationale: The SHOULD addresses user agents; moving it adds a transformation without a framing benefit.
- Spec location: core/src/spec/transform.rs::kept_fields
- Status: decided

## D-070: A recipient with smaller limits than the proxy's output (review m-6)
- RFC: RFC 9110 §15.5.14 ("The server MAY terminate the request, if the protocol version in use allows it; otherwise, the server MAY close the connection.")
- Options: (a) assume (b) require in TCB.md
- Choice: (b): a recipient whose limits are below the proxy's output (`out_limits_ok` fails) must reject AND close, or keep framing by the announced length; one that rejects a head and keeps reading the connection is outside T3 (for it T3 is vacuous). Recorded with D-061 as TCB.md S-5.
- Rationale: "MAY close" is not a MUST; the proxy cannot enforce it.
- Spec location: none (deployment, TCB.md S-5); stream.rs::out_limits_ok
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-071: Recipients with 32-bit lengths (review m-6)
- RFC: RFC 9112 §6.3 rule 5, RFC 9110 §8.6 ("a recipient MUST anticipate potentially large decimal numerals and prevent parsing errors due to integer conversion overflows or precision loss due to integer conversion"); RFC 9112 §7.1 (same for chunk-size)
- Options: (a) forward any length up to `max_content_length` (u64) (b) cap `max_content_length` below 2^31 in the spec
- Choice: (a) in the spec; deployment assumption: the upstream parses Content-Length and chunk-size values up to the configured `max_content_length` without overflow, or the configuration sets `max_content_length` below 2^31 (recommended default for M5). A recipient that truncates a length reads a different boundary; it is outside both recipient models (RFC-violating).
- Rationale: The limit is a configuration value; the safe default belongs to M5.
- Spec location: none (deployment, TCB.md S-5/S-6); body_limits.rs::BodyLimits::max_content_length
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-072: Exec contract amendment: `idle()`, progress, close-is-final, end-to-end (amends D-062; review M-2, M-3, m-4)
- RFC: RFC 9112 §8 (incomplete messages), §9.3 (persistence), §9.6 (close)
- Options: for M-2: (a) prose obligation only (b) an exec query telling the shell whether the proxy is at a message boundary; for M-3: (a) the `wait_bound` clause only (b) a clause that a step consuming nothing must have had nothing it could do
- Choice: (b) and (b). `RequestProxy::idle()` returns exactly `at_boundary(consumed(), config())` (consumed octets are complete accepted requests); the shell reuses or shares the upstream connection only while it is true and closes it after Rejected or end of client stream while it is false (TCB.md S-1). `step` additionally ensures `waiting_is_justified(old consumed, input, cfg)` for every NeedInput step that consumes nothing: the input is empty; or at a boundary no prefix of the input is an acceptable head; or inside a chunked body no complete body exists even with the whole input. New theorem statements: `thm_boundary_output` (at a boundary the output is complete forwarded messages), `thm_close_is_final` (nothing consumed or written after a "close" request; previously argued only by reading), and the headline `thm_end_to_end` (moved from `adversarial::m3_chain`).
- Rationale: The shell needs an exec-visible fact for its connection obligation; the old progress clause admitted a proxy that never forwards a short request. The clause is shaped after what the existing machine already does (head consumed when complete; Content-Length octets as available; the M2 decoder consumes nothing only when `!has_complete_body_prefix(consumed + input)`).
- Spec location: core/src/spec/proxy_contract.rs::at_boundary, waiting_is_justified, RequestProxy::idle, RequestProxy::step; theorems_m3.rs::thm_boundary_output, thm_close_is_final, strict_reading_unique, lenient_reading_unique, end_to_end, thm_end_to_end
- Status: decided

## M3 closure of earlier obligations
| Entry | Obligation | Closed by / status |
|---|---|---|
| D-009 | refine the lexical target before forwarding | D-049, D-050 (closed) |
| D-018 | Host presence, uniqueness, validity, absolute-form agreement | D-051 (closed; A16) |
| D-019 | output limits | D-061 (closed for M3; still NEEDS-USER-REVIEW) |
| D-031 | what happens to trailers; never forward framing/routing trailers | D-057 (closed: all dropped) |
| D-035 | A17 forwarding half: explicit framing or reject | D-055 (closed; `thm_transform_framing`, sanity P6); A17 downstream half (method-dependent back-ends): D-066 (GET/HEAD/DELETE with content rejected; `thm_bodiless_methods`, sanity N14) |
| D-039 | Connection: Transfer-Encoding / Content-Length | D-053 (closed) |
| D-041 | after Invalid / Reject nothing more is read; close | D-062: theorem obligation in `RequestProxy::step` (Rejected is final, nothing consumed after); socket closing re-deferred to M5 (shell) |
| D-043 | forwarded head announces exactly the forwarded framing | D-055 (closed) |
| D-046 | CONNECT and Upgrade | D-058 (CONNECT refused), D-054 (Upgrade removed) (closed for requests; 101 / 2xx-to-CONNECT responses re-deferred to M4) |
| D-047 | forwarded Content-Length is right | D-055 + `thm_transform_framing` (closed) |
| D-048 | TE: trailers; forbidden trailer names | D-054 (TE removed), D-057 (trailers dropped) (closed) |
| D-016, D-045 | status codes | re-deferred to M4/M5 (400 for every M3 rejection, 417 suggested for Expect) |

---

# Milestone M4: responses and persistent connections

## D-073: Only "HTTP/1.1" status lines are accepted; an HTTP/1.0 response is refused with 502
- RFC: RFC 9112 §2.3 (HTTP-version = HTTP-name "/" DIGIT "." DIGIT), §4 (status-line = HTTP-version SP status-code SP [ reason-phrase ]), §9.3 (HTTP/1.0 persistence via "keep-alive"), §6.1 ("A server or client that receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST treat the message as if the framing is faulty")
- Options: (a) accept HTTP/1.0 responses (close-delimited by default, keep-alive rules) (b) accept only "HTTP/1.1"
- Choice: (b), as D-007 for requests. Any other version (HTTP/1.0, HTTP/1.2, HTTP/2.0, lower case) is not a status line; the proxy answers 502 and closes.
- Rationale: The HTTP/1.0 persistence and framing rules are a second, older model the spec would have to carry; refusing it also detects, at the first response, an upstream that violates the deployment assumption D-063.
- Spec location: core/src/spec/response.rs::wire_status_line; sanity_m4.rs::neg_http_1_0
- Status: decided (lead, 2026-11-22, under the user principle "choose what most closely follows the RFC; deviate only with evidence from popular clients"; RFC 9110 §2.5: a server SHOULD answer with the highest version it conforms to, so a conformant HTTP/1.1 upstream never sends HTTP/1.0, and refusing it detects a violation of D-063 that would already make chunked forwarding unsafe; no client-side impact; was NEEDS-USER-REVIEW) (an HTTP/1.0 upstream becomes unusable; D-063 stays a deployment assumption because a chunked request may already have been forwarded before the first response reveals the version)

## D-074: Status codes 100..599 only
- RFC: RFC 9112 §4 (status-code = 3DIGIT); RFC 9110 §15 ("All valid status codes are within the range of 100 to 599, inclusive", "Values outside the range 100..599 are invalid", "A client that receives a response with an invalid status code SHOULD process the response as if it had a 5xx (Server Error) status code")
- Options: (a) accept 000..999 and forward (b) map invalid codes to 5xx (c) refuse
- Choice: (c). A status outside 100..599 is not a status line (the proxy answers 502). Unknown codes inside the range are forwarded; their class decides framing (only 1xx, 204, 304 are special).
- Rationale: Strict; forwarding an invalid code moves the "treat as 5xx" decision to every client.
- Spec location: core/src/spec/response.rs::is_valid_status, wire_status_line; sanity_m4.rs::neg_status_range_and_interims
- Status: decided

## D-075: Status-line separators; the SP before an empty reason-phrase is required; the reason-phrase is forwarded verbatim
- RFC: RFC 9112 §4 ("each of the component elements be separated by a single SP octet, recipients MAY instead parse on whitespace-delimited word boundaries ... lenient parsing can result in response splitting security vulnerabilities"; "A server MUST send the space that separates the status-code from the reason-phrase even when the reason-phrase is absent"; "A client SHOULD ignore the reason-phrase content"; reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ))
- Options: separators: (a) any whitespace (b) exactly one SP. Missing SP before an absent reason: (a) accept "HTTP/1.1 200" CRLF (b) reject. Reason: (a) drop or replace (b) forward as received
- Choice: (b), (b), (b). Exactly one SP after the version and exactly three digits; then SP (always); then any reason-phrase octets (possibly none; a further SP or HTAB is part of the reason-phrase, as the ABNF says). The proxy writes the reason it received, unchanged, always preceded by SP.
- Rationale: The ABNF is followed exactly. The reason-phrase cannot contain CR or LF, so forwarding it cannot split a response; it is end-to-end text.
- Spec location: core/src/spec/response.rs::status_digits, is_reason_phrase, wire_status_line, serialize_response_head; sanity_m4.rs::neg_two_digit_status, neg_missing_sp_after_status, pos_204
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (some servers omit the SP before an empty reason; such responses become 502)

## D-076: Response heads follow the M1 grammar and limits
- RFC: RFC 9112 §2.1, §2.2 (CRLF; "a recipient MAY recognize a single LF"; bare CR; no whitespace before the first field line), §5.1, §5.2 (obs-fold: "A user agent that receives an obs-fold in a response message ... MUST replace each received obs-fold with one or more SP octets"), §2.2 (empty lines before the start-line, which RFC 9112 allows a server to skip for requests only)
- Options: (a) lenient parsing of response heads (b) exactly the M1 rules: CRLF only, no bare CR, no obs-fold, no leading empty line, field lines as `wire_field_lines`, limits as `within_limits` with separate response-head limits in the configuration
- Choice: (b). `resp_limits_wf` requires a line limit of at least 13 ("HTTP/1.1 200 ").
- Rationale: Same reasons as D-001 .. D-015: one meaning per octet string, and a proxy that re-serialises canonically.
- Spec location: core/src/spec/response.rs::wire_response_head, fields_only, resp_limits_wf, resp_accepts; response_transform.rs::ConnConfigView; sanity_m4.rs::neg_bare_lf
- Status: decided

## D-077: Transfer-Encoding or Content-Length on a 1xx or 204 response is refused
- RFC: RFC 9112 §6.1 ("A server MUST NOT send a Transfer-Encoding header field in any response with a status code of 1xx (Informational) or 204 (No Content)"); RFC 9110 §8.6 ("A server MUST NOT send a Content-Length header field in any response with a status code of 1xx (Informational) or 204 (No Content)"); RFC 9112 §6.3 rule 1 ("regardless of the header fields present in the message")
- Options: (a) ignore the fields (rule 1 says the body is empty anyway) (b) refuse (502)
- Choice: (b), also for "Content-Length: 0" on a 204.
- Rationale: A server that sends them violates a MUST and may disagree with the proxy about where the response ends; refusing detects it before anything of the response is forwarded.
- Spec location: core/src/spec/response_framing.rs::response_framing (first branch); theorems_m4.rs::thm_resp_framing_1xx_204; sanity_m4.rs::neg_framing_on_204_and_1xx
- Status: amended by D-106 (decided, user-approved 2026-11-20): exactly one "Content-Length: 0" line on a 204 is accepted and removed; everything else as above.

## D-078: Responses to HEAD and 304: framing fields allowed but checked; Content-Length forwarded
- RFC: RFC 9112 §6.1 ("Transfer-Encoding MAY be sent in a response to a HEAD request or in a 304 (Not Modified) response"); RFC 9110 §8.6 ("A server MAY send a Content-Length header field in a response to a HEAD request"; the same for 304; "MUST NOT send Content-Length in such a response unless its field value equals the decimal number of octets that would have been sent"); RFC 9112 §6.3 rule 1
- Options: (a) ignore the fields (b) require them to be valid as for any message, but not apply the content limit
- Choice: (b). The M2 decision `request_framing` on the response fields, with the content limit raised to the largest u64 (`any_length`), must not be Invalid; then the framing is NoBody. A Content-Length line is forwarded as "content-length: <value received>" (canonical, so unchanged); a Transfer-Encoding line is dropped (hop-by-hop, D-054).
- Rationale: Keeps the same anti-splitting checks for every response (`thm_resp_framing_attacks`) while not refusing HEAD of large resources.
- Spec location: core/src/spec/response_framing.rs::any_length, response_framing (second branch); response_transform.rs::kept_cl, resp_framing_fields; sanity_m4.rs::pos_304_and_head_with_cl, neg_te_and_cl, neg_duplicate_cl
- Status: decided

## D-079: HEAD is recognised ignoring letter case; a 2xx response to CONNECT is refused (amended by D-095)
- RFC: RFC 9110 §9.1 ("The method token is case-sensitive because it might be used as a gateway to object-based systems with case-sensitive method names"); §9.3.2 (HEAD); RFC 9112 §6.3 rules 1, 2 and 6
- Options: HEAD: (a) only "HEAD" (b) any letter case (c) any letter case in `response_framing`, and refuse on the request side every method equal to HEAD ignoring case that is not exactly "HEAD". CONNECT: (a) tunnel (b) refuse
- Choice: HEAD: (c) (was (b) before the M4 review, F2). `response_framing` still compares ignoring case, but since D-095 the request side refuses "head", "Head", ... with 400, so the only HEAD-like method that is ever forwarded, and so ever reaches `response_framing` for a forwarded request, is exactly "HEAD". CONNECT: (b). A 2xx to CONNECT (any case) is Invalid; it cannot occur, since CONNECT requests are refused (D-058), and non-2xx responses to CONNECT are framed normally (so the proxy's own 400 is readable by a client that sent CONNECT).
- Rationale: With (b) alone, "head" was forwarded, the proxy framed its response as HEAD (no body, Content-Length kept) while an RFC client and a case-sensitive upstream treat "head" as an unknown method (rule 6: the kept Content-Length announces a body). The client then read the next answer's octets as this body: response desync on the client connection (M4 review F2, `adversarial::m4_head_case`). Refusing the case variants removes the disagreement; the case-insensitive comparison is kept because it is harmless and is what a lenient upstream does.
- Spec location: core/src/spec/response_framing.rs::response_framing; transform.rs::is_bodiless_case_variant, request_acceptable; sanity_m3.rs::pos_head_exact, neg_case_variant_methods
- Status: decided (D-095)

## D-080: Close-delimited responses are accepted; "chunked not final" in a response is refused
- RFC: RFC 9112 §6.3 rule 8 ("the message body length is determined by the number of octets received prior to the server closing the connection"), rule 4 ("If a Transfer-Encoding header field is present in a response and the chunked transfer coding is not the final encoding, the message body length is determined by reading the connection until it is closed by the server"); §8 ("A response that has neither chunked transfer coding nor Content-Length is terminated by closure of the connection and, if the header section was received intact, is considered complete")
- Options: (a) refuse all close-delimited responses (b) accept rule 8, refuse rule 4's close-delimited case (c) accept both
- Choice: (b). Rule 8 is ordinary for HTTP/1.1 servers that stream; a Transfer-Encoding other than exactly "chunked" is Invalid as for requests (D-022). The body of an UntilClose response is complete only at the upstream end of stream, and the content limit applies.
- Rationale: Refusing rule 8 would break legitimate servers; accepting arbitrary transfer codings would require decoding them.
- Spec location: core/src/spec/response_framing.rs::RespFraming::UntilClose, response_framing, wire_resp_body
- Status: decided

## D-081: Interim (1xx) responses other than 101 are forwarded, at most `max_interim` per request
- RFC: RFC 9110 §15.2 ("A client MUST be able to parse one or more 1xx responses received prior to a final response"; "A proxy MUST forward 1xx responses unless the proxy itself requested the generation of the 1xx response"); RFC 9112 §9.2
- Options: (a) drop 1xx (b) forward, unbounded (c) forward, bounded
- Choice: (c). Each interim head is checked like a final head (`response_acceptable`), forwarded at once with Via, and does not complete the exchange. More than `max_interim` interim heads for one request: the answer is refused (502).
- Rationale: MUST forward; the bound keeps the work per request finite (a server could otherwise send 1xx forever).
- Spec location: core/src/spec/response_framing.rs::wire_interims, wire_answer; response_transform.rs::interims_ok, ConnConfigView::max_interim; sanity_m4.rs::pos_100_then_200, neg_status_range_and_interims
- Status: decided

## D-082: Response trailer fields are dropped
- RFC: RFC 9110 §6.5 (trailer fields), §7.6.1; RFC 9112 §7.1.2
- Options: as D-057
- Choice: as D-057: the content of a chunked response is forwarded, its trailer section is not ("0" CRLF CRLF is written). The Trailer header field is removed (D-054).
- Rationale: Same as D-057; no trailer reaches a recipient that might merge it into the header section.
- Spec location: core/src/spec/response_transform.rs::forward_answer, emit_answer
- Status: decided

## D-083: 101 (Switching Protocols) is refused (closes D-046 for Upgrade)
- RFC: RFC 9110 §15.2.2 ("The 101 (Switching Protocols) status code indicates that the server understands and is willing to comply with the client's request, via the Upgrade header field"), §7.8
- Options: (a) tunnel after 101 (b) refuse
- Choice: (b): 502. Upgrade is removed from every forwarded request (D-054), so a 101 is unsolicited.
- Rationale: No tunnels (D-058).
- Spec location: core/src/spec/response_transform.rs::response_acceptable; sanity_m4.rs::neg_101
- Status: decided

## D-084: Close-delimited responses are forwarded as chunked
- RFC: RFC 9112 §6.1 ("A recipient MUST be able to parse the chunked transfer coding"; "Any recipient along the request/response chain MAY decode the received transfer coding(s) or apply additional transfer coding(s) to the message body, assuming that corresponding changes are made to the Transfer-Encoding field value"), §6.3 ("a server SHOULD generate encoding or length-delimited messages whenever possible"), §8
- Options: (a) forward close-delimited, then close the client connection (b) re-frame as chunked
- Choice: (b). The client is HTTP/1.1 (D-007), so it understands chunked. Every response the proxy writes is self-delimiting (`thm_forward_response_framing`), so a client can tell a truncated response from a complete one (`thm_incomplete_never_read`). The connection is still closed after it (D-085).
- Rationale: Removes the one response kind whose completeness depends on a transport event.
- Spec location: core/src/spec/response_transform.rs::emitted_framing, resp_framing_fields; connection.rs::resp_body_in_progress; sanity_m4.rs::pos_until_close_reframed
- Status: decided

## D-085: When the connections are closed after an exchange; "connection: close"
- RFC: RFC 9112 §9.3 ("If the "close" connection option is present ..., the connection will not persist after the current response"), §9.6 ("A server that receives a "close" connection option MUST initiate closure of the connection ... after it sends the final response"; "The server SHOULD send a "close" connection option in its final response on that connection"; "A client that receives a "close" connection option MUST cease sending requests on that connection"); RFC 9110 §7.6.1 ("or replace it with the intermediary's own control options")
- Options: (a) keep the client connection open and open a new upstream connection when the upstream closes (b) one upstream connection per client connection (TCB.md S-1): whenever the upstream connection must close, the client connection closes too
- Choice: (b). Both connections are closed after a final response when the request carried "close", or the response carried "close", or the response was close-delimited (`closes_after`); and the proxy then writes "connection: close" in that final response (never in a 1xx). They are also closed after an early answer (D-088), after a proxy-generated response (D-086), on unsolicited upstream data (D-089) and at the end of either stream (D-090).
- Rationale: Simplest rule with one upstream per client; the client sees the close announced whenever the proxy knows it in advance.
- Spec location: core/src/spec/response_transform.rs::closes_after, close_field, forward_response_head; connection.rs::exchange_closes, close_justified; conn_contract.rs::ConnectionCore::step; theorems_m4.rs::thm_forward_response_clean
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (costs keep-alive efficiency toward the client when the upstream closes)

## D-086: Proxy-generated responses: 400, 417 and 502 as fixed octets (closes D-016 and D-045 at the level of "which status")
- RFC: RFC 9110 §15.5.1 (400: "malformed request syntax, invalid request message framing, or deceptive request routing"), §15.5.18 (417), §15.6.3 (502: "received an invalid response from an inbound server"); RFC 9112 §6.3 rule 5 ("the proxy MUST close the connection to the server, discard the received response, and send a 502 (Bad Gateway) response to the client"), rules 4/5 for requests (400 and close), §3 (414 MUST for an over-long target), §2.2/§5 (431 implied), §6.1 (501 SHOULD for an unknown transfer coding), §2.3 (505); RFC 9112 §8 ("A server that receives an incomplete request message ... MAY send an error response prior to closing the connection")
- Options: (a) distinguish 400/411/413/414/431/501/505 (b) three fixed codes
- Choice: (b). `error_response(s)` = "HTTP/1.1 <s> <reason>" CRLF "content-length: 0" CRLF "connection: close" CRLF CRLF for s = 400 (Bad Request), 417 (Expectation Failed), 502 (Bad Gateway); no Via (generated, not forwarded); at most 73 octets. Mapping: every refusal of the client stream -> 400, except 417 when no request is in progress and the refused head is M1-accepted and carries Expect (D-059); every refusal of the upstream answer before its final head, or an upstream end of stream before it -> 502. Written only when the client output is at a final-response boundary of the current exchange (after any forwarded interim heads, never inside a forwarded response, never while the proxy waits for the answer to a forwarded complete request); otherwise the proxy just closes. Always followed by closing both connections. Client end of stream inside a request: no response (MAY).
- Rationale: Few fixed octets are easy to audit and are themselves self-delimiting for every method (`thm_error_responses`). 414's MUST is NOT met (an over-long target gets 400); 431/501/505 are not distinguished.
- Spec location: core/src/spec/response_transform.rs::is_error_status, error_reason, error_head, error_response, error_answer; connection.rs::error_justified, rest_ok, current_ok; conn_contract.rs::ConnectionCore::step (iv); theorems_m4.rs::thm_error_responses, thm_error_paired; sanity_m4.rs::pos_error_octets, pos_error_heads, pos_error_answer
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (414 MUST unmet; 413/431/501/505 not distinguished)

## D-087: No pipelining toward the upstream: exchanges are strictly serialised
- RFC: RFC 9112 §9.3.2 ("An intermediary that receives pipelined requests MAY pipeline those requests when forwarding them inbound"; a server "MUST send the corresponding responses in the same order that the requests were received"), §9.2 (order of responses)
- Options: (a) pipeline toward the upstream and match responses to a queue (b) forward one request, read no further client request until its answer is completely forwarded
- Choice: (b). Client octets that arrive early are not consumed (back-pressure through `want_client_read`, not rejection). At most one request is outstanding at any moment (`conn_inv` (b)); the request in progress may still be sent while its answer is read (D-088).
- Rationale: With one outstanding request the pairing of answers to requests is immediate; a queue is a source of response-queue poisoning.
- Spec location: core/src/spec/connection.rs (module doc, conn_inv, awaiting_response); conn_contract.rs::ConnStep::want_client_read, ConnectionCore::step (v)
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (pipelining clients get no parallelism)

## D-088: Early answers: forwarded; if complete before the request, both connections close
- RFC: RFC 9112 §9.5 ("A client sending a message body SHOULD monitor the network connection for an error response while it is transmitting the request"), §9.3 ("A server MUST read the entire request message body or close the connection after sending its response")
- Options: (a) do not read the upstream until the request is complete (b) read and forward the answer while the request is in progress; after the answer, close if the request is still incomplete
- Choice: (b). While the request body is still being forwarded, the upstream answer (interim heads, final head, body) is read and forwarded. If the answer completes while the request is still in progress, both connections close (`exchange_closes`, first case); "connection: close" is not announced in that response (the proxy did not know it when writing the head). Client octets of the request in progress continue to be forwarded until then.
- Rationale: (a) deadlocks when a server answers early (e.g. 413) and stops reading. Closing afterwards avoids both an upstream connection with a partial request (S-1) and guessing whether the server read the rest.
- Spec location: core/src/spec/connection.rs::exchange_closes, conn_inv (heads.len() == answers.len() with cur Some)
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

## D-089: Upstream octets with no request outstanding close the connection and are never forwarded
- RFC: RFC 9112 §9.2 ("If a client receives data on a connection that doesn't have outstanding requests, the client MUST NOT consider that data to be a valid response; the client SHOULD close the connection, since message delimitation is now ambiguous, unless the data consists only of one or more CRLF (which can be discarded per Section 2.2)"), §6.3 (last paragraph: "A client MUST NOT process, cache, or forward such extra data as a separate response")
- Options: (a) discard CRLFs, close otherwise (b) close on any octet
- Choice: (b). No upstream octet is consumed while no request is outstanding (`conn_inv`, P-4); a step that leaves upstream octets unconsumed with no request outstanding closes. This includes octets that follow a complete final response in the same read.
- Rationale: Response-queue poisoning: such octets would otherwise be read as the answer to the next request.
- Spec location: core/src/spec/connection.rs::rest_ok, close_justified; conn_contract.rs::ConnectionCore::step (iii)
- Status: decided (the shell must deliver upstream octets before forwarding the next request, S-11; octets still in flight at that moment are indistinguishable from the next answer, see M4 notes U-4)

## D-090: End of stream (closes D-037)
- RFC: RFC 9112 §8 (incomplete messages), §6.3 rule 6 ("If the sender closes the connection ... before the indicated number of octets are received, the recipient MUST consider the message to be incomplete and close the connection"), rule 8, §9.6 ("a TCP connection that is half-closed by the client does not delimit a request message, nor does it imply that the client is no longer interested in a response")
- Options: model the ends of the two streams as events of the connection, or leave them to the shell
- Choice: events (`ConnEvent::ClientEof`, `UpstreamEof`). Client end: at an exchange boundary or inside a request: close both (an incomplete request is never completed; the upstream connection, which holds a partial request, is closed, S-1); while waiting for the answer to a complete request: continue, forward the answer, then close. Upstream end: no request outstanding: close; before the final head: 502 and close; inside a close-delimited body: the body is complete, the last chunk is written, close; inside a Content-Length or chunked body: close without completing the response (the client sees it incomplete, `thm_incomplete_never_read`).
- Rationale: These are the decisions the RFC asks of the recipient; as events they are part of the frozen contract instead of prose.
- Spec location: core/src/spec/connection.rs::ConnHist::ueof/ceof, upstream_ended, close_justified, error_justified; conn_contract.rs::ConnEvent, ConnectionCore::step (iii), (iv); theorems_m4.rs::thm_incomplete_never_read
- Status: decided

## D-091: Response Connection field and look-alikes as for requests
- RFC: RFC 9110 §7.6.1 ("Intermediaries MUST parse a received Connection header field before a message is forwarded and, for each connection-option in this field, remove any header or trailer field(s) from the message with the same name"), §5.1
- Options: as D-052 .. D-054, D-067
- Choice: the same definitions are applied to response heads: `connection_ok` (a list of tokens, nominating no framing field, Host or Via or a look-alike), `!has_special_lookalike`, and `kept_fields` (Connection, nominated fields, the fixed hop-by-hop set and Content-Length removed; order kept). The response's own "close" option is read before removal (`closes_after`).
- Rationale: One rule for both directions; nominating a framing field in a response would let a conforming client delete it.
- Spec location: core/src/spec/response_transform.rs::response_acceptable, forward_response_head; sanity_m4.rs::neg_connection_cl
- Status: decided

## D-092: Form of the M4 exec contract; new shell obligations
- RFC: RFC 9112 §9 (connection management)
- Options: (a) four methods (client_data, upstream_data, client_eof, upstream_eof) (b) one `step` with an event; directives as plain data; the meaning of the histories as a ghost `ConnView`
- Choice: (b). `ConnectionCore::step(ev, input, out_upstream, out_client) -> ConnStep { consumed, close, want_client_read }`. The trait exposes the ghost histories `hist()` and their decomposition `view()`, related by `conn_inv`. Guarantees: `conn_inv`; history growth (`hist_step`); bounded output; close only when `close_justified`, and always when an exchange that requires it completes, at an upstream end, at a client end unless waiting for an answer, on left-over upstream octets with no request outstanding; error responses only when `error_justified`, and always (502 / 400 / 417) when closing before a final head; an upstream end completes a close-delimited body; progress (a step that consumes nothing from non-empty input and stays open must have been unable to do anything: `awaiting_response` or M3 `waiting_is_justified` for client octets, `resp_waiting_justified` for upstream octets); `want_client_read` exactly when open, client not ended and not waiting for an answer. The response-head parser has its own frozen trait (`ResponseHeadParser`), as M1. Shell obligations S-9 .. S-11 (M4 notes).
- Rationale: Everything exec-facing is in the freeze; the reviewer's M3 findings (idle implementation, prose-only obligations) are addressed by the progress clauses and by modelling end of stream and directives.
- Spec location: core/src/spec/conn_contract.rs; connection.rs::ConnView, EventView, close_justified, error_justified, resp_waiting_justified
- Status: decided
- Amended after the M4 review: (vi) monotone view (D-098), (vii) the `early` mark (D-096), the conn_inv restriction on errors (D-094); shell obligations S-14 .. S-17 and the amended S-2 and S-9 (D-099).

## D-093: Expect (D-059): still refused; 417 permitted by the contract, the M4 exec sends 400
- RFC: RFC 9110 §10.1.1 ("A client that receives a 417 (Expectation Failed) status code in response to a request containing a 100-continue expectation SHOULD repeat that request without a 100-continue expectation"); §15.5.18
- Options: (a) forward Expect and relay 100 (b) keep refusing; the contract permits 417 (c) keep refusing; the contract requires 417 when `expect_head(input)` and no request is in progress
- Choice: (b) in M4. The contract permits (does not require) 417 when no request is in progress and the unconsumed client octets start with an M1-accepted head carrying Expect (`expect_head`); otherwise 400. Correction after the M4 review (F10): the M4 exec never produces 417; it answers every refused request, including one with Expect, with 400. Since D-094 a 417 is also never written while a request is outstanding. 100-continue forwarding would now be possible (1xx are forwarded, D-081) but is deferred.
- Rationale: curl and similar clients retry without Expect on 417, but with the M4 exec they get 400 and fail. (c) is a possible later strengthening (exec change); note that `expect_head` also matches a head refused for another reason (e.g. TE+CL), whose client retries without Expect and then gets 400 (harmless).
- Spec location: core/src/spec/connection.rs::expect_head, error_justified, current_ok
- Status: superseded by D-105 (2026-11-20): option (a) for "100-continue" and option (c) (417 required) for every other Expect.

## M4 closure of earlier obligations
| Entry | Obligation | Closed by / status |
|---|---|---|
| D-016 | status codes (400/414/431/501/505) | D-086: 400 for every client-side refusal (417 for Expect); 414's MUST is not met (NEEDS-USER-REVIEW) |
| D-037 | end of stream; use after the end | D-090 (closed: end-of-stream events in the frozen contract; truncation theorem) |
| D-045 | 501 for unknown transfer coding | D-086: 400 (closed at the "which status" level; 501 not distinguished) |
| D-046 | 101 / 2xx-to-CONNECT responses | D-083 (101 refused), D-079 (2xx to CONNECT Invalid; cannot occur) (closed) |
| D-059 | Expect, 100-continue, 417 | D-093, superseded by D-105 (100-continue forwarded; 417 required for any other Expect) |
| D-063 | upstream speaks HTTP/1.1 | D-073 checks it on every response; stays a deployment assumption (S-4) for the first request |
| D-041 / D-062 (shell part) | close after Rejected; 400 | D-086, D-090: the connection core decides close and the 400; the shell only executes `close` (S-9) |

# M4 amendments after the adversarial review (docs/M4_ADVERSARIAL_REVIEW.md)

Every amendment below only strengthens the frozen spec (more refused requests, more required closes, stronger invariant and contract, more shell obligations). D-079, D-092 and D-093 above are amended in place.

## D-094: A 400 or 417 never answers a completely forwarded request (review F1)
- RFC: RFC 9110 §15.5.1 (400: the server "cannot or will not process the request due to something that is perceived to be a client error"; it is about the request it answers), §15.5.18 (417: "the expectation given in the request's Expect header field ... could not be met"); RFC 9112 §9.2 (responses pair with requests in order); RFC 9110 §9.2.2 (idempotent retry)
- Options: (a) as frozen: in `current_ok` (fin None) any error status, so a step could complete and forward a request, see garbage after it and answer 400, which the client reads as the answer to the forwarded request (`adversarial::m4_error_pairing::witness_400_answers_forwarded_request`) (b) add `!awaiting_response(nv)` to the 400/417 disjuncts of `error_justified` (c) in `current_ok` (fin None): an error written for an outstanding request is a 502, or a 400 while that request is still in progress (`cur` Some)
- Choice: (c): `v.error matches Some(s) ==> s == 502 || (s == 400 && v.cur is Some)`. This is the review's form, plus 417 excluded for an outstanding request.
- Rationale: (c) is a conjunct of `conn_inv`, so it holds in every reachable state and the theorems (`thm_error_paired`) can use it: a 400 read as the answer to an outstanding request always answers a request the upstream received incompletely, and the connection closes. (b) constrains only the step that writes the error and needs `nv`, which `error_justified` does not take. 417 is excluded because a started request never carries Expect (D-059), so a 417 can only belong to a refused, not-started request (the `rest_ok` no-outstanding branch). The exec already satisfies (c): it writes a 400 only before the refused request starts or while a request body is refused.
- Spec location: core/src/spec/connection.rs::current_ok, conn_inv (doc (e)); sanity_m4.rs::neg_400_417_after_forwarded
- Status: decided

## D-095: Case variants of GET, HEAD and DELETE are refused (review F2; amends D-066, D-079)
- RFC: RFC 9110 §9.1 ("The method token is case-sensitive because it might be used as a gateway to object-based systems with case-sensitive method names. By convention, standardized methods are defined in all-uppercase US-ASCII letters."); §9.3.1, §9.3.2, §9.3.5; RFC 9112 §6.3 rules 1 and 6
- Options: (a) forward "head" and frame its response as HEAD (D-079 (b), frozen M4) (b) forward "head" and frame its response as an unknown method (c) refuse with 400 every method that equals GET, HEAD or DELETE ignoring ASCII case but is not that exact token
- Choice: (c). New conjunct of M3 `request_acceptable`: `!is_bodiless_case_variant(head.method)`, where `is_bodiless_case_variant(m) = is_bodiless_method(m) && m != "GET" && m != "HEAD" && m != "DELETE"`.
- Rationale: For "head" an RFC client and a case-sensitive upstream disagree with a lenient upstream on whether the response has a body; (a) and (b) each lose against one of them (response desync, M4 review F2). Refusing removes the method from the stream. GET and DELETE are included because D-066 already treats their case variants as bodiless for a lenient back-end; refusing them removes the last case-variant methods the proxy handles specially. Cost: clients that send lower-case standard methods (non-conforming by convention) are refused.
- Spec location: core/src/spec/transform.rs::is_bodiless_case_variant, request_acceptable; sanity_m3.rs::pos_head_exact, neg_case_variant_methods
- Status: decided (stricter than the RFC: "head" is a syntactically valid, unknown method)

## D-096: Close after an exchange whose final response head arrived while the request was still being forwarded (review F4, strengthening option 2)
- RFC: RFC 9112 §9.3 ("A server MUST read the entire request message body or close the connection after sending its response; otherwise, the remaining data on a persistent connection would be misinterpreted as the next request"), §9.5 (early responses), §9.2 (pairing)
- Options: (a) as frozen (D-088): close only if the answer completes before the request (b) also close if the final head of the answer was consumed while the request was still in progress (c) close after every exchange whose request had a body
- Choice: (b). New ghost field `ConnView::early`, set by the step that consumes the final head while `cur` is Some (contract (vii): `final.early == old.early || (old.cur is Some && old.fin is None && final.fin is Some)`), never cleared; `exchange_closes` gains the disjunct `v.early`, so the step that completes such an answer must close (contract (iii)). `conn_inv` (f): `early` is set only after a final head or once its answer is complete.
- Rationale: An upstream that answers early without reading the body and keeps the connection (CL.0 / "server ignores body") parses the body as a further request; its answer to that request would arrive later and pair with the client's next request. Under (a) the exchange did not close when the body was completely forwarded before the early answer completed. Under (b) the upstream connection is never reused after an early final head, whatever the timing. (c) would cost keep-alive for every request with a body. Remaining race (late octets after a normal exchange, U-4) and shared client connections: S-16.
- Spec location: core/src/spec/connection.rs::ConnView::early, exchange_closes, conn_inv, view_start; conn_contract.rs::ConnectionCore::step (vii); sanity_m4.rs::pos_early_closes
- Status: decided

## D-097: Well-formed configurations bound the response-head growth (review F5)
- RFC: RFC 9110 §5.4 (field limits are the recipient's), §7.6.3 (Via); D-061 growth rule
- Options: (a) as frozen: `thm_pairing` / `thm_error_paired` vacuous when `inl.max_head_len + inl.max_fields + 68 + p` overflows `usize` (`adversarial::m4_vacuity`) (b) bound it in `conn_config_wf` and state that client limits exist (c) drop the `client_limits_ok` premise from `client_reading_unique`
- Choice: (b). `conn_config_wf` gains `inl.max_head_len + inl.max_fields + 68 + p <= usize::MAX`, `inl.max_line_len + 1 <= usize::MAX`, `inl.max_fields + 3 <= usize::MAX` (the exact expressions of `client_limits_ok`; `9 + p` is implied by the first). New theorem statement `thm_client_limits_exist`: `conn_config_wf(cfg) ==> exists ohl, obl. client_limits_ok(cfg, ohl, obl)`.
- Rationale: Makes every well-formed configuration one the pairing theorems speak about; the bound is far beyond any real limit. Validated at start-up (S-8).
- Spec location: core/src/spec/response_transform.rs::conn_config_wf; theorems_m4.rs::thm_client_limits_exist; sanity_m4.rs::pos_rc_client_limits_exist, neg_huge_resp_head_limit
- Status: decided

## D-098: The view only grows (review F9)
- RFC: RFC 9112 §9.2, §9.3.2 (order of requests and responses)
- Options: (a) as frozen: each step ensures `conn_inv` of the final view, unrelated to the old one (relies on uniqueness of the decomposition, U-2, unproved) (b) the complete requests and complete answers of the old view are prefixes of those of the new view
- Choice: (b): `ConnectionCore::step` ensures `old(self).view().reqs.is_prefix_of(final(self).view().reqs)` and `old(self).view().answers.is_prefix_of(final(self).view().answers)` (contract (vi)). The error is already monotone ((iv): it changes only from None).
- Rationale: The temporal reading of P-2/P-3 ("answer i was consumed while request i was the only one outstanding") then follows from the sequence of views, without a uniqueness theorem.
- Spec location: core/src/spec/conn_contract.rs::ConnectionCore::step (vi)
- Status: decided

## D-099: Shell obligations from the M4 review: drain, end of stream last, no shell-written octets, lingering close, no shared client connection (reviews F3, F4, F6, F7; amends D-092)
- RFC: RFC 9112 §8 (incomplete messages; a close-delimited response ends at closure), §6.3 rules 6 and 8, §9.6 ("servers typically close a connection in stages. First, the server performs a half-close by closing only the write side of the read/write connection. The server then continues to read from the connection until it receives a corresponding close by the client, or until the server is reasonably certain that its own TCP stack has received the client's acknowledgement"), §9.2
- Options: (a) leave the ordering of buffered octets and end of stream to the shell, unstated (b) state them as TCB.md obligations (c) also make the core consume all body octets that follow a head in the same step (exec change; does not replace (b), since only the shell knows what is buffered)
- Choice: (b). TCB.md S-14 (drain: re-call `step` with the remaining octets until it consumes 0 or closes, before waiting for more input on that side), S-15 (report `UpstreamEof` / `ClientEof` only after every octet received on that side was offered), S-16 (the client connection is not shared between users; front-end pooling is outside the guarantee), S-17 (the shell never writes octets of its own to either connection; on timeout it closes both without writing); S-2 amended to cover all four streams; S-9 amended with a lingering close of the client connection.
- Rationale: Without S-14/S-15 a shell that calls `step` once per read and then reports `UpstreamEof` makes the contract complete a close-delimited response with truncated content (F3, `adversarial::m4_eof_order`). Without S-17 a shell-generated 504 inside a forwarded body forges body octets (F6). Without the lingering close a TCP RST can destroy the early 413/400/502 the spec pairs correctly (F7). With S-1 and S-16 the blast radius of the inherent late-octet race (U-4) is one user's connection.
- Spec location: TCB.md §2a; core/src/spec/conn_contract.rs (module doc)
- Status: decided (trusted, not verified)

## D-100: Waiting on hopeless upstream input stays allowed (review F8, not amended)
- RFC: RFC 9112 §6.3 rule 5 (502 on an invalid response); RFC 9110 §15.6.3
- Options: (a) as frozen: 502 is allowed when `answer_hopeless`, waiting is also allowed until the head limit or the upstream end (b) require 502 when `answer_hopeless(ov.ub + input)` and nothing was consumed
- Choice: (a) for now. (b) would require the exec to decide `answer_hopeless` exactly on every prefix (status-line and field-level refusals), a larger exec and proof change than this amendment round.
- Rationale: Liveness only: the client waits until the S-7 timeout; no wrong answer is ever forwarded. Same stance as D-017 for requests.
- Spec location: core/src/spec/connection.rs::resp_waiting_justified, answer_hopeless
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (liveness; candidate for a later strengthening)

## D-101: A failed upstream connect is reported to the core as an upstream end of stream (M5)
- RFC: RFC 9110 §15.6.3 (502 Bad Gateway: "the server, while acting as a gateway or proxy, received an invalid response from an inbound server it accessed while attempting to fulfill the request"); RFC 9112 §9.6
- Options: (a) add `ConnEvent::UpstreamUnavailable` to the frozen contract (b) the shell reports `UpstreamEof` with no upstream octets (c) the shell writes its own 502
- Choice: (b). The shell opens the upstream lazily when the core first appends octets for it, so a request is always outstanding at that point; the existing contract then makes the core write the 502 and close. (c) is forbidden by S-17.
- Rationale: No contract change is needed and no octet reaches the client that the core did not write. An upstream that never accepted a connection is indistinguishable, for the client, from one that closed before answering. (a) would only make logs more precise.
- Spec location: shell/src/conn.rs (connect); core/src/spec/conn_contract.rs (UpstreamEof with a request outstanding)
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW) (lead's choice; the alternative is a contract extension)

## D-102: Routing is static per listener; the shell never routes on Host (M5)
- RFC: RFC 9110 §7.2 (Host), §7.4 (rejecting misdirected requests); RFC 9112 §3.2
- Options: (a) each listener is bound to exactly one allowlisted upstream (b) route on the Host field or request-target, parsed by the shell (c) route on a host table checked by the verified core
- Choice: (a). The configuration lists an `[[upstream]]` allowlist; every `[[listener]]` names one of them; validation refuses unknown names, duplicates and unresolvable addresses. Host is forwarded unchanged (absolute-form/Host agreement is still enforced by the core, D-051).
- Rationale: (b) puts unverified HTTP parsing back on the path the core verifies and lets a keep-alive connection switch upstreams mid-connection, weakening S-1. (c) needs a contract extension; a candidate for later.
- Spec location: shell/src/config.rs; docs/M5_SHELL_NOTES.md
- Status: decided (lead, 2026-11-20, under the user principle: do not restrict common clients unless clearly outside the RFC; rare in practice; was NEEDS-USER-REVIEW)

# Amendments 2026-11-20 (client compatibility)

The user decided (2026-11-20) the principle: do not restrict the behaviour of common clients such as curl unless it is clearly outside the RFC. Under it the user approved the four relaxations below. Each keeps the no-smuggling theorems (`thm_request_boundary`, T1 .. T5, `thm_end_to_end`) and the M4 pairing theorems (`thm_pairing`, `thm_answers_unique`, `thm_error_paired`, `thm_incomplete_never_read`) as stated before. Two auxiliary theorem statements are changed: `thm_bodiless_methods` (weaker for GET/DELETE, see D-104) and `thm_resp_framing_1xx_204` (204 case, see D-106); one clause of `thm_transform_clean` changes (Expect, D-105). New statements: `thm_get_delete_content_last`, `thm_forward_1xx_204_no_framing` (theorems_m4.rs).

## D-103: Request-target path and query: every VCHAR except "#" (amends D-049)
- RFC: RFC 3986 §3.3 ("pchar = unreserved / pct-encoded / sub-delims / ":" / "@""), §3.4 ("query = *( pchar / "/" / "?" )"), §2.1 (pct-encoded), §3.5 (fragment after "#"); RFC 9112 §3.2 ("No whitespace is allowed in the request-target"), §3.2.1, §3.2.2; RFC 9110 §4.1, §7.7 ("A proxy MUST NOT modify the "absolute-path" and "query" parts of the received target URI"); RFC 5234 B.1 (VCHAR = %x21-7E)
- Options: (a) RFC 3986 pchar / "/" / "?" only (D-049 as it was) (b) every VCHAR except "#", "%" only as "%" HEXDIG HEXDIG (c) every VCHAR
- Choice: (b). Newly accepted in origin-form and in the path/query of absolute-form: "[" "]" "{" "}" "|" "^" "`" DQUOTE "<" ">" "\" (e.g. "/?a[]=1&b={x}", curl's unencoded JSON or PHP-style array queries). Still refused: SP, HTAB and other CTLs, DEL, "#" (a fragment is never part of a request-target), obs-text (%x80-FF), a "%" not followed by two HEXDIG. Authority rules unchanged (D-050): the authority of an absolute-form target still ends at the first "/", "?" or "#" and must satisfy `is_authority`, so "http://a\b/" or "http://a[1]/" are refused. Host comparison (D-051) unchanged (it compares authorities only). The target is forwarded unchanged (origin-form) or as its path and query (absolute-form), never re-encoded.
- Rationale: The octets are VCHAR, so M1 (D-009) already delimits the target only at SP and CRLF: no framing or boundary question depends on them, and T1 .. T5 are unchanged. They are outside RFC 3986, but common clients send them and many servers accept them; refusing them restricted clients without a framing benefit. Deployment note (TCB.md / M3 notes U-7): a back-end that normalises "\" to "/" (Windows-style paths), or percent-decodes, may see a different path than an ACL or a router in front of it; "#" stays refused so that no component can cut the target at a fragment. Path ACLs are not part of the proxy's guarantee.
- Spec location: core/src/spec/target.rs::is_path_query_octet; sanity_m3.rs::pos_target_brackets (P13), neg_target_chars (N17), neg_a16_host_mismatch ("/#x")
- Status: decided (user-approved 2026-11-20)

## D-104: GET and DELETE may carry Content-Length content; the exchange then closes (amends D-066)
- RFC: RFC 9110 §9.3.1 ("content received in a GET request has no generally defined semantics, cannot alter the meaning or target of the request, and might lead some implementations to reject the request and close the connection because of its potential as a request smuggling attack"; "A client SHOULD NOT generate content in a GET request unless it is made directly to an origin server that has previously indicated ... that such a request has a purpose"), §9.3.5 (the same for DELETE), §9.3.2 (HEAD); RFC 9112 §6 ("Request message framing is independent of method semantics"), §9.3 ("A server MUST read the entire request message body or close the connection after sending its response"), §9.6
- Options: (a) refuse content on GET/HEAD/DELETE (D-066) (b) forward with Content-Length or chunked framing and keep the connection (D-055 before D-066) (c) forward GET/DELETE content only with Content-Length framing, refuse chunked, keep HEAD bodiless, and close both connections after the exchange
- Choice: (c). `request_acceptable`: HEAD (exact token) needs `framing_is_empty`; GET/DELETE need `!(framing is Chunked)`; case variants stay refused (D-095). New `content_on_get_delete(head, bl)` = method exactly "GET" or "DELETE" and framing ContentLength(n) with n > 0. M4: `closes_after` gains `content_on_get_delete(req, ..)`, so `exchange_closes` holds when such an answer completes (the step must close, contract (iii)) and the final response carries "connection: close"; `conn_inv` (g): no request is started after such a request. Content-Length 0 on GET/DELETE does not close.
- Rationale: Some APIs (search, Elasticsearch-style GET with a JSON body; DELETE with a body) are used through curl. Framing is method-independent (RFC 9112 §6), so RFC recipients (T3, T4) read the forwarded message exactly; that part of the guarantee is unchanged. WEAKENED guarantee: a back-end that ignores content on GET/DELETE (not RFC-compliant, A17, review M-1, `adversarial::m3_recipient::witness_a17_method_blind`) reads the content as a further request on that upstream connection and may execute it. Before D-104 the proxy never emitted such a message (`thm_bodiless_methods` said: no content on GET/HEAD/DELETE). Now the damage is confined: (1) no further request of the proxy follows on that upstream connection (`thm_get_delete_content_last`), so the hidden request cannot be paired with, or poison the answer to, another client request; (2) the connection is used by one client only (TCB.md S-1, S-16), so the hidden request carries only what this client could send anyway; (3) its answer is never delivered: either it arrives after the exchange closed, or it is upstream data with no request outstanding (P-4, D-089). What remains: the hidden request is executed by such a back-end with the client's own privileges as seen from the proxy (it bypasses any filter the proxy applies to request heads, e.g. D-058 TRACE/CONNECT, D-067 look-alikes, Host/target checks), i.e. it is as if the client had sent a second request the proxy would have refused. Chunked stays refused (user decision): curl does not send chunked GET/DELETE by default, so refusing it costs common clients nothing, and it keeps the newly admitted shape to one (a length-delimited body).
- Spec location: core/src/spec/transform.rs::content_on_get_delete, framing_is_empty, request_acceptable; response_transform.rs::closes_after; connection.rs::conn_inv (g), exchange_closes; theorems_m3.rs::thm_bodiless_methods (changed); theorems_m4.rs::thm_get_delete_content_last (new); sanity_m3.rs::pos_get_with_content (P14), neg_get_with_body (N14, now chunked and "get"), pos_get_content_length_zero (P10); sanity_m4.rs::pos_get_content_closes (P15)
- Status: decided (user-approved 2026-11-20) (weakens the A17 downstream guarantee for body-ignoring back-ends, as described)

## D-105: "Expect: 100-continue" is forwarded; any other Expect is answered 417 (supersedes D-059, D-093)
- RFC: RFC 9110 §10.1.1 ("Expect = #expectation"; "expectation = token [ "=" ( token / quoted-string ) parameters ]"; "The Expect field value is case-insensitive."; "The only expectation defined by this specification is "100-continue" (with no defined parameters)."; "A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed) status code"; "A client MUST NOT generate a 100-continue expectation in a request that does not include content."; proxy: "Upon receiving an HTTP/1.1 (or later) request that has a method, target URI, and complete header section that contains a 100-continue expectation and indicates a request content will follow, a proxy MUST either: send an immediate response with a final status code ... or forward the request toward the origin server by sending a corresponding request-line and header section to the next inbound server."; client: "A client that receives a 417 (Expectation Failed) status code in response to a request containing a 100-continue expectation SHOULD repeat that request without a 100-continue expectation"); §15.2, §15.2.1 (100 Continue), §15.5.18 (417); RFC 9110 §5.6.1.2 (list syntax)
- Options: Expect value: (a) exactly one Expect line whose value is "100-continue" ignoring case (b) any list containing only 100-continue members, OWS and empty elements allowed, several lines. Without content: (c) accept (d) refuse. Status for other expectations: (e) 417 permitted (D-093) (f) 417 required.
- Choice: (a), (d), (f). `expect_value_ok(fields)`: no Expect line, or exactly one, whose value (OWS already stripped by M1, D-014) equals "100-continue" up to ASCII case. Refused (strict where the list syntax leaves room): two Expect lines, "100-continue, 100-continue", "100-continue,", "100-continue;x", an empty value, any other expectation. With an accepted Expect the framing must announce content (not NoBody, not "Content-Length: 0"); otherwise the request is refused with 400 (the client broke a MUST NOT). The Expect line is forwarded unchanged (it is not dropped: not hop-by-hop; "Connection: Expect" would remove it as for any nominated field). Contract (conn_contract.rs (iv)): when the step closes on client octets with no request in progress and the input starts with an M1-accepted head whose Expect is not acceptable (`expect_head`, redefined), the error MUST be 417 (no longer merely permitted); a head with an acceptable "100-continue" refused for another reason gets 400. "Expect_" and other names are not look-alikes of "expect" (D-067 folding only maps "_" to "-", and "expect" has no "-"); "Expect" stays a special name, so nothing changes there.
- Rationale: curl sends "Expect: 100-continue" for larger uploads (and waits up to 1 s for the 100); refusing it broke curl uploads. RFC 9110 §10.1.1 proxy obligation: met by the existing design. The M3 progress clause (`waiting_is_justified`) forces the proxy to consume and forward a complete acceptable head at once (it may not wait for the body), which is "forward the request toward the origin server by sending a corresponding request-line and header section". The upstream's 100 (Continue) is an interim response: while the request body is in progress (`cur` Some) upstream octets are read and forwarded (D-088), interim heads are forwarded at once (D-081, `current_ok` writes `emit_interims`), and the client is read meanwhile (`want_client_read` while not `awaiting_response`). If the upstream answers with a final response before the body was sent (e.g. 401, 413, 417), the final head is consumed while `cur` is Some, so `early` is set (D-096) and, when that answer completes, both connections close (D-088 early-answer case; `exchange_closes` first or second disjunct); the client may then retry on a new connection. A 417 written by the proxy is still never written while a request is outstanding (D-094): a started request carries no Expect or exactly 100-continue, which the proxy meets by forwarding. 417 is required because the RFC client behaviour on 417 (retry without the expectation) is the useful one, and `expect_head` decides it from the head alone.
- Spec location: core/src/spec/transform.rs::v_100_continue, expect_value_ok, has_expect, request_acceptable; connection.rs::expect_head, error_justified, current_ok (comment); conn_contract.rs::ConnectionCore::step (iv); theorems_m3.rs::thm_transform_clean (Expect clause changed); sanity_m3.rs::pos_post_expect_continue (P12), neg_expect (N11); sanity_m4.rs::pos_expect_foo_417 (P14)
- Status: decided (user-approved 2026-11-20)

## D-106: A 204 with exactly "Content-Length: 0" is accepted; the line is removed (amends D-077)
- RFC: RFC 9110 §8.6 ("A server MUST NOT send a Content-Length header field in any response with a status code of 1xx (Informational) or 204 (No Content)"); RFC 9112 §6.1 (the same for Transfer-Encoding), §6.3 rule 1 ("Any response ... with a 1xx (Informational), 204 (No Content), or 304 (Not Modified) status code is always terminated by the first empty line after the header fields, regardless of the header fields present in the message")
- Options: (a) refuse every framing line on 1xx/204 (D-077) (b) on 204 accept exactly one "Content-Length: 0" and no Transfer-Encoding, remove it when forwarding (c) ignore all framing lines on 1xx/204 (rule 1)
- Choice: (b). In `response_framing` a 204 whose M2 framing is ContentLength(0) (i.e. exactly one Content-Length line, value exactly "0" since D-026 refuses "00", no Transfer-Encoding, no look-alike) is NoBody. Everything else on 1xx/204 stays Invalid (502): any Transfer-Encoding, any other Content-Length value, two lines, "Content-Length: 0" on a 1xx. `resp_framing_fields` writes no framing line for 1xx/204, so the forwarded 204 has no Content-Length (the proxy is the server toward the client and must not send one). Framing stays NoBody.
- Rationale: Deployed servers and frameworks send "Content-Length: 0" on 204. The line announces the same length rule 1 implies, so no recipient can disagree about where the response ends; removing it keeps the proxy's own output RFC-conforming. Response-splitting shapes are still refused for every status (`thm_resp_framing_attacks` unchanged).
- Spec location: core/src/spec/response_framing.rs::response_framing (first branch); response_transform.rs::resp_framing_fields; theorems_m4.rs::thm_resp_framing_1xx_204 (changed), thm_forward_1xx_204_no_framing (new); sanity_m4.rs::pos_204_cl0 (P13), neg_framing_on_204_and_1xx (N9)
- Status: decided (user-approved 2026-11-20)
