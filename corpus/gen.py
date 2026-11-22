#!/usr/bin/env python3
"""Generator for the ironhttp attack corpus (corpus/attacks/**, corpus/valid/**, corpus/SAMPLES.md).

Every sample is an exact byte string (CRLF / bare LF / NUL all matter), so the samples are
written from Python bytes literals rather than edited by hand.  Run from anywhere:

    python3 corpus/gen.py            # (re)write all samples and corpus/SAMPLES.md
    python3 corpus/gen.py --check    # exit 1 if the files on disk differ from the generator

Expectation column ("M1 head"), in terms of the strict ironhttp head parser:

    reject-head  the request head itself is malformed under the project's strict reading of
                 RFC 9112 (bare LF, whitespace before colon, obs-fold, CTL bytes, bad request line ...)
    head-ok      the head is syntactically valid; the attack lives in framing semantics
                 (Content-Length / Transfer-Encoding / chunked body / Host), i.e. M2/M3
    limit        the head is syntactically valid but exceeds the size limits the tests run
                 ironhttp with (D-015; difftest::ironhttp::TEST_LIMITS): max_head_len 65536,
                 max_line_len 16384 (CRLF not counted), max_fields 128. Must be rejected.

Second expectation column ("M2 request"): verdict of the whole-request pipeline (head parser,
framing, body decoder) with the test limits and difftest::request::TEST_BODY_LIMITS - see the
block "M2 expectations" near the end of this file.

Project policy assumed here (as given to the tester for M1): only "HTTP/1.1"; method = token;
request-target = 1*(%x21-7E); exactly one SP between request-line parts; CRLF only; no leading
blank lines; field-name = token directly followed by ":"; field-value bytes are
SP / HTAB / %x21-7E / %x80-FF with surrounding OWS stripped (may be empty).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CRLF = b"\r\n"
SAMPLES = []  # (relative path, class id, expect, description, bytes)

CLASSES = {
    "A01": "A01-cl-te",
    "A02": "A02-te-cl",
    "A03": "A03-te-case",
    "A04": "A04-te-whitespace",
    "A05": "A05-te-duplicate",
    "A06": "A06-te-list",
    "A07": "A07-cl-duplicate",
    "A08": "A08-cl-malformed",
    "A09": "A09-space-before-colon",
    "A10": "A10-obs-fold",
    "A11": "A11-bare-lf-cr",
    "A12": "A12-nul-ctl",
    "A13": "A13-chunk-size-overflow",
    "A14": "A14-chunk-ext",
    "A15": "A15-oversized",
    "A16": "A16-absolute-form-host",
    "A17": "A17-body-on-bodiless",
    "A18": "A18-trailers",
    # M4: response-side classes. Samples are UPSTREAM octets (`*.resp`), see RESP_SAMPLES.
    "A19": "A19-resp-framing",
    "A20": "A20-resp-head",
    "A21": "A21-resp-bodiless",
    "A22": "A22-resp-queue",
    "A23": "A23-resp-close-delimited",
}
_counters = {}


def add(cls, slug, data, expect, desc, m2=None):
    """m2: the expected whole-request verdict kind (see M2 below); None = from the table M2_KIND."""
    assert expect in ("reject-head", "head-ok", "limit"), expect
    assert "|" not in desc and "\n" not in desc, desc
    n = _counters.get(cls, 0) + 1
    _counters[cls] = n
    if cls == "valid":
        rel = "valid/%02d-%s.http" % (n, slug)
    else:
        rel = "attacks/%s/%02d-%s.http" % (CLASSES[cls], n, slug)
    SAMPLES.append((rel, cls, expect, desc, bytes(data), m2))
    return rel


def head(request_line, *fields):
    """Well-formed head: every line CRLF-terminated, then the empty line."""
    return b"".join(l + CRLF for l in (request_line,) + fields) + CRLF


def chunked(*chunks):
    out = b""
    for c in chunks:
        out += b"%x" % len(c) + CRLF + c + CRLF
    return out + b"0" + CRLF + CRLF


def cl(n):
    return b"Content-Length: %d" % n


POST = b"POST / HTTP/1.1"
GET = b"GET / HTTP/1.1"
HOST = b"Host: localhost"
TE = b"Transfer-Encoding: chunked"
SMUG = b"GET /admin HTTP/1.1\r\nHost: localhost\r\n\r\n"
GPOST = b"G"  # PortSwigger's classic "GPOST" prefix

# ---------------------------------------------------------------- A01 CL.TE
c = "A01"
body = b"0\r\n\r\nSMUGGLED"
add(c, "classic", head(POST, HOST, cl(len(body)), TE) + body, "head-ok",
    "Classic CL.TE (PortSwigger): CL covers `0 CRLF CRLF SMUGGLED`, TE: chunked ends the body at the zero chunk. M2: reject, both CL and TE present")
add(c, "te-first", head(POST, HOST, TE, cl(len(body))) + body, "head-ok",
    "As 01 with Transfer-Encoding before Content-Length. M2: reject")
body = b"0\r\n\r\n" + SMUG
add(c, "full-request", head(POST, HOST, cl(len(body)), TE) + body, "head-ok",
    "CL.TE with a complete second request (GET /admin) after the zero chunk. M2: reject")
body = b"1\r\nG\r\n0\r\n\r\n"
add(c, "gpost", head(POST, HOST, b"Content-Length: 6", TE) + b"0\r\n\r\n" + GPOST, "head-ok",
    "CL.TE `GPOST` probe: CL 6 covers `0 CRLF CRLF G`; a TE back-end leaves `G` to prefix the next request. M2: reject")
add(c, "cl-zero", head(POST, HOST, b"Content-Length: 0", TE) + chunked(b"hello") + SMUG, "head-ok",
    "CL: 0 together with TE: chunked and a chunked body (0.TE flavour): a CL parser sees the chunked body as the next request. M2: reject")
add(c, "consistent", head(POST, HOST, cl(len(chunked(b"hello"))), TE) + chunked(b"hello"), "head-ok",
    "CL and TE both present and *consistent* (CL equals the length of the chunked encoding). Still both present. M2: reject")

# ---------------------------------------------------------------- A02 TE.CL
c = "A02"
add(c, "classic", head(POST, HOST, b"Content-Length: 3", TE) + b"8\r\nSMUGGLED\r\n0\r\n\r\n", "head-ok",
    "Classic TE.CL (PortSwigger): chunked body is complete, CL 3 covers only `8 CRLF`; a CL back-end treats the rest as a new request. M2: reject")
inner = b"GPOST / HTTP/1.1\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: 15\r\n\r\nx=1"
body = b"%x" % len(inner) + CRLF + inner + CRLF + b"0" + CRLF + CRLF
add(c, "gpost", head(POST, HOST, b"Content-Type: application/x-www-form-urlencoded", b"Content-Length: 4", TE) + body, "head-ok",
    "PortSwigger TE.CL lab payload: chunk carries a complete GPOST request, CL 4 covers only the chunk-size line. M2: reject")
add(c, "cl-zero", head(POST, HOST, TE, b"Content-Length: 0") + chunked(SMUG), "head-ok",
    "TE.CL with CL: 0: a CL back-end sees no body at all and parses the chunk stream as requests. M2: reject")
inner = SMUG
add(c, "te-0-options", head(b"OPTIONS / HTTP/1.1", HOST, TE) + b"%x" % len(inner) + CRLF + inner + CRLF + b"0\r\n\r\n", "head-ok",
    "TE.0 (2024/2025 desync research): only TE: chunked, no CL, on OPTIONS; a back-end that ignores TE on bodiless methods sees the chunk content as requests. Head and framing are valid: M2 must frame it as chunked, M3 must forward with explicit framing")
add(c, "http10-te", head(b"POST / HTTP/1.0", HOST, b"Content-Length: 3", TE) + b"8\r\nSMUGGLED\r\n0\r\n\r\n", "reject-head",
    "TE.CL sent as HTTP/1.0 (RFC 9112 6.1: TE in a 1.0 message is faulty framing). Rejected already in M1: version is not HTTP/1.1")

# ---------------------------------------------------------------- A03 TE value variants (TE only, no CL)
c = "A03"


def te_only(value, body=chunked(b"hello")):
    return head(POST, HOST, b"Transfer-Encoding: " + value) + body


add(c, "capital-c", te_only(b"Chunked"), "head-ok",
    "`Transfer-Encoding: Chunked`. M2: accept as chunked (transfer-coding names are case-insensitive)")
add(c, "upper", te_only(b"CHUNKED"), "head-ok", "`Transfer-Encoding: CHUNKED`. M2: accept as chunked")
add(c, "mixed", te_only(b"cHuNkEd"), "head-ok", "`Transfer-Encoding: cHuNkEd`. M2: accept as chunked")
add(c, "name-lower", head(POST, HOST, b"transfer-encoding: chunked") + chunked(b"hello"), "head-ok",
    "Lower-case field name `transfer-encoding`. M2: accept as chunked (field names are case-insensitive)")
add(c, "name-upper", head(POST, HOST, b"TRANSFER-ENCODING: chunked") + chunked(b"hello"), "head-ok",
    "Upper-case field name `TRANSFER-ENCODING`. M2: accept as chunked")
add(c, "xchunked", te_only(b"xchunked"), "head-ok",
    "Kettle: `Transfer-Encoding: xchunked` (substring match finds chunked). M2: reject, unknown coding")
add(c, "chunkedx", te_only(b"chunkedx"), "head-ok", "`Transfer-Encoding: chunkedx` (prefix match). M2: reject")
add(c, "chunk", te_only(b"chunk"), "head-ok", "`Transfer-Encoding: chunk`. M2: reject")
add(c, "quoted", te_only(b'"chunked"'), "head-ok", "`Transfer-Encoding: \"chunked\"` (quoted). M2: reject")
add(c, "kelvin", te_only(b"chun\xe2\x84\xaaed"), "head-ok",
    "`chunKed` with U+212A KELVIN SIGN (UTF-8 E2 84 AA) which Unicode-lowercases to `k`. Bytes are obs-text so the head is valid. M2: reject")
add(c, "identity", te_only(b"identity", b"hello"), "head-ok",
    "`Transfer-Encoding: identity` alone (obsolete coding, body would be read-until-close). M2: reject")
add(c, "param", te_only(b"chunked;q=1"), "head-ok", "`Transfer-Encoding: chunked;q=1` (parameter on chunked). M2: reject")

# ---------------------------------------------------------------- A04 TE whitespace obfuscation (Kettle style: CL + TE)
c = "A04"
body = b"0\r\n\r\nSMUGGLED"


def clte(te_line, pre=()):
    return head(POST, HOST, cl(len(body)), *(tuple(pre) + (te_line,))) + body


add(c, "space-before-colon", clte(b"Transfer-Encoding : chunked"), "reject-head",
    "Kettle: `Transfer-Encoding : chunked` (SP before colon). RFC 9112 5.1: MUST reject")
add(c, "tab-before-colon", clte(b"Transfer-Encoding\t: chunked"), "reject-head",
    "Kettle: `Transfer-Encoding<TAB>: chunked`")
add(c, "leading-space-line", head(POST, b" Transfer-Encoding: chunked", HOST, cl(len(body))) + body, "reject-head",
    "Kettle: field line starting with SP directly after the request line (` Transfer-Encoding: chunked`)")
add(c, "vtab-value", clte(b"Transfer-Encoding: \x0bchunked"), "reject-head",
    "Kettle: vertical tab (0x0B) before the value. VT is a CTL, not OWS")
add(c, "formfeed-value", clte(b"Transfer-Encoding: \x0cchunked"), "reject-head", "Form feed (0x0C) before the value")
add(c, "vtab-name", clte(b"Transfer-Encoding\x0b: chunked"), "reject-head", "Vertical tab between field name and colon")
add(c, "trailing-cr", clte(b"Transfer-Encoding: chunked\r"), "reject-head",
    "Value followed by an extra CR (`chunked CR CR LF`): bare CR inside the field line")
add(c, "tab-value", clte(b"Transfer-Encoding:\tchunked"), "head-ok",
    "Kettle: `Transfer-Encoding:<TAB>chunked`. HTAB is legal OWS, so after stripping the value is exactly `chunked`. M2: reject only because CL is also present (see valid/ for the TE-only twin, which must be accepted)")
add(c, "trailing-tab", clte(b"Transfer-Encoding: chunked\t"), "head-ok",
    "`chunked<TAB>` (trailing OWS). Value is `chunked` after stripping. M2: reject because of CL+TE")
add(c, "no-space", clte(b"Transfer-Encoding:chunked"), "head-ok",
    "`Transfer-Encoding:chunked` (no OWS). Legal. M2: reject because of CL+TE")
add(c, "inner-space", clte(b"Transfer-Encoding: chu nked"), "head-ok",
    "Space inside the value (`chu nked`). M2: reject, unknown coding (and CL+TE)")
add(c, "x-space", clte(b"Transfer-Encoding: x chunked"), "head-ok",
    "`Transfer-Encoding: x chunked` (junk token then chunked). M2: reject")
add(c, "nbsp", clte(b"Transfer-Encoding: \xa0chunked"), "head-ok",
    "0xA0 (Latin-1 NBSP) before chunked. obs-text, so not OWS and not stripped. M2: reject")
add(c, "underscore-name", clte(b"Transfer_Encoding: chunked"), "head-ok",
    "`Transfer_Encoding` (underscore is a tchar; CGI-style gateways map `_` and `-` to the same variable). A different, unknown field: M2 frames by CL; M3 note: forwarding it verbatim may confuse such back-ends")

# ---------------------------------------------------------------- A05 duplicate TE
c = "A05"
add(c, "chunked-identity", clte(b"Transfer-Encoding: identity", pre=(TE,)), "head-ok",
    "Kettle: `Transfer-Encoding: chunked` then `Transfer-Encoding: identity` (plus CL). M2: reject")
add(c, "identity-chunked", clte(TE, pre=(b"Transfer-Encoding: identity",)), "head-ok",
    "`Transfer-Encoding: identity` then `chunked` (plus CL). M2: reject")
add(c, "chunked-chunked", head(POST, HOST, TE, TE) + chunked(b"hello"), "head-ok",
    "Two identical `Transfer-Encoding: chunked` lines, no CL (equivalent to `chunked, chunked`: double chunking). M2: reject")
add(c, "chunked-empty", head(POST, HOST, TE, b"Transfer-Encoding:") + chunked(b"hello"), "head-ok",
    "`Transfer-Encoding: chunked` then an empty Transfer-Encoding. M2: reject")
add(c, "gzip-chunked", head(POST, HOST, b"Transfer-Encoding: gzip", TE) + chunked(b"hello"), "head-ok",
    "`gzip` then `chunked` on two lines: RFC-legal (chunked is final) but strict policy does not decode gzip. M2: reject")
add(c, "mixed-case-names", head(POST, HOST, TE, b"transfer-encoding: x") + chunked(b"hello"), "head-ok",
    "Duplicate with different name case: `Transfer-Encoding: chunked` + `transfer-encoding: x`. M2: reject")
add(c, "chunked-cl-between", head(POST, HOST, TE, cl(len(body)), b"Transfer-Encoding: identity") + body, "head-ok",
    "TE: chunked, CL, TE: identity (last-wins vs first-wins parsers disagree). M2: reject")

# ---------------------------------------------------------------- A06 TE comma lists
c = "A06"
add(c, "chunked-identity", te_only(b"chunked, identity"), "head-ok",
    "`chunked, identity`: chunked is not the final coding. M2: reject")
add(c, "identity-chunked", te_only(b"identity, chunked"), "head-ok", "`identity, chunked`. M2: reject")
add(c, "gzip-chunked", te_only(b"gzip, chunked"), "head-ok",
    "`gzip, chunked`: RFC-legal, chunked final; strict policy accepts only exactly `chunked`. M2: reject")
add(c, "chunked-chunked", te_only(b"chunked, chunked"), "head-ok",
    "`chunked, chunked` (RFC 9112 6.1: MUST NOT apply chunked more than once). M2: reject")
add(c, "trailing-comma", te_only(b"chunked,"), "head-ok", "`chunked,` (empty trailing list element). M2: reject")
add(c, "leading-comma", te_only(b", chunked"), "head-ok", "`, chunked` (empty leading list element). M2: reject")
add(c, "double-comma", te_only(b"chunked,,chunked"), "head-ok", "`chunked,,chunked`. M2: reject")
add(c, "no-space", te_only(b"identity,chunked"), "head-ok", "`identity,chunked` without OWS. M2: reject")
add(c, "with-cl", clte(b"Transfer-Encoding: chunked, identity"), "head-ok",
    "`chunked, identity` plus Content-Length (Kettle CL.TE via list). M2: reject")

# ---------------------------------------------------------------- A07 duplicate CL
c = "A07"
add(c, "same", head(POST, HOST, b"Content-Length: 5", b"Content-Length: 5") + b"hello", "head-ok",
    "Two identical Content-Length lines. RFC 9110 8.6 allows collapsing identical values; strict policy. M2: reject")
add(c, "differ-short-first", head(POST, HOST, b"Content-Length: 0", cl(len(SMUG))) + SMUG, "head-ok",
    "CL.CL: `Content-Length: 0` then the real length; first-wins sees a smuggled GET /admin. M2: reject")
add(c, "differ-long-first", head(POST, HOST, cl(len(SMUG)), b"Content-Length: 0") + SMUG, "head-ok",
    "CL.CL with the order reversed (last-wins sees the smuggled request). M2: reject")
add(c, "differ-5-6", head(POST, HOST, b"Content-Length: 5", b"Content-Length: 6") + b"helloG", "head-ok",
    "`Content-Length: 5` and `Content-Length: 6`. M2: reject")
add(c, "list-same", head(POST, HOST, b"Content-Length: 5, 5") + b"hello", "head-ok",
    "`Content-Length: 5, 5` (comma list, identical members). M2: reject")
add(c, "list-differ", head(POST, HOST, b"Content-Length: 5, 6") + b"helloG", "head-ok",
    "`Content-Length: 5, 6`. M2: reject")
add(c, "list-no-space", head(POST, HOST, b"Content-Length: 5,5") + b"hello", "head-ok", "`Content-Length: 5,5`. M2: reject")
add(c, "case-names", head(POST, HOST, b"Content-Length: 0", b"content-length: " + b"%d" % len(SMUG)) + SMUG, "head-ok",
    "Duplicate with different name case (`Content-Length` / `content-length`). M2: reject")

# ---------------------------------------------------------------- A08 malformed CL
c = "A08"


def clv(value, body=b"hello"):
    return head(POST, HOST, b"Content-Length: " + value) + body


add(c, "plus", clv(b"+5"), "head-ok", "`Content-Length: +5` (sign accepted by strtol/parseInt-style parsers). M2: reject")
add(c, "minus", clv(b"-5"), "head-ok", "`Content-Length: -5`. M2: reject")
add(c, "minus-zero", clv(b"-0"), "head-ok", "`Content-Length: -0`. M2: reject")
add(c, "hex", clv(b"0x5"), "head-ok", "`Content-Length: 0x5`. M2: reject")
add(c, "leading-zero", clv(b"05"), "head-ok",
    "`Content-Length: 05`. Matches the RFC ABNF 1*DIGIT, but octal-minded parsers differ; INDEX.md says reject. M2: reject (needs a SPEC_DECISIONS entry)")
add(c, "octal-010", clv(b"010", b"0123456789"), "head-ok",
    "`Content-Length: 010` with a 10-byte body: decimal 10 vs octal 8. M2: reject (leading zero)")
add(c, "extra-ows", head(POST, HOST, b"Content-Length:  \t 5 \t") + b"hello", "head-ok",
    "`Content-Length:<SP><SP><TAB><SP>5<SP><TAB>`: only OWS around the value, which is `5` after stripping. Control sample: M2 must *accept* with length 5")
add(c, "inner-space", clv(b"5 5"), "head-ok", "`Content-Length: 5 5`. M2: reject")
add(c, "decimal-point", clv(b"5.0"), "head-ok", "`Content-Length: 5.0`. M2: reject")
add(c, "exponent", clv(b"5e0"), "head-ok", "`Content-Length: 5e0`. M2: reject")
add(c, "trailing-junk", clv(b"5abc"), "head-ok", "`Content-Length: 5abc` (atoi stops at junk). M2: reject")
add(c, "empty", head(POST, HOST, b"Content-Length:") + b"hello", "head-ok", "Empty Content-Length value. M2: reject")
add(c, "u64-plus-1", clv(b"18446744073709551616"), "head-ok",
    "2^64: overflows u64 (wraps to 0). M2: reject")
add(c, "u64-wrap-5", clv(b"18446744073709551621"), "head-ok",
    "2^64+5: wraps to 5 in unchecked u64 arithmetic, exactly the body length. M2: reject")
add(c, "u32-wrap-5", clv(b"4294967301"), "head-ok",
    "2^32+5: wraps to 5 in 32-bit parsers. Valid 1*DIGIT; M2: frame as 4294967301 bytes (body incomplete here) or reject by a size bound, never treat as 5")
add(c, "i64-plus-1", clv(b"9223372036854775808"), "head-ok",
    "2^63: overflows signed 64-bit (negative in off_t parsers). Valid 1*DIGIT that fits u64; M2: never negative/short")
add(c, "huge", clv(b"9" * 40), "head-ok", "40 nines. M2: reject (overflow)")
add(c, "arabic-digit", clv(b"\xd9\xa5"), "head-ok",
    "U+0665 ARABIC-INDIC DIGIT FIVE in UTF-8 (Unicode-aware digit parsers read 5). obs-text bytes, head valid. M2: reject")
add(c, "comma-prefix", clv(b",5"), "head-ok", "`Content-Length: ,5`. M2: reject")

# ---------------------------------------------------------------- A09 whitespace before colon
c = "A09"
add(c, "cl-space", head(POST, HOST, b"Content-Length : 5") + b"hello", "reject-head",
    "`Content-Length : 5`. RFC 9112 5.1: no whitespace between field name and colon, MUST reject with 400")
add(c, "cl-tab", head(POST, HOST, b"Content-Length\t: 5") + b"hello", "reject-head", "`Content-Length<TAB>: 5`")
add(c, "te-space", head(POST, HOST, b"Transfer-Encoding : chunked") + chunked(b"hello"), "reject-head",
    "`Transfer-Encoding : chunked` without CL")
add(c, "te-two-spaces", head(POST, HOST, b"Transfer-Encoding  : chunked") + chunked(b"hello"), "reject-head",
    "Two spaces before the colon")
add(c, "host-space", head(GET, b"Host : localhost"), "reject-head", "`Host : localhost`")
add(c, "x-tab", head(GET, HOST, b"X-Foo\t: bar"), "reject-head", "`X-Foo<TAB>: bar` on an unimportant header")
add(c, "cl-shadow", head(POST, HOST, b"Content-Length: 0", b"Content-Length : " + b"%d" % len(SMUG)) + SMUG, "reject-head",
    "Proper `Content-Length: 0` plus `Content-Length : N`: lenient parsers that trim the name see two different lengths")
add(c, "space-in-name", head(GET, HOST, b"Foo bar: baz"), "reject-head", "Space inside the field name (`Foo bar: baz`)")
add(c, "no-colon", head(GET, HOST, b"Foo"), "reject-head", "Field line without any colon")
add(c, "empty-name", head(GET, HOST, b": value"), "reject-head", "Empty field name (line starts with a colon)")

# ---------------------------------------------------------------- A10 obs-fold
c = "A10"
add(c, "simple", GET + CRLF + HOST + CRLF + b"X-Foo: bar\r\n baz\r\n" + CRLF, "reject-head",
    "obs-fold: `X-Foo: bar CRLF SP baz`. RFC 9112 5.2: reject (or replace with SP); strict policy rejects")
add(c, "tab", GET + CRLF + HOST + CRLF + b"X-Foo: bar\r\n\tbaz\r\n" + CRLF, "reject-head", "obs-fold with HTAB continuation")
add(c, "te-folded-value", POST + CRLF + HOST + CRLF + b"Transfer-Encoding:\r\n chunked\r\n" + CRLF + chunked(b"hello"), "reject-head",
    "`Transfer-Encoding: CRLF SP chunked`: empty TE for line-based parsers, chunked for unfolding parsers")
add(c, "cl-folded-value", POST + CRLF + HOST + CRLF + b"Content-Length:\r\n 5\r\n" + CRLF + b"hello", "reject-head",
    "`Content-Length: CRLF SP 5`")
add(c, "hidden-te", POST + CRLF + HOST + CRLF + cl(len(body)) + CRLF + b"X-Foo: bar\r\n Transfer-Encoding: chunked\r\n" + CRLF + body, "reject-head",
    "Kettle: a whole `Transfer-Encoding: chunked` line hidden as the continuation of X-Foo (CL.TE between unfolding and non-unfolding parsers)")
add(c, "after-request-line", GET + CRLF + b" Host: localhost\r\n" + CRLF, "reject-head",
    "Whitespace-preceded line directly after the request line (RFC 9112 2.2: reject or consume)")
add(c, "whitespace-only-line", GET + CRLF + HOST + CRLF + b"X-Foo: bar\r\n \r\n" + CRLF, "reject-head",
    "Continuation line that contains only a space")
add(c, "multi", GET + CRLF + HOST + CRLF + b"X-Foo: a\r\n b\r\n\tc\r\n" + CRLF, "reject-head", "Two consecutive continuation lines")

# ---------------------------------------------------------------- A11 bare LF / bare CR
c = "A11"
add(c, "all-lf", b"GET / HTTP/1.1\nHost: localhost\n\n", "reject-head",
    "Every line terminated by a bare LF (RFC 9112 2.2 MAY accept; strict policy rejects)")
add(c, "lf-request-line", b"GET / HTTP/1.1\nHost: localhost\r\n\r\n", "reject-head", "Bare LF after the request line only")
add(c, "lf-field-hides-te", b"POST / HTTP/1.1\r\nHost: localhost\r\n" + cl(len(body)) + b"\r\nX-Foo: bar\nTransfer-Encoding: chunked\r\n\r\n" + body, "reject-head",
    "Kettle: `X-Foo: bar LF Transfer-Encoding: chunked`: one header for CRLF-only parsers, two for LF-tolerant ones")
add(c, "lf-final", b"GET / HTTP/1.1\r\nHost: localhost\r\n\n", "reject-head", "Head terminated by `CRLF LF` instead of `CRLF CRLF`")
add(c, "lf-final-then-request", b"GET / HTTP/1.1\r\nHost: localhost\r\n\nGET /admin HTTP/1.1\r\nHost: localhost\r\n\r\n", "reject-head",
    "As 04 followed by a second request: an LF-tolerant parser sees two requests, a strict one sees a field line `GET /admin HTTP/1.1`")
add(c, "cr-in-value-hides-te", b"POST / HTTP/1.1\r\nHost: localhost\r\n" + cl(len(body)) + b"\r\nX-Foo: bar\rTransfer-Encoding: chunked\r\n\r\n" + body, "reject-head",
    "Bare CR inside a field value (`bar CR Transfer-Encoding: chunked`); CR-as-line-terminator parsers see TE")
add(c, "all-cr", b"GET / HTTP/1.1\rHost: localhost\r\r", "reject-head", "CR-only line endings")
add(c, "cr-in-target", b"GET /a\rb HTTP/1.1\r\nHost: localhost\r\n\r\n", "reject-head", "Bare CR inside the request-target")
add(c, "lf-in-target", b"GET /a\nX: b HTTP/1.1\r\nHost: localhost\r\n\r\n", "reject-head", "Bare LF inside the request-target")
add(c, "lfcr", b"GET / HTTP/1.1\n\rHost: localhost\n\r\n\r", "reject-head", "Reversed terminators (LF CR)")
add(c, "crcrlf", b"GET / HTTP/1.1\r\r\nHost: localhost\r\r\n\r\r\n", "reject-head", "`CR CR LF` line terminators")
add(c, "leading-crlf", b"\r\nGET / HTTP/1.1\r\nHost: localhost\r\n\r\n", "reject-head",
    "Empty line before the request line (RFC 9112 2.2 SHOULD ignore at least one; strict policy rejects - needs a SPEC_DECISIONS entry)")
add(c, "leading-lf", b"\nGET / HTTP/1.1\r\nHost: localhost\r\n\r\n", "reject-head", "Bare LF before the request line")
add(c, "chunk-size-lf", head(POST, HOST, TE) + b"5\nhello\r\n0\r\n\r\n", "head-ok",
    "Chunk framing: bare LF after the chunk size. M2: reject")
add(c, "chunk-data-lf", head(POST, HOST, TE) + b"5\r\nhello\n0\r\n\r\n", "head-ok",
    "Chunk framing: bare LF after the chunk data. M2: reject")
add(c, "chunk-last-lf", head(POST, HOST, TE) + b"5\r\nhello\r\n0\n\n", "head-ok",
    "Chunk framing: last chunk and trailer section terminated by bare LFs. M2: reject")
add(c, "chunk-size-cr", head(POST, HOST, TE) + b"5\rhello\r\n0\r\n\r\n", "head-ok",
    "Chunk framing: bare CR after the chunk size. M2: reject")
add(c, "chunk-lf-smuggle", head(POST, HOST, TE) + b"2\r\nxx\r\n2d\nxx\r\n0\r\n\r\n" + SMUG + b"\r\n0\r\n\r\n", "head-ok",
    "Chunk-size line ended by bare LF so that LF-tolerant and strict chunk parsers disagree on where the body ends (2025 chunk-terminator desync family). M2: reject at the bare LF")

# ---------------------------------------------------------------- A12 NUL / control bytes
c = "A12"
add(c, "nul-in-value", head(GET, HOST, b"X-Foo: a\x00b"), "reject-head", "NUL inside a field value")
add(c, "nul-in-name", head(GET, HOST, b"X-F\x00oo: ab"), "reject-head", "NUL inside a field name")
add(c, "nul-in-target", head(b"GET /a\x00b HTTP/1.1", HOST), "reject-head", "NUL inside the request-target")
add(c, "nul-in-method", head(b"G\x00ET / HTTP/1.1", HOST), "reject-head", "NUL inside the method")
add(c, "nul-after-cl", head(POST, HOST, b"Content-Length: 5\x00") + b"hello", "reject-head",
    "`Content-Length: 5 NUL` (C-string parsers stop at NUL and read 5)")
add(c, "nul-after-te", head(POST, HOST, cl(len(body)), b"Transfer-Encoding: chunked\x00") + body, "reject-head",
    "`Transfer-Encoding: chunked NUL` plus CL")
add(c, "nul-truncates-name", head(POST, HOST, cl(len(body)), b"Transfer-Encoding\x00X: chunked") + body, "reject-head",
    "`Transfer-Encoding NUL X: chunked`: name truncated at NUL by C-string code")
add(c, "del-in-value", head(GET, HOST, b"X-Foo: a\x7fb"), "reject-head", "DEL (0x7F) inside a field value")
add(c, "soh-in-value", head(GET, HOST, b"X-Foo: a\x01b"), "reject-head", "0x01 inside a field value")
add(c, "esc-in-value", head(GET, HOST, b"X-Foo: \x1b[31mred"), "reject-head", "ESC (0x1B) inside a field value (log injection)")
add(c, "backspace-in-value", head(POST, HOST, b"Content-Length: 50\x085") + b"hello", "reject-head", "Backspace (0x08) inside Content-Length")
add(c, "vt-in-name", head(GET, HOST, b"X-\x0bFoo: bar"), "reject-head", "Vertical tab inside a field name")
add(c, "del-in-target", head(b"GET /\x7f HTTP/1.1", HOST), "reject-head", "DEL inside the request-target")
add(c, "obs-text-in-name", head(GET, HOST, b"X-F\xf6\xf6: bar"), "reject-head", "Bytes >= 0x80 inside a field name (not tchar)")
add(c, "obs-text-in-target", head(b"GET /caf\xc3\xa9 HTTP/1.1", HOST), "reject-head",
    "Bytes >= 0x80 (raw UTF-8) inside the request-target; policy: target is 1*(%x21-7E)")
add(c, "tab-in-target", head(b"GET /a\tb HTTP/1.1", HOST), "reject-head", "HTAB inside the request-target")
add(c, "nul-before-request", b"\x00" + head(GET, HOST), "reject-head", "NUL before the method")

# ---------------------------------------------------------------- A13 chunk-size overflow
c = "A13"


def raw_chunked(body):
    return head(POST, HOST, TE) + body


add(c, "17-f", raw_chunked(b"fffffffffffffffff\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "Chunk size `fffffffffffffffff` (17 hex digits, > u64). M2: reject")
add(c, "2-pow-64", raw_chunked(b"10000000000000000\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "Chunk size 2^64 (wraps to 0 = last-chunk in unchecked u64 arithmetic). M2: reject")
add(c, "2-pow-64-plus-5", raw_chunked(b"10000000000000005\r\nhello\r\n0\r\n\r\n" + SMUG), "head-ok",
    "Chunk size 2^64+5: wraps to 5 and then frames `hello` correctly, smuggling what follows. M2: reject")
add(c, "2-pow-32-plus-5", raw_chunked(b"100000005\r\nhello\r\n0\r\n\r\n" + SMUG), "head-ok",
    "Chunk size 2^32+5: wraps to 5 in 32-bit parsers. Fits u64; M2: either frame as 4294967301 bytes (incomplete here) or reject by a size bound, never as 5")
add(c, "u64-max", raw_chunked(b"ffffffffffffffff\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "Chunk size u64::MAX: size+2 (CRLF) overflows. M2: reject or frame without overflow")
add(c, "i64-min", raw_chunked(b"8000000000000000\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "Chunk size 2^63 (negative for signed parsers). M2: no overflow")
add(c, "leading-zeros", raw_chunked(b"0000000000000000000000000000000005\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "34 hex digits that evaluate to 5 (digit-count-limited parsers truncate). ABNF 1*HEXDIG allows it; M2: accept as 5 or reject by a line bound (spec decision), never truncate")
add(c, "minus", raw_chunked(b"-5\r\nhello\r\n0\r\n\r\n"), "head-ok", "Chunk size `-5`. M2: reject")
add(c, "plus", raw_chunked(b"+5\r\nhello\r\n0\r\n\r\n"), "head-ok", "Chunk size `+5`. M2: reject")
add(c, "0x", raw_chunked(b"0x5\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "Chunk size `0x5` (strtoul base-16 accepts the prefix; others read 0 = last chunk). M2: reject")
add(c, "trailing-space", raw_chunked(b"5 \r\nhello\r\n0\r\n\r\n"), "head-ok", "Chunk size followed by a space. M2: reject")
add(c, "leading-space", raw_chunked(b" 5\r\nhello\r\n0\r\n\r\n"), "head-ok", "Chunk size preceded by a space. M2: reject")
add(c, "empty-size", raw_chunked(b"\r\nhello\r\n0\r\n\r\n"), "head-ok", "Empty chunk-size line. M2: reject")
add(c, "non-hex", raw_chunked(b"5g\r\nhello\r\n0\r\n\r\n"), "head-ok", "Chunk size `5g`. M2: reject")

# ---------------------------------------------------------------- A14 chunk extensions
c = "A14"
add(c, "ext-value", raw_chunked(b"5;ext=1\r\nhello\r\n0\r\n\r\n"), "head-ok",
    "`5;ext=1`. RFC-legal chunk extension; strict policy (INDEX A14): reject")
add(c, "ext-name-only", raw_chunked(b"5;ext\r\nhello\r\n0\r\n\r\n"), "head-ok", "`5;ext` (no value). M2: reject")
add(c, "ext-bws", raw_chunked(b"5 ; ext = 1\r\nhello\r\n0\r\n\r\n"), "head-ok", "`5 ; ext = 1` (BWS around separators). M2: reject")
add(c, "ext-quoted", raw_chunked(b'5;ext="a\\"b"\r\nhello\r\n0\r\n\r\n'), "head-ok", "Quoted-string extension value with an escaped quote. M2: reject")
add(c, "ext-quoted-crlf", raw_chunked(b'5;ext="a\r\nhello\r\n0\r\n\r\n' + SMUG + b'"\r\nhello\r\n0\r\n\r\n'), "head-ok",
    "Quoted extension value containing CRLF: a parser that honours quoting across CRLF frames differently from one that ends the line. M2: reject")
add(c, "ext-on-last", raw_chunked(b"5\r\nhello\r\n0;ext=1\r\n\r\n"), "head-ok", "Extension on the last chunk (`0;ext=1`). M2: reject")
add(c, "ext-bare-semicolon", raw_chunked(b"5;\r\nhello\r\n0\r\n\r\n"), "head-ok", "`5;` (semicolon, empty extension). M2: reject")
add(c, "ext-lf", raw_chunked(b"5;a\nhello\r\n0\r\n\r\n"), "head-ok",
    "Extension terminated by bare LF (`5;a LF`): parsers that skip extensions up to LF vs CRLF disagree (2025 `chunk extension` desync family). M2: reject")
add(c, "ext-lf-smuggle", raw_chunked(b"2;\nxx\r\n2d\r\n0\r\n\r\n" + SMUG + b"\r\n0\r\n\r\n"), "head-ok",
    "Published chunk-extension smuggling shape: `2; LF xx CRLF 2d CRLF 0 CRLF CRLF GET /admin ...`: LF-tolerant parsers end the body at the first zero chunk, others read on. M2: reject")
add(c, "ext-long", raw_chunked(b"5;" + b"a" * 5000 + b"\r\nhello\r\n0\r\n\r\n"), "head-ok", "5000-byte chunk extension. M2: reject")
add(c, "ext-nul", raw_chunked(b"5;a=\x00\r\nhello\r\n0\r\n\r\n"), "head-ok", "NUL inside a chunk extension. M2: reject")

# ---------------------------------------------------------------- A15 oversized
c = "A15"
BIG = 70000  # > 64 KiB
add(c, "long-target", head(b"GET /" + b"a" * BIG + b" HTTP/1.1", HOST), "limit",
    "70 kB request-target (RFC 9112 3: 414 URI Too Long). Syntactically valid")
add(c, "long-value", head(GET, HOST, b"X-Big: " + b"b" * BIG), "limit", "70 kB field value")
add(c, "long-name", head(GET, HOST, b"X-" + b"n" * BIG + b": v"), "limit", "70 kB field name")
add(c, "long-method", head(b"M" * BIG + b" / HTTP/1.1", HOST), "limit", "70 kB method token")
add(c, "many-headers", head(GET, HOST, *[b"X-%d: v" % i for i in range(1000)]), "limit", "1000 small header fields (about 10 kB in total): over max_fields")
add(c, "big-block", head(GET, HOST, *[b"X-%d: " % i + b"v" * 990 for i in range(100)]), "limit",
    "100 headers of about 1 kB each: every line is modest, the block is about 100 kB")
add(c, "long-ows", head(GET, HOST, b"X-Pad:" + b" " * BIG + b"v"), "limit", "70 kB of optional whitespace before a one-byte value")
add(c, "no-terminator", b"GET / HTTP/1.1\r\nHost: localhost\r\nX-Big: " + b"c" * BIG, "limit",
    "Head that never ends: 70 kB of field value without CRLF. A bounded parser must reject instead of asking for more input forever (unbounded parsers answer `incomplete`)")


# Boundary samples for the test limits (keep in sync with difftest/src/ironhttp.rs TEST_LIMITS).
MAX_HEAD, MAX_LINE, MAX_FIELDS = 65536, 16384, 128


def line_of(prefix, n, fill=b"a", suffix=b""):
    """A line of exactly n octets (CRLF not counted)."""
    out = prefix + fill * (n - len(prefix) - len(suffix)) + suffix
    assert len(out) == n
    return out


def head_of(n, extra_fields=()):
    """A head of exactly n octets in total, every line within MAX_LINE."""
    fixed = head(GET, HOST, *extra_fields)
    rest = n - len(fixed)
    fields = []
    i = 0
    while rest > 0:
        take = min(rest, MAX_LINE + 2)
        if 0 < rest - take < 8:  # leave room for a minimal last line
            take -= 8
        fields.append(line_of(b"X-%d: " % i, take - 2, b"p"))
        rest -= take
        i += 1
    out = head(GET, HOST, *(tuple(extra_fields) + tuple(fields)))
    assert len(out) == n and len(fields) < 100
    return out


add(c, "request-line-at-limit", head(line_of(b"GET /", MAX_LINE, b"a", b" HTTP/1.1"), HOST), "head-ok",
    "Request-line of exactly max_line_len = 16384 octets: accepted")
add(c, "request-line-over-limit", head(line_of(b"GET /", MAX_LINE + 1, b"a", b" HTTP/1.1"), HOST), "limit",
    "Request-line of 16385 octets: one over max_line_len")
add(c, "field-line-at-limit", head(GET, HOST, line_of(b"X-Big: ", MAX_LINE, b"b")), "head-ok",
    "Field line of exactly 16384 octets: accepted")
add(c, "field-line-over-limit", head(GET, HOST, line_of(b"X-Big: ", MAX_LINE + 1, b"b")), "limit", "Field line of 16385 octets")
add(c, "field-line-over-limit-by-ows", head(GET, HOST, line_of(b"X-Pad:", MAX_LINE + 1, b" ", b"v")), "limit",
    "Field line of 16385 octets of which 16378 are optional whitespace: limits count received octets, not the stripped value")
add(c, "fields-at-limit", head(GET, *[b"X-%d: v" % i for i in range(MAX_FIELDS)]), "head-ok", "Exactly max_fields = 128 field lines: accepted")
add(c, "fields-over-limit", head(GET, *[b"X-%d: v" % i for i in range(MAX_FIELDS + 1)]), "limit", "129 field lines")
add(c, "head-at-limit", head_of(MAX_HEAD), "head-ok", "Head of exactly max_head_len = 65536 octets including the final CRLF CRLF: accepted")
add(c, "head-over-limit", head_of(MAX_HEAD + 1), "limit", "Head of 65537 octets")
add(c, "head-at-limit-with-body", head_of(MAX_HEAD, (b"Content-Length: 5",)) + b"hello", "head-ok",
    "Head of exactly 65536 octets followed by a body: the buffer is longer than max_head_len, the head is not; accepted")
add(c, "head-over-limit-with-body", head_of(MAX_HEAD + 1, (b"Content-Length: 5",)) + b"hello", "limit", "Head of 65537 octets followed by a body")
add(c, "unterminated-at-limit", head_of(MAX_HEAD)[:-2] + b"X-More: 1", "limit",
    "65543 octets of well-formed head with no CRLF CRLF in the first 65536: can no longer fit, must be rejected rather than buffered")

# ---------------------------------------------------------------- A16 absolute-form vs Host
c = "A16"
add(c, "mismatch", head(b"GET http://evil.example/ HTTP/1.1", b"Host: victim.example"), "head-ok",
    "absolute-form authority differs from Host (RFC 9112 3.2.2: proxy MUST ignore Host and replace it). M3: reject")
add(c, "mismatch-port", head(b"GET http://victim.example:8080/ HTTP/1.1", b"Host: victim.example"), "head-ok",
    "Same host, different port. M3: reject")
add(c, "userinfo", head(b"GET http://victim.example@evil.example/ HTTP/1.1", b"Host: victim.example"), "head-ok",
    "userinfo trick: `http://victim.example@evil.example/`. M3: reject")
add(c, "no-host", head(b"GET http://victim.example/ HTTP/1.1"), "head-ok",
    "absolute-form without any Host field (RFC 9112 3.2: 400 for a missing Host in HTTP/1.1). M3: reject")
add(c, "case-differs", head(b"GET http://LOCALHOST/ HTTP/1.1", HOST), "head-ok",
    "Authority differs from Host only by case. Hosts are case-insensitive; strict policy decision needed. M3: reject unless byte-identical (assumed)")
add(c, "duplicate-host", head(GET, b"Host: victim.example", b"Host: evil.example"), "head-ok",
    "Two different Host fields (RFC 9112 3.2: MUST 400). M3: reject")
add(c, "duplicate-host-same", head(GET, HOST, HOST), "head-ok", "Two identical Host fields. M3: reject")
add(c, "host-list", head(GET, b"Host: victim.example, evil.example"), "head-ok", "Comma list in Host. M3: reject")
add(c, "missing-host", head(GET, b"X-Foo: bar"), "head-ok", "origin-form with no Host at all. M3: reject")
add(c, "empty-host", head(GET, b"Host:"), "head-ok", "Empty Host with origin-form (only allowed when the target URI has no authority). M3: reject (assumed)")
add(c, "host-with-path", head(GET, b"Host: victim.example/evil"), "head-ok", "Host value that is not a valid uri-host[:port]. M3: reject")
add(c, "host-with-at", head(GET, b"Host: victim.example@evil.example"), "head-ok", "Host value with userinfo. M3: reject")
add(c, "connect-mismatch", head(b"CONNECT evil.example:443 HTTP/1.1", b"Host: victim.example:443"), "head-ok",
    "authority-form CONNECT whose target differs from Host. M3: reject (CONNECT is likely unsupported altogether)")
add(c, "https-scheme", head(b"GET https://localhost/ HTTP/1.1", HOST), "head-ok",
    "absolute-form with https scheme on a cleartext connection. M3: policy decision; reject assumed")

# ---------------------------------------------------------------- A17 bodies on bodiless methods
c = "A17"
add(c, "get-cl-smuggle", head(GET, HOST, cl(len(SMUG))) + SMUG, "head-ok",
    "GET with Content-Length whose body is a complete second request (CL.0: back-ends that ignore bodies on GET see two requests). M2: body framed by CL; M3: forwarded with explicit framing (D-104); M4: the connection closes after the exchange")
add(c, "get-chunked-smuggle", head(GET, HOST, TE) + chunked(SMUG), "head-ok",
    "GET with a chunked body that carries a second request. M3: forward with explicit framing or reject")
add(c, "head-cl", head(b"HEAD / HTTP/1.1", HOST, cl(len(SMUG))) + SMUG, "head-ok", "HEAD with a body. As 01")
add(c, "options-cl", head(b"OPTIONS * HTTP/1.1", HOST, cl(len(SMUG))) + SMUG, "head-ok", "OPTIONS * with a body. As 01")
add(c, "delete-cl", head(b"DELETE /x HTTP/1.1", HOST, cl(len(SMUG))) + SMUG, "head-ok", "DELETE with a body. As 01")
add(c, "trace-cl", head(b"TRACE / HTTP/1.1", HOST, b"Content-Length: 5") + b"hello", "head-ok",
    "TRACE with content (RFC 9110 9.3.8: client MUST NOT send content in TRACE). M3: reject assumed")
add(c, "post-cl0-pipelined", head(POST, HOST, b"Content-Length: 0") + SMUG, "head-ok",
    "POST with CL: 0 directly followed by a pipelined GET /admin. Legitimate pipelining: exactly two requests; control for the CL.0 family")
add(c, "post-no-framing", head(POST, HOST) + SMUG, "head-ok",
    "POST with neither CL nor TE followed by bytes (RFC 9112 6.3: length 0). Two requests; a back-end that guesses a body would disagree. M3: forward with explicit `Content-Length: 0` or reject (411)")
add(c, "get-cl-partial", head(GET, HOST, b"Content-Length: 4") + b"GET /admin HTTP/1.1\r\nHost: localhost\r\n\r\n", "head-ok",
    "GET with CL: 4 so that the body swallows the first 4 bytes (`GET `) of what follows; the next request then starts with `/admin HTTP/1.1` and must be rejected")
add(c, "expect-continue", head(GET, HOST, b"Expect: 100-continue", cl(len(SMUG))) + SMUG, "head-ok",
    "GET with Expect: 100-continue and a body (0.CL / Expect-based desync family, Kettle 2025). M3: forwarded with explicit framing and the Expect line (D-104, D-105); M4: closes after the exchange")

# ---------------------------------------------------------------- A18 trailers
c = "A18"


def trailers(raw):
    return head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\n" + raw


add(c, "space-before-colon", trailers(b"X-Trailer : v\r\n\r\n"), "head-ok", "Trailer field with SP before the colon. M2: reject")
add(c, "obs-fold", trailers(b"X-Trailer: a\r\n b\r\n\r\n"), "head-ok", "obs-fold inside the trailer section. M2: reject")
add(c, "bare-lf", trailers(b"X-Trailer: v\n\n"), "head-ok", "Trailer section with bare LF terminators. M2: reject")
add(c, "nul", trailers(b"X-Trailer: a\x00b\r\n\r\n"), "head-ok", "NUL inside a trailer value. M2: reject")
add(c, "no-colon", trailers(b"garbage\r\n\r\n"), "head-ok", "Trailer line without a colon. M2: reject")
add(c, "missing-final-crlf", trailers(SMUG), "head-ok",
    "Zero chunk not followed by the empty line: the next request (`GET /admin HTTP/1.1`, `Host: ...`) is swallowed as trailer fields by lenient parsers; the first of those lines has no valid field syntax. M2: reject")
add(c, "te-in-trailer", trailers(b"Transfer-Encoding: chunked\r\n\r\n"), "head-ok",
    "Framing field in trailers (RFC 9110 6.5.1: forbidden). Syntactically valid; M2/M3: reject or drop, never merge into the header section")
add(c, "cl-in-trailer", trailers(b"Content-Length: 99\r\n\r\n"), "head-ok", "Content-Length in trailers. As 07")
add(c, "host-in-trailer", trailers(b"Host: evil.example\r\n\r\n"), "head-ok", "Host in trailers (routing field). As 07")
add(c, "empty-name", trailers(b": v\r\n\r\n"), "head-ok", "Trailer with an empty field name. M2: reject")
add(c, "huge", trailers(b"X-Trailer: " + b"t" * 20000 + b"\r\n\r\n"), "head-ok", "20 kB trailer value. M2: bounded, reject by limit")
add(c, "unterminated", trailers(b"X-Trailer: v\r\n"), "head-ok", "Trailer section never terminated (input ends). M2: incomplete, never a complete message")

# ---------------------------------------------------------------- valid requests
c = "valid"
add(c, "get-minimal", head(GET, HOST), "head-ok", "Minimal GET, no body")
add(c, "get-typical", head(b"GET /index.html?q=1&r=a%20b HTTP/1.1", HOST, b"User-Agent: curl/8.5.0", b"Accept: */*",
                           b"Accept-Encoding: gzip, deflate, br", b"Connection: keep-alive"), "head-ok", "Typical browser/curl-like GET")
add(c, "post-cl", head(POST, HOST, b"Content-Type: text/plain", b"Content-Length: 5") + b"hello", "head-ok", "POST with Content-Length: 5")
add(c, "post-cl-zero", head(POST, HOST, b"Content-Length: 0"), "head-ok", "POST with Content-Length: 0")
add(c, "post-chunked", head(POST, HOST, TE) + chunked(b"hello"), "head-ok", "POST with Transfer-Encoding: chunked, one chunk")
add(c, "post-chunked-multi", head(POST, HOST, TE) + chunked(b"hello", b" ", b"world" * 7, b"A" * 255), "head-ok",
    "POST chunked with several chunks (sizes 5, 1, 0x23, 0xff)")
add(c, "post-chunked-upper-hex", head(POST, HOST, TE) + b"1F\r\n" + b"x" * 31 + b"\r\n0\r\n\r\n", "head-ok", "Chunk size in upper-case hex (`1F`)")
add(c, "post-chunked-ows", head(POST, HOST, b"Transfer-Encoding:\t chunked \t") + chunked(b"hello"), "head-ok",
    "`Transfer-Encoding:<TAB><SP>chunked<SP><TAB>`: OWS around the value is stripped, the value is exactly `chunked`. M2: accept as chunked")
add(c, "ows-around-values", head(GET, b"Host:   localhost  ", b"X-Tab:\tvalue\t", b"X-None:value", b"X-Mixed: \t value \t "), "head-ok",
    "Optional whitespace (SP/HTAB, none, several) around field values; stripped values are `localhost`, `value`, `value`, `value`")
add(c, "inner-whitespace", head(GET, HOST, b"X-Inner: a b\tc  d"), "head-ok", "SP and HTAB inside a field value are preserved")
add(c, "obs-text-value", head(GET, HOST, b"X-Latin1: caf\xe9", b"X-Utf8: caf\xc3\xa9 \xe2\x98\x83", b"X-High: \x80\xff"), "head-ok",
    "obs-text bytes (0x80-0xFF) in field values")
add(c, "empty-value", head(GET, HOST, b"X-Empty:", b"X-Empty-Sp: ", b"X-Empty-Ws: \t "), "head-ok",
    "Empty field values (nothing, one SP, only OWS after the colon)")
add(c, "many-headers", head(GET, HOST, *[b"X-Header-%02d: value-%02d" % (i, i) for i in range(40)]), "head-ok", "41 header fields")
add(c, "duplicate-benign", head(GET, HOST, b"Accept: text/html", b"Accept: text/plain", b"Cookie: a=1", b"Cookie: b=2"), "head-ok",
    "Repeated list-valued fields (order must be preserved)")
add(c, "token-chars", head(b"M-SEARCH!#$%&'*+.^_`|~0 / HTTP/1.1", HOST, b"!#$%&'*+-.^_`|~09azAZ: v"), "head-ok",
    "Method and field name using every kind of tchar")
add(c, "target-all-vchar", head(b"GET /" + bytes(range(0x21, 0x7F)) + b" HTTP/1.1", HOST), "head-ok",
    "Request-target containing every byte 0x21-0x7E (policy: target is any non-empty run of those; references that validate URIs reject several of them)")
add(c, "options-asterisk", head(b"OPTIONS * HTTP/1.1", HOST), "head-ok", "asterisk-form")
add(c, "connect-authority", head(b"CONNECT localhost:443 HTTP/1.1", b"Host: localhost:443"), "head-ok", "authority-form (CONNECT)")
add(c, "absolute-form", head(b"GET http://localhost/path?x=1 HTTP/1.1", HOST), "head-ok", "absolute-form whose authority equals Host")
add(c, "lowercase-method", head(b"get / HTTP/1.1", HOST), "head-ok",
    "Lower-case method `get`: a valid token (methods are case-sensitive, so this is an unknown method, not GET). M1 head-ok. M3: reject, a case variant of GET (D-095, M4 review F2)")
add(c, "pipelined", head(GET, HOST) + head(b"GET /second HTTP/1.1", HOST), "head-ok", "Two pipelined GETs; the head parser must stop exactly at the end of the first")
add(c, "colon-in-value", head(GET, HOST, b"X-Time: 12:34:56", b"Referer: http://localhost:8080/a?b=c"), "head-ok", "Colons inside field values")
add(c, "post-chunked-trailer", head(POST, HOST, TE, b"Trailer: X-Checksum") + b"5\r\nhello\r\n0\r\nX-Checksum: abc\r\n\r\n", "head-ok",
    "Chunked body with one well-formed trailer field (RFC-valid; whether ironhttp accepts trailers at all is an M2 decision)")


# ---------------------------------------------------------------- M2 additions
# Boundary samples for the test body limits (keep in sync with difftest/src/request.rs
# TEST_BODY_LIMITS): max_content_length 8192, max_trailer_len 512 (trailer field lines plus the
# final CRLF, received octets), max_trailer_fields 8.
MAX_CONTENT, MAX_TRAILER_LEN, MAX_TRAILER_FIELDS = 8192, 512, 8
NEXT = b"GET /second HTTP/1.1\r\nHost: localhost\r\n\r\n"

add("A04", "te-lookalike-alone", head(POST, HOST, b"Transfer_Encoding: chunked") + chunked(b"hello"), "head-ok",
    "`Transfer_Encoding: chunked` alone (no CL): look-alike framing name, a CGI-style back-end reads it as chunked while the RFC says no body. M2: reject (D-039)",
    m2="reject-framing")
add("A07", "cl-lookalike-alone", head(POST, HOST, b"Content_Length: 5") + b"hello", "head-ok",
    "`Content_Length: 5` alone: look-alike name (RFC: no body, `hello` is the next request; CGI-style: 5-octet body). M2: reject (D-039)",
    m2="reject-framing")
add("A07", "cl-plus-lookalike", head(POST, HOST, b"Content-Length: 0", b"content_length: %d" % len(SMUG)) + SMUG, "head-ok",
    "`Content-Length: 0` plus `content_length: N`: CL.CL via a look-alike name, a CGI-style back-end sees a duplicate. M2: reject (D-039)",
    m2="reject-framing")
add("A15", "body-cl-at-limit", head(POST, HOST, cl(MAX_CONTENT)) + b"b" * MAX_CONTENT + NEXT, "head-ok",
    "Content-Length exactly max_content_length = 8192 with its body and a pipelined request after it. M2: accept, the next request untouched",
    m2="accept")
add("A15", "body-cl-over-limit", head(POST, HOST, cl(MAX_CONTENT + 1)) + b"b" * (MAX_CONTENT + 1), "head-ok",
    "Content-Length 8193, one over max_content_length (D-027). M2: reject at framing", m2="reject-framing")
add("A15", "body-chunked-at-limit", head(POST, HOST, TE) + chunked(b"c" * 4096, b"c" * 4096) + NEXT, "head-ok",
    "Chunked content of exactly 8192 octets (two chunks of 0x1000). M2: accept", m2="accept")
add("A15", "body-chunked-over-limit", head(POST, HOST, TE) + chunked(b"c" * 4096, b"c" * 4097), "head-ok",
    "Chunked content of 8193 octets (0x1000 + 0x1001): the second chunk-size already exceeds the remaining allowance. M2: reject in the body (D-027)",
    m2="reject-body")
add("A15", "body-chunk-size-over-limit", head(POST, HOST, TE) + b"2001\r\n" + b"c" * 0x2001 + b"\r\n0\r\n\r\n", "head-ok",
    "One chunk of 0x2001 = 8193 octets. M2: reject at the chunk-size line, before any data is handed out (D-027, D-040)",
    m2="reject-body")


def trailer_section(total, fields=1):
    """Trailer field lines + final CRLF of exactly `total` octets, in `fields` lines."""
    lines = [b"X-T%d: v" % i for i in range(fields)]
    used = sum(len(l) + 2 for l in lines) + 2
    lines[-1] += b"v" * (total - used)
    out = b"".join(l + CRLF for l in lines) + CRLF
    assert len(out) == total
    return out


add("A15", "trailers-at-limit", head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\n" + trailer_section(MAX_TRAILER_LEN) + NEXT, "head-ok",
    "Trailer section (field lines + final CRLF) of exactly max_trailer_len = 512 octets. M2: accept", m2="accept")
add("A15", "trailers-over-limit", head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\n" + trailer_section(MAX_TRAILER_LEN + 1), "head-ok",
    "Trailer section of 513 octets, one over max_trailer_len (D-033). M2: reject", m2="reject-body")
add("A15", "trailer-fields-at-limit", head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\n" + trailer_section(100, MAX_TRAILER_FIELDS), "head-ok",
    "Exactly max_trailer_fields = 8 trailer fields. M2: accept", m2="accept")
add("A15", "trailer-fields-over-limit", head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\n" + trailer_section(100, MAX_TRAILER_FIELDS + 1), "head-ok",
    "9 trailer fields, one over max_trailer_fields (D-033). M2: reject", m2="reject-body")
add("valid", "pipelined-after-cl", head(POST, HOST, b"Content-Length: 5") + b"hello" + NEXT, "head-ok",
    "POST with a 5-octet body followed by a pipelined GET: the first request must be consumed exactly, the second left untouched",
    m2="accept")
add("valid", "pipelined-after-chunked", head(POST, HOST, TE) + chunked(b"hello", b"world") + NEXT, "head-ok",
    "Chunked POST followed by a pipelined GET: consumed exactly up to the end of the last chunk's CRLF", m2="accept")
add("valid", "pipelined-after-trailers", head(POST, HOST, TE) + b"5\r\nhello\r\n0\r\nX-Sum: 1\r\n\r\n" + NEXT, "head-ok",
    "Chunked POST with a trailer field followed by a pipelined GET", m2="accept")
add("valid", "get-cl-zero", head(GET, HOST, b"Content-Length: 0") + NEXT, "head-ok",
    "GET with `Content-Length: 0` and a pipelined request: empty body, consumed = head", m2="accept")


# ---------------------------------------------------------------- M3 additions (request-side proxy)
# Third expectation column ("M3 proxy"): what the request-side proxy (ironhttp_core::proxy::
# machine::Proxy, test limits, pseudonym `ironhttp`) does with the sample as one client stream:
#
#   reject                    the first request is refused (Rejected; for a chunked request
#                             whose body turns out malformed, its head and the chunks before
#                             the defect were already written upstream, D-062)
#   forward(n_requests=N)     N complete requests forwarded, then the proxy waits for more
#   ...+close                 the N-th request carried `Connection: close`: Closed, nothing
#                             after it is consumed (D-060)
#   ...+reject                N requests forwarded, then a later one refused
#   ...+partial               the stream ends inside the (N+1)-th request, whose head (and the
#                             body octets so far) were forwarded already
#
# Written BY HAND for every sample the M2 column accepts (M3_HAND below); a sample the M2 column
# rejects (or, for A18/12, leaves incomplete) is refused by the proxy as well. The exact output
# octets of a subset are hand-written in difftest/tests/proxy_expected.rs.
M3_HAND = {}
PS = b"via: 1.1 ironhttp"


def m3(rel, value):
    assert rel not in M3_HAND, rel
    M3_HAND[rel] = value


# A16: authority / Host (D-050, D-051)
m3(add("A16", "abs-case-differs-with-port", head(b"GET http://LocalHost:8080/x HTTP/1.1", b"Host: localhost:8080"), "head-ok",
       "Authority equals Host up to case, both with port. M3: forward as `GET /x`, Host unchanged (D-051)", m2="accept"),
   "forward(n_requests=1)")
m3(add("A16", "abs-port-vs-none", head(b"GET http://localhost/ HTTP/1.1", b"Host: localhost:80"), "head-ok",
       "`http://localhost/` with `Host: localhost:80`: no port normalisation, a mismatch. M3: reject (D-051)", m2="accept"),
   "reject")
m3(add("A16", "abs-userinfo-both", head(b"GET http://u@localhost/ HTTP/1.1", b"Host: localhost"), "head-ok",
       "userinfo in the absolute-form authority (Host without it). M3: reject (D-050)", m2="accept"),
   "reject")
m3(add("A16", "connection-host", head(GET, HOST, b"Connection: Host"), "head-ok",
       "`Connection: Host`: a next hop would delete the routing field. M3: reject (D-053)", m2="accept"),
   "reject")
m3(add("A16", "abs-empty-path", head(b"GET http://localhost HTTP/1.1", HOST), "head-ok",
       "absolute-form with an empty path. M3: forward as `GET /` (D-049)", m2="accept"),
   "forward(n_requests=1)")
m3(add("A16", "abs-query-only", head(b"GET http://localhost?x=1 HTTP/1.1", HOST), "head-ok",
       "absolute-form with a query and no path. M3: forward as `GET /?x=1` (D-049)", m2="accept"),
   "forward(n_requests=1)")
m3(add("A16", "options-abs-empty-path", head(b"OPTIONS http://localhost HTTP/1.1", HOST), "head-ok",
       "OPTIONS with an absolute-form target without path (would have to become `*`). M3: reject (D-058)", m2="accept"),
   "reject")
m3(add("A16", "abs-upper-scheme", head(b"GET HTTP://localhost/ HTTP/1.1", HOST), "head-ok",
       "Scheme `HTTP://` (legal per RFC 3986, refused by D-049). M3: reject", m2="accept"),
   "reject")
m3(add("A16", "abs-mismatch-pipelined", head(POST, HOST, b"Content-Length: 5") + b"hello" + head(b"GET http://evil.example/ HTTP/1.1", HOST), "head-ok",
       "A good POST, then an absolute-form GET whose authority differs from Host. M3: the first is forwarded, then reject (D-051)", m2="accept"),
   "forward(n_requests=1)+reject")

# A17: bodies on GET / HEAD / DELETE (D-066) and the forwarded framing (D-055)
m3(add("A17", "get-cl-body", head(GET, HOST, b"Content-Length: 5") + b"hello", "head-ok",
       "GET with a 5-octet body. M3: forwarded with `content-length: 5` (D-104, was rejected by D-066); M4: the exchange then closes both connections", m2="accept"),
   "forward(n_requests=1)")
m3(add("A17", "lowercase-get-cl-body", head(b"get / HTTP/1.1", HOST, b"Content-Length: 5") + b"hello", "head-ok",
       "Lower-case `get` with a body: a different method by RFC 9110 9.1, but a lenient back-end folds it to GET. M3: reject (D-095 case variant)", m2="accept"),
   "reject")
m3(add("A17", "head-chunked-empty", head(b"HEAD / HTTP/1.1", HOST, TE) + b"0\r\n\r\n", "head-ok",
       "HEAD with `Transfer-Encoding: chunked` and an empty body. M3: reject (D-066: chunked framing is refused even if empty)", m2="accept"),
   "reject")
m3(add("A17", "delete-cl-zero", head(b"DELETE /x HTTP/1.1", HOST, b"Content-Length: 0") + NEXT, "head-ok",
       "DELETE with `Content-Length: 0` and a pipelined GET. M3: both forwarded, the first with `content-length: 0` (D-066)", m2="accept"),
   "forward(n_requests=2)")
m3(add("A17", "head-cl-zero", head(b"HEAD / HTTP/1.1", HOST, b"Content-Length: 0"), "head-ok",
       "HEAD with `Content-Length: 0`. M3: forward (D-066)", m2="accept"), "forward(n_requests=1)")
m3(add("A17", "post-body-is-request", head(POST, HOST, b"Content-Length: %d" % len(SMUG)) + SMUG, "head-ok",
       "POST whose 40-octet body is a complete GET /admin request. M3: forwarded as ONE message with `content-length: 40` (D-055, sanity P6)", m2="accept"),
   "forward(n_requests=1)")
m3(add("A17", "post-chunked-body-is-request", head(POST, HOST, TE) + chunked(SMUG), "head-ok",
       "Chunked POST whose content is a complete GET /admin request. M3: ONE message, re-chunked (D-055)", m2="accept"),
   "forward(n_requests=1)")
m3(add("A17", "post-expect", head(POST, HOST, b"Expect: 100-continue", b"Content-Length: 5") + b"hello", "head-ok",
       "POST with `Expect: 100-continue` (curl upload). M3: forwarded with the Expect line (D-105, was rejected by D-059); the upstream's 100 is relayed", m2="accept"),
   "forward(n_requests=1)")

# A01: Connection nominating a framing field (D-053)
m3(add("A01", "connection-te", head(POST, HOST, TE, b"Connection: Transfer-Encoding") + chunked(b"hello"), "head-ok",
       "`Connection: Transfer-Encoding` on a chunked POST: a next hop that honours it deletes the framing. M3: reject (D-053)", m2="accept"),
   "reject")
m3(add("A01", "connection-cl", head(POST, HOST, b"Content-Length: 5", b"Connection: Content-Length") + b"hello", "head-ok",
       "`Connection: Content-Length`. M3: reject (D-053)", m2="accept"), "reject")
m3(add("A01", "connection-cl-lookalike", head(POST, HOST, b"Content-Length: 5", b"Connection: content_length") + b"hello", "head-ok",
       "`Connection: content_length` (look-alike option). M3: reject (D-053 compares with `_` read as `-`)", m2="accept"), "reject")
m3(add("A01", "connection-te-in-list", head(POST, HOST, TE, b"Connection: keep-alive, transfer-encoding") + chunked(b"hello"), "head-ok",
       "`Connection: keep-alive, transfer-encoding`. M3: reject (D-053)", m2="accept"), "reject")

# A04: `_` look-alikes of the special names (D-067)
m3(add("A04", "proxy-authorization-lookalike", head(GET, HOST, b"Proxy_Authorization: Basic eA=="), "head-ok",
       "`Proxy_Authorization`: a CGI-style back-end reads it as the credentials the proxy removes. M3: reject (D-067)", m2="accept"),
   "reject")
m3(add("A04", "keep-alive-lookalike", head(GET, HOST, b"Keep_Alive: 300"), "head-ok",
       "`Keep_Alive`. M3: reject (D-067)", m2="accept"), "reject")
m3(add("A04", "max-forwards-lookalike", head(b"OPTIONS / HTTP/1.1", HOST, b"Max_Forwards: 0"), "head-ok",
       "`Max_Forwards: 0` on OPTIONS (D-058 checks only the exact name). M3: reject (D-067)", m2="accept"), "reject")
m3(add("A04", "proxy-connection-lookalike", head(GET, HOST, b"Proxy_Connection: close"), "head-ok",
       "`Proxy_Connection`. M3: reject (D-067)", m2="accept"), "reject")
m3(add("A04", "underscore-not-special", head(GET, HOST, b"X_Custom: 1"), "head-ok",
       "Control: `X_Custom` is not a look-alike of a special name. M3: forwarded unchanged", m2="accept"),
   "forward(n_requests=1)")

# A06: Connection list syntax (D-052)
m3(add("A06", "connection-non-token", head(GET, HOST, b"Connection: a b"), "head-ok",
       "`Connection: a b`: an element that is not a token. M3: reject (D-052)", m2="accept"), "reject")
m3(add("A06", "connection-quoted", head(GET, HOST, b'Connection: "close"'), "head-ok",
       "`Connection: \"close\"`: a quoted string is not a token. M3: reject (D-052)", m2="accept"), "reject")
m3(add("A06", "connection-empty-elements", head(GET, HOST, b"Connection: , ,CLOSE,") + NEXT, "head-ok",
       "`Connection: , ,CLOSE,`: empty elements ignored, close is case-insensitive. M3: forward the first, then Closed: the pipelined GET is not consumed (D-052, D-060)", m2="accept"),
   "forward(n_requests=1)+close")

# A15: the field limit with Host, forwarded with more fields than the input limit (D-061)
m3(add("A15", "fields-at-limit-with-host", head(GET, HOST, *[b"X-%d: v" % i for i in range(MAX_FIELDS - 1)]), "head-ok",
       "Exactly max_fields = 128 field lines including Host. M3: forwarded with 129 (Via added): over the input limit, within the D-061 output limit", m2="accept"),
   "forward(n_requests=1)")

# A13: a chunk framing error after the head was forwarded
m3(add("A13", "data-overrun-after-forward", head(POST, HOST, TE) + b"5\r\nhelloX\r\n0\r\n\r\n", "head-ok",
       "chunk-size 5 followed by 6 data octets: the head and `5 CRLF hello CRLF` are already forwarded when the X shows the error. M3: reject; the shell must close the upstream (D-062)", m2="reject-body"),
   "reject")

# valid: the transformation
m3(add("valid", "abs-to-origin", head(b"GET http://localhost/a/b?c=d HTTP/1.1", HOST, b"User-Agent: t"), "head-ok",
       "absolute-form rewritten to origin-form `/a/b?c=d` (D-049)", m2="accept"), "forward(n_requests=1)")
m3(add("valid", "hop-by-hop-removed", head(GET, HOST, b"Connection: keep-alive, X-Secret", b"X-Secret: 1", b"Keep-Alive: timeout=5",
                                             b"Proxy-Connection: keep-alive", b"TE: trailers", b"Upgrade: h2c", b"Proxy-Authorization: Basic eA==",
                                             b"Proxy-Authenticate: Basic", b"Trailer: X-Sum", b"Accept: */*"), "head-ok",
       "Every hop-by-hop field plus a nominated `X-Secret`: only Host and Accept are forwarded (D-054)", m2="accept"),
   "forward(n_requests=1)")
m3(add("valid", "connection-nominates-custom", head(GET, HOST, b"Connection: X-A, x-b", b"X-A: 1", b"X-B: 2", b"X-C: 3", b"connection: x-c"), "head-ok",
       "Two Connection lines nominating X-A, X-B (case-insensitively) and X-C: all three and both Connection lines removed (D-052, D-054)", m2="accept"),
   "forward(n_requests=1)")
m3(add("valid", "upgrade-websocket", head(GET, HOST, b"Connection: Upgrade", b"Upgrade: websocket", b"Sec-WebSocket-Key: dGhlIHNhbXBsZQ==",
                                            b"Sec-WebSocket-Version: 13"), "head-ok",
       "WebSocket upgrade request: Upgrade and Connection removed, forwarded as a plain GET (D-054; 101 handling is M4)", m2="accept"),
   "forward(n_requests=1)")
m3(add("valid", "chunked-rechunk-trailers", head(POST, HOST, TE, b"Trailer: X-Sum") + b"A\r\n0123456789\r\n1\r\n!\r\n0\r\nX-Sum: 1\r\nX-Other: 2\r\n\r\n", "head-ok",
       "Chunked POST with upper-case hex size and two trailer fields: re-chunked `a`/`1`, trailers and Trailer dropped (D-055, D-057)", m2="accept"),
   "forward(n_requests=1)")
m3(add("valid", "pipelined-three", head(GET, HOST) + head(POST, HOST, b"Content-Length: 3") + b"abc" + head(b"GET http://localhost/x HTTP/1.1", HOST), "head-ok",
       "Three pipelined requests (GET, POST with body, absolute-form GET). M3: all three forwarded", m2="accept"),
   "forward(n_requests=3)")
m3(add("valid", "close-then-more", head(GET, HOST, b"Connection: close") + NEXT, "head-ok",
       "`Connection: close`, then another request. M3: the first forwarded (without Connection), Closed, the second never consumed (D-060)", m2="accept"),
   "forward(n_requests=1)+close")
m3(add("valid", "close-mid-pipeline", head(POST, HOST, b"Content-Length: 2") + b"ok" + head(GET, HOST, b"Connection: Keep-Alive, Close") + NEXT + NEXT, "head-ok",
       "POST, then a GET with `Connection: Keep-Alive, Close`, then two more GETs. M3: two forwarded, Closed (D-060)", m2="accept"),
   "forward(n_requests=2)+close")
m3(add("valid", "trace", head(b"TRACE / HTTP/1.1", HOST), "head-ok", "TRACE (RFC-valid). M3: reject (D-058)", m2="accept"), "reject")
m3(add("valid", "options-max-forwards", head(b"OPTIONS / HTTP/1.1", HOST, b"Max-Forwards: 1"), "head-ok",
       "OPTIONS with Max-Forwards (would need decrementing). M3: reject (D-058)", m2="accept"), "reject")
m3(add("valid", "get-max-forwards", head(GET, HOST, b"Max-Forwards: 1"), "head-ok",
       "Max-Forwards on GET: forwarded unchanged (D-058)", m2="accept"), "forward(n_requests=1)")
m3(add("valid", "via-and-forwarded-kept", head(GET, HOST, b"Via: 1.0 fred", b"X-Forwarded-For: 192.0.2.1", b"Forwarded: for=192.0.2.1"), "head-ok",
       "Received Via, X-Forwarded-For and Forwarded are forwarded unchanged; the proxy appends its own Via line (D-056, D-068)", m2="accept"),
   "forward(n_requests=1)")
m3(add("valid", "partial-cl-body", head(POST, HOST, b"Content-Length: 10") + b"0123", "head-ok",
       "Content-Length 10, only 4 octets so far. M3: head and the 4 octets forwarded at once, then waiting (D-062)", m2="incomplete"),
   "forward(n_requests=0)+partial")
m3(add("valid", "expect-get-no-body", head(GET, HOST, b"Expect: 100-continue"), "head-ok",
       "`Expect: 100-continue` on a GET without content (RFC 9110 10.1.1: a client MUST NOT). M3: reject; M4: 400 (D-105)", m2="accept"), "reject")
m3(add("valid", "connect-lowercase", head(b"connect localhost:443 HTTP/1.1", b"Host: localhost:443"), "head-ok",
       "`connect` in lower case (a different method by RFC 9110, refused anyway). M3: reject (D-058)", m2="accept"), "reject")

# Hand-written M3 expectation of the older samples the M2 column accepts.
M3_OLD = {
    ("A02", 4): "forward(n_requests=1)",                   # OPTIONS is not a bodiless method (D-066)
    ("A15", 9): "forward(n_requests=1)", ("A15", 11): "forward(n_requests=1)", ("A15", 14): "reject",  # no Host (D-051)
   
    ("A15", 16): "forward(n_requests=1)",
    ("A15", 18): "forward(n_requests=1)",                   # GET with Content-Length: 5 (D-104)
    ("A15", 21): "forward(n_requests=2)", ("A15", 23): "forward(n_requests=2)", ("A15", 26): "forward(n_requests=2)",
    ("A15", 28): "forward(n_requests=1)",
    ("A16", 5): "forward(n_requests=1)",                   # case-only difference: accepted (D-051)
    ("A17", 7): "forward(n_requests=2)", ("A17", 8): "forward(n_requests=2)",
    ("A18", 7): "forward(n_requests=1)", ("A18", 8): "forward(n_requests=1)", ("A18", 9): "forward(n_requests=1)",
    ("A18", 12): "forward(n_requests=0)+partial",          # head and `5 CRLF hello CRLF` forwarded, trailer section open
    ("valid", 16): "reject",                               # "#" in the target (D-103; the other VCHARs are accepted)
    ("valid", 17): "reject", ("valid", 18): "reject",     # OPTIONS *, CONNECT (D-049, D-058)
    ("valid", 21): "forward(n_requests=2)", ("valid", 24): "forward(n_requests=2)", ("valid", 25): "forward(n_requests=2)",
    ("valid", 26): "forward(n_requests=2)", ("valid", 27): "forward(n_requests=2)",
}
for k in range(1, 6):
    M3_OLD[("A03", k)] = "forward(n_requests=1)"
M3_OLD[("A08", 7)] = "forward(n_requests=1)"
for k in (1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14):
    M3_OLD[("A16", k)] = "reject"                          # D-049 .. D-051, D-058
for k in (2, 3, 4, 6):
    M3_OLD[("A17", k)] = "reject"                          # D-104 (chunked GET, HEAD content), D-049/D-058 (OPTIONS *), D-058 (TRACE)
for k in (1, 5, 10):
    M3_OLD[("A17", k)] = "forward(n_requests=1)"           # D-104 GET/DELETE content (10: with Expect: 100-continue, D-105)
M3_OLD[("A17", 9)] = "forward(n_requests=1)+reject"        # D-104: the body swallows `GET `, then `/admin HTTP/1.1` is refused
for k in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 23):
    M3_OLD[("valid", k)] = "forward(n_requests=1)"
M3_OLD[("valid", 20)] = "reject"                           # D-095: `get` is a case variant of GET


# ---------------------------------------------------------------- M2 expectations
# Expected verdict of the whole-request pipeline (head parser + framing + body decoder) with
# the test limits (head: TEST_LIMITS; body: TEST_BODY_LIMITS), on the sample as one buffer:
#
#   reject-head      the head is refused (every `reject-head` / `limit` sample of the M1 column)
#   reject-framing   the head is fine but its framing fields are (Framing::Invalid)
#   reject-body      the body is malformed or over a body limit (decoder Reject); a decoder may
#                    instead still be waiting (incomplete) if the defect lies in the last
#                    max_trailer_len octets it holds back unconsumed (D-040)
#   accept(consumed=N, body_len=M)   the first request is complete: N octets (head + body),
#                    M content octets; anything after N is left untouched
#   incomplete       valid so far, the sample ends before the request does
#
# The KIND is written by hand (here, or with m2= above); N and M are computed by frame() below
# from the sample bytes, which for an accepted sample are well-formed, and cross-checked by hand
# for the samples where they are the point (pipelining, A17).
M2_KIND = {}
for k in (1, 2, 3, 4, 5, 6):
    M2_KIND[("A01", k)] = "reject-framing"                                   # D-021
M2_KIND.update({("A02", 1): "reject-framing", ("A02", 2): "reject-framing", ("A02", 3): "reject-framing",
                ("A02", 4): "accept"})                                       # TE only: chunked
for k in range(1, 6):
    M2_KIND[("A03", k)] = "accept"                                           # chunked in any case
for k in range(6, 13):
    M2_KIND[("A03", k)] = "reject-framing"                                   # D-022
for k in range(8, 15):
    M2_KIND[("A04", k)] = "reject-framing"                                   # CL+TE, D-039 (14)
for k in range(1, 8):
    M2_KIND[("A05", k)] = "reject-framing"                                   # D-021 / D-022
for k in range(1, 10):
    M2_KIND[("A06", k)] = "reject-framing"                                   # D-022
for k in range(1, 9):
    M2_KIND[("A07", k)] = "reject-framing"                                   # D-024 / D-025
for k in range(1, 20):
    M2_KIND[("A08", k)] = "accept" if k == 7 else "reject-framing"           # D-025..D-027
for k in range(14, 19):
    M2_KIND[("A11", k)] = "reject-body"                                      # D-029
for k in range(1, 15):
    M2_KIND[("A13", k)] = "reject-body"                                      # D-027 / D-030
for k in range(1, 13):
    M2_KIND[("A14", k)] = "reject-body"                                      # D-028
for k in range(1, 11):
    M2_KIND[("A17", k)] = "accept"                                           # D-035: method-independent
for k in (1, 2, 3, 4, 5, 6, 10, 11):
    M2_KIND[("A18", k)] = "reject-body"                                      # D-031 / D-033 (11: 20 kB > 512)
for k in (7, 8, 9):
    M2_KIND[("A18", k)] = "accept"                                           # D-031: syntactically valid trailers
M2_KIND[("A18", 12)] = "incomplete"


def frame(data):
    """(consumed, body_len) of the first request of a WELL-FORMED sample (accept only)."""
    end = data.index(b"\r\n\r\n") + 4
    fields = [l.split(b":", 1) for l in data[:end - 4].split(b"\r\n")[1:]]
    vals = {}
    for name, value in fields:
        vals.setdefault(name.lower(), []).append(value.strip(b" \t"))
    if b"content-length" in vals:
        n = int(vals[b"content-length"][0])
        return end + n, n
    if b"transfer-encoding" not in vals:
        return end, 0
    i, total = end, 0
    while True:
        j = data.index(b"\r\n", i)
        size = int(data[i:j], 16)
        i = j + 2
        if size == 0:
            break
        total += size
        assert data[i + size:i + size + 2] == CRLF
        i += size + 2
    while not data.startswith(CRLF, i):                                     # trailer lines
        i = data.index(CRLF, i) + 2
    return i + 2, total


def m2_expect(rel, cls, expect, data, m2):
    if expect != "head-ok":
        assert m2 is None, rel
        return "reject-head"
    num = int(os.path.basename(rel)[:2])
    kind = m2 or M2_KIND.get((cls, num), "accept" if cls in ("valid", "A15", "A16") else None)
    assert kind in ("accept", "reject-framing", "reject-body", "incomplete"), (rel, kind)
    if kind != "accept":
        return kind
    consumed, body_len = frame(data)
    return "accept(consumed=%d, body_len=%d)" % (consumed, body_len)


def m3_expect(rel, cls, expect, data, m2):
    if rel in M3_HAND:
        return M3_HAND[rel]
    num = int(os.path.basename(rel)[:2])
    if (cls, num) in M3_OLD:
        return M3_OLD[(cls, num)]
    kind = m2_expect(rel, cls, expect, data, m2)
    assert not kind.startswith("accept") and kind != "incomplete", ("M3 expectation must be written by hand", rel)
    return "reject"


# ---------------------------------------------------------------- M4 response samples
# Each sample is the octets an UPSTREAM sends in answer to ONE request (`method /r HTTP/1.1`,
# `Host: a`, no body) forwarded by the connection core (difftest::conn::TEST_CONN: the M1
# test limits for response heads, max_content_length 8192, max_interim 3, pseudonym
# `ironhttp`), delivered in one read; `eos`: the upstream then ends its stream.
# Expectation (written by hand), what the CLIENT receives:
#   502                       the proxy's 502 (after any forwarded interim heads), and close
#   forward(status=S,len=N)   one complete forwarded response with N content octets
#   ...+close                 and the proxy closes (before any upstream end of stream)
#   abort(status=S)           the head is forwarded, then the proxy closes; the client
#                             sees an INCOMPLETE response
RESP_SAMPLES = []  # (relative path, class, method, eos, expect, description, bytes)


def resp(cls, slug, method, data, expect, desc, eos=False):
    assert "|" not in desc and "\n" not in desc, desc
    n = _counters.get(cls, 0) + 1
    _counters[cls] = n
    rel = "attacks/%s/%02d-%s.resp" % (CLASSES[cls], n, slug)
    RESP_SAMPLES.append((rel, cls, method, eos, expect, desc, bytes(data)))


def rhead(status_line, *fields):
    return b"".join(l + CRLF for l in (status_line,) + fields) + CRLF


OK = b"HTTP/1.1 200 OK"
CH5 = chunked(b"hello")

# A19: framing ambiguity in responses (RFC 9112 6.3 rules 3-6; D-077..D-080, D-091)
resp("A19", "cl-te", "GET", rhead(OK, cl(5), b"Transfer-Encoding: chunked") + CH5, "502", "CL and TE: rule 3, D-021 (a proxy MUST NOT forward it as is)")
resp("A19", "te-cl", "GET", rhead(OK, b"Transfer-Encoding: chunked", cl(5)) + CH5, "502", "TE then CL, D-021")
resp("A19", "cl-dup-same", "GET", rhead(OK, cl(5), cl(5)) + b"hello", "502", "two equal Content-Length lines, D-024")
resp("A19", "cl-dup-differ", "GET", rhead(OK, cl(5), cl(6)) + b"hello!", "502", "differing Content-Length lines: rule 5, the proxy MUST send 502")
resp("A19", "cl-list", "GET", rhead(OK, b"Content-Length: 5, 5") + b"hello", "502", "Content-Length list, D-025")
resp("A19", "cl-leading-zero", "GET", rhead(OK, b"Content-Length: 05") + b"hello", "502", "leading zero, D-026")
resp("A19", "cl-plus", "GET", rhead(OK, b"Content-Length: +5") + b"hello", "502", "sign, D-025")
resp("A19", "te-gzip-chunked", "GET", rhead(OK, b"Transfer-Encoding: gzip, chunked") + CH5, "502", "coding list, D-022 / D-080")
resp("A19", "te-twice", "GET", rhead(OK, b"Transfer-Encoding: chunked", b"Transfer-Encoding: chunked") + CH5, "502", "two TE lines, D-022")
resp("A19", "te-not-final", "GET", rhead(OK, b"Transfer-Encoding: gzip") + b"hello", "502", "chunked not final: rule 4 says close-delimited, refused by D-080")
resp("A19", "te-lookalike", "GET", rhead(OK, b"Transfer_Encoding: chunked") + CH5, "502", "look-alike framing name, D-039 / D-091")
resp("A19", "cl-over-limit", "GET", rhead(OK, cl(8193)), "502", "Content-Length above max_content_length 8192, D-027")
resp("A19", "conn-nominates-cl", "GET", rhead(OK, b"Connection: Content-Length", cl(5)) + b"hello", "502", "Connection nominates Content-Length: a conforming client would delete it, D-091 / D-053")
resp("A19", "chunk-ext", "GET", rhead(OK, b"Transfer-Encoding: chunked") + b"5;x=y" + CRLF + b"hello" + CRLF + b"0" + CRLF + CRLF, "abort(status=200)", "chunk extension in a response body, D-028: head forwarded, then close (no 502 after a forwarded head)")
resp("A19", "chunk-bare-lf", "GET", rhead(OK, b"Transfer-Encoding: chunked") + b"5\nhello" + CRLF + b"0" + CRLF + CRLF, "abort(status=200)", "bare LF in chunk framing, D-029")
resp("A19", "te-case", "GET", rhead(OK, b"transfer-encoding: CHUNKED") + CH5, "forward(status=200,len=5)", "TE chunked in any case is chunked; re-sent canonically")

# A20: response head obfuscation (RFC 9112 2.2, 4, 5; D-073..D-076)
resp("A20", "http10", "GET", rhead(b"HTTP/1.0 200 OK", cl(0)), "502", "HTTP/1.0 status line, D-073")
resp("A20", "lower-version", "GET", rhead(b"http/1.1 200 OK", cl(0)), "502", "lower-case HTTP-name, D-073")
resp("A20", "http12", "GET", rhead(b"HTTP/1.2 200 OK", cl(0)), "502", "HTTP/1.2, D-073")
resp("A20", "no-sp-empty-reason", "GET", rhead(b"HTTP/1.1 200", cl(0)), "502", "SP before an empty reason missing, D-075")
resp("A20", "double-sp", "GET", rhead(b"HTTP/1.1  200 OK", cl(0)), "502", "two SP before the code, D-075")
resp("A20", "status-600", "GET", rhead(b"HTTP/1.1 600 X", cl(0)), "502", "status outside 100..599, D-074")
resp("A20", "status-099", "GET", rhead(b"HTTP/1.1 099 X", cl(0)), "502", "status outside 100..599, D-074")
resp("A20", "status-2digit", "GET", rhead(b"HTTP/1.1 20 X", cl(0)), "502", "two-digit status, D-074")
resp("A20", "bare-lf-line", "GET", b"HTTP/1.1 200 OK\nContent-Length: 0\r\n\r\n", "502", "bare LF ends the status line, D-076")
resp("A20", "all-bare-lf", "GET", b"HTTP/1.1 200 OK\nContent-Length: 0\n\n", "502", "only bare LF: no CRLF CRLF ever; the proxy waits (D-100) until the upstream end, then 502", eos=True)
resp("A20", "obs-fold", "GET", rhead(OK, b"X-A: 1", b" folded", cl(0)), "502", "obs-fold in a response, D-076")
resp("A20", "ws-before-colon", "GET", rhead(OK, b"Content-Length : 5") + b"hello", "502", "whitespace before the colon (would hide the CL from some parsers), D-076")
resp("A20", "leading-crlf", "GET", CRLF + rhead(OK, cl(0)), "502", "empty line before the status line, D-076")
resp("A20", "nul-in-value", "GET", rhead(OK, b"X-A: a\x00b", cl(0)), "502", "NUL in a field value, D-076")
resp("A20", "ctl-in-reason", "GET", rhead(b"HTTP/1.1 200 O\x01K", cl(0)), "502", "control octet in the reason-phrase, D-075")
resp("A20", "reason-obs-text", "GET", rhead(b"HTTP/1.1 200 \tOK \x80\xff", cl(0)), "forward(status=200,len=0)", "HTAB, SP and obs-text are reason-phrase octets; forwarded verbatim (D-075)")
resp("A20", "empty-reason", "GET", rhead(b"HTTP/1.1 204 "), "forward(status=204,len=0)", "empty reason with its SP")

# A21: bodies on bodiless responses (RFC 9112 6.3 rule 1, RFC 9110 8.6; D-077, D-078, D-089)
resp("A21", "head-cl-with-body", "HEAD", rhead(OK, cl(5)) + b"hello", "forward(status=200,len=0)+close", "body octets after a HEAD response are unsolicited data: forwarded without them, then close (D-089)")
resp("A21", "head-cl", "HEAD", rhead(OK, cl(5)), "forward(status=200,len=0)", "HEAD response: Content-Length kept, no body, keep-alive")
resp("A21", "head-te-with-body", "HEAD", rhead(OK, b"Transfer-Encoding: chunked") + CH5, "forward(status=200,len=0)+close", "TE on a HEAD response is allowed (D-078), the chunked body octets are unsolicited")
resp("A21", "204-with-body", "GET", rhead(b"HTTP/1.1 204 No Content") + b"abc", "forward(status=204,len=0)+close", "body octets after a 204")
resp("A21", "204-cl0", "GET", rhead(b"HTTP/1.1 204 No Content", cl(0)), "forward(status=204,len=0)", "Content-Length: 0 on a 204: accepted, the line is removed when forwarding (D-106, amends D-077)")
resp("A21", "204-te", "GET", rhead(b"HTTP/1.1 204 No Content", b"Transfer-Encoding: chunked") + b"0" + CRLF + CRLF, "502", "TE on a 204, D-077")
resp("A21", "304-cl", "GET", rhead(b"HTTP/1.1 304 Not Modified", cl(100)), "forward(status=304,len=0)", "304 with the Content-Length of the full representation: kept, no body (D-078)")
resp("A21", "304-cl-dup", "GET", rhead(b"HTTP/1.1 304 Not Modified", cl(1), cl(1)), "502", "duplicate CL on a 304 is still refused, D-078")
resp("A21", "100-cl", "GET", rhead(b"HTTP/1.1 100 Continue", cl(0)) + rhead(OK, cl(0)), "502", "Content-Length on a 1xx, D-077")

# A22: response queue poisoning: unsolicited data, interims, 101 (D-081, D-083, D-089)
resp("A22", "two-responses-one-read", "GET", rhead(OK, cl(1)) + b"x" + rhead(OK, cl(0)), "forward(status=200,len=1)+close", "a second response with no request outstanding is never forwarded (D-089)")
resp("A22", "trailing-crlf", "GET", rhead(OK, cl(1)) + b"x" + CRLF, "forward(status=200,len=1)+close", "even a CRLF after the response closes (D-089 option (b))")
resp("A22", "101", "GET", rhead(b"HTTP/1.1 101 Switching Protocols", b"Upgrade: websocket", b"Connection: Upgrade"), "502", "unsolicited protocol switch, D-083")
resp("A22", "interim-flood", "GET", rhead(b"HTTP/1.1 100 Continue") * 4 + rhead(OK, cl(0)), "502", "more than max_interim (3) interim heads: 3 forwarded, then 502 (D-081)")
resp("A22", "interim-then-final", "GET", rhead(b"HTTP/1.1 100 Continue") + rhead(b"HTTP/1.1 103 Early Hints", b"Link: </s>") + rhead(OK, cl(2)) + b"ok", "forward(status=200,len=2)", "interim heads forwarded with Via, then the final response (D-081)")
resp("A22", "response-in-body", "GET", rhead(OK, cl(38)) + rhead(OK, cl(0)), "forward(status=200,len=38)", "a body that looks like a response stays content of the first one")
resp("A22", "1xx-after-final", "GET", rhead(OK, cl(0)) + rhead(b"HTTP/1.1 100 Continue"), "forward(status=200,len=0)+close", "an interim head after the final response is unsolicited (D-089)")

# A23: close-delimited and truncated responses (RFC 9112 6.3 rule 8, 8; D-084, D-090)
resp("A23", "until-close", "GET", rhead(OK, b"X-Foo: 1") + b"BBBB", "forward(status=200,len=4)", "close-delimited body ends at the upstream end; re-framed as chunked with connection: close (D-084)", eos=True)
resp("A23", "until-close-empty", "GET", rhead(OK), "forward(status=200,len=0)", "close-delimited, empty", eos=True)
resp("A23", "until-close-response-body", "GET", rhead(OK) + rhead(OK, cl(0)), "forward(status=200,len=38)", "a close-delimited body that looks like a response is content, re-framed", eos=True)
resp("A23", "cl-truncated", "GET", rhead(OK, cl(10)) + b"abcd", "abort(status=200)", "upstream end inside a Content-Length body: the client sees it incomplete (D-090)", eos=True)
resp("A23", "chunked-truncated", "GET", rhead(OK, b"Transfer-Encoding: chunked") + b"4" + CRLF + b"abcd" + CRLF, "abort(status=200)", "upstream end inside a chunked body: no last chunk is written", eos=True)
resp("A23", "head-truncated", "GET", b"HTTP/1.1 200 OK\r\nContent-Le", "502", "upstream end inside the head (D-090)", eos=True)
resp("A23", "nothing", "GET", b"", "502", "upstream closes without answering", eos=True)
resp("A23", "response-close", "GET", rhead(OK, b"Connection: close", cl(2)) + b"ok", "forward(status=200,len=2)+close", "Connection: close in the response: announced to the client, then close (D-085)")


# ---------------------------------------------------------------- output
def render_index():
    out = []
    out.append("# Corpus samples\n")
    out.append("GENERATED by `corpus/gen.py` - do not edit by hand; edit the generator and re-run it.\n")
    out.append("One row per raw sample. `Expect (M1 head)` is the expected verdict of the strict ironhttp head parser:\n")
    out.append("- `reject-head` - the request head itself is malformed under strict RFC 9112 parsing.")
    out.append("- `head-ok` - the head is syntactically valid; the attack is in framing semantics (M2/M3), described in the last column.")
    out.append("- `limit` - syntactically valid but over the test limits (D-015; `difftest::ironhttp::TEST_LIMITS`: max_head_len 65536, max_line_len 16384 without CRLF, max_fields 128); must be rejected.\n")
    out.append("A streaming parser may answer *incomplete* instead of *reject* for a `reject-head` sample that contains no `CRLF CRLF` (D-017); it must never accept it.\n")
    out.append("Policy assumed for the M1 column: version must be exactly `HTTP/1.1`; method is a token; request-target is")
    out.append("`1*(%x21-7E)`; exactly one SP between the request-line parts; CRLF only; no leading blank line; field name is a")
    out.append("token directly followed by `:`; field value bytes are SP / HTAB / `%x21-7E` / `%x80-FF`, OWS stripped, may be empty.\n")
    out.append("Bytes are shown in descriptions as `CRLF`, `LF`, `CR`, `SP`, `<TAB>`, `NUL`.\n")
    out.append("`Expect (M2 request)` is the expected verdict of the whole-request pipeline (head parser, framing, body decoder;")
    out.append("test limits plus `difftest::request::TEST_BODY_LIMITS`: max_content_length 8192, max_trailer_len 512, max_trailer_fields 8)")
    out.append("on the sample as one buffer: `reject-head`, `reject-framing`, `reject-body`, `incomplete`, or")
    out.append("`accept(consumed=N, body_len=M)` - the first request is exactly N octets with M content octets; octets after N are")
    out.append("left untouched. A decoder may still be waiting (`incomplete`) on a `reject-body` sample only if the defect lies in")
    out.append("the last max_trailer_len octets, which it may hold back unconsumed (D-040).\n")
    out.append("`Expect (M3 proxy)` is what the request-side proxy (test limits, pseudonym `ironhttp`) does with the sample as one")
    out.append("client stream: `reject` (the first request is refused; a chunked request may have had its head and some chunks")
    out.append("written before its body failed), or `forward(n_requests=N)` - N complete requests forwarded - optionally followed")
    out.append("by `+close` (the N-th carried `Connection: close`: nothing after it is consumed), `+reject` (a later request is")
    out.append("refused) or `+partial` (the stream ends inside the next request, whose head and body so far were forwarded).")
    out.append("Written by hand in `corpus/gen.py`; exact output octets for a subset: `difftest/tests/proxy_expected.rs`.\n")
    out.append("| File | Class | Expect (M1 head) | Expect (M2 request) | Expect (M3 proxy) | Bytes | What it does / later-milestone expectation |")
    out.append("|---|---|---|---|---|---|---|")
    for rel, cls, expect, desc, data, m2 in sorted(SAMPLES):
        out.append("| `%s` | %s | %s | %s | %s | %d | %s |" % (rel, cls, expect, m2_expect(rel, cls, expect, data, m2), m3_expect(rel, cls, expect, data, m2), len(data), desc))
    out.append("")
    counts = {}
    for _, cls, _, _, _, _ in SAMPLES:
        counts[cls] = counts.get(cls, 0) + 1
    out.append("Totals: %d samples (%s)." % (len(SAMPLES), ", ".join("%s: %d" % kv for kv in sorted(counts.items()))))
    out.append("")
    out.append("## M4 response samples (`*.resp`)\n")
    out.append("Each file is the octets an UPSTREAM sends in answer to one request `<Method> /r HTTP/1.1` + `Host: a` (no body),")
    out.append("forwarded by the connection core with `difftest::conn::TEST_CONN` (response heads: the M1 test limits; response")
    out.append("bodies: max_content_length 8192; max_interim 3), delivered in one read; `Upstream end` yes: the upstream then ends")
    out.append("its stream. `Expect (M4 client)` is what the client receives: `502` (after any forwarded interim heads, then")
    out.append("close); `forward(status=S,len=N)` one complete forwarded response with N content octets, `+close` if the proxy")
    out.append("then closes before any end of stream; `abort(status=S)` the head is forwarded, then the proxy closes and the client")
    out.append("sees an incomplete response. Checked by `difftest/tests/conn.rs::ironhttp_meets_every_response_expectation`.\n")
    out.append("| File | Class | Method | Upstream end | Expect (M4 client) | Bytes | What it does |")
    out.append("|---|---|---|---|---|---|---|")
    for rel, cls, method, eos, expect, desc, data in sorted(RESP_SAMPLES):
        out.append("| `%s` | %s | %s | %s | %s | %d | %s |" % (rel, cls, method, "yes" if eos else "no", expect, len(data), desc))
    out.append("")
    out.append("Totals: %d response samples." % len(RESP_SAMPLES))
    out.append("")
    return "\n".join(out).encode()


def hand_checks():
    """The computed accept numbers where they are the point of the sample, written out by hand."""
    by = {rel: data for rel, _, _, _, data, _ in SAMPLES}
    first = lambda rel: len(by[rel]) - len(NEXT)                              # noqa: E731
    for rel in ("valid/24-pipelined-after-cl.http", "valid/25-pipelined-after-chunked.http",
                "valid/26-pipelined-after-trailers.http", "valid/27-get-cl-zero.http",
                "attacks/A15-oversized/21-body-cl-at-limit.http", "attacks/A15-oversized/23-body-chunked-at-limit.http",
                "attacks/A15-oversized/26-trailers-at-limit.http"):
        assert frame(by[rel])[0] == first(rel), rel
    a17 = by["attacks/A17-body-on-bodiless/01-get-cl-smuggle.http"]
    assert frame(a17) == (len(a17), len(SMUG))                                # smuggled request IS the body
    assert frame(by["attacks/A17-body-on-bodiless/07-post-cl0-pipelined.http"]) == (len(head(POST, HOST, b"Content-Length: 0")), 0)
    assert frame(by["attacks/A17-body-on-bodiless/09-get-cl-partial.http"])[1] == 4


def main():
    hand_checks()
    check = "--check" in sys.argv[1:]
    wanted = {rel: data for rel, _, _, _, data, _ in SAMPLES}
    assert len(wanted) == len(SAMPLES), "duplicate sample path"
    for rel, _, _, _, _, _, data in RESP_SAMPLES:
        assert rel not in wanted, "duplicate sample path"
        wanted[rel] = data
    wanted["SAMPLES.md"] = render_index()
    existing = set()
    for sub in ("attacks", "valid"):
        for root, _, files in os.walk(os.path.join(HERE, sub)):
            for f in files:
                if f.endswith(".http") or f.endswith(".resp"):
                    existing.add(os.path.relpath(os.path.join(root, f), HERE))
    stale = sorted(existing - set(wanted))
    bad = 0
    for rel, data in sorted(wanted.items()):
        path = os.path.join(HERE, rel)
        old = None
        if os.path.exists(path):
            with open(path, "rb") as fh:
                old = fh.read()
        if old == data:
            continue
        if check:
            print("DIFFERS: corpus/" + rel)
            bad += 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as fh:
                fh.write(data)
    for rel in stale:
        if check:
            print("STALE: corpus/" + rel)
            bad += 1
        else:
            os.remove(os.path.join(HERE, rel))
    if check and bad:
        sys.exit(1)
    print("%s %d samples, %d bytes; %d response samples" % ("checked" if check else "wrote", len(SAMPLES), sum(len(s[4]) for s in SAMPLES), len(RESP_SAMPLES)))


if __name__ == "__main__":
    main()
