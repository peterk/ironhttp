//! A deliberately liberal model of a recipient of the proxy's output (used by T4 only).
//!
//! The strict grammar of M1/M2 is what ironhttp accepts. A recipient that conforms to the RFCs
//! may accept more: RFC 9112 §2.2 lets it take a bare LF as a line terminator and skip empty
//! lines before the request-line; §6.3 lets it resolve duplicate Content-Length values and
//! Transfer-Encoding over Content-Length; §7.1.1 makes it ignore chunk extensions. Real
//! recipients go further. This model covers all of these at once:
//!
//!   lines     any line may end in LF or CR LF; empty lines may precede the request-line
//!   framing   on "plain" field lines it takes the RFC 9112 §6.3 decision, with field names
//!             compared case-insensitively AND with "_" read as "-" (D-039); on anything
//!             else (a line that is not  token ":" ..., a CR inside a line, obs-fold, both
//!             Transfer-Encoding and Content-Length, a Transfer-Encoding other than one line
//!             "chunked", Content-Length values that are not all the same number) it may
//!             choose ANY framing.
//!   chunked   chunk-size with leading zeros and any octets after the hex digits up to the
//!             line end (extensions, BWS, junk); bare-LF line ends; any trailer lines.
//!   limits    none.
//!
//! What it does not cover is listed in docs/M3_SPEC_NOTES.md (UNSURE section).

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::chars::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use super::transform::*;

verus! {

/// One line. RFC 9112 §2.2: "Although the line terminator for the start-line and fields is the
/// sequence CRLF, a recipient MAY recognize a single LF as a line terminator and ignore any
/// preceding CR." `content` is the line without its terminator: it holds no LF and does not
/// end with CR; `bytes` is `content` followed by LF or by CR LF.
pub open spec fn lenient_line(bytes: Seq<u8>, content: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < content.len() ==> #[trigger] content[i] != LF
    &&& content.len() >= 1 ==> content.last() != CR
    &&& bytes == content + seq![LF] || bytes == content + crlf()
}

/// Lines one after the other: `bytes` is one line per element of `contents`.
pub open spec fn lenient_lines(bytes: Seq<u8>, contents: Seq<Seq<u8>>) -> bool
    decreases contents.len(),
{
    if contents.len() == 0 {
        bytes.len() == 0
    } else {
        exists|line: Seq<u8>, rest: Seq<u8>|
            bytes == #[trigger] (line + rest) && lenient_line(line, contents[0]) && lenient_lines(
                rest,
                contents.drop_first(),
            )
    }
}

/// A head (RFC 9112 §2.1, §2.2): any number of empty lines (§2.2: "a server that is expecting
/// to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received
/// prior to the request-line"), then non-empty lines -- `lines[0]` is the request-line, the
/// others are field lines -- then one empty line. The request-line is not interpreted:
/// request framing does not depend on it (RFC 9112 §6: "Request message framing is
/// independent of method semantics").
pub open spec fn lenient_head(bytes: Seq<u8>, lines: Seq<Seq<u8>>) -> bool {
    exists|pre: Seq<u8>, empties: Seq<Seq<u8>>, mid: Seq<u8>, end: Seq<u8>|
        bytes == pre + mid + end && #[trigger] lenient_lines(pre, empties) && (forall|i: int|
            0 <= i < empties.len() ==> (#[trigger] empties[i]).len() == 0) && #[trigger] lenient_lines(mid, lines)
            && lines.len() >= 1 && (forall|i: int| 0 <= i < lines.len() ==> (#[trigger] lines[i]).len() >= 1)
            && #[trigger] lenient_line(end, Seq::empty())
}

/// A field line that every recipient splits the same way (RFC 9112 §5:
/// field-line = field-name ":" OWS field-value OWS; RFC 9110 §5.1: field-name = token):
/// it starts with a token directly followed by ":", and holds no CR (RFC 9112 §2.2: a bare CR
/// may be taken as invalid or replaced by SP).
pub open spec fn plain_field_line(c: Seq<u8>) -> bool {
    &&& exists|k: int| 1 <= k < c.len() && c[k] == COLON && #[trigger] is_token(c.subrange(0, k))
    &&& forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] != CR
}

/// The line is a field line named `name`, compared case-insensitively and with "_" read as
/// "-" (D-039). (`name` holds no ":", so where the name ends is not in doubt.)
pub open spec fn line_named(c: Seq<u8>, name: Seq<u8>) -> bool {
    c.len() > name.len() && eq_folded(c.subrange(0, name.len() as int), name) && c[name.len() as int] == COLON
}

/// The field line value of a line named `name`: what follows the ":", OWS removed (RFC 9112 §5.1).
pub open spec fn line_value(c: Seq<u8>, name: Seq<u8>) -> Seq<u8> {
    trim_ows(c.subrange(name.len() as int + 1, c.len() as int))
}

/// Exactly one line is a Transfer-Encoding line, and its value is "chunked" (any case).
pub open spec fn te_just_chunked(fls: Seq<Seq<u8>>) -> bool {
    exists|i: int|
        0 <= i < fls.len() && #[trigger] line_named(fls[i], name_transfer_encoding()) && eq_ignore_case(
            line_value(fls[i], name_transfer_encoding()),
            coding_chunked(),
        ) && forall|j: int| 0 <= j < fls.len() && j != i ==> !line_named(#[trigger] fls[j], name_transfer_encoding())
}

/// Every element of every Content-Length line is the number `n` as 1*DIGIT, leading zeros
/// allowed. RFC 9112 §6.3 rule 5: "unless the field value can be successfully parsed as a
/// comma-separated list ..., all values in the list are valid, and all values in the list are
/// the same (in which case, the message is processed with that single value used as the
/// Content-Length field value)"; RFC 9110 §8.6: Content-Length = 1*DIGIT.
pub open spec fn cl_all_equal(fls: Seq<Seq<u8>>, n: nat) -> bool {
    forall|i: int, j: int|
        0 <= i < fls.len() && line_named(fls[i], name_content_length()) && 0 <= j < list_elements(
            line_value(fls[i], name_content_length()),
        ).len() ==> digits_of(#[trigger] list_elements(line_value(fls[i], name_content_length()))[j], n)
}

/// `e` is 1*DIGIT and denotes `n`.
pub open spec fn digits_of(e: Seq<u8>, n: nat) -> bool {
    e.len() >= 1 && (forall|k: int| 0 <= k < e.len() ==> is_digit(#[trigger] e[k])) && decimal_value(e) == n
}

/// The framings a lenient recipient may choose for the field lines `fls` (`true` = may choose
/// `f`; choosing Invalid means rejecting). RFC 9112 §6.3, rules 3 to 7, made liberal:
///   a line that is not plain                      anything
///   Transfer-Encoding and Content-Length          anything  (rule 3; RFC 9112 §6.1: "MAY reject
///                                                 ... or process ... in accordance with the
///                                                 Transfer-Encoding alone")
///   Transfer-Encoding only                        Chunked if it is one line "chunked" (rule 4),
///                                                 otherwise anything
///   Content-Length only                           ContentLength(n) if all elements are n (rules
///                                                 5, 6), otherwise anything
///   neither                                       NoBody (rule 7)
pub open spec fn lenient_framing(fls: Seq<Seq<u8>>, f: Framing) -> bool {
    let te = exists|i: int| 0 <= i < fls.len() && #[trigger] line_named(fls[i], name_transfer_encoding());
    let cl = exists|i: int| 0 <= i < fls.len() && #[trigger] line_named(fls[i], name_content_length());
    if exists|i: int| 0 <= i < fls.len() && !#[trigger] plain_field_line(fls[i]) {
        true
    } else if te && cl {
        true
    } else if te {
        te_just_chunked(fls) ==> f == Framing::Chunked
    } else if cl {
        forall|n: nat| #[trigger] cl_all_equal(fls, n) ==> f == Framing::ContentLength(n)
    } else {
        f == Framing::NoBody
    }
}

/// The content of a chunk-size line is a size `n`: 1*HEXDIG (leading zeros allowed) whose value
/// is n, then anything that does not start with a HEXDIG. RFC 9112 §7.1:
/// chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF; §7.1.1: "A recipient MUST ignore
/// unrecognized chunk extensions." Here everything after the digits is ignored.
pub open spec fn lenient_size(c: Seq<u8>, n: nat) -> bool {
    exists|k: int|
        1 <= k <= c.len() && #[trigger] all_hexdig(c.subrange(0, k)) && (k < c.len() ==> !is_hexdig(c[k]))
            && hex_value(c.subrange(0, k)) == n
}

/// Chunks one after the other (RFC 9112 §7.1: chunk = chunk-size [ chunk-ext ] CRLF
/// chunk-data CRLF), each line end LF or CR LF; `chunks[i]` is the chunk-data of chunk i.
pub open spec fn lenient_chunks(bytes: Seq<u8>, chunks: Seq<Seq<u8>>) -> bool
    decreases chunks.len(),
{
    if chunks.len() == 0 {
        bytes.len() == 0
    } else {
        exists|sl: Seq<u8>, sc: Seq<u8>, el: Seq<u8>, rest: Seq<u8>|
            bytes == #[trigger] (sl + chunks[0] + el + rest) && #[trigger] lenient_line(sl, sc) && lenient_size(
                sc,
                chunks[0].len(),
            ) && chunks[0].len() >= 1 && lenient_line(el, Seq::empty()) && lenient_chunks(rest, chunks.drop_first())
    }
}

/// A chunked body (RFC 9112 §7.1: chunked-body = *chunk last-chunk trailer-section CRLF):
/// chunks, a size line of value 0 (last-chunk = 1*("0") [ chunk-ext ] CRLF), any number of
/// non-empty trailer lines, an empty line. `data` is the content.
pub open spec fn lenient_chunked(bytes: Seq<u8>, data: Seq<u8>) -> bool {
    exists|chunks: Seq<Seq<u8>>, cb: Seq<u8>, ll: Seq<u8>, lc: Seq<u8>, tb: Seq<u8>, tls: Seq<Seq<u8>>, end: Seq<u8>|
        bytes == cb + ll + tb + end && #[trigger] lenient_chunks(cb, chunks) && data == concat(chunks)
            && #[trigger] lenient_line(ll, lc) && lenient_size(lc, 0) && #[trigger] lenient_lines(tb, tls) && (forall|
            i: int,
        |
            0 <= i < tls.len() ==> (#[trigger] tls[i]).len() >= 1) && #[trigger] lenient_line(end, Seq::empty())
}

/// A body of framing `f` with content `body` (as M2 `wire_body`, without limits).
pub open spec fn lenient_body(f: Framing, bytes: Seq<u8>, body: Seq<u8>) -> bool {
    match f {
        Framing::NoBody => bytes.len() == 0 && body.len() == 0,
        Framing::ContentLength(n) => bytes.len() == n && body == bytes,
        Framing::Chunked => lenient_chunked(bytes, body),
        Framing::Invalid => false,
    }
}

/// `bytes` is one request with content `body`, as the lenient recipient may read it.
pub open spec fn lenient_request(bytes: Seq<u8>, body: Seq<u8>) -> bool {
    exists|hb: Seq<u8>, bb: Seq<u8>, lines: Seq<Seq<u8>>, f: Framing|
        bytes == hb + bb && #[trigger] lenient_head(hb, lines) && #[trigger] lenient_framing(lines.drop_first(), f)
            && #[trigger] lenient_body(f, bb, body)
}

/// `s` is `bs[0] + bs[1] + ...` and the lenient recipient may read each `bs[i]` as one request
/// with content `bodies[i]`.
pub open spec fn lenient_messages(s: Seq<u8>, bs: Seq<Seq<u8>>, bodies: Seq<Seq<u8>>) -> bool {
    &&& bs.len() == bodies.len()
    &&& s == concat(bs)
    &&& forall|i: int| 0 <= i < bs.len() ==> #[trigger] lenient_request(bs[i], bodies[i])
}

} // verus!
