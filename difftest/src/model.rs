//! A small, hand-written executable model of the M1 head-parsing *policy*.
//!
//! This is NOT the spec and NOT verified. It encodes the policy as it was communicated to the
//! tester before `core/src/spec/**` existed:
//!
//! * request-line = method SP request-target SP "HTTP/1.1" CRLF, exactly one SP each
//! * method = token (1*tchar); request-target = 1*(%x21-7E); the version is exactly `HTTP/1.1`
//! * no empty line before the request line
//! * field-line = field-name ":" OWS field-value OWS CRLF; field-name = token
//! * field-value bytes: SP / HTAB / %x21-7E / %x80-FF (obs-text); OWS stripped; may be empty
//! * CRLF is the only line terminator; no obs-fold
//! * size limits (D-015) only in the `*_limited` variants
//!
//! It exists (a) to cross-check the `Expect` column of corpus/SAMPLES.md, (b) to stand in for
//! ironhttp in triage (the rejection reason labels), and (c) as a second
//! opinion once the real parser is wired: a disagreement between this model and ironhttp means
//! that either the model or the tester's understanding of the spec is wrong - both worth knowing.

use crate::{trim_ows, HeadParser, Verdict};

#[derive(Default)]
pub struct StrictModel;

pub fn is_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(b, b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~')
}

pub fn is_field_value_byte(b: u8) -> bool {
    b == b' ' || b == b'\t' || (0x21..=0x7e).contains(&b) || b >= 0x80
}

/// Size limits in the sense of D-015 (`ironhttp_core::spec::limits::Limits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelLimits {
    /// Octets of the whole head including the final CRLF CRLF.
    pub max_head_len: usize,
    /// Number of field lines.
    pub max_fields: usize,
    /// Octets of any one line, its CRLF not counted.
    pub max_line_len: usize,
}

/// Verdict, head length when accepted, and - when rejected - which rule was violated first,
/// labelled with the SPEC_DECISIONS.md entry that makes the input invalid. The label is what
/// docs/TRIAGE.md groups "reference accepts, ironhttp does not" disagreements by.
#[derive(Clone, Debug)]
pub struct Diag {
    pub verdict: Verdict,
    pub consumed: usize,
    pub reason: &'static str,
}

pub const R_LEADING_EMPTY: &str = "D-001 empty line (CR/LF) before the request-line";
pub const R_LEADING_WS: &str = "D-002 whitespace before the method";
pub const R_REQLINE_WS: &str = "D-002 request-line separators are not exactly one SP (extra SP, HTAB, trailing SP)";
pub const R_METHOD: &str = "D-008 method is not a token";
pub const R_CTL_METHOD: &str = "D-010 control octet in the method";
pub const R_NO_VERSION: &str = "D-007 request-line without HTTP-version (HTTP/0.9 style) or line break inside the target";
pub const R_TARGET_OBS: &str = "D-009 octet >= 0x80 in the request-target";
pub const R_TARGET_CTL: &str = "D-010 control octet in the request-target";
pub const R_VERSION: &str = "D-007 version is not exactly HTTP/1.1";
pub const R_BARE_LF: &str = "D-003 bare LF as line terminator";
pub const R_BARE_CR: &str = "D-004 bare CR";
pub const R_OBS_FOLD: &str = "D-006 line starting with SP/HTAB (obs-fold)";
pub const R_EMPTY_NAME: &str = "D-011 empty field name";
pub const R_WS_COLON: &str = "D-005 whitespace between field name and colon";
pub const R_NO_COLON: &str = "D-011 field line without colon";
pub const R_CTL_NAME: &str = "D-010 control octet in a field name";
pub const R_NAME: &str = "D-011 field name is not a token";
pub const R_CTL_VALUE: &str = "D-010 control octet in a field value";
pub const R_LIMIT: &str = "D-015 size limit exceeded";

fn is_ctl(b: u8) -> bool {
    b < 0x20 || b == 0x7f
}

/// The unbounded model, with diagnosis. Rejects at the first octet that makes every
/// continuation invalid.
pub fn diagnose(buf: &[u8]) -> Diag {
    let n = buf.len();
    let inc = || Diag { verdict: Verdict::Incomplete, consumed: 0, reason: "" };
    let rej = |reason| Diag { verdict: Verdict::Reject, consumed: 0, reason };

    // method SP
    let mut i = 0;
    while i < n && is_tchar(buf[i]) {
        i += 1;
    }
    if i == n {
        return inc();
    }
    if buf[i] != b' ' || i == 0 {
        return rej(match (i, buf[i]) {
            (0, b'\r' | b'\n') => R_LEADING_EMPTY,
            (0, b' ' | b'\t') => R_LEADING_WS,
            (_, b'\t') => R_REQLINE_WS,
            (_, c) if is_ctl(c) => R_CTL_METHOD,
            _ => R_METHOD,
        });
    }
    let method = buf[..i].to_vec();
    i += 1;

    // request-target SP
    let target_start = i;
    while i < n && (0x21..=0x7e).contains(&buf[i]) {
        i += 1;
    }
    if i == n {
        return inc();
    }
    if buf[i] != b' ' || i == target_start {
        return rej(match buf[i] {
            b' ' | b'\t' => R_REQLINE_WS,
            b'\r' | b'\n' => R_NO_VERSION,
            c if c >= 0x80 => R_TARGET_OBS,
            _ => R_TARGET_CTL,
        });
    }
    let target = buf[target_start..i].to_vec();
    i += 1;

    // "HTTP/1.1" CRLF
    for (k, &want) in b"HTTP/1.1\r\n".iter().enumerate() {
        if i + k == n {
            return inc();
        }
        let got = buf[i + k];
        if got != want {
            return rej(match (k, got) {
                (8, b'\n') => R_BARE_LF,
                (8, b' ' | b'\t') => R_REQLINE_WS,
                (9, _) => R_BARE_CR,
                _ => R_VERSION,
            });
        }
    }
    i += 10;

    let mut headers = Vec::new();
    loop {
        if i == n {
            return inc();
        }
        if buf[i] == b'\r' {
            if i + 1 == n {
                return inc();
            }
            if buf[i + 1] != b'\n' {
                return rej(R_BARE_CR);
            }
            return Diag { verdict: Verdict::Accept { method, target, headers }, consumed: i + 2, reason: "" };
        }
        // field-name ":"
        let name_start = i;
        while i < n && is_tchar(buf[i]) {
            i += 1;
        }
        if i == n {
            return inc();
        }
        if buf[i] != b':' || i == name_start {
            return rej(match (i == name_start, buf[i]) {
                (true, b' ' | b'\t') => R_OBS_FOLD,
                (true, b'\n') => R_BARE_LF,
                (true, b':') => R_EMPTY_NAME,
                (false, b' ' | b'\t') => R_WS_COLON,
                (_, b'\r' | b'\n') => R_NO_COLON,
                (_, c) if is_ctl(c) => R_CTL_NAME,
                _ => R_NAME,
            });
        }
        let name = buf[name_start..i].to_vec();
        i += 1;
        // OWS field-value OWS CRLF
        let value_start = i;
        while i < n && is_field_value_byte(buf[i]) {
            i += 1;
        }
        if i == n {
            return inc();
        }
        if buf[i] != b'\r' {
            return rej(if buf[i] == b'\n' { R_BARE_LF } else { R_CTL_VALUE });
        }
        let value = trim_ows(&buf[value_start..i]).to_vec();
        if i + 1 == n {
            return inc();
        }
        if buf[i + 1] != b'\n' {
            return rej(R_BARE_CR);
        }
        i += 2;
        headers.push((name, value));
    }
}

/// Length of the longest stretch of `buf` without CR or LF (in a valid head or head prefix:
/// the longest line, D-015).
pub fn longest_line(buf: &[u8]) -> usize {
    buf.split(|&b| b == b'\r' || b == b'\n').map(<[u8]>::len).max().unwrap_or(0)
}

/// The model with limits (D-015): an accepted head must respect all three limits; a valid
/// but unfinished head is rejected as soon as it cannot be completed within them (the model
/// checks the two cheap certain cases: the head limit is reached, or a line is already too
/// long). ironhttp may answer Incomplete in the second case (D-017).
pub fn diagnose_limited(buf: &[u8], limits: &ModelLimits) -> Diag {
    let d = diagnose(buf);
    let over = match &d.verdict {
        Verdict::Accept { headers, .. } => {
            d.consumed > limits.max_head_len
                || headers.len() > limits.max_fields
                || longest_line(&buf[..d.consumed]) > limits.max_line_len
        }
        Verdict::Incomplete => buf.len() >= limits.max_head_len || longest_line(buf) > limits.max_line_len,
        _ => false,
    };
    if over {
        Diag { verdict: Verdict::Reject, consumed: 0, reason: R_LIMIT }
    } else {
        d
    }
}

/// The contract's own conditions for an `Incomplete` answer
/// (`spec::contract::parse_request_head_contract`): the buffer is still shorter than
/// `max_head_len`, and it contains no CR LF CR LF (an accepted head ends at the first
/// CRLF CRLF, so a terminated head must be decided). Only when this holds may an
/// "ironhttp Incomplete, model Reject" pair be excused by D-017; otherwise it is a violation.
pub fn incomplete_permitted(buf: &[u8], limits: &ModelLimits) -> bool {
    buf.len() < limits.max_head_len && !buf.windows(4).any(|w| w == b"\r\n\r\n")
}

/// Parse a head (no limits); also returns the number of bytes the head occupies when accepted.
pub fn parse_with_len(buf: &[u8]) -> (Verdict, usize) {
    let d = diagnose(buf);
    (d.verdict, d.consumed)
}

/// The model with limits, as a [`HeadParser`].
pub struct LimitedModel(pub ModelLimits);

impl HeadParser for LimitedModel {
    fn name(&self) -> &'static str {
        "model"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        diagnose_limited(buf, &self.0).verdict
    }

    fn observe(&self, buf: &[u8]) -> crate::Observation {
        let d = diagnose_limited(buf, &self.0);
        crate::Observation { verdict: d.verdict, note: d.reason.to_string() }
    }
}

impl HeadParser for StrictModel {
    fn name(&self) -> &'static str {
        "model"
    }

    fn parse(&self, buf: &[u8]) -> Verdict {
        parse_with_len(buf).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(b: &[u8]) -> Verdict {
        StrictModel.parse(b)
    }

    #[test]
    fn accepts_simple() {
        let v = p(b"GET / HTTP/1.1\r\nHost:  a b \t\r\nX:\r\n\r\nBODY");
        assert_eq!(
            v,
            Verdict::Accept {
                method: b"GET".to_vec(),
                target: b"/".to_vec(),
                headers: vec![(b"Host".to_vec(), b"a b".to_vec()), (b"X".to_vec(), b"".to_vec())],
            }
        );
        assert_eq!(parse_with_len(b"GET / HTTP/1.1\r\n\r\nBODY").1, 18);
    }

    #[test]
    fn rejects() {
        for bad in [
            &b"GET / HTTP/1.1\nHost: x\r\n\r\n"[..],
            b"GET / HTTP/1.1\r\nHost : x\r\n\r\n",
            b"GET / HTTP/1.1\r\nHost: x\r\n y\r\n\r\n",
            b"GET / HTTP/1.1\r\nHost: x\x00\r\n\r\n",
            b"GET / HTTP/1.1\r\nHost: x\ry\r\n\r\n",
            b"GET / HTTP/1.1\r\nHost: x\r\n\n",
            b"GET  / HTTP/1.1\r\n\r\n",
            b"GET / HTTP/1.0\r\n\r\n",
            b"GET / HTTP/1.1 \r\n\r\n",
            b"\r\nGET / HTTP/1.1\r\n\r\n",
            b" GET / HTTP/1.1\r\n\r\n",
            b"GET /\xff HTTP/1.1\r\n\r\n",
            b"GET / HTTP/1.1\r\n: v\r\n\r\n",
            b"GET / HTTP/1.1\r\nnocolon\r\n\r\n",
            b"G@T / HTTP/1.1\r\n\r\n",
            b"GET / HTTP/1.1\r\r\n",
        ] {
            assert_eq!(p(bad), Verdict::Reject, "{}", crate::esc(bad));
        }
    }

    #[test]
    fn every_strict_prefix_is_incomplete() {
        let full = b"POST /a?b HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\nX-E:\r\n\r\n";
        assert!(p(full).is_accept());
        for n in 0..full.len() {
            assert_eq!(p(&full[..n]), Verdict::Incomplete, "prefix {}", n);
        }
    }
}

/// Kani smoke proof (bounded model checking; `cargo kani -p difftest`, see docs/TESTING.md).
/// Shows the Kani toolchain works in this repository; it says nothing about ironhttp-core.
#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// For every buffer of up to 6 bytes: the model does not panic or index out of bounds,
    /// an accepted head never claims more bytes than the buffer holds, and nothing this
    /// short is accepted (the shortest valid head is 16 bytes).
    #[kani::proof]
    #[kani::unwind(8)] // no loop runs more than 6 + 1 times on a 6-byte buffer
    fn model_is_panic_free_on_short_inputs() {
        let buf: [u8; 6] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let (verdict, consumed) = parse_with_len(&buf[..len]);
        assert!(consumed <= len);
        assert!(!verdict.is_accept());
    }
}

// =====================================================================================
// M2: framing and body decoding (policy model, written from the policy text of the M2
// brief and SPEC_DECISIONS.md D-021..D-048, not from core/). Byte-at-a-time and PROMPT:
// a body is rejected at the first octet after which no continuation can be accepted, and
// that position (`reject_at`) is reported, because it is what bounds the permitted
// "ironhttp still waits, model already rejects" difference (D-040).
// =====================================================================================

/// `ironhttp_core::spec::body_limits::BodyLimits`, as plain data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelBodyLimits {
    /// Content-Length value, or the sum of all chunk sizes (D-027).
    pub max_content_length: u64,
    /// Octets after the `0 CRLF` line: trailer field lines plus the final CRLF (D-033).
    pub max_trailer_len: usize,
    pub max_trailer_fields: usize,
}

/// How a request head says its body is delimited.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ModelFraming {
    NoBody,
    Length(u64),
    Chunked,
}

pub const R_LOOKALIKE: &str = "D-039 look-alike framing field name (`_` for `-`, e.g. Transfer_Encoding / Content_Length)";
pub const R_CL_AND_TE: &str = "D-021 Content-Length together with Transfer-Encoding";
pub const R_TE_DUP: &str = "D-022 more than one Transfer-Encoding field line";
pub const R_TE_VALUE: &str = "D-022 Transfer-Encoding value is not exactly `chunked` (lists, other codings, parameters, empty)";
pub const R_CL_DUP: &str = "D-024 more than one Content-Length field line (even equal values)";
pub const R_CL_SYNTAX: &str = "D-025 Content-Length value is not 1*DIGIT (sign, list, hex, space, empty, junk)";
pub const R_CL_ZERO: &str = "D-026 Content-Length with a leading zero";
pub const R_CL_LIMIT: &str = "D-027 Content-Length above max_content_length (incl. u64 overflow)";
pub const R_CHUNK_EXT: &str = "D-028 chunk extension";
pub const R_CHUNK_LF: &str = "D-029 bare LF / bare CR in chunk framing";
pub const R_CHUNK_DATA_END: &str = "D-029 chunk-data not followed by CRLF (chunk-size does not match the data)";
pub const R_CHUNK_SIZE: &str = "D-030 chunk-size is not canonical HEXDIG (leading zero, whitespace, sign, non-hex, empty)";
pub const R_CHUNK_LIMIT: &str = "D-027 chunked content above max_content_length (incl. chunk-size overflow)";
pub const R_TRAILER: &str = "D-031 malformed trailer field line (M1 field-line grammar)";
pub const R_TRAILER_LIMIT: &str = "D-033 trailer section over max_trailer_len or max_trailer_fields";

fn fold_name(b: u8) -> u8 {
    if b == b'_' {
        b'-'
    } else {
        b.to_ascii_lowercase()
    }
}

/// D-039: same length, equal after lower-casing and reading `_` as `-`, but not the real name.
fn is_lookalike(name: &[u8], real: &[u8]) -> bool {
    name.len() == real.len()
        && name.iter().zip(real).all(|(a, b)| fold_name(*a) == fold_name(*b))
        && !name.eq_ignore_ascii_case(real)
}

/// Framing of an accepted head (values already OWS-stripped). The method plays no role (D-035).
pub fn model_framing(headers: &[(Vec<u8>, Vec<u8>)], limits: &ModelBodyLimits) -> Result<ModelFraming, &'static str> {
    const TE: &[u8] = b"transfer-encoding";
    const CL: &[u8] = b"content-length";
    if headers.iter().any(|(n, _)| is_lookalike(n, TE) || is_lookalike(n, CL)) {
        return Err(R_LOOKALIKE);
    }
    let te: Vec<&[u8]> = headers.iter().filter(|(n, _)| n.eq_ignore_ascii_case(TE)).map(|(_, v)| &v[..]).collect();
    let cl: Vec<&[u8]> = headers.iter().filter(|(n, _)| n.eq_ignore_ascii_case(CL)).map(|(_, v)| &v[..]).collect();
    match (te.len(), cl.len()) {
        (0, 0) => Ok(ModelFraming::NoBody),
        (_, 1..) if !te.is_empty() => Err(R_CL_AND_TE),
        (1, 0) if te[0].eq_ignore_ascii_case(b"chunked") => Ok(ModelFraming::Chunked),
        (1, 0) => Err(R_TE_VALUE),
        (_, 0) => Err(R_TE_DUP),
        (0, 1) => {
            let v = cl[0];
            if v.is_empty() || !v.iter().all(u8::is_ascii_digit) {
                return Err(R_CL_SYNTAX);
            }
            if v.len() > 1 && v[0] == b'0' {
                return Err(R_CL_ZERO);
            }
            // At most 20 digits fit a u64; anything longer is over every limit.
            let n = if v.len() > 20 { None } else { v.iter().try_fold(0u64, |a, d| a.checked_mul(10)?.checked_add((d - b'0') as u64)) };
            match n {
                Some(n) if n <= limits.max_content_length => Ok(ModelFraming::Length(n)),
                _ => Err(R_CL_LIMIT),
            }
        }
        _ => Err(R_CL_DUP),
    }
}

/// Outcome of the body model on the octets that follow the head.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BodyDiag {
    /// The body ends after `consumed` octets.
    Accept { consumed: usize, body: Vec<u8>, trailers: Vec<(Vec<u8>, Vec<u8>)> },
    /// Octet `at` (index into the body octets) is the first after which no continuation is
    /// an accepted body.
    Reject { at: usize, reason: &'static str },
    /// Valid so far, not finished.
    Incomplete,
}

fn hexval(b: u8) -> Option<u64> {
    (b as char).to_digit(16).map(u64::from)
}

/// Chunked body (D-027..D-033), byte at a time.
fn model_chunked(rest: &[u8], limits: &ModelBodyLimits) -> BodyDiag {
    let n = rest.len();
    let rej = |at: usize, reason| BodyDiag::Reject { at, reason };
    let mut i = 0;
    let mut body = Vec::new();
    let mut total: u64 = 0;
    // chunks
    loop {
        if i == n {
            return BodyDiag::Incomplete;
        }
        let first = rest[i];
        if first == b'0' {
            // last-chunk: exactly "0" CRLF (D-030: no leading zeros, no extension)
            i += 1;
            if i == n {
                return BodyDiag::Incomplete;
            }
            match rest[i] {
                b'\r' => {}
                b'\n' => return rej(i, R_CHUNK_LF),
                b';' => return rej(i, R_CHUNK_EXT),
                _ => return rej(i, R_CHUNK_SIZE), // `00`, `05`, `0x5`, `0 `
            }
            i += 1;
            if i == n {
                return BodyDiag::Incomplete;
            }
            if rest[i] != b'\n' {
                return rej(i, R_CHUNK_LF);
            }
            i += 1;
            break;
        }
        if hexval(first).is_none() {
            return rej(i, if first == b';' { R_CHUNK_EXT } else if first == b'\n' { R_CHUNK_LF } else { R_CHUNK_SIZE });
        }
        let allowance = (limits.max_content_length - total) as u128;
        let mut size: u128 = 0;
        while i < n {
            match hexval(rest[i]) {
                Some(d) => {
                    size = size * 16 + d as u128;
                    if size > allowance {
                        return rej(i, R_CHUNK_LIMIT);
                    }
                    i += 1;
                }
                None => break,
            }
        }
        if i == n {
            return BodyDiag::Incomplete;
        }
        match rest[i] {
            b'\r' => {}
            b'\n' => return rej(i, R_CHUNK_LF),
            b';' => return rej(i, R_CHUNK_EXT),
            _ => return rej(i, R_CHUNK_SIZE), // whitespace, junk
        }
        i += 1;
        if i == n {
            return BodyDiag::Incomplete;
        }
        if rest[i] != b'\n' {
            return rej(i, R_CHUNK_LF);
        }
        i += 1;
        let size = size as usize;
        if n - i < size {
            return BodyDiag::Incomplete;
        }
        body.extend_from_slice(&rest[i..i + size]);
        total += size as u64;
        i += size;
        if i == n {
            return BodyDiag::Incomplete;
        }
        if rest[i] != b'\r' {
            return rej(i, if rest[i] == b'\n' { R_CHUNK_LF } else { R_CHUNK_DATA_END });
        }
        i += 1;
        if i == n {
            return BodyDiag::Incomplete;
        }
        if rest[i] != b'\n' {
            return rej(i, R_CHUNK_LF);
        }
        i += 1;
    }
    // trailer section: *( field-line CRLF ) CRLF, M1 field-line grammar (D-031),
    // within max_trailer_len octets (including the final CRLF) and max_trailer_fields (D-033).
    let start = i;
    let mut trailers: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    // Octets a shortest completion still needs, given the state after octet `j`; reject at
    // `j` as soon as the section can no longer fit.
    let fits = |j: usize, still_needed: usize| (j + 1 - start) + still_needed <= limits.max_trailer_len;
    loop {
        // line start
        if i == n {
            return BodyDiag::Incomplete;
        }
        let b = rest[i];
        if b == b'\r' {
            if !fits(i, 1) {
                return rej(i, R_TRAILER_LIMIT);
            }
            i += 1;
            if i == n {
                return BodyDiag::Incomplete;
            }
            if rest[i] != b'\n' {
                return rej(i, R_TRAILER);
            }
            return BodyDiag::Accept { consumed: i + 1, body, trailers };
        }
        if !is_tchar(b) {
            return rej(i, R_TRAILER); // LF, obs-fold, empty name, CTL, separator
        }
        if trailers.len() == limits.max_trailer_fields {
            return rej(i, R_TRAILER_LIMIT);
        }
        // name ":" (needs ":" CRLF CRLF afterwards)
        let name_start = i;
        while i < n && is_tchar(rest[i]) {
            if !fits(i, 5) {
                return rej(i, R_TRAILER_LIMIT);
            }
            i += 1;
        }
        if i == n {
            return BodyDiag::Incomplete;
        }
        if rest[i] != b':' {
            return rej(i, R_TRAILER);
        }
        let name = rest[name_start..i].to_vec();
        // value (needs CRLF CRLF afterwards)
        let value_start = i + 1;
        loop {
            if !fits(i, 4) {
                return rej(i, R_TRAILER_LIMIT);
            }
            i += 1;
            if i == n {
                return BodyDiag::Incomplete;
            }
            if !is_field_value_byte(rest[i]) {
                break;
            }
        }
        if rest[i] != b'\r' {
            return rej(i, R_TRAILER);
        }
        let value = trim_ows(&rest[value_start..i]).to_vec();
        if !fits(i, 3) {
            return rej(i, R_TRAILER_LIMIT);
        }
        i += 1;
        if i == n {
            return BodyDiag::Incomplete;
        }
        if rest[i] != b'\n' {
            return rej(i, R_TRAILER);
        }
        if !fits(i, 2) {
            return rej(i, R_TRAILER_LIMIT);
        }
        i += 1;
        trailers.push((name, value));
    }
}

/// The body that follows a head with the given framing.
pub fn model_body(framing: ModelFraming, rest: &[u8], limits: &ModelBodyLimits) -> BodyDiag {
    match framing {
        ModelFraming::NoBody => BodyDiag::Accept { consumed: 0, body: Vec::new(), trailers: Vec::new() },
        ModelFraming::Length(len) => {
            if (rest.len() as u64) < len {
                BodyDiag::Incomplete
            } else {
                BodyDiag::Accept { consumed: len as usize, body: rest[..len as usize].to_vec(), trailers: Vec::new() }
            }
        }
        ModelFraming::Chunked => model_chunked(rest, limits),
    }
}

/// The whole-request model: head (M1 model with limits), framing, body.
#[derive(Clone, Debug)]
pub struct ReqDiag {
    pub verdict: crate::request::RequestVerdict,
    /// Rejected requests: the SPEC_DECISIONS label of the violated rule.
    pub reason: &'static str,
    /// `Reject(Body)`: absolute offset (in the stream) of the first octet after which no
    /// continuation is an accepted request. Otherwise 0.
    pub reject_at: usize,
}

pub fn model_request(stream: &[u8], head_limits: &ModelLimits, body_limits: &ModelBodyLimits) -> ReqDiag {
    use crate::request::{RequestVerdict, Stage};
    let d = diagnose_limited(stream, head_limits);
    let (head, head_len) = match d.verdict {
        Verdict::Accept { .. } => (d.verdict, d.consumed),
        Verdict::Reject => return ReqDiag { verdict: RequestVerdict::Reject(Stage::Head), reason: d.reason, reject_at: 0 },
        _ => return ReqDiag { verdict: RequestVerdict::Incomplete { stage: Stage::Head, consumed: 0 }, reason: "", reject_at: 0 },
    };
    let Verdict::Accept { headers, .. } = &head else { unreachable!() };
    let framing = match model_framing(headers, body_limits) {
        Ok(f) => f,
        Err(reason) => return ReqDiag { verdict: RequestVerdict::Reject(Stage::Framing), reason, reject_at: 0 },
    };
    match model_body(framing, &stream[head_len..], body_limits) {
        BodyDiag::Accept { consumed, body, trailers } => ReqDiag {
            verdict: RequestVerdict::Accept { head, head_len, framing, body, trailers, consumed: head_len + consumed },
            reason: "",
            reject_at: 0,
        },
        BodyDiag::Reject { at, reason } => {
            ReqDiag { verdict: RequestVerdict::Reject(Stage::Body), reason, reject_at: head_len + at }
        }
        BodyDiag::Incomplete => {
            ReqDiag { verdict: RequestVerdict::Incomplete { stage: Stage::Body, consumed: head_len }, reason: "", reject_at: 0 }
        }
    }
}

#[cfg(test)]
mod body_tests {
    use super::*;

    const L: ModelBodyLimits = ModelBodyLimits { max_content_length: 100, max_trailer_len: 20, max_trailer_fields: 2 };

    fn h(pairs: &[(&str, &str)]) -> Vec<(Vec<u8>, Vec<u8>)> {
        pairs.iter().map(|(a, b)| (a.as_bytes().to_vec(), b.as_bytes().to_vec())).collect()
    }

    #[test]
    fn framing_rules() {
        use ModelFraming::*;
        assert_eq!(model_framing(&h(&[("Host", "x")]), &L), Ok(NoBody));
        assert_eq!(model_framing(&h(&[("transfer-ENCODING", "ChUnKeD")]), &L), Ok(Chunked));
        assert_eq!(model_framing(&h(&[("Content-Length", "0")]), &L), Ok(Length(0)));
        assert_eq!(model_framing(&h(&[("Content-Length", "100")]), &L), Ok(Length(100)));
        assert_eq!(model_framing(&h(&[("Content-Length", "101")]), &L), Err(R_CL_LIMIT));
        assert_eq!(model_framing(&h(&[("Content-Length", "99999999999999999999999")]), &L), Err(R_CL_LIMIT));
        assert_eq!(model_framing(&h(&[("Content-Length", "05")]), &L), Err(R_CL_ZERO));
        assert_eq!(model_framing(&h(&[("Content-Length", "5, 5")]), &L), Err(R_CL_SYNTAX));
        assert_eq!(model_framing(&h(&[("Content-Length", "")]), &L), Err(R_CL_SYNTAX));
        assert_eq!(model_framing(&h(&[("Content-Length", "5"), ("content-length", "5")]), &L), Err(R_CL_DUP));
        assert_eq!(model_framing(&h(&[("Content-Length", "5"), ("Transfer-Encoding", "chunked")]), &L), Err(R_CL_AND_TE));
        assert_eq!(model_framing(&h(&[("Transfer-Encoding", "chunked"), ("Transfer-Encoding", "chunked")]), &L), Err(R_TE_DUP));
        assert_eq!(model_framing(&h(&[("Transfer-Encoding", "gzip, chunked")]), &L), Err(R_TE_VALUE));
        assert_eq!(model_framing(&h(&[("Transfer_Encoding", "chunked")]), &L), Err(R_LOOKALIKE));
        assert_eq!(model_framing(&h(&[("CONTENT_LENGTH", "5")]), &L), Err(R_LOOKALIKE));
        assert_eq!(model_framing(&h(&[("X-Transfer-Encoding", "chunked"), ("Content-Length-Hint", "x")]), &L), Ok(NoBody));
    }

    fn chunked(s: &[u8]) -> BodyDiag {
        model_body(ModelFraming::Chunked, s, &L)
    }

    #[test]
    fn chunked_rules() {
        assert_eq!(
            chunked(b"5\r\nhello\r\nA\r\n0123456789\r\n0\r\nX: a \r\n\r\nNEXT"),
            BodyDiag::Accept { consumed: 37, body: b"hello0123456789".to_vec(), trailers: h(&[("X", "a")]) }
        );
        let at = |s: &[u8]| match chunked(s) {
            BodyDiag::Reject { at, reason } => (at, reason),
            other => panic!("{:?}", other),
        };
        assert_eq!(at(b"05\r\n"), (1, R_CHUNK_SIZE));
        assert_eq!(at(b"5;x\r\n"), (1, R_CHUNK_EXT));
        assert_eq!(at(b"5\nhello"), (1, R_CHUNK_LF));
        assert_eq!(at(b"5\r\nhelloX"), (8, R_CHUNK_DATA_END));
        assert_eq!(at(b"65\r\n"), (1, R_CHUNK_LIMIT)); // 0x65 = 101 > 100
        assert_eq!(chunked(b"64\r\n"), BodyDiag::Incomplete); // exactly 100: fine so far
        // Trailer limit 20 octets incl. the final CRLF: "X: 1234567890123" CRLF CRLF is exactly 20.
        assert_eq!(
            chunked(b"0\r\nX: 1234567890123\r\n\r\n"),
            BodyDiag::Accept { consumed: 23, body: vec![], trailers: h(&[("X", "1234567890123")]) }
        );
        // One more value octet: after it, 17 octets + CRLF CRLF > 20.
        assert_eq!(at(b"0\r\nX: 12345678901234\r\n"), (19, R_TRAILER_LIMIT));
        assert_eq!(at(b"0\r\nA:\r\nB:\r\nC:\r\n\r\n"), (11, R_TRAILER_LIMIT));
        assert_eq!(at(b"0\r\nX : v\r\n\r\n"), (4, R_TRAILER));
        assert_eq!(at(b"00\r\n\r\n"), (1, R_CHUNK_SIZE));
        assert_eq!(at(b"0\n\r\n"), (1, R_CHUNK_LF));
    }
}
