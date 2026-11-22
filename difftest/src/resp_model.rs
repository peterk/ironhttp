//! M4 independent model of the response side: response-head grammar (RFC 9112 §4, §2.1, §5),
//! response framing (RFC 9112 §6.3, all eight rules in order), what the proxy forwards for an
//! acceptable response (D-077..D-086, D-091), one answer as the proxy must write it, and a strict
//! CLIENT reader of the proxy's output.
//!
//! UNVERIFIED TEST CODE, written from the RFC text and the decision log (SPEC_DECISIONS.md
//! D-073..D-100), NOT from core/. The request-side pieces (Connection list syntax, the hop-by-hop
//! set, look-alikes) follow the M3 policy model (`proxy_model.rs`), which is itself independent
//! of core/.

use crate::model::{is_field_value_byte, is_tchar, model_body, model_framing, BodyDiag, ModelBodyLimits, ModelFraming, ModelLimits};
use crate::proxy_model::{HOP_BY_HOP, SPECIAL};
use crate::trim_ows;

// ------------------------------------------------------------------ decision labels

pub const R_VERSION: &str = "D-073 status line version is not exactly HTTP/1.1 (HTTP/1.0, lower case, HTTP/2)";
pub const R_STATUS: &str = "D-074 status code not 3 digits in 100..599";
pub const R_STATUS_SP: &str = "D-075 status-line separators not exactly SP (missing SP before an empty reason, HTAB, extra SP before the code)";
pub const R_REASON: &str = "D-075 reason-phrase octet not HTAB / SP / VCHAR / obs-text (CTL, DEL, NUL)";
pub const R_LEADING: &str = "D-076 empty line (CRLF / LF) before the status line";
pub const R_BARE_LF: &str = "D-076 bare LF as line terminator (D-003 for responses)";
pub const R_BARE_CR: &str = "D-076 bare CR (D-004 for responses)";
pub const R_OBS_FOLD: &str = "D-076 obs-fold in a response head (D-006 for responses)";
pub const R_WS_COLON: &str = "D-076 whitespace between field name and colon (D-005 for responses)";
pub const R_NAME: &str = "D-076 field name not a token / no colon / empty name (D-011 for responses)";
pub const R_VALUE: &str = "D-076 control octet in a field value (D-010 for responses)";
pub const R_LIMIT: &str = "D-076 response head over a limit (D-015 for responses)";

pub const R_1XX_204_FRAMING: &str = "D-077/D-106 Transfer-Encoding or Content-Length on a 1xx / 204 (other than exactly `Content-Length: 0` on a 204)";
pub const R_HEAD_304_FRAMING: &str = "D-078 invalid framing fields on a response to HEAD / a 304";
pub const R_CONNECT_2XX: &str = "D-079 2xx to CONNECT";
pub const R_TE_NOT_CHUNKED: &str = "D-080 / D-022 Transfer-Encoding other than exactly one `chunked`";
pub const R_FRAMING: &str = "D-021..D-027, D-039 framing fields invalid (TE+CL, dup / bad CL, look-alike, over limit)";
pub const R_101: &str = "D-083 101 Switching Protocols";
pub const R_CONN_SYNTAX: &str = "D-091 / D-052 response Connection element is not a token";
pub const R_CONN_REFUSED: &str = "D-091 / D-053 response Connection nominates Content-Length / Transfer-Encoding / Host / Via";
pub const R_LOOKALIKE: &str = "D-091 / D-067 `_` look-alike of a special field name in a response";
pub const R_INTERIMS: &str = "D-081 more than max_interim interim responses";
pub const R_BODY: &str = "D-027..D-033 chunked response body malformed / over a limit";
pub const R_UNTIL_LIMIT: &str = "D-080 close-delimited body over max_content_length";

// ------------------------------------------------------------------ response head

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RespHead {
    pub status: u16,
    pub reason: Vec<u8>,
    /// Field lines in order, values OWS-stripped.
    pub fields: Vec<(Vec<u8>, Vec<u8>)>,
}

impl RespHead {
    pub fn values(&self, name: &[u8]) -> Vec<&[u8]> {
        self.fields.iter().filter(|(n, _)| n.eq_ignore_ascii_case(name)).map(|(_, v)| &v[..]).collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RespVerdict {
    Complete { head: RespHead, consumed: usize },
    /// No CRLF CRLF within the limit yet. `hopeless` is the label of the first rule a complete
    /// line already violates (the parser may keep waiting, D-100 / D-017).
    Incomplete { hopeless: Option<&'static str> },
    Reject(&'static str),
}

impl RespVerdict {
    pub fn kind(&self) -> &'static str {
        match self {
            RespVerdict::Complete { .. } => "ACC",
            RespVerdict::Incomplete { .. } => "INC",
            RespVerdict::Reject(_) => "REJ",
        }
    }
}

fn is_reason_octet(b: u8) -> bool {
    b == b' ' || b == b'\t' || (0x21..=0x7e).contains(&b) || b >= 0x80
}

/// RFC 9112 §4: status-line = HTTP-version SP status-code SP [ reason-phrase ].
fn status_line(line: &[u8]) -> Result<(u16, Vec<u8>), &'static str> {
    if line.is_empty() {
        return Err(R_LEADING);
    }
    if line.len() < 8 || &line[..8] != b"HTTP/1.1" {
        return Err(R_VERSION);
    }
    let rest = &line[8..];
    if rest.first() != Some(&b' ') {
        return Err(R_STATUS_SP);
    }
    let rest = &rest[1..];
    if rest.len() < 3 || !rest[..3].iter().all(u8::is_ascii_digit) {
        if rest.first().map_or(false, |&b| b == b' ' || b == b'\t') {
            return Err(R_STATUS_SP);
        }
        return Err(R_STATUS);
    }
    let code = rest[..3].iter().fold(0u16, |a, d| a * 10 + (d - b'0') as u16);
    if !(100..=599).contains(&code) {
        return Err(R_STATUS);
    }
    let rest = &rest[3..];
    match rest.first() {
        Some(b' ') => {}
        None | Some(b'\t') => return Err(R_STATUS_SP),
        Some(b) if b.is_ascii_digit() => return Err(R_STATUS),
        Some(_) => return Err(R_STATUS_SP),
    }
    let reason = &rest[1..];
    if !reason.iter().all(|&b| is_reason_octet(b)) {
        return Err(R_REASON);
    }
    Ok((code, reason.to_vec()))
}

/// RFC 9112 §5 / RFC 9110 §5.5: field-line = field-name ":" OWS field-value OWS (M1 rules).
fn field_line(line: &[u8]) -> Result<(Vec<u8>, Vec<u8>), &'static str> {
    match line.first() {
        Some(b' ') | Some(b'\t') => return Err(R_OBS_FOLD),
        _ => {}
    }
    let name_end = line.iter().position(|&b| !is_tchar(b)).unwrap_or(line.len());
    if name_end == line.len() {
        return Err(R_NAME);
    }
    match line[name_end] {
        b':' if name_end > 0 => {}
        b' ' | b'\t' if name_end > 0 => {
            let after = line[name_end..].iter().position(|&b| b != b' ' && b != b'\t').map(|p| line[name_end + p]);
            return Err(if after == Some(b':') { R_WS_COLON } else { R_NAME });
        }
        _ => return Err(R_NAME),
    }
    let value = &line[name_end + 1..];
    if !value.iter().all(|&b| is_field_value_byte(b)) {
        return Err(R_VALUE);
    }
    Ok((line[..name_end].to_vec(), trim_ows(value).to_vec()))
}

/// Split `h` (ending in CRLF CRLF, the first one) into lines; reject bare CR / LF.
fn lines_of(h: &[u8]) -> Result<Vec<&[u8]>, &'static str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < h.len() {
        match h[i] {
            b'\r' => {
                if h.get(i + 1) != Some(&b'\n') {
                    return Err(R_BARE_CR);
                }
                lines.push(&h[start..i]);
                i += 2;
                start = i;
            }
            b'\n' => return Err(R_BARE_LF),
            _ => i += 1,
        }
    }
    Ok(lines)
}

/// First rule violated by the complete lines in `buf` (no CRLF CRLF in it), for labelling only.
fn hopeless_prefix(buf: &[u8]) -> Option<&'static str> {
    // a bare LF / CR anywhere in what we have (a CR at the very end may still get its LF)
    for (i, &b) in buf.iter().enumerate() {
        if b == b'\n' && (i == 0 || buf[i - 1] != b'\r') {
            return Some(if i == 0 { R_LEADING } else { R_BARE_LF });
        }
        if b == b'\r' && i + 1 < buf.len() && buf[i + 1] != b'\n' {
            return Some(R_BARE_CR);
        }
    }
    let mut start = 0;
    let mut first = true;
    let mut i = 0;
    while i + 1 < buf.len() {
        if buf[i] == b'\r' && buf[i + 1] == b'\n' {
            let line = &buf[start..i];
            let r = if first { status_line(line).err() } else { field_line(line).err() };
            if r.is_some() {
                return r;
            }
            first = false;
            i += 2;
            start = i;
        } else {
            i += 1;
        }
    }
    // the unterminated last line: only the status-line prefix can be judged cheaply
    let line = &buf[start..];
    if first && !line.is_empty() {
        let n = line.len().min(9);
        if &line[..n] != &b"HTTP/1.1 "[..n] {
            return Some(R_VERSION);
        }
    }
    None
}

/// The response-head model with limits (D-076: M1 grammar and limits).
pub fn model_resp_head(buf: &[u8], limits: &ModelLimits) -> RespVerdict {
    let end = buf.windows(4).position(|w| w == b"\r\n\r\n").map(|p| p + 4);
    let end = match end {
        Some(e) if e <= limits.max_head_len => e,
        Some(_) => return RespVerdict::Reject(R_LIMIT),
        None if buf.len() >= limits.max_head_len => return RespVerdict::Reject(R_LIMIT),
        None => return RespVerdict::Incomplete { hopeless: hopeless_prefix(buf) },
    };
    let h = &buf[..end];
    let lines = match lines_of(h) {
        Ok(l) => l,
        Err(r) => return RespVerdict::Reject(r),
    };
    // lines: status, fields..., "" (the empty line), and the split leaves no trailing piece.
    let (status, reason) = match status_line(lines[0]) {
        Ok(s) => s,
        Err(r) => return RespVerdict::Reject(r),
    };
    let mut fields = Vec::new();
    for l in &lines[1..lines.len() - 1] {
        match field_line(l) {
            Ok(f) => fields.push(f),
            Err(r) => return RespVerdict::Reject(r),
        }
    }
    if fields.len() > limits.max_fields || lines.iter().any(|l| l.len() > limits.max_line_len) {
        return RespVerdict::Reject(R_LIMIT);
    }
    RespVerdict::Complete { head: RespHead { status, reason, fields }, consumed: end }
}

// ------------------------------------------------------------------ framing (RFC 9112 §6.3)

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RespFraming {
    NoBody,
    Length(u64),
    Chunked,
    UntilClose,
}

fn any_length(bl: &ModelBodyLimits) -> ModelBodyLimits {
    ModelBodyLimits { max_content_length: u64::MAX, ..*bl }
}

fn framing_label(e: &'static str) -> &'static str {
    if e == crate::model::R_TE_VALUE || e == crate::model::R_TE_DUP {
        R_TE_NOT_CHUNKED
    } else {
        R_FRAMING
    }
}

/// RFC 9112 §6.3 for the response to a request with method `method`:
///   1. HEAD, 1xx, 204, 304: no body (D-077: 1xx/204 must carry no TE/CL; D-078: HEAD/304 may,
///      but they must be valid, without the content limit);
///   2. 2xx to CONNECT: tunnel -> refused (D-079);
///   3.-6. TE+CL, TE chunked final, TE otherwise, CL: as the M2 request framing (D-021..D-027,
///      D-039, D-080: a TE that is not exactly `chunked` is refused, not close-delimited);
///   7. (requests only);
///   8. otherwise close-delimited.
/// HEAD / CONNECT compared ignoring case (D-079).
pub fn model_resp_framing(method: &[u8], status: u16, fields: &[(Vec<u8>, Vec<u8>)], bl: &ModelBodyLimits) -> Result<RespFraming, &'static str> {
    let interim = (100..=199).contains(&status);
    if interim || status == 204 {
        return match model_framing(fields, bl) {
            Ok(ModelFraming::NoBody) => Ok(RespFraming::NoBody),
            // D-106: exactly one `Content-Length: 0` on a 204 is accepted (and not forwarded).
            Ok(ModelFraming::Length(0)) if status == 204 => Ok(RespFraming::NoBody),
            _ => Err(R_1XX_204_FRAMING),
        };
    }
    if method.eq_ignore_ascii_case(b"HEAD") || status == 304 {
        return match model_framing(fields, &any_length(bl)) {
            Ok(_) => Ok(RespFraming::NoBody),
            Err(_) => Err(R_HEAD_304_FRAMING),
        };
    }
    if method.eq_ignore_ascii_case(b"CONNECT") && (200..=299).contains(&status) {
        return Err(R_CONNECT_2XX);
    }
    match model_framing(fields, bl) {
        Ok(ModelFraming::NoBody) => Ok(RespFraming::UntilClose),
        Ok(ModelFraming::Length(n)) => Ok(RespFraming::Length(n)),
        Ok(ModelFraming::Chunked) => Ok(RespFraming::Chunked),
        Err(e) => Err(framing_label(e)),
    }
}

fn fold(b: u8) -> u8 {
    if b == b'_' {
        b'-'
    } else {
        b.to_ascii_lowercase()
    }
}

fn eq_folded(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| fold(*x) == fold(*y))
}

/// The Connection options of a field list (RFC 9110 §7.6.1, §5.6.1), or the D-052 / D-053
/// refusal.
pub fn conn_options(fields: &[(Vec<u8>, Vec<u8>)]) -> Result<Vec<Vec<u8>>, &'static str> {
    let mut options = Vec::new();
    for (_, v) in fields.iter().filter(|(n, _)| n.eq_ignore_ascii_case(b"connection")) {
        for piece in v.split(|&b| b == b',') {
            let s = trim_ows(piece);
            if s.is_empty() {
                continue;
            }
            if !s.iter().all(|&b| is_tchar(b)) {
                return Err(R_CONN_SYNTAX);
            }
            options.push(s.to_vec());
        }
    }
    if options.iter().any(|o| [&b"content-length"[..], b"transfer-encoding", b"host", b"via"].iter().any(|r| eq_folded(o, r))) {
        return Err(R_CONN_REFUSED);
    }
    Ok(options)
}

/// The response head is acceptable for a request with `method` (D-077..D-083, D-091); its framing.
pub fn model_resp_acceptable(method: &[u8], h: &RespHead, bl: &ModelBodyLimits) -> Result<RespFraming, &'static str> {
    let f = model_resp_framing(method, h.status, &h.fields, bl)?;
    if h.status == 101 {
        return Err(R_101);
    }
    conn_options(&h.fields)?;
    if h.fields.iter().any(|(n, _)| SPECIAL.iter().any(|s| eq_folded(n, s) && !n.eq_ignore_ascii_case(s))) {
        return Err(R_LOOKALIKE);
    }
    Ok(f)
}

/// D-085: the proxy closes both connections after this final response. `req_close`: the
/// request carried "close", or is a GET / DELETE with content (D-104; `Transformed::closes`).
pub fn closes_after(req_close: bool, h: &RespHead, f: RespFraming) -> bool {
    req_close
        || conn_options(&h.fields).map(|o| o.iter().any(|x| x.eq_ignore_ascii_case(b"close"))).unwrap_or(false)
        || f == RespFraming::UntilClose
}

/// The forwarded head (D-075 reason verbatim, D-078 kept Content-Length, D-084 UntilClose as
/// chunked, D-085 "connection: close", D-056 Via; dropped fields as D-054/D-091).
pub fn forward_head(h: &RespHead, f: RespFraming, close: bool, pseudonym: &[u8]) -> Vec<u8> {
    let options = conn_options(&h.fields).unwrap_or_default();
    let mut o = format!("HTTP/1.1 {:03} ", h.status).into_bytes();
    o.extend_from_slice(&h.reason);
    o.extend_from_slice(b"\r\n");
    for (n, v) in &h.fields {
        if HOP_BY_HOP.iter().any(|x| n.eq_ignore_ascii_case(x)) || options.iter().any(|x| n.eq_ignore_ascii_case(x)) {
            continue;
        }
        o.extend_from_slice(n);
        o.extend_from_slice(b": ");
        o.extend_from_slice(v);
        o.extend_from_slice(b"\r\n");
    }
    match f {
        // D-106: nothing for 1xx / 204 (a received `Content-Length: 0` on a 204 is removed).
        RespFraming::NoBody if (100..=199).contains(&h.status) || h.status == 204 => {}
        RespFraming::NoBody => {
            let cl = h.values(b"content-length");
            if cl.len() == 1 {
                o.extend_from_slice(b"content-length: ");
                o.extend_from_slice(cl[0]);
                o.extend_from_slice(b"\r\n");
            }
        }
        RespFraming::Length(n) => o.extend_from_slice(format!("content-length: {}\r\n", n).as_bytes()),
        RespFraming::Chunked | RespFraming::UntilClose => o.extend_from_slice(b"transfer-encoding: chunked\r\n"),
    }
    if close && h.status >= 200 {
        o.extend_from_slice(b"connection: close\r\n");
    }
    o.extend_from_slice(b"via: 1.1 ");
    o.extend_from_slice(pseudonym);
    o.extend_from_slice(b"\r\n\r\n");
    o
}

/// D-086: the fixed proxy-generated responses.
pub fn error_response(status: u16) -> Vec<u8> {
    let reason = match status {
        400 => "Bad Request",
        417 => "Expectation Failed",
        502 => "Bad Gateway",
        _ => panic!("not a proxy-generated status: {}", status),
    };
    format!("HTTP/1.1 {} {}\r\ncontent-length: 0\r\nconnection: close\r\n\r\n", status, reason).into_bytes()
}

pub fn chunk(data: &[u8]) -> Vec<u8> {
    let mut c = format!("{:x}\r\n", data.len()).into_bytes();
    c.extend_from_slice(data);
    c.extend_from_slice(b"\r\n");
    c
}

/// Data of each chunk of a chunked body that `model_body` accepted (`body` = its octets).
fn chunk_datas(body: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        let Some(j) = body[i..].windows(2).position(|w| w == b"\r\n").map(|p| i + p) else { break };
        let Ok(size) = usize::from_str_radix(std::str::from_utf8(&body[i..j]).unwrap_or("x"), 16) else { break };
        if size == 0 {
            break;
        }
        out.push(body[j + 2..j + 2 + size].to_vec());
        i = j + 2 + size + 2;
    }
    out
}

/// Data of each chunk whose data is (at least partly) present in a chunked body prefix that is
/// valid so far (one-shot granularity of the decoder when the body is incomplete).
fn chunk_datas_prefix(body: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        let Some(j) = body[i..].windows(2).position(|w| w == b"\r\n").map(|p| i + p) else { break };
        let Ok(size) = usize::from_str_radix(std::str::from_utf8(&body[i..j]).unwrap_or("x"), 16) else { break };
        if size == 0 {
            break;
        }
        let s = j + 2;
        let e = (s + size).min(body.len());
        if e > s {
            out.push(body[s..e].to_vec());
        }
        if s + size + 2 > body.len() {
            break;
        }
        i = s + size + 2;
    }
    out
}

// ------------------------------------------------------------------ one answer

#[derive(Clone, Copy, Debug)]
pub struct RespCfg<'a> {
    pub head_limits: ModelLimits,
    pub body_limits: ModelBodyLimits,
    pub max_interim: usize,
    pub pseudonym: &'a [u8],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnswerEnd {
    /// The answer is complete after `consumed` upstream octets; `closes`: D-085 close.
    Complete { closes: bool },
    /// More upstream octets are needed (the proxy waits). `hopeless`: a head that can no longer
    /// become acceptable, on which the proxy may wait anyway (D-100).
    Wait { hopeless: Option<&'static str> },
    /// The proxy writes 502 and closes (before the final head).
    Bad502(&'static str),
    /// The proxy closes without completing the forwarded response (chunked body refused,
    /// close-delimited body over the limit, CL / chunked body cut by the upstream end).
    Abort(&'static str),
}

#[derive(Clone, Debug)]
pub struct AnswerModel {
    /// Exact client octets, one-shot granularity (UntilClose: one chunk per presented run).
    pub out: Vec<u8>,
    /// Upstream octets consumed.
    pub consumed: usize,
    pub end: AnswerEnd,
    pub interims: Vec<RespHead>,
    pub fin: Option<(RespHead, RespFraming)>,
    /// The forwarded final head (exact octets), when there is one.
    pub fin_out: Vec<u8>,
    /// Response content forwarded.
    pub content: Vec<u8>,
}

/// The answer to a request with `method` (`req_close`: the request carried `close`) in the
/// upstream octets `up`, delivered in one piece; `eos`: the upstream stream ends after `up`.
pub fn model_answer(up: &[u8], method: &[u8], req_close: bool, cfg: &RespCfg, eos: bool) -> AnswerModel {
    let mut m = AnswerModel { out: Vec::new(), consumed: 0, end: AnswerEnd::Wait { hopeless: None }, interims: Vec::new(), fin: None, fin_out: Vec::new(), content: Vec::new() };
    let bl = &cfg.body_limits;
    // heads
    let (head, framing) = loop {
        let rest = &up[m.consumed..];
        match model_resp_head(rest, &cfg.head_limits) {
            RespVerdict::Reject(r) => {
                m.out.extend(error_response(502));
                m.end = AnswerEnd::Bad502(r);
                return m;
            }
            RespVerdict::Incomplete { hopeless } => {
                if eos {
                    m.out.extend(error_response(502));
                    m.end = AnswerEnd::Bad502(hopeless.unwrap_or("D-090 upstream end before the final head"));
                } else {
                    m.end = AnswerEnd::Wait { hopeless };
                }
                return m;
            }
            RespVerdict::Complete { head, consumed } => {
                let f = match model_resp_acceptable(method, &head, bl) {
                    Ok(f) => f,
                    Err(r) => {
                        m.out.extend(error_response(502));
                        m.end = AnswerEnd::Bad502(r);
                        return m;
                    }
                };
                if head.status < 200 {
                    if m.interims.len() == cfg.max_interim {
                        m.out.extend(error_response(502));
                        m.end = AnswerEnd::Bad502(R_INTERIMS);
                        return m;
                    }
                    m.out.extend(forward_head(&head, f, false, cfg.pseudonym));
                    m.interims.push(head);
                    m.consumed += consumed;
                    continue;
                }
                m.consumed += consumed;
                break (head, f);
            }
        }
    };
    let closes = closes_after(req_close, &head, framing);
    m.fin_out = forward_head(&head, framing, closes, cfg.pseudonym);
    m.out.extend_from_slice(&m.fin_out);
    m.fin = Some((head, framing));
    let rest = &up[m.consumed..];
    match framing {
        RespFraming::NoBody => m.end = AnswerEnd::Complete { closes },
        RespFraming::Length(n) => {
            let take = (n as usize).min(rest.len());
            m.content = rest[..take].to_vec();
            m.out.extend_from_slice(&rest[..take]);
            m.consumed += take;
            m.end = if take as u64 == n {
                AnswerEnd::Complete { closes }
            } else if eos {
                AnswerEnd::Abort("D-090 upstream end inside a Content-Length body")
            } else {
                AnswerEnd::Wait { hopeless: None }
            };
        }
        RespFraming::Chunked => match model_body(ModelFraming::Chunked, rest, bl) {
            BodyDiag::Accept { consumed, .. } => {
                for d in chunk_datas(&rest[..consumed]) {
                    m.content.extend_from_slice(&d);
                    m.out.extend(chunk(&d));
                }
                m.out.extend_from_slice(b"0\r\n\r\n");
                m.consumed += consumed;
                m.end = AnswerEnd::Complete { closes };
            }
            BodyDiag::Reject { at, reason } => {
                // The decoder forwards what it decoded before the hopeless octet (pieces depend
                // on where it stops: compared as content by the callers).
                for d in chunk_datas_prefix(&rest[..at]) {
                    m.content.extend_from_slice(&d);
                    m.out.extend(chunk(&d));
                }
                m.end = AnswerEnd::Abort(if reason == crate::model::R_CHUNK_LIMIT { R_BODY } else { reason });
            }
            BodyDiag::Incomplete => {
                for d in chunk_datas_prefix(rest) {
                    m.content.extend_from_slice(&d);
                    m.out.extend(chunk(&d));
                }
                m.end = if eos { AnswerEnd::Abort("D-090 upstream end inside a chunked body") } else { AnswerEnd::Wait { hopeless: None } };
            }
        },
        RespFraming::UntilClose => {
            if rest.len() as u64 > bl.max_content_length {
                // One-shot: nothing of the body is forwarded. Fragmented, the octets that
                // arrived while the body was still within the limit may have been forwarded
                // already: `content` is what may appear (as an incomplete response).
                m.content = rest.to_vec();
                m.end = AnswerEnd::Abort(R_UNTIL_LIMIT);
                return m;
            }
            if !rest.is_empty() {
                m.out.extend(chunk(rest));
            }
            m.content = rest.to_vec();
            m.consumed += rest.len();
            if eos {
                m.out.extend_from_slice(b"0\r\n\r\n");
                m.end = AnswerEnd::Complete { closes: true };
            } else {
                m.end = AnswerEnd::Wait { hopeless: None };
            }
        }
    }
    m
}

// ------------------------------------------------------------------ the strict client reader

/// One answer as an RFC 9112 client reads the proxy's output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadAnswer {
    pub interims: Vec<Vec<u8>>,
    /// Exact octets of the final head.
    pub head_bytes: Vec<u8>,
    pub head: RespHead,
    pub content: Vec<u8>,
    /// The body is complete (else the output ended inside it).
    pub complete: bool,
    /// Every chunk was in the canonical spelling (lower-case hex, no leading zero, no
    /// extension, no trailer).
    pub canonical: bool,
}

#[derive(Clone, Debug, Default)]
pub struct ClientRead {
    pub answers: Vec<ReadAnswer>,
    /// Octets after the last answer that are not a complete head (output ended inside a head).
    pub leftover: usize,
}

const NO_LIMITS: ModelLimits = ModelLimits { max_head_len: usize::MAX, max_fields: usize::MAX, max_line_len: usize::MAX };
const BIG_BODY: ModelBodyLimits = ModelBodyLimits { max_content_length: u64::MAX, max_trailer_len: usize::MAX / 4, max_trailer_fields: usize::MAX };

/// Read `out` as a client that sent requests with `methods`, in order (RFC 9112 §9.2: each
/// response pairs with the first request without a final response). After the methods run out
/// the reader uses `GET` (only a self-delimiting error response may come then). Every response
/// must be self-delimiting (the proxy never writes a close-delimited body, D-084): Err otherwise,
/// and on any grammar error.
pub fn read_client(out: &[u8], methods: &[Vec<u8>]) -> Result<ClientRead, String> {
    let mut r = ClientRead::default();
    let mut at = 0;
    let mut k = 0;
    let mut interims = Vec::new();
    while at < out.len() {
        let method: &[u8] = methods.get(k).map(|m| &m[..]).unwrap_or(b"GET");
        let (head, n) = match model_resp_head(&out[at..], &NO_LIMITS) {
            RespVerdict::Complete { head, consumed } => (head, consumed),
            RespVerdict::Incomplete { hopeless: None } => {
                r.leftover = out.len() - at;
                return Ok(r);
            }
            RespVerdict::Incomplete { hopeless: Some(e) } | RespVerdict::Reject(e) => {
                return Err(format!("answer {}: bad head at {}: {}", k, at, e))
            }
        };
        let head_bytes = out[at..at + n].to_vec();
        at += n;
        if head.status < 200 {
            if !head.values(b"content-length").is_empty() || !head.values(b"transfer-encoding").is_empty() {
                return Err(format!("answer {}: framing field on a 1xx", k));
            }
            interims.push(head_bytes);
            continue;
        }
        // RFC 9112 §6.3 as a client
        let te = head.values(b"transfer-encoding");
        let cl = head.values(b"content-length");
        let nobody = method == b"HEAD" || head.status == 204 || head.status == 304;
        let mut ans = ReadAnswer { interims: std::mem::take(&mut interims), head_bytes, head: head.clone(), content: Vec::new(), complete: true, canonical: true };
        if nobody {
            if head.status == 204 && (!te.is_empty() || !cl.is_empty()) {
                return Err(format!("answer {}: framing field on a 204", k));
            }
        } else if !te.is_empty() {
            if te.len() != 1 || te[0] != b"chunked" || !cl.is_empty() {
                return Err(format!("answer {}: forwarded framing not exactly one `transfer-encoding: chunked`", k));
            }
            match model_body(ModelFraming::Chunked, &out[at..], &BIG_BODY) {
                BodyDiag::Accept { consumed, body, trailers } => {
                    let canon: Vec<u8> = {
                        let mut c = Vec::new();
                        for d in chunk_datas(&out[at..at + consumed]) {
                            c.extend(chunk(&d));
                        }
                        c.extend_from_slice(b"0\r\n\r\n");
                        c
                    };
                    ans.canonical = trailers.is_empty() && canon == out[at..at + consumed] && !chunk_datas(&out[at..at + consumed]).iter().any(|d| d.is_empty());
                    ans.content = body;
                    at += consumed;
                }
                BodyDiag::Incomplete => {
                    ans.content = chunk_datas_prefix(&out[at..]).concat();
                    ans.complete = false;
                    at = out.len();
                }
                BodyDiag::Reject { at: p, reason } => return Err(format!("answer {}: bad chunked body at +{}: {}", k, p, reason)),
            }
        } else if cl.len() == 1 {
            let n: usize = std::str::from_utf8(cl[0]).ok().and_then(|s| s.parse().ok()).ok_or(format!("answer {}: bad content-length", k))?;
            if out.len() - at < n {
                ans.content = out[at..].to_vec();
                ans.complete = false;
                at = out.len();
            } else {
                ans.content = out[at..at + n].to_vec();
                at += n;
            }
        } else {
            return Err(format!("answer {}: not self-delimiting (no / several framing fields): status {}", k, head.status));
        }
        let incomplete = !ans.complete;
        r.answers.push(ans);
        k += 1;
        if incomplete {
            return Ok(r);
        }
    }
    if !interims.is_empty() {
        // interim heads with no final response yet
        r.answers.push(ReadAnswer { interims, head_bytes: Vec::new(), head: RespHead { status: 0, reason: Vec::new(), fields: Vec::new() }, content: Vec::new(), complete: false, canonical: true });
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    const L: ModelLimits = ModelLimits { max_head_len: 1000, max_fields: 10, max_line_len: 200 };

    fn acc(s: &[u8]) -> RespHead {
        match model_resp_head(s, &L) {
            RespVerdict::Complete { head, .. } => head,
            o => panic!("{:?}", o),
        }
    }
    fn rej(s: &[u8]) -> &'static str {
        match model_resp_head(s, &L) {
            RespVerdict::Reject(r) => r,
            o => panic!("{:?}", o),
        }
    }

    #[test]
    fn heads() {
        assert_eq!(acc(b"HTTP/1.1 200 OK\r\nA: b \r\n\r\n").fields, vec![(b"A".to_vec(), b"b".to_vec())]);
        assert_eq!(acc(b"HTTP/1.1 204 \r\n\r\n").reason, b"");
        assert_eq!(acc(b"HTTP/1.1 599  x\t\r\n\r\n").reason, b" x\t");
        assert_eq!(rej(b"HTTP/1.1 200\r\n\r\n"), R_STATUS_SP);
        assert_eq!(rej(b"HTTP/1.0 200 OK\r\n\r\n"), R_VERSION);
        assert_eq!(rej(b"HTTP/1.1 600 X\r\n\r\n"), R_STATUS);
        assert_eq!(rej(b"HTTP/1.1 099 X\r\n\r\n"), R_STATUS);
        assert_eq!(rej(b"HTTP/1.1 20 X\r\n\r\n"), R_STATUS);
        assert_eq!(rej(b"HTTP/1.1  200 X\r\n\r\n"), R_STATUS_SP);
        assert_eq!(rej(b"HTTP/1.1 200 O\x01K\r\n\r\n"), R_REASON);
        assert_eq!(rej(b"HTTP/1.1 200 OK\r\nA : b\r\n\r\n"), R_WS_COLON);
        assert_eq!(rej(b"HTTP/1.1 200 OK\r\nA: b\r\n c\r\n\r\n"), R_OBS_FOLD);
        assert_eq!(rej(b"HTTP/1.1 200 OK\nA: b\r\n\r\n"), R_BARE_LF);
        assert_eq!(rej(b"\r\nHTTP/1.1 200 OK\r\n\r\n"), R_LEADING);
        assert!(matches!(model_resp_head(b"HTTP/1.1 200 OK\nA: b\n\n", &L), RespVerdict::Incomplete { hopeless: Some(R_BARE_LF) }));
    }

    #[test]
    fn framing() {
        let bl = ModelBodyLimits { max_content_length: 100, max_trailer_len: 64, max_trailer_fields: 4 };
        let f = |m: &[u8], s, fs: &[(&str, &str)]| {
            let fs: Vec<_> = fs.iter().map(|(a, b)| (a.as_bytes().to_vec(), b.as_bytes().to_vec())).collect();
            model_resp_framing(m, s, &fs, &bl)
        };
        assert_eq!(f(b"GET", 200, &[]), Ok(RespFraming::UntilClose));
        assert_eq!(f(b"HEAD", 200, &[("Content-Length", "1000")]), Ok(RespFraming::NoBody));
        assert_eq!(f(b"GET", 304, &[("Content-Length", "1000")]), Ok(RespFraming::NoBody));
        assert_eq!(f(b"GET", 304, &[("Content-Length", "1"), ("Content-Length", "1")]), Err(R_HEAD_304_FRAMING));
        assert_eq!(f(b"GET", 204, &[("Content-Length", "0")]), Ok(RespFraming::NoBody));
        assert_eq!(f(b"GET", 204, &[("Content-Length", "1")]), Err(R_1XX_204_FRAMING));
        assert_eq!(f(b"GET", 100, &[("Content-Length", "0")]), Err(R_1XX_204_FRAMING));
        assert_eq!(f(b"GET", 100, &[]), Ok(RespFraming::NoBody));
        assert_eq!(f(b"CONNECT", 200, &[]), Err(R_CONNECT_2XX));
        assert_eq!(f(b"CONNECT", 404, &[("Content-Length", "3")]), Ok(RespFraming::Length(3)));
        assert_eq!(f(b"GET", 200, &[("Transfer-Encoding", "gzip")]), Err(R_TE_NOT_CHUNKED));
        assert_eq!(f(b"GET", 200, &[("Transfer-Encoding", "chunked"), ("Content-Length", "3")]), Err(R_FRAMING));
        assert_eq!(f(b"GET", 200, &[("Content-Length", "101")]), Err(R_FRAMING));
    }

    #[test]
    fn client_reader() {
        let out = b"HTTP/1.1 100 Continue\r\nvia: 1.1 p\r\n\r\nHTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\nvia: 1.1 p\r\n\r\n3\r\nabc\r\n0\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 5\r\nvia: 1.1 p\r\n\r\nHTTP/";
        let r = read_client(out, &[b"GET".to_vec(), b"HEAD".to_vec(), b"GET".to_vec()]).unwrap();
        assert_eq!(r.answers.len(), 2);
        assert_eq!(r.answers[0].interims.len(), 1);
        assert_eq!(r.answers[0].content, b"abc");
        assert!(r.answers[1].complete && r.answers[1].content.is_empty());
        assert_eq!(r.leftover, 5);
        // The same output read as GET, GET: the 5 octets are a body (F2 shape).
        let r = read_client(out, &[b"GET".to_vec(), b"GET".to_vec()]).unwrap();
        assert_eq!(r.answers[1].content, b"HTTP/");
    }
}

/// Kani harnesses on the compiled verified M4 response-head code (`cargo kani -p difftest`):
/// a cross-check of ghost-code erasure against this independent model, nothing more.
#[cfg(kani)]
mod kani_proofs {
    use ironhttp_core::conn::resp_head::{parse_status_line, RespHeadParser};
    use ironhttp_core::spec::conn_contract::{ResponseHeadParser, ResponseParseResult};
    use ironhttp_core::spec::limits::Limits;

    /// Independent, allocation-free status-line check (RFC 9112 §4, D-073..D-075).
    fn model_status(l: &[u8]) -> Option<u16> {
        if l.len() < 13 || &l[..9] != b"HTTP/1.1 " || l[12] != b' ' || !l[9..12].iter().all(u8::is_ascii_digit) {
            return None;
        }
        let s = (l[9] - b'0') as u16 * 100 + (l[10] - b'0') as u16 * 10 + (l[11] - b'0') as u16;
        if !(100..=599).contains(&s) {
            return None;
        }
        if l[13..].iter().all(|&b| b == b' ' || b == b'\t' || (0x21..=0x7e).contains(&b) || b >= 0x80) {
            Some(s)
        } else {
            None
        }
    }

    /// Every status line of up to 15 octets: the verified `parse_status_line` agrees exactly
    /// with the model (status value included); no panic, no out-of-bounds access.
    #[kani::proof]
    #[kani::unwind(17)]
    fn status_line_matches_model() {
        let buf: [u8; 15] = kani::any();
        let q: usize = kani::any();
        kani::assume(q <= buf.len());
        assert_eq!(parse_status_line(&buf, q), model_status(&buf[..q]));
    }

    /// Every buffer of up to 6 octets: never Complete (the shortest head is 17 octets), Reject
    /// exactly when it contains CRLF CRLF (no status line fits before it).
    #[kani::proof]
    #[kani::unwind(8)]
    fn parse_response_head_short_inputs() {
        let buf: [u8; 6] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let limits = Limits { max_head_len: 17, max_fields: 2, max_line_len: 13 };
        let b = &buf[..len];
        let has_end = len >= 4 && (0..=len - 4).any(|i| b[i] == 13 && b[i + 1] == 10 && b[i + 2] == 13 && b[i + 3] == 10);
        match RespHeadParser::parse_response_head(b, &limits) {
            ResponseParseResult::Complete { .. } => assert!(false),
            ResponseParseResult::Reject => assert!(has_end),
            ResponseParseResult::Incomplete => assert!(!has_end),
        }
    }
}
