//! Whole-request driver for the parser under test (M2): verified head parser, verified
//! framing decision, verified body decoder - exactly as a connection loop would drive them.
//!
//! UNVERIFIED GLUE. The caller obligations of the decoder contract
//! (core/src/spec/body_contract.rs, D-037, D-041) are honoured here and NOT checked by Verus:
//!
//! * `Decoder::new` is never called with `FramingExec::Invalid` (that is `Reject(Framing)`);
//! * `decode` is never called again after `Done` or `Reject`;
//! * octets a step did not consume are presented again, in front of newer octets;
//! * a `NeedMore` that consumed nothing means "waiting for more input": only then is the next
//!   fragment appended; a `NeedMore` that consumed something is followed by another call on
//!   what is left (possibly nothing);
//! * end of input while waiting is `Incomplete` - never a complete request.
//!
//! While driving, the driver records violations of what the contract promises (R6 and the
//! shape of every step) in [`Trace::violations`].

use ironhttp_core::body::decoder::Decoder;
use ironhttp_core::body::serialize::ChunkSerializer;
use ironhttp_core::framing::RequestFraming;
use ironhttp_core::parse::head::parse_request_head;
use ironhttp_core::parse::types::{FieldSpans, ParseResult, Span};
use ironhttp_core::spec::body_contract::{BodyDecoder, BodySerializer, FramingDecision, FramingExec, StepStatus};
use ironhttp_core::spec::body_limits::BodyLimits;
use ironhttp_core::spec::limits::Limits;

use crate::model::{ModelBodyLimits, ModelFraming, ModelLimits};
use crate::Verdict;

/// Body limits (D-027, D-033) the differential tests use. Test values; D-033 leaves them to
/// configuration. Corpus samples in A15 sit exactly at and one over them.
pub const TEST_BODY_LIMITS: ModelBodyLimits =
    ModelBodyLimits { max_content_length: 8192, max_trailer_len: 512, max_trailer_fields: 8 };

/// Tiny body limits, so that short generated / fuzzed inputs reach every limit path.
pub const TINY_BODY_LIMITS: ModelBodyLimits =
    ModelBodyLimits { max_content_length: 16, max_trailer_len: 24, max_trailer_fields: 2 };

/// Where a request was refused or is still waiting.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Stage {
    Head,
    Framing,
    Body,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RequestVerdict {
    /// A complete request: `head` is a `Verdict::Accept`, `consumed` = head + body octets.
    Accept {
        head: Verdict,
        head_len: usize,
        framing: ModelFraming,
        body: Vec<u8>,
        trailers: Vec<(Vec<u8>, Vec<u8>)>,
        consumed: usize,
    },
    Reject(Stage),
    /// End of input while waiting. `consumed`: octets of the stream consumed so far (head and
    /// body octets the decoder took); everything after it was still held unconsumed.
    Incomplete { stage: Stage, consumed: usize },
}

impl RequestVerdict {
    pub fn kind(&self) -> &'static str {
        match self {
            RequestVerdict::Accept { .. } => "ACC",
            RequestVerdict::Reject(Stage::Head) => "REJ-H",
            RequestVerdict::Reject(Stage::Framing) => "REJ-F",
            RequestVerdict::Reject(Stage::Body) => "REJ-B",
            RequestVerdict::Incomplete { .. } => "INC",
        }
    }

    pub fn is_accept(&self) -> bool {
        matches!(self, RequestVerdict::Accept { .. })
    }

    /// Equal as final answers: Incomplete compares by kind only (how far the decoder got is
    /// not part of the answer).
    pub fn same_answer(&self, other: &RequestVerdict) -> bool {
        match (self, other) {
            (RequestVerdict::Incomplete { stage: a, .. }, RequestVerdict::Incomplete { stage: b, .. }) => a == b,
            _ => self == other,
        }
    }

    /// Short description for tables: `ACC(consumed=N, body_len=M, trailers=K)`.
    pub fn describe(&self) -> String {
        match self {
            RequestVerdict::Accept { body, trailers, consumed, .. } => {
                if trailers.is_empty() {
                    format!("accept(consumed={}, body_len={})", consumed, body.len())
                } else {
                    format!("accept(consumed={}, body_len={}, trailers={})", consumed, body.len(), trailers.len())
                }
            }
            RequestVerdict::Reject(Stage::Head) => "reject-head".into(),
            RequestVerdict::Reject(Stage::Framing) => "reject-framing".into(),
            RequestVerdict::Reject(Stage::Body) => "reject-body".into(),
            RequestVerdict::Incomplete { .. } => "incomplete".into(),
        }
    }
}

/// Everything one drive of a stream produced.
#[derive(Clone, Debug)]
pub struct Trace {
    pub verdict: RequestVerdict,
    /// The data pieces handed out by the decoder, in order (empty pieces omitted).
    pub pieces: Vec<Vec<u8>>,
    /// Chunked and accepted: the body re-emitted with the verified `ChunkSerializer`, one
    /// chunk per data piece, then the last chunk with the decoded trailers (D-032).
    pub canonical_body: Option<Vec<u8>>,
    /// Decoder steps taken.
    pub steps: usize,
    /// Contract-shape / R6 violations seen while driving (empty when all is well).
    pub violations: Vec<String>,
}

pub fn core_limits(l: &ModelLimits) -> Limits {
    Limits { max_head_len: l.max_head_len, max_fields: l.max_fields, max_line_len: l.max_line_len }
}

pub fn core_body_limits(l: &ModelBodyLimits) -> BodyLimits {
    BodyLimits {
        max_content_length: l.max_content_length,
        max_trailer_len: l.max_trailer_len,
        max_trailer_fields: l.max_trailer_fields,
    }
}

fn copy(buf: &[u8], s: &Span) -> Vec<u8> {
    buf[s.start..s.end].to_vec()
}

fn copy_fields(buf: &[u8], f: &[FieldSpans]) -> Vec<(Vec<u8>, Vec<u8>)> {
    f.iter().map(|f| (copy(buf, &f.name), copy(buf, &f.value))).collect()
}

/// The fragments of `stream` cut at `cuts` (any order, out-of-range and duplicate cuts ignored).
pub fn fragments<'a>(stream: &'a [u8], cuts: &[usize]) -> Vec<&'a [u8]> {
    let mut c: Vec<usize> = cuts.iter().copied().filter(|&c| c > 0 && c < stream.len()).collect();
    c.sort_unstable();
    c.dedup();
    let mut out = Vec::new();
    let mut prev = 0;
    for x in c.into_iter().chain(std::iter::once(stream.len())) {
        out.push(&stream[prev..x]);
        prev = x;
    }
    out.retain(|f| !f.is_empty());
    out
}

/// Result of the body phase.
struct BodyOutcome {
    status: BodyEnd,
    /// Body octets consumed by the decoder.
    consumed: usize,
}

enum BodyEnd {
    Done(Vec<(Vec<u8>, Vec<u8>)>),
    Reject,
    Waiting,
}

/// Drive a fresh decoder over `buf` (octets already received after the head) and the
/// fragments still to come. Records pieces, steps, violations and the canonical spelling.
fn body_phase<'a>(
    framing: FramingExec,
    limits: &ModelBodyLimits,
    mut buf: Vec<u8>,
    rest: &mut impl Iterator<Item = &'a [u8]>,
    trace: &mut Trace,
) -> BodyOutcome {
    let bl = core_body_limits(limits);
    assert!(bl.max_trailer_len >= 2, "body_limits_wf");
    assert!(framing != FramingExec::Invalid, "caller obligation: never Decoder::new(Invalid)");
    let mut dec = Decoder::new(framing, &bl);
    let mut consumed = 0usize;
    let mut total: u64 = 0;
    loop {
        trace.steps += 1;
        let r = dec.decode(&buf);
        let step = trace.steps;
        if r.consumed > buf.len() || r.data.start > r.data.end || r.data.end > r.consumed {
            trace.violations.push(format!(
                "step {}: result not well-formed: consumed {} of {} octets, data {:?}",
                step,
                r.consumed,
                buf.len(),
                r.data
            ));
            return BodyOutcome { status: BodyEnd::Reject, consumed };
        }
        let data = copy(&buf, &r.data);
        total += data.len() as u64;
        if total > limits.max_content_length {
            trace.violations.push(format!(
                "R6 step {}: {} content octets handed out, max_content_length {}",
                step, total, limits.max_content_length
            ));
        }
        if !data.is_empty() {
            trace.pieces.push(data);
        }
        match r.status {
            StepStatus::Done { trailers } => {
                if trailers.len() > limits.max_trailer_fields {
                    trace.violations.push(format!("step {}: {} trailers > max_trailer_fields", step, trailers.len()));
                }
                let t = copy_fields(&buf, &trailers);
                if framing == FramingExec::Chunked {
                    let mut out = Vec::new();
                    for p in &trace.pieces {
                        ChunkSerializer::serialize_chunk_exec(p, &mut out);
                    }
                    ChunkSerializer::serialize_last_chunk_exec(&trailers, &buf, &mut out);
                    trace.canonical_body = Some(out);
                } else if !t.is_empty() {
                    trace.violations.push(format!("step {}: trailers on a non-chunked body", step));
                }
                return BodyOutcome { status: BodyEnd::Done(t), consumed: consumed + r.consumed };
            }
            StepStatus::Reject => {
                if r.consumed != 0 || r.data.start != r.data.end {
                    trace.violations.push(format!("step {}: Reject consumed {} / handed out data", step, r.consumed));
                }
                return BodyOutcome { status: BodyEnd::Reject, consumed };
            }
            StepStatus::NeedMore => {
                if r.consumed == 0 {
                    // R6: waiting without consuming is only allowed below max_trailer_len.
                    if buf.len() >= limits.max_trailer_len {
                        trace.violations.push(format!(
                            "R6 step {}: NeedMore consuming 0 of {} octets (max_trailer_len {})",
                            step,
                            buf.len(),
                            limits.max_trailer_len
                        ));
                        return BodyOutcome { status: BodyEnd::Waiting, consumed };
                    }
                    match rest.next() {
                        Some(f) => buf.extend_from_slice(f),
                        None => return BodyOutcome { status: BodyEnd::Waiting, consumed },
                    }
                } else {
                    buf.drain(..r.consumed);
                    consumed += r.consumed;
                }
            }
        }
    }
}

/// Drive the whole pipeline (head, framing, body) over `stream` delivered as the given
/// fragments. Exactly one request is decoded; octets after it are never presented to the
/// decoder beyond what the fragments happened to carry along.
pub fn drive_fragments(frags: &[&[u8]], hl: &ModelLimits, bl: &ModelBodyLimits) -> Trace {
    let mut trace = Trace { verdict: RequestVerdict::Reject(Stage::Head), pieces: Vec::new(), canonical_body: None, steps: 0, violations: Vec::new() };
    let limits = core_limits(hl);
    let mut it = frags.iter().copied();
    let mut buf: Vec<u8> = Vec::new();
    // Head: re-parse the whole buffer whenever more octets arrive (the parser is stateless).
    let (head, head_len, framing) = loop {
        match parse_request_head(&buf, &limits) {
            ParseResult::Complete { head, consumed } => {
                let f = RequestFraming::request_framing_exec(&head, &buf, &core_body_limits(bl));
                let v = Verdict::Accept {
                    method: copy(&buf, &head.method),
                    target: copy(&buf, &head.target),
                    headers: copy_fields(&buf, &head.fields),
                };
                break (v, consumed, f);
            }
            ParseResult::Reject => {
                trace.verdict = RequestVerdict::Reject(Stage::Head);
                return trace;
            }
            ParseResult::Incomplete => match it.next() {
                Some(f) => buf.extend_from_slice(f),
                None => {
                    trace.verdict = RequestVerdict::Incomplete { stage: Stage::Head, consumed: 0 };
                    return trace;
                }
            },
        }
    };
    let mframing = match framing {
        FramingExec::Invalid => {
            trace.verdict = RequestVerdict::Reject(Stage::Framing);
            return trace;
        }
        FramingExec::NoBody => ModelFraming::NoBody,
        FramingExec::ContentLength(n) => ModelFraming::Length(n),
        FramingExec::Chunked => ModelFraming::Chunked,
    };
    let after = buf.split_off(head_len);
    let out = body_phase(framing, bl, after, &mut it, &mut trace);
    trace.verdict = match out.status {
        BodyEnd::Done(trailers) => RequestVerdict::Accept {
            head,
            head_len,
            framing: mframing,
            body: trace.pieces.concat(),
            trailers,
            consumed: head_len + out.consumed,
        },
        BodyEnd::Reject => RequestVerdict::Reject(Stage::Body),
        BodyEnd::Waiting => RequestVerdict::Incomplete { stage: Stage::Body, consumed: head_len + out.consumed },
    };
    trace
}

/// One-shot: the whole stream is available at once.
pub fn drive(stream: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits) -> Trace {
    drive_fragments(&[stream], hl, bl)
}

/// The stream cut at `cuts` (fragment boundaries).
pub fn drive_split(stream: &[u8], cuts: &[usize], hl: &ModelLimits, bl: &ModelBodyLimits) -> Trace {
    drive_fragments(&fragments(stream, cuts), hl, bl)
}

/// The task's entry point: `ironhttp_request(stream)` with the test limits.
pub fn ironhttp_request(stream: &[u8]) -> RequestVerdict {
    drive(stream, &crate::ironhttp::TEST_LIMITS, &TEST_BODY_LIMITS).verdict
}

/// Decode a chunked body on its own (used for R4): returns the trace of a fresh decoder that
/// is given all of `body` at once.
pub fn decode_chunked(body: &[u8], bl: &ModelBodyLimits) -> (Option<(Vec<u8>, Vec<(Vec<u8>, Vec<u8>)>, usize)>, Trace) {
    let mut trace = Trace { verdict: RequestVerdict::Reject(Stage::Body), pieces: Vec::new(), canonical_body: None, steps: 0, violations: Vec::new() };
    let out = body_phase(FramingExec::Chunked, bl, body.to_vec(), &mut std::iter::empty(), &mut trace);
    let r = match out.status {
        BodyEnd::Done(t) => Some((trace.pieces.concat(), t, out.consumed)),
        _ => None,
    };
    (r, trace)
}

/// How ironhttp splits a connection's octets into requests: decode requests back to back
/// until one is not accepted or nothing is left (at most `max` requests). The last entry is
/// the first non-accepted one, if any.
pub fn pipeline(stream: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits, max: usize) -> Vec<RequestVerdict> {
    let mut out = Vec::new();
    let mut at = 0;
    while out.len() < max && at < stream.len() {
        let v = drive(&stream[at..], hl, bl).verdict;
        let next = match &v {
            RequestVerdict::Accept { consumed, .. } => Some(at + consumed),
            _ => None,
        };
        out.push(v);
        match next {
            Some(n) => at = n,
            None => break,
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ironhttp::TEST_LIMITS;

    fn req(s: &[u8]) -> RequestVerdict {
        ironhttp_request(s)
    }

    #[test]
    fn basics() {
        let get = b"GET / HTTP/1.1\r\nHost: x\r\n\r\n";
        assert_eq!(req(get).describe(), "accept(consumed=27, body_len=0)");
        let post = b"POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhelloGET";
        assert_eq!(req(post).describe(), "accept(consumed=43, body_len=5)");
        let ch = b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX: y\r\n\r\nNEXT";
        assert_eq!(req(ch).describe(), "accept(consumed=68, body_len=5, trailers=1)");
        assert_eq!(req(b"POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhell").describe(), "incomplete");
        assert_eq!(req(b"POST / HTTP/1.1\r\nContent-Length: 05\r\n\r\nhello").describe(), "reject-framing");
        assert_eq!(req(b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;x\r\nhello\r\n0\r\n\r\n").describe(), "reject-body");
        assert_eq!(req(b"GET / HTTP/1.0\r\n\r\n").describe(), "reject-head");
    }

    #[test]
    fn byte_by_byte_equals_one_shot() {
        let ch = b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n1\r\n!\r\n0\r\nX: y\r\n\r\nNEXT";
        let one = drive(ch, &TEST_LIMITS, &TEST_BODY_LIMITS);
        let cuts: Vec<usize> = (1..ch.len()).collect();
        let bytes = drive_split(ch, &cuts, &TEST_LIMITS, &TEST_BODY_LIMITS);
        assert_eq!(one.verdict, bytes.verdict);
        assert!(one.violations.is_empty() && bytes.violations.is_empty());
        assert_eq!(one.canonical_body.as_deref(), Some(&b"5\r\nhello\r\n1\r\n!\r\n0\r\nX: y\r\n\r\n"[..]));
    }

    #[test]
    fn pipelined() {
        let s = b"POST / HTTP/1.1\r\nContent-Length: 3\r\n\r\nabcGET /2 HTTP/1.1\r\n\r\nXX";
        let p = pipeline(s, &TEST_LIMITS, &TEST_BODY_LIMITS, 8);
        assert_eq!(p.len(), 3);
        assert!(p[0].is_accept() && p[1].is_accept());
        assert_eq!(p[2].kind(), "INC");
    }
}
