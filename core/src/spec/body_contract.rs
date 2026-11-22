//! What the exec code of M2 must guarantee: the framing function and the streaming body
//! decoder. The exec result types and their spec-level meaning (`view`) are declared here
//! so that the link between exec results and the spec is part of the frozen spec. There
//! are no exec function bodies in this file.
//!
//! The decoder is sans-IO and incremental. The caller owns the buffer and hands the
//! decoder the octets it has (`input`); the decoder says how many of them it consumed,
//! which stretch of `input` is content, and whether the body is finished. Octets not
//! consumed must be presented again, followed by any newer octets, in the next call.

use vstd::prelude::*;
// The imports below are used only by ghost code, which a plain (non-Verus) build erases.
#[allow(unused_imports)]
use super::message::*;
#[allow(unused_imports)]
use super::body_limits::*;
#[allow(unused_imports)]
use super::framing::*;
#[allow(unused_imports)]
use super::request::*;
#[allow(unused_imports)]
use super::chunked::*;
#[allow(unused_imports)]
use crate::parse::types::*;

verus! {

// ------------------------------------------------------------------ framing, exec side

/// Exec form of `Framing`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramingExec {
    NoBody,
    ContentLength(u64),
    Chunked,
    Invalid,
}

impl FramingExec {
    pub open spec fn view(&self) -> Framing {
        match *self {
            FramingExec::NoBody => Framing::NoBody,
            FramingExec::ContentLength(n) => Framing::ContentLength(n as nat),
            FramingExec::Chunked => Framing::Chunked,
            FramingExec::Invalid => Framing::Invalid,
        }
    }
}

/// The exec framing function: given a parsed head (spans into `buf`), it returns exactly
/// the spec's `request_framing` of that head.
pub trait FramingDecision {
    fn request_framing_exec(head: &HeadSpans, buf: &[u8], limits: &BodyLimits) -> (f: FramingExec)
        requires
            head.wf(buf@.len()),
        ensures
            f.view() == request_framing(head.view(buf@), *limits),
    ;
}

// ------------------------------------------------------------------ decoder, ghost history

/// Ghost history of one body decoder: `consumed` is every body octet it has consumed so
/// far, `data` is all the content it has handed out so far.
pub ghost struct BodyProgress {
    pub consumed: Seq<u8>,
    pub data: Seq<u8>,
}

/// Spec-level status of one decoder step.
pub ghost enum StepStatusView {
    /// The body is not finished: call again (with the unconsumed octets, plus more).
    NeedMore,
    /// The body ended exactly at the last consumed octet.
    Done { trailers: Seq<Field> },
    /// What was received is not a body and cannot become one.
    Reject,
}

/// Spec-level result of one decoder step on some input.
pub ghost struct StepOutcome {
    /// How many octets of the input were consumed (always a prefix of the input).
    pub consumed: nat,
    /// The content handed out by this step.
    pub data: Seq<u8>,
    pub status: StepStatusView,
}

/// The history after a step: the consumed prefix of `input` and the step's data are appended.
pub open spec fn advance(p: BodyProgress, input: Seq<u8>, out: StepOutcome) -> BodyProgress {
    BodyProgress { consumed: p.consumed + input.subrange(0, out.consumed as int), data: p.data + out.data }
}

/// Some prefix of `s` is a complete, accepted body (for some content and trailers).
pub open spec fn has_complete_body_prefix(framing: Framing, limits: BodyLimits, s: Seq<u8>) -> bool {
    exists|n: int, body: Seq<u8>, trailers: Seq<Field>|
        0 <= n <= s.len() && #[trigger] wire_body(framing, limits, s.subrange(0, n), body, trailers)
}

/// The content handed out so far is right whatever comes next: every complete body that
/// starts with the consumed octets has content that starts with the data handed out.
pub open spec fn data_is_committed(framing: Framing, limits: BodyLimits, p: BodyProgress) -> bool {
    forall|ext: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>|
        #[trigger] wire_body(framing, limits, p.consumed + ext, body, trailers) ==> p.data.is_prefix_of(body)
}

/// The consumed octets can still become a complete body: some continuation of them has a
/// prefix that is a complete, accepted body.
pub open spec fn can_still_complete(framing: Framing, limits: BodyLimits, consumed: Seq<u8>) -> bool {
    exists|ext: Seq<u8>| #[trigger] has_complete_body_prefix(framing, limits, consumed + ext)
}

/// The contract of one decoder step. `pre` is the history before the step, `input` the
/// octets offered, `out` the spec-level result.
///
/// - Done:     everything consumed so far (including by this step) is exactly one complete
///             body; the data handed out so far is exactly its content; `trailers` are its
///             trailer fields. Not one octet beyond the end of the body is consumed.
/// - NeedMore: the decoder has not run past the end of the body (no prefix of the consumed
///             octets is a complete body); the consumed octets can still become a complete
///             body (so the decoder may not consume an octet that makes this impossible:
///             it must answer Reject instead); and the data handed out so far is committed.
///             Together: the data handed out is the start of the content of a real,
///             accepted body, and in particular never exceeds `max_content_length`.
///             If the step consumed nothing, then the decoder is really waiting: even
///             together with the whole input there is no complete body yet, and the input
///             is shorter than `max_trailer_len` (so a caller whose buffer holds at least
///             `max_trailer_len` octets can always supply more).
/// - Reject:   however the octets seen so far (consumed ones and the whole input) are
///             extended, no prefix will ever be a complete body. Nothing is consumed and
///             no data is handed out by a rejecting step.
///             Octets that were offered but not consumed may already be hopeless without
///             the decoder having to say so at once (bounded waiting, D-040).
pub open spec fn decode_step_contract(
    framing: Framing,
    limits: BodyLimits,
    pre: BodyProgress,
    input: Seq<u8>,
    out: StepOutcome,
) -> bool {
    let post = advance(pre, input, out);
    &&& out.consumed <= input.len()
    &&& match out.status {
        StepStatusView::Done { trailers } => wire_body(framing, limits, post.consumed, post.data, trailers),
        StepStatusView::NeedMore => {
            &&& !has_complete_body_prefix(framing, limits, post.consumed)
            &&& can_still_complete(framing, limits, post.consumed)
            &&& data_is_committed(framing, limits, post)
            &&& out.consumed == 0 ==> !has_complete_body_prefix(framing, limits, pre.consumed + input)
                && input.len() < limits.max_trailer_len
        },
        StepStatusView::Reject => {
            &&& out.consumed == 0 && out.data.len() == 0
            &&& forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(framing, limits, pre.consumed + input + ext)
        },
    }
}

// ------------------------------------------------------------------ decoder, exec side

/// Status of one decoder step. Trailer spans point into the input of that step.
#[derive(Debug)]
pub enum StepStatus {
    NeedMore,
    Done { trailers: Vec<FieldSpans> },
    Reject,
}

/// Result of one decoder step on `input`.
#[derive(Debug)]
pub struct StepResult {
    /// Number of octets of `input` consumed.
    pub consumed: usize,
    /// The content handed out by this step: a stretch of `input` (zero-copy).
    pub data: Span,
    pub status: StepStatus,
}

impl StepResult {
    /// The spec-level outcome this result denotes for the input contents `input`.
    pub open spec fn view(&self, input: Seq<u8>) -> StepOutcome {
        StepOutcome {
            consumed: self.consumed as nat,
            data: self.data.view(input),
            status: match self.status {
                StepStatus::NeedMore => StepStatusView::NeedMore,
                StepStatus::Done { trailers } => StepStatusView::Done { trailers: fields_view(trailers@, input) },
                StepStatus::Reject => StepStatusView::Reject,
            },
        }
    }

    /// Well-formedness for an input of `len` octets: the data span and every trailer span
    /// lie inside the consumed prefix, and the number of trailer fields (the only
    /// allocation) respects the limit.
    pub open spec fn wf(&self, len: nat, limits: BodyLimits) -> bool {
        &&& self.consumed <= len
        &&& self.data.wf(self.consumed as nat)
        &&& match self.status {
            StepStatus::Done { trailers } => {
                &&& trailers@.len() <= limits.max_trailer_fields
                &&& forall|i: int| 0 <= i < trailers@.len() ==> (#[trigger] trailers@[i]).wf(self.consumed as nat)
            },
            _ => true,
        }
    }
}

/// What one exec step must satisfy, in one predicate: the result is well-formed for the
/// input, and its spec-level meaning satisfies `decode_step_contract`.
pub open spec fn decode_step_ok(framing: Framing, limits: BodyLimits, pre: BodyProgress, input: Seq<u8>, r: StepResult) -> bool {
    r.wf(input.len(), limits) && decode_step_contract(framing, limits, pre, input, r.view(input))
}

/// The history of a fresh decoder: nothing consumed, nothing handed out.
pub open spec fn progress_start() -> BodyProgress {
    BodyProgress { consumed: Seq::empty(), data: Seq::empty() }
}

/// The exec body decoder. The implementer provides one type implementing this trait; the
/// state layout and `inv()` are the implementer's, the contract is frozen here.
///
/// Obligations of the caller (the M3/M4 connection state machine must discharge them):
/// - D-037: a decoder is not used after Done or Reject (`finished`); unconsumed octets are
///   presented again in front of newer ones; the end of the stream while the last answer
///   was NeedMore is an incomplete message (RFC 9112 §8), never a complete one.
/// - D-041: after `Framing::Invalid` for a head, or after a decoder Reject, no further
///   octet of that connection is interpreted as a request or as a body, and the connection
///   is closed. RFC 9112 §6.1: "the server MUST close the connection after responding to
///   such a request"; §6.3 rules 4 and 5: "the server MUST respond with the 400 (Bad
///   Request) status code and then close the connection".
/// - The `framing` given to `new` is `request_framing` of the head that precedes the body.
pub trait BodyDecoder: Sized {
    spec fn inv(&self) -> bool;

    spec fn framing(&self) -> Framing;

    spec fn limits(&self) -> BodyLimits;

    /// Ghost history: every body octet consumed and every payload octet handed out so far.
    spec fn progress(&self) -> BodyProgress;

    spec fn finished(&self) -> bool;

    fn new(framing: FramingExec, limits: &BodyLimits) -> (d: Self)
        requires
            !(framing.view() is Invalid),
            body_limits_wf(*limits),
        ensures
            d.inv(),
            d.framing() == framing.view(),
            d.limits() == *limits,
            d.progress() == progress_start(),
            !d.finished(),
    ;

    fn decode(&mut self, input: &[u8]) -> (r: StepResult)
        requires
            old(self).inv(),
            !old(self).finished(),
        ensures
            final(self).inv(),
            final(self).framing() == old(self).framing(),
            final(self).limits() == old(self).limits(),
            decode_step_ok(old(self).framing(), old(self).limits(), old(self).progress(), input@, r),
            final(self).progress() == advance(old(self).progress(), input@, r.view(input@)),
            final(self).finished() == !(r.status is NeedMore),
    ;
}

// ------------------------------------------------------------------ body serializer, exec side

/// The exec chunk serializer (used when the proxy re-emits a chunked body). Each function
/// appends exactly the spec spelling to `out`. `serialize_last_chunk_exec` requires
/// well-formed trailer fields: on anything else the spec spelling could contain CR LF and
/// end the body early (D-042).
pub trait BodySerializer {
    /// Appends `serialize_chunk(data)`: nothing for empty data, else
    /// chunk-size CRLF chunk-data CRLF.
    fn serialize_chunk_exec(data: &[u8], out: &mut Vec<u8>)
        ensures
            final(out)@ == old(out)@ + serialize_chunk(data@),
    ;

    /// Appends `serialize_last_chunk` of the trailer fields that `trailers` denote in `buf`:
    /// "0" CRLF *( field-name ":" SP field-value CRLF ) CRLF.
    fn serialize_last_chunk_exec(trailers: &Vec<FieldSpans>, buf: &[u8], out: &mut Vec<u8>)
        requires
            forall|i: int|
                0 <= i < trailers@.len() ==> (#[trigger] trailers@[i]).wf(buf@.len()) && valid_field(
                    trailers@[i].view(buf@),
                ),
        ensures
            final(out)@ == old(out)@ + serialize_last_chunk(fields_view(trailers@, buf@)),
    ;
}

} // verus!
