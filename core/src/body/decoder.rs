//! The exec streaming body decoder (M2): sans-IO, incremental, zero-copy, O(1) state.
//! `Decoder` implements the frozen trait `spec::body_contract::BodyDecoder`.
//! State machine and invariant in plain words: docs/M2_PROOF_NOTES.md.

use vstd::prelude::*;
#[allow(unused_imports)]
use crate::spec::chars::*;
#[allow(unused_imports)]
use crate::spec::message::*;
#[allow(unused_imports)]
use crate::spec::grammar::*;
#[allow(unused_imports)]
use crate::spec::body_limits::*;
#[allow(unused_imports)]
use crate::spec::framing::*;
#[allow(unused_imports)]
use crate::spec::chunked::*;
#[allow(unused_imports)]
use crate::spec::request::*;
use crate::spec::body_contract::*;
#[allow(unused_imports)]
use crate::proofs::head::*;
#[allow(unused_imports)]
use crate::proofs::chunked::*;
use crate::proofs::decoder::*;
use crate::parse::types::*;
use crate::parse::line::parse_field_line;
use crate::parse::head::find_cr;

verus! {

/// Which of the three framings the decoder was created for.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    NoBody,
    Length,
    Chunked,
}

/// The body decoder. Constant-size state: a few words plus ghost (erased) history.
pub struct Decoder {
    kind: Kind,
    /// Chunked only: where in the chunk grammar the decoder stands.
    phase: Phase,
    /// Length: octets of the body still to come.
    /// Chunked, phase Size / SizeCr: value of the size digits so far.
    /// Chunked, phase Data: octets of the current chunk still to come.
    acc: u64,
    /// Chunked: content octets handed out so far.
    total: u64,
    /// Done or Reject was answered.
    done: bool,
    max_content_length: u64,
    max_trailer_len: usize,
    max_trailer_fields: usize,
    framing: Ghost<Framing>,
    progress: Ghost<BodyProgress>,
    /// Chunked: the grammar position that corresponds to `progress`.
    pos: Ghost<ChunkPos>,
}

/// Value of a hex digit octet, or None if it is not a HEXDIG.
pub fn hex_val(b: u8) -> (r: Option<u8>)
    ensures
        r is Some <==> is_hexdig(b),
        r is Some ==> r->Some_0 == hexdig_value(b),
{
    if 0x30 <= b && b <= 0x39 {
        Some(b - 0x30)
    } else if 0x41 <= b && b <= 0x46 {
        Some(b - 0x41 + 10)
    } else if 0x61 <= b && b <= 0x66 {
        Some(b - 0x61 + 10)
    } else {
        None
    }
}

/// A Content-Length body of which fewer than `n` octets were consumed, all handed out.
proof fn lemma_length_need_more(n: nat, limits: BodyLimits, consumed: Seq<u8>)
    requires
        consumed.len() < n,
    ensures
        !has_complete_body_prefix(Framing::ContentLength(n), limits, consumed),
        data_is_committed(Framing::ContentLength(n), limits, BodyProgress { consumed: consumed, data: consumed }),
        can_still_complete(Framing::ContentLength(n), limits, consumed),
{
    let framing = Framing::ContentLength(n);
    let ext = Seq::new((n - consumed.len()) as nat, |i: int| 0u8);
    let w = consumed + ext;
    assert(w.subrange(0, w.len() as int) =~= w);
    assert(wire_body(framing, limits, w.subrange(0, w.len() as int), w, Seq::<Field>::empty()));
    assert(has_complete_body_prefix(framing, limits, consumed + ext));
    if has_complete_body_prefix(framing, limits, consumed) {
        let (m, body, trailers) = choose|m: int, body: Seq<u8>, trailers: Seq<Field>|
            0 <= m <= consumed.len() && #[trigger] wire_body(framing, limits, consumed.subrange(0, m), body, trailers);
        assert(false);
    }
    assert forall|ext: Seq<u8>, body: Seq<u8>, trailers: Seq<Field>| #[trigger]
        wire_body(framing, limits, consumed + ext, body, trailers) implies consumed.is_prefix_of(body) by {
        assert(consumed =~= (consumed + ext).subrange(0, consumed.len() as int));
    }
}

/// A bad octet at offset `i` of the input justifies Reject.
proof fn lemma_reject_at(c: ChunkPos, limits: BodyLimits, pre_consumed: Seq<u8>, input: Seq<u8>, i: int)
    requires
        pos_wf(c, limits),
        0 <= i < input.len(),
        pos_consumed(c) == pre_consumed + input.subrange(0, i),
        !pos_next_ok(c, limits, input[i]),
    ensures
        forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(Framing::Chunked, limits, pre_consumed + input + ext),
{
    assert forall|ext: Seq<u8>| !#[trigger] has_complete_body_prefix(
        Framing::Chunked,
        limits,
        pre_consumed + input + ext,
    ) by {
        let z = input.subrange(i + 1, input.len() as int) + ext;
        lemma_pos_bad_byte(c, limits, input[i], z);
        assert(pos_consumed(c).push(input[i]) + z =~= pre_consumed + input + ext);
    }
}

/// The answer "Reject": nothing consumed, no data.
fn reject_result() -> (r: StepResult)
    ensures
        r.consumed == 0,
        r.data == (Span { start: 0, end: 0 }),
        r.status is Reject,
{
    StepResult { consumed: 0, data: Span { start: 0, end: 0 }, status: StepStatus::Reject }
}

impl Decoder {
    /// The limits the decoder was created with.
    pub closed spec fn lim(&self) -> BodyLimits {
        BodyLimits {
            max_content_length: self.max_content_length,
            max_trailer_len: self.max_trailer_len,
            max_trailer_fields: self.max_trailer_fields,
        }
    }

    /// Chunked: the exec state matches the grammar position `pos`.
    pub closed spec fn chunk_inv(&self) -> bool {
        let c = self.pos@;
        &&& self.kind is Chunked
        &&& self.framing@ == Framing::Chunked
        &&& body_limits_wf(self.lim())
        &&& pos_wf(c, self.lim())
        &&& c.phase == self.phase
        &&& self.total == pos_data(c).len()
        &&& (self.phase is Size || self.phase is SizeCr) ==> self.acc == pos_need(c)
        &&& self.phase is Data ==> self.acc + c.part.len() == pos_need(c)
    }

    /// The invariant (see `BodyDecoder::inv`).
    pub closed spec fn inv_impl(&self) -> bool {
        &&& body_limits_wf(self.lim())
        &&& !self.done ==> match self.kind {
            Kind::NoBody => self.framing@ == Framing::NoBody && self.progress@ == progress_start(),
            Kind::Length => {
                &&& self.framing@ is ContentLength
                &&& self.progress@.consumed == self.progress@.data
                &&& self.progress@.consumed.len() + self.acc == self.framing@->ContentLength_0
            },
            Kind::Chunked => {
                &&& self.chunk_inv()
                &&& self.progress@.consumed == pos_consumed(self.pos@)
                &&& self.progress@.data == pos_data(self.pos@)
            },
        }
    }

    /// Everything `BodyDecoder::decode` promises, as one predicate over the state before
    /// and after.
    pub closed spec fn step_post(&self, post: &Decoder, input: Seq<u8>, r: StepResult) -> bool {
        &&& post.inv_impl()
        &&& post.framing@ == self.framing@
        &&& post.lim() == self.lim()
        &&& decode_step_ok(self.framing@, self.lim(), self.progress@, input, r)
        &&& post.progress@ == advance(self.progress@, input, r.view(input))
        &&& post.done == !(r.status is NeedMore)
    }

    /// No body: Done at once, nothing consumed.
    fn decode_no_body(&mut self, input: &[u8]) -> (r: StepResult)
        requires
            old(self).inv_impl(),
            !old(self).done,
            old(self).kind is NoBody,
        ensures
            old(self).step_post(final(self), input@, r),
    {
        let r = StepResult {
            consumed: 0,
            data: Span { start: 0, end: 0 },
            status: StepStatus::Done { trailers: Vec::new() },
        };
        let ghost pre = self.progress@;
        let ghost out = r.view(input@);
        proof {
            assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(advance(pre, input@, out).consumed =~= Seq::<u8>::empty());
            assert(advance(pre, input@, out).data =~= Seq::<u8>::empty());
        }
        self.progress = Ghost(advance(pre, input@, out));
        self.done = true;
        r
    }

    /// Content-Length: hands out up to `acc` octets of the input.
    fn decode_length(&mut self, input: &[u8]) -> (r: StepResult)
        requires
            old(self).inv_impl(),
            !old(self).done,
            old(self).kind is Length,
        ensures
            old(self).step_post(final(self), input@, r),
    {
        let ghost pre = self.progress@;
        let ghost n = self.framing@->ContentLength_0;
        let ghost limits = self.lim();
        let avail = input.len();
        let take: usize = if self.acc >= avail as u64 {
            avail
        } else {
            self.acc as usize
        };
        self.acc = self.acc - take as u64;
        let ghost run = input@.subrange(0, take as int);
        let ghost post = BodyProgress { consumed: pre.consumed + run, data: pre.data + run };
        if self.acc == 0 {
            let r = StepResult {
                consumed: take,
                data: Span { start: 0, end: take },
                status: StepStatus::Done { trailers: Vec::new() },
            };
            proof {
                assert(advance(pre, input@, r.view(input@)) == post);
            }
            self.progress = Ghost(post);
            self.done = true;
            r
        } else {
            let r = StepResult { consumed: take, data: Span { start: 0, end: take }, status: StepStatus::NeedMore };
            proof {
                assert(advance(pre, input@, r.view(input@)) == post);
                lemma_length_need_more(n, limits, post.consumed);
                if take == 0 {
                    assert(input@.len() == 0);
                    assert(pre.consumed + input@ =~= pre.consumed);
                    assert(post.consumed =~= pre.consumed);
                }
            }
            self.progress = Ghost(post);
            r
        }
    }

    /// Chunked: consumes one octet of chunk framing (a size digit, or one of the fixed
    /// octets CR, LF, "0"). Returns false, changing nothing, if no chunked body can have
    /// this octet here.
    fn step_byte(&mut self, y: u8) -> (ok: bool)
        requires
            old(self).chunk_inv(),
            !(old(self).phase is Trailer),
            old(self).phase is Data ==> old(self).acc == 0,
        ensures
            final(self).lim() == old(self).lim(),
            final(self).framing@ == old(self).framing@,
            final(self).progress@ == old(self).progress@,
            final(self).done == old(self).done,
            final(self).kind == old(self).kind,
            ok ==> {
                &&& final(self).chunk_inv()
                &&& pos_consumed(final(self).pos@) == pos_consumed(old(self).pos@).push(y)
                &&& pos_data(final(self).pos@) == pos_data(old(self).pos@)
            },
            !ok ==> final(self).pos@ == old(self).pos@ && !pos_next_ok(old(self).pos@, old(self).lim(), y),
    {
        let ghost c = self.pos@;
        let ghost limits = self.lim();
        match self.phase {
            Phase::Start => {
                if y == 0x30 {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::Zero;
                    true
                } else {
                    match hex_val(y) {
                        Some(v) => {
                            if v as u64 > self.max_content_length - self.total {
                                false
                            } else {
                                proof {
                                    lemma_pos_step_digit(c, limits, y);
                                }
                                self.pos = Ghost(pos_after_digit(c, y));
                                self.acc = v as u64;
                                self.phase = Phase::Size;
                                true
                            }
                        },
                        None => false,
                    }
                }
            },
            Phase::Size => {
                if y == 0x0D {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::SizeCr;
                    true
                } else {
                    match hex_val(y) {
                        Some(v) => {
                            // The new value 16 * acc + v must stay within the content limit;
                            // compared before multiplying, so nothing can overflow.
                            let room = self.max_content_length - self.total;
                            if self.acc > room / 16 {
                                false
                            } else {
                                let a16 = self.acc * 16;
                                if v as u64 > room - a16 {
                                    false
                                } else {
                                    proof {
                                        lemma_pos_step_digit(c, limits, y);
                                    }
                                    self.pos = Ghost(pos_after_digit(c, y));
                                    self.acc = a16 + v as u64;
                                    true
                                }
                            }
                        },
                        None => false,
                    }
                }
            },
            Phase::SizeCr => {
                if y == 0x0A {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::Data;
                    true
                } else {
                    false
                }
            },
            Phase::Data => {
                if y == 0x0D {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::DataLf;
                    true
                } else {
                    false
                }
            },
            Phase::DataLf => {
                if y == 0x0A {
                    proof {
                        lemma_pos_step_chunk_end(c, limits);
                    }
                    self.pos = Ghost(pos_after_chunk(c));
                    self.phase = Phase::Start;
                    true
                } else {
                    false
                }
            },
            Phase::Zero => {
                if y == 0x0D {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::ZeroCr;
                    true
                } else {
                    false
                }
            },
            Phase::ZeroCr => {
                if y == 0x0A {
                    proof {
                        lemma_pos_step_fixed(c, limits, y);
                    }
                    self.pos = Ghost(pos_after_fixed(c));
                    self.phase = Phase::Trailer;
                    true
                } else {
                    false
                }
            },
            // Excluded by the precondition.
            Phase::Trailer => false,
        }
    }

    /// Chunked, inside chunk-data with `acc > 0` octets of the chunk to come and at least
    /// one octet of input left at offset `i`: takes as much chunk-data as the input holds.
    /// Returns the number of octets taken.
    fn take_data(&mut self, input: &[u8], i: usize) -> (take: usize)
        requires
            old(self).chunk_inv(),
            old(self).phase is Data,
            old(self).acc > 0,
            i < input@.len(),
        ensures
            1 <= take <= input@.len() - i,
            final(self).lim() == old(self).lim(),
            final(self).framing@ == old(self).framing@,
            final(self).progress@ == old(self).progress@,
            final(self).done == old(self).done,
            final(self).kind == old(self).kind,
            final(self).chunk_inv(),
            pos_consumed(final(self).pos@) == pos_consumed(old(self).pos@) + input@.subrange(i as int, i + take),
            pos_data(final(self).pos@) == pos_data(old(self).pos@) + input@.subrange(i as int, i + take),
    {
        let ghost c = self.pos@;
        let avail = input.len() - i;
        let take: usize = if self.acc >= avail as u64 {
            avail
        } else {
            self.acc as usize
        };
        let ghost run = input@.subrange(i as int, i + take);
        proof {
            lemma_pos_step_data(c, self.lim(), run);
        }
        self.pos = Ghost(pos_after_data(c, run));
        self.acc = self.acc - take as u64;
        self.total = self.total + take as u64;
        take
    }

    /// Chunked, not yet at the trailer section: consumes chunk framing octet by octet,
    /// and returns as soon as it has handed out one stretch of chunk-data or has consumed
    /// the last-chunk line.
    fn decode_chunks(&mut self, input: &[u8]) -> (r: StepResult)
        requires
            old(self).inv_impl(),
            !old(self).done,
            old(self).kind is Chunked,
            !(old(self).phase is Trailer),
        ensures
            old(self).step_post(final(self), input@, r),
    {
        let ghost pre = self.progress@;
        let ghost limits = self.lim();
        let len = input.len();
        let mut i: usize = 0;
        proof {
            assert(pre.consumed + input@.subrange(0, 0) =~= pre.consumed);
        }
        while i < len
            invariant
                len == input@.len(),
                i <= len,
                old(self).framing@ == Framing::Chunked,
                old(self).lim() == limits,
                old(self).progress@ == pre,
                self.chunk_inv(),
                !self.done,
                self.lim() == limits,
                self.framing@ == Framing::Chunked,
                self.progress@ == pre,
                !(self.phase is Trailer),
                pos_consumed(self.pos@) == pre.consumed + input@.subrange(0, i as int),
                pos_data(self.pos@) == pre.data,
            decreases len - i,
        {
            let ghost c = self.pos@;
            let hand_out = match self.phase {
                Phase::Data => self.acc > 0,
                _ => false,
            };
            if hand_out {
                // Hand out as much of the chunk-data as the input holds.
                let take = self.take_data(input, i);
                let r = StepResult {
                    consumed: i + take,
                    data: Span { start: i, end: i + take },
                    status: StepStatus::NeedMore,
                };
                let ghost c2 = self.pos@;
                let ghost post = BodyProgress { consumed: pos_consumed(c2), data: pos_data(c2) };
                proof {
                    assert(pre.consumed + input@.subrange(0, i + take) =~= pre.consumed + input@.subrange(0, i as int)
                        + input@.subrange(i as int, i + take));
                    assert(advance(pre, input@, r.view(input@)) == post);
                    lemma_pos_no_prefix(c2, limits);
                    lemma_pos_committed(c2, limits);
                    lemma_pos_can_complete(c2, limits);
                }
                self.progress = Ghost(post);
                return r;
            }
            let y = input[i];
            let ok = self.step_byte(y);
            if !ok {
                let r = reject_result();
                proof {
                    lemma_reject_at(c, limits, pre.consumed, input@, i as int);
                    assert(pre.consumed + input@.subrange(0, 0) =~= pre.consumed);
                    assert(pre.data + input@.subrange(0, 0) =~= pre.data);
                    assert(advance(pre, input@, r.view(input@)) == pre);
                }
                self.done = true;
                return r;
            }
            proof {
                assert(pre.consumed + input@.subrange(0, i + 1) =~= (pre.consumed + input@.subrange(0, i as int)).push(
                    y,
                ));
            }
            i += 1;
            let at_trailer = match self.phase {
                Phase::Trailer => true,
                _ => false,
            };
            if at_trailer {
                // The last-chunk line is consumed. The trailer section is read by the
                // next call, from the start of its input.
                let r = StepResult { consumed: i, data: Span { start: 0, end: 0 }, status: StepStatus::NeedMore };
                let ghost c2 = self.pos@;
                let ghost post = BodyProgress { consumed: pos_consumed(c2), data: pos_data(c2) };
                proof {
                    assert(pre.data + input@.subrange(0, 0) =~= pre.data);
                    assert(advance(pre, input@, r.view(input@)) == post);
                    lemma_pos_no_prefix(c2, limits);
                    lemma_pos_committed(c2, limits);
                    lemma_pos_can_complete(c2, limits);
                }
                self.progress = Ghost(post);
                return r;
            }
        }
        // Input exhausted in the middle of chunk framing.
        let r = StepResult { consumed: len, data: Span { start: 0, end: 0 }, status: StepStatus::NeedMore };
        let ghost c2 = self.pos@;
        let ghost post = BodyProgress { consumed: pos_consumed(c2), data: pos_data(c2) };
        proof {
            assert(pre.data + input@.subrange(0, 0) =~= pre.data);
            assert(advance(pre, input@, r.view(input@)) == post);
            lemma_pos_no_prefix(c2, limits);
            lemma_pos_committed(c2, limits);
            lemma_pos_can_complete(c2, limits);
            if len == 0 {
                assert(pre.consumed + input@ =~= post.consumed);
            }
        }
        self.progress = Ghost(post);
        r
    }

    /// Chunked, at the trailer section (the last-chunk line is consumed): `input` must
    /// hold the whole section `*( field-line CRLF ) CRLF`. Consumes it and answers Done,
    /// or consumes nothing and waits (only while the input is shorter than
    /// `max_trailer_len`), or rejects. Never looks past `max_trailer_len` octets.
    fn decode_trailer(&mut self, input: &[u8]) -> (r: StepResult)
        requires
            old(self).inv_impl(),
            !old(self).done,
            old(self).kind is Chunked,
            old(self).phase is Trailer,
        ensures
            old(self).step_post(final(self), input@, r),
    {
        let ghost pre = self.progress@;
        let ghost limits = self.lim();
        let ghost c = self.pos@;
        let lim = self.max_trailer_len;
        let len = input.len();
        let n: usize = if len < lim {
            len
        } else {
            lim
        };
        let mut fields: Vec<FieldSpans> = Vec::new();
        let mut pos: usize = 0;
        // 0: more octets needed, 1: reject, 2: done (then `end` is the length of the section)
        let mut verdict: u8 = 0;
        let mut end: usize = 0;
        let mut running = true;
        proof {
            lemma_tail_inv_init(input@);
            assert(input@.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(fields_view(fields@, input@) =~= Seq::<Field>::empty());
            assert(pre.consumed + input@.subrange(0, 0) =~= pre.consumed);
            assert(pre.data + input@.subrange(0, 0) =~= pre.data);
        }
        while running
            invariant
                len == input@.len(),
                lim == limits.max_trailer_len,
                limits == self.lim(),
                n == if len < lim { len } else { lim },
                pos <= n,
                running ==> tail_inv(input@, pos as int, fields@.len() as int),
                wire_field_lines(input@.subrange(0, pos as int), fields_view(fields@, input@)),
                fields@.len() <= limits.max_trailer_fields,
                forall|j: int| 0 <= j < fields@.len() ==> (#[trigger] fields@[j]).wf(pos as nat),
                !running ==> verdict <= 2,
                !running && verdict == 0 ==> tail_min(input@, len + 1) && len < lim,
                !running && verdict == 1 ==> no_tail(input@, limits),
                !running && verdict == 2 ==> {
                    &&& end == pos + 2
                    &&& end <= len
                    &&& end <= lim
                    &&& input@[pos as int] == CR
                    &&& input@[pos + 1] == LF
                },
            decreases n - pos + (if running { 1int } else { 0int }),
        {
            let ghost k = fields@.len() as int;
            let q = find_cr(input, pos, n);
            if q == n {
                // no CR in input[pos..n)
                proof {
                    lemma_tail_no_cr(input@, pos as int, k, n as int);
                }
                if len >= lim {
                    proof {
                        lemma_no_tail_min(input@, limits, n + 1);
                    }
                    verdict = 1;
                } else {
                    verdict = 0;
                }
                running = false;
            } else {
                proof {
                    lemma_tail_cr(input@, limits, pos as int, k, q as int);
                }
                if q + 1 >= len {
                    // the LF is not there yet
                    if len >= lim {
                        proof {
                            lemma_no_tail_min(input@, limits, q + 2);
                        }
                        verdict = 1;
                    } else {
                        verdict = 0;
                    }
                    running = false;
                } else if input[q + 1] != 0x0A {
                    verdict = 1;
                    running = false;
                } else if q + 2 > lim {
                    proof {
                        lemma_no_tail_min(input@, limits, q + 2);
                    }
                    verdict = 1;
                    running = false;
                } else if q == pos {
                    // the empty line: end of the trailer section
                    verdict = 2;
                    end = q + 2;
                    running = false;
                } else if fields.len() >= self.max_trailer_fields {
                    proof {
                        lemma_no_tail_field(input@, limits, input@.subrange(pos as int, q as int), k);
                    }
                    verdict = 1;
                    running = false;
                } else {
                    match parse_field_line(input, pos, q) {
                        None => {
                            proof {
                                lemma_no_tail_field(input@, limits, input@.subrange(pos as int, q as int), k);
                            }
                            verdict = 1;
                            running = false;
                        },
                        Some(fsp) => {
                            proof {
                                let a = input@.subrange(0, pos as int);
                                let line = input@.subrange(pos as int, q as int);
                                let fv = fields_view(fields@, input@);
                                lemma_field_lines_push(a, fv, line, fsp.view(input@));
                                assert(crlf().len() == 2 && crlf()[0] == CR && crlf()[1] == LF);
                                assert(a + line + crlf() =~= input@.subrange(0, q + 2));
                                assert(fields_view(fields@.push(fsp), input@) =~= fv.push(fsp.view(input@)));
                            }
                            fields.push(fsp);
                            proof {
                                assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).wf(
                                    (q + 2) as nat,
                                ) by {}
                            }
                            pos = q + 2;
                        },
                    }
                }
            }
        }
        if verdict == 2 {
            let ghost tail = input@.subrange(0, end as int);
            let ghost t = fields_view(fields@, input@);
            let r = StepResult {
                consumed: end,
                data: Span { start: 0, end: 0 },
                status: StepStatus::Done { trailers: fields },
            };
            let ghost post = BodyProgress { consumed: pre.consumed + tail, data: pre.data };
            proof {
                assert(tail.subrange(0, tail.len() - 2) =~= input@.subrange(0, pos as int));
                assert(wire_tail(tail, t));
                lemma_trailer_done(c, limits, tail, t);
                assert(advance(pre, input@, r.view(input@)) == post);
                assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).wf(end as nat) by {}
            }
            self.progress = Ghost(post);
            self.done = true;
            r
        } else if verdict == 1 {
            let r = reject_result();
            proof {
                lemma_trailer_reject(c, limits, input@);
                assert(advance(pre, input@, r.view(input@)) == pre);
            }
            self.done = true;
            r
        } else {
            let r = StepResult { consumed: 0, data: Span { start: 0, end: 0 }, status: StepStatus::NeedMore };
            proof {
                lemma_trailer_wait(c, limits, input@);
                lemma_pos_no_prefix(c, limits);
                lemma_pos_committed(c, limits);
                lemma_pos_can_complete(c, limits);
                assert(advance(pre, input@, r.view(input@)) == pre);
            }
            r
        }
    }
}

impl BodyDecoder for Decoder {
    closed spec fn inv(&self) -> bool {
        self.inv_impl()
    }

    closed spec fn framing(&self) -> Framing {
        self.framing@
    }

    closed spec fn limits(&self) -> BodyLimits {
        self.lim()
    }

    closed spec fn progress(&self) -> BodyProgress {
        self.progress@
    }

    closed spec fn finished(&self) -> bool {
        self.done
    }

    fn new(framing: FramingExec, limits: &BodyLimits) -> (d: Self) {
        let (kind, acc) = match framing {
            FramingExec::ContentLength(n) => (Kind::Length, n),
            FramingExec::Chunked => (Kind::Chunked, 0),
            _ => (Kind::NoBody, 0),
        };
        proof {
            lemma_pos_start(*limits);
        }
        Decoder {
            kind: kind,
            phase: Phase::Start,
            acc: acc,
            total: 0,
            done: false,
            max_content_length: limits.max_content_length,
            max_trailer_len: limits.max_trailer_len,
            max_trailer_fields: limits.max_trailer_fields,
            framing: Ghost(framing.view()),
            progress: Ghost(progress_start()),
            pos: Ghost(pos_start()),
        }
    }

    fn decode(&mut self, input: &[u8]) -> (r: StepResult) {
        match self.kind {
            Kind::NoBody => self.decode_no_body(input),
            Kind::Length => self.decode_length(input),
            Kind::Chunked => match self.phase {
                Phase::Trailer => self.decode_trailer(input),
                _ => self.decode_chunks(input),
            },
        }
    }
}

} // verus!
