//! Whole-request invariants (M2) for ironhttp: head + framing + body decoder, driven by
//! `request::drive*`. One implementation for tests, bulk runs and the `fuzz_request` target.
//!
//!   R1  ironhttp == policy model (`model::model_request`, same limits): verdict, stage,
//!       consumed length, head, framing, body, trailers. Two differences are permitted, each
//!       only under the contract's own conditions for waiting:
//!       * head stage (D-017): ironhttp Incomplete, model Reject(Head), and
//!         `model::incomplete_permitted` holds (below max_head_len, no CRLF CRLF);
//!       * body stage (D-040): ironhttp Incomplete after consuming `c` octets of the stream,
//!         model Reject(Body) at offset `a`, with `a >= c` (every octet the decoder consumed is
//!         still completable: the first hopeless octet was never consumed) and
//!         `stream.len() - c < max_trailer_len` (the decoder may hold back fewer than
//!         max_trailer_len octets without consuming them).
//!       Anything else is a violation - including any Incomplete outside those conditions.
//!   R2  fragmentation independence: the stream cut into fragments (random cuts, cuts around
//!       the head end, sometimes byte by byte) gives an answer that satisfies R1 as well, and
//!       is identical to the one-shot answer whenever that is Accept or Reject(Head/Framing).
//!   R3  Done is exact: an accepted request gives the same answer on the stream truncated to
//!       `consumed` and with arbitrary octets appended after `consumed`; on any input, the
//!       stream with garbage appended still satisfies R1 (so Reject stays Reject).
//!   R4  re-serialization: an accepted chunked body re-emitted with the verified
//!       ChunkSerializer (one chunk per data piece + last chunk with the trailers) decodes to
//!       the same body and trailers, consuming all of it, and re-emitting that is a byte-level
//!       fixed point. (Under the original max_trailer_len the canonical trailer section may be
//!       too long - D-032 adds one SP per field; counted, not a violation.)
//!   R5  no panic (implicit).
//!   R6  bounded buffering: no step answers NeedMore consuming nothing on an input of
//!       max_trailer_len octets or more; the content handed out never exceeds
//!       max_content_length; every step result is well-formed (checked by the driver).

use crate::gen::Rng;
use crate::model::{incomplete_permitted, model_request, ModelBodyLimits, ModelFraming, ModelLimits, ReqDiag};
use crate::request::{decode_chunked, drive, drive_split, RequestVerdict, Stage, Trace};
use crate::esc_max;

#[derive(Default, Debug, Clone)]
pub struct ReqStats {
    pub inputs: u64,
    pub accept: u64,
    pub accept_chunked: u64,
    pub accept_length: u64,
    pub accept_nobody: u64,
    pub reject_head: u64,
    pub reject_framing: u64,
    pub reject_body: u64,
    pub incomplete: u64,
    /// R1's permitted differences.
    pub excused_d017_head: u64,
    pub excused_d040_body: u64,
    /// R2 fragmented drives / R3 truncated+extended drives / R4 re-serializations.
    pub splits: u64,
    pub garbage: u64,
    pub reserialized: u64,
    /// R4: canonical chunked body rejected under the original limits (longer trailer section).
    pub canonical_over_limit: u64,
    pub decoder_steps: u64,
}

pub struct ReqChecker {
    pub hl: ModelLimits,
    pub bl: ModelBodyLimits,
}

/// Is `iron` an acceptable answer on `stream` given the model's? `Ok(Some(label))` for a
/// permitted difference.
pub fn r1(stream: &[u8], iron: &RequestVerdict, model: &ReqDiag, hl: &ModelLimits, bl: &ModelBodyLimits) -> Result<Option<&'static str>, String> {
    use RequestVerdict::*;
    // Incomplete must always satisfy the contract's conditions, whatever the model says.
    match iron {
        Incomplete { stage: Stage::Head, .. } if !incomplete_permitted(stream, hl) => {
            return Err("ironhttp Incomplete in the head on a terminated or over-limit buffer".into())
        }
        Incomplete { stage: Stage::Body, consumed } if stream.len() - consumed >= bl.max_trailer_len => {
            return Err(format!(
                "ironhttp Incomplete holding {} unconsumed octets (>= max_trailer_len {})",
                stream.len() - consumed,
                bl.max_trailer_len
            ))
        }
        Incomplete { stage: Stage::Framing, .. } => return Err("Incomplete in the framing stage".into()),
        _ => {}
    }
    match (iron, &model.verdict) {
        (a, b) if a.same_answer(b) => Ok(None),
        (Incomplete { stage: Stage::Head, .. }, Reject(Stage::Head)) => Ok(Some("D-017")),
        (Incomplete { stage: Stage::Body, consumed }, Reject(Stage::Body)) if model.reject_at >= *consumed => Ok(Some("D-040")),
        (Incomplete { stage: Stage::Body, consumed }, Reject(Stage::Body)) => Err(format!(
            "ironhttp consumed {} octets but the model rejects at offset {} ({}): a hopeless octet was consumed",
            consumed, model.reject_at, model.reason
        )),
        (a, b) => Err(format!("ironhttp {} vs model {} ({})", show(a), show(b), model.reason)),
    }
}

pub fn show(v: &RequestVerdict) -> String {
    match v {
        RequestVerdict::Accept { head, framing, body, trailers, consumed, head_len } => {
            let crate::Verdict::Accept { method, target, headers } = head else { unreachable!() };
            format!(
                "ACC {} {} {} fields, head_len {}, {:?}, consumed {}, body {}, trailers {:?}",
                esc_max(method, 20),
                esc_max(target, 30),
                headers.len(),
                head_len,
                framing,
                consumed,
                esc_max(body, 60),
                trailers.iter().map(|(n, v)| format!("{}: {}", esc_max(n, 20), esc_max(v, 20))).collect::<Vec<_>>()
            )
        }
        RequestVerdict::Incomplete { stage, consumed } => format!("INC({:?}, consumed {})", stage, consumed),
        other => other.kind().to_string(),
    }
}

/// Garbage appended for R3: shapes that a sloppy decoder might read as part of the body.
const GARBAGE: &[&[u8]] = &[
    b"GET /next HTTP/1.1\r\nHost: localhost\r\n\r\n",
    b"0\r\n\r\n",
    b"\r\n",
    b"5\r\nhello\r\n0\r\n\r\n",
    b"X-Trailer: v\r\n\r\n",
    b"\x00\xff\n\r",
];

impl ReqChecker {
    pub fn new(hl: ModelLimits, bl: ModelBodyLimits) -> Self {
        ReqChecker { hl, bl }
    }

    fn drive_checked(&self, stream: &[u8], cuts: Option<&[usize]>, what: &str) -> Result<Trace, String> {
        let t = match cuts {
            None => drive(stream, &self.hl, &self.bl),
            Some(c) => drive_split(stream, c, &self.hl, &self.bl),
        };
        if !t.violations.is_empty() {
            return Err(format!("R6/step shape ({}): {}", what, t.violations.join("; ")));
        }
        Ok(t)
    }

    pub fn check(&self, stream: &[u8], seed: u64, stats: &mut ReqStats) -> Result<(), String> {
        let fail = |what: &str, detail: String| {
            Err(format!(
                "{} VIOLATED (limits {:?} {:?}): {}\n  input ({} bytes): {}",
                what,
                self.hl,
                self.bl,
                detail,
                stream.len(),
                esc_max(stream, 800)
            ))
        };
        stats.inputs += 1;
        let model = model_request(stream, &self.hl, &self.bl);
        let one = match self.drive_checked(stream, None, "one-shot") {
            Ok(t) => t,
            Err(e) => return fail("R6", e),
        };
        stats.decoder_steps += one.steps as u64;
        let iv = &one.verdict;
        match iv {
            RequestVerdict::Accept { framing, .. } => {
                stats.accept += 1;
                match framing {
                    ModelFraming::Chunked => stats.accept_chunked += 1,
                    ModelFraming::Length(_) => stats.accept_length += 1,
                    ModelFraming::NoBody => stats.accept_nobody += 1,
                }
            }
            RequestVerdict::Reject(Stage::Head) => stats.reject_head += 1,
            RequestVerdict::Reject(Stage::Framing) => stats.reject_framing += 1,
            RequestVerdict::Reject(Stage::Body) => stats.reject_body += 1,
            RequestVerdict::Incomplete { .. } => stats.incomplete += 1,
        }

        // R1
        match r1(stream, iv, &model, &self.hl, &self.bl) {
            Ok(None) => {}
            Ok(Some("D-017")) => stats.excused_d017_head += 1,
            Ok(Some(_)) => stats.excused_d040_body += 1,
            Err(e) => return fail("R1", e),
        }

        // R2
        let mut rng = Rng::new(seed ^ 0x2545_f491_4f6c_dd1d);
        let n = stream.len();
        let mut splits: Vec<Vec<usize>> = Vec::new();
        if n > 1 {
            for k in 1..=3 {
                splits.push((0..k).map(|_| 1 + rng.below(n - 1)).collect());
            }
            if let RequestVerdict::Accept { head_len, consumed, .. } = iv {
                splits.push(vec![head_len - 1, *head_len, head_len + 1, *consumed]);
                splits.push(vec![consumed.saturating_sub(1), consumed + 1]);
            }
            if n <= 512 && seed % 8 == 0 {
                splits.push((1..n).collect());
            }
        }
        for cuts in &splits {
            stats.splits += 1;
            let f = match self.drive_checked(stream, Some(cuts), "fragmented") {
                Ok(t) => t,
                Err(e) => return fail("R6", format!("{} with cuts {:?}", e, short(cuts))),
            };
            if let Err(e) = r1(stream, &f.verdict, &model, &self.hl, &self.bl) {
                return fail("R2", format!("cuts {:?}: {}", short(cuts), e));
            }
            let must_equal = matches!(iv, RequestVerdict::Accept { .. } | RequestVerdict::Reject(Stage::Head | Stage::Framing));
            if must_equal && f.verdict != *iv {
                return fail("R2", format!("cuts {:?}: {} vs one-shot {}", short(cuts), show(&f.verdict), show(iv)));
            }
            // (The data pieces, hence the canonical chunk spelling, legitimately depend on the
            // fragmentation - D-032 - so only body and trailers are compared, via the verdict.)
        }

        // R3
        let g = GARBAGE[rng.below(GARBAGE.len())];
        let random: Vec<u8> = (0..rng.below(2 * self.bl.max_trailer_len.min(600) + 1)).map(|_| rng.next_u64() as u8).collect();
        if let RequestVerdict::Accept { consumed, .. } = iv {
            let c = *consumed;
            for tail in [&b""[..], g, &random] {
                stats.garbage += 1;
                let mut s = stream[..c].to_vec();
                s.extend_from_slice(tail);
                let t = match self.drive_checked(&s, None, "truncated+garbage") {
                    Ok(t) => t,
                    Err(e) => return fail("R6", e),
                };
                if t.verdict != *iv {
                    return fail("R3", format!("stream[..{}] + {} gives {} instead of {}", c, esc_max(tail, 40), show(&t.verdict), show(iv)));
                }
            }
        }
        for tail in [g, &random[..]] {
            stats.garbage += 1;
            let mut s = stream.to_vec();
            s.extend_from_slice(tail);
            let t = match self.drive_checked(&s, None, "appended garbage") {
                Ok(t) => t,
                Err(e) => return fail("R6", e),
            };
            let m = model_request(&s, &self.hl, &self.bl);
            if let Err(e) = r1(&s, &t.verdict, &m, &self.hl, &self.bl) {
                return fail("R3", format!("with {} appended: {}", esc_max(tail, 40), e));
            }
            if matches!(iv, RequestVerdict::Reject(Stage::Head | Stage::Framing)) && t.verdict != *iv {
                return fail("R3", format!("Reject is not permanent: with {} appended: {}", esc_max(tail, 40), show(&t.verdict)));
            }
        }

        // R4
        if let (RequestVerdict::Accept { framing: ModelFraming::Chunked, body, trailers, .. }, Some(canon)) = (iv, &one.canonical_body) {
            stats.reserialized += 1;
            let roomy = ModelBodyLimits { max_trailer_len: usize::MAX / 2, ..self.bl };
            let (r, t) = decode_chunked(canon, &roomy);
            if !t.violations.is_empty() {
                return fail("R4", format!("re-decoding the canonical body: {}", t.violations.join("; ")));
            }
            match r {
                Some((b2, t2, c2)) if &b2 == body && &t2 == trailers && c2 == canon.len() => {}
                other => return fail("R4", format!("canonical body {} decodes to {:?}", esc_max(canon, 200), other)),
            }
            if t.canonical_body.as_ref() != Some(canon) {
                return fail("R4", format!("not a fixed point: {} -> {:?}", esc_max(canon, 200), t.canonical_body.as_deref().map(|c| esc_max(c, 200))));
            }
            let (r, _) = decode_chunked(canon, &self.bl);
            if r.is_none() {
                stats.canonical_over_limit += 1;
            }
        } else if matches!(iv, RequestVerdict::Accept { framing: ModelFraming::Chunked, .. }) {
            return fail("R4", "accepted chunked body without canonical spelling".into());
        }
        Ok(())
    }
}

fn short(cuts: &[usize]) -> String {
    if cuts.len() > 8 {
        format!("[{} cuts: every octet]", cuts.len())
    } else {
        format!("{:?}", cuts)
    }
}
