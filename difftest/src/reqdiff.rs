//! Whole-request (M2) differential comparison of ironhttp with hyper and nginx, and the
//! automatic grouping of disagreements for docs/TRIAGE.md (section M2).
//!
//! References are compared on what is observable from outside: accept / reject / no answer
//! for the FIRST request, the body length they framed for it, and how many requests they
//! served from the whole buffer. ironhttp's side of the request count is
//! `request::pipeline` (requests decoded back to back until one is not accepted).

use crate::model::ReqDiag;
use crate::request::{RequestVerdict, Stage};
use crate::triage::{Entry, BUG, MISSING, QUIRK, SPEC};

/// What a reference did with the first request in a buffer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefVerdict {
    /// Served (2xx). `body_len`: content octets it framed for the request, if observable.
    Accept { body_len: Option<usize> },
    /// Refused (4xx/5xx, connection error, body error).
    Reject,
    /// No answer by the end of the input (waits for more).
    Incomplete,
    /// Reference not reachable.
    Unavailable,
}

impl RefVerdict {
    pub fn kind(&self) -> &'static str {
        match self {
            RefVerdict::Accept { .. } => "ACC",
            RefVerdict::Reject => "REJ",
            RefVerdict::Incomplete => "INC",
            RefVerdict::Unavailable => "n/a",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RefObservation {
    pub first: RefVerdict,
    /// Requests the reference served successfully from the whole buffer.
    pub requests: usize,
    pub note: String,
}

fn entry(class: &'static str, group: impl Into<String>) -> Option<Entry> {
    Some(Entry { class, group: group.into() })
}

/// The SMUGGLING marker: a reference accepts a request that ironhttp refuses (or does not
/// finish) and the reference's framing is therefore one ironhttp would never have produced.
pub const SMUGGLE: &str = "ref accepts, ironhttp refuses";

/// Classify one input. `iron` is ironhttp's verdict on the first request, `iron_requests`
/// the number of requests `request::pipeline` accepts from the whole buffer, `model` the
/// policy model on the same buffer, `waiting_ok` whether an ironhttp Incomplete is one of
/// R1's permitted waiting answers. `None` when they agree.
pub fn classify(reference: &str, stream: &[u8], iron: &RequestVerdict, iron_requests: usize, model: &ReqDiag, obs: &RefObservation, waiting_ok: bool) -> Option<Entry> {
    use RefVerdict as R;
    use RequestVerdict as I;
    if obs.first == R::Unavailable {
        return None;
    }
    let stage = |s: &Stage| match s {
        Stage::Head => "head (M1, see the M1 section)",
        Stage::Framing => "framing",
        Stage::Body => "body",
    };
    match (iron, &obs.first) {
        (I::Accept { body, .. }, R::Accept { body_len }) => {
            if let Some(l) = body_len {
                if *l != body.len() {
                    return entry(BUG, format!("both accept, DIFFERENT BODY LENGTH ({} frames {} vs ironhttp {})", reference, l, body.len()));
                }
            }
            if obs.requests != iron_requests {
                // The first request agrees; a later one in the buffer is treated differently.
                return entry(
                    QUIRK,
                    format!(
                        "same first request, different number of requests in the buffer ({} {} vs ironhttp {}): a later request is judged differently (see its own head/framing class)",
                        reference, obs.requests, iron_requests
                    ),
                );
            }
            None
        }
        (I::Reject(s), R::Accept { .. }) => {
            if model.verdict.is_accept() {
                return entry(BUG, format!("{}: ironhttp rejects in the {} but the model accepts", SMUGGLE, stage(s)));
            }
            entry(SPEC, format!("{} in the {}: {}", SMUGGLE, stage(s), model.reason))
        }
        (I::Incomplete { stage: s, .. }, R::Accept { .. }) => {
            if waiting_ok && !model.verdict.is_accept() && !model.reason.is_empty() {
                entry(SPEC, format!("{} (ironhttp still waiting, permitted: D-017/D-040) in the {}: {}", SMUGGLE, stage(s), model.reason))
            } else if matches!(model.verdict, I::Incomplete { .. }) {
                entry(QUIRK, format!("{} answers although the request is not complete yet for ironhttp and the model (reference frames a shorter request)", reference))
            } else {
                entry(BUG, format!("{} accepts, ironhttp Incomplete without the R1 conditions", reference))
            }
        }
        (I::Accept { head, head_len, .. }, R::Reject) if reference == "nginx" => {
            let status = obs.note.trim_start_matches("nginx: ").split(',').next().unwrap_or("").to_string();
            if nginx_htab_ows(&stream[..*head_len]) {
                return entry(QUIRK, format!("ironhttp accepts, nginx {}: HTAB as OWS around a Host / Content-Length / Transfer-Encoding value (nginx-specific, see the M1 section)", status));
            }
            entry(QUIRK, format!("ironhttp accepts, {}", crate::triage::nginx_reason(head, &status)))
        }
        (I::Accept { .. }, R::Reject) => entry(QUIRK, format!("ironhttp accepts, {} rejects: {}", reference, ref_reason(reference, &obs.note))),
        (I::Accept { .. }, R::Incomplete) => {
            entry(QUIRK, format!("ironhttp accepts, {} gives no answer: {}", reference, ref_reason(reference, &obs.note)))
        }
        (I::Reject(_), R::Reject) | (I::Incomplete { .. }, R::Incomplete) => None,
        (I::Reject(s), R::Incomplete) => {
            entry(SPEC, format!("neither accepts: ironhttp rejects in the {}, {} waits / closes silently: {}", stage(s), reference, model.reason))
        }
        (I::Incomplete { .. }, R::Reject) if waiting_ok && matches!(model.verdict, I::Reject(_)) => {
            entry(SPEC, format!("neither accepts: {} rejects, ironhttp still waiting (D-017/D-040): {}", reference, model.reason))
        }
        (I::Incomplete { .. }, R::Reject) if reference == "nginx" && nginx_htab_ows(stream) => entry(
            QUIRK,
            "neither accepts: nginx rejects (HTAB as OWS around a Host / Content-Length / Transfer-Encoding value), ironhttp still waiting for the body",
        ),
        (I::Incomplete { .. }, R::Reject) => entry(
            QUIRK,
            format!("neither accepts: {} rejects what ironhttp and the model still find valid (waiting for more): {}", reference, ref_reason(reference, &obs.note)),
        ),
        (_, R::Unavailable) => None,
        #[allow(unreachable_patterns)]
        _ => entry(MISSING, "unclassified"),
    }
}

/// nginx refuses HTAB (but not SP) next to the value of these three fields (docs/TESTING.md).
fn nginx_htab_ows(head: &[u8]) -> bool {
    head.split(|&b| b == b'\n').any(|line| {
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        let Some(c) = line.iter().position(|&b| b == b':') else { return false };
        let name = &line[..c];
        let value = &line[c + 1..];
        let framing = [&b"host"[..], b"content-length", b"transfer-encoding"].iter().any(|n| name.eq_ignore_ascii_case(n));
        let v = value.iter().position(|&b| b != b' ').map_or(&value[..0], |p| &value[p..]);
        framing && (v.first() == Some(&b'\t') || value.ends_with(b"\t") || value.ends_with(b"\t "))
    })
}

fn ref_reason(reference: &str, note: &str) -> String {
    match reference {
        "hyper" => note.split(" err: ").nth(1).map(|s| s.split(" [").next().unwrap_or(s).to_string()).unwrap_or_else(|| note.to_string()),
        _ => note.to_string(),
    }
}
