//! Automatic grouping of ironhttp-vs-reference disagreements for docs/TRIAGE.md.
//!
//! Each disagreement gets a triage class and a group label. The class is a *proposal* made by
//! simple rules (documented inline); groups labelled `BUG?` or `MISSING-DECISION?` are the
//! ones a human must look at, and a clean run has none.

use crate::model::Diag;
use crate::{canonical_headers, compare, Cmp, Fidelity, Observation, Verdict};

pub const SPEC: &str = "spec-decision";
pub const QUIRK: &str = "reference-quirk";
pub const BUG: &str = "BUG?";
pub const MISSING: &str = "MISSING-DECISION?";

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Entry {
    pub class: &'static str,
    pub group: String,
}

fn entry(class: &'static str, group: impl Into<String>) -> Option<Entry> {
    Some(Entry { class, group: group.into() })
}

fn find<'a>(headers: &'a [(Vec<u8>, Vec<u8>)], name: &[u8]) -> Vec<&'a [u8]> {
    headers.iter().filter(|(n, _)| n.eq_ignore_ascii_case(name)).map(|(_, v)| &v[..]).collect()
}

/// Why nginx (as configured in difftest/nginx) does not answer 2xx to a head ironhttp accepts.
/// Heuristic, checked in the order nginx applies its own checks as far as known; anything
/// unexplained is reported as `other`.
pub fn nginx_reason(iron: &Verdict, status: &str) -> String {
    let Verdict::Accept { method, target, headers } = iron else {
        return format!("nginx {}", if status.is_empty() { "no response" } else { status });
    };
    let cl = find(headers, b"content-length");
    let te = find(headers, b"transfer-encoding");
    let host = find(headers, b"host");
    let why = if !method.iter().all(|b| b.is_ascii_uppercase() || *b == b'_') {
        "method is not [A-Z_]+ (nginx accepts only upper-case letters and underscore)"
    } else if method == b"CONNECT" || method == b"TRACE" {
        "CONNECT / TRACE not allowed"
    } else if !(target.starts_with(b"/") || target.len() >= 7 && target[..7].eq_ignore_ascii_case(b"http://") || target.len() >= 8 && target[..8].eq_ignore_ascii_case(b"https://")) {
        "request-target is not origin-form or http(s) absolute-form (asterisk/authority-form, other schemes, arbitrary VCHAR runs: D-009 is deliberately loose)"
    } else if target.contains(&b'%') || target.contains(&b'#') || target.contains(&b' ') || target.windows(2).any(|w| w == b"..") || !target.starts_with(b"/") {
        "nginx validates/normalises the URI (bad %-escape, `..` above root, absolute-form authority syntax)"
    } else if host.is_empty() {
        "no Host field (M3 scope)"
    } else if host.len() > 1 {
        "duplicate Host field (M3 scope)"
    } else if !te.is_empty() && !cl.is_empty() {
        "Content-Length together with Transfer-Encoding (M2 scope)"
    } else if te.len() > 1 || te.iter().any(|v| !v.eq_ignore_ascii_case(b"chunked")) {
        "Transfer-Encoding is not exactly `chunked` (M2 scope)"
    } else if cl.len() > 1 || cl.iter().any(|v| v.is_empty() || !v.iter().all(u8::is_ascii_digit)) {
        "invalid or duplicate Content-Length (M2 scope)"
    } else if host.iter().any(|h| h.is_empty() || !h.iter().all(|b| b.is_ascii_alphanumeric() || b".-:[]".contains(b))) {
        "invalid Host value (M3 scope)"
    } else {
        "other"
    };
    format!("nginx {}: {}", if status.is_empty() { "no response" } else { status }, why)
}

/// What hyper is known to change in a head it accepts; `None` if the difference is not
/// explained by these rewrites.
fn hyper_rewrite(iron: &Verdict, hyper: &Verdict) -> Option<String> {
    let (Verdict::Accept { method, target, headers }, Verdict::Accept { method: hm, target: ht, headers: hh }) = (iron, hyper) else {
        return None;
    };
    let mut what = Vec::new();
    if method != hm {
        return None;
    }
    if target != ht {
        let no_fragment = target.split(|&b| b == b'#').next().unwrap();
        let inserted_slash = |t: &[u8]| {
            ht.len() == t.len() + 1 && (0..ht.len()).any(|i| ht[i] == b'/' && ht[..i] == t[..i] && ht[i + 1..] == t[i..])
        };
        if no_fragment == &ht[..] {
            what.push("drops the #fragment of the target (http::Uri)");
        } else if target.windows(3).any(|w| w == b"://") && (inserted_slash(target) || inserted_slash(no_fragment)) {
            what.push("re-serialises an absolute-form target without path with an added `/` (http::Uri)");
        } else if let Some(p) = target.windows(3).position(|w| w == b"://") {
            // http::Uri normalises the scheme to lower case (A16/22 `HTTP://`); the rest is equal
            if target[..p].to_ascii_lowercase() == ht[..p.min(ht.len())] && target[p..] == ht[p.min(ht.len())..] {
                what.push("lower-cases the scheme of an absolute-form target (http::Uri)");
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    let is_cl = |n: &Vec<u8>| n.eq_ignore_ascii_case(b"content-length");
    let has_te = !find(headers, b"transfer-encoding").is_empty();
    let mut cl_seen = false;
    let expected: Vec<_> = headers
        .iter()
        .filter(|(n, _)| {
            let drop = is_cl(n) && (has_te || cl_seen);
            cl_seen |= is_cl(n);
            !drop
        })
        .cloned()
        .collect();
    if canonical_headers(&expected) != canonical_headers(hh) {
        return None;
    }
    if expected.len() != headers.len() {
        what.push(if has_te {
            "removes Content-Length when Transfer-Encoding is present (M2 scope: A01/A02)"
        } else {
            "collapses repeated identical Content-Length fields (M2 scope: A07)"
        });
    }
    Some(format!("hyper {}", what.join(" and ")))
}

/// Classify the pair (ironhttp verdict, reference observation). `model` is the diagnosis of
/// the policy model with the same limits as ironhttp. `None` when they agree.
///
/// `incomplete_ok` is `model::incomplete_permitted(buf, limits)`: an ironhttp `Incomplete` is
/// only ever excused by D-017 when it holds; otherwise the pair is classified `BUG?`.
pub fn classify(reference: &str, iron: &Verdict, obs: &Observation, fidelity: Fidelity, model: &Diag, incomplete_ok: bool) -> Option<Entry> {
    if *iron == Verdict::Incomplete && !incomplete_ok && obs.verdict != Verdict::Unavailable {
        return entry(BUG, format!("ironhttp Incomplete on a terminated or over-limit buffer (contract violation), reference {}", obs.verdict.kind()));
    }
    let cmp = compare(iron, &obs.verdict, fidelity);
    if matches!(cmp, Cmp::Agree | Cmp::Skipped) {
        return None;
    }
    if reference == "model" {
        return match (iron, &obs.verdict) {
            (Verdict::Incomplete, Verdict::Reject) => {
                entry(SPEC, "D-017 ironhttp answers Incomplete (no CRLF CRLF yet, below max_head_len) where the model rejects at the first bad octet")
            }
            _ => entry(BUG, format!("ironhttp {} vs model {}", iron.kind(), obs.verdict.kind())),
        };
    }
    let ref_why = || -> String {
        match reference {
            "hyper" => obs.note.split(" err: ").nth(1).unwrap_or("no error reported").to_string(),
            "nginx" => nginx_reason(iron, &obs.note),
            _ => obs.note.clone(),
        }
    };
    let model_rejects = model.verdict == Verdict::Reject;
    match (iron, &obs.verdict) {
        (Verdict::Accept { .. }, Verdict::Accept { .. }) => match reference {
            "hyper" => match hyper_rewrite(iron, &obs.verdict) {
                Some(w) => entry(QUIRK, format!("both accept, hyper reports a rewritten head: {}", w)),
                None => entry(BUG, "both accept, DIFFERENT HEAD (unexplained)"),
            },
            "nginx" => {
                let Verdict::Accept { target, .. } = iron else { unreachable!() };
                if target.len() > 7 && (target[..7].eq_ignore_ascii_case(b"http://") || target[..8].eq_ignore_ascii_case(b"https://")) {
                    entry(QUIRK, "both accept, nginx reports only path+query of an absolute-form target ($request_uri)")
                } else {
                    entry(BUG, "both accept, DIFFERENT method/target (unexplained)")
                }
            }
            _ => entry(BUG, "both accept, DIFFERENT HEAD"),
        },
        (Verdict::Reject, Verdict::Accept { .. }) if model_rejects => {
            entry(SPEC, format!("reference accepts, ironhttp rejects: {}", model.reason))
        }
        (Verdict::Incomplete, Verdict::Accept { .. }) if model_rejects => entry(
            SPEC,
            format!("reference accepts, ironhttp never accepts (Incomplete until CRLF CRLF or the head limit, D-017): {}", model.reason),
        ),
        (Verdict::Reject | Verdict::Incomplete, Verdict::Accept { .. }) => {
            entry(MISSING, format!("reference accepts, ironhttp {} and the model does not reject", iron.kind()))
        }
        (Verdict::Accept { .. }, Verdict::Reject) => {
            entry(QUIRK, format!("ironhttp accepts, reference rejects: {}", ref_why()))
        }
        (Verdict::Accept { .. }, Verdict::Incomplete) => {
            entry(QUIRK, format!("ironhttp accepts, reference gives no answer: {}", ref_why()))
        }
        (Verdict::Reject, Verdict::Incomplete) => entry(
            SPEC,
            format!("neither accepts: ironhttp rejects, reference waits for more input or closes silently: {}", model.reason),
        ),
        (Verdict::Incomplete, Verdict::Reject) if model_rejects => {
            entry(SPEC, "neither accepts: reference rejects, ironhttp answers Incomplete (D-017)")
        }
        (Verdict::Incomplete, Verdict::Reject) => entry(
            QUIRK,
            format!("neither accepts: reference rejects a still-valid head prefix at end of input: {}", ref_why()),
        ),
        _ => entry(BUG, format!("ironhttp {} vs reference {}", iron.kind(), obs.verdict.kind())),
    }
}
