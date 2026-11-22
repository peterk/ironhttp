//! M3 driver: the verified request-side proxy state machine (`ironhttp_core::proxy::machine::
//! Proxy`) driven exactly as a connection loop (the M5 shell) would drive it.
//!
//! UNVERIFIED GLUE. The caller protocol of `RequestProxy::step` (core/src/spec/proxy_contract.rs,
//! D-062, D-072) is honoured here and NOT checked by Verus:
//!
//! * octets a step did not consume are presented again, in order, in front of newer octets;
//! * a `NeedInput` step that consumed nothing means "waiting": only then is the next fragment
//!   appended; a `NeedInput` step that consumed something is followed by another step on what
//!   is left (possibly nothing);
//! * after `Rejected` / `Closed` the loop stops (the driver then makes one more probing step on
//!   everything left, which must consume and emit nothing: P5).

use ironhttp_core::proxy::machine::Proxy;
use ironhttp_core::spec::proxy_contract::{ProxyConfig, ProxyStatus, RequestProxy};

use crate::model::{ModelBodyLimits, ModelLimits};
use crate::request::{core_body_limits, core_limits, fragments};

/// The pseudonym the tests configure (a token).
pub const TEST_PSEUDONYM: &[u8] = b"ironhttp";
/// The pseudonym of the second proxy instance of P4 (idempotence).
pub const SECOND_PSEUDONYM: &[u8] = b"second-hop";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    NeedInput,
    Rejected,
    Closed,
}

impl Status {
    pub fn from_core(s: ProxyStatus) -> Self {
        match s {
            ProxyStatus::NeedInput => Status::NeedInput,
            ProxyStatus::Rejected => Status::Rejected,
            ProxyStatus::Closed => Status::Closed,
        }
    }
    pub fn as_str(&self) -> &'static str {
        match self {
            Status::NeedInput => "need-input",
            Status::Rejected => "rejected",
            Status::Closed => "closed",
        }
    }
}

/// One `step` call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepLog {
    /// Stream offset of the first octet presented (= octets consumed before the step).
    pub at: usize,
    /// Octets presented.
    pub input_len: usize,
    pub consumed: usize,
    /// Octets appended to `out`.
    pub emitted: usize,
    pub status: Status,
    /// `idle()` after the step.
    pub idle: bool,
    /// Total output length after the step.
    pub out_total: usize,
}

#[derive(Clone, Debug)]
pub struct ProxyRun {
    /// Everything written toward the upstream.
    pub output: Vec<u8>,
    /// Client octets consumed in total.
    pub consumed: usize,
    /// Status of the last step of the loop (`NeedInput` = the stream ended while waiting).
    pub status: Status,
    pub idle_at_end: bool,
    pub log: Vec<StepLog>,
    /// After Rejected/Closed: the probing step on everything left (P5). None otherwise.
    pub after_stop: Option<StepLog>,
    /// Violations of the caller-visible contract shape seen while driving (consumed > input).
    pub violations: Vec<String>,
}

pub fn config(pseudonym: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits) -> ProxyConfig {
    ProxyConfig { via_pseudonym: pseudonym.to_vec(), head_limits: core_limits(hl), body_limits: core_body_limits(bl) }
}

/// Output limits for a recipient of the proxy's output (D-061, `out_limits_ok`): the smallest
/// limits that satisfy the growth rule for input limits `hl` and a pseudonym of length `p`.
pub fn out_limits(hl: &ModelLimits, p: usize) -> ModelLimits {
    let sat = |a: usize, b: usize| a.saturating_add(b);
    ModelLimits {
        max_line_len: sat(hl.max_line_len, 1).max(36).max(9 + p),
        max_fields: sat(hl.max_fields, 2),
        max_head_len: sat(sat(sat(hl.max_head_len, hl.max_fields), 49), p),
    }
}

/// Drive a fresh proxy over `frags` (the client stream, in arrival pieces).
pub fn drive_proxy_fragments(frags: &[&[u8]], pseudonym: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits) -> ProxyRun {
    let cfg = config(pseudonym, hl, bl);
    let mut p = Proxy::new(&cfg);
    let mut out = Vec::new();
    let mut buf: Vec<u8> = Vec::new();
    let mut next = 0;
    let mut consumed = 0;
    let mut log = Vec::new();
    let mut violations = Vec::new();
    let status;
    loop {
        let before = out.len();
        let r = p.step(&buf, &mut out);
        let st = Status::from_core(r.status);
        let idle = p.idle();
        if r.consumed > buf.len() {
            violations.push(format!("step consumed {} of {} octets", r.consumed, buf.len()));
            status = st;
            break;
        }
        log.push(StepLog { at: consumed, input_len: buf.len(), consumed: r.consumed, emitted: out.len() - before, status: st, idle, out_total: out.len() });
        consumed += r.consumed;
        buf.drain(..r.consumed);
        if st != Status::NeedInput {
            status = st;
            break;
        }
        if r.consumed == 0 {
            if next < frags.len() {
                buf.extend_from_slice(frags[next]);
                next += 1;
            } else {
                status = Status::NeedInput;
                break;
            }
        }
        if log.len() > 10_000_000 {
            violations.push("more than 10^7 steps".into());
            status = st;
            break;
        }
    }
    let mut after_stop = None;
    if status != Status::NeedInput {
        for f in &frags[next..] {
            buf.extend_from_slice(f);
        }
        let before = out.len();
        let r = p.step(&buf, &mut out);
        after_stop = Some(StepLog {
            at: consumed,
            input_len: buf.len(),
            consumed: r.consumed,
            emitted: out.len() - before,
            status: Status::from_core(r.status),
            idle: p.idle(),
            out_total: out.len(),
        });
        // The probing step is not part of the stream: undo its effect on what we report
        // (P5 checks that it had none).
        out.truncate(before);
    }
    let idle_at_end = p.idle();
    ProxyRun { output: out, consumed, status, idle_at_end, log, after_stop, violations }
}

/// `stream` cut at `cuts` (sorted or not, out-of-range ignored).
pub fn drive_proxy_split(stream: &[u8], cuts: &[usize], pseudonym: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits) -> ProxyRun {
    drive_proxy_fragments(&fragments(stream, cuts), pseudonym, hl, bl)
}

pub fn drive_proxy(stream: &[u8], pseudonym: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits) -> ProxyRun {
    drive_proxy_fragments(&[stream], pseudonym, hl, bl)
}

/// One-shot with the test limits and the test pseudonym.
pub fn ironhttp_proxy(stream: &[u8], cuts: &[usize]) -> ProxyRun {
    drive_proxy_split(stream, cuts, TEST_PSEUDONYM, &crate::ironhttp::TEST_LIMITS, &crate::request::TEST_BODY_LIMITS)
}
