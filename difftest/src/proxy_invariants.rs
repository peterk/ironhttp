//! M3 invariants P1-P7 on one client stream (`ProxyChecker::check`), shared by the offline
//! tests, the bulk runner (`--bulk-proxy`) and the `fuzz_proxy` target.
//!
//! P1 ironhttp proxy == `proxy_model` (output octets, status, consumed; one-shot: byte for
//!    byte; fragmented: the same heads and contents with canonical chunk spelling)
//! P2 no smuggling, empirically: the OUTPUT re-read by (a) ironhttp's own strict request
//!    reader, (b) httparse + a simple CL/chunked framer, (c) hyper, (d) nginx (if configured)
//!    yields exactly the forwarded requests with the same bodies
//! P3 fragmentation independence (status, heads, contents)
//! P4 idempotence: a second proxy (output limits by D-061, other pseudonym) forwards the same
//!    requests with the same bodies, adding only its own Via line
//! P5 after Rejected/Closed nothing is consumed or emitted; `idle()` exactly at the model's
//!    request boundaries
//! P6 output <= (8 + pseudonym length) x consumed after every step
//! P7 no panic; no NeedInput consuming nothing while a complete head, available
//!    Content-Length octets or a complete chunked body is in the input; waiting input below
//!    `wait_bound`

use crate::gen::Rng;
use crate::hyper_ref::HyperRef;
use crate::model::{diagnose_limited, incomplete_permitted, model_body, BodyDiag, ModelBodyLimits, ModelFraming, ModelLimits};
use crate::nginx_ref::Nginx;
use crate::proxy::{drive_proxy, drive_proxy_split, out_limits, ProxyRun, Status, SECOND_PSEUDONYM, TEST_PSEUDONYM};
use crate::proxy_model::{model_proxy, read_output, Forwarded, ProxyModel};
use crate::request::{pipeline, RequestVerdict};
use crate::{esc, esc_max, Verdict};

#[derive(Clone, Debug, Default)]
pub struct ProxyStats {
    pub inputs: u64,
    pub forwarded_requests: u64,
    pub status_need_input: u64,
    pub status_rejected: u64,
    pub status_closed: u64,
    pub rejected_after_forwarding: u64,
    pub excused_d017_head: u64,
    pub excused_d040_body: u64,
    pub splits: u64,
    pub steps: u64,
    pub second_hop: u64,
    pub reread_ironhttp: u64,
    pub reread_httparse: u64,
    pub reread_hyper: u64,
    pub reread_nginx: u64,
    /// P2: a reference REFUSED a forwarded request (stricter than ironhttp; not smuggling).
    pub reference_refusals: u64,
}

/// A P2 finding that is not a failure: a reference refused (4xx / error) a request the proxy
/// forwarded, and read nothing after it. (reference, group, example)
pub type Refusal = (&'static str, String, String);

pub struct ProxyChecker {
    pub hl: ModelLimits,
    pub bl: ModelBodyLimits,
}

/// What a reference made of the proxy output, per request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefReq {
    Done(Vec<u8>),
    /// Only the length is observable (hyper, nginx).
    DoneLen(usize),
    Partial,
    Refused(String),
}

/// (b): httparse for heads (no limits; 512 fields) + a simple framer: Transfer-Encoding whose
/// last element is `chunked` -> chunked (lenient: extensions ignored, trailers skipped);
/// otherwise Content-Length; otherwise no body.
pub fn httparse_frame(buf: &[u8]) -> Vec<RefReq> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < buf.len() {
        let mut hs = [httparse::EMPTY_HEADER; 512];
        let mut req = httparse::Request::new(&mut hs);
        let n = match req.parse(&buf[i..]) {
            Ok(httparse::Status::Complete(n)) => n,
            Ok(httparse::Status::Partial) => {
                out.push(RefReq::Partial);
                break;
            }
            Err(e) => {
                out.push(RefReq::Refused(format!("httparse: {}", e)));
                break;
            }
        };
        let mut te = None;
        let mut cl = None;
        for h in req.headers.iter() {
            if h.name.eq_ignore_ascii_case("transfer-encoding") {
                te = Some(h.value.to_vec());
            } else if h.name.eq_ignore_ascii_case("content-length") {
                cl = std::str::from_utf8(h.value).ok().and_then(|s| s.trim().parse::<usize>().ok());
            }
        }
        i += n;
        let chunked = te.map_or(false, |v| v.rsplit(|&b| b == b',').next().map_or(false, |l| l.trim_ascii().eq_ignore_ascii_case(b"chunked")));
        if chunked {
            let mut body = Vec::new();
            let mut done = false;
            loop {
                let Some(p) = buf[i..].windows(2).position(|w| w == b"\r\n") else { break };
                let line = &buf[i..i + p];
                let digits = line.split(|&b| b == b';').next().unwrap_or(b"");
                let Some(size) = std::str::from_utf8(digits).ok().and_then(|s| usize::from_str_radix(s.trim(), 16).ok()) else {
                    out.push(RefReq::Refused(format!("framer: bad chunk-size {}", esc(line))));
                    return out;
                };
                i += p + 2;
                if size == 0 {
                    // trailer lines until an empty line
                    loop {
                        let Some(p) = buf[i..].windows(2).position(|w| w == b"\r\n") else { break };
                        i += p + 2;
                        if p == 0 {
                            done = true;
                            break;
                        }
                    }
                    break;
                }
                if i + size + 2 > buf.len() {
                    i = buf.len();
                    break;
                }
                body.extend_from_slice(&buf[i..i + size]);
                i += size + 2;
            }
            if !done {
                out.push(RefReq::Partial);
                break;
            }
            out.push(RefReq::Done(body));
        } else if let Some(n) = cl {
            if i + n > buf.len() {
                out.push(RefReq::Partial);
                break;
            }
            out.push(RefReq::Done(buf[i..i + n].to_vec()));
            i += n;
        } else {
            out.push(RefReq::Done(Vec::new()));
        }
    }
    out
}

/// (a): ironhttp's own strict request reader (M2 driver) with limits `hl`.
pub fn ironhttp_frame(buf: &[u8], hl: &ModelLimits, bl: &ModelBodyLimits, max: usize) -> Vec<RefReq> {
    pipeline(buf, hl, bl, max)
        .into_iter()
        .map(|v| match v {
            RequestVerdict::Accept { body, .. } => RefReq::Done(body),
            RequestVerdict::Incomplete { .. } => RefReq::Partial,
            other => RefReq::Refused(format!("ironhttp: {}", other.describe())),
        })
        .collect()
}

/// (c): hyper as the server.
pub fn hyper_frame(h: &HyperRef, buf: &[u8]) -> (Vec<RefReq>, String) {
    let (bodies, note) = h.observe_bodies(buf);
    let mut v: Vec<RefReq> = bodies
        .into_iter()
        .map(|b| match b {
            Some(Ok((len, 0))) => RefReq::DoneLen(len),
            Some(Ok((len, t))) => RefReq::Refused(format!("hyper: {} octets with {} trailers", len, t)),
            Some(Err(true)) | None => RefReq::Partial,
            Some(Err(false)) => RefReq::Refused("hyper: body error".into()),
        })
        .collect();
    // A head hyper refused never reaches the service: visible only as one more (error) response.
    // Interim responses (hyper's automatic 100 Continue for `Expect: 100-continue`, D-105) are
    // not answers.
    let statuses: Vec<u16> = note
        .split(" -> ")
        .nth(1)
        .map(|s| s.split(' ').next().unwrap_or("").split(',').filter_map(|x| x.parse().ok()).filter(|c: &u16| *c >= 200).collect())
        .unwrap_or_default();
    if statuses.len() > v.len() {
        v.push(RefReq::Refused(format!("hyper: {}", note)));
    }
    (v, note)
}

/// (d): nginx (proxying front + echo back-end): every 2xx is one request with its length.
pub fn nginx_frame(n: &Nginx, buf: &[u8]) -> Result<Vec<RefReq>, String> {
    let rs = n.observe_bodies(buf)?;
    let mut v = Vec::new();
    for (status, len) in rs {
        if (200..300).contains(&status) {
            v.push(RefReq::DoneLen(len.unwrap_or(0)));
        } else {
            v.push(RefReq::Refused(format!("nginx: {}", status)));
            break;
        }
    }
    Ok(v)
}

/// Compare a reference's reading of the output with what the proxy forwarded.
/// Ok(None): same requests, same bodies. Ok(Some(refusal)): the reference refused request k
/// (stricter: not smuggling) after agreeing on everything before. Err: a real difference.
pub fn compare_reading(name: &'static str, got: &[RefReq], fwd: &[Forwarded]) -> Result<Option<String>, String> {
    let complete: Vec<&Forwarded> = fwd.iter().filter(|f| f.end.is_some()).collect();
    let partial = fwd.len() > complete.len();
    for (k, f) in complete.iter().enumerate() {
        let c = f.content();
        match got.get(k) {
            Some(RefReq::Done(b)) if *b == c => {}
            Some(RefReq::DoneLen(l)) if *l == c.len() => {}
            Some(RefReq::Refused(why)) => {
                return if k + 1 == got.len() {
                    Ok(Some(format!("refuses forwarded request {} ({})", k + 1, why)))
                } else {
                    Err(format!("{}: refused request {} but read {} more", name, k + 1, got.len() - k - 1))
                }
            }
            other => return Err(format!("{}: request {} of {}: expected body of {} octets, got {:?}", name, k + 1, complete.len(), c.len(), other.map(short))),
        }
    }
    let rest = &got[complete.len().min(got.len())..];
    match rest {
        [] => Ok(None),
        [RefReq::Partial] if partial => Ok(None),
        [RefReq::Refused(why)] if partial => Ok(Some(format!("refuses the partial last request ({})", why))),
        _ => Err(format!("{}: {} requests forwarded{} but the reference read {:?}", name, complete.len(), if partial { " (+1 partial)" } else { "" }, got.iter().map(short).collect::<Vec<_>>())),
    }
}

fn short(r: &RefReq) -> String {
    match r {
        RefReq::Done(b) => format!("done({})", b.len()),
        RefReq::DoneLen(l) => format!("done({})", l),
        RefReq::Partial => "partial".into(),
        RefReq::Refused(w) => format!("refused({})", w),
    }
}

/// Why a reference may have refused a forwarded request (for grouping): the shape of the
/// refused request's forwarded head. `r` is the text of `compare_reading`.
pub fn refusal_cause(r: &str, m: &ProxyModel) -> String {
    let k = r
        .strip_prefix("refuses forwarded request ")
        .and_then(|x| x.split(' ').next())
        .and_then(|x| x.parse::<usize>().ok())
        .map_or(m.forwarded.len(), |k| k);
    let Some(f) = m.forwarded.get(k.wrapping_sub(1)) else { return "?".into() };
    let lines = head_lines(&f.t.head);
    let method = lines[0].split(|&b| b == b' ').next().unwrap_or(b"");
    let mut why = Vec::new();
    if !method.iter().all(|b| b.is_ascii_uppercase() || *b == b'_') {
        why.push("method not [A-Z_]+");
    }
    if lines.iter().any(|l| l.len() > 8190) {
        why.push("line > 8 kB");
    }
    if lines.len() - 1 > 100 {
        why.push("> 100 fields");
    }
    if lines.iter().any(|l| l.len() >= 6 && l[..5].eq_ignore_ascii_case(b"host:") && l.contains(&b'\t')) {
        why.push("HTAB in Host");
    }
    if f.end.is_none() {
        why.push("partial last request (end of output inside the body)");
    }
    if why.is_empty() {
        format!("other: {}", esc_max(lines[0], 60))
    } else {
        why.join(", ")
    }
}

/// `head` with its framing line(s) (generated, lower case) removed: what a second hop keeps.
fn head_lines(h: &[u8]) -> Vec<&[u8]> {
    let body = &h[..h.len() - 4];
    body.split(|&b| b == b'\n').map(|l| l.strip_suffix(b"\r").unwrap_or(l)).collect()
}

impl ProxyChecker {
    pub fn new(hl: ModelLimits, bl: ModelBodyLimits) -> Self {
        ProxyChecker { hl, bl }
    }

    fn kf(&self) -> usize {
        8 + TEST_PSEUDONYM.len()
    }

    /// P1 on one run. `exact`: one-shot (output byte for byte).
    pub fn p1(&self, stream: &[u8], run: &ProxyRun, m: &ProxyModel, exact: bool) -> Result<Option<&'static str>, String> {
        let mut excuse = None;
        if run.status != m.status {
            let ok_head = run.status == Status::NeedInput && m.status == Status::Rejected && m.head_wait_ok && run.consumed == m.consumed_min;
            let ok_body = run.status == Status::NeedInput
                && m.status == Status::Rejected
                && m.body_wait_ok
                && run.consumed <= m.reject_at
                && stream.len() - run.consumed < self.bl.max_trailer_len;
            if ok_head {
                excuse = Some("D-017");
            } else if ok_body {
                excuse = Some("D-040");
            } else {
                return Err(format!("status {} (consumed {}), model {} (consumed {}..={}, {})", run.status.as_str(), run.consumed, m.status.as_str(), m.consumed_min, m.consumed_max, m.reason));
            }
        }
        if run.consumed < m.consumed_min || run.consumed > m.consumed_max {
            return Err(format!("consumed {} outside the model's {}..={} (status {})", run.consumed, m.consumed_min, m.consumed_max, run.status.as_str()));
        }
        if exact {
            if run.output != m.output {
                return Err(format!("output differs from the model:\n    got      {}\n    expected {}", esc_max(&run.output, 600), esc_max(&m.output, 600)));
            }
        } else {
            let got = read_output(&run.output, &m.forwarded).map_err(|e| format!("output structure: {}", e))?;
            if got.len() != m.forwarded.len() {
                return Err(format!("{} requests in the output, model forwards {}", got.len(), m.forwarded.len()));
            }
            for (k, ((c, done), f)) in got.iter().zip(&m.forwarded).enumerate() {
                let mc = f.content();
                if *done != f.end.is_some() || (*done && *c != mc) || (!*done && !mc.starts_with(c)) {
                    return Err(format!("request {}: content {} (complete {}) vs model {} (complete {})", k + 1, esc_max(c, 100), done, esc_max(&mc, 100), f.end.is_some()));
                }
                if !*done && matches!(f.t.framing, ModelFraming::Length(_)) && *c != mc {
                    return Err(format!("request {}: Content-Length body octets withheld: {} of {}", k + 1, c.len(), mc.len()));
                }
            }
        }
        Ok(excuse)
    }

    /// P5, P6, P7 on the step log.
    pub fn p567(&self, stream: &[u8], run: &ProxyRun, m: &ProxyModel) -> Result<(), String> {
        if !run.violations.is_empty() {
            return Err(format!("P7 step shape: {}", run.violations.join("; ")));
        }
        if let Some(a) = &run.after_stop {
            if a.consumed != 0 || a.emitted != 0 || a.status != Status::Closed {
                return Err(format!("P5: after {} a step on {} octets consumed {}, emitted {}, status {}", run.status.as_str(), a.input_len, a.consumed, a.emitted, a.status.as_str()));
            }
        } else if run.status != Status::NeedInput {
            return Err("P5: no probing step after the stop".into());
        }
        let wait_bound = self.hl.max_head_len.saturating_add(self.bl.max_trailer_len);
        for s in &run.log {
            let pos = s.at + s.consumed;
            let boundary = m.boundaries.contains(&pos);
            if s.idle != boundary {
                return Err(format!("P5: idle() = {} after a step ending at offset {}, model boundaries {:?}", s.idle, pos, m.boundaries));
            }
            if s.out_total > self.kf().saturating_mul(pos) {
                return Err(format!("P6: {} output octets for {} consumed", s.out_total, pos));
            }
            if s.status == Status::NeedInput && s.consumed == 0 && s.input_len > 0 {
                if s.input_len >= wait_bound {
                    return Err(format!("P7: waited on {} octets >= wait_bound {}", s.input_len, wait_bound));
                }
                let pending = &stream[s.at..s.at + s.input_len];
                if m.boundaries.contains(&s.at) {
                    let d = diagnose_limited(pending, &self.hl);
                    match d.verdict {
                        Verdict::Accept { .. } => return Err(format!("P7: waited at offset {} on a complete head ({} octets)", s.at, d.consumed)),
                        Verdict::Reject if !incomplete_permitted(pending, &self.hl) => return Err(format!("P7: waited at offset {} on a head the model rejects ({})", s.at, d.reason)),
                        _ => {}
                    }
                } else if let Some(f) = m.forwarded.iter().find(|f| f.body_start <= s.at && f.end.map_or(true, |e| s.at < e)) {
                    match f.t.framing {
                        ModelFraming::Chunked => {
                            if let BodyDiag::Accept { .. } = model_body(ModelFraming::Chunked, &stream[f.body_start..s.at + s.input_len], &self.bl) {
                                return Err(format!("P7: waited at offset {} although the chunked body is complete in the input", s.at));
                            }
                        }
                        _ => return Err(format!("P7: waited at offset {} on {} available Content-Length body octets", s.at, s.input_len)),
                    }
                } else {
                    return Err(format!("P7: waited at offset {}, which is neither a boundary nor inside a body", s.at));
                }
            }
        }
        Ok(())
    }

    /// P4: the output through a second proxy.
    pub fn p4(&self, first: &ProxyModel, output: &[u8]) -> Result<(), String> {
        let hl2 = out_limits(&self.hl, TEST_PSEUDONYM.len());
        let run2 = drive_proxy(output, SECOND_PSEUDONYM, &hl2, &self.bl);
        let m2 = model_proxy(output, &hl2, &self.bl, SECOND_PSEUDONYM);
        let c2 = ProxyChecker::new(hl2, self.bl);
        c2.p1(output, &run2, &m2, true).map_err(|e| format!("second hop P1: {}", e))?;
        c2.p567(output, &run2, &m2).map_err(|e| format!("second hop: {}", e))?;
        if run2.status != Status::NeedInput {
            return Err(format!("second hop {} ({}) on the first hop's output", run2.status.as_str(), m2.reason));
        }
        if m2.forwarded.len() != first.forwarded.len() || m2.complete() != first.complete() {
            return Err(format!("second hop forwards {} ({} complete), first {} ({} complete)", m2.forwarded.len(), m2.complete(), first.forwarded.len(), first.complete()));
        }
        let via2 = [&b"via: 1.1 "[..], SECOND_PSEUDONYM].concat();
        for (k, (a, b)) in first.forwarded.iter().zip(&m2.forwarded).enumerate() {
            if a.content() != b.content() || a.t.framing != b.t.framing {
                return Err(format!("second hop request {}: content/framing differs", k + 1));
            }
            let is_framing = |l: &&[u8]| l.starts_with(b"content-length: ") || l.starts_with(b"transfer-encoding: ");
            let la: Vec<&[u8]> = head_lines(&a.t.head).into_iter().filter(|l| !is_framing(l)).collect();
            let mut lb: Vec<&[u8]> = head_lines(&b.t.head).into_iter().filter(|l| !is_framing(l)).collect();
            if lb.last().map(|l| *l) != Some(&via2[..]) {
                return Err(format!("second hop request {}: last line is not its Via", k + 1));
            }
            lb.pop();
            if la != lb {
                return Err(format!("second hop request {}: head {} vs first hop {}", k + 1, esc(&b.t.head), esc(&a.t.head)));
            }
        }
        Ok(())
    }

    /// P2 on the one-shot output. Returns refusals by stricter references.
    pub fn p2(&self, m: &ProxyModel, output: &[u8], hyper: Option<&HyperRef>, nginx: Option<&Nginx>, stats: &mut ProxyStats) -> Result<Vec<Refusal>, String> {
        let mut refusals = Vec::new();
        let n = m.forwarded.len() + 2;
        let hl2 = out_limits(&self.hl, TEST_PSEUDONYM.len());
        stats.reread_ironhttp += 1;
        if let Some(r) = compare_reading("ironhttp", &ironhttp_frame(output, &hl2, &self.bl, n), &m.forwarded)? {
            return Err(format!("ironhttp reader {}", r));
        }
        stats.reread_httparse += 1;
        if let Some(r) = compare_reading("httparse+framer", &httparse_frame(output), &m.forwarded)? {
            return Err(format!("httparse+framer {}", r));
        }
        if let Some(h) = hyper {
            stats.reread_hyper += 1;
            let (got, note) = hyper_frame(h, output);
            if let Some(r) = compare_reading("hyper", &got, &m.forwarded).map_err(|e| format!("{} [{}]", e, note))? {
                refusals.push(("hyper", format!("{} - {}", refusal_cause(&r, m), r), esc_max(output, 300)));
            }
        }
        if let Some(ng) = nginx {
            stats.reread_nginx += 1;
            let got = nginx_frame(ng, output)?;
            if let Some(r) = compare_reading("nginx", &got, &m.forwarded)? {
                refusals.push(("nginx", format!("{} - {}", refusal_cause(&r, m), r), esc_max(output, 300)));
            }
        }
        stats.reference_refusals += refusals.len() as u64;
        Ok(refusals)
    }

    /// Everything on one stream. `refs`: references for P2 (hyper / nginx), None = offline
    /// readers (a), (b) only.
    pub fn check(&self, stream: &[u8], seed: u64, stats: &mut ProxyStats, hyper: Option<&HyperRef>, nginx: Option<&Nginx>) -> Result<Vec<Refusal>, String> {
        let fail = |what: &str, detail: String| {
            Err(format!("{} VIOLATED (limits {:?} {:?}): {}\n  input ({} bytes): {}", what, self.hl, self.bl, detail, stream.len(), esc_max(stream, 800)))
        };
        stats.inputs += 1;
        let m = model_proxy(stream, &self.hl, &self.bl, TEST_PSEUDONYM);
        let one = drive_proxy(stream, TEST_PSEUDONYM, &self.hl, &self.bl);
        stats.steps += one.log.len() as u64;
        match one.status {
            Status::NeedInput => stats.status_need_input += 1,
            Status::Rejected => stats.status_rejected += 1,
            Status::Closed => stats.status_closed += 1,
        }
        if one.status == Status::Rejected && !one.output.is_empty() {
            stats.rejected_after_forwarding += 1;
        }
        stats.forwarded_requests += m.complete() as u64;
        match self.p1(stream, &one, &m, true) {
            Ok(None) => {}
            Ok(Some("D-017")) => stats.excused_d017_head += 1,
            Ok(Some(_)) => stats.excused_d040_body += 1,
            Err(e) => return fail("P1", e),
        }
        if let Err(e) = self.p567(stream, &one, &m) {
            return fail("P5-P7", e);
        }

        // P3
        let mut rng = Rng::new(seed ^ 0x9e37_79b9_7f4a_7c15);
        let n = stream.len();
        let mut splits: Vec<Vec<usize>> = Vec::new();
        if n > 1 {
            for k in 1..=3 {
                splits.push((0..k).map(|_| 1 + rng.below(n - 1)).collect());
            }
            let mut around = Vec::new();
            for f in &m.forwarded {
                around.extend([f.start + 1, f.body_start.saturating_sub(1), f.body_start, f.body_start + 1]);
                if let Some(e) = f.end {
                    around.extend([e.saturating_sub(1), e, e + 1]);
                }
            }
            if !around.is_empty() {
                splits.push(around);
            }
            if n <= 400 && seed % 8 == 0 {
                splits.push((1..n).collect());
            }
        }
        for cuts in &splits {
            stats.splits += 1;
            let f = drive_proxy_split(stream, cuts, TEST_PSEUDONYM, &self.hl, &self.bl);
            let what = if cuts.len() > 12 { "every octet".to_string() } else { format!("{:?}", cuts) };
            if let Err(e) = self.p1(stream, &f, &m, false) {
                return fail("P3/P1", format!("cuts {}: {}", what, e));
            }
            if let Err(e) = self.p567(stream, &f, &m) {
                return fail("P3/P5-P7", format!("cuts {}: {}", what, e));
            }
            if f.status != one.status {
                return fail("P3", format!("cuts {}: status {} vs one-shot {}", what, f.status.as_str(), one.status.as_str()));
            }
        }

        // P4
        if !one.output.is_empty() {
            stats.second_hop += 1;
            if let Err(e) = self.p4(&m, &one.output) {
                return fail("P4", format!("{}\n  first-hop output: {}", e, esc_max(&one.output, 600)));
            }
        }

        // P2
        if !one.output.is_empty() {
            match self.p2(&m, &one.output, hyper, nginx, stats) {
                Ok(r) => return Ok(r),
                Err(e) => return fail("P2 (SMUGGLING CHECK)", format!("{}\n  proxy output: {}", e, esc_max(&one.output, 800))),
            }
        }
        Ok(Vec::new())
    }
}
