//! M4 runners: response-head differential (ironhttp vs model vs httparse vs hyper client),
//! response framing differential through the connection core (ironhttp vs model vs hyper
//! client), and the connection property check on random client / upstream streams.
//!
//! UNVERIFIED TEST CODE.

use std::collections::BTreeMap;

use ironhttp_core::conn::resp_head::RespHeadParser;
use ironhttp_core::spec::conn_contract::{ResponseHeadParser, ResponseParseResult};

use crate::conn::{ConnLimits, Harness, PSEUDONYM, TEST_CONN, TINY_CONN};
use crate::gen::Rng;
use crate::model::{model_body, BodyDiag, ModelBodyLimits, ModelFraming, ModelLimits};
use crate::request::{core_limits, fragments};
use crate::resp_gen;
use crate::resp_model::{self, error_response, model_answer, model_resp_head, read_client, AnswerEnd, AnswerModel, RespCfg, RespHead, RespVerdict};
use crate::resp_ref::{httparse_response, HyperClient, HyperResp, RefResp};
use crate::{esc_max, proxy_model};

pub fn resp_cfg(l: &ConnLimits) -> RespCfg<'static> {
    RespCfg { head_limits: l.resp_head, body_limits: l.resp_body, max_interim: l.max_interim, pseudonym: PSEUDONYM }
}

// ------------------------------------------------------------------ ironhttp response head

pub fn ironhttp_resp_head(buf: &[u8], l: &ModelLimits) -> RespVerdict {
    match RespHeadParser::parse_response_head(buf, &core_limits(l)) {
        ResponseParseResult::Complete { head, consumed } => {
            let s = |sp: &ironhttp_core::parse::types::Span| buf[sp.start..sp.end].to_vec();
            RespVerdict::Complete {
                head: RespHead { status: head.status, reason: s(&head.reason), fields: head.fields.iter().map(|f| (s(&f.name), s(&f.value))).collect() },
                consumed,
            }
        }
        ResponseParseResult::Incomplete => RespVerdict::Incomplete { hopeless: None },
        ResponseParseResult::Reject => RespVerdict::Reject(""),
    }
}

/// Head-level invariants (H1-H3) on one input under one limit set. Returns violations.
pub fn check_head(buf: &[u8], l: &ModelLimits) -> Vec<String> {
    let mut v = Vec::new();
    let ih = ironhttp_resp_head(buf, l);
    let mh = model_resp_head(buf, l);
    // H2: ironhttp == model (Incomplete vs Incomplete ignores the hopeless label; D-100)
    let same = match (&ih, &mh) {
        (RespVerdict::Complete { head: a, consumed: x }, RespVerdict::Complete { head: b, consumed: y }) => a == b && x == y,
        (RespVerdict::Incomplete { .. }, RespVerdict::Incomplete { .. }) => true,
        (RespVerdict::Reject(_), RespVerdict::Reject(_)) => true,
        _ => false,
    };
    if !same {
        v.push(format!("H2 ironhttp {:?} != model {:?}", ih, mh));
    }
    // H1: Complete => httparse Complete with the identical head
    if let RespVerdict::Complete { head, consumed } = &ih {
        match httparse_response(buf) {
            RefResp::Complete { head: h2, consumed: c2 } => {
                let reason_ok = h2.reason == head.reason || std::str::from_utf8(&head.reason).is_err();
                if h2.status != head.status || h2.fields != head.fields || c2 != *consumed || !reason_ok {
                    v.push(format!("H1 ironhttp {:?}/{} vs httparse {:?}/{}", head, consumed, h2, c2));
                }
            }
            o => {
                if head.fields.len() <= 128 {
                    v.push(format!("H1 ironhttp Complete, httparse {:?}", o))
                }
            }
        }
    }
    // H3: streaming
    let mut cuts: Vec<usize> = vec![0, buf.len() / 2, buf.len().saturating_sub(1)];
    if let Some(p) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
        cuts.extend([p + 3, p + 4, p + 5]);
    }
    for c in cuts {
        if c > buf.len() {
            continue;
        }
        let pv = ironhttp_resp_head(&buf[..c], l);
        let ok = match (&pv, &ih) {
            (RespVerdict::Incomplete { .. }, _) => true,
            (RespVerdict::Reject(_), RespVerdict::Reject(_)) => true,
            (RespVerdict::Complete { head: a, consumed: x }, RespVerdict::Complete { head: b, consumed: y }) => a == b && x == y,
            _ => false,
        };
        if !ok {
            v.push(format!("H3 prefix {} gives {:?}, whole gives {:?}", c, pv, ih));
        }
    }
    v
}

// ------------------------------------------------------------------ one exchange through Conn

/// Drive one exchange: the client sends `request`, the upstream answers `up` (cut at `cuts`),
/// then (if `eos`) ends. Returns the harness (its `co` is the client output).
pub fn drive_exchange(request: &[u8], up: &[u8], cuts: &[usize], eos: bool, l: &ConnLimits) -> Harness {
    let mut h = Harness::new(l);
    h.client(request);
    for f in fragments(up, cuts) {
        if h.closed {
            break;
        }
        h.upstream(f);
    }
    if eos && !h.closed {
        h.upstream_eof();
    }
    h.probe_after_close();
    h
}

/// Expected close after the exchange, from the model.
fn model_closes(m: &AnswerModel, up_len: usize, eos: bool) -> bool {
    match &m.end {
        AnswerEnd::Complete { closes } => *closes || m.consumed < up_len || eos,
        AnswerEnd::Wait { .. } => eos,
        AnswerEnd::Bad502(_) | AnswerEnd::Abort(_) => true,
    }
}

/// Compare one exchange (one-shot and fragmented) with the model. Returns violations.
pub fn check_exchange(method: &[u8], close: bool, up: &[u8], eos: bool, cuts: &[usize], l: &ConnLimits) -> (Vec<String>, AnswerModel, Harness) {
    let mut v = Vec::new();
    let req = resp_gen::request_for(method, close);
    let cfg = resp_cfg(l);
    let m = model_answer(up, method, close, &cfg, eos);
    let h = drive_exchange(&req, up, &[], eos, l);
    v.extend(h.violations.iter().map(|x| format!("one-shot harness: {}", x)));
    let exact = match (&m.end, m.fin.as_ref().map(|f| f.1)) {
        (AnswerEnd::Abort(_), _) => false,
        (AnswerEnd::Wait { .. }, Some(resp_model::RespFraming::Chunked)) => false,
        _ => true,
    };
    if exact {
        if h.co != m.out {
            v.push(format!("one-shot client output differs from model ({:?}):\n  ironhttp {}\n  model    {}", m.end, esc_max(&h.co, 600), esc_max(&m.out, 600)));
        }
    } else {
        v.extend(check_loose(&h.co, &m, method, "one-shot"));
    }
    let want_close = model_closes(&m, up.len(), eos);
    if h.closed != want_close {
        v.push(format!("one-shot: closed={} but model says {} ({:?}, consumed {} of {})", h.closed, want_close, m.end, m.consumed, up.len()));
    }
    if let AnswerEnd::Complete { .. } = m.end {
        if h.ui != m.consumed.min(up.len()) && !(h.closed && h.ui == m.consumed) {
            v.push(format!("one-shot: consumed {} upstream octets, model {}", h.ui, m.consumed));
        }
    }
    // fragmented: same heads, same content (pieces may differ)
    if !cuts.is_empty() {
        let hf = drive_exchange(&req, up, cuts, eos, l);
        v.extend(hf.violations.iter().map(|x| format!("fragmented {:?}: harness: {}", cuts, x)));
        v.extend(check_loose(&hf.co, &m, method, &format!("fragmented {:?}", cuts)));
        if hf.closed != want_close {
            v.push(format!("fragmented {:?}: closed={} but model says {}", cuts, hf.closed, want_close));
        }
    }
    (v, m, h)
}

/// Fragmentation-independent comparison: interims and final head exact, content equal (or a
/// prefix for an unfinished / aborted body), chunks canonical.
fn check_loose(co: &[u8], m: &AnswerModel, method: &[u8], what: &str) -> Vec<String> {
    let mut v = Vec::new();
    let r = match read_client(co, &[method.to_vec()]) {
        Ok(r) => r,
        Err(e) => return vec![format!("{}: strict client cannot read the output: {} :: {}", what, e, esc_max(co, 400))],
    };
    match &m.end {
        AnswerEnd::Bad502(_) => {
            if !co.ends_with(&error_response(502)) || r.answers.len() != 1 {
                v.push(format!("{}: expected 502, got {}", what, esc_max(co, 300)));
            }
        }
        _ => {
            let Some(a) = r.answers.first() else {
                if !m.fin_out.is_empty() {
                    v.push(format!("{}: no answer read, model forwards {}", what, esc_max(&m.fin_out, 200)));
                }
                return v;
            };
            if a.head_bytes != m.fin_out {
                v.push(format!("{}: final head {} vs model {}", what, esc_max(&a.head_bytes, 300), esc_max(&m.fin_out, 300)));
            }
            let complete_expected = matches!(m.end, AnswerEnd::Complete { .. });
            if complete_expected {
                if !a.complete || a.content != m.content {
                    v.push(format!("{}: content {} (complete {}) vs model {}", what, esc_max(&a.content, 200), a.complete, esc_max(&m.content, 200)));
                }
            } else if a.complete && !m.fin.as_ref().map_or(false, |f| f.1 == resp_model::RespFraming::NoBody) {
                v.push(format!("{}: client reads a COMPLETE response but the model says {:?}", what, m.end));
            } else if !m.content.starts_with(&a.content) {
                v.push(format!("{}: partial content {} is not a prefix of {}", what, esc_max(&a.content, 200), esc_max(&m.content, 200)));
            }
            if !a.canonical {
                v.push(format!("{}: chunks not canonical", what));
            }
        }
    }
    v
}

// ------------------------------------------------------------------ what went upstream

#[derive(Clone, Debug)]
pub struct UpReq {
    pub method: Vec<u8>,
    pub head: Vec<u8>,
    pub complete: bool,
}

/// Read the octets the proxy wrote toward the upstream with httparse (default config) and a
/// plain CL / chunked framer. Every head must parse, be HTTP/1.1, end with exactly one
/// `via: 1.1 ironhttp` line and carry at most one framing field. Only the last request may be
/// incomplete (its body cut).
pub fn read_upstream(uo: &[u8]) -> Result<Vec<UpReq>, String> {
    let big = ModelBodyLimits { max_content_length: u64::MAX, max_trailer_len: usize::MAX / 4, max_trailer_fields: usize::MAX };
    let mut out = Vec::new();
    let mut at = 0;
    while at < uo.len() {
        let mut hs = vec![httparse::EMPTY_HEADER; 256];
        let mut r = httparse::Request::new(&mut hs);
        let n = match r.parse(&uo[at..]) {
            Ok(httparse::Status::Complete(n)) => n,
            Ok(httparse::Status::Partial) => return Err(format!("request {}: partial head written upstream", out.len())),
            Err(e) => return Err(format!("request {}: httparse {:?} on {}", out.len(), e, esc_max(&uo[at..], 200))),
        };
        if r.version != Some(1) {
            return Err("not HTTP/1.1".into());
        }
        let method = r.method.unwrap_or("").as_bytes().to_vec();
        let last = r.headers.last().ok_or("no fields")?;
        if !last.name.eq_ignore_ascii_case("via") || last.value != b"1.1 ironhttp" {
            return Err(format!("request {}: last field is not our Via", out.len()));
        }
        let cl: Vec<&[u8]> = r.headers.iter().filter(|h| h.name.eq_ignore_ascii_case("content-length")).map(|h| h.value).collect();
        let te: Vec<&[u8]> = r.headers.iter().filter(|h| h.name.eq_ignore_ascii_case("transfer-encoding")).map(|h| h.value).collect();
        let head = uo[at..at + n].to_vec();
        at += n;
        let complete = match (cl.len(), te.len()) {
            (0, 0) => true,
            (1, 0) => {
                let len: usize = std::str::from_utf8(cl[0]).ok().and_then(|s| s.parse().ok()).ok_or("bad content-length")?;
                if uo.len() - at < len {
                    at = uo.len();
                    false
                } else {
                    at += len;
                    true
                }
            }
            (0, 1) if te[0] == b"chunked" => match model_body(ModelFraming::Chunked, &uo[at..], &big) {
                BodyDiag::Accept { consumed, .. } => {
                    at += consumed;
                    true
                }
                BodyDiag::Incomplete => {
                    at = uo.len();
                    false
                }
                BodyDiag::Reject { reason, .. } => return Err(format!("request {}: chunked body: {}", out.len(), reason)),
            },
            _ => return Err(format!("request {}: framing fields CL {} TE {}", out.len(), cl.len(), te.len())),
        };
        out.push(UpReq { method, head, complete });
        if !complete && at < uo.len() {
            return Err("octets after an incomplete request".into());
        }
    }
    Ok(out)
}

// ------------------------------------------------------------------ the connection property

#[derive(Default, Debug, Clone)]
pub struct ConnStats {
    pub runs: usize,
    pub requests_forwarded: usize,
    pub answers_read: usize,
    pub errors_400: usize,
    pub errors_502: usize,
    pub aborted: usize,
    /// Runs in which at least two complete answers were forwarded (keep-alive exercised).
    pub keepalive_runs: usize,
    pub steps: usize,
}

/// One random connection: client stream from the M3 generator, upstream answers generated per
/// request the M3 model forwards, both cut at random points, released in a random order that
/// a real network allows (an answer only after its request head was forwarded; 3 % of runs
/// release one early = unsolicited / pre-request data), ends of stream at the end.
pub fn conn_property(seed: u64, l: &ConnLimits, stats: &mut ConnStats) -> Result<(), String> {
    let mut rng = Rng::new(seed ^ 0x5be0_cd19_137e_2179);
    let (client, cdesc) = crate::gen_proxy::bulk_proxy_stream(seed);
    let pm = proxy_model::model_proxy(&client, &l.req_head, &l.req_body, PSEUDONYM);
    let mut answers: Vec<Vec<u8>> = Vec::new();
    let mut adesc = Vec::new();
    for f in &pm.forwarded {
        let method = f.t.head.split(|&b| b == b' ').next().unwrap_or(b"GET").to_vec();
        let mut what = Vec::new();
        let mut a = resp_gen::answer(&mut rng, &method, &mut what);
        if rng.chance(15) {
            let (name, mf) = resp_gen::RESP_MUTATIONS[rng.below(resp_gen::RESP_MUTATIONS.len())];
            if mf(&mut rng, &mut a) {
                what.push(format!("mut[{}]", name));
            }
        }
        adesc.push(what.join("+"));
        answers.push(a);
    }
    let up_stream: Vec<u8> = answers.concat();
    let early = rng.chance(3);
    let ccuts: Vec<usize> = (0..rng.below(4)).map(|_| rng.below(client.len() + 1)).collect();
    let cfrags: Vec<Vec<u8>> = fragments(&client, &ccuts).into_iter().map(|f| f.to_vec()).collect();
    let mut ufrags: Vec<Vec<Vec<u8>>> = Vec::new();
    for a in &answers {
        let cuts: Vec<usize> = (0..rng.below(3)).map(|_| rng.below(a.len() + 1)).collect();
        ufrags.push(fragments(a, &cuts).into_iter().map(|f| f.to_vec()).collect());
    }
    let mut h = Harness::new(l);
    let (mut ci, mut ai, mut fi) = (0usize, 0usize, 0usize);
    let mut delivered_up = 0usize;
    loop {
        if h.closed {
            break;
        }
        let heads_up = count_heads(&h.uo);
        let up_ready = ai < ufrags.len() && (heads_up > ai || (early && ai == 0));
        let cl_ready = ci < cfrags.len();
        if !up_ready && !cl_ready {
            break;
        }
        if up_ready && (!cl_ready || rng.chance(50)) {
            let f = &ufrags[ai][fi];
            delivered_up += f.len();
            h.upstream(f);
            fi += 1;
            if fi == ufrags[ai].len() {
                ai += 1;
                fi = 0;
            }
        } else {
            h.client(&cfrags[ci]);
            ci += 1;
        }
    }
    let ueof_first = rng.chance(50);
    if !h.closed {
        if ueof_first {
            h.upstream_eof();
            h.client_eof();
        } else {
            h.client_eof();
            h.upstream_eof();
        }
    }
    let closed = h.closed;
    h.probe_after_close();
    stats.runs += 1;
    stats.steps += h.log.len();
    let ctx = || format!("seed {} client [{}] {} answers [{}] up {}", seed, cdesc, esc_max(&client, 300), adesc.join(" | "), esc_max(&up_stream, 300));
    if !h.violations.is_empty() {
        return Err(format!("harness: {:?}\n{}", h.violations, ctx()));
    }
    if !closed {
        return Err(format!("not closed after both ends of stream\n{}", ctx()));
    }
    // upstream side
    let ups = read_upstream(&h.uo).map_err(|e| format!("upstream output: {}\n{}", e, ctx()))?;
    for (i, u) in ups.iter().enumerate() {
        match pm.forwarded.get(i) {
            Some(f) if f.t.head == u.head => {}
            _ => return Err(format!("upstream request {} head differs from the M3 model\n{}", i, ctx())),
        }
    }
    stats.requests_forwarded += ups.len();
    // client side
    let methods: Vec<Vec<u8>> = ups.iter().map(|u| u.method.clone()).collect();
    let r = read_client(&h.co, &methods).map_err(|e| format!("client output unreadable: {}\n  co {}\n{}", e, esc_max(&h.co, 600), ctx()))?;
    if r.leftover != 0 {
        return Err(format!("client output ends inside a head\n{}", ctx()));
    }
    let e400 = error_response(400);
    let e417 = error_response(417);
    let e502 = error_response(502);
    let n = ups.len();
    let cfg = resp_cfg(l);
    // The model reads every upstream octet that was delivered (a 502 consumes nothing).
    let up_consumed = &up_stream[..delivered_up];
    let eos_at_end = h.ueof_sent;
    let mut off = 0usize;
    if r.answers.iter().filter(|a| a.complete && a.head_bytes != e400 && a.head_bytes != e417 && a.head_bytes != e502).count() >= 2 {
        stats.keepalive_runs += 1;
    }
    for (j, a) in r.answers.iter().enumerate() {
        let last = j + 1 == r.answers.len();
        let full: Vec<u8> = a.head_bytes.clone();
        if full == e417 {
            // D-105: only for the refused head right after the last complete answer.
            if !(last && j == n && a.interims.is_empty() && pm.expect_417) {
                return Err(format!("417 as answer {} of {} forwarded (model expect_417 {}) - D-105\n{}", j, n, pm.expect_417, ctx()));
            }
            continue;
        }
        if full == e400 {
            stats.errors_400 += 1;
            if j == n && pm.expect_417 {
                return Err(format!("400 for a refused head with an unacceptable Expect (417 required, D-105)\n{}", ctx()));
            }
            // D-094: for a request never forwarded (j == n) nothing precedes it; for the request
            // whose body is refused while in progress (j == n-1, incomplete upstream) the
            // interim heads already forwarded for it may precede it (current_ok).
            let ok = last && ((j == n && a.interims.is_empty()) || (j + 1 == n && !ups[j].complete));
            if !ok {
                return Err(format!("400 as answer {} of {} forwarded (last request complete: {:?}) - D-094\n{}", j, n, ups.last().map(|u| u.complete), ctx()));
            }
            continue;
        }
        if j >= n {
            return Err(format!("answer {} but only {} requests forwarded\n{}", j, n, ctx()));
        }
        let m = model_answer(&up_consumed[off.min(up_consumed.len())..], &methods[j], pm.forwarded[j].t.closes(), &cfg, eos_at_end);
        if full == e502 {
            stats.errors_502 += 1;
            if !last || j + 1 != n || !matches!(m.end, AnswerEnd::Bad502(_)) {
                return Err(format!("502 as answer {} (model {:?})\n{}", j, m.end, ctx()));
            }
            continue;
        }
        let interims: Vec<Vec<u8>> = m.interims.iter().map(|ih| resp_model::forward_head(ih, resp_model::RespFraming::NoBody, false, PSEUDONYM)).collect();
        if a.interims != interims || (!a.head_bytes.is_empty() && a.head_bytes != m.fin_out) {
            return Err(format!("answer {}: heads differ from the model\n  read {} / {}\n  model {}\n{}", j, a.interims.iter().map(|x| esc_max(x, 100)).collect::<Vec<_>>().join(","), esc_max(&a.head_bytes, 300), esc_max(&m.out, 300), ctx()));
        }
        if a.complete {
            if !matches!(m.end, AnswerEnd::Complete { .. }) || a.content != m.content {
                return Err(format!("answer {}: complete with content {} but model {:?} content {}\n{}", j, esc_max(&a.content, 200), m.end, esc_max(&m.content, 200), ctx()));
            }
            if !a.canonical {
                return Err(format!("answer {}: chunks not canonical\n{}", j, ctx()));
            }
            stats.answers_read += 1;
            if !last {
                let AnswerEnd::Complete { closes } = m.end else { unreachable!() };
                let announced = a.head_bytes.windows(19).any(|w| w == b"connection: close\r\n");
                if closes || announced {
                    return Err(format!("answer {} closes (D-085) but answer {} follows\n{}", j, j + 1, ctx()));
                }
            }
            off += m.consumed;
        } else {
            stats.aborted += 1;
            if !last || !m.content.starts_with(&a.content) {
                return Err(format!("answer {}: incomplete, content not a prefix of the model's\n{}", j, ctx()));
            }
        }
    }
    Ok(())
}

/// Number of request heads written upstream so far (heads end with our Via line + CRLF CRLF).
fn count_heads(uo: &[u8]) -> usize {
    match read_upstream(uo) {
        Ok(v) => v.len(),
        Err(_) => usize::MAX,
    }
}

// ------------------------------------------------------------------ bulk runner + triage

pub struct Triage {
    /// (reference, class, group) -> (count, examples)
    pub groups: BTreeMap<(String, String, String), (usize, Vec<String>)>,
    pub examples: usize,
}

impl Triage {
    pub fn new() -> Self {
        Triage { groups: BTreeMap::new(), examples: 3 }
    }
    pub fn add(&mut self, r: &str, class: &str, group: &str, example: String) {
        let e = self.groups.entry((r.to_string(), class.to_string(), group.to_string())).or_insert((0, Vec::new()));
        e.0 += 1;
        if e.1.len() < self.examples {
            e.1.push(example);
        }
    }
    pub fn print(&self) {
        println!("| Reference | Class | Count | Group | Examples |");
        println!("|---|---|---|---|---|");
        for ((r, c, g), (n, ex)) in &self.groups {
            println!("| {} | {} | {} | {} | {} |", r, c, n, g, ex.join("; "));
        }
    }
    pub fn unexplained(&self) -> usize {
        self.groups.iter().filter(|((_, c, _), _)| c.starts_with("BUG?") || c.starts_with("SPEC?")).map(|(_, (n, _))| n).sum()
    }
}

impl Default for Triage {
    fn default() -> Self {
        Self::new()
    }
}

fn label_of(v: &RespVerdict) -> Option<&'static str> {
    match v {
        RespVerdict::Reject(r) => Some(r),
        RespVerdict::Incomplete { hopeless } => *hopeless,
        _ => None,
    }
}

/// Head-level triage of one input: ironhttp vs httparse and vs hyper's acceptance of the head.
pub fn triage_head(t: &mut Triage, buf: &[u8], ex: &str, hy: Option<&HyperResp>) {
    let l = &TEST_CONN.resp_head;
    let ih = ironhttp_resp_head(buf, l);
    let mh = model_resp_head(buf, l);
    let label = label_of(&mh).unwrap_or("(model accepts)");
    let hp = httparse_response(buf);
    let class_for = |ik: &str, rk: &str| -> (String, String) {
        match (ik, rk) {
            ("REJ", "ACC") | ("INC", "ACC") => {
                if label.starts_with("D-") {
                    ("spec-decision".into(), format!("reference accepts, ironhttp {}: {}", if ik == "REJ" { "rejects" } else { "waits (D-100)" }, label))
                } else {
                    ("BUG?".into(), format!("reference accepts, ironhttp {} and the model has no rule", ik))
                }
            }
            ("INC", "REJ") => ("spec-decision".into(), format!("reference rejects, ironhttp waits for CRLF CRLF / the limit (D-100, D-017): {}", label)),
            ("REJ", "INC") => ("spec-decision".into(), format!("reference waits, ironhttp rejects: {}", label)),
            ("ACC", _) => ("BUG?".into(), format!("ironhttp accepts, reference {}", rk)),
            _ => ("?".into(), format!("{} vs {}", ik, rk)),
        }
    };
    let ik = ih.kind();
    if ik != hp.kind() {
        let (c, g) = class_for(ik, hp.kind());
        let g = if let RefResp::Reject(e) = &hp { format!("{} [httparse {}]", g, e) } else { g };
        t.add("httparse", &c, &g, ex.to_string());
    } else if let (RespVerdict::Complete { head, .. }, RefResp::Complete { head: h2, .. }) = (&ih, &hp) {
        if h2.reason.starts_with(b"[HTTP/1.0]") || h2.status != head.status || h2.fields != head.fields {
            t.add("httparse", "BUG?", "both accept, different head", ex.to_string());
        }
    }
    let first_is_interim = matches!(&ih, RespVerdict::Complete { head, .. } if head.status < 200);
    if let (Some(hy), false) = (hy, first_is_interim) {
        // hyper reads the head and then the body; for the head comparison an Accept with a body
        // error still accepted the head.
        let rk = match hy {
            HyperResp::Accept { .. } => "ACC",
            HyperResp::Reject(_) => "REJ",
            HyperResp::Incomplete => "INC",
            HyperResp::Timeout => "TIMEOUT",
        };
        if rk != ik && rk != "TIMEOUT" {
            let (c, g) = class_for(ik, rk);
            let g = if let HyperResp::Reject(e) = hy { format!("{} [hyper: {}]", g, e) } else { g };
            // hyper refuses more than the head grammar (framing): reference-quirk when ironhttp
            // accepted the head and hyper failed on framing / version.
            let c = if ik == "ACC" && rk == "REJ" { "reference-quirk".to_string() } else { c };
            t.add("hyper(head)", &c, &g, ex.to_string());
        }
    }
    let _ = mh;
}

/// Framing-level triage: what reaches the client through ironhttp vs what hyper's client reads.
pub fn triage_framing(t: &mut Triage, m: &AnswerModel, h: &Harness, hy: &HyperResp, ex: &str) {
    let label: String = match &m.end {
        AnswerEnd::Bad502(r) | AnswerEnd::Abort(r) => r.to_string(),
        AnswerEnd::Wait { hopeless: Some(r) } => r.to_string(),
        _ => String::new(),
    };
    let iron = match &m.end {
        AnswerEnd::Complete { .. } => "forward",
        AnswerEnd::Bad502(_) => "502",
        AnswerEnd::Abort(_) => "abort",
        AnswerEnd::Wait { .. } => "wait",
    };
    let _ = h;
    match hy {
        HyperResp::Accept { status, body: Ok(b), .. } => {
            let fin = m.fin.as_ref();
            if iron == "forward" {
                let st = fin.map(|f| f.0.status).unwrap_or(0);
                if st != *status {
                    t.add("hyper(framing)", "BUG?", &format!("both complete, status {} vs hyper {}", st, status), ex.to_string());
                } else if *b != m.content {
                    let class = if m.consumed < usize::MAX && fin.map_or(false, |f| f.1 == resp_model::RespFraming::UntilClose) { "reference-quirk" } else { "BUG?" };
                    t.add("hyper(framing)", class, &format!("both complete, DIFFERENT CONTENT ({:?} framing)", fin.map(|f| f.1)), ex.to_string());
                }
            } else if label.starts_with("D-") {
                t.add("hyper(framing)", "spec-decision", &format!("hyper reads a complete response, ironhttp {}: {}", iron, label), ex.to_string());
            } else {
                t.add("hyper(framing)", "BUG?", &format!("hyper reads a complete response, ironhttp {} without a rule", iron), ex.to_string());
            }
        }
        HyperResp::Accept { body: Err(e), .. } => {
            if iron == "forward" {
                t.add("hyper(framing)", "reference-quirk", &format!("ironhttp forwards a complete response, hyper body error: {}", e), ex.to_string());
            }
        }
        HyperResp::Reject(e) => {
            if iron == "forward" {
                t.add("hyper(framing)", "reference-quirk", &format!("ironhttp forwards, hyper refuses: {}", e), ex.to_string());
            }
        }
        HyperResp::Incomplete => {
            if iron == "forward" {
                t.add("hyper(framing)", "BUG?", "ironhttp forwards, hyper: incomplete", ex.to_string());
            }
        }
        HyperResp::Timeout => t.add("hyper(framing)", "harness", "hyper timed out", ex.to_string()),
    }
}

/// `--bulk-responses N`: head invariants H1-H3 (both limit sets), exchange vs model (one-shot
/// exact, fragmented), hyper / httparse triage. Returns true when nothing unexplained.
pub fn run_bulk_responses(n: u64, seed0: u64, verbose: bool, with_hyper: bool) -> bool {
    let hyper = HyperClient::new();
    let mut t = Triage::new();
    let mut violations = 0usize;
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for seed in seed0..seed0 + n {
        let (method, close, up, what) = resp_gen::bulk_response(seed);
        let ex = format!("seed {} [{}]", seed, what);
        let mut v = Vec::new();
        v.extend(check_head(&up, &TEST_CONN.resp_head).into_iter().map(|x| format!("TEST {}", x)));
        v.extend(check_head(&up, &TINY_CONN.resp_head).into_iter().map(|x| format!("TINY {}", x)));
        let mut rng = Rng::new(seed);
        let eos = !rng.chance(15);
        let cuts: Vec<usize> = if seed % 4 == 0 { (1..up.len()).collect() } else { (0..1 + rng.below(3)).map(|_| rng.below(up.len() + 1)).collect() };
        let (ve, m, h) = check_exchange(&method, close, &up, eos, &cuts, &TEST_CONN);
        v.extend(ve);
        let (vt, _, _) = check_exchange(&method, close, &up, eos, &cuts[..cuts.len().min(2)], &TINY_CONN);
        v.extend(vt.into_iter().map(|x| format!("TINY {}", x)));
        let kind = match &m.end {
            AnswerEnd::Complete { .. } => "forward",
            AnswerEnd::Bad502(_) => "502",
            AnswerEnd::Abort(_) => "abort",
            AnswerEnd::Wait { .. } => "wait",
        };
        *kinds.entry(kind.to_string()).or_insert(0) += 1;
        let hy = if with_hyper { Some(hyper.exchange(std::str::from_utf8(&method).unwrap(), &up)) } else { None };
        triage_head(&mut t, &up, &ex, hy.as_ref());
        if let (Some(hy), true) = (&hy, eos) {
            triage_framing(&mut t, &m, &h, hy, &ex);
        }
        if verbose {
            println!("{} {}\n  up  {}\n  out {}\n  model {:?}\n  hyper {:?}", seed, what, esc_max(&up, 400), esc_max(&h.co, 400), m.end, hy);
        }
        if !v.is_empty() {
            violations += 1;
            if violations <= 10 {
                println!("VIOLATION {}:\n  up {}\n  {}", ex, esc_max(&up, 400), v.join("\n  "));
            }
        }
    }
    println!("\nM4 responses: {} inputs, {} with invariant violations; outcomes {:?}", n, violations, kinds);
    t.print();
    let unexplained = t.unexplained();
    println!("unexplained (BUG? / SPEC?) disagreements: {}", unexplained);
    violations == 0 && unexplained == 0
}

/// `--bulk-conn N`: the connection property on N random streams (both limit sets).
pub fn run_bulk_conn(n: u64, seed0: u64, verbose: bool) -> bool {
    let mut st = ConnStats::default();
    let mut st_tiny = ConnStats::default();
    let mut fails = 0;
    for seed in seed0..seed0 + n {
        for (l, s, name) in [(&TEST_CONN, &mut st, "TEST"), (&TINY_CONN, &mut st_tiny, "TINY")] {
            if let Err(e) = conn_property(seed, l, s) {
                fails += 1;
                if fails <= 10 || verbose {
                    println!("CONN VIOLATION ({}): {}", name, e);
                }
            }
        }
    }
    println!("M4 connection property: {} streams x 2 limit sets, {} failures\n  TEST {:?}\n  TINY {:?}", n, fails, st, st_tiny);
    fails == 0
}
