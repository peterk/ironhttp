//! Loading the raw samples under corpus/ and the expectations from corpus/SAMPLES.md.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

/// The `Expect (M1 head)` column of corpus/SAMPLES.md.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    /// The head is malformed under the strict policy: the head parser must reject.
    RejectHead,
    /// The head is syntactically valid (the attack, if any, is in framing: M2/M3).
    HeadOk,
    /// Syntactically valid but oversized: must be rejected by a bound that is not specified yet.
    Limit,
    /// Not listed in SAMPLES.md.
    Unknown,
}

impl Expect {
    pub fn as_str(&self) -> &'static str {
        match self {
            Expect::RejectHead => "reject-head",
            Expect::HeadOk => "head-ok",
            Expect::Limit => "limit",
            Expect::Unknown => "?",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Sample {
    /// Path relative to the corpus root, with `/` separators (e.g. `attacks/A01-cl-te/01-classic.http`).
    pub rel: String,
    /// `A01` .. `A18`, `valid`, or `?`.
    pub class: String,
    pub expect: Expect,
    /// The `Expect (M2 request)` column, verbatim (`reject-head`, `reject-framing`,
    /// `reject-body`, `incomplete`, `accept(consumed=N, body_len=M)`); empty if absent.
    pub expect_request: String,
    /// The `Expect (M3 proxy)` column, verbatim (`reject`, `forward(n_requests=N)` with an
    /// optional `+close` / `+reject` / `+partial`); empty if absent.
    pub expect_proxy: String,
    pub description: String,
    pub bytes: Vec<u8>,
}

/// One row of SAMPLES.md.
#[derive(Clone, Debug)]
pub struct IndexRow {
    pub class: String,
    pub expect: Expect,
    pub expect_request: String,
    pub expect_proxy: String,
    pub description: String,
}

/// Parse the table in SAMPLES.md: rows of the form
/// ``| `path` | class | expect M1 | expect M2 | expect M3 | bytes | description |`` (the M2 and
/// M3 columns are optional, for older tables).
pub fn parse_index(markdown: &str) -> BTreeMap<String, IndexRow> {
    let mut rows = BTreeMap::new();
    for line in markdown.lines() {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        // A leading and a trailing empty cell surround the real ones.
        if !(7..=9).contains(&cells.len()) || !cells[1].starts_with('`') || !cells[1].ends_with(".http`") {
            continue;
        }
        let expect = match cells[3] {
            "reject-head" => Expect::RejectHead,
            "head-ok" => Expect::HeadOk,
            "limit" => Expect::Limit,
            _ => Expect::Unknown,
        };
        let (expect_request, expect_proxy, desc) = match cells.len() {
            9 => (cells[4], cells[5], cells[7]),
            8 => (cells[4], "", cells[6]),
            _ => ("", "", cells[5]),
        };
        rows.insert(
            cells[1].trim_matches('`').to_string(),
            IndexRow { class: cells[2].to_string(), expect, expect_request: expect_request.to_string(), expect_proxy: expect_proxy.to_string(), description: desc.to_string() },
        );
    }
    rows
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?.map(|e| e.map(|e| e.path())).collect::<io::Result<_>>()?;
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "http") {
            out.push(p);
        }
    }
    Ok(())
}

/// The corpus root that owns `dir` (the nearest ancestor-or-self containing SAMPLES.md).
fn corpus_root(dir: &Path) -> Option<PathBuf> {
    let abs = dir.canonicalize().ok()?;
    abs.ancestors().find(|a| a.join("SAMPLES.md").is_file()).map(Path::to_path_buf)
}

/// Load every `*.http` file under `dir` (a corpus root or any directory below one), sorted by
/// path, joined with its SAMPLES.md row if there is one.
pub fn load(dir: &Path) -> io::Result<Vec<Sample>> {
    let mut files = Vec::new();
    walk(dir, &mut files)?;
    let root = corpus_root(dir);
    let index = match &root {
        Some(r) => parse_index(&fs::read_to_string(r.join("SAMPLES.md"))?),
        None => BTreeMap::new(),
    };
    let mut samples = Vec::new();
    for f in files {
        let abs = f.canonicalize()?;
        let rel = match &root {
            Some(r) => abs.strip_prefix(r).unwrap_or(&abs).to_string_lossy().replace('\\', "/"),
            None => f.to_string_lossy().into_owned(),
        };
        let row = index.get(&rel);
        samples.push(Sample {
            class: row.map_or("?".into(), |r| r.class.clone()),
            expect: row.map_or(Expect::Unknown, |r| r.expect),
            expect_request: row.map_or(String::new(), |r| r.expect_request.clone()),
            expect_proxy: row.map_or(String::new(), |r| r.expect_proxy.clone()),
            description: row.map_or(String::new(), |r| r.description.clone()),
            bytes: fs::read(&f)?,
            rel,
        });
    }
    Ok(samples)
}

/// `<repo>/corpus`, located relative to this crate (for tests).
pub fn default_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("corpus")
}

/// Does the verdict of a *bounded, streaming* strict head parser (ironhttp with
/// `ironhttp::TEST_LIMITS`) meet the sample's expectation?
///
/// * `head-ok`     -> Accept.
/// * `limit`       -> Reject.
/// * `reject-head` -> Reject; or Incomplete when the sample contains no CRLF CRLF at all and
///   is shorter than max_head_len (the contract's conditions for Incomplete):
///   D-017 lets the parser wait for the end of the head (or the head limit) before it
///   rejects, and such a sample simply ends first. It is never accepted either way.
///
/// `Ok(true)` flags the D-017 Incomplete case, `Err` describes a violation.
pub fn expectation_met(sample: &Sample, verdict: &crate::Verdict) -> Result<bool, String> {
    use crate::Verdict::*;
    let incomplete_ok = crate::model::incomplete_permitted(&sample.bytes, &crate::ironhttp::TEST_LIMITS);
    match (sample.expect, verdict) {
        (Expect::HeadOk, Accept { .. }) | (Expect::Limit, Reject) | (Expect::RejectHead, Reject) => Ok(false),
        (Expect::RejectHead, Incomplete) if incomplete_ok => Ok(true),
        (Expect::Unknown, _) => Ok(false),
        (e, v) => Err(format!("expected {}, got {}", e.as_str(), v.kind())),
    }
}

/// The SAMPLES.md spelling of a whole-request verdict: `accept(consumed=N, body_len=M)`,
/// `reject-head`, `reject-framing`, `reject-body`, `incomplete`.
pub fn request_expect_str(v: &crate::request::RequestVerdict) -> String {
    match v {
        crate::request::RequestVerdict::Accept { body, consumed, .. } => format!("accept(consumed={}, body_len={})", consumed, body.len()),
        other => other.describe(),
    }
}

/// Does ironhttp's whole-request verdict (test limits, `request::TEST_BODY_LIMITS`) meet the
/// `Expect (M2 request)` column? Exact match, with the two permitted "still waiting" answers
/// of R1 (difftest::req_invariants::r1): `reject-head` answered `incomplete` under D-017's
/// conditions, `reject-body` answered `incomplete` under D-040's conditions (`model` is the
/// policy model's diagnosis of the same bytes and must itself reject at that stage).
///
/// `Ok(Some(label))` flags such a permitted difference, `Err` describes a violation.
pub fn request_expectation_met(sample: &Sample, verdict: &crate::request::RequestVerdict, model: &crate::model::ReqDiag) -> Result<Option<&'static str>, String> {
    let got = request_expect_str(verdict);
    if sample.expect_request.is_empty() {
        return Ok(None);
    }
    if got == sample.expect_request {
        return Ok(None);
    }
    if got == "incomplete" && matches!(sample.expect_request.as_str(), "reject-head" | "reject-body") {
        let (hl, bl) = (crate::ironhttp::TEST_LIMITS, crate::request::TEST_BODY_LIMITS);
        if let Ok(Some(why)) = crate::req_invariants::r1(&sample.bytes, verdict, model, &hl, &bl) {
            return Ok(Some(why));
        }
    }
    Err(format!("expected {}, got {}", sample.expect_request, got))
}

// ------------------------------------------------------------------ M4 response samples

/// One M4 response sample (`*.resp`, second table of SAMPLES.md): upstream octets answering one
/// request with `method`; `eos`: the upstream then ends its stream; `expect`: the client-side
/// outcome (`502`, `forward(status=S,len=N)[+close]`, `abort(status=S)`).
#[derive(Clone, Debug)]
pub struct RespSample {
    pub rel: String,
    pub class: String,
    pub method: String,
    pub eos: bool,
    pub expect: String,
    pub description: String,
    pub bytes: Vec<u8>,
}

/// Every `*.resp` row of `root`/SAMPLES.md with its file's octets.
pub fn load_responses(root: &Path) -> io::Result<Vec<RespSample>> {
    let md = fs::read_to_string(root.join("SAMPLES.md"))?;
    let mut out = Vec::new();
    for line in md.lines() {
        let cells: Vec<&str> = line.split('|').map(str::trim).collect();
        if cells.len() != 9 || !cells[1].starts_with('`') || !cells[1].ends_with(".resp`") {
            continue;
        }
        let rel = cells[1].trim_matches('`').to_string();
        let bytes = fs::read(root.join(&rel))?;
        out.push(RespSample {
            rel,
            class: cells[2].to_string(),
            method: cells[3].to_string(),
            eos: cells[4] == "yes",
            expect: cells[5].to_string(),
            description: cells[7].to_string(),
            bytes,
        });
    }
    Ok(out)
}
