//! Offline tests (no nginx, no network): corpus bookkeeping, the policy model against the
//! SAMPLES.md expectations, the reference adapters, the generator, and - once it is wired -
//! the ironhttp adapter. `cargo test -p difftest` runs exactly these plus the unit tests.

use std::collections::{BTreeMap, BTreeSet};

use difftest::corpus::{self, Expect, Sample};
use difftest::httparse_ref::Httparse;
use difftest::hyper_ref::HyperRef;
use difftest::invariants::{Checker, Stats};
use difftest::ironhttp::{Ironhttp, TEST_LIMITS, TINY_LIMITS};
use difftest::model::{self, diagnose_limited, StrictModel};
use difftest::{compare, esc, gen, gen_proxy, Cmp, Fidelity, HeadParser, Verdict};

fn samples() -> Vec<Sample> {
    let s = corpus::load(&corpus::default_root()).expect("load corpus/");
    assert!(!s.is_empty(), "corpus/ is empty: run python3 corpus/gen.py");
    s
}

// ------------------------------------------------------------------ corpus bookkeeping

#[test]
fn every_sample_is_listed_and_every_class_is_covered() {
    let samples = samples();
    let mut per_class: BTreeMap<String, usize> = BTreeMap::new();
    for s in &samples {
        assert_ne!(s.expect, Expect::Unknown, "{} has no (valid) row in corpus/SAMPLES.md", s.rel);
        *per_class.entry(s.class.clone()).or_default() += 1;
    }
    for n in 1..=18 {
        let id = format!("A{:02}", n);
        let have = per_class.get(&id).copied().unwrap_or(0);
        assert!(have >= 4, "attack class {} has {} samples, need >= 4", id, have);
    }
    assert!(per_class.get("valid").copied().unwrap_or(0) >= 10, "need >= 10 valid samples");

    // Every row of SAMPLES.md has its file, and the directory matches the class.
    let index = corpus::parse_index(&std::fs::read_to_string(corpus::default_root().join("SAMPLES.md")).unwrap());
    let on_disk: BTreeSet<&str> = samples.iter().map(|s| s.rel.as_str()).collect();
    for (rel, row) in &index {
        assert!(on_disk.contains(rel.as_str()), "SAMPLES.md lists {} which does not exist", rel);
        let dir_ok = if row.class == "valid" {
            rel.starts_with("valid/")
        } else {
            rel.starts_with(&format!("attacks/{}-", row.class))
        };
        assert!(dir_ok, "{} is listed under class {}", rel, row.class);
    }
    assert_eq!(index.len(), samples.len());
}

#[test]
fn every_attack_class_of_index_md_has_a_directory() {
    let index_md = std::fs::read_to_string(corpus::default_root().join("INDEX.md")).unwrap();
    let mut classes: BTreeSet<String> = samples().into_iter().map(|s| s.class).collect();
    // M4 response-side classes have `*.resp` samples (second table of SAMPLES.md)
    classes.extend(corpus::load_responses(&corpus::default_root()).unwrap().into_iter().map(|s| s.class));
    let mut rows = 0;
    for line in index_md.lines() {
        let Some(id) = line.strip_prefix("| A").and_then(|r| r.split(' ').next()) else { continue };
        rows += 1;
        assert!(classes.contains(&format!("A{}", id)), "INDEX.md class A{} has no samples", id);
    }
    assert!(rows >= 18, "INDEX.md table not recognised");
}

// ------------------------------------------------------------------ model vs SAMPLES.md

/// The `Expect (M1 head)` column was written by hand; the model was written independently
/// from the policy. They must tell the same story for every sample.
#[test]
fn model_agrees_with_samples_md() {
    for s in samples() {
        let v = diagnose_limited(&s.bytes, &TEST_LIMITS).verdict;
        match s.expect {
            Expect::RejectHead | Expect::Limit => assert_eq!(v, Verdict::Reject, "{}", s.rel),
            Expect::HeadOk => assert!(v.is_accept(), "{}: model says {}", s.rel, v.kind()),
            Expect::Unknown => unreachable!(),
        }
        // `limit` samples are well-formed: only the limits reject them.
        if s.expect == Expect::Limit {
            assert_ne!(StrictModel.parse(&s.bytes), Verdict::Reject, "{}", s.rel);
        }
    }
}

// ------------------------------------------------------------------ references on the corpus

/// (sample, reference) pairs where a reference does not accept a `valid/` sample with exactly
/// the head the model sees. Each entry is a documented reference quirk (docs/TESTING.md).
const VALID_QUIRKS: &[(&str, &str)] = &[
    // http::Uri drops the fragment: hyper reports the target only up to `#`.
    ("valid/16-target-all-vchar.http", "hyper"),
];

#[test]
fn references_accept_the_valid_samples() {
    let refs = difftest::offline_references();
    for s in samples().iter().filter(|s| s.class == "valid") {
        let want = StrictModel.parse(&s.bytes);
        for r in &refs {
            let got = r.parse(&s.bytes);
            let agree = compare(&want, &got, r.fidelity()) == Cmp::Agree;
            let quirk = VALID_QUIRKS.contains(&(s.rel.as_str(), r.name()));
            assert_eq!(agree, !quirk, "{} on {}: got {:?} (quirk list out of date?)", r.name(), s.rel, got);
        }
    }
}

/// Samples that MUST be rejected by a strict head parser but that a reference accepts.
/// This is the list of reference leniencies the corpus demonstrates - i.e. where a strict
/// front-end and these parsers would disagree. Pinned so that a dependency upgrade which
/// changes it is noticed (then update this list and docs/TESTING.md).
const LENIENT: &[(&str, &[&str])] = &[
    ("attacks/A02-te-cl/05-http10-te.http", &["httparse"]), // HTTP/1.0 accepted (hyper rejects TE in 1.0)
    ("attacks/A11-bare-lf-cr/01-all-lf.http", &["httparse", "hyper"]), // bare LF line terminators
    ("attacks/A11-bare-lf-cr/02-lf-request-line.http", &["httparse", "hyper"]),
    ("attacks/A11-bare-lf-cr/03-lf-field-hides-te.http", &["httparse", "hyper"]),
    ("attacks/A11-bare-lf-cr/04-lf-final.http", &["httparse", "hyper"]),
    ("attacks/A11-bare-lf-cr/05-lf-final-then-request.http", &["httparse", "hyper"]),
    ("attacks/A11-bare-lf-cr/12-leading-crlf.http", &["httparse", "hyper"]), // leading empty lines skipped
    ("attacks/A11-bare-lf-cr/13-leading-lf.http", &["httparse", "hyper"]),
    ("attacks/A12-nul-ctl/15-obs-text-in-target.http", &["httparse", "hyper"]), // bytes >= 0x80 in the target
];

#[test]
fn reference_leniencies_are_exactly_the_known_ones() {
    let refs = difftest::offline_references();
    let mut found: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for s in samples().iter().filter(|s| s.expect == Expect::RejectHead) {
        for r in &refs {
            if r.parse(&s.bytes).is_accept() {
                found.entry(s.rel.clone()).or_default().push(r.name());
            }
        }
    }
    let known: BTreeMap<String, Vec<&str>> = LENIENT.iter().map(|(k, v)| (k.to_string(), v.to_vec())).collect();
    assert_eq!(found, known, "set of reject-head samples accepted by a reference changed");
}

#[test]
fn hyper_adapter_basics() {
    let h = HyperRef::new();
    assert_eq!(
        h.parse(b"GET /x?y=1 HTTP/1.1\r\nHost: a\r\nX-A:  1 \r\nx-a: 2\r\n\r\n"),
        Verdict::Accept {
            method: b"GET".to_vec(),
            target: b"/x?y=1".to_vec(),
            headers: vec![
                (b"host".to_vec(), b"a".to_vec()),
                (b"x-a".to_vec(), b"1".to_vec()),
                (b"x-a".to_vec(), b"2".to_vec())
            ],
        }
    );
    assert_eq!(h.parse(b""), Verdict::Incomplete);
    assert_eq!(h.parse(b"GET / HTTP/1.1\r\nHost: a\r\n"), Verdict::Incomplete);
    assert_eq!(h.parse(b"GET / HTTP/1.1\r\nHost : a\r\n\r\n"), Verdict::Reject);
    // The note shows framing: two pipelined requests, both answered.
    let o = h.observe(b"GET / HTTP/1.1\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n");
    assert!(o.note.starts_with("2 req -> 200,200"), "{}", o.note);
    // A body cut short does not undo the acceptance of the head.
    assert!(h.parse(b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc").is_accept());
}

#[test]
fn httparse_adapter_basics() {
    let p = Httparse::default();
    assert_eq!(
        p.parse(b"GET /x HTTP/1.1\r\nHost:  a \t\r\nX-E:\r\n\r\nBODY"),
        Verdict::Accept {
            method: b"GET".to_vec(),
            target: b"/x".to_vec(),
            headers: vec![(b"Host".to_vec(), b"a".to_vec()), (b"X-E".to_vec(), b"".to_vec())],
        }
    );
    assert_eq!(p.parse(b"GET /x HTTP/1.1\r\nHost: a\r\n"), Verdict::Incomplete);
    assert_eq!(p.parse(b"GET /x HTTP/1.1\r\nHost : a\r\n\r\n"), Verdict::Reject);
}

// ------------------------------------------------------------------ generator

const SEEDS: u64 = 3000;

#[test]
fn generated_valid_heads_are_accepted_by_the_model_as_generated() {
    for seed in 0..SEEDS {
        let mut rng = gen::Rng::new(seed);
        let g = gen::valid_head(&mut rng);
        assert_eq!(StrictModel.parse(&g.bytes), g.expected, "seed {}: {}", seed, esc(&g.bytes));
    }
}

#[test]
fn every_strict_prefix_of_a_valid_head_is_incomplete() {
    for seed in 0..300 {
        let mut rng = gen::Rng::new(seed);
        let g = gen::valid_head(&mut rng);
        let (v, len) = model::parse_with_len(&g.bytes);
        assert!(v.is_accept());
        for n in 0..len {
            assert_eq!(StrictModel.parse(&g.bytes[..n]), Verdict::Incomplete, "seed {} prefix {}", seed, n);
        }
        // Bytes after the head do not matter.
        assert_eq!(StrictModel.parse(&g.bytes[..len]), g.expected);
    }
}

#[test]
fn generator_is_deterministic_and_mutations_all_fire() {
    assert_eq!(gen::bulk_input(42).0, gen::bulk_input(42).0);
    let mut seen = BTreeSet::new();
    for seed in 0..SEEDS {
        let mut rng = gen::Rng::new(seed);
        let g = gen::valid_head(&mut rng);
        seen.extend(gen::mutate(&mut rng, &g.bytes).1);
    }
    for (name, _) in gen::MUTATIONS {
        assert!(seen.contains(name), "mutation {} never applied", name);
    }
}

/// Observed property of the current references, and the template for the ironhttp invariant:
/// whatever the strict model accepts, httparse accepts too, with the identical head.
/// (httparse is strictly more lenient; a violation means the model accepts something exotic.)
#[test]
fn model_accept_implies_httparse_accepts_same_head() {
    let httparse = Httparse::default();
    for seed in 0..SEEDS {
        let (bytes, what) = gen::bulk_input(seed);
        let m = StrictModel.parse(&bytes);
        if m.is_accept() {
            let h = httparse.parse(&bytes);
            assert_eq!(compare(&m, &h, Fidelity::Full), Cmp::Agree, "seed {} [{}]: {}", seed, what, esc(&bytes));
        }
    }
}

/// When hyper and the model both accept they may differ only in ways hyper is known to
/// rewrite the head: it drops Content-Length when Transfer-Encoding is present, collapses
/// repeated identical Content-Length fields into one, and `http::Uri` drops a `#fragment`.
#[test]
fn hyper_accepts_differ_from_model_only_in_known_ways() {
    let hyper = HyperRef::new();
    for seed in 0..SEEDS {
        let (bytes, what) = gen::bulk_input(seed);
        let (m, h) = (StrictModel.parse(&bytes), hyper.parse(&bytes));
        let (Verdict::Accept { method, target, headers }, Verdict::Accept { method: hm, target: ht, headers: hh }) = (&m, &h) else {
            continue;
        };
        let ctx = format!("seed {} [{}]: {}", seed, what, esc(&bytes));
        assert_eq!(method, hm, "{}", ctx);
        let no_fragment = target.split(|&b| b == b'#').next().unwrap();
        assert_eq!(no_fragment, &ht[..], "{}", ctx);
        let is_cl = |n: &Vec<u8>| n.eq_ignore_ascii_case(b"content-length");
        let has_te = headers.iter().any(|(n, _)| n.eq_ignore_ascii_case(b"transfer-encoding"));
        let mut cl_seen = false;
        let expected: Vec<_> = headers
            .iter()
            .filter(|(n, _)| {
                // Content-Length is dropped next to Transfer-Encoding, and repeated
                // (necessarily identical, or hyper would have rejected) lengths are collapsed.
                let drop = is_cl(n) && (has_te || cl_seen);
                cl_seen |= is_cl(n);
                !drop
            })
            .cloned()
            .collect();
        assert_eq!(difftest::canonical_headers(&expected), difftest::canonical_headers(hh), "{}", ctx);
    }
}

// ------------------------------------------------------------------ the parser under test

/// THE corpus-expectation test for ironhttp (limits: `TEST_LIMITS`): every sample of
/// corpus/SAMPLES.md gets the verdict its `Expect (M1 head)` column demands, and all
/// invariants I1-I4 hold on it (under the test limits and under tiny limits).
#[test]
fn ironhttp_meets_every_corpus_expectation() {
    let iron = Ironhttp::default();
    let (checker, tiny) = (Checker::new(TEST_LIMITS), Checker::new(TINY_LIMITS));
    let (mut stats, mut tiny_stats) = (Stats::default(), Stats::default());
    let mut d017 = Vec::new();
    for s in samples() {
        let v = iron.parse(&s.bytes);
        match corpus::expectation_met(&s, &v) {
            Ok(true) => d017.push(s.rel.clone()),
            Ok(false) => {}
            Err(e) => panic!("{}: {}", s.rel, e),
        }
        checker.check(&s.bytes, 0, &mut stats).unwrap_or_else(|e| panic!("{}: {}", s.rel, e));
        tiny.check(&s.bytes, 0, &mut tiny_stats).unwrap_or_else(|e| panic!("{}: {}", s.rel, e));
    }
    // The `reject-head` samples without any CRLF CRLF, which a streaming parser answers
    // Incomplete (D-017). Pinned: a change here means the parser's laziness changed.
    assert_eq!(
        d017,
        [
            "attacks/A11-bare-lf-cr/01-all-lf.http",
            "attacks/A11-bare-lf-cr/04-lf-final.http",
            "attacks/A11-bare-lf-cr/07-all-cr.http",
            "attacks/A11-bare-lf-cr/10-lfcr.http",
            "attacks/A11-bare-lf-cr/11-crcrlf.http",
        ]
    );
    eprintln!("corpus: {:?}", stats);
}

/// Exact boundary behaviour at the limits (D-015), independent of the corpus files.
#[test]
fn ironhttp_limit_boundaries() {
    let l = TEST_LIMITS;
    let iron = Ironhttp::default();
    let head = |lines: &[Vec<u8>]| -> Vec<u8> {
        let mut out = b"GET / HTTP/1.1\r\n".to_vec();
        for line in lines {
            out.extend_from_slice(line);
            out.extend_from_slice(b"\r\n");
        }
        out.extend_from_slice(b"\r\n");
        out
    };
    let line = |n: usize| -> Vec<u8> {
        let mut v = b"X: ".to_vec();
        v.resize(n, b'v');
        v
    };
    assert!(iron.parse(&head(&[line(l.max_line_len)])).is_accept());
    assert_eq!(iron.parse(&head(&[line(l.max_line_len + 1)])), Verdict::Reject);
    assert!(iron.parse(&head(&vec![b"A: b".to_vec(); l.max_fields])).is_accept());
    assert_eq!(iron.parse(&head(&vec![b"A: b".to_vec(); l.max_fields + 1])), Verdict::Reject);
    // Head length: 16 (request line) + 2 (final CRLF) + 4 long lines + one filler line.
    let total = |filler: usize| head(&[line(16000), line(16000), line(16000), line(16000), line(filler)]);
    let base = total(100).len() - 100;
    let at = total(l.max_head_len - base);
    assert_eq!(at.len(), l.max_head_len);
    assert_eq!(iron.parse_full(&at), (model::parse_with_len(&at).0, l.max_head_len));
    assert_eq!(iron.parse(&total(l.max_head_len - base + 1)), Verdict::Reject);
    // Unterminated input: Incomplete strictly below the head limit, Reject from the limit on.
    let mut partial = at.clone();
    partial.truncate(l.max_head_len - 1);
    assert_eq!(iron.parse(&partial), Verdict::Incomplete);
    partial.push(b'x');
    assert_eq!(iron.parse(&partial), Verdict::Reject);
}

/// I1-I4 on structured-random inputs (the big runs are `cargo run -p difftest -- --bulk N`
/// and the fuzzer; this keeps a regression net in `cargo test`).
#[test]
fn ironhttp_invariants_on_generated_inputs() {
    let (checker, tiny) = (Checker::new(TEST_LIMITS), Checker::new(TINY_LIMITS));
    let (mut stats, mut tiny_stats) = (Stats::default(), Stats::default());
    for seed in 0..SEEDS * 3 {
        let (bytes, what) = gen::bulk_input(seed);
        checker.check(&bytes, seed, &mut stats).unwrap_or_else(|e| panic!("seed {} [{}]: {}", seed, what, e));
        tiny.check(&bytes, seed, &mut tiny_stats).unwrap_or_else(|e| panic!("seed {} [{}]: {}", seed, what, e));
    }
    eprintln!("generated: {:?}\ntiny limits: {:?}", stats, tiny_stats);
    assert!(stats.complete > 1000 && stats.reject > 1000 && stats.incomplete > 100);
    assert!(tiny_stats.reject > stats.reject, "tiny limits must reject more");
}

/// Every strict prefix of an accepted head is Incomplete; the head plus anything is the same Accept.
#[test]
fn ironhttp_streaming_byte_by_byte() {
    let iron = Ironhttp::default();
    for seed in 0..200 {
        let mut rng = gen::Rng::new(seed);
        let g = gen::valid_head(&mut rng);
        let (v, len) = iron.parse_full(&g.bytes);
        assert_eq!(v, g.expected, "seed {}", seed);
        for n in 0..len {
            assert_eq!(iron.parse(&g.bytes[..n]), Verdict::Incomplete, "seed {} prefix {}", seed, n);
        }
        assert_eq!(iron.parse_full(&g.bytes[..len]), (g.expected, len));
    }
}

/// The canonical spelling (D-014) on a concrete example, and the finding that it can exceed
/// the limits the original was accepted under (reported to the lead; see docs/TRIAGE.md F-1).
#[test]
fn ironhttp_canonical_spelling() {
    let iron = Ironhttp::default();
    let canon = iron.canonical(b"GET /x HTTP/1.1\r\nHost:a\r\nX-E:\r\nX-W: \t v \t\r\n\r\nBODY").unwrap();
    assert_eq!(canon, b"GET /x HTTP/1.1\r\nHost: a\r\nX-E: \r\nX-W: v\r\n\r\n");

    let mut line = b"X:".to_vec();
    line.resize(TEST_LIMITS.max_line_len, b'v');
    let mut input = b"GET / HTTP/1.1\r\n".to_vec();
    input.extend_from_slice(&line);
    input.extend_from_slice(b"\r\n\r\n");
    assert!(iron.parse(&input).is_accept());
    let canon = iron.canonical(&input).unwrap();
    assert_eq!(canon.len(), input.len() + 1);
    assert_eq!(iron.parse(&canon), Verdict::Reject, "canonical output of an accepted head is over max_line_len");
}

/// The D-017 excuse is only available under the contract's conditions for Incomplete.
#[test]
fn d017_excuse_requires_the_contract_conditions() {
    use difftest::model::{diagnose_limited, incomplete_permitted};
    use difftest::triage::{classify, BUG, SPEC};
    use difftest::{Fidelity, Observation};
    let l = TINY_LIMITS;
    assert!(incomplete_permitted(b"GET / HTTP/1.0\r\nHost: x\r\n", &l));
    assert!(!incomplete_permitted(b"GET / HTTP/1.0\r\n\r\n", &l)); // terminated
    assert!(!incomplete_permitted(&[b'a'; 96], &l)); // reached max_head_len
    assert!(incomplete_permitted(&[b'a'; 95], &l));

    // A (hypothetical) Incomplete answer on a terminated buffer is a BUG, not D-017.
    let buf = b"GET / HTTP/1.0\r\n\r\n";
    let model = diagnose_limited(buf, &l);
    let obs = Observation { verdict: model.verdict.clone(), note: String::new() };
    let bad = classify("model", &Verdict::Incomplete, &obs, Fidelity::Full, &model, incomplete_permitted(buf, &l)).unwrap();
    assert_eq!(bad.class, BUG);
    let buf = b"GET / HTTP/1.0\r\n";
    let model = diagnose_limited(buf, &l);
    let obs = Observation { verdict: model.verdict.clone(), note: String::new() };
    let fine = classify("model", &Verdict::Incomplete, &obs, Fidelity::Full, &model, incomplete_permitted(buf, &l)).unwrap();
    assert_eq!(fine.class, SPEC);
    // The real parser never needs the excuse outside the conditions.
    assert_eq!(Ironhttp::new(l).parse(b"GET / HTTP/1.0\r\n\r\n"), Verdict::Reject);
    assert_eq!(Ironhttp::new(l).parse(&[b'a'; 96]), Verdict::Reject);
    assert_eq!(Ironhttp::new(l).parse(&[b'a'; 95]), Verdict::Incomplete);
}

// ------------------------------------------------------------------ M2: whole requests

/// R1-R6 on structured-random whole requests (difftest::req_invariants), under the test
/// limits and under tiny limits. The big runs are `--bulk-requests N` and `fuzz_request`.
#[test]
fn ironhttp_request_invariants_on_generated_inputs() {
    use difftest::req_invariants::{ReqChecker, ReqStats};
    use difftest::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
    let n: u64 = std::env::var("REQ_SEEDS").ok().and_then(|v| v.parse().ok()).unwrap_or(4000);
    let checkers = [ReqChecker::new(TEST_LIMITS, TEST_BODY_LIMITS), ReqChecker::new(TINY_LIMITS, TINY_BODY_LIMITS)];
    let mut stats = [ReqStats::default(), ReqStats::default()];
    for seed in 0..n {
        let (bytes, what) = gen::bulk_request(seed);
        for (c, s) in checkers.iter().zip(stats.iter_mut()) {
            c.check(&bytes, seed, s).unwrap_or_else(|e| panic!("seed {} [{}]: {}", seed, what, e));
        }
    }
    eprintln!("test limits: {:?}\ntiny limits: {:?}", stats[0], stats[1]);
    let s = &stats[0];
    assert!(s.accept_chunked > n / 20 && s.accept_length > n / 20 && s.reject_framing > n / 20 && s.reject_body > n / 20);
    // Tiny limits: more rejections overall, and the body-limit paths are still reached.
    let rejects = |s: &ReqStats| s.reject_head + s.reject_framing + s.reject_body;
    assert!(rejects(&stats[1]) > rejects(s) && stats[1].reject_body > n / 20, "tiny limits must reject more");
}

/// THE whole-request expectation test: every sample of corpus/SAMPLES.md gets the verdict its
/// `Expect (M2 request)` column demands from head parser + framing + body decoder (test
/// limits, `TEST_BODY_LIMITS`), the policy model agrees with the column too, and R1-R6 hold on
/// every sample under the test limits and the tiny limits.
#[test]
fn ironhttp_meets_every_request_expectation() {
    use difftest::model::model_request;
    use difftest::req_invariants::{ReqChecker, ReqStats};
    use difftest::request::{ironhttp_request, TEST_BODY_LIMITS, TINY_BODY_LIMITS};
    let checkers = [ReqChecker::new(TEST_LIMITS, TEST_BODY_LIMITS), ReqChecker::new(TINY_LIMITS, TINY_BODY_LIMITS)];
    let mut stats = [ReqStats::default(), ReqStats::default()];
    let mut waiting = Vec::new();
    let mut listed = 0;
    for s in samples() {
        assert!(!s.expect_request.is_empty(), "{}: no `Expect (M2 request)` in SAMPLES.md", s.rel);
        listed += 1;
        let model = model_request(&s.bytes, &TEST_LIMITS, &TEST_BODY_LIMITS);
        let model_str = corpus::request_expect_str(&model.verdict);
        assert!(
            model_str == s.expect_request,
            "{}: model says {} ({}), SAMPLES.md says {}",
            s.rel,
            model_str,
            model.reason,
            s.expect_request
        );
        let v = ironhttp_request(&s.bytes);
        match corpus::request_expectation_met(&s, &v, &model) {
            Ok(Some(why)) => waiting.push(format!("{} ({})", s.rel, why)),
            Ok(None) => {}
            Err(e) => panic!("{}: {}", s.rel, e),
        }
        for (c, st) in checkers.iter().zip(stats.iter_mut()) {
            c.check(&s.bytes, 0, st).unwrap_or_else(|e| panic!("{}: {}", s.rel, e));
            c.check(&s.bytes, 8, st).unwrap_or_else(|e| panic!("{} (byte-by-byte): {}", s.rel, e));
        }
    }
    eprintln!("{} samples; permitted waiting answers: {:?}\ncorpus R1-R6: {:?}\ntiny: {:?}", listed, waiting, stats[0], stats[1]);
    // Pinned (as for D-017 in the M1 test): a change means the decoder's laziness changed.
    assert_eq!(
        waiting,
        [
            "attacks/A11-bare-lf-cr/01-all-lf.http (D-017)",
            "attacks/A11-bare-lf-cr/04-lf-final.http (D-017)",
            "attacks/A11-bare-lf-cr/07-all-cr.http (D-017)",
            "attacks/A11-bare-lf-cr/10-lfcr.http (D-017)",
            "attacks/A11-bare-lf-cr/11-crcrlf.http (D-017)",
            // `0 CRLF X-Trailer: v LF LF`: no CRLF CRLF yet, 15 octets held back (< 512).
            "attacks/A18-trailers/03-bare-lf.http (D-040)",
        ]
    );
}

/// Pipelining and A17: the first request is consumed exactly; what follows is left to be
/// parsed as the next request, never as part of the first.
#[test]
fn ironhttp_request_boundaries() {
    use difftest::request::{pipeline, RequestVerdict, TEST_BODY_LIMITS};
    let root = corpus::default_root();
    let count = |rel: &str| {
        let bytes = std::fs::read(root.join(rel)).unwrap();
        let p = pipeline(&bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, 8);
        (p.iter().filter(|v| v.is_accept()).count(), p.last().map(RequestVerdict::kind).unwrap_or("-"))
    };
    assert_eq!(count("valid/24-pipelined-after-cl.http"), (2, "ACC"));
    assert_eq!(count("valid/25-pipelined-after-chunked.http"), (2, "ACC"));
    assert_eq!(count("valid/26-pipelined-after-trailers.http"), (2, "ACC"));
    assert_eq!(count("attacks/A17-body-on-bodiless/01-get-cl-smuggle.http"), (1, "ACC"), "the smuggled GET is body");
    assert_eq!(count("attacks/A17-body-on-bodiless/07-post-cl0-pipelined.http"), (2, "ACC"));
    // CL: 4 swallows `GET `; the rest starts with `/admin` and is not a request.
    assert_eq!(count("attacks/A17-body-on-bodiless/09-get-cl-partial.http"), (1, "REJ-H"));
}

// ------------------------------------------------------------------ M3: the request-side proxy

/// Every sample through the verified proxy: the hand-written `Expect (M3 proxy)` column of
/// SAMPLES.md must be what the independent model computes AND what the proxy does (with the
/// two permitted waiting answers, pinned), and P1-P7 hold under the test and the tiny limits
/// (one-shot, fragmented, byte by byte every 8th seed; P2 with ironhttp's reader,
/// httparse+framer and hyper).
#[test]
fn ironhttp_meets_every_proxy_expectation() {
    use difftest::proxy::{ironhttp_proxy, Status, TEST_PSEUDONYM};
    use difftest::proxy_invariants::{ProxyChecker, ProxyStats};
    use difftest::proxy_model::model_proxy;
    use difftest::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
    let hyper = HyperRef::new();
    let checkers = [ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS), ProxyChecker::new(TINY_LIMITS, TINY_BODY_LIMITS)];
    let mut stats = [ProxyStats::default(), ProxyStats::default()];
    let mut waiting = Vec::new();
    let mut refusals = Vec::new();
    let mut forwarded = 0;
    for s in samples() {
        assert!(!s.expect_proxy.is_empty(), "{}: no `Expect (M3 proxy)` in SAMPLES.md", s.rel);
        let m = model_proxy(&s.bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
        assert_eq!(m.expect_str(), s.expect_proxy, "{}: model ({}) vs SAMPLES.md", s.rel, m.reason);
        forwarded += m.complete();
        let run = ironhttp_proxy(&s.bytes, &[]);
        if run.status != m.status {
            assert!(run.status == Status::NeedInput && m.status == Status::Rejected, "{}: {:?} vs {:?}", s.rel, run.status, m.status);
            waiting.push(s.rel.clone());
        }
        for (k, (c, st)) in checkers.iter().zip(stats.iter_mut()).enumerate() {
            for seed in [0u64, 8] {
                let h = if k == 0 && seed == 0 { Some(&hyper) } else { None };
                match c.check(&s.bytes, seed, st, h, None) {
                    Ok(r) => refusals.extend(r.into_iter().map(|(a, g, _)| format!("{}: {} {}", s.rel, a, g))),
                    Err(e) => panic!("{} (seed {}): {}", s.rel, seed, e),
                }
            }
        }
    }
    eprintln!("M3 corpus: {} requests forwarded; waiting: {:?}\n  {:?}\n  tiny {:?}\n  refusals: {:#?}", forwarded, waiting, stats[0], stats[1], refusals);
    // Pinned: the D-017 waits of the head parser (as in the M2 test) and the D-040 wait.
    assert_eq!(
        waiting,
        [
            "attacks/A11-bare-lf-cr/01-all-lf.http",
            "attacks/A11-bare-lf-cr/04-lf-final.http",
            "attacks/A11-bare-lf-cr/07-all-cr.http",
            "attacks/A11-bare-lf-cr/10-lfcr.http",
            "attacks/A11-bare-lf-cr/11-crcrlf.http",
            "attacks/A18-trailers/03-bare-lf.http",
        ]
    );
    // hyper re-reading the proxy output refuses only the head with 129 fields (its
    // max_headers is 100): a recipient with smaller limits than `out_limits_ok` rejects and
    // closes (D-061, D-070, TCB.md S-5) - stricter, not a smuggling vector.
    assert_eq!(
        refusals,
        ["attacks/A15-oversized/30-fields-at-limit-with-host.http: hyper > 100 fields - refuses forwarded request 1 (hyper: 0 req -> 431 err: message head is too large)"]
    );
}

/// M3 invariants on generated streams (a small offline share of the bulk run).
#[test]
fn ironhttp_proxy_invariants_on_generated_streams() {
    use difftest::proxy_invariants::{ProxyChecker, ProxyStats};
    use difftest::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
    let c = ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS);
    let t = ProxyChecker::new(TINY_LIMITS, TINY_BODY_LIMITS);
    let (mut s1, mut s2) = (ProxyStats::default(), ProxyStats::default());
    for seed in 0..1500u64 {
        let (bytes, what) = gen_proxy::bulk_proxy_stream(seed);
        c.check(&bytes, seed, &mut s1, None, None).unwrap_or_else(|e| panic!("seed {} [{}]: {}", seed, what, e));
        t.check(&bytes, seed, &mut s2, None, None).unwrap_or_else(|e| panic!("seed {} [{}] tiny: {}", seed, what, e));
    }
    assert!(s1.forwarded_requests > 1000 && s1.status_closed > 100 && s1.rejected_after_forwarding > 100, "{:?}", s1);
}

/// The checker itself: a wrong model, a reader that sees one request more, a withheld body
/// are all caught (guards against a vacuous P1/P2).
#[test]
fn proxy_checker_detects_differences() {
    use difftest::proxy::{ironhttp_proxy, TEST_PSEUDONYM};
    use difftest::proxy_invariants::{compare_reading, ProxyChecker, RefReq};
    use difftest::proxy_model::model_proxy;
    use difftest::request::TEST_BODY_LIMITS;
    let s = b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabcGET / HTTP/1.1\r\nHost: a\r\n\r\n";
    let c = ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS);
    let run = ironhttp_proxy(s, &[]);
    let good = model_proxy(s, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
    assert!(c.p1(s, &run, &good, true).is_ok());
    assert!(c.p1(s, &run, &model_proxy(s, &TEST_LIMITS, &TEST_BODY_LIMITS, b"other"), true).is_err());
    assert!(c.p1(s, &run, &model_proxy(s, &TEST_LIMITS, &TEST_BODY_LIMITS, b"other"), false).is_err());
    let ok = [RefReq::Done(b"abc".to_vec()), RefReq::Done(vec![])];
    assert_eq!(compare_reading("x", &ok, &good.forwarded), Ok(None));
    let more = [RefReq::Done(b"abc".to_vec()), RefReq::Done(vec![]), RefReq::Done(vec![])];
    assert!(compare_reading("x", &more, &good.forwarded).is_err());
    let shorter = [RefReq::DoneLen(2), RefReq::Done(vec![])];
    assert!(compare_reading("x", &shorter, &good.forwarded).is_err());
    let refused = [RefReq::Done(b"abc".to_vec()), RefReq::Refused("400".into())];
    assert!(matches!(compare_reading("x", &refused, &good.forwarded), Ok(Some(_))));
}
