//! Differential runner.
//!
//!   cargo run -p difftest -- corpus/                 all samples through all parsers
//!   cargo run -p difftest -- --bulk 200000           structured-random heads (see gen.rs)
//!   cargo run -p difftest -- --bulk 1 --seed 1234    reproduce one bulk input, verbosely
//!   cargo run -p difftest -- --bulk-requests 200000  structured-random whole requests (M2, R1-R6)
//!   cargo run -p difftest -- --bulk-requests 1 --seed 1234   reproduce one, verbosely
//!   cargo run -p difftest -- --proxy corpus/ --bulk-proxy 200000   M3: request-side proxy, P1-P7
//!   cargo run -p difftest -- --bulk-proxy 1 --seed 1234   reproduce one M3 stream, verbosely
//!   cargo run -p difftest -- --quiet --triage corpus/ --bulk 200000    grouped triage table only
//!   IRONHTTP_NGINX_ADDR=127.0.0.1:18080 cargo run -p difftest -- corpus/     also ask nginx
//!   (scripts/difftest.sh starts nginx, sets the variable and stops nginx again)
//!
//! Exit status 1 if: an invariant I1-I4 / R1-R6 is violated (difftest::invariants,
//! difftest::req_invariants), a sample contradicts one of its SAMPLES.md expectations, or a
//! disagreement is classified `BUG?` / `MISSING-DECISION?` (difftest::triage, difftest::reqdiff).

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use difftest::corpus::{self, Expect};
use difftest::httparse_ref::Httparse;
use difftest::hyper_ref::HyperRef;
use difftest::invariants::{Checker, Stats};
use difftest::ironhttp::{Ironhttp, TEST_LIMITS, TINY_LIMITS};
use difftest::model::{diagnose_limited, incomplete_permitted, LimitedModel};
use difftest::model::model_request;
use difftest::nginx_ref::Nginx;
use difftest::req_invariants::{ReqChecker, ReqStats};
use difftest::reqdiff::{self, RefObservation, RefVerdict};
use difftest::request::{self, RequestVerdict, TEST_BODY_LIMITS, TINY_BODY_LIMITS};
use difftest::triage::{self, Entry};
use difftest::{esc_max, gen, HeadParser, Observation, Verdict};

struct Args {
    dirs: Vec<PathBuf>,
    bulk: Option<u64>,
    bulk_requests: Option<u64>,
    /// `--no-refs`: request bulk runs without hyper/nginx (invariants and model only).
    no_refs: bool,
    seed: u64,
    verbose: bool,
    quiet: bool,
    triage: bool,
    /// `--proxy`: M3 mode (difftest::proxyrun) on the corpus dirs, plus `--bulk-proxy N`.
    proxy: bool,
    bulk_proxy: Option<u64>,
    /// M4: `--bulk-responses N` (difftest::connrun), `--bulk-conn N`.
    bulk_responses: Option<u64>,
    bulk_conn: Option<u64>,
}

fn usage() -> ! {
    eprintln!("usage: difftest [--verbose] [--quiet] [--triage] [--bulk N] [--bulk-requests N [--no-refs]] [--proxy] [--bulk-proxy N] [--bulk-responses N] [--bulk-conn N] [--seed S] [CORPUS_DIR ...]");
    std::process::exit(2)
}

fn parse_args() -> Args {
    let mut a = Args { dirs: Vec::new(), bulk: None, bulk_requests: None, no_refs: false, seed: 0, verbose: false, quiet: false, triage: false, proxy: false, bulk_proxy: None, bulk_responses: None, bulk_conn: None };
    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--bulk" => a.bulk = Some(it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage())),
            "--bulk-requests" => a.bulk_requests = Some(it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage())),
            "--no-refs" => a.no_refs = true,
            "--proxy" => a.proxy = true,
            "--bulk-proxy" => {
                a.proxy = true;
                a.bulk_proxy = Some(it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage()))
            }
            "--bulk-responses" => a.bulk_responses = Some(it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage())),
            "--bulk-conn" => a.bulk_conn = Some(it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage())),
            "--seed" => a.seed = it.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| usage()),
            "--verbose" | "-v" => a.verbose = true,
            "--quiet" | "-q" => a.quiet = true,
            "--triage" => a.triage = true,
            "-h" | "--help" => usage(),
            s if s.starts_with('-') => usage(),
            _ => a.dirs.push(PathBuf::from(arg)),
        }
    }
    if a.dirs.is_empty() && a.bulk.is_none() && a.bulk_requests.is_none() && a.bulk_proxy.is_none() && a.bulk_responses.is_none() && a.bulk_conn.is_none() {
        usage()
    }
    a
}

/// Column 0 is the parser under test; the others are what it is compared with.
fn lineup() -> Vec<Box<dyn HeadParser>> {
    let mut parsers: Vec<Box<dyn HeadParser>> = vec![
        Box::new(Ironhttp::default()),
        Box::new(LimitedModel(TEST_LIMITS)),
        // More header slots than ironhttp's max_fields, so the adapter's array size is never
        // the reason for a difference.
        Box::new(Httparse { max_headers: 4096 }),
        Box::new(HyperRef::new()),
    ];
    match Nginx::from_env() {
        Some(n) => parsers.push(Box::new(n)),
        None => eprintln!("note: {} not set - nginx column omitted (use scripts/difftest.sh)", difftest::nginx_ref::ADDR_ENV),
    }
    parsers
}

fn describe(v: &Verdict) -> String {
    match v {
        Verdict::Accept { method, target, headers } => {
            let hs: Vec<String> =
                headers.iter().map(|(n, v)| format!("{}: {}", esc_max(n, 30), esc_max(v, 40))).collect();
            format!("ACC {} {} [{}]", esc_max(method, 20), esc_max(target, 40), hs.join(", "))
        }
        other => other.kind().to_string(),
    }
}

#[derive(Default)]
struct Run {
    /// (reference, triage entry) -> (count, a few example inputs)
    triage: BTreeMap<(String, Entry), (u64, Vec<String>)>,
    /// reference -> number of inputs on which it agrees with ironhttp
    agree: BTreeMap<String, u64>,
    failures: Vec<String>,
    inputs: u64,
    stats: Stats,
    tiny_stats: Stats,
    // M2, whole requests
    req_triage: BTreeMap<(String, Entry), (u64, Vec<String>)>,
    req_agree: BTreeMap<String, u64>,
    req_inputs: u64,
    req_stats: ReqStats,
    req_tiny_stats: ReqStats,
    /// Reference accepts a request ironhttp refuses: (input, reference, what it framed).
    smuggle: Vec<String>,
}

struct Ctx {
    parsers: Vec<Box<dyn HeadParser>>,
    checker: Checker,
    tiny: Checker,
    /// Example inputs kept per triage group (env DIFFTEST_EXAMPLES, default 3).
    examples: usize,
    req_checker: ReqChecker,
    req_tiny: ReqChecker,
    hyper: HyperRef,
    nginx_body: Option<Nginx>,
}

impl Ctx {
    /// Run one input through everything; returns the observations for printing.
    fn process(&self, label: &str, bytes: &[u8], seed: u64, run: &mut Run) -> Vec<Observation> {
        run.inputs += 1;
        for (checker, stats) in [(&self.checker, &mut run.stats), (&self.tiny, &mut run.tiny_stats)] {
            if let Err(e) = checker.check(bytes, seed, stats) {
                run.failures.push(format!("{}: {}", label, e));
            }
        }
        let obs: Vec<Observation> = self.parsers.iter().map(|p| p.observe(bytes)).collect();
        let model = diagnose_limited(bytes, &TEST_LIMITS);
        for (p, o) in self.parsers.iter().zip(&obs).skip(1) {
            let incomplete_ok = incomplete_permitted(bytes, &TEST_LIMITS);
            match triage::classify(p.name(), &obs[0].verdict, o, p.fidelity(), &model, incomplete_ok) {
                None => *run.agree.entry(p.name().to_string()).or_default() += 1,
                Some(e) => {
                    let slot = run.triage.entry((p.name().to_string(), e)).or_default();
                    slot.0 += 1;
                    if slot.1.len() < self.examples {
                        slot.1.push(label.to_string());
                    }
                }
            }
        }
        obs
    }
}

impl Ctx {
    /// One input through the whole-request pipeline, the invariants R1-R6 (both limit sets),
    /// the model and the references. Returns ironhttp's and the model's verdicts and the
    /// reference observations.
    fn process_request(&self, label: &str, bytes: &[u8], seed: u64, refs: bool, run: &mut Run) -> (RequestVerdict, difftest::model::ReqDiag, Vec<(&'static str, RefObservation)>) {
        run.req_inputs += 1;
        for (checker, stats) in [(&self.req_checker, &mut run.req_stats), (&self.req_tiny, &mut run.req_tiny_stats)] {
            if let Err(e) = checker.check(bytes, seed, stats) {
                run.failures.push(format!("{}: {}", label, e));
            }
        }
        let iron = request::drive(bytes, &TEST_LIMITS, &TEST_BODY_LIMITS).verdict;
        let model = model_request(bytes, &TEST_LIMITS, &TEST_BODY_LIMITS);
        let waiting_ok = difftest::req_invariants::r1(bytes, &iron, &model, &TEST_LIMITS, &TEST_BODY_LIMITS).is_ok();
        let iron_requests = request::pipeline(bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, 64).iter().filter(|v| v.is_accept()).count();
        let mut obs = Vec::new();
        if refs {
            obs.push(("hyper", self.hyper.observe_request(bytes)));
            if let Some(n) = &self.nginx_body {
                obs.push(("nginx", n.observe_request(bytes)));
            }
        }
        for (name, o) in &obs {
            match reqdiff::classify(name, bytes, &iron, iron_requests, &model, o, waiting_ok) {
                None => *run.req_agree.entry(name.to_string()).or_default() += 1,
                Some(e) => {
                    if e.group.starts_with(reqdiff::SMUGGLE) && !e.group.contains("head (M1") {
                        let framed = match &o.first {
                            RefVerdict::Accept { body_len: Some(l) } => format!("frames a {}-octet body, serves {} request(s)", l, o.requests),
                            _ => format!("serves {} request(s)", o.requests),
                        };
                        if run.smuggle.len() < 400 {
                            run.smuggle.push(format!("{} | {} {} | ironhttp {} ({})", label, name, framed, iron.describe(), model.reason));
                        }
                    }
                    let slot = run.req_triage.entry((name.to_string(), e)).or_default();
                    slot.0 += 1;
                    if slot.1.len() < self.examples {
                        slot.1.push(label.to_string());
                    }
                }
            }
        }
        (iron, model, obs)
    }
}

fn run_corpus_requests(samples: &[corpus::Sample], ctx: &Ctx, args: &Args, run: &mut Run) {
    if !args.quiet {
        println!();
        println!("# M2 whole-request run: head + framing + body decoder; limits {:?} {:?}", TEST_LIMITS, TEST_BODY_LIMITS);
        println!("# ironhttp: accept(consumed, body_len) / reject-head / reject-framing / reject-body / incomplete; refs: verdict on the first request + notes");
    }
    let w = samples.iter().map(|s| s.rel.len()).max().unwrap_or(10);
    let mut waiting = Vec::new();
    for s in samples {
        let (iron, model, obs) = ctx.process_request(&s.rel, &s.bytes, 0, true, run);
        if !args.quiet {
            let refs: Vec<String> = obs
                .iter()
                .map(|(n, o)| match &o.first {
                    RefVerdict::Accept { body_len: Some(l) } => format!("{}=ACC({})", n, l),
                    other => format!("{}={}", n, other.kind()),
                })
                .collect();
            let notes: Vec<&str> = obs.iter().map(|(_, o)| o.note.as_str()).collect();
            println!("{:w$}  {:36}  {:5}  {}  | {}", s.rel, corpus::request_expect_str(&iron), model.verdict.kind(), refs.join(" "), notes.join("; "), w = w);
        }
        match corpus::request_expectation_met(s, &iron, &model) {
            Ok(Some(why)) => waiting.push(format!("{} ({})", s.rel, why)),
            Ok(None) => {}
            Err(e) => run.failures.push(format!("EXPECTATION (M2) {}: {}", s.rel, e)),
        }
    }
    println!("# M2 expectations checked for {} samples; permitted waiting answers: {}", samples.len(), waiting.join(", "));
}

fn run_bulk_requests(n: u64, seed: u64, ctx: &Ctx, args: &Args, run: &mut Run) {
    println!("# Bulk whole-request run: {} generated requests, seeds {}..{}, references: {}", n, seed, seed + n, if args.no_refs { "none" } else if ctx.nginx_body.is_some() { "hyper, nginx" } else { "hyper" });
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    for s in seed..seed + n {
        let (bytes, what) = gen::bulk_request(s);
        let label = format!("req-seed {} [{}]", s, what);
        let (iron, model, obs) = ctx.process_request(&label, &bytes, s, !args.no_refs, run);
        let mut key = format!("ironhttp={} model={}", iron.kind(), model.verdict.kind());
        for (nm, o) in &obs {
            key.push_str(&format!(" {}={}", nm, o.first.kind()));
        }
        *kinds.entry(key).or_default() += 1;
        if n == 1 || args.verbose {
            println!("{}: {}", label, esc_max(&bytes, 600));
            println!("  ironhttp {}
  model    {} {}", difftest::req_invariants::show(&iron), difftest::req_invariants::show(&model.verdict), model.reason);
            for (nm, o) in &obs {
                println!("  {:8} {:?} requests {}  {}", nm, o.first, o.requests, o.note);
            }
        }
    }
    println!("# Verdict combinations (whole requests)");
    for (k, c) in &kinds {
        println!("  {:8}  {}", c, k);
    }
}

fn run_corpus(dirs: &[PathBuf], ctx: &Ctx, args: &Args, run: &mut Run) {
    let mut samples = Vec::new();
    for d in dirs {
        match corpus::load(d) {
            Ok(s) => samples.extend(s),
            Err(e) => {
                run.failures.push(format!("{}: {}", d.display(), e));
                return;
            }
        }
    }
    let names: Vec<&str> = ctx.parsers.iter().map(|p| p.name()).collect();
    if !args.quiet {
        println!("# Corpus run: {} samples, parsers: {}", samples.len(), names.join(", "));
        println!("# ACC = head accepted, REJ = rejected, INC = wants more input, n/a = reference unreachable");
        println!("# ironhttp limits: {:?}", TEST_LIMITS);
        println!();
    }
    let w = samples.iter().map(|s| s.rel.len()).max().unwrap_or(10);
    if !args.quiet {
        print!("{:w$}  {:11}", "sample", "expect", w = w);
        for n in &names {
            print!("  {:8}", n);
        }
        println!("  notes");
    }
    let mut d017 = Vec::new();
    for s in &samples {
        let obs = ctx.process(&s.rel, &s.bytes, 0, run);
        if !args.quiet {
            print!("{:w$}  {:11}", s.rel, s.expect.as_str(), w = w);
            for o in &obs {
                print!("  {:8}", o.verdict.kind());
            }
            let notes: Vec<String> = obs
                .iter()
                .zip(&names)
                .filter(|(o, n)| !o.note.is_empty() && **n != "httparse")
                .map(|(o, n)| format!("{}: {}", n, o.note))
                .collect();
            println!("  {}", notes.join("; "));
            if args.verbose {
                for (o, n) in obs.iter().zip(&names) {
                    println!("      {:8} {}", n, describe(&o.verdict));
                }
            }
        }
        match corpus::expectation_met(s, &obs[0].verdict) {
            Ok(true) => d017.push(s.rel.clone()),
            Ok(false) => {}
            Err(e) => run.failures.push(format!("EXPECTATION {}: {}", s.rel, e)),
        }
    }
    println!();
    println!("# SAMPLES.md expectations checked against ironhttp for {} samples", samples.len());
    println!("# {} `reject-head` samples are answered Incomplete rather than Reject (D-017: no CRLF CRLF in the sample):", d017.len());
    for r in &d017 {
        println!("    {}", r);
    }
    let _ = Expect::HeadOk;
    run_corpus_requests(&samples, ctx, args, run);
}

fn run_bulk(n: u64, seed: u64, ctx: &Ctx, args: &Args, run: &mut Run) {
    let names: Vec<&str> = ctx.parsers.iter().map(|p| p.name()).collect();
    println!("# Bulk run: {} generated inputs, seeds {}..{}", n, seed, seed + n);
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    for s in seed..seed + n {
        let (bytes, what) = gen::bulk_input(s);
        let obs = ctx.process(&format!("seed {} [{}]", s, what), &bytes, s, run);
        let key: Vec<String> = obs.iter().zip(&names).map(|(o, n)| format!("{}={}", n, o.verdict.kind())).collect();
        *kinds.entry(key.join(" ")).or_default() += 1;
        if n == 1 || args.verbose {
            println!("seed {} [{}]: {}", s, what, esc_max(&bytes, 400));
            for (o, nm) in obs.iter().zip(&names) {
                println!("  {:8} {}  {}", nm, describe(&o.verdict), o.note);
            }
        }
    }
    println!("# Verdict combinations");
    for (k, c) in &kinds {
        println!("  {:8}  {}", c, k);
    }
}

fn main() -> ExitCode {
    let args = parse_args();
    if args.bulk_responses.is_some() || args.bulk_conn.is_some() {
        // M4 (response side and connection), see difftest::connrun.
        let mut ok = true;
        if let Some(n) = args.bulk_responses {
            ok &= difftest::connrun::run_bulk_responses(n, args.seed, args.verbose, !args.no_refs);
        }
        if let Some(n) = args.bulk_conn {
            ok &= difftest::connrun::run_bulk_conn(n, args.seed, args.verbose);
        }
        return if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    }
    if args.proxy {
        let m3 = difftest::proxyrun::M3Args { dirs: args.dirs.clone(), bulk: args.bulk_proxy, seed: args.seed, verbose: args.verbose, no_refs: args.no_refs };
        return if difftest::proxyrun::run(&m3) == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    }
    let examples = std::env::var("DIFFTEST_EXAMPLES").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let nginx_body = Nginx::body_from_env();
    if nginx_body.is_none() {
        eprintln!("note: {} not set - nginx omitted from the M2 (whole-request) comparison", difftest::nginx_ref::BODY_ADDR_ENV);
    }
    let ctx = Ctx {
        parsers: lineup(),
        checker: Checker::new(TEST_LIMITS),
        tiny: Checker::new(TINY_LIMITS),
        examples,
        req_checker: ReqChecker::new(TEST_LIMITS, TEST_BODY_LIMITS),
        req_tiny: ReqChecker::new(TINY_LIMITS, TINY_BODY_LIMITS),
        hyper: HyperRef::new(),
        nginx_body,
    };
    let mut run = Run::default();
    if !args.dirs.is_empty() {
        run_corpus(&args.dirs, &ctx, &args, &mut run);
    }
    if let Some(n) = args.bulk {
        println!();
        run_bulk(n, args.seed, &ctx, &args, &mut run);
    }
    if let Some(n) = args.bulk_requests {
        println!();
        run_bulk_requests(n, args.seed, &ctx, &args, &mut run);
    }

    println!();
    println!("# Invariants I1-I4 (difftest::invariants) over {} inputs", run.inputs);
    println!("  limits {:?}\n    {:?}", TEST_LIMITS, run.stats);
    println!("  limits {:?}\n    {:?}", TINY_LIMITS, run.tiny_stats);

    println!();
    println!("# ironhttp compared with each reference: agreement");
    for (name, n) in &run.agree {
        println!("  {:9} agrees on {} of {}", name, n, run.inputs);
    }
    println!();
    println!("# Disagreements, grouped (count, class, group; examples)");
    let mut suspicious = 0;
    for ((name, e), (count, examples)) in &run.triage {
        if args.triage {
            println!("| {} | {} | {} | {} | {} |", name, e.class, count, e.group, examples.join("; "));
        } else {
            println!("  {:9} {:8} {:17} {}", name, count, e.class, e.group);
            println!("            e.g. {}", examples.join("; "));
        }
        if e.class == triage::BUG || e.class == triage::MISSING {
            suspicious += count;
        }
    }
    if run.req_inputs > 0 {
        println!();
        println!("# M2 invariants R1-R6 (difftest::req_invariants) over {} inputs", run.req_inputs);
        println!("  limits {:?} {:?}\n    {:?}", TEST_LIMITS, TEST_BODY_LIMITS, run.req_stats);
        println!("  limits {:?} {:?}\n    {:?}", TINY_LIMITS, TINY_BODY_LIMITS, run.req_tiny_stats);
        println!();
        println!("# M2: ironhttp compared with each reference on whole requests: agreement");
        for (name, n) in &run.req_agree {
            println!("  {:9} agrees on {} of {}", name, n, run.req_inputs);
        }
        println!();
        println!("# M2 disagreements, grouped (count, class, group; examples)");
        for ((name, e), (count, examples)) in &run.req_triage {
            if args.triage {
                println!("| {} | {} | {} | {} | {} |", name, e.class, count, e.group, examples.join("; "));
            } else {
                println!("  {:9} {:8} {:17} {}", name, count, e.class, e.group);
                println!("            e.g. {}", examples.join("; "));
            }
            if e.class == triage::BUG || e.class == triage::MISSING {
                suspicious += count;
            }
        }
        if !run.smuggle.is_empty() {
            println!();
            println!("# M2: a reference ACCEPTS (and frames) a request that ironhttp refuses in framing/body ({} shown):", run.smuggle.len().min(200));
            for l in run.smuggle.iter().take(200) {
                println!("  {}", l);
            }
        }
    }
    println!();
    if !run.failures.is_empty() {
        println!("# FAILURES ({})", run.failures.len());
        for f in run.failures.iter().take(50) {
            println!("{}", f);
        }
    }
    println!("# RESULT: {} invariant/expectation failures, {} disagreements classified BUG?/MISSING-DECISION?", run.failures.len(), suspicious);
    if run.failures.is_empty() && suspicious == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
