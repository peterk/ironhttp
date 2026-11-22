//! M3 runner (`difftest --proxy [corpus dirs] [--bulk-proxy N]`): P1-P7 on corpus samples and
//! generated streams, P2 with hyper and (if `IRONHTTP_NGINX_BODY_ADDR` is set) nginx, and the
//! input-side triage: which inputs the proxy refuses although hyper / nginx would serve the
//! first request, grouped by the decision (D-xxx) the model names.

use std::collections::BTreeMap;
use std::path::PathBuf;

use crate::hyper_ref::HyperRef;
use crate::ironhttp::{TEST_LIMITS, TINY_LIMITS};
use crate::nginx_ref::Nginx;
use crate::proxy::{Status, TEST_PSEUDONYM};
use crate::proxy_invariants::{ProxyChecker, ProxyStats};
use crate::proxy_model::{model_proxy, ProxyModel};
use crate::reqdiff::RefVerdict;
use crate::request::{TEST_BODY_LIMITS, TINY_BODY_LIMITS};
use crate::{corpus, esc_max, gen_proxy};

pub struct M3Args {
    pub dirs: Vec<PathBuf>,
    pub bulk: Option<u64>,
    pub seed: u64,
    pub verbose: bool,
    /// No hyper / nginx (P2 with the offline readers only; no input triage).
    pub no_refs: bool,
}

#[derive(Default)]
struct Tally {
    /// (reference, group) -> (count, examples)
    groups: BTreeMap<(String, String), (u64, Vec<String>)>,
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, reference: &str, group: String, example: String) {
        let e = self.groups.entry((reference.to_string(), group)).or_default();
        e.0 += 1;
        if e.1.len() < 3 {
            e.1.push(example);
        }
    }
}

/// Request numbers in a refusal text vary per input ("request 3", "2 req"); group without
/// them (status codes are kept).
fn normalise(g: &str) -> String {
    let mut out = String::new();
    let w: Vec<&str> = g.split(' ').collect();
    for (i, x) in w.iter().enumerate() {
        let num = x.trim_start_matches('(').chars().all(|c| c.is_ascii_digit()) && !x.is_empty();
        let after_request = i > 0 && w[i - 1] == "request";
        let before_req = w.get(i + 1) == Some(&"req");
        if !out.is_empty() {
            out.push(' ');
        }
        if num && (after_request || before_req) {
            out.push_str(&x.chars().map(|c| if c.is_ascii_digit() { '#' } else { c }).collect::<String>());
        } else {
            out.push_str(x);
        }
    }
    out
}

struct Ctx {
    test: ProxyChecker,
    tiny: ProxyChecker,
    hyper: Option<HyperRef>,
    nginx: Option<Nginx>,
}

fn one(ctx: &Ctx, name: &str, bytes: &[u8], seed: u64, st: &mut [ProxyStats; 2], t: &mut Tally, expect: Option<&str>, triage_input: bool) {
    let m: ProxyModel = model_proxy(bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
    if let Some(e) = expect {
        if !e.is_empty() && m.expect_str() != e {
            t.failures.push(format!("{}: SAMPLES.md says {}, model {} ({})", name, e, m.expect_str(), m.reason));
        }
    }
    match ctx.test.check(bytes, seed, &mut st[0], ctx.hyper.as_ref(), ctx.nginx.as_ref()) {
        Ok(refusals) => {
            for (r, g, ex) in refusals {
                t.add(r, format!("P2 reference stricter on the OUTPUT: {}", normalise(&g)), format!("{}: {}", name, ex));
            }
        }
        Err(e) => t.failures.push(format!("{}: {}", name, e)),
    }
    if let Err(e) = ctx.tiny.check(bytes, seed, &mut st[1], None, None) {
        t.failures.push(format!("{} (tiny limits): {}", name, e));
    }
    // Input-side triage: the proxy refuses the first request, a reference serves it.
    if triage_input && m.status == Status::Rejected && m.complete() == 0 {
        if let Some(h) = &ctx.hyper {
            if let RefVerdict::Accept { .. } = h.observe_request(bytes).first {
                t.add("hyper", format!("INPUT refused by the proxy, served by hyper: {}", m.reason), format!("{}: {}", name, esc_max(bytes, 160)));
            }
        }
        if let Some(n) = &ctx.nginx {
            if let RefVerdict::Accept { .. } = n.observe_request(bytes).first {
                t.add("nginx", format!("INPUT refused by the proxy, served by nginx: {}", m.reason), format!("{}: {}", name, esc_max(bytes, 160)));
            }
        }
    }
}

/// Returns the number of failures (invariant violations, SAMPLES.md mismatches).
pub fn run(a: &M3Args) -> usize {
    let nginx = if a.no_refs { None } else { Nginx::body_from_env() };
    if nginx.is_none() && !a.no_refs {
        eprintln!("note: {} not set - nginx omitted from P2", crate::nginx_ref::BODY_ADDR_ENV);
    }
    let ctx = Ctx {
        test: ProxyChecker::new(TEST_LIMITS, TEST_BODY_LIMITS),
        tiny: ProxyChecker::new(TINY_LIMITS, TINY_BODY_LIMITS),
        hyper: if a.no_refs { None } else { Some(HyperRef::new()) },
        nginx,
    };
    let mut st = [ProxyStats::default(), ProxyStats::default()];
    let mut t = Tally::default();
    let mut corpus_n = 0;
    for d in &a.dirs {
        let samples = corpus::load(d).unwrap_or_else(|e| panic!("{}: {}", d.display(), e));
        for s in samples {
            corpus_n += 1;
            for seed in [0u64, 8] {
                one(&ctx, &s.rel, &s.bytes, seed, &mut st, &mut t, Some(&s.expect_proxy), seed == 0);
            }
            if a.verbose {
                let m = model_proxy(&s.bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
                println!("{:70} {:32} {}", s.rel, m.expect_str(), m.reason);
            }
        }
    }
    let mut bulk_n = 0;
    if let Some(n) = a.bulk {
        for seed in a.seed..a.seed + n {
            let (bytes, what) = gen_proxy::bulk_proxy_stream(seed);
            bulk_n += 1;
            if n == 1 || a.verbose {
                let m = model_proxy(&bytes, &TEST_LIMITS, &TEST_BODY_LIMITS, TEST_PSEUDONYM);
                println!("seed {} [{}]: {}\n  model: {} {}\n  output: {}", seed, what, esc_max(&bytes, 600), m.expect_str(), m.reason, esc_max(&m.output, 600));
            }
            one(&ctx, &format!("seed {} [{}]", seed, what), &bytes, seed, &mut st, &mut t, None, true);
        }
    }
    println!("# M3 proxy: {} corpus samples (seeds 0 and 8: byte by byte), {} generated streams", corpus_n, bulk_n);
    println!("  test limits {:?} {:?}\n    {:?}", TEST_LIMITS, TEST_BODY_LIMITS, st[0]);
    println!("  tiny limits {:?} {:?}\n    {:?}", TINY_LIMITS, TINY_BODY_LIMITS, st[1]);
    println!("  P2 readers: ironhttp {} / httparse+framer {} / hyper {} / nginx {} outputs re-read", st[0].reread_ironhttp, st[0].reread_httparse, st[0].reread_hyper, st[0].reread_nginx);
    println!();
    println!("# M3 groups (reference, count, group; examples)");
    for ((r, g), (c, ex)) in &t.groups {
        println!("  {:6} {:7} {}", r, c, g);
        for e in ex {
            println!("           e.g. {}", e);
        }
    }
    println!();
    if !t.failures.is_empty() {
        println!("# M3 FAILURES ({})", t.failures.len());
        for f in t.failures.iter().take(30) {
            println!("{}", f);
        }
    }
    println!("# M3 RESULT: {} failures", t.failures.len());
    t.failures.len()
}
