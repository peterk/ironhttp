# Guide for subagents working on ironhttp

Read this first. The lead (orchestrator) owns the plan; you own only the files named in your brief.

## Project
A formally verified HTTP/1.1 proxy. `core/` (crate `ironhttp-core`) is a pure, synchronous,
sans-IO state machine verified with Verus. `shell/` (M5) is an unverified tokio byte pump.
Headline theorem (M3): the proxy is immune to request smuggling.
Reference specs: RFC 9110, RFC 9112 (fetch from https://www.rfc-editor.org/rfc/rfc9112.txt and
rfc9110.txt and read the cited sections *verbatim* — do not work from memory).

## Environment
- PATH needs: `export PATH="$HOME/.cargo/bin:$HOME/.local/verus/verus-x86-linux:$PATH"`
- Verus is pinned: 0.2026.11.02.8bf68ee, rustc 1.99.1, vstd crate `=0.0.0-2026-11-01-0251`.
- Verus syntax evolves. Before writing code, consult the current docs
  (https://verus-lang.github.io/verus/guide/ and https://verus-lang.github.io/verus/verusdoc/vstd/)
  and the vstd source at `~/.cargo/registry/src/*/vstd-0.0.0-2026-11-01-0251/` (grep it — it is
  the ground truth for available lemmas and specs for Vec/slice/Seq/Option).
- Verify:  `cargo verus verify -p ironhttp-core` (from repo root). Fast iteration on one module:
  `cargo verus verify -p ironhttp-core -- --verify-module <path::to::module>`
  (also `--verify-function <name>`; `--expand-errors`, `--profile` for debugging).
- The gate: `scripts/check.sh` (read it). Nothing counts as verified unless it prints CHECK PASSED.
- The machine has 4 cores / 7 GB. Other agents may be running cargo at the same time; cargo
  serialises on the target-dir lock, so a command may wait a while — that is not a hang.
- Do not `git commit`. Do not edit files outside your ownership. Do not install system packages
  without saying so in your report.

## Hard rules for core/ (check.sh enforces; banned tokens are banned even in comments)
- No `assume(false)`, no `admit()`. Any `assume(..)`, `external_body`, `verifier::external`,
  `assume_specification`, `axiom` needs a `TCB-<n>` tag and a row in TCB.md — and in practice
  you must NOT add one: report to the lead instead.
- No `unsafe`. No `unwrap`/`expect`/`panic!`/`unreachable!`/`assert!` etc. No std::io/net/fs, no async.
- Every loop and recursive fn has a `decreases` (no termination opt-outs).
- All code inside `verus! { ... }`; the block must open with a line `verus! {` and close with a
  line `} // verus!`. Outside it only `use`/`mod` lines and comments.
- core depends on vstd only.

## Layout and ownership
- `core/src/spec/**`  — spec fns, ghost/spec types, theorem *statements* (as `spec fn ... -> bool`)
  and exec *contracts* (as spec predicates). Written by the spec author. Frozen by the lead via
  SPEC.lock; after that nobody but the lead changes it. Small, clear, auditable by a human; every
  definition cites the exact RFC section + ABNF rule.
- `core/src/**` (not spec/, not adversarial/) — exec code and proofs. Written by the implementer/prover.
- `core/src/adversarial/**` — proof obligations written by the adversarial reviewer.
- `SPEC_DECISIONS.md` — every place the RFC leaves room (SHOULD/MAY/leniency): we choose strict
  and reject, and log it. `TCB.md` — everything trusted.
- `corpus/` — attack corpus (INDEX.md + raw byte samples).

## Reporting back
End with a concise report: what you did, files touched, exact command output proving your
acceptance criteria, anything you are UNSURE about (never hide doubts — the lead must flag
them to the user), and anything you could not do. If the spec seems wrong or a proof is
blocked: stop and report options; never weaken a spec or add a trusted escape hatch yourself.
