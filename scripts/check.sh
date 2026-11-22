#!/usr/bin/env bash
# ironhttp gate. NOTHING may be reported as "verified" unless this script exits 0.
#
# Enforces the hard rules:
#   1. Pinned Verus verifies all of core/ with zero errors.
#   2. No assume(false)/admit(). Every trusted escape hatch (assume, external_body,
#      external, assume_specification, axiom) carries a TCB-<n> tag that is listed in TCB.md.
#   3. No unsafe, no panicking constructs, no I/O, no async in core/.
#   4. No opt-outs from termination checking (Verus requires `decreases` on every
#      loop and recursive fn by default; the opt-out attributes are banned).
#   5. All code in core/ lives inside `verus! { ... }` (code outside is NOT verified).
#   6. Frozen spec files match SPEC.lock.
#   7. core/ depends on vstd only.
#
# Token scans are deliberately textual and conservative: banned tokens are banned
# even inside comments and strings, so there is nothing to parse around.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.cargo/bin:${VERUS_HOME:-$HOME/.local/verus}/verus-x86-linux:$PATH"

FAIL=0
fail() { echo "FAIL: $*" >&2; FAIL=1; }
ok()   { echo "ok:   $*"; }
section() { echo; echo "== $* =="; }

CORE_SRC=core/src
mapfile -t FILES < <(find "$CORE_SRC" -name '*.rs' | sort)

# ---------------------------------------------------------------- 0. pin
section "Verus pin"
# shellcheck disable=SC1090
source <(grep -E '^[A-Z0-9_]+=' VERUS_VERSION)
INSTALLED="$(verus --version 2>/dev/null | sed -n 's/^ *Version: *//p')"
if [ "$INSTALLED" = "$VERUS_RELEASE" ]; then ok "verus $INSTALLED"; else
  fail "verus version '$INSTALLED' != pinned '$VERUS_RELEASE' (run scripts/install-verus.sh)"; fi
grep -q "^vstd = \"=${VSTD_CRATE}\"\$" core/Cargo.toml || fail "core/Cargo.toml must pin vstd = \"=${VSTD_CRATE}\""

# ---------------------------------------------------------------- 7. deps
section "core dependencies"
DEPS="$(awk '/^\[dependencies\]/{f=1;next} /^\[/{f=0} f && /^[a-zA-Z0-9_-]+ *=/{print $1}' core/Cargo.toml | tr '\n' ' ')"
if [ "$DEPS" = "vstd " ]; then ok "core depends on vstd only"; else fail "core dependencies must be exactly 'vstd', found: $DEPS"; fi
grep -Eq '^\[(dev-dependencies|build-dependencies|features)\]' core/Cargo.toml && fail "core/Cargo.toml: dev/build-dependencies and features are not allowed"

# ---------------------------------------------------------------- 2/3/4. banned tokens
section "banned constructs in core/"
ban() { # ban <description> <ERE>
  local out
  out="$(grep -nE -- "$2" "${FILES[@]}" /dev/null)"
  if [ -n "$out" ]; then fail "$1:"; echo "$out" | sed 's/^/        /' >&2; fi
}
ban "assume(false) is forbidden"            'assume[[:space:]]*\([[:space:]]*false'
ban "admit() is forbidden"                  '\badmit[[:space:]]*\('
ban "termination opt-out is forbidden"      'exec_allows_no_decreases_clause|no_decreases|may_not_terminate|assume_termination'
ban "verification opt-out is forbidden"     'verifier::verify[[:space:]]*\(|verifier::trusted|verus::trusted|rlimit[[:space:]]*\([[:space:]]*infinity'
ban "unsafe is forbidden"                   '\bunsafe\b'
ban "panicking construct is forbidden"      '\.unwrap[[:space:]]*\(|\.expect[[:space:]]*\(|\.unwrap_unchecked|\bpanic!|\bunreachable!|\btodo!|\bunimplemented!|\bassert!|\bassert_eq!|\bassert_ne!|\bdebug_assert'
ban "I/O, async, threads are forbidden"     '\bstd::(io|net|fs|thread|sync|process|env|time|os)\b|\btokio\b|\basync\b|\.await\b|\bprintln!|\beprintln!|\bprint!|\bdbg!'
ban "interior mutability/raw memory is forbidden" '\b(RefCell|UnsafeCell|PCell|PPtr|PointsTo|raw_ptr|transmute|MaybeUninit|static[[:space:]]+mut)\b'
for f in "${FILES[@]}"; do :; done
grep -q '^#!\[forbid(unsafe_code)\]' "$CORE_SRC/lib.rs" || fail "core/src/lib.rs must have #![forbid(unsafe_code)]"
[ $FAIL -eq 0 ] && ok "no banned constructs"

# ---------------------------------------------------------------- 2. TCB cross-check
section "TCB cross-check"
TRUSTED_RE='\bassume[[:space:]]*\(|external_body|verifier::external|assume_specification|external_fn_specification|external_type_specification|\baxiom\b'
TCB_IDS_MD="$(grep -oE '^\| *TCB-[0-9]+ *\|' TCB.md | grep -oE 'TCB-[0-9]+' | sort -u)"
USED_IDS=""
while IFS= read -r hit; do
  [ -z "$hit" ] && continue
  file="${hit%%:*}"; rest="${hit#*:}"; line="${rest%%:*}"
  start=$(( line > 3 ? line - 3 : 1 ))
  id="$(sed -n "${start},${line}p" "$file" | grep -oE 'TCB-[0-9]+' | tail -1)"
  if [ -z "$id" ]; then
    fail "trusted construct without a TCB-<n> tag (same line or up to 3 lines above): $hit"
  elif ! echo "$TCB_IDS_MD" | grep -qx "$id"; then
    fail "$id used at $file:$line is not listed in TCB.md"
  else
    USED_IDS="$USED_IDS $id"
  fi
done < <(grep -nE -- "$TRUSTED_RE" "${FILES[@]}" /dev/null)
for id in $TCB_IDS_MD; do
  echo "$USED_IDS" | grep -qw "$id" || fail "$id is listed in TCB.md but no longer used in core/ (stale entry)"
done
N_TRUSTED="$(echo $USED_IDS | wc -w)"
[ $FAIL -eq 0 ] && ok "$N_TRUSTED trusted construct(s) in core/, all listed in TCB.md"

# ---------------------------------------------------------------- 5. everything inside verus!
section "all core code is inside verus! { }"
for f in "${FILES[@]}"; do
  out="$(awk '
    /^verus! *\{ *$/              { if (inv) { print FILENAME ":" NR ": nested verus!"; } inv=1; next }
    /^\} *\/\/ *verus! *$/        { if (!inv) { print FILENAME ":" NR ": stray verus! close"; } inv=0; next }
    inv                           { next }
    /^[[:space:]]*$/              { next }
    /^[[:space:]]*\/\//           { next }
    /^(pub(\([a-z]+\))? +)?(use|mod) +[A-Za-z0-9_:{}, *]+;[[:space:]]*(\/\/.*)?$/ { next }
    /^#!\[forbid\(unsafe_code\)\]$/ { next }
    /^#!?\[(cfg|cfg_attr|allow|deny|warn)\(.*\)\]$/ { next }
                                  { print FILENAME ":" NR ": code outside verus!{}: " $0 }
    END                           { if (inv) print FILENAME ": unterminated verus! block (close with a line `} // verus!`)" }
  ' "$f")"
  [ -n "$out" ] && { fail "unverified code outside verus!:"; echo "$out" | sed 's/^/        /' >&2; }
done
ban "macro_rules / proc-macro escape hatches are forbidden" '\bmacro_rules!|#\[verus_verify|#\[verus_spec'
[ $FAIL -eq 0 ] && ok "no code outside verus! blocks"

# ---------------------------------------------------------------- 6. spec freeze
section "frozen spec (SPEC.lock)"
if [ -f SPEC.lock ]; then
  if sha256sum --quiet -c SPEC.lock; then ok "frozen spec files unchanged"; else fail "spec files differ from SPEC.lock (only the lead may re-freeze: scripts/spec-freeze.sh)"; fi
  if [ -d "$CORE_SRC/spec" ]; then
    while IFS= read -r f; do
      grep -q "  $f\$" SPEC.lock || fail "spec file $f is not in SPEC.lock"
    done < <(find "$CORE_SRC/spec" -name '*.rs' | sort)
  fi
else
  ok "no SPEC.lock yet (nothing frozen)"
fi

# ---------------------------------------------------------------- 1. verify
section "Verus verification of core/"
# Force re-verification so a cached build can never mask a failure.
cargo clean -p ironhttp-core --quiet 2>/dev/null
LOG="$(mktemp)"
cargo verus verify -p ironhttp-core 2>&1 | tee "$LOG" | grep -vE '^\s*(Compiling|Downloaded|Downloading|Locking|Updating|Adding)' | tail -40
VERUS_RC=${PIPESTATUS[0]}
RESULT="$(grep -E 'verification results::' "$LOG" | tail -1)"
rm -f "$LOG"
if [ "$VERUS_RC" -ne 0 ]; then fail "cargo verus verify exited with $VERUS_RC"; fi
if echo "$RESULT" | grep -Eq 'verification results:: [1-9][0-9]* verified, 0 errors'; then
  ok "$RESULT"
else
  fail "expected 'N verified, 0 errors' with N>0, got: '${RESULT:-<no result line>}'"
fi

# ---------------------------------------------------------------- build + tests
section "plain cargo build + tests (ghost code erased)"
if cargo build --workspace --quiet 2>&1 | tail -20 && [ "${PIPESTATUS[0]}" -eq 0 ]; then ok "cargo build --workspace"; else fail "cargo build --workspace"; fi
if cargo test --workspace --quiet 2>&1 | tail -30 && [ "${PIPESTATUS[0]}" -eq 0 ]; then ok "cargo test --workspace"; else fail "cargo test --workspace"; fi

# ---------------------------------------------------------------- corpus
section "attack corpus index"
if [ -x scripts/check-corpus.sh ]; then STRICT_CORPUS=1 scripts/check-corpus.sh || fail "attack corpus check"; else ok "no corpus check yet"; fi

echo
if [ $FAIL -eq 0 ]; then echo "CHECK PASSED"; exit 0; else echo "CHECK FAILED" >&2; exit 1; fi
