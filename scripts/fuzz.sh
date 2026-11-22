#!/usr/bin/env bash
# Fuzz ironhttp for N seconds, seeded with the attack corpus.
#
#   scripts/fuzz.sh 20                 run fuzz_head (M1: head parser, I1-I4) for 20 s
#   scripts/fuzz.sh 300 fuzz_head      same, target named explicitly
#   scripts/fuzz.sh 300 fuzz_request   M2: whole requests (head + framing + body), R1-R6
#   scripts/fuzz.sh 330 fuzz_proxy     M3: request-side proxy on client streams, P1-P7
#   scripts/fuzz.sh 660 fuzz_conn      M4: connection core on arbitrary event interleavings
#
# Needs cargo-fuzz and a nightly toolchain *in addition to* the pinned one
# (rustup toolchain install nightly; cargo install cargo-fuzz). Only this script uses nightly.
# libFuzzer's own findings go to fuzz/corpus/<target>/ (git-ignored); crashes to fuzz/artifacts/.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.cargo/bin:$PATH"
SECONDS_TO_RUN="${1:-20}"
TARGET="${2:-fuzz_head}"
case "$SECONDS_TO_RUN" in ''|*[!0-9]*) echo "usage: scripts/fuzz.sh <seconds> [target]" >&2; exit 2 ;; esac

# Seeds: every sample of the corpus (read-only for libFuzzer: only the first directory is written).
SEEDS=()
for d in corpus/valid corpus/attacks/*/; do SEEDS+=("$ROOT/${d%/}"); done
mkdir -p "fuzz/corpus/$TARGET"

# Own target dir (fuzz/target): never shares a lock or cache with `cargo verus`.
# -max_len: heads of interest are small; the oversized A15 seeds are truncated by libFuzzer.
# fuzz_request seeds additionally get libFuzzer's dictionary of framing tokens (fuzz/request.dict).
EXTRA=()
if [ "$TARGET" = fuzz_request ] && [ -f fuzz/request.dict ]; then EXTRA+=(-dict="$ROOT/fuzz/request.dict"); fi
if [ "$TARGET" = fuzz_proxy ] && [ -f fuzz/proxy.dict ]; then EXTRA+=(-dict="$ROOT/fuzz/proxy.dict"); fi
# fuzz_conn (M4): its input is an event program, not a request; the corpus samples are still
# useful raw chunks, plus libFuzzer's own corpus and the op/response dictionary.
if [ "$TARGET" = fuzz_conn ] && [ -f fuzz/conn.dict ]; then EXTRA+=(-dict="$ROOT/fuzz/conn.dict"); fi
exec cargo +nightly fuzz run "$TARGET" "$ROOT/fuzz/corpus/$TARGET" "${SEEDS[@]}" -- \
  -max_total_time="$SECONDS_TO_RUN" -max_len=4096 -timeout=10 -print_final_stats=1 "${EXTRA[@]}"
