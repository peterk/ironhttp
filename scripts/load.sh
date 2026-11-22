#!/usr/bin/env bash
# Load test of the M5 shell (release build, in-process upstream echoing x-req-id).
#   scripts/load.sh                 200 connections x 200 keep-alive requests
#   IRONHTTP_LOAD_CONNS=500 IRONHTTP_LOAD_REQS=50 scripts/load.sh
# Prints one "LOAD:" line: throughput, p50/p99 latency, mismatched pairings (must be 0).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.cargo/bin:$PATH"
ulimit -n 65536 2>/dev/null || ulimit -n 8192 2>/dev/null || true
RUST_LOG="${RUST_LOG:-error}" cargo test -q --release -p ironhttp-shell --test load -- --ignored --nocapture 2>&1 | grep -E '^LOAD:|test result|panicked|FAILED'
