#!/usr/bin/env bash
# Lead-only: (re)freeze the spec. Records hashes of core/src/spec/**/*.rs and of the
# exec-to-spec bridge files (span/result `view` functions, listed in EXTRA) in SPEC.lock.
# Implementer/prover subagents must never run this.
set -euo pipefail
cd "$(dirname "$0")/.."
EXTRA="core/src/parse/types.rs"
{ find core/src/spec -name '*.rs' | sort; for f in $EXTRA; do echo "$f"; done; } | xargs sha256sum > SPEC.lock
echo "froze $(wc -l < SPEC.lock) spec file(s)"
