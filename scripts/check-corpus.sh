#!/usr/bin/env bash
# Every attack class in corpus/INDEX.md must have a status of: proof | test | pending(Mn).
# From the milestone named in pending(Mn) onwards the lead flips it; 'pending' rows are
# reported but only fail once STRICT_CORPUS=1 (set at the end of M3).
set -euo pipefail
cd "$(dirname "$0")/.."
rows=$(grep -cE '^\| *A[0-9]+ ' corpus/INDEX.md || true)
pending=$(grep -E '^\| *A[0-9]+ ' corpus/INDEX.md | grep -c 'pending' || true)
bad=$(grep -E '^\| *A[0-9]+ ' corpus/INDEX.md | grep -vcE '\| *(proof|test|proof\+test|pending\(M[0-9]\)) *\|' || true)
echo "ok:   corpus: $rows attack classes, $pending pending"
[ "$bad" -eq 0 ] || { echo "FAIL: $bad corpus rows with invalid status" >&2; exit 1; }
[ "$rows" -ge 17 ] || { echo "FAIL: corpus must cover at least the 17 mandatory classes" >&2; exit 1; }
if [ "${STRICT_CORPUS:-0}" = 1 ] && [ "$pending" -ne 0 ]; then echo "FAIL: pending corpus rows in strict mode" >&2; exit 1; fi
