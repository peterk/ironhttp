#!/usr/bin/env bash
# Installs the pinned Verus release (see VERUS_VERSION) into $VERUS_HOME (default ~/.local/verus).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck disable=SC1091
source <(grep -E '^[A-Z0-9_]+=' "$ROOT/VERUS_VERSION")
VERUS_HOME="${VERUS_HOME:-$HOME/.local/verus}"
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "only x86_64 linux is pinned; add a checksum for your platform" >&2; exit 1; }
mkdir -p "$VERUS_HOME"; cd "$VERUS_HOME"
curl -sSfL -o verus.zip "https://github.com/verus-lang/verus/releases/download/release/${VERUS_RELEASE}/verus-${VERUS_RELEASE}-x86-linux.zip"
echo "${VERUS_SHA256_X86_LINUX}  verus.zip" | sha256sum -c -
rm -rf verus-x86-linux; unzip -q verus.zip; rm verus.zip
echo "Installed Verus ${VERUS_RELEASE} in $VERUS_HOME/verus-x86-linux (add it to PATH)"
