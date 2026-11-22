#!/usr/bin/env bash
# Differential run including the nginx reference.
#
#   scripts/difftest.sh                 corpus run (all samples, all parsers incl. nginx) + nginx-gated tests
#   scripts/difftest.sh --bulk 2000     additionally N structured-random heads (see difftest/src/gen.rs)
#   scripts/difftest.sh --bulk-requests 2000   additionally N structured-random whole requests (M2)
#   scripts/difftest.sh --proxy                 M3 instead: corpus through the proxy, P1-P7, P2 incl. nginx
#   scripts/difftest.sh --bulk-proxy 20000      M3 corpus run plus N generated streams (P2 incl. nginx)
#   scripts/difftest.sh -- <args>       pass <args> to the runner instead of `corpus/`
#
# Starts a private, unprivileged nginx on 127.0.0.1:$IRONHTTP_NGINX_PORT (default 18080; the M2
# proxying front on PORT+1 and its echo back-end on PORT+2; the M4 upstream on PORT+3) with
# the config from difftest/nginx/nginx.conf.in in a temp dir, and stops it on exit. It never
# touches the system nginx service (which must stay disabled).
#
# Uses its own cargo target dir by default so that it does not fight `cargo verus` for the
# lock: override with CARGO_TARGET_DIR.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.cargo/bin:/usr/sbin:/sbin:$PATH"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target/difftest}"
PORT="${IRONHTTP_NGINX_PORT:-18080}"
BODY_PORT=$((PORT + 1))   # M2: proxying front (body length observable), see nginx.conf.in
ECHO_PORT=$((PORT + 2))   # M2: echo back-end behind it
CONN_PORT=$((PORT + 3))   # M4: nginx as the upstream of the connection core (difftest/src/nginx_conn.rs)

command -v nginx >/dev/null || { echo "difftest.sh: nginx not found (sudo apt-get install nginx; sudo systemctl disable --now nginx)" >&2; exit 2; }

RUNNER_ARGS=(corpus/)
BULK=()
while [ $# -gt 0 ]; do
  case "$1" in
    --bulk) BULK+=(--bulk "$2"); shift 2 ;;
    --bulk-requests) BULK+=(--bulk-requests "$2"); shift 2 ;;
    --proxy) RUNNER_ARGS=(--proxy corpus/); shift ;;
    --bulk-proxy) RUNNER_ARGS=(--proxy corpus/); BULK+=(--bulk-proxy "$2"); shift 2 ;;
    --) shift; RUNNER_ARGS=("$@"); break ;;
    *) echo "usage: scripts/difftest.sh [--bulk N] [--bulk-requests N] [--proxy] [--bulk-proxy N] [-- runner args]" >&2; exit 2 ;;
  esac
done

DIR="$(mktemp -d "${TMPDIR:-/tmp}/ironhttp-nginx.XXXXXX")"
NGINX_PID=""
cleanup() {
  if [ -n "$NGINX_PID" ] && kill -0 "$NGINX_PID" 2>/dev/null; then
    kill -QUIT "$NGINX_PID" 2>/dev/null || true
    wait "$NGINX_PID" 2>/dev/null || true
  fi
  if [ "${KEEP_NGINX_DIR:-0}" = 1 ]; then echo "nginx dir kept: $DIR" >&2; else rm -rf "$DIR"; fi
}
trap cleanup EXIT

sed -e "s|@DIR@|$DIR|g" -e "s|@PORT@|$PORT|g" -e "s|@BODY_PORT@|$BODY_PORT|g" -e "s|@ECHO_PORT@|$ECHO_PORT|g" -e "s|@CONN_PORT@|$CONN_PORT|g" difftest/nginx/nginx.conf.in > "$DIR/nginx.conf"
# M4 static files (text/plain by extension): a small one and a 200 kB one.
mkdir -p "$DIR/www"
printf 'hello static\n' > "$DIR/www/small.txt"
for i in $(seq 1 4000); do printf 'line %05d of the big static file for ironhttp M4.\n' "$i"; done > "$DIR/www/big.txt"
touch -d '2020-01-01 00:00:00 UTC' "$DIR/www/small.txt" "$DIR/www/big.txt"
nginx -t -q -p "$DIR" -e "$DIR/error.log" -c "$DIR/nginx.conf"
nginx -p "$DIR" -e "$DIR/error.log" -c "$DIR/nginx.conf" &
NGINX_PID=$!

# Wait until it answers.
for _ in $(seq 1 50); do
  if (exec 3<>"/dev/tcp/127.0.0.1/$PORT") 2>/dev/null; then break; fi
  kill -0 "$NGINX_PID" 2>/dev/null || { echo "difftest.sh: nginx exited:" >&2; cat "$DIR/error.log" >&2; exit 1; }
  sleep 0.1
done
echo "difftest.sh: $(nginx -v 2>&1) listening on 127.0.0.1:$PORT (pid $NGINX_PID, dir $DIR)" >&2

export IRONHTTP_NGINX_ADDR="127.0.0.1:$PORT"
export IRONHTTP_NGINX_BODY_ADDR="127.0.0.1:$BODY_PORT"
export IRONHTTP_NGINX_CONN_ADDR="127.0.0.1:$CONN_PORT"
cargo build -q --release -p difftest
RC=0
cargo run -q --release -p difftest -- "${RUNNER_ARGS[@]}" "${BULK[@]}" || RC=$?
echo
echo "== nginx-gated tests =="
cargo test -q -p difftest --test nginx
echo "difftest.sh: done (runner exit status $RC)"
exit "$RC"
