#!/usr/bin/env bash
# Compile one or more bridge modules and their local dependencies into a fresh
# temporary directory. Usage: GLN_REPO=/path/to/gln ./compile_one.sh Module...
set -eu
D="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
if [ -z "$(printenv GLN_REPO || true)" ] || [ $# -eq 0 ]; then
  echo "usage: GLN_REPO=/path/to/gln $0 Module..." >&2; exit 2
fi
cd "$GLN_REPO"
[ "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.1" ] || { echo "need Lean 4.34.1" >&2; exit 2; }
O="$(mktemp -d)"
trap 'rm -rf "$O"' EXIT
BASE="$(lake env printenv LEAN_PATH)"
LEAN="$(lean --print-prefix)/bin/lean"
export LEAN_PATH="$O:$BASE"
build() {
  [ -f "$O/$1.olean" ] && return 0
  for dep in $(sed -n 's/^import \([A-Za-z0-9_.]*\).*/\1/p' "$D/$1.lean"); do
    if [ -f "$D/$dep.lean" ]; then build "$dep"
    else
      f="$(echo "$dep" | tr . /).olean"
      found=0
      for b in $(echo "$BASE" | tr : ' '); do [ -f "$b/$f" ] && found=1 && break; done
      # Targeted build only. Never run a bare 'lake build' in gln.
      [ $found = 1 ] || LEAN_PATH= lake build "+$dep" > /dev/null
    fi
  done
  "$LEAN" -R "$D" -o "$O/$1.olean" "$D/$1.lean"
}
for m in "$@"; do build "$m"; done
