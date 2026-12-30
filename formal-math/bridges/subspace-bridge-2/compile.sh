#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$D/oleans/SubspaceBridge2"
G="${GLN_REPO:-/workspace/gln-verify/repo}"
BASE_LP="$(cd "$G" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D/oleans:$BASE_LP"

FORCE=0
if [ "${1:-}" = "--force" ]; then
  FORCE=1
  shift
fi

build_one() {
  local rel="$1"
  local mod="${rel%.lean}"
  local olean="$D/oleans/$mod.olean"
  if [ "$FORCE" -eq 0 ] && [ -f "$olean" ] && [ "$olean" -nt "$D/$rel" ]; then
    echo "[cached] $rel"
    return 0
  fi
  echo "[compile] $rel"
  (cd "$G" && lean -R "$D" -o "$olean" "$D/$rel")
}

if [ "$#" -gt 0 ]; then
  for f in "$@"; do
    build_one "$f"
  done
else
  build_one "SubspaceBridge2/Base.lean"
  build_one "SubspaceBridge2/PowerSubspaceIter.lean"
  build_one "SubspaceBridge2/Perturbation.lean"
  build_one "SubspaceBridge2/GeometricPhase.lean"
  build_one "SubspaceBridge2/ComplexShadows.lean"
  build_one "SubspaceBridge2.lean"
fi
