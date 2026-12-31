#!/usr/bin/env bash
# Compile one Stage 6 Lean file. Paths are relative to this directory.
set -eu
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
B="$(cd "$D/.." && pwd)"
G="${GLN_REPO:-/workspace/gln-verify/repo}"
mkdir -p "$D/oleans" "$B/operator-map-stage5/oleans" "$B/operator-map-stage4/oleans"
BASE_LP="$(cd "$G" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D/oleans:$B/operator-map-stage5/oleans:$B/operator-map-stage4/oleans:$BASE_LP"
F="$1"
case "$F" in /*) ;; *) F="$(pwd)/$F" ;; esac
N="$(basename "$F" .lean)"
cd "$G" && lean -R "$(dirname "$F")" -o "$D/oleans/$N.olean" "$F"
