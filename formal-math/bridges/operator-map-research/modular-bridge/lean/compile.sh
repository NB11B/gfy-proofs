#!/usr/bin/env bash
set -eu
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
G="${GLN_REPO:-/workspace/gln-verify/repo}"
mkdir -p "$D/oleans"
BASE_LP="$(cd "$G" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D/oleans:/workspace/research/ore-lean-general/oleans:/workspace/research/ore-lean/oleans:/workspace/research/stage11-closure-impossibility/oleans:/workspace/research/cantor-not-holonomic/oleans:/workspace/research/operator-map-stage10-dd/oleans:$BASE_LP"
F="$1"
N="$(basename "$F" .lean)"
cd "$G" && lean -R "$(dirname "$F")" -o "$D/oleans/$N.olean" "$F"
