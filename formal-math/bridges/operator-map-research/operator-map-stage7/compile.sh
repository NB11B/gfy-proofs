#!/usr/bin/env bash
set -eu
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
S6="/workspace/research/operator-map-stage6"
S5="/workspace/research/gfy-proofs/formal-math/bridges/operator-map-stage5"
S4="/workspace/research/gfy-proofs/formal-math/bridges/operator-map-stage4"
G="${GLN_REPO:-/workspace/gln-verify/repo}"
mkdir -p "$D/oleans"
BASE_LP="$(cd "$G" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D/oleans:$S6/oleans:$S5/oleans:$S4/oleans:$BASE_LP"
F="$1"
N="$(basename "$F" .lean)"
cd "$G" && lean -R "$(dirname "$F")" -o "$D/oleans/$N.olean" "$F"
