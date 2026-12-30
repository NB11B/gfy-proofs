#!/usr/bin/env bash
# Compile one Lean file of the Stage 5 recheck. Builds OperatorMapStage4 and
# OperatorMapStage5 into their sibling oleans/ directories first if needed.
set -eu
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
S5="$(cd "$D/.." && pwd)"
S4="$(cd "$S5/../operator-map-stage4" && pwd)"
export GLN_REPO="${GLN_REPO:-/workspace/gln-verify/repo}"
[ -f "$S4/oleans/OperatorMapStage4.olean" ] || "$S4/compile.sh" "$S4/OperatorMapStage4.lean"
[ -f "$S5/oleans/OperatorMapStage5.olean" ] || "$S5/compile.sh" "$S5/OperatorMapStage5.lean"
mkdir -p "$D/oleans"
BASE_LP="$(cd "$GLN_REPO" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D/oleans:$S5/oleans:$S4/oleans:$BASE_LP"
F="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
N="$(basename "$F" .lean)"
cd "$GLN_REPO" && lean -R "$(dirname "$F")" -o "$D/oleans/$N.olean" "$F"
