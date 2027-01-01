#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
export LEAN_PATH="$DIR"

echo "=== Lean version ==="
"$LEAN" --version

echo "=== Compiling pure Lean 4 core files (no Mathlib, no Std/Batteries) ==="
"$LEAN" -o "$DIR/CorePushforward.olean" "$DIR/CorePushforward.lean"
"$LEAN" -o "$DIR/CoreAlgebra.olean"     "$DIR/CoreAlgebra.lean"
"$LEAN" -o "$DIR/CoreRat.olean"         "$DIR/CoreRat.lean"
"$LEAN" -o "$DIR/SkewPoly.olean"        "$DIR/SkewPoly.lean"
"$LEAN" -o "$DIR/RatFunc.olean"         "$DIR/RatFunc.lean"
"$LEAN" -o "$DIR/ConcreteInstances.olean" "$DIR/ConcreteInstances.lean"

echo "=== Axiom audit ==="
"$LEAN" "$DIR/AuditConcrete.lean"

echo "=== Checking zero sorry / custom axiom ==="
if grep -rnE '^[[:space:]]*(sorry|admit|axiom )\b|:= sorry\b|by sorry\b' "$DIR"/*.lean; then
  echo "ERROR: found sorry/admit/axiom!"
  exit 1
fi
echo "ALL CLEAN: 0 sorry, 0 admit, 0 custom axioms."
