#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"

if [ ! -x "$LEAN" ]; then
  echo "ERROR: Lean binary not found at $LEAN" >&2
  exit 1
fi

# Refresh CorePushforward.lean from formal-completion (kept inside DIR for lean -o)
[ -f "$DIR/../formal-completion/CorePushforward.lean" ] && cp "$DIR/../formal-completion/CorePushforward.lean" "$DIR/CorePushforward.lean"

# Clean previous .olean artifacts so this is always a clean rebuild
rm -f "$DIR"/*.olean

export LEAN_PATH="$DIR"

MODULES=(
  CorePushforward
  CoreAlgebra
  CoreRat
  SkewPoly
  RatFunc
  ConcreteInstances
  MultiGenOre
  CoupledInstances
  LaurentSeries
)

echo "=== Clean build of lean-concrete-link-v2 (pure core Lean 4.34.1, no Mathlib) ==="
for m in "${MODULES[@]}"; do
  echo "Compiling ${m}.lean ..."
  OUT="$("$LEAN" -o "$DIR/${m}.olean" "$DIR/${m}.lean" 2>&1)"
  if [ -n "$OUT" ]; then
    echo "$OUT"
    if echo "$OUT" | grep -q "declaration uses 'sorry'"; then
      echo "FAIL: Lean reported sorry in ${m}.lean" >&2
      exit 1
    fi
  fi
done

echo "=== Running AuditConcrete.lean (#print axioms) ==="
AUDIT_OUT="$("$LEAN" "$DIR/AuditConcrete.lean" 2>&1)"
echo "$AUDIT_OUT"

echo "=== Static source check: no sorry / admit / custom axiom declarations ==="
for m in "${MODULES[@]}" AuditConcrete; do
  # Strip line comments (-- ...) and check for standalone sorry, admit, or top-level axiom declarations
  if grep -nE '^[[:space:]]*(axiom|private[[:space:]]+axiom|protected[[:space:]]+axiom)[[:space:]]' "$DIR/${m}.lean" >/dev/null; then
    echo "FAIL: custom axiom declaration found in ${m}.lean" >&2
    exit 1
  fi
  # Strip /- ... -/ block comments and -- ... line comments before checking for sorry/admit
  if perl -0777 -pe 's|/-.*?-/s*| |gs; s/--[^\n]*//g' "$DIR/${m}.lean" | grep -nE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)' >/dev/null; then
    echo "FAIL: sorry/admit found in ${m}.lean" >&2
    exit 1
  fi
done

echo "=== Strict axiom regression gate ==="
# Every #print axioms line must either report "does not depend on any axioms"
# or depend ONLY on axioms from {propext, Quot.sound}.
# Any Classical.choice, sorryAx, or custom axiom MUST fail with nonzero exit.
DECL_COUNT=0
BAD=0
while IFS= read -r line; do
  case "$line" in
    *"does not depend on any axioms"*)
      DECL_COUNT=$((DECL_COUNT + 1))
      ;;
    *"depends on axioms:"*)
      DECL_COUNT=$((DECL_COUNT + 1))
      # Extract bracketed list, e.g. [propext, Quot.sound]
      AX_LIST="$(echo "$line" | sed -E 's/.*depends on axioms:[[:space:]]*\[([^]]*)\].*/\1/')"
      IFS=',' read -ra AXS <<< "$AX_LIST"
      for raw_ax in "${AXS[@]}"; do
        ax="$(echo "$raw_ax" | tr -d '[:space:]')"
        if [ "$ax" != "propext" ] && [ "$ax" != "Quot.sound" ]; then
          echo "FAIL: forbidden axiom '$ax' in line: $line" >&2
          BAD=1
        fi
      done
      ;;
  esac
done <<< "$AUDIT_OUT"

EXPECTED_DECLS="$(grep -c '^#print axioms ' "$DIR/AuditConcrete.lean")"
echo "Audited declarations: $DECL_COUNT / $EXPECTED_DECLS"
if [ "$DECL_COUNT" -ne "$EXPECTED_DECLS" ]; then
  echo "FAIL: expected $EXPECTED_DECLS audited declarations, got $DECL_COUNT" >&2
  exit 1
fi

if [ "$BAD" -ne 0 ]; then
  echo "FAIL: axiom regression detected!" >&2
  exit 1
fi

echo "PASS: all ${#MODULES[@]} modules compiled cleanly, 0 sorry, 0 Classical.choice, 0 custom axioms ($DECL_COUNT declarations verified)."
