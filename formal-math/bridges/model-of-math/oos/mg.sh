#!/bin/bash
M=/workspace/gln-verify/repo/.lake/packages/mathlib/Mathlib
cd "$M"
while IFS='|' read -r label pat; do
  [ -z "$label" ] && continue
  echo "## $label"
  rg -n -i "$pat" -g '*.lean' . | head -3 | cut -c1-220
done
