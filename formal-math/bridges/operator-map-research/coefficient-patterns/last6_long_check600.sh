#!/bin/bash
cd /workspace/research/coefficient-patterns
PY=/workspace/research/operator-map-stage6/.venv6h/bin/python
for w in "Fix(Fix(cantor_egf; Jq_1/2); J2)" "Fix(Fix(takagi_egf; Jq_1/3); J2)" "Fix(Fix(cantor_egf; J2); Jq_1/2)" "Fix(cantor_ogf; J+Jq_1/2)" "Fix(Fix(takagi_egf; J2); Jq_1/3)" "Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)"; do
  $PY last6_long_check.py "$w" 600 >> last6_long_check.log 2>&1 &
done
wait
echo CHECK600DONE >> last6_long_check.log
