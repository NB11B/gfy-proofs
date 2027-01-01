#!/bin/bash
cd /workspace/research/coefficient-patterns
PY=/workspace/research/operator-map-stage6/.venv6h/bin/python
run() { $PY last6_long_series.py "$1" "$2" >> last6_long_series.log 2>&1; }
run "Fix(Fix(cantor_egf; Jq_1/2); J2)" 600 &
run "Fix(Fix(takagi_egf; Jq_1/3); J2)" 600 &
run "Fix(Fix(cantor_egf; J2); Jq_1/2)" 600 &
run "Fix(cantor_ogf; J+Jq_1/2)" 600 &
run "Fix(Fix(takagi_egf; J2); Jq_1/3)" 600 &
run "Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)" 600 &
run "Fix(Fix(cantor_egf; Jq_1/2); J2)" 1200 &
run "Fix(Fix(takagi_egf; Jq_1/3); J2)" 3200 &
wait
echo ALLSERIESDONE >> last6_long_series.log
