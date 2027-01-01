#!/bin/bash
cd /workspace/research/coefficient-patterns
PY=/workspace/research/operator-map-stage6/.venv6h/bin/python
worker() {
  while IFS='|' read -r w n; do
    [ -z "$w" ] && continue
    $PY last6_long_check.py "$w" "$n" >> last6_long_check.log 2>&1
  done < "$1"
}
worker last6_long_queueA.txt &
worker last6_long_queueB.txt &
wait
echo QUEUE_DONE >> last6_long_check.log
