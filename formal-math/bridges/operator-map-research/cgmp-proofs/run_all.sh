#!/usr/bin/env bash
set -euo pipefail
cd /workspace/research/cgmp-proofs

echo "=== 1. Build C11 + GMP proof checkers ==="
make clean
make

echo ""
echo "=== 2. Part 1: Modular ODEs (all coefficients) ==="
./check_modular certs/modular_odes.txt | tee logs/check_modular.log

echo ""
echo "=== 3. Part 2: Pushforward operator certificates (trusted seeds + C step semantics + claims) ==="
./check_certs \
  certs/corpus_78.cert certs/corpus_78.claims \
  certs/confirmed_736.cert certs/confirmed_736.claims \
  certs/open_123.cert certs/open_123.claims \
  certs/last6.cert certs/last6.claims \
  certs/universality.cert certs/universality.claims \
  certs/modular_bridge.cert certs/modular_bridge.claims \
  | tee logs/check_certs.log

echo ""
echo "=== 4. Tamper control suite (17 tests) ==="
python3 run_tamper_tests.py | tee logs/tamper_tests.log

echo ""
echo "=== ALL CHECKS PASSED ==="
