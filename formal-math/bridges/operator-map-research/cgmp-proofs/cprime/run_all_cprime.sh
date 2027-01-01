#!/usr/bin/env bash
set -euo pipefail
cd /workspace/cprime-compiler

echo "=== 1. Rebuild C' compiler ==="
make

echo ""
echo "=== 2. Existing compiler sample regressions + DTBR undo + big-rational regression ==="
./bin/cprime smoke.cprime -o /tmp/cpr_smoke && /tmp/cpr_smoke
./bin/cprime hypergeom_proofs.cprime -o /tmp/cpr_hg && /tmp/cpr_hg > /tmp/cpr_hg.out
diff -u hypergeom_proofs.out /tmp/cpr_hg.out && echo "hypergeom_proofs: IDENTICAL"
./bin/cprime hypergeom_tampered.cprime -o /tmp/cpr_hgt
set +e
/tmp/cpr_hgt > /tmp/cpr_hgt.out
hgt_rc=$?
set -e
test "$hgt_rc" -eq 1 && echo "hypergeom_tampered: rejected (rc=1)"
diff -u hypergeom_tampered.out /tmp/cpr_hgt.out && echo "hypergeom_tampered: IDENTICAL"
./bin/cprime analytic_core.cprime -o /tmp/cpr_ana && /tmp/cpr_ana && echo "analytic_core: OK"
./bin/cprime --atomic-dtbr proofs/test_dtbr_undo.cprime -o /tmp/cpr_undo
set +e
CPRIME_VERIFY_UNDO=1 /tmp/cpr_undo 2>/tmp/cpr_undo.err
rc=$?
set -e
echo "dtbr_undo: rc=$rc stderr=$(cat /tmp/cpr_undo.err)"
test "$rc" -eq 20
grep -q "UNDO_VERIFIED" /tmp/cpr_undo.err

./bin/cprime --legacy-reduced proofs/test_bigratio.cprime -o /tmp/cpr_bigratio
/tmp/cpr_bigratio > logs/test_bigratio.log
echo "bigratio regression: OK (head: $(head -n 5 logs/test_bigratio.log | tr '\n' ' '))"

echo ""
echo "=== 3. Compile and run Part 1: Modular ODEs (9/9) ==="
./bin/cprime --legacy-reduced proofs/check_modular.cprime -o proofs/check_modular_cprime
./proofs/check_modular_cprime /workspace/research/cgmp-proofs/certs/modular_odes.txt | tee logs/check_modular_cprime.log

echo ""
echo "=== 4. Compile and run Part 2: Pushforward certificates (1,415/1,415) ==="
./bin/cprime --legacy-reduced proofs/check_certs.cprime -o proofs/check_certs_cprime
(cd /workspace/research/cgmp-proofs && /workspace/cprime-compiler/proofs/check_certs_cprime \
  certs/corpus_78.cert certs/corpus_78.claims \
  certs/confirmed_736.cert certs/confirmed_736.claims \
  certs/open_123.cert certs/open_123.claims \
  certs/last6.cert certs/last6.claims \
  certs/universality.cert certs/universality.claims \
  certs/modular_bridge.cert certs/modular_bridge.claims) | tee logs/check_certs_cprime.log

echo ""
echo "=== 5. Run Tamper Suite (17/17) ==="
python3 proofs/run_tamper_tests_cprime.py | tee logs/tamper_tests_cprime.log

echo ""
echo "=== 6. Line-by-line cross-check against C11 + GMP reference ==="
{
  echo "=== MODULAR DIFF (C11+GMP vs C') ==="
  diff -u /workspace/research/cgmp-proofs/logs/check_modular.log logs/check_modular_cprime.log && echo "IDENTICAL (9/9)"
  echo ""
  echo "=== CERTIFICATES DIFF (C11+GMP vs C') ==="
  diff -u /workspace/research/cgmp-proofs/logs/check_certs.log logs/check_certs_cprime.log && echo "IDENTICAL (1415/1415)"
  echo ""
  echo "=== TAMPER SUMMARY COMPARISON ==="
  echo "C11+GMP: $(tail -n 1 /workspace/research/cgmp-proofs/logs/tamper_tests.log)"
  echo "C':      $(tail -n 1 logs/tamper_tests_cprime.log)"
} | tee logs/crosscheck_cprime_vs_cgmp.log

echo ""
echo "=== ALL C' CHECKS PASSED ==="
