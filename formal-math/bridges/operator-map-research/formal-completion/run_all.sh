#!/usr/bin/env bash
set -euo pipefail
cd /workspace/research/formal-completion

LEAN_BIN="/home/box/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
CPRIME_BIN="/workspace/cprime-compiler/bin/cprime"
CHECK_CERTS_CPRIME="/workspace/cprime-compiler/proofs/check_certs_cprime"

echo "=== 1. Target 2 & 4c: Core Lean 4.34.1 proofs (zero Mathlib, zero Std) ==="
mkdir -p oleans
"$LEAN_BIN" --version
"$LEAN_BIN" -o oleans/CorePushforward.olean CorePushforward.lean
"$LEAN_BIN" -o oleans/SeriesUniqueness.olean SeriesUniqueness.lean
LEAN_PATH=oleans "$LEAN_BIN" AuditCore.lean 2>&1 | tee audit_core.out

echo ""
echo "=== 2. Target 1: C' verification of 18 previously-DIFF corpus equations (--require-claim-match) ==="
"$CHECK_CERTS_CPRIME" -v --require-claim-match   corpus_18_proved.cert corpus_18_proved.claims   | tee diff18_check.log
"$CHECK_CERTS_CPRIME" --require-claim-match   corpus_78_all_match.cert /workspace/research/cgmp-proofs/certs/corpus_78.claims   | tee corpus78_all_match.log

echo ""
echo "=== 2b. Target 1 tamper control (corrupted coefficient must fail closed) ==="
sed 's|FINAL_L 22 0 2/3 2 0 N 0 -144|FINAL_L 22 0 2/3 2 0 N 0 -145|' corpus_18_proved.cert > /tmp/tamper_diff18.cert
if "$CHECK_CERTS_CPRIME" --require-claim-match /tmp/tamper_diff18.cert corpus_18_proved.claims >/dev/null 2>&1; then
  echo "ERROR: Tamper control unexpectedly passed!"
  rm -f /tmp/tamper_diff18.cert
  exit 1
else
  echo "TAMPER_DIFF18 PASS (corrupted certificate rejected fail-closed)"
fi
rm -f /tmp/tamper_diff18.cert

echo ""
echo "=== 3. Target 3: C' exact RHS nonvanishing check across all 1,415 certificates ==="
"$CPRIME_BIN" --legacy-reduced check_rhs_nonvanishing.cprime -o check_rhs_nonvanishing_cprime
./check_rhs_nonvanishing_cprime   corpus_78_all_match.cert   /workspace/research/cgmp-proofs/certs/confirmed_736.cert   /workspace/research/cgmp-proofs/certs/open_123.cert   /workspace/research/cgmp-proofs/certs/last6.cert   /workspace/research/cgmp-proofs/certs/universality.cert   /workspace/research/cgmp-proofs/certs/modular_bridge.cert   | tee rhs_nonvanishing.log

echo ""
echo "=== 4. Target 4: C' exact multivariate polynomial identities (Ramanujan & Jacobi-Halphen reductions) ==="
"$CPRIME_BIN" --legacy-reduced check_modular_identities.cprime -o check_modular_identities_cprime
./check_modular_identities_cprime | tee modular_identities.log

echo ""
echo "=== ALL FORMAL COMPLETION CHECKS PASSED ==="
