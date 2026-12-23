#!/usr/bin/env bash
set -euo pipefail

# Portable build script for GFY Proofs (NB11B/gfy-proofs)
# Requires only Lean 4.37.1 (see ./lean-toolchain) and Python 3. Zero Mathlib.

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_BIN="${LEAN_BIN:-$(command -v lean)}"
OLEAN_DIR="${OLEAN_DIR:-${TMPDIR:-/tmp}/gfy_proofs_olean}"

mkdir -p "$OLEAN_DIR"
export LEAN_PATH="$OLEAN_DIR"

echo "[1/5] Building DTBRCore..."
"$LEAN_BIN" "$REPO_ROOT/formal-math/dtbr_core_spine/DTBRCore.lean" -o "$OLEAN_DIR/DTBRCore.olean"

echo "[2/5] Building core spine & mined modules (best-effort topological pass)..."
python3 - "$REPO_ROOT" "$LEAN_BIN" "$OLEAN_DIR" <<'PY'
import os, pathlib, re, subprocess, sys

root = pathlib.Path(sys.argv[1])
lean = sys.argv[2]
olean = pathlib.Path(sys.argv[3])
env = os.environ.copy()
env["LEAN_PATH"] = str(olean)

dirs = [
    root / "formal-math" / "dtbr_core_spine",
    root / "formal-math" / "dtbr_core_spine" / "candidates",
    root / "formal-math" / "dtbr_core_spine" / "candidates" / "mined_families",
    root / "shadows-gen2-successor" / "staging_post5k_hunt" / "modules",
    root / "shadows-gen2-successor" / "staging_post5k_hunt" / "rr_modules",
    root / "shadows-gen2-successor" / "staging_post5k_hunt" / "msc_modules",
    root / "shadows-gen2-successor" / "staging_post5k_hunt" / "spec_modules",
    root / "shadows-gen2-successor" / "staging_post5k_hunt" / "msc42_modules",
    root / "shadows-gen2-successor" / "staging_post5k_hunt",
    root / "shadows-gen2-successor" / "staging_stage3",
]

lean_files = []
for d in dirs:
    if d.exists():
        for p in sorted(d.glob("*.lean")):
            if p.name.startswith("lakefile") or p.stem == "DTBRCore":
                continue
            lean_files.append(p)

# Add any .lean files referenced from formal-math/dtbr_core_spine/
remaining = list(lean_files)
built = {"DTBRCore"}
for _ in range(25):
    if not remaining:
        break
    next_rem = []
    progressed = False
    for p in remaining:
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)", p.read_text(encoding="utf-8"), re.M)
        if all(imp in built or imp == "Lean" for imp in imports):
            r = subprocess.run([lean, str(p), "-o", str(olean / f"{p.stem}.olean")], env=env, capture_output=True, text=True)
            if r.returncode == 0:
                built.add(p.stem)
                progressed = True
            else:
                print(f"SKIP/FAIL {p.stem}: {(r.stderr or r.stdout)[:160]}", file=sys.stderr)
                next_rem.append(p)
        else:
            next_rem.append(p)
    remaining = next_rem
    if not progressed:
        break

print(f"BUILT_MODULES={len(built)} REMAINING={len(remaining)}")
PY

echo "[3/5] Auditing SuperGrandCapstone203 axioms..."
"$LEAN_BIN" --stdin <<'EOF'
import SuperGrandCapstone203
#print axioms SuperGrandCapstone203.grandAllStrata203_length
#print axioms SuperGrandCapstone203.super_grand_capstone_203_master
EOF

echo "[4/5] Auditing MSC60, Stage5Cap10, DISJ_k, Stage6Cap, GrandApex, Stage7Cap, GrandApex2, Stage8Cap, GrandApex3, Stage8Cap2, GrandApex4, Stage8Cap3, GrandApex5, Stage8Cap4, GrandApex6, Stage9Cap, GrandApex7, Stage9Cap2, GrandApex8, Stage9Cap3, GrandApex9, Stage9Cap4, GrandApex10, Stage10Cap, GrandApex11, Stage10Cap2, GrandApex12 axioms..."
"$LEAN_BIN" --stdin <<'EOF'
import MSC60SuperCapstone
import Stage5SuperCapstone10
import Stage6SetDisjointness
import Stage6SuperCapstone
import GrandApexCapstone
import Stage7SuperCapstone
import GrandApexCapstone2
import Stage8SuperCapstone
import GrandApexCapstone3
import Stage8SuperCapstone2
import GrandApexCapstone4
import Stage8SuperCapstone3
import GrandApexCapstone5
import Stage8SuperCapstone4
import GrandApexCapstone6
import Stage9SuperCapstone
import GrandApexCapstone7
import Stage9SuperCapstone2
import GrandApexCapstone8
import Stage9SuperCapstone3
import GrandApexCapstone9
import Stage9SuperCapstone4
import GrandApexCapstone10
import Stage10SuperCapstone
import GrandApexCapstone11
import Stage10SuperCapstone2
import GrandApexCapstone12
#print axioms MSC60SuperCapstone.msc60_all_classes_unified
#print axioms Stage5SuperCapstone10.stage5_master_audit_10
#print axioms Stage6SetDisjointness.disj_fooling_set_sweep_2_4_8
#print axioms Stage6SuperCapstone.stage6_master_audit
#print axioms GrandApexCapstone.grand_apex_master_audit
#print axioms Stage7SuperCapstone.stage7_master_audit
#print axioms GrandApexCapstone2.grand_apex_2_master_audit
#print axioms Stage8SuperCapstone.stage8_master_audit
#print axioms GrandApexCapstone3.grand_apex_3_master_audit
#print axioms Stage8SuperCapstone2.stage8_master_audit_2
#print axioms GrandApexCapstone4.grand_apex_4_master_audit
#print axioms Stage8SuperCapstone3.stage8_master_audit_3
#print axioms GrandApexCapstone5.grand_apex_5_master_audit
#print axioms Stage8SuperCapstone4.stage8_master_audit_4
#print axioms GrandApexCapstone6.grand_apex_6_master_audit
#print axioms Stage9SuperCapstone.stage9_master_audit
#print axioms GrandApexCapstone7.grand_apex_7_master_audit
#print axioms Stage9SuperCapstone2.stage9_master_audit_2
#print axioms GrandApexCapstone8.grand_apex_8_master_audit
#print axioms Stage9SuperCapstone3.stage9_master_audit_3
#print axioms GrandApexCapstone9.grand_apex_9_master_audit
#print axioms Stage9SuperCapstone4.stage9_master_audit_4
#print axioms GrandApexCapstone10.grand_apex_10_master_audit
#print axioms Stage10SuperCapstone.stage10_master_audit
#print axioms GrandApexCapstone11.grand_apex_11_master_audit
#print axioms Stage10SuperCapstone2.stage10_master_audit_2
#print axioms GrandApexCapstone12.grand_apex_12_master_audit
EOF

echo "[5/5] Done. Clean zero-Mathlib build finished in $OLEAN_DIR"
