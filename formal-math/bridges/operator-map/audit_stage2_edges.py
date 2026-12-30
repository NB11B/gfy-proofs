#!/usr/bin/env python3
"""
Automated audit of Stage 2 rebuild edges:
- Verifies EVERY proved_lean edge has a non-empty lean_theorem.
- Verifies EVERY named theorem exists in OperatorMap.lean or OperatorMapStage2.lean.
- Verifies EVERY key in LEAN_PROVED_SIZE2 was actually matched by an edge (zero stale entries!).
"""
import csv, re, sys
from pathlib import Path
from build_operator_map_stage2 import LEAN_PROVED_SIZE2

D = Path(__file__).resolve().parent
thms = {}
for mod in ("OperatorMap", "OperatorMapStage2"):
    src = (D / f"{mod}.lean").read_text(encoding="utf-8")
    for m in re.finditer(r"^theorem\s+([A-Za-z0-9_]+)\b([^:=]*):", src, re.M):
        thms[f"{mod}.{m.group(1)}"] = m.group(2).strip().replace("\n", " ")

errors = []
matched_keys = set()
proved_rows = []
with (D / "stage2_rebuild_edges.csv").open(encoding="utf-8") as fh:
    for row in csv.DictReader(fh):
        if row["evidence_level"] == "proved_lean":
            t = row["lean_theorem"].strip()
            proved_rows.append(row)
            if not t:
                errors.append(f"Empty lean_theorem on proved_lean row: {row}")
            elif t not in thms:
                errors.append(f"Theorem not found in Lean sources: {t} (row: {row['template_expr']} [{row['filling']}] -> {row['target']})")
            if row["source_kind"] == "size_le_2_enum":
                matched_keys.add((row["template_expr"], row["filling"], row["target"]))

stale = set(LEAN_PROVED_SIZE2.keys()) - matched_keys
if stale:
    errors.append(f"Stale LEAN_PROVED_SIZE2 entries never matched: {stale}")

print(f"Audited {len(proved_rows)} proved_lean edges against {len(thms)} Lean theorems.")
print(f"Matched LEAN_PROVED_SIZE2 keys: {len(matched_keys)}/{len(LEAN_PROVED_SIZE2)}")
if errors:
    for e in errors:
        print("FAIL:", e)
    sys.exit(1)
print("AUDIT PASS: 0 missing theorems, 0 stale entries.")
# The integrated Stage-3 audit also checks the new files. Run with --stage2-only to skip it.
# Stage-2 details follow.

for r in proved_rows:
    print(f"  [{r['source_kind']:16s}|{r['equivalence']:14s}] {r['template_expr']:24s} ({r['filling']:22s}) -> {r['target']:7s} :: {r['lean_theorem']}")

if "--stage2-only" not in sys.argv:
    import subprocess
    sys.stdout.flush()
    extra = [arg for arg in sys.argv[1:] if arg == "--no-compile"]
    result = subprocess.run([sys.executable, str(D / "stage3" / "audit_stage3.py"), *extra])
    sys.exit(result.returncode)
