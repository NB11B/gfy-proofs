#!/usr/bin/env python3
"""
Automated theorem-existence & axiom checker for OperatorMapStage4.lean.
Verifies:
  1. Zero 'sorry', zero 'native_decide', zero custom 'axiom' in OperatorMapStage4.lean.
  2. Every proved_lean row in stage4_routes_annotated.csv names existing OperatorMapStage4 theorem(s),
     and no non-proved_lean row names one.
  3. Every OperatorMapStage4.* theorem referenced in stage4_derivations.csv exists.
  4. Lean #check + #print axioms succeeds on ALL theorems in OperatorMapStage4.lean and confirms
     only standard axioms {propext, Classical.choice, Quot.sound}.
"""

from __future__ import annotations
import csv
import re
import subprocess
import sys
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
LEAN_SRC = OUT_DIR / "OperatorMapStage4.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

src = LEAN_SRC.read_text(encoding="utf-8")
stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
stripped = re.sub(r"--.*", "", stripped)
for bad in ("sorry", "native_decide", "axiom "):
    if re.search(rf"\b{bad.strip()}\b", stripped):
        print(f"FAIL: forbidden token '{bad.strip()}' found in {LEAN_SRC}")
        sys.exit(1)

defined = set(re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src, flags=re.M))
print(f"Source hygiene OK: {len(defined)} theorems defined, 0 sorry, 0 native_decide, 0 custom axioms.")

referenced: set[str] = set()
proved_count = 0
with (OUT_DIR / "stage4_routes_annotated.csv").open(encoding="utf-8") as fh:
    for idx, row in enumerate(csv.DictReader(fh), start=2):
        if row["evidence_level"] == "proved_lean":
            proved_count += 1
            raw = row["lean_theorem"].strip()
            if not raw:
                print(f"FAIL: stage4_routes_annotated.csv:{idx} proved_lean without lean_theorem")
                sys.exit(1)
            for item in raw.split(";"):
                name = item.strip().replace("OperatorMapStage4.", "")
                if name not in defined:
                    print(f"FAIL: stage4_routes_annotated.csv:{idx} references unknown theorem '{item}'")
                    sys.exit(1)
                referenced.add(name)
        else:
            if row["lean_theorem"].strip():
                print(f"FAIL: stage4_routes_annotated.csv:{idx} non-proved row has lean_theorem")
                sys.exit(1)

with (OUT_DIR / "stage4_derivations.csv").open(encoding="utf-8") as fh:
    for idx, row in enumerate(csv.DictReader(fh), start=2):
        for item in row["lean_theorem"].split(";"):
            item = item.strip()
            if item.startswith("OperatorMapStage4."):
                name = item.replace("OperatorMapStage4.", "")
                if name not in defined:
                    print(f"FAIL: stage4_derivations.csv:{idx} references unknown theorem '{item}'")
                    sys.exit(1)
                referenced.add(name)

print(f"CSV consistency OK: {proved_count} proved_lean Stage-4 routes referencing {len(referenced)} distinct theorems.")

sys.path.insert(0, str(OUT_DIR))
from check_stage4_data import check_data
try:
    alternatives = check_data()
except (AssertionError, KeyError, ValueError, OSError) as e:
    print("FAIL: data check:", e)
    sys.exit(1)

for row in alternatives:
    for item in row["lean_theorem"].split(";"):
        item = item.strip()
        if item:
            name = item.removeprefix("OperatorMapStage4.")
            if name not in defined:
                print(f"FAIL: alternative references unknown theorem '{item}'")
                sys.exit(1)
            referenced.add(name)

compiled = subprocess.run([str(OUT_DIR / "compile.sh"), str(LEAN_SRC)], capture_output=True, text=True)
if compiled.returncode != 0:
    print("FAIL: OperatorMapStage4.lean did not compile:")
    print(compiled.stdout)
    print(compiled.stderr)
    sys.exit(1)
print("PASS: OperatorMapStage4.lean recompiled from source.")

lines = ["import OperatorMapStage4", ""]
for thm in sorted(defined | referenced):
    lines.append(f"#check @OperatorMapStage4.{thm}")
    lines.append(f"#print axioms OperatorMapStage4.{thm}")

driver = OUT_DIR / "_verify_stage4.lean"
driver.write_text("\n".join(lines) + "\n", encoding="utf-8")
proc = subprocess.run([str(OUT_DIR / "compile.sh"), str(driver)], capture_output=True, text=True)
driver.unlink(missing_ok=True)
(OUT_DIR / "oleans" / "_verify_stage4.olean").unlink(missing_ok=True)

if proc.returncode != 0:
    print("FAIL: Lean driver failed:")
    print(proc.stdout)
    print(proc.stderr)
    sys.exit(1)

axiom_reports = 0
bad_axioms = []
for line in proc.stdout.splitlines():
    m = re.match(r"^'OperatorMapStage4\.([A-Za-z0-9_]+)' depends on axioms: \[(.*)\]$", line.strip())
    if m:
        axiom_reports += 1
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = axs - STANDARD_AXIOMS
        if extra:
            bad_axioms.append((m.group(1), sorted(extra)))
    elif "does not depend on any axioms" in line:
        axiom_reports += 1

if bad_axioms or axiom_reports != len(defined):
    print("FAIL: axiom check issue:", bad_axioms, axiom_reports, len(defined))
    sys.exit(1)

print(f"PASS: Lean #check + #print axioms verified all {axiom_reports} theorems (including all {len(referenced)} referenced); standard axioms only: {sorted(STANDARD_AXIOMS)}.")
