#!/usr/bin/env python3
"""
Automated theorem-existence and axiom checker for Stage 3 (OperatorMapRecursion).
Verifies that:
  1. OperatorMapRecursion.lean contains zero 'sorry', zero 'native_decide', zero 'axiom'.
  2. Every row in recursion_fillings.csv, recursion_routes.csv, and recursion_map.json
     with evidence_level == 'proved_lean' names one or more Lean theorems.
  3. Every named theorem actually exists in the compiled OperatorMapRecursion.olean
     (verified by running Lean itself on #check and #print axioms).
  4. Every verified theorem depends ONLY on standard Lean axioms
     {propext, Classical.choice, Quot.sound}.
"""

from __future__ import annotations
import csv
import json
import re
import subprocess
import sys
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
LEAN_SRC = OUT_DIR / "OperatorMapRecursion.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# 1. Source hygiene check
src_text = LEAN_SRC.read_text()
# Strip line/block comments before checking for sorry/native_decide/axiom
stripped = re.sub(r"/-.*?-/", "", src_text, flags=re.S)
stripped = re.sub(r"--.*", "", stripped)
for forbidden in ("sorry", "native_decide", "axiom "):
    if re.search(rf"\b{forbidden.strip()}\b", stripped):
        print(f"FAIL: forbidden token '{forbidden.strip()}' found in {LEAN_SRC}")
        sys.exit(1)

all_defined_theorems = set(re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src_text, flags=re.M))
print(f"Source hygiene OK: {len(all_defined_theorems)} theorems defined, 0 sorry, 0 native_decide, 0 custom axioms.")

# 2. Collect every referenced theorem from CSVs and JSON
referenced: set[str] = set()
proved_rows = 0

for csv_name in ("recursion_fillings.csv", "recursion_routes.csv"):
    with open(OUT_DIR / csv_name) as fp:
        for idx, row in enumerate(csv.DictReader(fp), start=2):
            if row["evidence_level"] == "proved_lean":
                proved_rows += 1
                raw = row["lean_theorem"].strip()
                if not raw:
                    print(f"FAIL: {csv_name}:{idx} labeled proved_lean with empty lean_theorem")
                    sys.exit(1)
                for thm in raw.split(";"):
                    thm = thm.strip()
                    if thm not in all_defined_theorems:
                        print(f"FAIL: {csv_name}:{idx} references unknown theorem '{thm}'")
                        sys.exit(1)
                    referenced.add(thm)
            else:
                if row["lean_theorem"].strip():
                    print(f"FAIL: {csv_name}:{idx} is {row['evidence_level']} but has lean_theorem='{row['lean_theorem']}'")
                    sys.exit(1)

data = json.loads((OUT_DIR / "recursion_map.json").read_text())
for section in ("fillings", "routes"):
    for item in data[section]:
        if item["evidence_level"] == "proved_lean":
            if not item["lean_theorem"].strip():
                print(f"FAIL: recursion_map.json {section} item labeled proved_lean with empty lean_theorem")
                sys.exit(1)
            for thm in item["lean_theorem"].split(";"):
                referenced.add(thm.strip())

print(f"CSV/JSON consistency OK: {proved_rows} proved_lean rows referencing {len(referenced)} distinct theorems.")


# Provenance labels and duplicate marks
ALLOWED_ORIGINS = {
    "mechanical_grid",
    "grid_over_hand_chosen_ingredients",
    "hand_written_candidate",
}
EXPECTED_SCHEME_ORIGIN = {
    "S1_iter_unary": "mechanical_grid",
    "S4_cont_frac": "mechanical_grid",
    "S6_fixed_point": "mechanical_grid",
    "S2_accum_range": "grid_over_hand_chosen_ingredients",
    "S3_coupled_2var": "grid_over_hand_chosen_ingredients",
    "S5_newton_relax": "hand_written_candidate",
}
fill_rows = list(csv.DictReader(open(OUT_DIR / "recursion_fillings.csv")))
route_rows = list(csv.DictReader(open(OUT_DIR / "recursion_routes.csv")))
for row in fill_rows + route_rows:
    if row["origin"] not in ALLOWED_ORIGINS:
        print(f"FAIL: unexpected origin {row['origin']!r}")
        sys.exit(1)
for row in fill_rows:
    expected = EXPECTED_SCHEME_ORIGIN[row["scheme"]]
    if row["scheme"] == "S2_accum_range" and row["expr"].startswith(("shadow_e_enclosure", "machin_catalog_pi")):
        expected = "hand_written_candidate"
    if row["origin"] != expected:
        print(f"FAIL: filling {row['id']} origin {row['origin']} expected {expected}")
        sys.exit(1)
    if row["scheme"] == "S6_fixed_point":
        if not row.get("duplicate_of", "").startswith("S1_iter_unary:"):
            print(f"FAIL: S6 filling {row['id']} is not marked as a duplicate of S1")
            sys.exit(1)
    elif row.get("duplicate_of"):
        print(f"FAIL: non-S6 filling {row['id']} has duplicate_of")
        sys.exit(1)
    if row["scheme"] == "S3_coupled_2var" and "harm" in row["expr"]:
        ops = set(row["used_ops"].split(";"))
        needed = {"add", "avg", "div", "inv", "mul"}
        if not needed <= ops:
            print(f"FAIL: harm used_ops missing {sorted(needed - ops)} on filling {row['id']}")
            sys.exit(1)
    if row["scheme"] == "S3_coupled_2var" and "geom" in row["expr"]:
        ops = set(row["used_ops"].split(";"))
        if not {"mul", "sqrt"} <= ops:
            print(f"FAIL: geom used_ops incomplete on filling {row['id']}")
            sys.exit(1)
print("Provenance labels OK: mechanical grids, grids over hand-chosen ingredients, and hand-written candidates are distinguished; S6 duplicates of S1 are marked.")

# 3. Compile a Lean verification driver checking ALL defined theorems + ALL referenced theorems
check_lines = ["import OperatorMapRecursion", ""]
for thm in sorted(all_defined_theorems | referenced):
    check_lines.append(f"#check @OperatorMapRecursion.{thm}")
    check_lines.append(f"#print axioms OperatorMapRecursion.{thm}")

driver = OUT_DIR / "_verify_axioms.lean"
driver.write_text("\n".join(check_lines) + "\n")

pre = subprocess.run(
    [str(OUT_DIR / "compile.sh"), str(LEAN_SRC)],
    capture_output=True,
    text=True,
)
if pre.returncode != 0:
    print("FAIL: compiling OperatorMapRecursion.lean failed:")
    print(pre.stdout)
    print(pre.stderr)
    sys.exit(1)

proc = subprocess.run(
    [str(OUT_DIR / "compile.sh"), str(driver)],
    capture_output=True,
    text=True,
)
# Clean up temp files
driver.unlink(missing_ok=True)
(OUT_DIR / "oleans" / "_verify_axioms.olean").unlink(missing_ok=True)

if proc.returncode != 0:
    print("FAIL: Lean verification driver failed:")
    print(proc.stdout)
    print(proc.stderr)
    sys.exit(1)

# 4. Parse #print axioms output
bad_axioms = []
axiom_lines = 0
for line in proc.stdout.splitlines():
    m = re.match(r"^'OperatorMapRecursion\.([A-Za-z0-9_]+)' depends on axioms: \[(.*)\]$", line.strip())
    if m:
        axiom_lines += 1
        thm_name = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = axs - STANDARD_AXIOMS
        if extra:
            bad_axioms.append((thm_name, sorted(extra)))
    elif "does not depend on any axioms" in line:
        axiom_lines += 1

if bad_axioms:
    print("FAIL: Non-standard axioms detected:", bad_axioms)
    sys.exit(1)

if axiom_lines != len(all_defined_theorems):
    print(f"FAIL: Expected {len(all_defined_theorems)} axiom reports, got {axiom_lines}")
    sys.exit(1)

print(f"PASS: Lean #check + #print axioms verified all {axiom_lines} theorems (including all {len(referenced)} referenced by CSV/JSON); standard axioms only: {sorted(STANDARD_AXIOMS)}.")
