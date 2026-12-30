#!/usr/bin/env python3
"""Audit Stage-3 evidence, dependency sets, domain proofs, derivations and Lean axioms."""
from __future__ import annotations
import csv, json, os, re, subprocess, sys
from pathlib import Path

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent.parent
S3 = BASE / "stage3"
sys.path.insert(0, str(S3))
import analyze_stage3 as A
import scan_numerical_artifacts as N

def rows(p):
    with p.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))

def main():
    errors = []
    def check(cond, msg):
        if not cond:
            errors.append(msg)

    theorems = A.all_theorems()
    s2 = rows(BASE / "stage2_rebuild_edges.csv")
    s3 = rows(S3 / "longer_routes.csv")
    analysis = json.loads((S3 / "stage3_analysis.json").read_text(encoding="utf-8"))

    for r in s2 + s3:
        if r["evidence_level"] == "proved_lean":
            check(r["lean_theorem"] in theorems, f"Missing theorem for {r['target']}: {r['lean_theorem']}")
        elif "lean_theorem" in r:
            check(not r["lean_theorem"], f"Non-Lean row carries a theorem: {r}")

    for r in s3:
        ops, consts = A.expr_dependencies(r["expr"])
        deps = set(ops)
        for c in consts:
            deps |= A.const_deps(c)
        check(ops == A.split_ops(r["used_ops"]), f"Operator mismatch: {r['expr']}")
        check(consts == A.split_ops(r["used_consts"]), f"Constant mismatch: {r['expr']}")
        check(deps == A.split_ops(r["dep_ops"]), f"Dependency mismatch: {r['target']} {r['expr']}")
        check(r["target"] not in deps, f"Self route: {r['target']} {r['expr']}")

    for key, thm in A.STAGE3_PROVED.items():
        hits = [r for r in s3 if (r["target"], r["expr"]) == key]
        check(len(hits) == 1 and hits[0]["lean_theorem"] == thm, f"Unlinked or stale mapping: {key} -> {thm}")

    recipes = [r for r in s2 if r["source_kind"] in ("catalog_lowering", "proved_bridge")
               and r["evidence_level"] == "proved_lean"]
    dom_src = (BASE / "OperatorMapDomains.lean").read_text(encoding="utf-8")
    found = set()
    for r in recipes:
        d = A.S2_STRICT_RECIPES.get(r["lean_theorem"])
        if d:
            found.add(r["lean_theorem"])
            name = d.split(".")[1]
            m = re.search(r"^theorem\s+" + re.escape(name) + r"\b(.*?)(?=^theorem\s|^end\s|\Z)",
                          dom_src, re.M | re.S)
            check(m is not None, f"Missing domain theorem {d}")
    check(found == set(A.S2_STRICT_RECIPES), "Stale S2_STRICT_RECIPES entry")

    # Verify that each registered Option-valued statement corresponds to its recipe text.
    translate = {"add":"add","sub":"sub","mul":"mul","div":"div","half":"half","minus":"minus",
                 "sqr":"sqr","exp":"ex","ln":"ln","sqrt":"rt","sin":"sn","cos":"cs","sinh":"sh","cosh":"ch"}
    import ast
    def conv(n):
        if isinstance(n, ast.Name): return f"(c {n.id})"
        if isinstance(n, ast.Constant): return f"(c {n.value})"
        if isinstance(n, ast.Call):
            return "(" + translate[n.func.id] + " " + " ".join(conv(a) for a in n.args) + ")"
        raise ValueError(ast.dump(n))
    def norm(s): return " ".join(s.strip().strip("()").split())
    for r in recipes:
        d = A.S2_STRICT_RECIPES.get(r["lean_theorem"])
        if not d: continue
        name = d.split(".")[1]
        m = re.search(r"^theorem\s+" + re.escape(name) + r"[^\n]*:\n\s*(.*?)\s*=\s*(.*?)\s*:=\s*by",
                      dom_src, re.M)
        check(m is not None, f"Cannot read statement {d}")
        if m:
            expected = conv(ast.parse(r["template_expr"], mode="eval").body)
            check(norm(m.group(1)) == norm(expected), f"Domain statement differs for {d}: {m.group(1)} != {expected}")

    lean = {"proved_lean"}
    for regime, strict in (("S3_stage2_plus_stage3_proved_strict", True),
                           ("D1_stage2_plus_stage3_proved_all_equiv", False)):
        dv = analysis["derivations"][regime]
        graph = A.make_graph(s2, s3, allowed2=lean, include3=True, proved3=True, strict_only=strict)
        known = set(dv["seed"])
        check(len(known) == analysis["generating_sets"][regime]["min_size"], f"Seed size mismatch {regime}")
        for st in dv["steps"]:
            check(st["target"] not in known, f"Repeated target in {regime}: {st['target']}")
            check(set(st["deps"]) <= known, f"Dependency out of order in {regime}: {st['target']}")
            check(st["evidence_level"] == "proved_lean", f"Non-Lean derivation step: {st}")
            check(st["lean_theorem"] in theorems, f"Missing derivation theorem: {st}")
            clean = {k: st[k] for k in ("source","target","expr","deps","used_consts","equivalence",
                                        "evidence_level","lean_theorem","domain_theorem")}
            check(clean in graph, f"Derivation step is not a recorded edge: {regime} {st['target']}")
            if strict:
                check(st["equivalence"] == "strict", f"Non-strict step in {regime}: {st['target']}")
            known.add(st["target"])
        check(known == A.OP_SET, f"Incomplete derivation {regime}")

    csv_steps = rows(S3 / "derivations.csv")
    check(len(csv_steps) == sum(len(d["steps"]) for d in analysis["derivations"].values()),
          "derivations.csv length mismatch")
    expected_csv = [(name, st) for name, d in analysis["derivations"].items() for st in d["steps"]]
    for c, (name, st) in zip(csv_steps, expected_csv):
        check(c["regime"] == name and c["target"] == st["target"] and c["expr"] == st["expr"]
              and c["lean_theorem"] == st["lean_theorem"], f"derivations.csv mismatch: {c}")

    numeric = N.scan_rows(s3)
    for d in numeric:
        check(d["recorded"] == d["corrected_grid"], f"Classification mismatch: {d['target']} {d['expr']}")
        check(d["additional_points"] != "value_mismatch", f"Additional-point value mismatch: {d['target']} {d['expr']}")
        if d["recorded"] == "strict":
            check(d["additional_points"] == "strict", f"Additional-point domain mismatch: {d['target']} {d['expr']}")

    modules = ("OperatorMap", "OperatorMapStage2", "OperatorMapStage3", "OperatorMapDomains")
    for mod in modules:
        src = (BASE / f"{mod}.lean").read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code = re.sub(r"--.*", "", code)
        check(not re.search(r"\b(sorry|native_decide|axiom)\b", code), f"Forbidden proof construct in {mod}")

    gln = os.environ.get("GLN_REPO", "/workspace/gln-verify/repo")
    base_lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=gln, capture_output=True, text=True, check=True).stdout.strip()
    lean_path = os.pathsep.join([str(BASE / "oleans"), base_lp])
    env = dict(os.environ, LEAN_PATH=lean_path)
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env.get("PATH", "")

    (BASE / "oleans").mkdir(parents=True, exist_ok=True)
    if "--no-compile" not in sys.argv:
        for mod in modules:
            p = subprocess.run(["lean", "-R", str(BASE), "-o", str(BASE / "oleans" / f"{mod}.olean"),
                                str(BASE / f"{mod}.lean")], cwd=os.environ.get("GLN_REPO", "/workspace/gln-verify/repo"),
                               env=env, text=True, capture_output=True)
            check(p.returncode == 0, f"Lean compilation failed for {mod}:\n{p.stdout}\n{p.stderr}")
        check(not any("Lean compilation failed" in e for e in errors), "Stopping before axiom check") 
    if not any("Lean compilation failed" in e for e in errors):
        cmd = "import OperatorMap\nimport OperatorMapStage3\nimport OperatorMapDomains\n"
        ordered = sorted(theorems)
        cmd += "\n".join("#print axioms " + t for t in ordered) + "\n"
        p = subprocess.run(["lean", "--stdin"], input=cmd, cwd=os.environ.get("GLN_REPO", "/workspace/gln-verify/repo"),
                           env=env, text=True, capture_output=True)
        output = p.stdout + p.stderr
        check(p.returncode == 0, "Axiom check failed:\n" + output)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        seen = set()
        for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output):
            seen.add(m.group(1))
            axs = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
            check(axs <= allowed, f"Nonstandard axioms for {m.group(1)}: {sorted(axs-allowed)}")
        check(seen == theorems, f"Axiom output missing theorems: {sorted(theorems-seen)}")

    if errors:
        for e in errors:
            print("FAIL:", e)
        raise SystemExit(1)
    print(f"STAGE 3 AUDIT PASS: {len(s3)} routes, {len(A.S2_STRICT_RECIPES)} catalog domain proofs, "
          f"{len(analysis['derivations'])} Lean-only derivations, {len(theorems)} Lean theorems; standard axioms only.")

if __name__ == "__main__":
    main()
