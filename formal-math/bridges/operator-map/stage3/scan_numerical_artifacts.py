#!/usr/bin/env python3
"""Audit recorded routes for floating-point classification and value artifacts."""
from __future__ import annotations
import ast, csv, json, math, sys
from pathlib import Path

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent.parent
S3 = BASE / "stage3"
import enum_longer_routes as E

U, B = dict(E.UNARY), dict(E.BINARY)
RAW_U = dict(U)
RAW_U.update({
    "sin": E.safe(math.sin, lambda x: abs(x) < 1e12),
    "cos": E.safe(math.cos, lambda x: abs(x) < 1e12),
    "tan": E.safe(math.tan, lambda x: abs(x) < 1e12 and abs(math.cos(x)) > 1e-12),
})

EXTRA1 = [-3 * math.pi / 2, -math.pi, -math.pi / 2, -1.0, -0.0, 0.37, 1.0,
          math.pi / 2, math.pi, 3 * math.pi / 2, 2 * math.pi, 3.7, -4.2, 1e-6]
EXTRA2_BASE = [-math.pi, -1.0, 0.0, 0.37, 1.0, math.pi / 2, 3.7]

def evaluate(expr, x, y=None, raw=False, suspicious=None):
    unary = RAW_U if raw else U
    def go(n):
        if isinstance(n, ast.Name):
            return {"x": x, "y": y, "e": math.e, "pi": math.pi}[n.id]
        if isinstance(n, ast.Constant):
            return float(n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            v = go(n.operand)
            return None if v is None else -v
        if isinstance(n, ast.Call):
            args = [go(a) for a in n.args]
            f = n.func.id
            v = unary[f](args[0]) if f in unary else B[f](*args)
            if suspicious is not None:
                flags = []
                if v is not None and 0 < abs(v) < 1e-10:
                    flags.append("near-zero value")
                if f in ("arcsin", "arccos", "artanh") and args[0] is not None:
                    d = abs(abs(args[0]) - 1.0)
                    if 0 < d < 1e-10:
                        flags.append("near inverse-function boundary")
                if f in ("ln", "sqrt", "arcosh") and args[0] is not None:
                    boundary = 1.0 if f == "arcosh" else 0.0
                    if 0 < abs(args[0] - boundary) < 1e-10:
                        flags.append("near domain boundary")
                if f == "pow" and args[0] is not None and 0 < abs(args[0]) < 1e-10:
                    flags.append("near-zero power base")
                if f == "logx" and args[0] is not None and 0 < abs(args[0] - 1.0) < 1e-10:
                    flags.append("near unit logarithm base")
                for fl in flags:
                    suspicious.append({"x": x, "y": y, "subexpr": ast.unparse(n), "value": v, "flag": fl})
            return v
        raise ValueError(ast.dump(n))
    return go(ast.parse(expr, mode="eval").body)

def classify(r, points, raw=False, suspicious=None):
    defined_mismatch, value_mismatch, close_nonzero = [], [], []
    shared = 0
    for x, y in points:
        a = evaluate(r["expr"], x, y, raw, suspicious)
        if r["arity"] == "1":
            b = (RAW_U if raw else U)[r["target"]](x)
        else:
            b = B[r["target"]](x, y)
        if (a is None) != (b is None):
            defined_mismatch.append([x, y, a, b])
        elif a is not None and b is not None:
            shared += 1
            diff = abs(a - b)
            scale = max(1.0, abs(a), abs(b))
            if diff > 1e-9 * scale:
                value_mismatch.append([x, y, a, b])
            elif diff > 1e-14 * scale:
                close_nonzero.append([x, y, a, b])
    label = "strict" if not defined_mismatch else "value_only"
    if value_mismatch:
        label = "value_mismatch"
    return {"label": label, "shared": shared, "domain_differences": defined_mismatch,
            "value_differences": value_mismatch, "small_value_differences": len(close_nonzero)}

def scan_rows(rows):
    out = []
    for r in rows:
        if r["arity"] == "1":
            grid = [(x, None) for x in E.G1]
            extra = [(x, None) for x in EXTRA1]
        else:
            grid = list(E.G2)
            extra = [(x, y) for x in EXTRA2_BASE for y in EXTRA2_BASE]
        flags = []
        raw = classify(r, grid, raw=True, suspicious=flags)
        cur = classify(r, grid, raw=False)
        ex = classify(r, extra, raw=False)
        out.append({
            "target": r["target"], "expr": r["expr"], "recorded": r["equivalence"],
            "evidence_level": r["evidence_level"],
            "raw_grid": raw["label"], "corrected_grid": cur["label"],
            "additional_points": ex["label"],
            "raw_near_boundary_flags": len(flags),
            "raw_near_boundary_examples": flags[:3],
            "additional_domain_differences": ex["domain_differences"][:4],
            "additional_value_differences": ex["value_differences"][:4],
            "small_value_differences": cur["small_value_differences"],
        })
    return out

def main():
    rows = list(csv.DictReader((S3 / "longer_routes.csv").open(encoding="utf-8")))
    result = {"current": scan_rows(rows)}
    old_path = S3 / "previous_routes_114.csv"
    if old_path.exists():
        result["previous"] = scan_rows(list(csv.DictReader(old_path.open(encoding="utf-8"))))
    (S3 / "numerical_audit.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    errors = []
    for group, data in result.items():
        print(f"--- {group}: {len(data)} routes ---")
        print("routes with raw near-boundary flags:", sum(bool(d["raw_near_boundary_flags"]) for d in data))
        for d in data:
            changed = d["raw_grid"] != d["corrected_grid"]
            extra_issue = d["additional_points"] not in (d["corrected_grid"],) and not (
                d["corrected_grid"] == "value_only" and d["additional_points"] in ("strict", "value_only"))
            if changed or extra_issue:
                print(d["target"], d["expr"], "recorded=", d["recorded"], "raw=", d["raw_grid"],
                      "corrected=", d["corrected_grid"], "extra=", d["additional_points"],
                      d["additional_domain_differences"][:2], d["additional_value_differences"][:2])
            if group == "current" and d["corrected_grid"] != d["recorded"]:
                errors.append(d)
    if errors:
        raise SystemExit(f"FAIL: {len(errors)} recorded labels disagree with corrected grid")
    print("NUMERICAL AUDIT: every current label agrees with the corrected grid.")

if __name__ == "__main__":
    sys.path.insert(0, str(S3))
    main()
