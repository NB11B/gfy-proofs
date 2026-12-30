#!/usr/bin/env python3
"""Independent cross-directory route, derivation, provenance, and numerical verifier.

Independently checks (without importing any stage-specific verifier):
  1. operator-map-stage5 (manifest, derivations, generating sets, provenance, numerics)
  2. operator-map (stage2_rebuild_edges, stage3/longer_routes, stage3/derivations)
  3. operator-map-recursion (recursion_routes, recursion_fillings, numerics)
  4. operator-map-stage4 (annotated routes, alternative routes, derivations, numerics)
  5. subspace-bridge & subspace-bridge-2 (theorem resolution, cross-directory refs)
"""
import ast
import csv
import itertools
import json
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

OPS_28 = [
    "add", "arccos", "arcosh", "arcsin", "arctan", "arsinh", "artanh", "avg",
    "cos", "cosh", "div", "exp", "half", "hypot", "inv", "ln", "logx",
    "minus", "mul", "pow", "sigma", "sin", "sinh", "sqr", "sqrt", "sub",
    "tan", "tanh",
]
OPS_SET = set(OPS_28)

ERRORS = []


def err(msg):
    ERRORS.append(msg)
    print("FAIL:", msg)


# ---------- 1. Independent Lean theorem indexer ----------

def strip_lean_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        two = src[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
            continue
        if depth:
            if two == "-/":
                depth -= 1
                i += 2
                continue
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if two == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def index_lean_theorems():
    thms = set()
    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_']+)",
        re.M,
    )
    ns_re = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)", re.M)
    end_re = re.compile(r"^end\s+([A-Za-z0-9_.]+)", re.M)
    for lf in ROOT.rglob("*.lean"):
        if "oleans" in lf.parts or ".lake" in lf.parts:
            continue
        txt = strip_lean_comments(lf.read_text(errors="ignore"))
        ns_stack = []
        for line in txt.splitlines():
            m = ns_re.match(line)
            if m:
                ns_stack.append(m.group(1))
                continue
            m = end_re.match(line)
            if m and ns_stack and ns_stack[-1] == m.group(1):
                ns_stack.pop()
                continue
            m = decl_re.match(line)
            if m:
                name = m.group(1)
                thms.add(name)
                if ns_stack:
                    thms.add(".".join(ns_stack + [name]))
                thms.add(f"{lf.stem}.{name}")
    return thms


# ---------- 2. Independent operator evaluator ----------

def safe_call(fn, *args):
    try:
        if any(math.isnan(a) or math.isinf(a) for a in args):
            return None
        v = fn(*args)
        if math.isnan(v) or math.isinf(v):
            return None
        return float(v)
    except (ValueError, ZeroDivisionError, OverflowError):
        return None


PRIM = {
    "add": lambda a, b: safe_call(lambda x, y: x + y, a, b),
    "sub": lambda a, b: safe_call(lambda x, y: x - y, a, b),
    "mul": lambda a, b: safe_call(lambda x, y: x * y, a, b),
    "div": lambda a, b: None if b == 0.0 else safe_call(lambda x, y: x / y, a, b),
    "avg": lambda a, b: safe_call(lambda x, y: 0.5 * (x + y), a, b),
    "min": lambda a, b: safe_call(min, a, b),
    "max": lambda a, b: safe_call(max, a, b),
    "minus": lambda a: safe_call(lambda x: -x, a),
    "inv": lambda a: None if a == 0.0 else safe_call(lambda x: 1.0 / x, a),
    "half": lambda a: safe_call(lambda x: 0.5 * x, a),
    "sqr": lambda a: safe_call(lambda x: x * x, a),
    "sqrt": lambda a: None if a < 0.0 else safe_call(math.sqrt, a),
    "exp": lambda a: None if a > 700.0 else safe_call(math.exp, a),
    "ln": lambda a: None if a <= 0.0 else safe_call(math.log, a),
    "sin": lambda a: safe_call(math.sin, a),
    "cos": lambda a: safe_call(math.cos, a),
    "tan": lambda a: safe_call(math.tan, a),
    "arcsin": lambda a: None if abs(a) > 1.0 else safe_call(math.asin, a),
    "arccos": lambda a: None if abs(a) > 1.0 else safe_call(math.acos, a),
    "arctan": lambda a: safe_call(math.atan, a),
    "sinh": lambda a: None if abs(a) > 700.0 else safe_call(math.sinh, a),
    "cosh": lambda a: None if abs(a) > 700.0 else safe_call(math.cosh, a),
    "tanh": lambda a: safe_call(math.tanh, a),
    "arsinh": lambda a: safe_call(math.asinh, a),
    "arcosh": lambda a: None if a < 1.0 else safe_call(math.acosh, a),
    "artanh": lambda a: None if abs(a) >= 1.0 else safe_call(math.atanh, a),
    "hypot": lambda a, b: safe_call(math.hypot, a, b),
    "logx": lambda a, b: None if (a <= 0.0 or a == 1.0 or b <= 0.0) else safe_call(lambda x, y: math.log(y) / math.log(x), a, b),
    "pow": lambda a, b: None if a <= 0.0 else safe_call(math.pow, a, b),
    "sigma": lambda a: None if a < -700.0 else safe_call(lambda x: 1.0 / (1.0 + math.exp(-x)), a),
    "id": lambda a: float(a),
    "abs": lambda a: safe_call(abs, a),
    "sgn": lambda a: 1.0 if a > 0.0 else (-1.0 if a < 0.0 else 0.0),
}

CONSTS = {"e": math.e, "pi": math.pi}


def eval_ast(node, env):
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return float(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        v = eval_ast(node.operand, env)
        return None if v is None else -v
    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        if node.id in CONSTS:
            return CONSTS[node.id]
        return None
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fn = PRIM.get(node.func.id)
        if fn is None:
            return None
        args = []
        for a in node.args:
            v = eval_ast(a, env)
            if v is None:
                return None
            args.append(v)
        return fn(*args)
    if isinstance(node, ast.BinOp):
        l = eval_ast(node.left, env)
        r = eval_ast(node.right, env)
        if l is None or r is None:
            return None
        if isinstance(node.op, ast.Add): return PRIM["add"](l, r)
        if isinstance(node.op, ast.Sub): return PRIM["sub"](l, r)
        if isinstance(node.op, ast.Mult): return PRIM["mul"](l, r)
        if isinstance(node.op, ast.Div): return PRIM["div"](l, r)
    return None


def eval_expr_str(expr_str, env):
    try:
        tree = ast.parse(expr_str, mode="eval").body
    except SyntaxError:
        return None
    return eval_ast(tree, env)


def calls_in(expr_str):
    tree = ast.parse(expr_str, mode="eval")
    return {
        n.func.id
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in OPS_SET
    }


def names_in(expr_str):
    try:
        tree = ast.parse(expr_str, mode="eval")
    except SyntaxError:
        return set()
    return {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}


def extract_stage5_ops(expr):
    ops = set()
    m = re.fullmatch(r"fold\(([^,]+),\s*A0=(.+?),\s*t0=(.+?),\s*t'=(.+)\)", expr)
    if m:
        comb, a0, t0, step = m.groups()
        if comb.strip() in OPS_SET:
            ops.add(comb.strip())
        ops |= calls_in(a0) | calls_in(t0) | calls_in(step)
        if "k" in names_in(step) or "n" in names_in(step):
            ops.add("add")
        return ops
    m = re.fullmatch(r"rec\(a0=(.+?),\s*a'=(.+)\)", expr)
    if m:
        a0, step = m.groups()
        ops |= calls_in(a0) | calls_in(step)
        return ops
    m = re.fullmatch(r"Newton\(u0=(.+?),\s*u'=(.+)\)", expr)
    if m:
        u0, step = m.groups()
        ops |= calls_in(u0) | calls_in(step)
        return ops
    m = re.fullmatch(r"compose\((.+)\)", expr)
    if m:
        return calls_in(m.group(1))
    return calls_in(expr)


def eval_stage5_route(expr, x, steps=120):
    m = re.fullmatch(r"fold\(([^,]+),\s*A0=(.+?),\s*t0=(.+?),\s*t'=(.+)\)", expr)
    if m:
        comb, a0_s, t0_s, step_s = m.groups()
        comb_fn = PRIM[comb.strip()]
        a = eval_expr_str(a0_s, {"x": x})
        t = eval_expr_str(t0_s, {"x": x})
        if a is None or t is None:
            return None
        for k in range(1, steps + 1):
            a = comb_fn(a, t)
            if a is None:
                return None
            t = eval_expr_str(step_s, {"x": x, "t": t, "k": float(k), "n": float(k), "a": a})
            if t is None:
                return None
            if abs(t) < 1e-16 and k > 20:
                break
        if abs(t) > 1e-3:
            return None
        return a
    m = re.fullmatch(r"rec\(a0=(.+?),\s*a'=(.+)\)", expr)
    if m:
        a0_s, step_s = m.groups()
        a = eval_expr_str(a0_s, {"x": x})
        if a is None:
            return None
        prev = a
        for _ in range(steps):
            nxt = eval_expr_str(step_s, {"x": x, "a": a})
            if nxt is None:
                return None
            prev, a = a, nxt
            if abs(a - prev) < 1e-14:
                break
        if abs(a - prev) > 1e-4:
            return None
        return a
    m = re.fullmatch(r"Newton\(u0=(.+?),\s*u'=(.+)\)", expr)
    if m:
        u0_s, step_s = m.groups()
        u = eval_expr_str(u0_s, {"x": x})
        if u is None:
            return None
        prev = u
        for _ in range(steps):
            nxt = eval_expr_str(step_s, {"x": x, "u": u})
            if nxt is None:
                return None
            prev, u = u, nxt
            if abs(u - prev) < 1e-14:
                break
        if abs(u - prev) > 1e-4:
            return None
        return u
    m = re.fullmatch(r"compose\((.+)\)", expr)
    if m:
        return eval_expr_str(m.group(1), {"x": x})
    if expr.startswith("(") and expr.endswith(")") and "b" in names_in(expr):
        # Coupled 2-variable recurrence (a', b')
        tree = ast.parse(expr, mode="eval").body
        if isinstance(tree, ast.Tuple) and len(tree.elts) == 2:
            inits = [(x, 1.0)] if "inv(b)" in expr else [(1.0, x)]
            for (a0, b0) in inits:
                a, b = a0, b0
                prev = a
                ok = True
                for _ in range(steps):
                    na = eval_ast(tree.elts[0], {"x": x, "a": a, "b": b})
                    nb = eval_ast(tree.elts[1], {"x": x, "a": a, "b": b})
                    if na is None or nb is None:
                        ok = False
                        break
                    prev, a, b = a, na, nb
                    if abs(a - prev) < 1e-14:
                        break
                if ok and abs(a - prev) <= 1e-4:
                    return a
        return None
    if "a" in names_in(expr):
        a = 1.0
        prev = a
        for _ in range(steps):
            nxt = eval_expr_str(expr, {"x": x, "a": a})
            if nxt is None:
                return None
            prev, a = a, nxt
            if abs(a - prev) < 1e-14:
                break
        if abs(a - prev) > 1e-4:
            return None
        return a
    return eval_expr_str(expr, {"x": x})


def eval_stage4_expr(expr, x, y=None, steps=120):
    env_base = {"x": x}
    if y is not None:
        env_base["y"] = y
    if expr.startswith("fold("):
        return eval_stage5_route(expr, x, steps=steps)
    m = re.fullmatch(r"rec\(a0=(.+?),\s*a'=(.+)\)", expr)
    if m:
        a0_s, step_s = m.groups()
        a = eval_expr_str(a0_s, env_base)
        if a is None:
            return None
        prev = a
        for _ in range(steps):
            nxt = eval_expr_str(step_s, {**env_base, "a": a})
            if nxt is None:
                return None
            prev, a = a, nxt
            if abs(a - prev) < 1e-14:
                break
        if abs(a - prev) > 1e-4:
            return None
        return a
    m = re.fullmatch(r"iter\(a0=(.+?),\s*b0=(.+?),\s*a'=(.+?),\s*b'=(.+)\)", expr)
    if m:
        a0_s, b0_s, a_s, b_s = m.groups()
        a = eval_expr_str(a0_s, env_base)
        b = eval_expr_str(b0_s, env_base)
        if a is None or b is None:
            return None
        prev = a
        for _ in range(steps):
            na = eval_expr_str(a_s, {**env_base, "a": a, "b": b})
            nb = eval_expr_str(b_s, {**env_base, "a": a, "b": b})
            if na is None or nb is None:
                return None
            prev, a, b = a, na, nb
            if abs(a - prev) < 1e-14:
                break
        if abs(a - prev) > 1e-4:
            return None
        return a
    return eval_expr_str(expr, env_base)


def norm_expr(s):
    s = re.sub(r"\s+", "", s)
    s = re.sub(r"A0=(?:sub\(1,1\)|add\(1,minus\(1\)\)|avg\(1,minus\(1\)\))", "A0=0", s)
    return s


# ---------- 3. Stage 5 verification ----------

def verify_stage5(lean_thms):
    d = ROOT / "operator-map-stage5"
    s4 = ROOT / "operator-map-stage4"
    s2 = ROOT / "operator-map"
    manifest = json.loads((d / "stage5_proved_routes_manifest.json").read_text())
    derivs = list(csv.DictReader((d / "stage5_derivations.csv").open()))
    gs = json.loads((d / "stage5_generating_sets.json").read_text())

    # Build enumerator provenance set independently
    csep_file = d / ("stage5_c_sep_matches_raw.csv" if (d / "stage5_c_sep_matches_raw.csv").exists() else "stage5_c_sep_matches_extract.csv")
    enum_sets = {}
    for label, path in [
        ("stage4", s4 / "stage4_alternative_routes.csv"),
        ("complete", d / "stage5_complete_matches_raw.csv"),
        ("complete_n5", d / "stage5_c_n5_complete_nonrat_matches.csv"),
        ("csep", csep_file),
        ("composition", d / "stage5_composition_matches.csv"),
        ("extension_e1", d / "stage5_extension_e1_matches.csv"),
    ]:
        if not path.exists():
            err(f"stage5 missing enumerator file: {path}")
            enum_sets[label] = set()
            continue
        rows = list(csv.DictReader(path.open()))
        enum_sets[label] = {
            (r["target"], norm_expr(re.sub(r"\bn\b", "k", r["expr"]) if label == "stage4" and r.get("family") == "C_accum_rec" else r["expr"]))
            for r in rows
        }

    test_xs = [-2.0, -0.7, -0.3, 0.0, 0.25, 0.5, 0.8, 1.0, 1.5, 2.0, 3.0]
    for i, r in enumerate(manifest):
        tgt = r["target"]
        expr = r["expr"]
        decl_ops = {x for x in r["ops"].split(";") if x}
        actual_ops = extract_stage5_ops(expr)
        if decl_ops != actual_ops:
            err(f"stage5 manifest[{i}] {tgt}: declared ops {sorted(decl_ops)} != actual {sorted(actual_ops)}")
        thms = [t.strip() for t in r["lean_theorem"].split(";") if t.strip()]
        if not thms:
            err(f"stage5 manifest[{i}] {tgt}: empty lean_theorem")
        for t in thms:
            if t not in lean_thms:
                err(f"stage5 manifest[{i}] {tgt}: theorem {t} not found in Lean files")
        if tgt == "artanh" and "OperatorMapStage5.artanh_series_n7_tendsto" not in thms:
            err(f"stage5 manifest[{i}] artanh missing limit value theorem artanh_series_n7_tendsto")
        if r["src"] == "hand_supplied" and tgt == "ln" and "OperatorMapStage5.ln_via_artanh_value" not in thms:
            err(f"stage5 manifest[{i}] ln hand_supplied missing value theorem ln_via_artanh_value")
        # Provenance check
        if r["provenance"] == "enumerated":
            key = (tgt, norm_expr(expr))
            src = r["src"]
            if src.startswith("stage4_"):
                ok = key in enum_sets["stage4"]
            elif src.endswith("_complete"):
                ok = key in enum_sets["complete"] or key in enum_sets["complete_n5"]
            elif src.endswith("_csep"):
                ok = key in enum_sets["csep"]
            elif src.startswith("composition_"):
                ok = key in enum_sets["composition"]
            elif src == "extension_e1":
                ok = key in enum_sets["extension_e1"]
            else:
                ok = False
            if not ok:
                err(f"stage5 manifest[{i}] {tgt} ({src}) not found in enumerator output")
        # Numerical re-evaluation
        is_unary = tgt in PRIM and tgt not in {"add", "sub", "mul", "div", "avg", "hypot", "logx", "pow", "min", "max"}
        if is_unary:
            hits = 0
            for x in test_xs:
                if r.get("eq") == "domain_restricted" and tgt == "inv" and not (0.0 < x < 2.0):
                    continue
                ref = PRIM[tgt](x)
                got = eval_stage5_route(expr, x, steps=200)
                if ref is not None and got is not None:
                    if abs(got - ref) > 1e-5 * max(1.0, abs(ref)):
                        err(f"stage5 manifest[{i}] {tgt} at x={x}: got={got}, ref={ref}")
                    hits += 1
            if hits == 0:
                err(f"stage5 manifest[{i}] {tgt}: 0 convergent test points")

    # Verify arctan n=7 numerical samples in compact C_sep extract
    csep_rows = list(csv.DictReader(csep_file.open()))
    csep_arctan_checked = 0
    for row in csep_rows:
        if row["target"] == "arctan":
            for x in [-0.7, -0.3, 0.25, 0.5, 0.8]:
                got = eval_stage5_route(row["expr"], x, steps=200)
                ref = math.atan(x)
                if got is None or abs(got - ref) > 1e-5:
                    err(f"stage5 csep arctan sample failed at x={x}: got={got}, ref={ref}")
            csep_arctan_checked += 1

    # Derivations check
    by_key = {}
    for row in derivs:
        by_key.setdefault((row["level"], row["regime"], row["seed"]), []).append(row)
    for (lvl, reg, seed_s), rows in by_key.items():
        avail = set(seed_s.split(";")) if seed_s else set()
        for row in rows:
            deps = set(row["deps"].split(";")) if row["deps"] else set()
            if not deps.issubset(avail):
                err(f"stage5 derivation ({lvl},{reg},{seed_s}) step {row['step']} {row['target']}: missing deps {deps - avail}")
            for t in [x.strip() for x in row["lean_theorem"].split(";") if x.strip()]:
                if t not in lean_thms:
                    err(f"stage5 derivation ({lvl},{reg},{seed_s}) step {row['step']}: missing theorem {t}")
            if row["provenance"] in {"enumerated", "hand_supplied"}:
                actual = extract_stage5_ops(row["expr"])
                if actual != deps:
                    err(f"stage5 derivation ({lvl},{reg},{seed_s}) step {row['step']} {row['target']}: deps {deps} != actual {actual}")
            avail.add(row["target"])

    # Independent generating-set & reachability recomputation
    s2_rows = list(csv.DictReader((s2 / "stage2_rebuild_edges.csv").open()))
    s3_rows = list(csv.DictReader((s2 / "stage3/longer_routes.csv").open()))

    def build_base_edges(strict_only):
        edges = []
        for r in s2_rows:
            if r["evidence_level"] != "proved_lean" or r["target"] == "id" or r.get("genuine_synthesis") not in ("True", "true", "yes"):
                continue
            eq = r.get("equivalence", "")
            thm = r.get("lean_theorem", "").strip()
            dom_strict = f"OperatorMapDomains.{thm.split('.')[-1]}_strict" in lean_thms if thm else False
            if strict_only and eq != "strict" and not dom_strict:
                continue
            deps = {x for x in r["used_ops"].split(";") if x and x != "id"}
            edges.append((r["target"], deps))
        for r in s3_rows:
            if r["evidence_level"] != "proved_lean" or r["target"] == "id":
                continue
            if strict_only and r.get("equivalence", "") != "strict":
                continue
            deps = {x for x in r["dep_ops"].split(";") if x and x != "id"}
            edges.append((r["target"], deps))
        return edges

    def closure(seed, edges):
        c = set(seed)
        changed = True
        while changed:
            changed = False
            for tgt, deps in edges:
                if tgt not in c and deps.issubset(c):
                    c.add(tgt)
                    changed = True
        return c

    def min_gen_size(edges):
        # Mandatory ops: any op with no edge targeting it must be in every generating set.
        targets = {t for t, _ in edges}
        mandatory = sorted(set(OPS_28) - targets)
        rem = [o for o in OPS_28 if o not in mandatory]
        # Pre-encode as bitmasks for fast closure
        idx = {o: i for i, o in enumerate(OPS_28)}
        full = (1 << len(OPS_28)) - 1
        bit_edges = []
        for t, deps in edges:
            if t in idx and all(d in idx for d in deps):
                dm = 0
                for d in deps:
                    dm |= 1 << idx[d]
                bit_edges.append((1 << idx[t], dm))
        mand_mask = 0
        for o in mandatory:
            mand_mask |= 1 << idx[o]
        rem_bits = [1 << idx[o] for o in rem]
        for extra in range(0, 8 - len(mandatory)):
            for comb in itertools.combinations(rem_bits, extra):
                m = mand_mask
                for b in comb:
                    m |= b
                changed = True
                while changed:
                    changed = False
                    for tb, dm in bit_edges:
                        if not (m & tb) and (m & dm) == dm:
                            m |= tb
                            changed = True
                if m == full:
                    return len(mandatory) + extra
        return None

    level_specs = {
        "n=1_complete": (1, {"stage4", "complete"}),
        "n=2_complete": (2, {"stage4", "complete"}),
        "n=3_complete": (3, {"stage4", "complete"}),
        "n=4_5_complete": (5, {"stage4", "complete"}),
        "n=7_csep_restricted": (7, {"stage4", "complete", "csep"}),
        "n=8_csep_restricted": (8, {"stage4", "complete", "csep"}),
        "composition_n7_separate": (7, {"stage4", "complete", "csep", "composition"}),
        "composition_n8_separate": (8, {"stage4", "complete", "csep", "composition"}),
        "hand_bridge_n7_separate": (7, {"stage4", "complete", "csep", "hand"}),
        "hand_bridge_n8_separate": (8, {"stage4", "complete", "csep", "hand"}),
        "extension_e1_separate": (5, {"stage4", "complete", "extension_e1"}),
    }

    def src_kind_n(src):
        if src == "hand_supplied": return "hand", 0
        if src == "extension_e1": return "extension_e1", 4
        m = re.fullmatch(r"stage4_n(\d+)", src)
        if m: return "stage4", int(m.group(1))
        m = re.fullmatch(r"stage5_n(\d+)_complete", src)
        if m: return "complete", int(m.group(1))
        m = re.fullmatch(r"stage5_n(\d+)_csep", src)
        if m: return "csep", int(m.group(1))
        m = re.fullmatch(r"composition_n(\d+)", src)
        if m: return "composition", int(m.group(1))
        raise ValueError(src)

    base_strict = build_base_edges(True)
    base_all = build_base_edges(False)
    for lvl, (lim, allowed) in level_specs.items():
        s5_edges_strict, s5_edges_all = [], []
        for r in manifest:
            knd, n = src_kind_n(r["src"])
            if knd not in allowed or (knd != "hand" and n > lim):
                continue
            deps = {x for x in r["ops"].split(";") if x}
            s5_edges_all.append((r["target"], deps))
            if r["eq"] == "strict":
                s5_edges_strict.append((r["target"], deps))
        for reg, edges in [("proved_strict", base_strict + s5_edges_strict), ("proved_all_equiv", base_all + s5_edges_all)]:
            got_min = min_gen_size(edges)
            exp_min = gs[lvl][reg]["min_size"]
            if got_min != exp_min:
                err(f"stage5 generating_sets {lvl}/{reg}: min_size got={got_min} != exp={exp_min}")
            for seed_key, exp_reach in gs[lvl]["rational_seeds"].items():
                got_reach = len(closure(seed_key.split(";"), edges))
                exp_cnt = exp_reach[reg + "_count"]
                if got_reach != exp_cnt:
                    err(f"stage5 generating_sets {lvl}/{reg} seed {seed_key}: reach got={got_reach} != exp={exp_cnt}")

    # Count raw numerical-only enumerator matches in Stage 5
    raw_counts = {}
    for fn in [
        "stage5_complete_matches_raw.csv",
        "stage5_c_n5_complete_nonrat_matches.csv",
        "stage5_composition_matches.csv",
        "stage5_extension_e1_matches.csv",
    ]:
        raw_counts[fn] = sum(1 for _ in csv.DictReader((d / fn).open()))
    return {
        "manifest": len(manifest),
        "derivations": len(derivs),
        "regimes": len(level_specs) * 2,
        "csep_arctan_samples_checked": csep_arctan_checked,
        "raw_enumerator_rows": raw_counts,
    }


# ---------- 4. Stage 2 & Stage 3 verification ----------

def verify_stage2_stage3(lean_thms):
    d = ROOT / "operator-map"
    s2 = list(csv.DictReader((d / "stage2_rebuild_edges.csv").open()))
    s3 = list(csv.DictReader((d / "stage3/longer_routes.csv").open()))
    s3d = list(csv.DictReader((d / "stage3/derivations.csv").open()))

    def concrete_s2_expr(row):
        expr = row["template_expr"]
        filling = row.get("filling", "").strip()
        if filling:
            for part in filling.split(";"):
                if "=" in part:
                    k, v = part.split("=", 1)
                    expr = re.sub(rf"\b{re.escape(k.strip())}\b", v.strip(), expr)
        return expr

    s2_num_only = 0
    for i, r in enumerate(s2):
        ev = r["evidence_level"]
        if ev == "numerical_grid":
            s2_num_only += 1
        thm = r.get("lean_theorem", "").strip()
        if ev == "proved_lean":
            if not thm:
                err(f"stage2 row {i} ({r['target']}): proved_lean with empty theorem")
            for t in thm.split(";"):
                if t.strip() and t.strip() not in lean_thms:
                    err(f"stage2 row {i} ({r['target']}): theorem {t} not found")
        expr = concrete_s2_expr(r).strip()
        tgt = r["target"]
        if expr and not any(k in expr for k in ["lim", "iter", "sum", "catalog", "->", "op0"]):
            is_bin = tgt in {"add", "sub", "mul", "div", "avg", "hypot", "logx", "pow", "min", "max"}
            pts = [(-1.3, 0.7), (0.4, 1.2), (1.7, 0.6)] if is_bin else [(-0.6,), (0.3,), (0.7,), (1.5,)]
            for pt in pts:
                ref = PRIM[tgt](*pt)
                env = {"x": pt[0], "y": pt[1]} if is_bin else {"x": pt[0]}
                got = eval_expr_str(expr, env)
                if ref is not None and got is not None:
                    if abs(got - ref) > 1e-4 * max(1.0, abs(ref)):
                        err(f"stage2 row {i} ({tgt}) at {pt}: got={got}, ref={ref}")

    s3_num_only = 0
    for i, r in enumerate(s3):
        ev = r["evidence_level"]
        if ev == "numerical_grid":
            s3_num_only += 1
        thm = r.get("lean_theorem", "").strip()
        if ev == "proved_lean":
            if not thm:
                err(f"stage3 row {i} ({r['target']}): proved_lean with empty theorem")
            for t in thm.split(";"):
                if t.strip() and t.strip() not in lean_thms:
                    err(f"stage3 row {i} ({r['target']}): theorem {t} not found")
        # Check used_ops / dep_ops consistency
        expr = r["expr"]
        used = calls_in(expr)
        decl_used = {x for x in r["used_ops"].split(";") if x}
        if used != decl_used:
            err(f"stage3 row {i} ({r['target']}): used_ops {decl_used} != parsed {used}")
        # Numerical check
        tgt = r["target"]
        is_bin = tgt in {"add", "sub", "mul", "div", "avg", "hypot", "logx", "pow", "min", "max"}
        pts = [(-1.3, 0.7), (0.4, 1.2), (1.7, 0.6)] if is_bin else [(-0.6,), (0.3,), (0.7,), (1.5,)]
        for pt in pts:
            ref = PRIM[tgt](*pt)
            env = {"x": pt[0], "y": pt[1]} if is_bin else {"x": pt[0]}
            got = eval_expr_str(expr, env)
            if ref is not None and got is not None:
                if abs(got - ref) > 1e-4 * max(1.0, abs(ref)):
                    err(f"stage3 row {i} ({tgt}) at {pt}: got={got}, ref={ref}")

    # Stage 3 derivations
    by_reg = {}
    for r in s3d:
        by_reg.setdefault(r["regime"], []).append(r)
    for reg, rows in by_reg.items():
        avail = set(OPS_28) - {r["target"] for r in rows}
        for r in rows:
            deps = {x for x in r["deps"].split(";") if x}
            if int(r["step"]) == 0 or r.get("source") == "seed":
                avail.add(r["target"])
                continue
            if not deps.issubset(avail):
                err(f"stage3 derivation ({reg}) step {r['step']} {r['target']}: missing deps {deps - avail}")
            for col in ("lean_theorem", "domain_theorem"):
                for t in [x.strip() for x in r.get(col, "").split(";") if x.strip()]:
                    if t not in lean_thms:
                        err(f"stage3 derivation ({reg}) step {r['step']}: missing theorem {t}")
            avail.add(r["target"])

    return {
        "stage2_rows": len(s2), "stage2_numerical_only": s2_num_only,
        "stage3_rows": len(s3), "stage3_numerical_only": s3_num_only,
        "stage3_derivations": len(s3d),
    }


# ---------- 5. Recursion & Stage 4 verification ----------

def verify_recursion(lean_thms):
    d = ROOT / "operator-map-recursion"
    routes = list(csv.DictReader((d / "recursion_routes.csv").open()))
    fillings = list(csv.DictReader((d / "recursion_fillings.csv").open()))

    num_routes = 0
    for i, r in enumerate(routes):
        sk = r["evidence_level"]
        thm = r.get("lean_theorem", "").strip()
        if sk == "numerical_only":
            num_routes += 1
            if thm:
                err(f"recursion route {i}: numerical_only has non-empty theorem {thm}")
        elif sk == "proved_lean":
            if not thm:
                err(f"recursion route {i}: proved_lean has empty theorem")
            for t in thm.split(";"):
                if t.strip() and t.strip() not in lean_thms:
                    err(f"recursion route {i}: theorem {t} not found")
        # Independent numerical check
        tgt = r["target"]
        expr = r["expr"]
        if tgt in PRIM:
            is_bin = tgt in {"add", "sub", "mul", "div", "avg", "hypot", "logx", "pow", "min", "max"}
            pts = [(0.4, 1.2), (1.7, 0.6)] if is_bin else [(0.3,), (0.7,), (1.5,)]
            for pt in pts:
                ref = PRIM[tgt](*pt)
                got = eval_stage4_expr(expr, pt[0], pt[1] if is_bin else None, steps=150)
                if ref is not None and got is not None:
                    if abs(got - ref) > 1e-4 * max(1.0, abs(ref)):
                        err(f"recursion route {i} ({tgt}) at {pt}: got={got}, ref={ref}")

    num_fillings = 0
    for i, r in enumerate(fillings):
        sk = r["evidence_level"]
        thm = r.get("lean_theorem", "").strip()
        if sk == "numerical_only":
            num_fillings += 1
            if thm:
                err(f"recursion filling {i}: numerical_only has non-empty theorem {thm}")
        elif sk == "proved_lean":
            for t in thm.split(";"):
                if t.strip() and t.strip() not in lean_thms:
                    err(f"recursion filling {i}: theorem {t} not found")

    return {
        "routes": len(routes), "routes_numerical_only": num_routes,
        "fillings": len(fillings), "fillings_numerical_only": num_fillings,
    }


def verify_stage4(lean_thms):
    d = ROOT / "operator-map-stage4"
    ann = list(csv.DictReader((d / "stage4_routes_annotated.csv").open()))
    alt = list(csv.DictReader((d / "stage4_alternative_routes.csv").open()))
    der = list(csv.DictReader((d / "stage4_derivations.csv").open()))

    ann_num = 0
    alt_num = 0
    for label, rows in [("annotated", ann), ("alternative", alt)]:
        for i, r in enumerate(rows):
            sk = r["evidence_level"]
            thm = r.get("lean_theorem", "").strip()
            if sk == "numerical_only":
                if label == "annotated": ann_num += 1
                else: alt_num += 1
                if thm:
                    err(f"stage4 {label}[{i}]: numerical_only has non-empty theorem {thm}")
            elif sk == "proved_lean":
                if not thm:
                    err(f"stage4 {label}[{i}]: proved_lean has empty theorem")
                for t in thm.split(";"):
                    if t.strip() and t.strip() not in lean_thms:
                        err(f"stage4 {label}[{i}]: theorem {t} not found")
            tgt = r["target"]
            expr = r["expr"]
            if tgt in PRIM:
                is_bin = tgt in {"add", "sub", "mul", "div", "avg", "hypot", "logx", "pow", "min", "max"}
                pts = [(0.4, 1.2), (1.7, 0.6)] if is_bin else [(0.3,), (0.7,), (1.5,)]
                for pt in pts:
                    ref = PRIM[tgt](*pt)
                    got = eval_stage4_expr(expr, pt[0], pt[1] if is_bin else None, steps=150)
                    if ref is not None and got is not None:
                        if abs(got - ref) > 1e-4 * max(1.0, abs(ref)):
                            err(f"stage4 {label}[{i}] ({tgt}) at {pt}: got={got}, ref={ref}")

    by_key = {}
    for r in der:
        by_key.setdefault((r["regime"], r["seed"]), []).append(r)
    for (reg, seed_s), rows in by_key.items():
        avail = set(seed_s.split(";"))
        for r in rows:
            deps = {x for x in r["deps"].split(";") if x}
            if not deps.issubset(avail):
                err(f"stage4 derivation ({reg},{seed_s}) step {r['step']}: missing deps {deps - avail}")
            for t in [x.strip() for x in r.get("lean_theorem", "").split(";") if x.strip()]:
                if t not in lean_thms:
                    err(f"stage4 derivation ({reg},{seed_s}) step {r['step']}: missing theorem {t}")
            avail.add(r["target"])

    return {
        "annotated": len(ann), "annotated_numerical_only": ann_num,
        "alternative": len(alt), "alternative_numerical_only": alt_num,
        "derivations": len(der),
    }


# ---------- 6. Subspace bridges & cross-directory refs ----------

def verify_subspace_bridges(lean_thms):
    counts = {}
    for sub in ("subspace-bridge", "subspace-bridge-2"):
        p = ROOT / sub / "bridge_links.json"
        data = json.loads(p.read_text())
        links = data["links"] if isinstance(data, dict) else data
        for lk in links:
            thms = list(lk.get("theorems", [])) + list(lk.get("lean_theorems", []))
            if lk.get("lean_theorem"):
                thms.extend(x.strip() for x in lk["lean_theorem"].split(";") if x.strip())
            label = (lk.get("label") or "").lower()
            if not thms and "frontier" not in label and "open" not in label:
                err(f"{sub} link {lk.get('id')}: no lean theorem cited")
            for t in thms:
                if t not in lean_thms:
                    err(f"{sub} link {lk.get('id')}: theorem {t} not found")
        counts[sub] = len(links)
    # Cross-directory reference check: ClassicalShadows.lean referenced by subspace-bridge-2
    cs_path = ROOT / "ClassicalShadows.lean"
    sb2_cs = ROOT / "subspace-bridge-2/SubspaceBridge2/ComplexShadows.lean"
    if not cs_path.is_file():
        err("Missing ClassicalShadows.lean referenced by subspace-bridge-2")
    elif sb2_cs.is_file():
        cs_txt = cs_path.read_text()
        sb2_txt = sb2_cs.read_text()
        for sym in ("pauli", "sgn", "proj", "wt", "cexp", "snap"):
            if f"def {sym}" not in cs_txt or f"def {sym}" not in sb2_txt:
                err(f"ClassicalShadows/{sym} definition mismatch with ComplexShadows.lean")
    return counts



# ---------- 7. Stage 5 recheck ----------

def _fold_acc(expr, x, N):
    m = re.fullmatch(r"fold\((\w+),\s*A0=([^,]+),\s*t0=([^,]+),\s*t'=(.+)\)", expr)
    if not m:
        return None
    comb, a0, t0, step = m.groups()
    A = eval_expr_str(a0, {"x": x})
    t = eval_expr_str(t0, {"x": x})
    if A is None or t is None:
        return None
    seq = [A]
    for k in range(1, N + 1):
        A = PRIM[comb](A, t)
        if A is None or abs(A) > 1e100:
            return None
        seq.append(A)
        t = eval_expr_str(step, {"t": t, "k": float(k), "x": x})
        if t is None or abs(t) > 1e100:
            return None
    tail = [abs(seq[i] - seq[i - 1]) for i in range(len(seq) - 5, len(seq))]
    if max(tail) < 1e-8 or (tail[-1] < 0.98 * tail[0] and max(tail) < 1e-2):
        return A
    return None


def _run3(fA, ft, fk, A0, t0, x, steps):
    A, t, k = A0, t0, 1.0
    for _ in range(steps):
        env = {"A": A, "t": t, "k": k, "x": x}
        nA, nt, nk = eval_expr_str(fA, env), eval_expr_str(ft, env), eval_expr_str(fk, env)
        if nA is None or nt is None or nk is None:
            return None
        A, t, k = nA, nt, nk
    return A


def verify_recheck(lean_thms):
    d = ROOT / "operator-map-stage5" / "recheck"
    if not d.is_dir():
        err("missing operator-map-stage5/recheck")
        return {}
    lean = (d / "RecheckStage5.lean").read_text()
    doc = (d / "RECHECK_AUDIT.md").read_text()

    required = [
        "heron_satisfies_familyA_hyp", "heron_limit_algebraic",
        "familyA_ratStart_cannot_reach_exp", "familyA_ratStart_cannot_reach_ln",
        "familyA_ratStart_cannot_reach_sin", "familyA_ratStart_cannot_reach_cos",
        "familyA_periodic_cannot_reach_exp", "familyA_periodic_cannot_reach_ln",
        "familyA_periodic_cannot_reach_sin", "familyA_periodic_cannot_reach_cos",
        "familyA_finite_steps_cannot_reach_exp", "familyA_finite_steps_cannot_reach_ln",
        "familyA_finite_steps_cannot_reach_sin", "familyA_finite_steps_cannot_reach_cos",
        "coupled3_exp_strict", "coupled3_cos_strict", "coupled3_sin_strict", "coupled3_ln_strict",
        "coupled3_ln_at_neg_one", "coupled3_ln_at_neg_one_tendsto",
    ]
    for name in required:
        if ("RecheckStage5." + name) not in lean_thms:
            err("recheck theorem missing: " + name)

    for name in ["familyA_cannot_reach_exp", "familyA_cannot_reach_ln", "familyA_cannot_reach_sin", "familyA_cannot_reach_cos"]:
        if ("OperatorMapStage5." + name) not in lean_thms:
            err("stage5 theorem missing: " + name)

    if not re.search(r"theorem coupled3_ln_strict\s*\(x : ℝ\)\s*\(hxne : x \+ 1 ≠ 0\)", lean):
        err("coupled3_ln_strict no longer states the hypothesis x + 1 ≠ 0")
    if "x = -1" not in doc or "excluded" not in doc:
        err("recheck doc does not document the exclusion of x = -1")
    if "loophole" in doc.lower():
        err("recheck doc still uses loophole wording")
    for phrase in [
        "restricted accumulator/term/counter shape",
        "uncharged start",
        "only within the tested step counts",
    ]:
        if phrase not in doc:
            err("recheck doc missing required statement: " + phrase)

    for needle in [
        "(s.1 + s.2.1, s.2.1 * (x / s.2.2), s.2.2 + 1)",
        "theorem coupled3_exp_strict (x : ℝ)",
        "theorem coupled3_cos_strict (x : ℝ)",
        "theorem coupled3_sin_strict (x : ℝ)",
    ]:
        if needle not in lean:
            err("recheck Lean statement mismatch: " + needle)

    slow = list(csv.DictReader((d / "recheck_c_n1_4_slow.csv").open()))
    slow5 = list(csv.DictReader((d / "recheck_c_n5_slow.csv").open()))
    if len(slow) != 4 or any(r["target"] != "exp" for r in slow):
        err("recheck slow n<=4 CSV is not the 4 known exp routes")
    if slow5:
        err("recheck slow n=5 CSV is not empty")
    grid = [-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0]
    for r in slow:
        hits = 0
        for x in grid:
            got = _fold_acc(r["expr"], x, 200)
            if got is None:
                continue
            if abs(got - math.exp(x)) > 1e-6 * max(1.0, abs(math.exp(x))):
                err(f"recheck slow route {r['expr']} at x={x}: got {got}, exp {math.exp(x)}")
            else:
                hits += 1
        if hits < 3:
            err(f"recheck slow route {r['expr']} matched too few points ({hits})")

    c3 = list(csv.DictReader((d / "recheck_coupled3_matches.csv").open()))
    if len(c3) != 2 or any(r["target"] != "exp" for r in c3):
        err("recheck coupled3 CSV is not the 2 exp routes")
    for r in c3:
        init = [p.strip() for p in r["init"].strip()[1:-1].split(",")]
        if init[0] != "0" or init[2] != "1":
            err("recheck coupled3 init is not (0, *, 1): " + r["init"])
        hits = 0
        for x in grid:
            t0 = 1.0 if init[1] == "1" else x
            got = _run3(r["f_A"], r["f_t"], r["f_k"], float(init[0]), t0, x, 300)
            if got is None:
                if x == 0.0 and "div(k, x)" in r["f_t"]:
                    continue
                err(f"recheck coupled3 {r['f_t']} undefined at x={x}")
                continue
            if abs(got - math.exp(x)) > 1e-6 * max(1.0, abs(math.exp(x))):
                err(f"recheck coupled3 {r['f_t']} at x={x}: got {got}, exp {math.exp(x)}")
            else:
                hits += 1
        expect = int(r["matched_x_count"])
        if hits != expect:
            err(f"recheck coupled3 {r['f_t']} matched {hits} points, CSV says {expect}")

    supplied = [
        ("cos", "add(A, t)", "mul(t, div(sqr(x), add(k, sub(k, sqr(add(k, k))))))", "add(k, 1)", 0.0, "1", math.cos),
        ("sin", "add(A, t)", "mul(t, div(sqr(x), minus(add(k, add(k, sqr(add(k, k)))))))", "add(k, 1)", 0.0, "x", math.sin),
        ("ln", "add(A, t)", "mul(t, mul(sqr(div(sub(x, 1), add(x, 1))), sub(1, inv(add(k, half(1))))))", "add(k, 1)", 0.0, "ln", math.log),
    ]
    for name, fA, ft, fk, A0, t0k, fn in supplied:
        hits = 0
        for x in [-2.0, -0.5, 0.25, 0.5, 1.0, 2.0, 3.0]:
            if name == "ln" and x <= 0:
                continue
            if t0k == "ln":
                t0 = 2.0 * ((x - 1.0) / (x + 1.0))
            elif t0k == "1":
                t0 = 1.0
            else:
                t0 = x
            got = _run3(fA, ft, fk, A0, t0, x, 500)
            ref = fn(x)
            if got is None or abs(got - ref) > 1e-6 * max(1.0, abs(ref)):
                err(f"recheck supplied coupled3 {name} at x={x}: got {got}, ref {ref}")
            else:
                hits += 1
        if hits < 3:
            err(f"recheck supplied coupled3 {name}: too few checks")

    # x = -1 is covered by RecheckStage5.coupled3_ln_at_neg_one, checked above by name.
    # The floating evaluator treats division by zero as undefined, while Lean uses a / 0 = 0,
    # so the numerical path is not used for this point.

    stage5_doc = (ROOT / "operator-map-stage5" / "STAGE5_SIZE_N.md").read_text()
    if "unverified raw candidates" not in stage5_doc:
        err("STAGE5_SIZE_N.md does not label raw match rows as unverified raw candidates")

    return {"slow_routes": len(slow), "coupled3_routes": len(c3), "supplied_witnesses": len(supplied)}


def main():
    lean_thms = index_lean_theorems()
    s5 = verify_stage5(lean_thms)
    s23 = verify_stage2_stage3(lean_thms)
    rec = verify_recursion(lean_thms)
    s4 = verify_stage4(lean_thms)
    sub = verify_subspace_bridges(lean_thms)
    rc = verify_recheck(lean_thms)

    print(f"Lean symbols indexed: {len(lean_thms)}")
    print(f"Stage 5: {s5['manifest']} manifest routes, {s5['derivations']} derivations, {s5['regimes']} generating-set regimes, {s5['csep_arctan_samples_checked']} C_sep arctan numerical samples")
    print(f"Stage 2/3: {s23['stage2_rows']} stage2 ({s23['stage2_numerical_only']} numerical_grid), {s23['stage3_rows']} stage3 ({s23['stage3_numerical_only']} numerical_grid), {s23['stage3_derivations']} derivations")
    print(f"Recursion: {rec['routes']} routes ({rec['routes_numerical_only']} numerical_only), {rec['fillings']} fillings ({rec['fillings_numerical_only']} numerical_only)")
    print(f"Stage 4: {s4['annotated']} annotated ({s4['annotated_numerical_only']} numerical_only), {s4['alternative']} alternative ({s4['alternative_numerical_only']} numerical_only), {s4['derivations']} derivations")
    print(f"Subspace bridges: {sub}")
    print(f"Recheck: {rc}")

    if ERRORS:
        print(f"FAIL: {len(ERRORS)} error(s) found")
        sys.exit(1)
    print("PASS: independent cross-directory verification passed with 0 errors")


if __name__ == "__main__":
    main()
