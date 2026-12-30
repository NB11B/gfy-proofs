#!/usr/bin/env python3
"""Provenance checks tying analysis routes to enumerator output files."""
import ast, csv, json, re
from collections import defaultdict
from pathlib import Path

D = Path(__file__).resolve().parent
S4 = D.parent / "operator-map-stage4"
S2 = D.parent / "operator-map"
ZERO = {"sub(1, 1)": {"sub"}, "add(1, minus(1))": {"add", "minus"},
        "avg(1, minus(1))": {"avg", "minus"}}

SOURCES = {
    "stage4": ("stage4_alternative_routes.csv", 5, None, None),
    "stage5_complete": ("stage5_complete_matches_raw.csv", 5, {"A_1var", "B_coupled_2var", "C_accum_rec"}, None),
    "restricted": ("stage5_c_sep_matches_extract.csv", 8, {"C_sep"}, None),
    "composition": ("stage5_composition_matches.csv", 8, {"composition_n7", "composition_n8"}, None),
    "extension_e1": ("stage5_extension_e1_matches.csv", 4, {"E1"}, None),
}

def read_csv(p):
    with open(p, newline="") as f:
        return list(csv.DictReader(f))

def split(s):
    return {x for x in (s or "").split(";") if x}

def normalize(expr):
    m = re.fullmatch(r"fold\((\w+), A0=(.*?), t0=(\w+), t'=(.*)\)", expr)
    if m and m.group(2) in ZERO:
        expr = f"fold({m.group(1)}, A0=0, t0={m.group(3)}, t'={m.group(4)})"
    return re.sub(r"\s+", "", expr)

def parse_route(expr, family=None):
    """Return syntactic expression components, operator set, and declared sizes."""
    m = re.fullmatch(r"fold\((\w+), A0=(.*?), t0=(\w+), t'=(.*)\)", expr)
    if m:
        b, a0, t0, g = m.groups()
        trees = [ast.parse(g, mode="eval")]
        ops = {b}
        if any(isinstance(n, ast.Name) and n.id == "k" for n in ast.walk(trees[0])):
            ops.add("add")
        if a0 in ZERO:
            ops |= ZERO[a0]
        elif a0 not in ("0", "1"):
            raise ValueError(expr)
    else:
        trees = [ast.parse(expr, mode="eval")]
        ops = set()
    for tr in trees:
        for n in ast.walk(tr):
            if isinstance(n, ast.Call):
                if not isinstance(n.func, ast.Name):
                    raise ValueError(expr)
                ops.add(n.func.id)
    return ops

def recursion_size(expr):
    m = re.fullmatch(r"fold\((\w+), A0=(.*?), t0=(\w+), t'=(.*)\)", expr)
    if m:
        expr = m.group(4)
    return sum(isinstance(n, ast.Call) for n in ast.walk(ast.parse(expr, mode="eval")))

def build_index():
    idx = defaultdict(list)
    specs = [
        ("stage5_complete_matches_raw.csv", "complete"),
        ("stage5_c_n5_complete_nonrat_matches.csv", "complete"),
        ("stage5_c_sep_matches_raw.csv" if (D / "stage5_c_sep_matches_raw.csv").exists() else "stage5_c_sep_matches_extract.csv", "restricted"),
        ("stage5_composition_matches.csv", "composition"),
        ("stage5_extension_e1_matches.csv", "extension_e1"),
        (str(S4 / "stage4_all_routes.csv"), "stage4"),
        (str(S4 / "stage4_alternative_routes.csv"), "stage4"),
        (str(S4 / "stage4_recovered_self_routes.csv"), "stage4"),
    ]
    for fn, kind in specs:
        p = D / fn
        if not p.exists():
            continue
        for r in read_csv(p):
            ex = r["expr"]
            fam = r.get("family") or "E1"
            if kind == "stage4" and fam == "C_accum_rec":
                ex = re.sub(r"\bn\b", "k", ex)
            if fam.startswith("composition_n"):
                n = int(r["n"])
                sz = int(r["size"])
            else:
                n = sz = recursion_size(ex)
            # Some alternative Stage 4 rows do not store a separate size.
            sizes = []
            for field in ("n", "size"):
                if r.get(field):
                    sizes.append(int(r[field]))
            if fam.startswith("composition_n"):
                if not sizes or int(r["size"]) != recursion_size(ex):
                    raise ValueError("invalid composition size: " + str(r))
            elif sizes:
                n = max(sizes)
            idx[(r["target"], normalize(ex))].append({
                "recorded_n": int(r.get("n") or r.get("size") or n),
                "file": Path(fn).name, "kind": kind, "family": fam,
                "n": n, "size": sz, "expr": ex, "row": r,
            })
    return idx

def source_rule(src):
    m = re.fullmatch(r"stage4_n(\d+)", src)
    if m: return {"complete", "stage4"}, int(m.group(1))
    m = re.fullmatch(r"stage5_n(\d+)_complete", src)
    if m: return {"complete", "stage4"}, int(m.group(1))
    m = re.fullmatch(r"stage5_n(\d+)_csep", src)
    if m: return {"restricted"}, int(m.group(1))
    m = re.fullmatch(r"composition_n(\d+)", src)
    if m: return {"composition"}, int(m.group(1))
    if src == "extension_e1": return {"extension_e1"}, 4
    return None, None

def level_limits(level):
    if level == "n=4_5_complete":
        return 5, {"complete", "stage4"}
    m = re.fullmatch(r"n=(\d+)_complete", level)
    if m: return int(m.group(1)), {"complete", "stage4"}
    m = re.fullmatch(r"n=(\d+)_csep_restricted", level)
    if m: return int(m.group(1)), {"complete", "stage4", "restricted"}
    m = re.fullmatch(r"composition_n(\d+)_separate", level)
    if m: return int(m.group(1)), {"complete", "stage4", "restricted", "composition"}
    if level == "extension_e1_separate":
        return 5, {"complete", "stage4", "extension_e1"}
    m = re.fullmatch(r"hand_bridge_n(\d+)_separate", level)
    if m: return int(m.group(1)), {"complete", "stage4", "restricted", "hand"}
    raise ValueError("unknown level " + level)

HAND_EXPR = "mul(2, artanh(div(sub(x, 1), add(x, 1))))"

_BASE = None

def baseline_provenance(e, kinds):
    return kinds

def build_baseline():
    global _BASE
    if _BASE is not None:
        return _BASE
    import sys
    if str(D) not in sys.path:
        sys.path.insert(0, str(D))
    import stage4_analysis_lib as A
    s2 = read_csv(S2 / "stage2_rebuild_edges.csv")
    s3 = read_csv(S2 / "stage3/longer_routes.csv")
    out = defaultdict(list)
    graphs = A.make_graph(s2, s3, [], include4=False, allowed2={"proved_lean"},
                          proved_only=True, strict_only=False)
    for e in graphs:
        src = e["source"]
        if src == "stage2":
            origin = [r["source_kind"] for r in s2 if r["target"] == e["target"]
                      and A.concrete_s2(r) == e["expr"] and r["lean_theorem"] == e["lean_theorem"]]
            if not origin:
                raise AssertionError(e)
            kinds = {"inherited_enumerated" if k == "size_le_2_enum" else "inherited_" + k for k in origin}
        elif src == "stage3":
            kinds = {"inherited_enumerated"}
        else:
            kinds = {"inherited_catalog_bridge"}
        key = (src, e["target"], e["expr"], tuple(sorted(e["deps"])))
        for k in sorted(kinds):
            out[key].append({"provenance": k, "edge": e})
    _BASE = out
    return out

def baseline_index():
    return build_baseline()

def provenance_of(src, target, expr, deps):
    if src == "hand_supplied":
        return "hand_supplied"
    if src in ("stage2", "stage3", "catalog_sigma"):
        return baseline_index()[(src, target, expr, tuple(sorted(deps)))][0]["provenance"]
    return "enumerated"

def check_route(route, idx, level=None):
    src = route.get("src", route.get("source", ""))
    target = route["target"]
    expr = route["expr"]
    deps = split(route.get("ops", route.get("deps", "")))
    if level is not None:
        lim, allowed = level_limits(level)
    if src in ("stage2", "stage3", "catalog_sigma"):
        if route.get("provenance") == "enumerated":
            raise AssertionError(f"inherited route mislabeled as Stage 5 enumeration: {route}")
        key = (src, target, expr, tuple(sorted(deps)))
        matches = baseline_index().get(key, [])
        if not matches:
            raise AssertionError(f"inherited route absent from its recorded input: {route}")
        prov = route.get("provenance")
        if prov is not None and prov not in {m["provenance"] for m in matches}:
            raise AssertionError(f"incorrect inherited provenance: {route}")
        return {"kind": "inherited", "file": ""}
    if src == "hand_supplied":
        if not (target == "ln" and expr == HAND_EXPR):
            raise AssertionError(f"unexpected hand-supplied route: {route}")
        if level is not None and "hand" not in level_limits(level)[1]:
            raise AssertionError(f"hand-supplied route in level {level}: {route}")
        return {"kind": "hand", "file": ""}
    kinds, declared = source_rule(src)
    if kinds is None:
        raise AssertionError(f"unknown provenance label {src!r}: {route}")
    if route.get("provenance", "enumerated") != "enumerated":
        raise AssertionError(f"inconsistent provenance: {route}")
    if src.startswith("stage4"):
        if src != f"stage4_n{recursion_size(expr)}":
            raise AssertionError(f"inherited route has incorrect size label: {route}")
    found = [x for x in idx.get((target, normalize(expr)), []) if x["kind"] in kinds and x["n"] <= declared]
    if not found:
        raise AssertionError(f"route labeled {src} is absent from enumerator output: {target} = {expr}")
    expected = parse_route(expr)
    if deps != expected:
        raise AssertionError(f"operator charges differ: {src}: {expr}; recorded {sorted(deps)}, expected {sorted(expected)}")
    if src == "extension_e1" and recursion_size(expr) > 4:
        raise AssertionError(route)
    if level is not None:
        lim, allowed = level_limits(level)
        found = [x for x in found if x["kind"] in allowed and x["n"] <= lim]
        if not found or declared > lim:
            # E1 is evaluated on top of the complete tier; its own size is independent.
            if not (level == "extension_e1_separate" and src == "extension_e1"
                    and any(x["kind"] == "extension_e1" for x in idx.get((target, normalize(expr)), []))):
                raise AssertionError(f"route {src} ({target}={expr}) not available at {level}")
    recorded = route.get("enumerator_output")
    if recorded is not None:
        # The manifest records one specific enumerator output; require that file.
        exact = [x for x in found if x["file"] == recorded]
        if not exact and level == "extension_e1_separate" and src == "extension_e1":
            exact = [x for x in idx.get((target, normalize(expr)), []) if x["file"] == recorded and x["kind"] == "extension_e1"]
        if not exact:
            raise AssertionError(f"recorded enumerator output does not contain route: {route}")
        found = exact
    return found[0]
