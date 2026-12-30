#!/usr/bin/env python3
"""
Stage 3 Pillar 1 (v2 — Antichain Pruning, Constant Provenance, Zero Route Cap):
Bottom-Up Longer-Route Enumeration over the Full 28-Operator Real Catalog.

Declared Boundary:
- Operators: all 20 unary and 8 binary real catalog recipes (same domains as Stage 2).
- Constant provenance (from shadow.txt C.1):
  * e  := exp(1)     -> depends on {exp}
  * pi := 4*(arctan(1/2)+arctan(1/3)) -> charged to {arctan} in the main analysis;
                                             a direct expansion also needs add, div, mul
  * -1 := NEG(1)     -> depends on {minus}, charged before antichain pruning
  * 1                -> declared unit
  * 2 := D(1)        -> catalog doubling D, which is not one of the 28 operators;
                        treated as available
- Observational-equivalence antichain pruning:
  * Unary grid G1 (13 points), Binary grid G2 (36 pairs: 6x6 with non-reciprocal positives).
  * For each observational signature sk, we keep the FULL ANTICHAIN of minimal
    dep_ops sets (dep_ops = used_ops | const_source_ops). A candidate is pruned
    if and only if an already-seen expression with the same grid signature has
    dep_ops' <= dep_ops. Pruning is relative to rounded numerical signatures and the prefilters
    used for target matching; it does not preserve every syntactic route.
- Exact search scope:
  * Unary-output search (leaves {x, 1, -1, 2, e, pi}):
      Sizes 1, 2, 3: every combination of surviving antichain representatives
      (skipping constant-only combinations at size >= 2). Not exhaustive over all
      syntactic expressions; recorded routes are minimal dependency sets only.
  * Binary-output search (leaves {x, y, 1, -1, 2, e}):
      Sizes 1, 2, 3: every combination of surviving antichain representatives
      (requiring both x and y syntactically at size 3; skipping constant-only at size >= 2).
      Size-4 symmetric family u1(b1(u2(x), u3(y))): exhaustive over all 20*8*20*20 = 64,000
      expressions with zero pruning (covers hypot, exp/ln add & mul bridges, etc.).
- No cap on routes per target: for every target, we record the COMPLETE antichain of
  minimal genuine dep_ops sets (target not in dep_ops), separately for strict and
  value_only matches.
"""
from __future__ import annotations
import csv
import json
import math
import time
from pathlib import Path
from typing import Callable, Optional

OUT_DIR = Path(__file__).resolve().parent
Val = Optional[float]

def safe(fn: Callable[[float], float], dom: Callable[[float], bool]) -> Callable[[Val], Val]:
    def w(x: Val) -> Val:
        if x is None or not math.isfinite(x) or not dom(x): return None
        try:
            v = fn(x)
            return v if math.isfinite(v) else None
        except (ValueError, ZeroDivisionError, OverflowError):
            return None
    return w

def safe2(fn: Callable[[float, float], float], dom: Callable[[float, float], bool]) -> Callable[[Val, Val], Val]:
    def w(x: Val, y: Val) -> Val:
        if x is None or y is None or not (math.isfinite(x) and math.isfinite(y)) or not dom(x, y): return None
        try:
            v = fn(x, y)
            return v if math.isfinite(v) else None
        except (ValueError, ZeroDivisionError, OverflowError):
            return None
    return w

# Numerical heuristic: trig values at multiples of pi/2 can leave ~1e-16 residues.
# Snap only sin/cos outputs; all downstream domain checks then see exact zero.
def snap_trig(v: float) -> float:
    return 0.0 if abs(v) < 1e-12 else v

UNARY = [
    ("inv",    safe(lambda x: 1.0 / x, lambda x: x != 0.0)),
    ("half",   safe(lambda x: x / 2.0, lambda x: True)),
    ("minus",  safe(lambda x: -x, lambda x: True)),
    ("sqr",    safe(lambda x: x * x, lambda x: abs(x) < 1e150)),
    ("exp",    safe(math.exp, lambda x: x < 700.0)),
    ("ln",     safe(math.log, lambda x: x > 0.0)),
    ("sqrt",   safe(math.sqrt, lambda x: x >= 0.0)),
    ("sigma",  safe(lambda x: 1.0 / (1.0 + math.exp(-x)) if x > -700 else 0.0, lambda x: True)),
    ("sin",    safe(lambda x: snap_trig(math.sin(x)), lambda x: abs(x) < 1e12)),
    ("cos",    safe(lambda x: snap_trig(math.cos(x)), lambda x: abs(x) < 1e12)),
    ("tan",    safe(lambda x: snap_trig(math.tan(x)), lambda x: abs(x) < 1e12 and snap_trig(math.cos(x)) != 0.0)),
    ("arcsin", safe(math.asin, lambda x: -1.0 <= x <= 1.0)),
    ("arccos", safe(math.acos, lambda x: -1.0 <= x <= 1.0)),
    ("arctan", safe(math.atan, lambda x: True)),
    ("sinh",   safe(math.sinh, lambda x: abs(x) < 700.0)),
    ("cosh",   safe(math.cosh, lambda x: abs(x) < 700.0)),
    ("tanh",   safe(math.tanh, lambda x: True)),
    ("arsinh", safe(math.asinh, lambda x: True)),
    ("arcosh", safe(math.acosh, lambda x: x >= 1.0)),
    ("artanh", safe(math.atanh, lambda x: -1.0 < x < 1.0)),
]

BINARY = [
    ("add",   safe2(lambda x, y: x + y, lambda x, y: True)),
    ("sub",   safe2(lambda x, y: x - y, lambda x, y: True)),
    ("mul",   safe2(lambda x, y: x * y, lambda x, y: True)),
    ("div",   safe2(lambda x, y: x / y, lambda x, y: y != 0.0)),
    ("avg",   safe2(lambda x, y: (x + y) / 2.0, lambda x, y: True)),
    ("logx",  safe2(lambda x, y: math.log(y) / math.log(x), lambda x, y: x > 0.0 and y > 0.0 and x != 1.0)),
    ("pow",   safe2(lambda x, y: math.exp(y * math.log(x)), lambda x, y: x > 0.0 and abs(y * math.log(x)) < 700.0)),
    ("hypot", safe2(math.hypot, lambda x, y: True)),
]

# Catalog constant source dependencies (shadow.txt C.1)
CONST_SOURCE_OPS: dict[str, frozenset[str]] = {
    "1":  frozenset(),
    "-1": frozenset({"minus"}),
    "2":  frozenset(),
    "e":  frozenset({"exp"}),
    "pi": frozenset({"arctan"}),
}

G1 = (-2.3, -1.5, -1.0, -0.6, -0.25, 0.0, 0.25, 0.6, 0.85, 1.0, 1.5, math.pi / 2.0, 2.3)
G2_BASE = (-1.3, 0.0, 0.35, 0.7, 1.0, 2.3)
G2 = tuple((x, y) for x in G2_BASE for y in G2_BASE)
G2_PROBE = 17  # (0.35, 2.3) in 6x6 grid (index 2*6 + 5)

def sig_key(vec: tuple[Val, ...]) -> Optional[tuple]:
    n_def = 0
    out = []
    for v in vec:
        if v is None:
            out.append(None)
        else:
            n_def += 1
            if abs(v) < 1e-11:
                out.append(0)
            elif abs(v) < 1e4:
                out.append(int(round(v * 1e6)))
            else:
                out.append(round(v, 2))
    return tuple(out) if n_def >= 2 else None

def match_target(vec: tuple[Val, ...], tvec: tuple[Val, ...], min_shared: int) -> Optional[str]:
    shared = 0
    same_dom = True
    for a, b in zip(vec, tvec):
        if (a is None) != (b is None):
            same_dom = False
            continue
        if a is not None and b is not None:
            shared += 1
            if abs(a - b) > 1e-9 * max(1.0, abs(a), abs(b)):
                return None
    if shared < min_shared:
        return None
    return "strict" if same_dom else "value_only"

def try_insert_antichain(
    ac_map: dict[tuple, list[frozenset[str]]],
    sk: tuple,
    dep: frozenset[str],
) -> bool:
    """Return True and update antichain iff no existing dep' <= dep for signature sk."""
    cur = ac_map.get(sk)
    if cur is None:
        ac_map[sk] = [dep]
        return True
    for d in cur:
        if d.issubset(dep):
            return False
    # Remove any strictly larger supersets
    ac_map[sk] = [d for d in cur if not dep.issubset(d)] + [dep]
    return True

def record_route(
    store: dict[str, dict[str, dict[frozenset[str], dict]]],
    tname: str,
    eq: str,
    size: int,
    expr: str,
    used_ops: frozenset[str],
    used_consts: frozenset[str],
    dep_ops: frozenset[str],
) -> None:
    """Maintain exact antichain of minimal dep_ops sets per (target, equivalence)."""
    if tname in dep_ops or not dep_ops:
        return
    bucket = store[tname][eq]
    # If eq == "value_only" and strict already has a <= dep_ops, skip
    if eq == "value_only":
        for d in store[tname]["strict"]:
            if d.issubset(dep_ops):
                return
    # Check dominance within same equivalence bucket
    for d in list(bucket.keys()):
        if d == dep_ops:
            prev = bucket[d]
            if (size, len(used_consts), expr) < (prev["size"], len(prev["used_consts"]), prev["expr"]):
                bucket[d] = {
                    "target": tname, "size": size, "expr": expr,
                    "used_ops": sorted(used_ops), "used_consts": sorted(used_consts),
                    "dep_ops": sorted(dep_ops), "equivalence": eq,
                    "evidence_level": "numerical_grid",
                }
            return
        if d.issubset(dep_ops):
            return
        if dep_ops.issubset(d):
            del bucket[d]
    bucket[dep_ops] = {
        "target": tname, "size": size, "expr": expr,
        "used_ops": sorted(used_ops), "used_consts": sorted(used_consts),
        "dep_ops": sorted(dep_ops), "equivalence": eq,
        "evidence_level": "numerical_grid",
    }
    # If eq == "strict", prune any value_only routes dominated by dep_ops
    if eq == "strict":
        vb = store[tname]["value_only"]
        for d in list(vb.keys()):
            if dep_ops.issubset(d):
                del vb[d]

def run_unary_search() -> dict:
    t0 = time.time()
    targets = {name: tuple(fn(x) for x in G1) for name, fn in UNARY}
    bucket_7: dict[int, list[str]] = {}
    bucket_10: dict[int, list[str]] = {}
    for tname, tvec in targets.items():
        if tvec[7] is not None:
            k = int(round(tvec[7] * 1e3))
            for dk in (-1, 0, 1):
                bucket_7.setdefault(k + dk, []).append(tname)
        if tvec[10] is not None:
            k = int(round(tvec[10] * 1e3))
            for dk in (-1, 0, 1):
                bucket_10.setdefault(k + dk, []).append(tname)

    # Tuple: (expr, vec, used_ops, used_consts, dep_ops, has_x)
    leaves = [
        ("x",  tuple(G1), frozenset(), frozenset(), frozenset(), True),
        ("1",  tuple(1.0 for _ in G1), frozenset(), frozenset({"1"}), CONST_SOURCE_OPS["1"], False),
        ("-1", tuple(-1.0 for _ in G1), frozenset(), frozenset({"-1"}), CONST_SOURCE_OPS["-1"], False),
        ("2",  tuple(2.0 for _ in G1), frozenset(), frozenset({"2"}), CONST_SOURCE_OPS["2"], False),
        ("e",  tuple(math.e for _ in G1), frozenset(), frozenset({"e"}), CONST_SOURCE_OPS["e"], False),
        ("pi", tuple(math.pi for _ in G1), frozenset(), frozenset({"pi"}), CONST_SOURCE_OPS["pi"], False),
    ]
    levels: dict[int, list[tuple]] = {0: leaves}
    ac_map: dict[tuple, list[frozenset[str]]] = {}
    for _, v, _, _, dep, _ in leaves:
        sk = sig_key(v)
        if sk is not None:
            try_insert_antichain(ac_map, sk, dep)

    store = {name: {"strict": {}, "value_only": {}} for name, _ in UNARY}
    stats = {"evaluated_by_size": {}, "kept_by_size": {}}

    def check_targets(size: int, expr: str, vec: tuple[Val, ...], uo: frozenset[str], uc: frozenset[str], dep: frozenset[str]) -> None:
        cands = None
        if vec[7] is not None and abs(vec[7]) < 1e6:
            cands = bucket_7.get(int(round(vec[7] * 1e3)))
        elif vec[10] is not None and abs(vec[10]) < 1e6:
            cands = bucket_10.get(int(round(vec[10] * 1e3)))
        if not cands:
            return
        for tname in cands:
            if tname in dep:
                continue
            eq = match_target(vec, targets[tname], min_shared=4)
            if eq is not None:
                record_route(store, tname, eq, size, expr, uo, uc, dep)

    for s in (1, 2, 3):
        ev_cnt = 0
        kept = []
        keep_for_next = (s < 3)
        for uname, ufn in UNARY:
            for e1, v1, u1, c1, d1, hx1 in levels[s - 1]:
                if s >= 2 and not hx1:
                    continue
                ev_cnt += 1
                vec = tuple(ufn(a) for a in v1)
                uo = u1 | {uname}
                dep = d1 | {uname}
                expr = f"{uname}({e1})"
                if hx1:
                    check_targets(s, expr, vec, uo, c1, dep)
                if keep_for_next:
                    sk = sig_key(vec)
                    if sk is not None and try_insert_antichain(ac_map, sk, dep):
                        kept.append((expr, vec, uo, c1, dep, hx1))
        for s1 in range(s):
            s2 = s - 1 - s1
            for bname, bfn in BINARY:
                for e1, v1, u1, c1, d1, hx1 in levels[s1]:
                    for e2, v2, u2, c2, d2, hx2 in levels[s2]:
                        hx = hx1 or hx2
                        if s >= 2 and not hx:
                            continue
                        ev_cnt += 1
                        vec = tuple(bfn(a, b) for a, b in zip(v1, v2))
                        uo = u1 | u2 | {bname}
                        uc = c1 | c2
                        dep = d1 | d2 | {bname}
                        expr = f"{bname}({e1}, {e2})"
                        if hx:
                            check_targets(s, expr, vec, uo, uc, dep)
                        if keep_for_next:
                            sk = sig_key(vec)
                            if sk is not None and try_insert_antichain(ac_map, sk, dep):
                                kept.append((expr, vec, uo, uc, dep, hx))
        levels[s] = kept
        stats["evaluated_by_size"][s] = ev_cnt
        stats["kept_by_size"][s] = len(kept)

    stats["elapsed_sec"] = round(time.time() - t0, 2)
    flat = []
    for tname, _ in UNARY:
        recs = list(store[tname]["strict"].values()) + list(store[tname]["value_only"].values())
        recs.sort(key=lambda r: (0 if r["equivalence"] == "strict" else 1, r["size"], len(r["dep_ops"]), r["expr"]))
        flat.extend(recs)
    return {"stats": stats, "routes": flat}

def run_binary_search() -> dict:
    t0 = time.time()
    targets = {name: tuple(fn(x, y) for (x, y) in G2) for name, fn in BINARY}
    bucket_p: dict[int, list[str]] = {}
    for tname, tvec in targets.items():
        k = int(round(tvec[G2_PROBE] * 1e3))
        for dk in (-1, 0, 1):
            bucket_p.setdefault(k + dk, []).append(tname)

    # Tuple: (expr, vec, used_ops, used_consts, dep_ops, mask)
    leaves = [
        ("x",  tuple(x for x, _ in G2), frozenset(), frozenset(), frozenset(), 1),
        ("y",  tuple(y for _, y in G2), frozenset(), frozenset(), frozenset(), 2),
        ("1",  tuple(1.0 for _ in G2), frozenset(), frozenset({"1"}), CONST_SOURCE_OPS["1"], 0),
        ("-1", tuple(-1.0 for _ in G2), frozenset(), frozenset({"-1"}), CONST_SOURCE_OPS["-1"], 0),
        ("2",  tuple(2.0 for _ in G2), frozenset(), frozenset({"2"}), CONST_SOURCE_OPS["2"], 0),
        ("e",  tuple(math.e for _ in G2), frozenset(), frozenset({"e"}), CONST_SOURCE_OPS["e"], 0),
    ]
    levels: dict[int, list[tuple]] = {0: leaves}
    ac_map: dict[tuple, list[frozenset[str]]] = {}
    for _, v, _, _, dep, _ in leaves:
        sk = sig_key(v)
        if sk is not None:
            try_insert_antichain(ac_map, sk, dep)

    store = {name: {"strict": {}, "value_only": {}} for name, _ in BINARY}
    stats = {"evaluated_by_size": {}, "kept_by_size": {}}

    def check_targets(size: int, expr: str, vec: tuple[Val, ...], uo: frozenset[str], uc: frozenset[str], dep: frozenset[str]) -> None:
        vp = vec[G2_PROBE]
        if vp is None or abs(vp) >= 1e6:
            return
        cands = bucket_p.get(int(round(vp * 1e3)))
        if not cands:
            return
        for tname in cands:
            if tname in dep:
                continue
            eq = match_target(vec, targets[tname], min_shared=6)
            if eq is not None:
                record_route(store, tname, eq, size, expr, uo, uc, dep)

    for s in (1, 2, 3):
        ev_cnt = 0
        kept = []
        keep_for_next = (s < 3)
        for uname, ufn in UNARY:
            for e1, v1, u1, c1, d1, m1 in levels[s - 1]:
                if s >= 2 and m1 == 0: continue
                if s == 3 and m1 != 3: continue
                ev_cnt += 1
                vec = tuple(ufn(a) for a in v1)
                uo = u1 | {uname}
                dep = d1 | {uname}
                expr = f"{uname}({e1})"
                if m1 == 3:
                    check_targets(s, expr, vec, uo, c1, dep)
                if keep_for_next:
                    sk = sig_key(vec)
                    if sk is not None and try_insert_antichain(ac_map, sk, dep):
                        kept.append((expr, vec, uo, c1, dep, m1))
        for s1 in range(s):
            s2 = s - 1 - s1
            for bname, bfn in BINARY:
                for e1, v1, u1, c1, d1, m1 in levels[s1]:
                    for e2, v2, u2, c2, d2, m2 in levels[s2]:
                        m = m1 | m2
                        if s >= 2 and m == 0: continue
                        if s == 3 and m != 3: continue
                        ev_cnt += 1
                        vec = tuple(bfn(a, b) for a, b in zip(v1, v2))
                        uo = u1 | u2 | {bname}
                        uc = c1 | c2
                        dep = d1 | d2 | {bname}
                        expr = f"{bname}({e1}, {e2})"
                        if m == 3:
                            check_targets(s, expr, vec, uo, uc, dep)
                        if keep_for_next:
                            sk = sig_key(vec)
                            if sk is not None and try_insert_antichain(ac_map, sk, dep):
                                kept.append((expr, vec, uo, uc, dep, m))
        levels[s] = kept
        stats["evaluated_by_size"][s] = ev_cnt
        stats["kept_by_size"][s] = len(kept)

    # Size-4 symmetric family u1(b1(u2(x), u3(y))): 100% exhaustive (64,000 expressions, zero pruning)
    ev4 = 0
    x_vec = tuple(x for x, _ in G2)
    y_vec = tuple(y for _, y in G2)
    u2_x = [(n, tuple(fn(a) for a in x_vec)) for n, fn in UNARY]
    u3_y = [(n, tuple(fn(b) for b in y_vec)) for n, fn in UNARY]
    for bname, bfn in BINARY:
        for n2, vx in u2_x:
            for n3, vy in u3_y:
                bvec = tuple(bfn(a, b) for a, b in zip(vx, vy))
                for n1, u1fn in UNARY:
                    ev4 += 1
                    vec = tuple(u1fn(v) for v in bvec)
                    uo = frozenset({n1, bname, n2, n3})
                    expr = f"{n1}({bname}({n2}(x), {n3}(y)))"
                    check_targets(4, expr, vec, uo, frozenset(), uo)
    stats["evaluated_by_size"]["4_sym_u_b_ux_uy"] = ev4
    stats["elapsed_sec"] = round(time.time() - t0, 2)

    flat = []
    for tname, _ in BINARY:
        recs = list(store[tname]["strict"].values()) + list(store[tname]["value_only"].values())
        recs.sort(key=lambda r: (0 if r["equivalence"] == "strict" else 1, r["size"], len(r["dep_ops"]), r["expr"]))
        flat.extend(recs)
    return {"stats": stats, "routes": flat}

def main() -> None:
    u_res = run_unary_search()
    b_res = run_binary_search()

    all_routes = [{"arity": 1, **r} for r in u_res["routes"]] + [{"arity": 2, **r} for r in b_res["routes"]]
    with (OUT_DIR / "longer_routes.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=["arity", "target", "size", "expr", "used_ops", "used_consts", "dep_ops", "equivalence", "evidence_level"])
        w.writeheader()
        for r in all_routes:
            w.writerow({
                **r,
                "used_ops": ";".join(r["used_ops"]),
                "used_consts": ";".join(r["used_consts"]),
                "dep_ops": ";".join(r["dep_ops"]),
            })

    summary = {"unary_stats": u_res["stats"], "binary_stats": b_res["stats"], "total_routes": len(all_routes)}
    (OUT_DIR / "longer_routes_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print("=== UNARY ANTICHAIN SEARCH (SIZES 1-3, ANTICHAIN PRUNED, ZERO ROUTE CAP) ===")
    print("Stats:", u_res["stats"])
    by_t: dict[str, list[dict]] = {}
    for r in u_res["routes"]:
        by_t.setdefault(r["target"], []).append(r)
    for name, _ in UNARY:
        rs = by_t.get(name, [])
        ns = sum(1 for r in rs if r["equivalence"] == "strict")
        nv = len(rs) - ns
        print(f"  {name:7s} ({len(rs):2d} = {ns:2d}s+{nv:2d}v): " + " | ".join(f"[s={r['size']},{r['equivalence'][0]}] {r['expr']}" for r in rs[:3]))

    print("\n=== BINARY ANTICHAIN SEARCH (SIZES 1-3 + SIZE-4 SYM u(b(u(x),u(y))), ZERO ROUTE CAP) ===")
    print("Stats:", b_res["stats"])
    by_b: dict[str, list[dict]] = {}
    for r in b_res["routes"]:
        by_b.setdefault(r["target"], []).append(r)
    for name, _ in BINARY:
        rs = by_b.get(name, [])
        ns = sum(1 for r in rs if r["equivalence"] == "strict")
        nv = len(rs) - ns
        print(f"  {name:7s} ({len(rs):2d} = {ns:2d}s+{nv:2d}v): " + " | ".join(f"[s={r['size']},{r['equivalence'][0]}] {r['expr']}" for r in rs[:3]))

if __name__ == "__main__":
    main()
