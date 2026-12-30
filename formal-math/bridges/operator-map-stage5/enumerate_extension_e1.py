#!/usr/bin/env python3
"""
Stage 5 — Extension E1 (STRICTLY SEPARATE from primary results):
Mechanically adds already-derived {sqrt, exp} to the Family A unary pool
and enumerates a' = f(a, x) up to size <= 4 by default over leaves {a, x, 1, 2}.
"""
import csv, json, math, time
from collections import Counter
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
UNARY = ["inv", "half", "minus", "sqr", "sqrt", "exp"]
BIN_COMM = ["add", "mul", "avg"]
BIN_NONCOMM = ["sub", "div"]
BINARY = BIN_COMM + BIN_NONCOMM

def ev_u(op, v):
    if v is None or not math.isfinite(v): return None
    try:
        if op == "inv": return None if v == 0.0 else 1.0 / v
        if op == "half": return 0.5 * v
        if op == "minus": return -v
        if op == "sqr": return v * v if abs(v) < 1e150 else None
        if op == "sqrt": return math.sqrt(v) if v >= 0.0 else None
        if op == "exp": return math.exp(v) if v < 300.0 else None
    except OverflowError:
        return None
    return None

def ev_b(op, a, b):
    if a is None or b is None or not (math.isfinite(a) and math.isfinite(b)): return None
    try:
        if op == "add": r = a + b
        elif op == "mul": r = a * b
        elif op == "avg": r = 0.5 * (a + b)
        elif op == "sub": r = a - b
        elif op == "div": return None if b == 0.0 else (a / b if math.isfinite(a / b) else None)
        return r if math.isfinite(r) and abs(r) < 1e150 else None
    except OverflowError:
        return None

def ast_str(n):
    if n[0] == "leaf": return n[1]
    if n[0] == "u": return f"{n[1]}({ast_str(n[2])})"
    return f"{n[1]}({ast_str(n[2])}, {ast_str(n[3])})"

def eval_ast(n, env):
    if n[0] == "leaf": return env[n[1]]
    if n[0] == "u": return ev_u(n[1], eval_ast(n[2], env))
    return ev_b(n[1], eval_ast(n[2], env), eval_ast(n[3], env))

def fp_key(vals):
    out = []
    for v in vals:
        if v is None or not math.isfinite(v): out.append(None)
        elif abs(v) > 1e12: out.append(("big", round(math.copysign(1, v)), round(math.log10(abs(v)), 3)))
        else: out.append(round(v, 7))
    return tuple(out)

def cat_u(name, x):
    if name == "inv": return None if x == 0 else 1.0 / x
    if name == "half": return 0.5 * x
    if name == "minus": return -x
    if name == "sqr": return x * x
    if name == "exp": return math.exp(x)
    if name == "ln": return math.log(x) if x > 0 else None
    if name == "sqrt": return math.sqrt(x) if x >= 0 else None
    if name == "sigma": return 1.0 / (1.0 + math.exp(-x))
    if name == "sin": return math.sin(x)
    if name == "cos": return math.cos(x)
    if name == "tan": return None if abs(math.cos(x)) < 1e-12 else math.tan(x)
    if name == "arcsin": return math.asin(x) if -1 <= x <= 1 else None
    if name == "arccos": return math.acos(x) if -1 <= x <= 1 else None
    if name == "arctan": return math.atan(x)
    if name == "sinh": return math.sinh(x)
    if name == "cosh": return math.cosh(x)
    if name == "tanh": return math.tanh(x)
    if name == "arsinh": return math.asinh(x)
    if name == "arcosh": return math.acosh(x) if x >= 1 else None
    if name == "artanh": return math.atanh(x) if -1 < x < 1 else None

ALL_U = ["inv","half","minus","sqr","exp","ln","sqrt","sigma","sin","cos","tan","arcsin","arccos","arctan","sinh","cosh","tanh","arsinh","arcosh","artanh"]

def approx_eq(a, b, tol=1e-6):
    return abs(a - b) <= tol * max(1.0, abs(b))

def run_1var(node, x, a0, steps=100):
    env = {"a": a0, "x": x, "1": 1.0, "2": 2.0}
    seq = [a0]
    for s in range(1, steps + 1):
        nf = eval_ast(node, env)
        if nf is None or abs(nf) > 1e50: return None
        seq.append(nf)
        env["a"] = nf
        if s >= 15 and abs(seq[-1] - seq[-2]) < 1e-13 and abs(seq[-2] - seq[-3]) < 1e-13:
            break
    last = seq[-1]
    if abs(last) > 1e10: return None
    tail = [abs(seq[k] - seq[k-1]) for k in range(len(seq)-5, len(seq))]
    if max(tail) < 1e-8 or (tail[-1] < 0.98 * tail[0] and max(tail) < 1e-2):
        return last
    return None

X_GRID = [-1.0, -0.5, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
A0_GRID = [0.25, 0.5, 1.0]

def classify(batch):
    matches = []
    for nd, sz, ops in batch:
        xlim, counts = {}, {}
        for xv in X_GRID:
            vals = []
            for a0 in A0_GRID:
                r = run_1var(nd, xv, a0, 100)
                if r is not None:
                    vals.append(r)
            if vals:
                xlim[xv] = vals[0]
                counts[xv] = vals
        if len(xlim) < 3:
            continue
        for opname in ALL_U:
            if opname in ops:
                continue
            ok_xs, outside = [], []
            bad = False
            all_starts = True
            for xv, lv in xlim.items():
                cv = cat_u(opname, xv)
                if cv is None:
                    outside.append(xv)
                elif approx_eq(lv, cv):
                    ok_xs.append(xv)
                    if len(counts[xv]) != len(A0_GRID) or not all(approx_eq(v, cv) for v in counts[xv]):
                        all_starts = False
                else:
                    bad = True
                    break
            if not bad and len(ok_xs) >= 3:
                dom_xs = [xv for xv in X_GRID if cat_u(opname, xv) is not None]
                matches.append({
                    "size": sz, "target": opname, "expr": ast_str(nd),
                    "used_ops": ";".join(sorted(ops)),
                    "matched_x_count": len(ok_xs), "domain_x_count": len(dom_xs),
                    "domain_status": "strict_on_grid" if len(ok_xs) == len(dom_xs) and all_starts and not outside else "domain_restricted",
                })
    return matches

def main():
    import argparse
    from multiprocessing import get_context
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=4)
    args = ap.parse_args()
    t0 = time.time()
    grid = [
        {"a": 2.0, "x": 3.0, "1": 1.0, "2": 2.0},
        {"a": 3.0, "x": 2.0, "1": 1.0, "2": 2.0},
        {"a": 0.5, "x": 1.5, "1": 1.0, "2": 2.0},
        {"a": -0.5, "x": 2.0, "1": 1.0, "2": 2.0},
        {"a": 1.2, "x": 0.7, "1": 1.0, "2": 2.0},
        {"a": 0.3, "x": 0.0, "1": 1.0, "2": 2.0},
    ]
    seen = set()
    levels = {0: []}
    for name in ["a", "x", "1", "2"]:
        vals = [p[name] for p in grid]
        seen.add(fp_key(vals))
        uv = frozenset([name]) if name in ("a", "x") else frozenset()
        levels[0].append((("leaf", name), 0, frozenset(), uv, vals))

    stats, matches = [], []
    with get_context("fork").Pool(4) as workers:
        for s in range(1, args.max_n + 1):
            ts = time.time()
            lvl, raw = [], 0
            def add(nd, ops, uv, nv):
                if all(v is None for v in nv):
                    return
                fk = fp_key(nv)
                if fk not in seen:
                    seen.add(fk)
                    lvl.append((nd, s, ops, uv, nv))
            for nd, _, ops, uv, vals in levels[s - 1]:
                for u in UNARY:
                    raw += 1
                    add(("u", u, nd), ops | {u}, uv, [ev_u(u, v) for v in vals])
            for i in range(s):
                j = s - 1 - i
                for idx1, (n1, _, o1, u1, v1) in enumerate(levels[i]):
                    for idx2, (n2, _, o2, u2, v2) in enumerate(levels[j]):
                        for b in BINARY:
                            if b in BIN_COMM and (i > j or (i == j and idx1 > idx2)):
                                continue
                            raw += 1
                            add(("b", b, n1, n2), o1 | o2 | {b}, u1 | u2,
                                [ev_b(b, a, c) for a, c in zip(v1, v2)])
            levels[s] = lvl
            cands = [(nd, sz, ops) for nd, sz, ops, uv, _ in lvl
                     if "a" in uv and "x" in uv and (ops & {"sqrt", "exp"})]
            print(f"E1 size={s}: raw={raw}, distinct={len(lvl)}, candidates={len(cands)}, generated in {time.time()-ts:.2f}s", flush=True)
            found = []
            batches = [cands[i:i+200] for i in range(0, len(cands), 200)]
            for result in workers.imap(classify, batches, chunksize=1):
                found.extend(result)
            matches.extend(found)
            stats.append({"n": s, "raw": raw, "distinct": len(lvl), "candidates": len(cands),
                          "matches": len(found), "elapsed_s": round(time.time()-ts, 3)})
            print(stats[-1], flush=True)
            levels[s] = lvl
    with (OUT_DIR / "stage5_extension_e1_matches.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["size","target","expr","used_ops","matched_x_count","domain_x_count","domain_status"])
        w.writeheader()
        w.writerows(matches)
    (OUT_DIR / "stage5_extension_e1_stats.json").write_text(json.dumps({"max_n": args.max_n, "levels": stats}, indent=2))
    print(f"E1 done in {time.time()-t0:.2f}s; matches={len(matches)}; by_target={dict(Counter(m['target'] for m in matches))}")

if __name__ == "__main__":
    main()
