#!/usr/bin/env python3
"""Build a stratified, normalized, GMP-verified corpus of ~100 confirmed fractal equations."""
import json
import os
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import factorial, gcd, lcm

sys.dont_write_bytecode = True
sys.path.insert(0, "/workspace/research/emergence-engine")
sys.path.insert(0, "/workspace/research/close-verification-remaining")

import dd_close as d
from series_ops import make_seeds, make_atomic_ops, op_Fix, fps_add

BASE = "/workspace/research/emergence-engine"
OUT = "/workspace/research/coefficient-patterns"
N_USE = 260
N_WORK = 276

# Patch dd_close to deduplicate scales (as in retry_trivial.py)
_orig_families = d._build_scale_families
def _dedup_families(*args, **kwargs):
    out = []
    seen = set()
    for lbl, sc in _orig_families(*args, **kwargs):
        sc = sorted(set(sc), reverse=True)
        k = tuple(sc)
        if k not in seen and len(sc) >= 2:
            seen.add(k)
            out.append((lbl, sc))
    return out
d._build_scale_families = _dedup_families

_CAPTURED = None
_orig_exact = d._exact_verify_grouped
def _capture_exact(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N, vec):
    global _CAPTURED
    terms = []
    idx = 0
    for i in range(r + 1):
        for sc in scales:
            for rt in exp_rates_lhs:
                for k in range(dx + 1):
                    terms.append(dict(side="lhs", deriv=i, scale=str(sc), exp_rate=str(rt), x_power=k, coeff=str(vec[idx])))
                    idx += 1
    if not homog:
        for rt in exp_rates_rhs:
            for k in range(dx + 1):
                terms.append(dict(side="rhs", exp_rate=str(rt), x_power=k, coeff=str(vec[idx])))
                idx += 1
    assert idx == len(vec)
    used = {Fraction(t["scale"]) for t in terms if t["side"] == "lhs" and Fraction(t["coeff"]) != 0}
    if len(used) < 2:
        return False
    ok = _orig_exact(c_raw, scales, exp_rates_lhs, exp_rates_rhs, r, dx, homog, N, vec)
    if ok:
        _CAPTURED = dict(r=r, dx=dx, homog=homog, scales=[str(s) for s in scales],
                         exp_rates_lhs=[str(rt) for rt in exp_rates_lhs],
                         exp_rates_rhs=[str(rt) for rt in exp_rates_rhs],
                         cols=len(terms), terms=terms)
    return ok
d._exact_verify_grouped = _capture_exact


def normalize_eq(e):
    """Normalize equation to primitive integer vector with positive leading nonzero LHS term."""
    nz = [t for t in e["terms"] if Fraction(t["coeff"]) != 0]
    if not nz:
        return None
    den = 1
    for t in nz:
        den = lcm(den, Fraction(t["coeff"]).denominator)
    ints = [int(Fraction(t["coeff"]) * den) for t in nz]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    # Canonical leading LHS term: max deriv, then max scale, then max exp_rate, then max x_power
    lhs_nz = [t for t in nz if t["side"] == "lhs"]
    if not lhs_nz:
        return None
    lead = max(lhs_nz, key=lambda t: (t["deriv"], Fraction(t["scale"]), Fraction(t["exp_rate"]), t["x_power"]))
    sign = -1 if Fraction(lead["coeff"]) < 0 else 1
    scale = Fraction(den * sign, g)
    new_terms = []
    for t in e["terms"]:
        c = Fraction(t["coeff"]) * scale
        assert c.denominator == 1
        nt = dict(t)
        nt["coeff"] = str(c.numerator)
        new_terms.append(nt)
    out = dict(e)
    out["terms"] = new_terms
    out["nonzero_terms"] = [t for t in new_terms if t["coeff"] != "0"]
    out["n_nonzero_lhs"] = sum(1 for t in out["nonzero_terms"] if t["side"] == "lhs")
    out["n_nonzero_rhs"] = sum(1 for t in out["nonzero_terms"] if t["side"] == "rhs")
    return out


_W_RECORDS = None
def _init_w(seeds):
    d._init_worker(N_WORK, N_USE, seeds)

def _extract_one(rec):
    global _CAPTURED
    _CAPTURED = None
    t0 = time.monotonic()
    try:
        res = d.verify_case_close(rec)
    except Exception as ex:
        return (rec["word"], None, f"err:{ex}", time.monotonic() - t0)
    if res.get("status") == "confirmed" and _CAPTURED is not None:
        eq = dict(
            word=rec["word"],
            group="sampled",
            seed=rec["seed"],
            depth=rec.get("depth"),
            pred_class=res.get("pred_class"),
            op_sig=res.get("op_sig"),
            prep=res.get("prep", []),
            **_CAPTURED,
        )
        return (rec["word"], eq, "ok", time.monotonic() - t0)
    return (rec["word"], None, res.get("status", "fail"), time.monotonic() - t0)


def gmp_verify_all(eqs, seeds):
    """Run GMP exact verification on N=260 for all equations in eqs."""
    import integercheck as ic
    d._init_worker(N_WORK, N_USE, seeds)
    items = []
    for e in eqs:
        fps = d.eval_word(e["word"])
        D, H, prep, scales, nz = ic.build_h(e, fps)
        fac = factorial(N_USE - 1)
        den = 1
        for rt in H:
            den = lcm(den, rt.denominator)
        qden = den ** (N_USE - 1)
        groups = []
        for rt, h in H.items():
            content = 0
            for x in h:
                if x:
                    content = gcd(content, x)
                    if content == 1:
                        break
            if content > 1:
                hh = [x // content for x in h]
            else:
                hh = h
                content = 1
            if rt == 0:
                ex = [fac * qden * content] + [0] * (N_USE - 1)
            else:
                ex = []
                p, q = rt.numerator, rt.denominator
                rd = den // q
                fn = 1
                for n in range(N_USE):
                    if n:
                        fn *= n
                    ex.append((fac // fn) * (p ** n) * (q ** (N_USE - 1 - n)) * (rd ** (N_USE - 1)) * content)
            groups.append((hh, ex))
        held = N_USE - (e["cols"] + 4)
        meta = dict(
            word=e["word"],
            group=e.get("group", "unknown"),
            N=N_USE,
            held_out=held,
            scales=sorted(map(str, scales)),
            prep_ok=(prep == e["prep"]),
            nontrivial=bool(nz and len(scales) >= 2 and e["cols"] == len(e["terms"])),
        )
        items.append((groups, meta))

    hex_path = f"{OUT}/corpus_verify.hex"
    with open(hex_path, "w") as f:
        f.write(str(len(items)) + "\n")
        for groups, _ in items:
            f.write(str(len(groups)) + "\n")
            for h, ex in groups:
                for arr in (h, ex):
                    f.write("\n".join(format(x, "x") for x in arr) + "\n")

    results = []
    with open(hex_path) as f:
        p = subprocess.Popen(
            ["/workspace/research/close-verification-remaining/gmpconv"],
            stdin=f, stdout=subprocess.PIPE, text=True
        )
        for line in p.stdout:
            cs, bad, width = map(int, line.split())
            m = items[cs][1]
            m["first_nonzero"] = None if bad < 0 else bad
            m["ok"] = (bad < 0 and m["held_out"] >= 20 and m["prep_ok"] and m["nontrivial"])
            results.append(m)
        if p.wait() != 0:
            raise RuntimeError("gmpconv failed")
    os.remove(hex_path)
    return results


def main():
    t0 = time.monotonic()
    # Load bridges records
    bridges = {}
    for line in open(f"{BASE}/bridges_results.jsonl"):
        r = json.loads(line)
        if r.get("bridge_type") == "open" and r.get("gap") == "G1_fractal":
            bridges[r["word"]] = r

    confirmed = json.load(open(f"{OUT}/confirmed_814.json"))
    conf_by_word = {c["word"]: c for c in confirmed}

    # 1. Load existing 25 saved nontrivial equations
    saved = []
    for line in open(f"{BASE}/dd_close_equations.jsonl"):
        if not line.strip():
            continue
        e = json.loads(line)
        if e["word"] == "Fix(takagi_ogf; J∘S_2)":
            continue
        e["group"] = "saved_close"
        if e["word"] in conf_by_word:
            e["depth"] = conf_by_word[e["word"]]["depth"]
            e["pred_class"] = conf_by_word[e["word"]]["pred_class"]
            e["op_sig"] = conf_by_word[e["word"]]["op_sig"]
        saved.append(e)
    for line in open("/workspace/research/close-verification-remaining/trivial_retry_equations.jsonl"):
        if not line.strip():
            continue
        e = json.loads(line)
        e["group"] = "saved_retry"
        if e["word"] in conf_by_word:
            e["depth"] = conf_by_word[e["word"]]["depth"]
            e["pred_class"] = conf_by_word[e["word"]]["pred_class"]
            e["op_sig"] = conf_by_word[e["word"]]["op_sig"]
        saved.append(e)

    saved_words = {e["word"] for e in saved}
    print(f"Loaded {len(saved)} saved nontrivial equations.", flush=True)

    # 2. Select stratified sample of 75 additional confirmed words
    # Include all 10 depth-1 words, then stratify by (pred_class, seed, depth) and diverse op_sig
    pool = [c for c in confirmed if c["word"] not in saved_words]
    selected = []
    selected_set = set()

    def add_word(c):
        if c["word"] not in selected_set:
            selected_set.add(c["word"])
            selected.append(c)

    # All depth-1 words (essential base cases!)
    for c in sorted(pool, key=lambda x: x["word"]):
        if c["depth"] == 1:
            add_word(c)

    # Stratify remaining up to 75 total new words
    buckets = defaultdict(list)
    for c in pool:
        if c["word"] in selected_set:
            continue
        # Prefer moderate predicted shape so extraction is fast
        ps = c.get("pred_shape") or [0, 1, 0, 1]
        score = ps[0] + 2 * (ps[1] if isinstance(ps[1], int) else 3) + ps[2]
        buckets[(c["pred_class"], c["seed"], min(c["depth"], 4))].append((score, c))

    for k in buckets:
        buckets[k].sort(key=lambda x: (x[0], x[1]["word"]))

    # Round-robin across buckets, prioritizing distinct op_sigs
    seen_opsig = Counter()
    keys = sorted(buckets.keys())
    target_new = 75
    while len(selected) < target_new:
        progressed = False
        for k in keys:
            if len(selected) >= target_new:
                break
            arr = buckets[k]
            if not arr:
                continue
            # Pick lowest (seen_opsig, score)
            best_i = min(range(min(len(arr), 8)), key=lambda i: (seen_opsig[arr[i][1]["op_sig"]], arr[i][0]))
            _, c = arr.pop(best_i)
            add_word(c)
            seen_opsig[c["op_sig"]] += 1
            progressed = True
        if not progressed:
            break

    print(f"Selected {len(selected)} additional confirmed words for extraction.", flush=True)
    print("By pred_class:", Counter(c["pred_class"] for c in selected), flush=True)
    print("By seed:", Counter(c["seed"] for c in selected), flush=True)
    print("By depth:", Counter(c["depth"] for c in selected), flush=True)

    # 3. Extract equations in parallel across 8 workers
    seeds = make_seeds(N_WORK)
    recs = [bridges[c["word"]] for c in selected]
    extracted = []
    failed = []
    with ProcessPoolExecutor(max_workers=8, initializer=_init_w, initargs=(seeds,)) as ex:
        futs = {ex.submit(_extract_one, r): r["word"] for r in recs}
        for i, fut in enumerate(as_completed(futs), 1):
            w, eq, st, dt = fut.result()
            if eq is not None:
                extracted.append(eq)
            else:
                failed.append((w, st))
            if i % 15 == 0 or i == len(recs):
                print(f"  Extracted {i}/{len(recs)}: ok={len(extracted)}, fail={len(failed)}, elapsed={time.monotonic()-t0:.1f}s", flush=True)

    if failed:
        print("Extraction failures:", failed[:10], flush=True)

    # 4. Normalize all equations
    all_eqs = []
    for e in saved + extracted:
        ne = normalize_eq(e)
        if ne is not None:
            all_eqs.append(ne)
    print(f"Normalized {len(all_eqs)} equations. Running GMP verification on N={N_USE}...", flush=True)

    # 5. GMP verify all (parallel export)
    t1 = time.monotonic()
    gmp_res = gmp_verify_all(all_eqs, seeds)
    passed = []
    gmp_failed = []
    for e, m in zip(all_eqs, gmp_res):
        if m["ok"]:
            e["gmp_verified"] = True
            e["held_out"] = m["held_out"]
            passed.append(e)
        else:
            gmp_failed.append(m)

    print(f"GMP verification done in {time.monotonic()-t1:.1f}s: passed={len(passed)}/{len(all_eqs)}, failed={len(gmp_failed)}", flush=True)
    if gmp_failed:
        print("GMP failures:", gmp_failed[:5], flush=True)

    # Save corpus and GMP results
    with open(f"{OUT}/corpus.jsonl", "w") as f:
        for e in passed:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    with open(f"{OUT}/corpus_gmp_results.jsonl", "w") as f:
        for m in gmp_res:
            f.write(json.dumps(m, ensure_ascii=False) + "\n")

    print(f"Saved {len(passed)} verified equations to {OUT}/corpus.jsonl (total time {time.monotonic()-t0:.1f}s).", flush=True)
    print("Corpus breakdown by pred_class:", Counter(e.get("pred_class") for e in passed))
    print("Corpus breakdown by seed:", Counter(e.get("seed") for e in passed))
    print("Corpus breakdown by depth:", Counter(e.get("depth") for e in passed))


if __name__ == "__main__":
    main()
