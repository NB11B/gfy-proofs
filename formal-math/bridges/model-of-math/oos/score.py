#!/usr/bin/env python3
"""Score sealed out-of-sample predictions. Grok Bot."""
import json, random, os
D = os.path.dirname(os.path.abspath(__file__))
P = {l["id"]: l for l in json.load(open(os.path.join(D, "predictions.json")))["links"]}
T = {l["id"]: l for l in json.load(open(os.path.join(D, "truth.json")))["links"]}
ids = list(P)
assert set(ids) == set(T)
rows = [dict(id=i, y=T[i]["y"], L1=P[i]["pred_L1"], L0=P[i]["pred_L0"], base=P[i]["pred_baseline"], amb=T[i]["ambiguous"], f=P[i]["features"]) for i in ids]
out = []
def say(s=""):
    print(s); out.append(s)

def cm(rows, k):
    tp = sum(r["y"] == 1 and r[k] == 1 for r in rows); fn = sum(r["y"] == 1 and r[k] == 0 for r in rows)
    fp = sum(r["y"] == 0 and r[k] == 1 for r in rows); tn = sum(r["y"] == 0 and r[k] == 0 for r in rows)
    return tp, fn, fp, tn

def boot(rows, k, B=20000, seed=20261229):
    rng = random.Random(seed); n = len(rows); accs = []
    for _ in range(B):
        s = [rows[rng.randrange(n)] for _ in range(n)]
        accs.append(sum(r["y"] == r[k] for r in s) / n)
    accs.sort()
    return accs[int(0.025 * B)], accs[int(0.975 * B) - 1]

def bootdiff(rows, k1, k2, B=20000, seed=7):
    rng = random.Random(seed); n = len(rows); ds = []
    for _ in range(B):
        s = [rows[rng.randrange(n)] for _ in range(n)]
        ds.append((sum(r["y"] == r[k1] for r in s) - sum(r["y"] == r[k2] for r in s)) / n)
    ds.sort()
    return ds[int(0.025 * B)], ds[int(0.975 * B) - 1]

names = {"L1": "Refined law L1: bridge iff (a or b) and not c", "L0": "Original law L0: bridge iff a", "base": "Baseline: always bridge"}
def score(rows, title):
    say(title)
    say(f"  n = {len(rows)}, bridges = {sum(r['y'] for r in rows)}, analogies = {sum(1 - r['y'] for r in rows)}")
    res = {}
    for k in ["L1", "L0", "base"]:
        tp, fn, fp, tn = cm(rows, k)
        acc = (tp + tn) / len(rows)
        lo, hi = boot(rows, k)
        # balanced accuracy
        sens = tp / (tp + fn) if tp + fn else float("nan")
        spec = tn / (tn + fp) if tn + fp else float("nan")
        miss = [r["id"] for r in rows if r["y"] != r[k]]
        say(f"  {names[k]}")
        say(f"    confusion (rows actual, cols predicted): bridge -> [{tp} bridge, {fn} analogy]; analogy -> [{fp} bridge, {tn} analogy]")
        say(f"    accuracy {tp+tn}/{len(rows)} = {acc:.3f}, bootstrap 95% CI [{lo:.3f}, {hi:.3f}]; sensitivity {sens:.2f}, specificity {spec:.2f}, balanced acc {(sens+spec)/2:.2f}")
        say(f"    misses: {', '.join(miss) if miss else 'none'}")
        res[k] = acc
    for a, b in [("L1", "base"), ("L1", "L0"), ("L0", "base")]:
        lo, hi = bootdiff(rows, a, b)
        say(f"  difference {a} - {b}: {res[a]-res[b]:+.3f}, paired bootstrap 95% CI [{lo:+.3f}, {hi:+.3f}]")
    say()
    return res

say("Out-of-sample test of the refined bridge law")
say("predictions.json sha256 605f468a7dcb756f75e352e563c091b4bbf9ec328014cdca5bab1529f222a5b9 (sealed before truth.json)")
say()
say("Feature table (a = factor-through, b = exact shared invariant, c = generic)")
say("id   a b c  L1 L0  truth      ambiguous")
for r in rows:
    f = r["f"]
    say(f"{r['id']}  {f['a_factor_through']} {f['b_exact_invariant']} {f['c_generic']}   {r['L1']}  {r['L0']}   {'bridge ' if r['y'] else 'analogy'}    {'yes' if r['amb'] else ''}")
say()
score(rows, "All links")
score([r for r in rows if not r["amb"]], "Excluding links flagged ambiguous")
score([r for r in rows if r["id"] != "O45"], "Excluding O45 (overlaps training link E07)")
# always-analogy baseline
n = len(rows); an = sum(1 - r["y"] for r in rows)
say(f"For reference, always predicting analogy would score {an}/{n} = {an/n:.3f}.")
open(os.path.join(D, "score.out"), "w").write("\n".join(out) + "\n")
