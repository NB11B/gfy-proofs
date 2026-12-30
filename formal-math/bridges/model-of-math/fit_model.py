#!/usr/bin/env python3
"""Score the candidate factor-through law against the labeled links, and fit
small models with leave-one-out cross-validation.

Modeling choices (Grok Bot):
- positive class = Proved bridge or Created bridge; negative = Analogy with proved
  separating fact.
- features are coded by hand from the bridge notes and Lean files, before looking at
  how well they score. They are judgments, not measurements.
- models are deliberately tiny because there are only about 20 data points.
"""
import json, itertools, math, os

D = os.path.dirname(os.path.abspath(__file__))
G = json.load(open(os.path.join(D, "graph.json")))
E = G["edges"]

# Hand coding. ft: the shared relation used by the link is a factor-through /
# determination relation. exact: the link identifies the same function, count or
# optimum on both sides (an equality of invariants). generic: the notes call the
# shared shape generic. dmismatch / rmismatch: the notes record a difference of
# direction or reversibility between the two sides.
F = {
 "E01": dict(ft=1, exact=0, generic=0, dmismatch=0, rmismatch=0),
 "E02": dict(ft=0, exact=1, generic=0, dmismatch=0, rmismatch=0),
 "E03": dict(ft=0, exact=1, generic=0, dmismatch=0, rmismatch=0),
 "E04": dict(ft=0, exact=1, generic=0, dmismatch=0, rmismatch=0),
 "E05": dict(ft=1, exact=0, generic=0, dmismatch=0, rmismatch=0),
 "E06": dict(ft=0, exact=0, generic=1, dmismatch=1, rmismatch=1),
 "E07": dict(ft=1, exact=0, generic=0, dmismatch=0, rmismatch=0),
 "E08": dict(ft=1, exact=0, generic=0, dmismatch=0, rmismatch=0),
 "E09": dict(ft=0, exact=1, generic=0, dmismatch=0, rmismatch=0),
 "E10": dict(ft=1, exact=0, generic=1, dmismatch=1, rmismatch=0),
 "E11": dict(ft=0, exact=1, generic=0, dmismatch=0, rmismatch=0),
 "E12": dict(ft=1, exact=0, generic=0, dmismatch=0, rmismatch=0),
 "E13": dict(ft=0, exact=0, generic=0, dmismatch=1, rmismatch=1),
 "E14": dict(ft=1, exact=0, generic=1, dmismatch=0, rmismatch=1),
 "E15": dict(ft=0, exact=0, generic=0, dmismatch=1, rmismatch=1),
 "E16": dict(ft=1, exact=0, generic=0, dmismatch=1, rmismatch=0),
 "E17": dict(ft=0, exact=1, generic=0, dmismatch=1, rmismatch=0),
 "E18": dict(ft=0, exact=0, generic=1, dmismatch=0, rmismatch=0),
 "E19": dict(ft=0, exact=0, generic=0, dmismatch=1, rmismatch=1),
 "E20": dict(ft=0, exact=0, generic=1, dmismatch=1, rmismatch=0),
 # E21: cost-model separation. The toy uses a factor-through analog internally, but the
 # relation linking the two machines is the cost model, not a shared factor-through structure.
 "E21": dict(ft=0, exact=0, generic=0, dmismatch=0, rmismatch=0),
}
POS = {"Proved bridge", "Created bridge"}
rows = []
for e in E:
    f = dict(F[e["id"]])
    f["mismatch"] = int(f["dmismatch"] or f["rmismatch"])
    f["specific"] = int((f["ft"] or f["exact"]) and not f["generic"])
    rows.append(dict(id=e["id"], label=e["label"], y=int(e["label"] in POS), **f))

out = []
def say(s=""):
    print(s); out.append(s)

def confusion(pred):
    tp = sum(1 for r, p in zip(rows, pred) if r["y"] == 1 and p == 1)
    fn = sum(1 for r, p in zip(rows, pred) if r["y"] == 1 and p == 0)
    fp = sum(1 for r, p in zip(rows, pred) if r["y"] == 0 and p == 1)
    tn = sum(1 for r, p in zip(rows, pred) if r["y"] == 0 and p == 0)
    return tp, fn, fp, tn

def report(name, pred):
    tp, fn, fp, tn = confusion(pred)
    n = len(rows)
    say(f"{name}")
    say(f"  confusion matrix (rows = actual, columns = predicted)")
    say(f"                 pred bridge   pred non-bridge")
    say(f"  bridge            {tp:2d}              {fn:2d}")
    say(f"  non-bridge        {fp:2d}              {tn:2d}")
    say(f"  accuracy {(tp+tn)}/{n} = {(tp+tn)/n:.2f}")
    miss = [r["id"] for r, p in zip(rows, pred) if r["y"] != p]
    say(f"  misses: {', '.join(miss) if miss else 'none'}")
    say()
    return (tp + tn) / n

say("Model of mathematics: scoring the candidate law")
say(f"Data: {len(rows)} labeled links, {sum(r['y'] for r in rows)} bridges (Proved or Created), "
    f"{sum(1 - r['y'] for r in rows)} analogies with a proved separating fact.")
say()
say("Feature table (1 = yes)")
say("id   y  ft exact generic dmism rmism mismatch specific  label")
for r in rows:
    say(f"{r['id']}  {r['y']}   {r['ft']}   {r['exact']}     {r['generic']}      {r['dmismatch']}     {r['rmismatch']}      {r['mismatch']}       {r['specific']}     {r['label']}")
say()

maj = 1 if sum(r["y"] for r in rows) * 2 >= len(rows) else 0
report("Baseline: always predict the majority class", [maj] * len(rows))
report("Law L0 (as proposed): predict a bridge iff the shared relation is factor-through",
       [r["ft"] for r in rows])
report("Law L1 (refined, Grok Bot): predict a bridge iff the shared relation is factor-through "
       "or an exact shared invariant, and the shared shape is not generic",
       [r["specific"] for r in rows])
report("Law L2: predict a bridge iff no direction or reversibility mismatch is recorded",
       [1 - r["mismatch"] for r in rows])
report("Law L3: L1 and no direction or reversibility mismatch",
       [int(r["specific"] and not r["mismatch"]) for r in rows])

# ---- small logistic models, leave-one-out
def fit_logistic(train, feats, lam=1.0, steps=4000, lr=0.1):
    w = [0.0] * (len(feats) + 1)
    n = len(train)
    for _ in range(steps):
        g = [0.0] * len(w)
        for r in train:
            x = [1.0] + [float(r[f]) for f in feats]
            z = sum(a * b for a, b in zip(w, x))
            p = 1 / (1 + math.exp(-z))
            for j in range(len(w)):
                g[j] += (p - r["y"]) * x[j]
        for j in range(len(w)):
            reg = 0.0 if j == 0 else lam * w[j]
            w[j] -= lr * (g[j] + reg) / n
    return w

def predict(w, r, feats):
    x = [1.0] + [float(r[f]) for f in feats]
    z = sum(a * b for a, b in zip(w, x))
    return int(z >= 0), 1 / (1 + math.exp(-z))

def loo_logistic(feats, lam=1.0):
    preds, probs = [], []
    for i in range(len(rows)):
        train = rows[:i] + rows[i+1:]
        w = fit_logistic(train, feats, lam)
        p, pr = predict(w, rows[i], feats)
        preds.append(p); probs.append(pr)
    return preds, probs

say("Logistic regression with L2 penalty (lambda = 1), leave-one-out")
for feats in [["ft"], ["specific"], ["ft", "mismatch"], ["specific", "mismatch"],
              ["ft", "exact", "generic", "mismatch"]]:
    preds, probs = loo_logistic(feats)
    tp, fn, fp, tn = confusion(preds)
    ll = -sum(r["y"] * math.log(max(p, 1e-12)) + (1 - r["y"]) * math.log(max(1 - p, 1e-12))
              for r, p in zip(rows, probs)) / len(rows)
    w = fit_logistic(rows, feats)
    say(f"  features {feats}: LOO accuracy {tp+tn}/{len(rows)}, LOO log loss {ll:.3f}, "
        f"full-data weights [bias, ...] = {[round(v, 2) for v in w]}")
say()

# ---- exhaustive search over one- and two-literal Boolean rules, with LOO
lits = []
for f in ["ft", "exact", "generic", "mismatch", "specific", "dmismatch", "rmismatch"]:
    lits.append((f, True)); lits.append((f, False))
def val(r, lit):
    f, pos = lit
    return bool(r[f]) == pos
rules = [("lit", l) for l in lits]
for a, b in itertools.combinations(lits, 2):
    if a[0] != b[0]:
        rules.append(("and", a, b)); rules.append(("or", a, b))
def rval(r, rule):
    if rule[0] == "lit": return val(r, rule[1])
    if rule[0] == "and": return val(r, rule[1]) and val(r, rule[2])
    return val(r, rule[1]) or val(r, rule[2])
def rname(rule):
    def ln(l): return l[0] if l[1] else "not " + l[0]
    if rule[0] == "lit": return ln(rule[1])
    return f"({ln(rule[1])} {rule[0]} {ln(rule[2])})"

scored = sorted(rules, key=lambda ru: -sum(int(rval(r, ru)) == r["y"] for r in rows))
say(f"Boolean rules searched: {len(rules)} (single literals, AND/OR of two literals on different features)")
say("Best in-sample rules:")
for ru in scored[:5]:
    say(f"  {rname(ru)}: {sum(int(rval(r, ru)) == r['y'] for r in rows)}/{len(rows)}")
# LOO over rule selection: choose the best rule on 19, predict the held-out one
correct = 0
chosen = {}
for i in range(len(rows)):
    train = rows[:i] + rows[i+1:]
    best = max(rules, key=lambda ru: (sum(int(rval(r, ru)) == r["y"] for r in train), -len(ru)))
    chosen[rname(best)] = chosen.get(rname(best), 0) + 1
    correct += int(rval(rows[i], best)) == rows[i]["y"]
say(f"LOO accuracy when the rule itself is selected on the other links: {correct}/{len(rows)}")
say(f"Rules chosen across folds: {chosen}")
say()
say("Caveats: about 20 points, features coded by hand by the same agent that assigned the labels,")
say("so in-sample scores are optimistic. Leave-one-out reduces but does not remove this.")
say("The three routing edges E02-E04 are one construction in three extensions, so they are")
say("not independent.")

with open(os.path.join(D, "fit_model.out"), "w") as fh:
    fh.write("\n".join(out) + "\n")
json.dump(rows, open(os.path.join(D, "features.json"), "w"), indent=2)
