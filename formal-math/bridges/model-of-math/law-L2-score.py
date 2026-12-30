#!/usr/bin/env python3
"""Rescore law L2. Grok Bot. All three datasets were seen while designing L2."""
import json, os
D = os.path.dirname(os.path.abspath(__file__))
def load(*p): return json.load(open(os.path.join(D, *p)))
B = os.path.join(D, "blind-coding")
if not os.path.isdir(B): B = os.path.join(D, "..", "..", "blind-coding")
F = load("law-L2-features.json")
orig = {r["id"]: r for r in load("features.json")}
blind = {r["id"]: r for r in json.load(open(os.path.join(B, "coding.json")))["edges"]}
P = {r["id"]: r for r in load("oos", "predictions.json")["links"]}
T = {r["id"]: r for r in load("oos", "truth.json")["links"]}
out = []
def say(s=""): print(s); out.append(s)
def L2(ft, f, gate=True, method=True, exact=None):
    e = f["exact2"] if exact is None else exact
    core = ((ft or e) and not f["generic2"]) or (method and f["method"])
    return int(bool(core) and (not gate or f["status"] != "conjectured"))
def score(name, rows, k):
    n = len(rows); c = sum(r[k] == r["y"] for r in rows)
    tp = sum(r["y"] and r[k] for r in rows); tn = sum((not r["y"]) and not r[k] for r in rows)
    pos = sum(r["y"] for r in rows); neg = n - pos
    miss = [r["id"] for r in rows if r[k] != r["y"]]
    say(f"  {name:44s} {c}/{n}  bridges {tp}/{pos}  analogies {tn}/{neg}  bal.acc {(tp/pos+tn/neg)/2:.2f}  misses: {', '.join(miss) or '-'}")
def run(title, rows):
    say(title)
    say("  id   y ft | old exact generic -> exact2 generic2 method status")
    for r in rows:
        f = r["f"]
        say(f"  {r['id']}  {r['y']}  {r['ft']} |     {r['oe']}     {r['og']}     ->   {f['exact2']}      {f['generic2']}      {f['method']}    {f['status']}{'  *' if f['judgment_call'] else ''}")
    for r in rows:
        f, ft = r["f"], r["ft"]
        r.update(base=1, L0=ft, L1=int((ft or r["oe"]) and not r["og"]), L2=L2(ft, f),
                 nogate=L2(ft, f, gate=False), nometh=L2(ft, f, method=False),
                 filt=L2(ft, f, exact=int(r["oe"] and f["exact2"])),
                 oldg=L2(ft, dict(f, generic2=r["og"])))
    score("baseline always bridge", rows, "base")
    score("L0", rows, "L0"); score("L1", rows, "L1"); score("L2", rows, "L2")
    score("L2 without status gate", rows, "nogate")
    score("L2 without method", rows, "nometh")
    score("L2 with exact2 only where coder had exact", rows, "filt")
    score("L2 with the coder's old generic", rows, "oldg")
    say(); return rows
say("Law L2 rescoring. Every dataset here was seen when L2 was designed, including the 45 'OOS' links.")
say("ft kept from each coder; exact2, generic2, method, status recoded by Grok Bot. * = judgment call.")
say()
r1 = run("In-sample, original features", [dict(id=f["id"], f=f, y=orig[f["id"]]["y"], ft=orig[f["id"]]["ft"], oe=orig[f["id"]]["exact"], og=orig[f["id"]]["generic"]) for f in F["in_sample"]])
r2 = run("In-sample, blind coder's features", [dict(id=f["id"], f=f, y=int("bridge" in blind[f["id"]]["category"]), ft=int(blind[f["id"]]["features"]["a"]), oe=int(blind[f["id"]]["features"]["b"]), og=int(blind[f["id"]]["features"]["c"])) for f in F["in_sample"]])
for nm, rr in (("original", r1), ("blind", r2)):
    alt = [dict(r, a=0 if r["id"] == "E12" else r["L2"]) for r in rr]
    score(f"sensitivity ({nm}): E12 vs multiplicity one", alt, "a")
    alt = [dict(r, a=0 if r["id"] == "E01" else r["L2"]) for r in rr]
    score(f"sensitivity ({nm}): E01 main statement", alt, "a")
say()
r3 = run("Former out-of-sample links (in-sample for L2)", [dict(id=f["id"], f=f, y=T[f["id"]]["y"], ft=P[f["id"]]["features"]["a_factor_through"], oe=P[f["id"]]["features"]["b_exact_invariant"], og=P[f["id"]]["features"]["c_generic"]) for f in F["oos"]])
open(os.path.join(D, "law-L2-score.out"), "w").write("\n".join(out) + "\n")
