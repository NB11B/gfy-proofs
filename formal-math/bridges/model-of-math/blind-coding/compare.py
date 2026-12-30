#!/usr/bin/env python3
import json, hashlib
B = "/workspace/research/blind-coding/"
sha = lambda p: hashlib.sha256(open(p,'rb').read()).hexdigest()
sealed = dict(l.split()[::-1] for l in open(B+"SEALED.txt") if l[0] in "0123456789abcdef" and len(l.split())==2)
assert sha(B+"coding.json") == sealed["coding.json"], "coding.json changed after sealing"
assert sha(B+"rubric.md") == sealed["rubric.json".replace("json","md")]
mine = {e["id"]: e for e in json.load(open(B+"coding.json"))["edges"]}
g = {e["id"]: e for e in json.load(open("/workspace/research/bridges/model-of-math/graph.json"))["edges"]}
fj = json.load(open("/workspace/research/bridges/model-of-math/features.json"))
orig = {f["id"]: f for f in fj}
ids = sorted(mine)
BR = {"Proved bridge", "Created bridge"}
AN = "Analogy with proved separating fact"
def kappa(a, b):
    n = len(a); po = sum(x==y for x,y in zip(a,b))/n
    cats = set(a)|set(b)
    pe = sum((a.count(c)/n)*(b.count(c)/n) for c in cats)
    return po, (po-pe)/(1-pe) if pe != 1 else float('nan')
ml = [mine[i]["category"] for i in ids]; ol = [orig[i]["label"] for i in ids]
assert ol == [g[i]["label"] for i in ids]
full_po, full_k = kappa(ml, ol)
binf = lambda l: "bridge" if l in BR else ("analogy" if l==AN else l)
mb = [binf(x) for x in ml]; ob = [binf(x) for x in ol]
bin_po, bin_k = kappa(mb, ob)
fmap = {"a":"ft","b":"exact","c":"generic","d":"dmismatch","e":"rmismatch"}
names = {"a":"factor-through","b":"exact shared invariant","c":"generic shared shape","d":"direction mismatch","e":"reversibility mismatch"}
out = []
out.append("# Blind coding vs original labels\n")
out.append(f"coding.json sha256 {sha(B+'coding.json')} (matches SEALED.txt). rubric.md sha256 {sha(B+'rubric.md')} (matches SEALED.txt).\n")
out.append("Original labels from graph.json; original features from features.json (ft, exact, generic, dmismatch, rmismatch), mapped to rubric features a-e.\n")
agree = sum(x==y for x,y in zip(ml,ol))
out.append("## Agreement\n")
out.append(f"- Full category: {agree}/21 = {100*agree/21:.1f}% agreement; Cohen's kappa = {full_k:.3f}")
bagree = sum(x==y for x,y in zip(mb,ob))
out.append(f"- Bridge (Proved+Created) vs Analogy: {bagree}/21 = {100*bagree/21:.1f}%; Cohen's kappa = {bin_k:.3f}")
out.append(f"- Original category counts: " + ", ".join(f"{c}: {ol.count(c)}" for c in sorted(set(ol))))
out.append(f"- Blind category counts: " + ", ".join(f"{c}: {ml.count(c)}" for c in sorted(set(ml))))
out.append("\n## Per-feature agreement\n")
out.append("| feature | agreement | kappa | blind true | original true | disagree on |\n|---|---|---|---|---|---|")
for k, o in fmap.items():
    m = [bool(mine[i]["features"][k]) for i in ids]; oo = [bool(orig[i][o]) for i in ids]
    po, kp = kappa(m, oo)
    dis = [i for i,x,y in zip(ids,m,oo) if x!=y]
    out.append(f"| ({k}) {names[k]} | {sum(x==y for x,y in zip(m,oo))}/21 = {100*po:.1f}% | {kp:.3f} | {sum(m)} | {sum(oo)} | {', '.join(dis) or '-'} |")
out.append("\n## Per-edge table\n")
out.append("| id | blind | original | blind a b c d e | original ft exact generic dmismatch rmismatch | contaminated |\n|---|---|---|---|---|---|")
for i in ids:
    bf = mine[i]["features"]; of = orig[i]
    out.append(f"| {i} | {mine[i]['category']} | {orig[i]['label']} | {' '.join(str(int(bf[k])) for k in 'abcde')} | {' '.join(str(int(bool(of[fmap[k]]))) for k in 'abcde')} | {mine[i]['contaminated']} |")
out.append("\n## Category disagreements\n")
for i in ids:
    if mine[i]["category"] != orig[i]["label"]:
        out.append(f"- **{i}** ({', '.join(mine[i]['endpoints'])}; {', '.join(mine[i]['sources'])}): blind = {mine[i]['category']}; original = {orig[i]['label']}.")
        out.append(f"  - Blind justification: {mine[i]['justification']}")
        out.append(f"  - Original relation field: {g[i]['relation']} (relation_class: {g[i]['relation_class']}; directionality: {g[i]['directionality']}; reversibility: {g[i]['reversibility']})")
out.append("\n## Feature disagreements\n")
for i in ids:
    d = [k for k in "abcde" if bool(mine[i]["features"][k]) != bool(orig[i][fmap[k]])]
    if d:
        out.append(f"- {i}: " + "; ".join(f"({k}) {names[k]}: blind {bool(mine[i]['features'][k])}, original {bool(orig[i][fmap[k]])}" for k in d))
# refined law
def pred(i, src):
    if src=="blind":
        f = mine[i]["features"]; return (f["a"] or f["b"]) and not f["c"]
    o = orig[i]; return (bool(o["ft"]) or bool(o["exact"])) and not bool(o["generic"])
out.append("\n## Refined law: bridge iff ((a) or (b)) and not (c)\n")
out.append("| features used | vs blind labels | vs original labels |\n|---|---|---|")
res = {}
for src in ["blind","original"]:
    cb = sum(pred(i,src) == (mine[i]["category"] in BR) for i in ids)
    co = sum(pred(i,src) == (orig[i]["label"] in BR) for i in ids)
    res[src]=(cb,co)
    miss_b = [i for i in ids if pred(i,src) != (mine[i]["category"] in BR)]
    miss_o = [i for i in ids if pred(i,src) != (orig[i]["label"] in BR)]
    out.append(f"| {src} | {cb}/21 = {100*cb/21:.1f}% (misses: {', '.join(miss_b) or '-'}) | {co}/21 = {100*co/21:.1f}% (misses: {', '.join(miss_o) or '-'}) |")
base_b = sum(mine[i]["category"] in BR for i in ids); base_o = sum(orig[i]["label"] in BR for i in ids)
out.append(f"\nMajority baseline (always bridge): blind {base_b}/21, original {base_o}/21.\n")
out.append(f"Contaminated edges (a docstring stated a label): {sum(mine[i]['contaminated'] for i in ids)} ({', '.join(i for i in ids if mine[i]['contaminated']) or '-'}).\n")
open(B+"comparison.md","w").write("\n".join(out)+"\n")
print("\n".join(out))
