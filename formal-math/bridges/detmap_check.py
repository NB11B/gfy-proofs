#!/usr/bin/env python3
"""Consistency check between DeterminationMap.lean and model-of-math/determination-map.json.

Lean certifies the matrices. This script checks that the JSON copies them exactly and that
the derived structure (classes, Hasse diagram, incomparabilities) follows from them."""
import json, os, re, itertools

D = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(D, "DeterminationMap.lean"), encoding="utf-8").read()
doc = json.load(open(os.path.join(D, "model-of-math", "determination-map.json"), encoding="utf-8"))
n = bad = 0

def ok(c, msg):
    global n, bad
    n += 1
    if not c:
        bad += 1
        print("MISMATCH:", msg)

def body(ns):
    return re.search(r"^namespace %s\n(.*?)^end %s$" % (ns, ns), src, re.M | re.S).group(1)

def has(thm):
    parts = thm.split(".")
    ok(parts[0] == "DeterminationMap", thm)
    scope = body(parts[1]) if len(parts) == 3 else src
    ok(re.search(r"^theorem %s\b" % re.escape(parts[-1]), scope, re.M) is not None, "missing " + thm)

lean_domains = re.findall(r"^namespace (\w+)$", src, re.M)
lean_domains = [x for x in lean_domains if x not in ("DeterminationMap", "Encoding")]
ok(lean_domains == [d["id"] for d in doc["domains"]], "domain list")

TA = TN = TNodes = 0
for d in doc["domains"]:
    b = body(d["id"])
    N = [x["id"] for x in d["nodes"]]
    k = len(N); TNodes += k
    ix = {x: i for i, x in enumerate(N)}
    ln = re.search(r"^(?:noncomputable )?def nodes.*\n\s*\[(.*)\]\.getD", b, re.M).group(1)
    ok([s.strip()[5:] for s in ln.split(",")] == N, d["id"] + " nodes")
    has(d["certificate"])
    tb = re.search(r"^def table.*?\[(.*?\]\])\n", b, re.M | re.S).group(1)
    M = [[v == "true" for v in re.findall(r"true|false", r)] for r in re.findall(r"\[(.*?)\]", tb)]
    ok(len(M) == k and all(len(r) == k for r in M), d["id"] + " shape")
    ok([[bool(v) for v in r] for r in d["matrix"]] == M, d["id"] + " matrix")
    E = {(int(i), int(j)) for i, j in re.findall(r"\((\d+), (\d+)\)", re.search(r"^def edges.*$", b, re.M).group(0))}
    ok(E == {(ix[a["src"]], ix[a["dst"]]) for a in d["direct_arrows"]}, d["id"] + " edges")
    for a in d["direct_arrows"]:
        has(a["thm"])
        t = re.search(r"^theorem %s\b.*?(?=\n\n)" % a["thm"].split(".")[-1], b, re.M | re.S).group(0)
        ok(("det_of_comp" in t) == bool(a["decoder"]), a["thm"] + " decoder kind")
    S = {s["thm"]: s for s in d["basis_separations"]}
    for s in S.values():
        has(s["thm"])
        t = re.search(r"^theorem %s : (.*?) :=" % s["thm"].split(".")[-1], b, re.M | re.S).group(1)
        ok(s["x"] in t and s["y"] in t, s["thm"] + " pair")
    # closure of the direct edges equals the matrix
    C = [[i == j or (i, j) in E for j in range(k)] for i in range(k)]
    for m in range(k):
        for i in range(k):
            if C[i][m]:
                for j in range(k):
                    C[i][j] = C[i][j] or C[m][j]
    ok(C == M, d["id"] + " closure")
    seen = set(); A = NA = 0
    for c in d["cells"]:
        i, j = ix[c["source"]], ix[c["target"]]
        ok(i != j and (i, j) not in seen, d["id"] + " duplicate cell")
        seen.add((i, j))
        if c["status"] == "arrow":
            A += 1
            v = [ix[x] for x in c["via"]]
            ok(M[i][j] and v[0] == i and v[-1] == j and all(p in E for p in zip(v, v[1:])), "via %s" % c)
            ok(c["proofs"] == ["DeterminationMap.%s.arrow_%s_%s" % (d["id"], N[p], N[q]) for p, q in zip(v, v[1:])], "proofs %s" % c)
        else:
            NA += 1
            s = S[c["basis"]]
            ok(c["status"] == "non-arrow" and not M[i][j] and M[ix[s["src"]]][i] and M[j][ix[s["dst"]]]
               and (c["x"], c["y"]) == (s["x"], s["y"]), "sep %s" % c)
    ok(len(seen) == k * (k - 1), d["id"] + " completeness")
    ok((d["counts"]["arrows"], d["counts"]["non_arrows"], d["counts"]["open"]) == (A, NA, 0), d["id"] + " counts")
    TA += A; TN += NA
    st = d["structure"]
    cls = []
    for i in range(k):
        g = [N[j] for j in range(k) if M[i][j] and M[j][i]]
        if g not in cls: cls.append(g)
    ok(sorted(map(sorted, cls)) == sorted(map(sorted, st["equivalence_classes"])), d["id"] + " classes")
    R = [g[0] for g in st["equivalence_classes"]]
    lt = lambda a, c: a != c and M[ix[a]][ix[c]]
    hasse = {(a, c) for a in R for c in R if lt(a, c) and not any(lt(a, m) and lt(m, c) for m in R)}
    ok(hasse == {tuple(e) for e in st["hasse"]}, d["id"] + " hasse")
    ok(hasse == set(re.findall(r"^\s*(\w+) --> (\w+)$", st["mermaid"], re.M)), d["id"] + " mermaid")
    inc = {frozenset(p) for p in itertools.combinations(R, 2) if not lt(*p) and not lt(p[1], p[0])}
    ok(inc == {frozenset(p) for p in st["incomparable_pairs"]}, d["id"] + " incomparable")
    ok(all(frozenset(p) in inc for p in itertools.combinations(st["largest_antichain"], 2)), d["id"] + " antichain")
    ch = st["longest_chain"]
    ok(all((p, q) in hasse for p, q in zip(ch, ch[1:])), d["id"] + " chain")
    ok(sorted(st["minimal"]) == sorted(a for a in R if not any(lt(a, c) for c in R)), d["id"] + " minimal")
    top = [a for a in R if all(a == c or lt(a, c) for c in R)]
    bot = [a for a in R if all(a == c or lt(c, a) for c in R)]
    ok(st["top"] == (top[0] if top else None) and st["bottom"] == (bot[0] if bot else None), d["id"] + " top/bottom")
    for j in d["joins"]:
        has(j["theorem"])
        t = re.search(r"^theorem %s : (.*?) :=" % j["theorem"].split(".")[-1], b, re.M).group(1)
        ok(t == ("" if j["holds"] else "¬ ") + "IsJoin %s %s %s" % (j["join"], j["a"], j["b"]), j["theorem"] + " statement")
    for j in d["joint_readouts"]:
        has(j["theorem"])

t = doc["totals"]
ok((t["arrows"], t["non_arrows"], t["open"], t["nodes"], t["cells"]) == (TA, TN, 0, TNodes, TA + TN), "totals")
for e in doc["encodings"]:
    ok(len(e["theorems"]) > 0, e["id"])
    for th in e["theorems"]:
        has(th)
print("TOTAL checks: %d, mismatches: %d" % (n, bad))
