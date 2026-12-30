#!/usr/bin/env python3
"""Recover minimal operator-set spellings of every matched recursive route."""
import csv, json, re
from pathlib import Path
import enumerate_stage4 as E
import pareto_pool as P
import exact_symbolic as S
import analyze_stage4_generating_sets as A

D=Path(__file__).resolve().parent

def parse_route(r):
    fam=r["family"]; ex=r["expr"]
    if fam=="A_1var":
        return [P.parse(ex)], [r["expr"]], set(), {}
    if fam=="B_coupled_2var":
        # Both components are top-level calls separated by "), "; parse as a Python tuple.
        import ast
        tree=ast.parse(ex,mode="eval").body
        comps=[ast.unparse(e) for e in tree.elts]
        comps=[c.replace(", ",", ") for c in comps]
        return [P.parse(c) for c in comps], comps, set(), {}
    m=re.fullmatch(r"fold\((\w+), A0=([01]), t0=(\w+), t'=(.*)\)",ex)
    if not m: raise ValueError(ex)
    acc,a0,t0,g=m.groups()
    return [P.parse(g)], [g], {acc}, {"acc":acc,"A0":a0,"t0":t0}

def contains_var(node,v):
    if node[0]=="leaf": return node[1]==v
    if node[0]=="u": return contains_var(node[2],v)
    return contains_var(node[2],v) or contains_var(node[3],v)

def size(node):
    if node[0]=="leaf":return 0
    if node[0]=="u":return 1+size(node[2])
    return 1+size(node[2])+size(node[3])

def main():
    rows=list(csv.DictReader((D/"stage4_all_routes.csv").open()))
    primary_count=len(rows)
    self_path=D/"stage4_self_matches.csv"
    self_rows=list(csv.DictReader(self_path.open())) if self_path.exists() and self_path.stat().st_size else []
    rows=rows+self_rows
    next_id=primary_count
    recovered_self=[]
    pools={fam:P.Pool(leaves,g,m) for fam,(leaves,g,m) in P.GRIDS.items()}
    out=[]
    report=[]
    for source_idx,r in enumerate(rows,1):
        idx=source_idx
        fam=r["family"]; pool=pools[fam]
        nodes,texts,base,meta=parse_route(r)
        g=P.GRIDS[fam][1]
        choices=[]
        for comp in nodes:
            fp=tuple(E.eval_ast_rat(comp,pt) for pt in g)
            sf,sr=S.symbolic(comp)
            found=[]
            # Search all retained spellings. Prefer exact fingerprint, but also admit
            # different fingerprints when the symbolic check shows identical functions
            # and refusal loci.
            candidates=list(pool.lookup(fp))
            # Add the original spelling itself, in case the widened Pareto grid retained
            # another spelling for exactly the same operator set.
            candidates.append((comp,size(comp),A.expression_ops(comp),frozenset()))
            seen=set()
            for node,s,ops,uv in candidates:
                text=E.ast_to_str(node)
                if text in seen:continue
                seen.add(text)
                if fam=="A_1var" and not contains_var(node,"a"):continue
                if fam=="B_coupled_2var" and not (contains_var(node,"a") and contains_var(node,"b")):continue
                if fam=="C_accum_rec" and not (contains_var(node,"t") or contains_var(node,"n")):continue
                feq,leq=S.compare(comp,node)
                found.append(dict(node=node,text=text,size=s,feq=feq,leq=leq))
            choices.append(found)

        combos=[[]]
        for ch in choices:
            combos=[c+[x] for c in combos for x in ch]
        variants=[]
        for c in combos:
            cn=[x["node"] for x in c]
            # Preserve the family-B pairing bound.
            if fam=="B_coupled_2var":
                s1,s2=c[0]["size"],c[1]["size"]
                allowed=(s1==1 and 1<=s2<=3) or (s1==2 and s2==2)
                if not allowed: continue
            if fam=="A_1var": expr=c[0]["text"]
            elif fam=="B_coupled_2var": expr=f"({c[0]['text']}, {c[1]['text']})"
            else: expr=f"fold({meta['acc']}, A0={meta['A0']}, t0={meta['t0']}, t'={c[0]['text']})"
            intrinsic=set().union(*[A.expression_ops(n) for n in cn])|base
            for deps,init in A.initialization_options(fam,cn,base,meta):
              if r["target"] in deps: continue
              variants.append(dict(expr=expr,deps=frozenset(deps),intrinsic=frozenset(intrinsic),init=init,
                                 sizes=sum(x["size"] for x in c)+(1 if fam=="C_accum_rec" else 0),
                                 identical=all(x["feq"] and x["leq"] for x in c)))
        # Select the Pareto antichain of charged operator sets, preferring symbolically
        # identical spellings for a given operator set.
        identical=[v for v in variants if v["identical"]]
        best={}
        for v in sorted(identical,key=lambda v:(v["expr"]!=r["expr"],v["sizes"],v["expr"])):
            best.setdefault(v["deps"],v)
        anti=[]
        for deps,v in sorted(best.items(),key=lambda kv:(len(kv[0]),sorted(kv[0]))):
            if any(o["deps"]<deps for o in anti):continue
            anti.append(v)

        is_self=source_idx>primary_count
        if is_self:
            if not anti:
                continue
            next_id+=1
            idx=next_id
            recovered_self.append({"route_id":idx,**r})
        elif not anti:
            raise AssertionError(f"No alternatives recovered for route {idx}: {r}")

        proof=A.STAGE4_PROVED.get((r["target"],r["expr"]))
        loci=[]
        for n in nodes: loci.append(S.locus_str(S.symbolic(n)[1]))
        for v in anti:
            if proof:
                eq,th=proof; ev="proved_lean"
            else:
                eq="strict_on_grid_unproved" if r["domain_status"]=="strict_on_grid" else ("constant" if r["domain_status"]=="constant" else "domain_restricted")
                th="";ev="numerical_only"
            out.append({
                "route_id":idx,"family":fam,"target":r["target"],"original_expr":r["expr"],
                "expr":v["expr"],"used_ops":";".join(sorted(v["deps"])),
                "expression_ops":";".join(sorted(v["intrinsic"])),
                "charged_ops":";".join(sorted(v["deps"]-v["intrinsic"])),
                "initialization":v["init"],
                "counter_cost":("add" if fam=="C_accum_rec" and contains_var(parse_route({"family":fam,"expr":v["expr"]})[0][0],"n") else "none"),
                "equivalence":eq,"numerical_domain_status":r["domain_status"],
                "evidence_level":ev,"lean_theorem":th,
                "symbolic_check":"exact_same_function_and_refusal_locus",
                "match_origin":"recovered_self_match" if is_self else "primary_match",
                "refusal_locus":" | ".join(loci),
                "screening":r.get("screening","original"),
            })
        report.append({"route_id":idx,"target":r["target"],"expr":r["expr"],
                       "alternatives":[(";".join(sorted(v["deps"])),v["expr"]) for v in anti],
                       "different_refusal_candidates":sum(1 for v in variants if not v["identical"])})

    if recovered_self:
        with (D/"stage4_recovered_self_routes.csv").open("w",newline="") as f:
            w=csv.DictWriter(f,fieldnames=list(recovered_self[0]));w.writeheader();w.writerows(recovered_self)
    else:
        (D/"stage4_recovered_self_routes.csv").write_text("")
    # Keep every route's antichain for traceability.
    with (D/"stage4_alternative_routes.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
    (D/"stage4_alternatives.json").write_text(json.dumps(report,indent=2))
    for q in report:
        print(q["route_id"],q["target"],q["expr"],"=>",q["alternatives"])
    print("total alternative rows",len(out))

if __name__=="__main__":
    main()
