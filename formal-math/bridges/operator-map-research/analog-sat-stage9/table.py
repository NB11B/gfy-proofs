import json, collections
import numpy as np
rows=[json.loads(l) for l in open('float_results.jsonl')]
by=collections.defaultdict(list)
for r in rows: by[r['n']].append(r)
def fmt(v, d=1):
    v=sorted(v); q1,q3=np.quantile(v,[.25,.75])
    return f"{np.median(v):.{d}f} [{q1:.{d}f}, {q3:.{d}f}]"
lines=["| n | m | solved | analog time t: median [Q1, Q3] (min–max) | log2 max a_m: median [Q1, Q3] (max) | RK45 accepted steps: median [Q1, Q3] (max) | DPLL decisions: median [Q1, Q3] (max) | DPLL conflicts: median [Q1, Q3] |","|---|---|---|---|---|---|---|---|"]
for n in sorted(by):
    rs=by[n]
    t=[x['t_end'] for x in rs]; la=[x['log2_max_a'] for x in rs]; sp=[x['steps'] for x in rs]
    dd=[x['dpll']['decisions'] for x in rs]; dc=[x['dpll']['conflicts'] for x in rs]
    lines.append(f"| {n} | {rs[0]['m']} | {sum(x['status']=='solved' for x in rs)}/{len(rs)} | {fmt(t)} ({min(t):.1f}–{max(t):.1f}) | {fmt(la,2)} ({max(la):.2f}) | {fmt(sp,0)} ({max(sp)}) | {fmt(dd,0)} ({max(dd)}) | {fmt(dc,0)} |")
open('table_float.md','w').write('\n'.join(lines)+'\n')
print('\n'.join(lines))
