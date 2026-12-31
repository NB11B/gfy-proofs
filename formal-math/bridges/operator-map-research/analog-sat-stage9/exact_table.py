import json, collections
rows=[json.loads(l) for l in open('exact_results.jsonl')]
g=collections.defaultdict(list)
for r in rows: g[(r['n'],r['method'],r['h'])].append(r)
L=["| n | method | h | solved / 5 | steps used (per instance) | max bit-length reached (per instance) | outcome (per instance) |","|---|---|---|---|---|---|---|"]
for k in sorted(g, key=lambda k:(k[0],k[1],k[2])):
    rs=g[k]
    L.append(f"| {k[0]} | {k[1]} | {k[2]} | {sum(r['status']=='solved' for r in rs)}/5 | {', '.join(str(r['steps']) for r in rs)} | {', '.join(str(r['maxbits']) for r in rs)} | {', '.join(r['status'] for r in rs)} |")
open('table_exact.md','w').write('\n'.join(L)+'\n'); print('\n'.join(L))
