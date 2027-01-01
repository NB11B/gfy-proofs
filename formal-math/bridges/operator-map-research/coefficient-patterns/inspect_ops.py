import json, re
from collections import Counter

OUT = '/workspace/research/coefficient-patterns'
conf = json.load(open(f'{OUT}/confirmed_814.json'))
opn = json.load(open(f'{OUT}/open_129.json'))

def parse_ops(w):
    # Extract outer ops and Fix inner ops
    ops = []
    while True:
        if w in ('cantor_egf', 'cantor_ogf', 'takagi_egf', 'takagi_ogf'):
            return w, ops
        if w.startswith('Fix(') and w.endswith(')'):
            inner = w[4:-1]
            d = 0
            idx = -1
            for i, ch in enumerate(inner):
                if ch == '(': d += 1
                elif ch == ')': d -= 1
                elif ch == ';' and d == 0: idx = i; break
            ops.append('Fix:' + inner[idx+1:].strip())
            w = inner[:idx].strip()
        else:
            lp = w.index('(')
            ops.append(w[:lp])
            w = w[lp+1:-1]

all_ops = Counter()
open_ops = Counter()
for x in conf + opn:
    seed, ops = parse_ops(x['word'])
    for o in ops: all_ops[o] += 1
for x in opn:
    seed, ops = parse_ops(x['word'])
    for o in ops: open_ops[o] += 1

print('ALL OPS across 943 words:')
for k, v in all_ops.most_common(): print(f'  {k}: {v}')
print('\nOPS in OPEN 129 words:')
for k, v in open_ops.most_common(): print(f'  {k}: {v}')

print('\nALL 129 OPEN WORDS (grouped by pred_class):')
by_cls = {}
for x in opn:
    by_cls.setdefault(x['pred_class'], []).append(x)
for cls, arr in sorted(by_cls.items()):
    print(f'\n--- {cls} ({len(arr)}) ---')
    for x in arr:
        print(f"  {x['word']}  | pred={x['pred_shape']} | {x['status']}")