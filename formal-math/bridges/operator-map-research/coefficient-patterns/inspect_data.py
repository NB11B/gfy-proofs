import json
from collections import Counter

BASE = '/workspace/research/emergence-engine'
open_fractal = {}
for line in open(f'{BASE}/bridges_results.jsonl'):
    r = json.loads(line)
    if r.get('bridge_type') == 'open' and r.get('gap') == 'G1_fractal':
        open_fractal[r['word']] = r

status_by_word = {}
for fname in ['dd_results.jsonl', 'dd_extend_results.jsonl', 'dd_sweep_results.jsonl', 'dd_close_results.jsonl']:
    for line in open(f'{BASE}/{fname}'):
        r = json.loads(line)
        w = r.get('word')
        if w not in open_fractal:
            continue
        prev = status_by_word.get(w)
        if prev is None or (prev.get('status') != 'confirmed' and r.get('status') == 'confirmed') or (prev.get('status') != 'confirmed'):
            status_by_word[w] = dict(r, _src=fname)

TRIVIAL_4 = {
    'Fix(takagi_ogf; J∘S_2)',
    'H(S_2(J2(takagi_ogf)))',
    'J(S_2(J2(takagi_ogf)))',
    'Jq_1/2(S_2(J2(takagi_ogf)))',
}

confirmed = []
open_129 = []
for w, br in open_fractal.items():
    st = status_by_word.get(w, {})
    if w in TRIVIAL_4:
        open_129.append((w, br, st, 'trivial_reopened'))
    elif st.get('status') == 'confirmed':
        confirmed.append((w, br, st))
    else:
        open_129.append((w, br, st, st.get('status', 'missing')))

print(f'Total fractal words: {len(open_fractal)}')
print(f'Confirmed: {len(confirmed)}, Open: {len(open_129)}')
print('Open 129 by pred_class:', Counter(st.get('pred_class') for _, _, st, _ in open_129))
print('Open 129 by seed:', Counter(br.get('seed') for _, br, _, _ in open_129))
print('Open 129 by depth:', Counter(br.get('depth') for _, br, _, _ in open_129))
print('Open 129 by op_sig (top 25):', Counter(st.get('op_sig') for _, _, st, _ in open_129).most_common(25))
print('Confirmed 814 by pred_class:', Counter(st.get('pred_class') for _, _, st in confirmed))
print('Confirmed 814 by seed:', Counter(br.get('seed') for _, br, _ in confirmed))
print('Confirmed 814 by depth:', Counter(br.get('depth') for _, br, _ in confirmed))

eqs = [json.loads(l) for l in open(f'{BASE}/dd_close_equations.jsonl') if l.strip()]
eqs += [json.loads(l) for l in open('/workspace/research/close-verification-remaining/trivial_retry_equations.jsonl') if l.strip()]
print(f'\nSaved equations: {len(eqs)}')
for e in eqs:
    nz = [t for t in e['terms'] if t['coeff'] != '0']
    lhs = [t for t in nz if t['side'] == 'lhs']
    rhs = [t for t in nz if t['side'] == 'rhs']
    scales = sorted(set(t['scale'] for t in lhs))
    print(f'  {e["word"]} | prep={e["prep"]} | r={e["r"]} | scales={scales} | lhs_nz={len(lhs)} rhs_nz={len(rhs)}')

print('\nSample 30 of open_129:')
for w, br, st, why in sorted(open_129)[:30]:
    print(f'  {w} | {st.get("pred_class")} | pred={st.get("pred_shape")} | {why}')