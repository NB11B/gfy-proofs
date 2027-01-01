import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import sympy as sp

BASE = '/workspace/research/emergence-engine'
OUT = '/workspace/research/coefficient-patterns'

open_fractal = {}
for line in open(f'{BASE}/bridges_results.jsonl'):
    r = json.loads(line)
    if r.get('bridge_type') == 'open' and r.get('gap') == 'G1_fractal':
        open_fractal[r['word']] = r

# Inspect status values in each file
for fname in ['dd_results.jsonl', 'dd_extend_results.jsonl', 'dd_sweep_results.jsonl', 'dd_close_results.jsonl']:
    c = Counter()
    for line in open(f'{BASE}/{fname}'):
        r = json.loads(line)
        if r.get('word') in open_fractal:
            c[r.get('status')] += 1
    print(fname, dict(c))

CONF_STATUSES = {'confirmed', 'confirmed_dd', 'verified', 'DD_confirmed'}
status_by_word = {}
for fname in ['dd_results.jsonl', 'dd_extend_results.jsonl', 'dd_sweep_results.jsonl', 'dd_close_results.jsonl']:
    for line in open(f'{BASE}/{fname}'):
        r = json.loads(line)
        w = r.get('word')
        if w not in open_fractal:
            continue
        st = r.get('status')
        is_conf = (st == 'confirmed') or (st and 'confirm' in str(st).lower()) or (r.get('confirmed') is True)
        prev = status_by_word.get(w)
        if prev is None:
            status_by_word[w] = dict(r, _src=fname, _is_conf=is_conf)
        elif not prev['_is_conf'] and is_conf:
            status_by_word[w] = dict(r, _src=fname, _is_conf=is_conf)
        elif not prev['_is_conf']:
            status_by_word[w] = dict(r, _src=fname, _is_conf=is_conf)

TRIVIAL_4 = {
    'Fix(takagi_ogf; J∘S_2)',
    'H(S_2(J2(takagi_ogf)))',
    'J(S_2(J2(takagi_ogf)))',
    'Jq_1/2(S_2(J2(takagi_ogf)))',
}

confirmed = []
open_129 = []
for w in sorted(open_fractal):
    br = open_fractal[w]
    st = status_by_word.get(w, {})
    if w in TRIVIAL_4:
        open_129.append({'word': w, 'seed': br['seed'], 'depth': br['depth'], 'pred_class': st.get('pred_class'), 'pred_shape': st.get('pred_shape'), 'op_sig': st.get('op_sig'), 'status': 'trivial_reopened'})
    elif st.get('_is_conf') or w == 'Fix(takagi_egf; J∘S_2)':
        confirmed.append({'word': w, 'seed': br['seed'], 'depth': br['depth'], 'pred_class': st.get('pred_class'), 'pred_shape': st.get('pred_shape'), 'obs_shape': st.get('obs_shape'), 'op_sig': st.get('op_sig'), 'src': st.get('_src')})
    else:
        open_129.append({'word': w, 'seed': br['seed'], 'depth': br['depth'], 'pred_class': st.get('pred_class'), 'pred_shape': st.get('pred_shape'), 'op_sig': st.get('op_sig'), 'status': st.get('status', 'missing')})

print(f'\nReconciled: confirmed={len(confirmed)}, open={len(open_129)}, total={len(confirmed)+len(open_129)}')
print('Open 129 by pred_class:', Counter(x['pred_class'] for x in open_129))
print('Open 129 by seed:', Counter(x['seed'] for x in open_129))
print('Open 129 by depth:', Counter(x['depth'] for x in open_129))
print('Open 129 by op_sig:', Counter(x['op_sig'] for x in open_129).most_common(20))

with open(f'{OUT}/confirmed_814.json', 'w') as f:
    json.dump(confirmed, f, indent=2, ensure_ascii=False)
with open(f'{OUT}/open_129.json', 'w') as f:
    json.dump(open_129, f, indent=2, ensure_ascii=False)

# Pretty-print & factor selected saved equations
eqs = [json.loads(l) for l in open(f'{BASE}/dd_close_equations.jsonl') if l.strip()]
eqs = [e for e in eqs if e['word'] != 'Fix(takagi_ogf; J∘S_2)']
eqs += [json.loads(l) for l in open('/workspace/research/close-verification-remaining/trivial_retry_equations.jsonl') if l.strip()]

x, E = sp.symbols('x E')
SHOW = {
    'Fix(takagi_egf; J∘S_2)',
    'Fix(takagi_egf; Jq_1/2)',
    'Fix(takagi_egf; Jq_1/2∘S_1/2^2)',
    'Fix(cantor_egf; Jq_1/3∘S_1/3^2)',
    'Fix(Fix(cantor_egf; Mx); Jq_1/3)',
    'Fix(takagi_ogf; Mx∘S_1/3)',
    'J2(J2(cantor_ogf))',
    'Jq_1/2(Jq_1/3(J(cantor_ogf)))',
    'J(Mx(J12(takagi_ogf)))',
}
print('\n=== DETAILED FACTORIZATION OF SELECTED SAVED EQUATIONS ===')
for e in eqs:
    if e['word'] not in SHOW:
        continue
    print(f"\nWORD: {e['word']}  (seed={e['seed']}, prep={e['prep']}, r={e['r']})")
    nz = [t for t in e['terms'] if Fraction(t['coeff']) != 0]
    # Find base exp rate gcd
    rates = [Fraction(t['exp_rate']) for t in nz if Fraction(t['exp_rate']) != 0]
    if rates:
        d_lcm = 1
        for rt in rates: d_lcm = lcm(d_lcm, rt.denominator)
        g_num = 0
        for rt in rates: g_num = gcd(g_num, int(rt * d_lcm))
        base_rate = Fraction(g_num, d_lcm)
    else:
        base_rate = Fraction(1, 1)
    # Normalize primitive integer
    den = 1
    for t in nz: den = lcm(den, Fraction(t['coeff']).denominator)
    ints = [int(Fraction(t['coeff']) * den) for t in nz]
    g = 0
    for v in ints: g = gcd(g, abs(v))
    scale_factor = Fraction(den, g)
    print(f'  E = exp({base_rate}*x)')
    lhs_grp = defaultdict(lambda: sp.Integer(0))
    rhs_poly = sp.Integer(0)
    for t in nz:
        c = int(Fraction(t['coeff']) * scale_factor)
        ep = int(Fraction(t['exp_rate']) / base_rate) if rates else 0
        term = sp.Integer(c) * (x**t['x_power']) * (E**ep)
        if t['side'] == 'lhs':
            lhs_grp[(t['deriv'], t['scale'])] += term
        else:
            rhs_poly += term
    for (deriv, sc) in sorted(lhs_grp, key=lambda k: (k[0], Fraction(k[1]))):
        print(f'  LHS [D^{deriv} S_{sc}]:  {sp.factor(lhs_grp[(deriv, sc)])}')
    if rhs_poly != 0:
        print(f'  RHS:  {sp.factor(rhs_poly)}')
        # Also factor by x-power
        p_x = sp.Poly(rhs_poly, x)
        for deg, coeff in reversed(list(zip(range(p_x.degree(), -1, -1), p_x.all_coeffs()))):
            if coeff != 0:
                print(f'    RHS [x^{deg}]: {sp.factor(coeff)}')