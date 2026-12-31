#!/usr/bin/env python3
"""Exact Ore-algebra pushforward rules and fractal dilation-FEq propagation rules.
Predicts coefficient ring, recurrence order bound, and structure class purely from an operator word
(without computing any formal power series coefficients)."""
from dataclasses import dataclass

# Ring lattice:
#   "const"       : Q (polynomial or rational_gf)
#   "Q(n)"        : polynomial in n (hypergeometric / holonomic)
#   "Q(Q2)"       : polynomial in 2^{-n} (q_hypergeometric / q_holonomic)
#   "Q(Q3)"       : polynomial in 3^{-n} (q_hypergeometric / q_holonomic)
#   "Q(Q23)"      : polynomial in (2/3)^n (single base q=2/3)
#   "Q(n,Q2)"     : mixed (n, 2^{-n})
#   "Q(n,Q3)"     : mixed (n, 3^{-n})
#   "Q(n,Q23)"    : mixed (n, (2/3)^n)
#   "multi_base"  : involves >= 2 independent q-bases (e.g. 2^{-n} and 3^{-n})
#   "fractal_feq" : dilation FEq / binomial convolution / differential-dilation FEq

@dataclass(frozen=True)
class OreProfile:
    ring: str          # "const", "Q(n)", "Q(Q)", "Q(n,Q)", "multi_base", "fractal_feq"
    q_bases: frozenset # subset of {"2", "3", "2/3"}
    has_n: bool
    order: int         # predicted recurrence order bound (0 for polynomial)
    is_poly: bool
    is_fractal: bool
    diff_order: int = 0   # for fractals: order of differential-dilation FEq (0 = pure dilation FEq)
    undo_depth: int = 0   # for fractals: number of integral/q-integral layers wrapping the FEq
    note: str = ""

def _make_ring(has_n: bool, q_bases: frozenset, is_fractal: bool) -> str:
    if is_fractal:
        return "fractal_feq"
    if len(q_bases) >= 2:
        return "multi_base"
    if len(q_bases) == 1:
        return "Q(n,Q)" if has_n else "Q(Q)"
    return "Q(n)" if has_n else "const"

def join_bases(b1: frozenset, b2: frozenset) -> frozenset:
    return b1 | b2

def seed_profile(seed: str) -> OreProfile:
    if seed in ("1", "x"):
        return OreProfile("const", frozenset(), False, 0, True, False, note="polynomial seed")
    if seed == "geom":
        return OreProfile("const", frozenset(), False, 1, False, False, note="(E-1)c_n=0")
    if seed == "log1p":
        return OreProfile("Q(n)", frozenset(), True, 1, False, False, note="(n+1)E + n = 0")
    if seed in ("cantor_ogf", "cantor_egf"):
        return OreProfile("fractal_feq", frozenset(["3"]), False, 99, False, True, diff_order=0, undo_depth=0, note="q=1/3 Cantor FEq/conv")
    if seed in ("takagi_ogf", "takagi_egf"):
        return OreProfile("fractal_feq", frozenset(["2"]), False, 99, False, True, diff_order=0, undo_depth=0, note="q=1/2 Takagi FEq/conv")
    raise ValueError(f"Unknown seed: {seed}")

def push_atomic(op: str, p: OreProfile) -> OreProfile:
    """Exact Ore-algebra pushforward rule for an atomic operator."""
    if p.is_fractal:
        # Fractal dilation-FEq propagation rules (from MATRIX.md commutation laws)
        if op in ("Mx", "S_2", "S_3", "S_1/2", "S_1/3", "S_2/3"):
            # S_a and Mx commute with S_q up to scalar -> stays closed at same diff_order & undo_depth!
            return OreProfile("fractal_feq", p.q_bases, p.has_n, 99, False, True,
                              diff_order=p.diff_order, undo_depth=p.undo_depth, note=f"{op} preserves dilation FEq")
        if op == "D":
            # Differentiating A_j(x) f(q^j x) with non-constant A_j(x)=1+e^{rx} raises differential order by +1!
            return OreProfile("fractal_feq", p.q_bases, True, 99, False, True,
                              diff_order=p.diff_order + 1, undo_depth=p.undo_depth, note="D raises diff-dilation order")
        if op in ("J", "J12", "J13", "H", "Jq_1/2", "Jq_1/3"):
            # Wrapping by 1-step integral/q-integral/Hadamard adds 1 undo layer (or diff_order+1 for J)
            return OreProfile("fractal_feq", p.q_bases, True, 99, False, True,
                              diff_order=p.diff_order, undo_depth=p.undo_depth + 1, note=f"{op} adds 1 undo layer")
        if op == "J2":
            return OreProfile("fractal_feq", p.q_bases, True, 99, False, True,
                              diff_order=p.diff_order, undo_depth=p.undo_depth + 2, note="J2 adds 2 undo layers")

    # Polynomials stay polynomials under every atomic operator!
    if p.is_poly:
        return OreProfile("const", frozenset(), False, 0, True, False, note="poly stays poly")

    # Non-polynomial Ore pushforwards:
    if op == "Mx":
        # b_n = c_{n-1}: pure index shift, ring & order invariant
        return p
    if op.startswith("S_"):
        # b_n = a^n c_n: pure gauge rescaling E -> a^{-1} E! NEVER grows ring alone!
        return p
    if op in ("J", "J2", "J12", "J13", "H"):
        # Gauge factor rational in n -> injects n, preserves order!
        has_n = True
        ring = _make_ring(has_n, p.q_bases, False)
        return OreProfile(ring, p.q_bases, has_n, p.order, False, False, note=f"{op} injects n, order={p.order}")
    if op == "D":
        # b_n = (n+1) c_{n+1}: on const-coeff rational_gf, stays rational_gf (order+1) OR order-r over Q(n);
        # on Q(Q), injects n -> Q(n,Q)!
        if p.ring == "const":
            return OreProfile("const", frozenset(), False, p.order + 1, False, False, note="D on rational stays rational")
        has_n = True
        ring = _make_ring(has_n, p.q_bases, False)
        return OreProfile(ring, p.q_bases, has_n, p.order, False, False, note=f"D injects n, order={p.order}")
    if op == "Jq_1/2":
        qb = p.q_bases | {"2"}
        ring = _make_ring(p.has_n, qb, False)
        return OreProfile(ring, qb, p.has_n, p.order, False, False, note=f"Jq_1/2 injects Q2, order={p.order}")
    if op == "Jq_1/3":
        qb = p.q_bases | {"3"}
        ring = _make_ring(p.has_n, qb, False)
        return OreProfile(ring, qb, p.has_n, p.order, False, False, note=f"Jq_1/3 injects Q3, order={p.order}")
    raise ValueError(f"Unknown op: {op}")

# Inner operator A of Fix(g; A): returns (shift_order s_A, has_n, q_bases, is_pure_pantograph_ratio)
FIX_A_RULES = {
    "J":              (1, True,  frozenset(),      False),
    "J2":             (2, True,  frozenset(),      False),
    "Mx":             (1, False, frozenset(),      False),
    "Jq_1/2":         (1, False, frozenset(["2"]), False),
    "Jq_1/3":         (1, False, frozenset(["3"]), False),
    "J∘S_1/2":        (1, True,  frozenset(["2"]), True),   # n*c_n = 2^{-(n-1)} c_{n-1}
    "J∘S_1/3":        (1, True,  frozenset(["3"]), True),
    "J∘S_2/3":        (1, True,  frozenset(["2/3"]), True),
    "J∘S_2":          (1, True,  frozenset(["2"]), True),
    "J2∘S_1/2":       (2, True,  frozenset(["2"]), True),
    "J2∘S_1/3":       (2, True,  frozenset(["3"]), True),
    "Jq_1/2∘S_1/2":   (1, False, frozenset(["2"]), False),
    "Jq_1/3∘S_1/3":   (1, False, frozenset(["3"]), False),
    "Jq_1/2∘S_1/2^2": (1, False, frozenset(["2"]), False),
    "Jq_1/3∘S_1/3^2": (1, False, frozenset(["3"]), False),
    "Mx∘S_1/2":       (1, False, frozenset(["2"]), False),
    "Mx∘S_1/3":       (1, False, frozenset(["3"]), False),
    "H∘J":            (1, True,  frozenset(),      False),  # n^2 c_n = c_{n-1}
    "J+J∘S_1/2":      (1, True,  frozenset(["2"]), True),   # n c_n = (1 + 2^{-(n-1)}) c_{n-1}
    "J+J∘S_1/3":      (1, True,  frozenset(["3"]), True),
    "J+Jq_1/2":       (1, True,  frozenset(["2"]), False),  # n(1-q^n) c_n = (1-q^n+(1-q)n) c_{n-1} -> genuine mixed (n,q^n)!
}

def push_fix(g_prof: OreProfile, a_name: str) -> OreProfile:
    """Exact Ore-algebra rule for Fix(g; A) = (I - A)^{-1} g:
    (I - A) f = g  =>  L_g o M_A (f) = 0, so order <= r_g + s_A (or s_A if g is polynomial)."""
    s_A, a_n, a_qb, is_panto = FIX_A_RULES[a_name]
    if g_prof.is_fractal:
        return OreProfile("fractal_feq", g_prof.q_bases | a_qb, True, 99, False, True,
                          diff_order=g_prof.diff_order, undo_depth=g_prof.undo_depth + 2,
                          note=f"Fix({a_name}) on fractal -> nested fractal resolvent")
    if g_prof.is_poly:
        # g_n = 0 past deg(g) -> M_A alone annihilates f_n!
        ring = _make_ring(a_n, a_qb, False)
        return OreProfile(ring, a_qb, a_n, s_A, False, False,
                          note=f"panto_ratio={is_panto}" if is_panto else f"Fix(poly; {a_name}) order={s_A}")
    # Non-polynomial g: compose L_g o M_A -> order bound r_g + s_A, ring = join(R_g, R_A)
    new_n = g_prof.has_n or a_n
    new_qb = join_bases(g_prof.q_bases, a_qb)
    ring = _make_ring(new_n, new_qb, False)
    new_ord = g_prof.order + s_A
    return OreProfile(ring, new_qb, new_n, new_ord, False, False, note=f"L_g o M_{a_name}: order<={new_ord}")

def predict_word_profile(w: str) -> OreProfile:
    """Parse operator word and compute exact OreProfile without computing any series coefficients."""
    if w in ("1", "x", "geom", "log1p", "cantor_ogf", "cantor_egf", "takagi_ogf", "takagi_egf"):
        return seed_profile(w)
    if w.startswith("Fix(") and w.endswith(")"):
        inner = w[4:-1]
        depth = 0
        split_idx = -1
        for i, ch in enumerate(inner):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == ";" and depth == 0:
                split_idx = i
                break
        g_part = inner[:split_idx].strip()
        a_part = inner[split_idx + 1:].strip()
        return push_fix(predict_word_profile(g_part), a_part)
    lp = w.index("(")
    op_name = w[:lp]
    arg = w[lp + 1:-1]
    return push_atomic(op_name, predict_word_profile(arg))

def profile_to_predicted_class(p: OreProfile) -> str:
    """Map OreProfile to the canonical structure class."""
    if p.is_fractal:
        if p.diff_order == 0 and p.undo_depth <= 1:
            return "fractal_feq"
        if p.diff_order >= 1:
            return "diff_dilation_feq"
        return "nested_fractal_feq"
    if p.is_poly:
        return "polynomial"
    if p.ring == "const":
        return "rational_gf"
    if p.ring == "Q(n)":
        return "hypergeometric" if p.order == 1 else "holonomic"
    if p.ring == "Q(Q)":
        return "q_hypergeometric" if p.order == 1 else "q_holonomic"
    if p.ring == "Q(n,Q)":
        # Pure pantograph/Kato-McLeod order-1 ratio (D(n) c_{n+1} = A(q^n) c_n) lands in q_hypergeometric in our detector,
        # while general mixed (n, q^n) lands in mixed_nq_holonomic!
        if p.order == 1 and "panto_ratio=True" in p.note:
            return "q_hypergeometric"
        return "mixed_nq_holonomic"
    if p.ring == "multi_base":
        return "multi_basic"
    return "unknown"
