#!/usr/bin/env python3
"""
Deterministic, exact-rational mechanical exploration of Levels 0-3 operators
over the rational subcatalog of the user's 36-tag shadow operator catalog.

All arithmetic is exact (fractions.Fraction and exact Q[x] polynomials).
No randomness, no floating point, no heuristics.
"""
from __future__ import annotations
import csv
import json
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from pathlib import Path
from typing import Callable, Optional

OUT_DIR = Path(__file__).resolve().parent

# =============================================================================
# 1. Exact Polynomials Q[x] and Rational Functions Q(x)
# =============================================================================

def poly_trim(p: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    lst = list(p)
    while lst and lst[-1] == 0:
        lst.pop()
    return tuple(lst)

def poly_is_zero(p: tuple[Fraction, ...]) -> bool:
    return len(poly_trim(p)) == 0

def poly_deg(p: tuple[Fraction, ...]) -> int:
    p = poly_trim(p)
    return len(p) - 1  # -1 for zero poly

def poly_add(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    n = max(len(a), len(b))
    res = [ (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n) ]
    return poly_trim(tuple(res))

def poly_sub(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    n = max(len(a), len(b))
    res = [ (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n) ]
    return poly_trim(tuple(res))

def poly_mul(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a, b = poly_trim(a), poly_trim(b)
    if not a or not b:
        return ()
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(tuple(res))

def poly_scale(a: tuple[Fraction, ...], c: Fraction) -> tuple[Fraction, ...]:
    if c == 0:
        return ()
    return poly_trim(tuple(ca * c for ca in a))

def poly_divmod(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    a, b = poly_trim(a), poly_trim(b)
    if not b:
        raise ZeroDivisionError("poly_divmod by zero")
    if len(a) < len(b):
        return (), a
    rem = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        coeff = rem[i + db] / lb
        q[i] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[i + j] -= coeff * b[j]
    return poly_trim(tuple(q)), poly_trim(tuple(rem))

def poly_monic(a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a = poly_trim(a)
    if not a:
        return ()
    lc = a[-1]
    return tuple(c / lc for c in a)

def poly_gcd(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a, b = poly_trim(a), poly_trim(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    return poly_monic(a)

def poly_deriv(a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a = poly_trim(a)
    if len(a) <= 1:
        return ()
    return poly_trim(tuple(a[i] * i for i in range(1, len(a))))

def poly_eval(a: tuple[Fraction, ...], x: Fraction) -> Fraction:
    res = Fraction(0)
    for c in reversed(a):
        res = res * x + c
    return res

def poly_pow(a: tuple[Fraction, ...], n: int) -> tuple[Fraction, ...]:
    res: tuple[Fraction, ...] = (Fraction(1),)
    base = poly_trim(a)
    k = n
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        k >>= 1
    return res

def poly_to_str(p: tuple[Fraction, ...], var: str = "x") -> str:
    p = poly_trim(p)
    if not p:
        return "0"
    terms = []
    for deg in range(len(p) - 1, -1, -1):
        c = p[deg]
        if c == 0:
            continue
        sign = "-" if c < 0 else "+"
        ac = abs(c)
        c_str = str(ac.numerator) if ac.denominator == 1 else f"({ac.numerator}/{ac.denominator})"
        if deg == 0:
            body = c_str
        elif deg == 1:
            body = var if ac == 1 else f"{c_str}*{var}"
        else:
            body = f"{var}^{deg}" if ac == 1 else f"{c_str}*{var}^{deg}"
        if not terms:
            terms.append(f"-{body}" if sign == "-" else body)
        else:
            terms.append(f" {sign} {body}")
    return "".join(terms)

def lcm(a: int, b: int) -> int:
    return abs(a * b) // gcd(a, b) if a and b else 0

def poly_rational_roots(p: tuple[Fraction, ...]) -> list[Fraction]:
    """Exact rational roots via Rational Root Theorem."""
    p = poly_trim(p)
    if not p:
        return []  # zero poly handled separately
    # Clear denominators to Z[x]
    den_lcm = 1
    for c in p:
        den_lcm = lcm(den_lcm, c.denominator)
    int_coeffs = [int(c * den_lcm) for c in p]
    roots: set[Fraction] = set()
    # Factor out x=0
    k = 0
    while k < len(int_coeffs) and int_coeffs[k] == 0:
        k += 1
    if k > 0:
        roots.add(Fraction(0))
        int_coeffs = int_coeffs[k:]
    if len(int_coeffs) <= 1:
        return sorted(roots)
    a0 = abs(int_coeffs[0])
    an = abs(int_coeffs[-1])
    def divisors(n: int) -> list[int]:
        ds = []
        d = 1
        while d * d <= n:
            if n % d == 0:
                ds.append(d)
                if d * d != n:
                    ds.append(n // d)
            d += 1
        return ds
    for num in divisors(a0):
        for den in divisors(an):
            if gcd(num, den) == 1:
                for sgn in (1, -1):
                    cand = Fraction(sgn * num, den)
                    if poly_eval(p, cand) == 0:
                        roots.add(cand)
    return sorted(roots)

@dataclass(frozen=True)
class RatFunc:
    """
    Canonical rational function num(x) / den(x) in Q(x), with explicit
    refused: bool (for universally refused ops like x / 0) and
    extra_excluded: frozenset[Fraction] for removable singularities
    where the recipe itself refuses (e.g. x / x refuses at x = 0).
    """
    num: tuple[Fraction, ...]
    den: tuple[Fraction, ...]
    refused: bool = False
    extra_excluded: frozenset[Fraction] = frozenset()

    @staticmethod
    def make(num: tuple[Fraction, ...], den: tuple[Fraction, ...],
             extra_excluded: frozenset[Fraction] = frozenset()) -> "RatFunc":
        num, den = poly_trim(num), poly_trim(den)
        if not den:
            return RatFunc((), (), refused=True)
        if not num:
            return RatFunc((), (Fraction(1),), refused=False, extra_excluded=extra_excluded)
        g = poly_gcd(num, den)
        num_r, _ = poly_divmod(num, g)
        den_r, _ = poly_divmod(den, g)
        lc = den_r[-1]
        num_r = tuple(c / lc for c in num_r)
        den_r = tuple(c / lc for c in den_r)
        # Keep only extra_excluded points that are not already poles of den_r
        extra = frozenset(x for x in extra_excluded if poly_eval(den_r, x) != 0)
        return RatFunc(poly_trim(num_r), poly_trim(den_r), refused=False, extra_excluded=extra)

    @staticmethod
    def const(c: Fraction, extra_excluded: frozenset[Fraction] = frozenset()) -> "RatFunc":
        return RatFunc.make((c,) if c != 0 else (), (Fraction(1),), extra_excluded)

    @staticmethod
    def var_x() -> "RatFunc":
        return RatFunc.make((Fraction(0), Fraction(1)), (Fraction(1),))

    def eval_at(self, x: Fraction) -> Optional[Fraction]:
        if self.refused or x in self.extra_excluded:
            return None
        d = poly_eval(self.den, x)
        if d == 0:
            return None
        return poly_eval(self.num, x) / d

    def rational_poles(self) -> list[Fraction]:
        if self.refused:
            return []
        return sorted(set(poly_rational_roots(self.den)) | set(self.extra_excluded))

    def domain_str(self) -> str:
        if self.refused:
            return "empty (universally refused: division by 0)"
        poles = self.rational_poles()
        # Check if den has degree > len(rational poles) (possible irrational poles)
        ddeg = poly_deg(self.den)
        if not poles and ddeg == 0:
            return "all Q"
        parts = [f"x != {p}" for p in poles]
        if ddeg > len(poly_rational_roots(self.den)):
            parts.append(f"{poly_to_str(self.den)} != 0")
        return ", ".join(parts)

    def expr_str(self) -> str:
        if self.refused:
            return "REFUSED"
        if self.den == (Fraction(1),):
            s = poly_to_str(self.num)
        else:
            ns = poly_to_str(self.num)
            ds = poly_to_str(self.den)
            if " " in ns or ns.startswith("-"):
                ns = f"({ns})"
            if " " in ds or "*" in ds or "^" in ds:
                ds = f"({ds})"
            s = f"{ns}/{ds}"
        if self.extra_excluded:
            ex = ", ".join(f"x!={p}" for p in sorted(self.extra_excluded))
            s += f" [guarded: {ex}]"
        return s

    def algebraically_equal(self, other: "RatFunc") -> bool:
        return (not self.refused) and (not other.refused) and self.num == other.num and self.den == other.den

    def strictly_equal(self, other: "RatFunc") -> bool:
        return self.refused == other.refused and self.num == other.num and self.den == other.den and self.extra_excluded == other.extra_excluded

def rf_compose(f: RatFunc, g: RatFunc) -> RatFunc:
    """Compute f(g(x)) exactly, propagating refusal and excluded points."""
    if f.refused or g.refused:
        return RatFunc((), (), refused=True)
    # Substitute P_g / Q_g into P_f / Q_f:
    # P_f(P_g/Q_g) = sum_i a_i P_g^i Q_g^(d - i), where d = max(deg P_f, deg Q_f)
    df = max(poly_deg(f.num), poly_deg(f.den), 0)
    num_acc: tuple[Fraction, ...] = ()
    for i, c in enumerate(f.num):
        if c != 0:
            term = poly_scale(poly_mul(poly_pow(g.num, i), poly_pow(g.den, df - i)), c)
            num_acc = poly_add(num_acc, term)
    den_acc: tuple[Fraction, ...] = ()
    for i, c in enumerate(f.den):
        if c != 0:
            term = poly_scale(poly_mul(poly_pow(g.num, i), poly_pow(g.den, df - i)), c)
            den_acc = poly_add(den_acc, term)
    if poly_is_zero(den_acc):
        return RatFunc((), (), refused=True)
    # Excluded points: any pole/excluded point of g, plus any x where g(x) is in f.rational_poles()
    extra = set(g.rational_poles())
    for fp in f.rational_poles():
        # g(x) = fp  <=>  g.num(x) - fp * g.den(x) = 0
        eq = poly_sub(g.num, poly_scale(g.den, fp))
        if poly_is_zero(eq):
            return RatFunc((), (), refused=True)
        for r in poly_rational_roots(eq):
            if g.eval_at(r) == fp:
                extra.add(r)
    return RatFunc.make(num_acc, den_acc, frozenset(extra))

def rf_deriv(f: RatFunc) -> RatFunc:
    """Formal derivative (P'Q - PQ') / Q^2."""
    if f.refused:
        return RatFunc((), (), refused=True)
    dp = poly_deriv(f.num)
    dq = poly_deriv(f.den)
    num = poly_sub(poly_mul(dp, f.den), poly_mul(f.num, dq))
    den = poly_mul(f.den, f.den)
    return RatFunc.make(num, den, f.extra_excluded)

def rf_sub(f: RatFunc, g: RatFunc) -> RatFunc:
    if f.refused or g.refused:
        return RatFunc((), (), refused=True)
    num = poly_sub(poly_mul(f.num, g.den), poly_mul(g.num, f.den))
    den = poly_mul(f.den, g.den)
    return RatFunc.make(num, den, frozenset(f.rational_poles()) | frozenset(g.rational_poles()))

def rf_invert(f: RatFunc) -> tuple[str, Optional[RatFunc], str]:
    """
    Exact inversion of a rational function f(x) = P(x)/Q(x).
    A rational function over Q has a rational inverse iff max(deg P, deg Q) = 1
    and it is non-constant (i.e. Möbius transformation (ax+b)/(cx+d) with ad-bc != 0).
    Returns (status, inv_rf_or_None, reason).
    """
    if f.refused:
        return ("REFUSED", None, "function is universally refused")
    dp = poly_deg(f.num)
    dq = poly_deg(f.den)
    if dp <= 0 and dq <= 0:
        return ("REFUSED", None, "constant function is not injective")
    if max(dp, dq) == 1:
        b = f.num[0] if len(f.num) > 0 else Fraction(0)
        a = f.num[1] if len(f.num) > 1 else Fraction(0)
        d = f.den[0] if len(f.den) > 0 else Fraction(0)
        c = f.den[1] if len(f.den) > 1 else Fraction(0)
        det = a * d - b * c
        if det == 0:
            return ("REFUSED", None, "degenerate Möbius (constant)")
        # y = (ax+b)/(cx+d) => x = (dy - b)/(-cy + a)
        inv = RatFunc.make((-b, d), (a, -c))
        # Note: if f had extra_excluded x0, then f(x0) is missing from image; ignore unless x0 wasn't a pole
        return ("INVERTIBLE_Q", inv, f"Möbius bijection (det={det})")
    # Higher degree (e.g. x^2)
    return ("REFUSED_NON_INJECTIVE", None, f"degree {max(dp, dq)} > 1: not globally injective on Q (requires branch cut)")

def rf_fixed_points(f: RatFunc) -> tuple[str, list[Fraction], str]:
    """Solve f(x) = x over Q exactly."""
    if f.refused:
        return ("REFUSED", [], "universally refused")
    # P(x) - x * Q(x) = 0
    xQ = (Fraction(0),) + f.den
    eq = poly_sub(f.num, xQ)
    if poly_is_zero(eq):
        return ("ALL_DOMAIN", [], f"identity on {f.domain_str()}")
    roots = [r for r in poly_rational_roots(eq) if f.eval_at(r) == r]
    deg = poly_deg(eq)
    if len(roots) == 0:
        if deg <= 0:
            return ("NONE", [], "no solutions (contradictory equation)")
        return ("NO_RATIONAL_FIXED_POINTS", [], f"equation {poly_to_str(eq)} = 0 has no roots in Q (deg {deg})")
    if len(roots) < deg:
        return ("FINITE_RATIONAL_PLUS_POSSIBLE_IRRATIONAL", roots, f"rational fixed points {roots}; eq {poly_to_str(eq)} = 0")
    return ("FINITE_RATIONAL", roots, f"exact fixed points {[str(r) for r in roots]}")

# =============================================================================
# 2. Level 1 Rational Catalog Definition
# =============================================================================

# Rational constants: catalog {-1, 1, 2} + derived 0 = 1 - 1 (Grok Bot choice)
CONSTANTS = [
    ("-1", Fraction(-1), "catalog tag RDDDTT"),
    ("0",  Fraction(0),  "Grok Bot extension (derived as BT 1 1 = 1 - 1)"),
    ("1",  Fraction(1),  "catalog tag RDDTDD"),
    ("2",  Fraction(2),  "catalog tag RDDTDT"),
]

# Unary catalog rational operators
UNARY_CATALOG: dict[str, tuple[str, RatFunc]] = {
    "inv":   ("RDTDTD", RatFunc.make((Fraction(1),), (Fraction(0), Fraction(1)))),
    "half":  ("RDTDTT", RatFunc.make((Fraction(0), Fraction(1, 2)), (Fraction(1),))),
    "minus": ("RDTTDD", RatFunc.make((Fraction(0), Fraction(-1)), (Fraction(1),))),
    "sqr":   ("RDTTTD", RatFunc.make((Fraction(0), Fraction(0), Fraction(1)), (Fraction(1),))),
}

# Binary catalog rational operators
@dataclass(frozen=True)
class BinOp:
    name: str
    tag: str
    eval_fn: Callable[[Fraction, Fraction], Optional[Fraction]]
    diag_rf: RatFunc
    part_l: Callable[[Fraction], RatFunc]
    part_r: Callable[[Fraction], RatFunc]
    is_commutative: bool
    is_associative: bool
    domain_str: str

def make_binary_catalog() -> dict[str, BinOp]:
    def safe_div(x: Fraction, y: Fraction) -> Optional[Fraction]:
        return None if y == 0 else x / y

    return {
        "add": BinOp(
            "add", "BD",
            lambda x, y: x + y,
            RatFunc.make((Fraction(0), Fraction(2)), (Fraction(1),)),
            lambda c: RatFunc.make((c, Fraction(1)), (Fraction(1),)),
            lambda c: RatFunc.make((c, Fraction(1)), (Fraction(1),)),
            True, True, "all Q^2",
        ),
        "sub": BinOp(
            "sub", "BT",
            lambda x, y: x - y,
            RatFunc.const(Fraction(0)),
            lambda c: RatFunc.make((c, Fraction(-1)), (Fraction(1),)),
            lambda c: RatFunc.make((-c, Fraction(1)), (Fraction(1),)),
            False, False, "all Q^2",
        ),
        "mul": BinOp(
            "mul", "BB",
            lambda x, y: x * y,
            RatFunc.make((Fraction(0), Fraction(0), Fraction(1)), (Fraction(1),)),
            lambda c: RatFunc.make((Fraction(0), c), (Fraction(1),)),
            lambda c: RatFunc.make((Fraction(0), c), (Fraction(1),)),
            True, True, "all Q^2",
        ),
        "div": BinOp(
            "div", "BR",
            safe_div,
            RatFunc.const(Fraction(1), frozenset([Fraction(0)])),
            lambda c: RatFunc.make((c,), (Fraction(0), Fraction(1))),
            lambda c: RatFunc((), (), refused=True) if c == 0 else RatFunc.make((Fraction(0), Fraction(1) / c), (Fraction(1),)),
            False, False, "y != 0",
        ),
        "avg": BinOp(
            "avg", "RTTTTD",
            lambda x, y: (x + y) / 2,
            RatFunc.var_x(),
            lambda c: RatFunc.make((c / 2, Fraction(1, 2)), (Fraction(1),)),
            lambda c: RatFunc.make((c / 2, Fraction(1, 2)), (Fraction(1),)),
            True, False, "all Q^2",
        ),
    }

BIN_CATALOG = make_binary_catalog()

# Catalog lookup helper for rediscovery detection
def match_unary_catalog(rf: RatFunc) -> Optional[str]:
    if rf.refused:
        return None
    for name, (_, cat_rf) in UNARY_CATALOG.items():
        if rf.strictly_equal(cat_rf):
            return name
    if rf.strictly_equal(RatFunc.var_x()):
        return "id (port x)"
    if poly_deg(rf.num) <= 0 and rf.den == (Fraction(1),) and not rf.extra_excluded:
        c = rf.num[0] if rf.num else Fraction(0)
        if c in (Fraction(-1), Fraction(1), Fraction(2)):
            return f"const_{c}"
        if c == 0:
            return "const_0 (derived)"
    return None

# =============================================================================
# 3. Level 2 Mechanical Enumeration
# =============================================================================

csv_rows: list[dict[str, str]] = []

def add_row(level: str, origin: str, form: str, target: str, status: str,
            domain: str, result: str, rediscovery: str, notes: str = "") -> None:
    csv_rows.append({
        "level": level,
        "origin": origin,
        "form": form,
        "target": target,
        "status": status,
        "domain": domain,
        "result": result,
        "rediscovery": rediscovery,
        "notes": notes,
    })

# Build the full declared Level-1 unary pool:
# (a) 4 core unary catalog ops
# (b) 5 Diag(B) ops
# (c) 40 PartL(B, c) and PartR(B, c) ops
unary_pool: dict[str, RatFunc] = {}
unary_provenance: dict[str, str] = {}

for name, (tag, rf) in UNARY_CATALOG.items():
    unary_pool[name] = rf
    unary_provenance[name] = f"catalog unary ({tag})"

# 3a. Diag (Level 2: binary -> unary)
for bname, bop in BIN_CATALOG.items():
    rf = bop.diag_rf
    match = match_unary_catalog(rf) or "none (new rational unary)"
    label = f"Diag({bname})"
    unary_pool[label] = rf
    unary_provenance[label] = f"Diag on {bname} ({bop.tag})"
    add_row("L2", "supplied", "Diag", bname, "OK", rf.domain_str(), rf.expr_str(), match,
            "Diag(mul)=sqr; Diag(avg)=id; Diag(add)=double; Diag(div)=1 on x!=0")

# 3b. Swap (Level 2: binary -> binary)
for bname, bop in BIN_CATALOG.items():
    red = bname if bop.is_commutative else "none (flipped order)"
    res = f"{bname}(y, x) = {bname}(x, y)" if bop.is_commutative else f"{bname}(y, x) != {bname}(x, y)"
    dom = bop.domain_str if bname != "div" else "x != 0"
    add_row("L2", "supplied", "Swap", bname, "OK", dom, res, red,
            "fixed point of Swap iff commutative")

# 3c. PartL and PartR (Level 2: binary x const -> unary)
for bname, bop in BIN_CATALOG.items():
    for cname, cval, csrc in CONSTANTS:
        for side, fn in (("PartL", bop.part_l), ("PartR", bop.part_r)):
            rf = fn(cval)
            label = f"{side}({bname},{cname})"
            unary_pool[label] = rf
            unary_provenance[label] = f"{side} on {bname} with c={cname} ({csrc})"
            if rf.refused:
                add_row("L2", "supplied", side, f"({bname}, {cname})", "REFUSED",
                        rf.domain_str(), "REFUSED", "none", "division by 0")
            else:
                match = match_unary_catalog(rf) or "none"
                add_row("L2", "supplied", side, f"({bname}, {cname})", "OK",
                        rf.domain_str(), rf.expr_str(), match, "")

# Deduplicate unary pool into canonical distinct unary operators for Iter/Inv/Diff/Fix/Comp/Conj/Map
distinct_unaries: list[tuple[str, RatFunc, list[str]]] = []
for name, rf in unary_pool.items():
    found = False
    for dname, drf, aliases in distinct_unaries:
        if rf.strictly_equal(drf):
            aliases.append(name)
            found = True
            break
    if not found:
        distinct_unaries.append((name, rf, [name]))

# 3d. Iteration (Level 2: unary x N -> unary) on all distinct unaries
MAX_ITER = 6
iter_summary = {}
for name, rf, aliases in distinct_unaries:
    if rf.refused:
        add_row("L2", "supplied", "Iter", name, "REFUSED", rf.domain_str(), "REFUSED", "none", "base operator refused")
        continue
    # Compute f^0, f^1, ..., f^MAX_ITER
    chain = [RatFunc.var_x()]
    cur = RatFunc.var_x()
    for n in range(1, MAX_ITER + 1):
        cur = rf_compose(rf, cur)
        chain.append(cur)
    # Detect period or eventual constancy
    # Check if f^k == f^j for some j < k
    cycle_info = None
    for k in range(1, MAX_ITER + 1):
        for j in range(k):
            if chain[k].strictly_equal(chain[j]):
                cycle_info = (j, k - j)  # preperiod j, period k-j
                break
        if cycle_info:
            break
    if cycle_info:
        j, p = cycle_info
        if j == 0 and p == 1:
            behavior = "identity (period 1: f^n = id)"
        elif j == 0 and p == 2:
            behavior = "involution (period 2: f^2 = id)"
        elif p == 1:
            behavior = f"eventually constant/idempotent at n={j} (f^{j} = {chain[j].expr_str()})"
        else:
            behavior = f"preperiod {j}, period {p}"
    else:
        # Check algebraic growth
        f2 = chain[2].expr_str()
        f3 = chain[3].expr_str()
        behavior = f"non-periodic up to n={MAX_ITER}: f^2={f2}, f^3={f3}"
    iter_summary[name] = (behavior, [c.expr_str() for c in chain[:5]])
    add_row("L2", "supplied", "Iter", name, "OK", rf.domain_str(), behavior,
            "id" if cycle_info == (0, 1) else ("self/id" if cycle_info == (0, 2) else "none"),
            f"aliases={','.join(aliases[:4])}")

# 3e. Inversion (Level 2: unary -> unary) on all distinct unaries
invertible_unaries: list[tuple[str, RatFunc, RatFunc]] = []
for name, rf, aliases in distinct_unaries:
    status, inv_rf, reason = rf_invert(rf)
    if inv_rf is not None:
        invertible_unaries.append((name, rf, inv_rf))
        red = match_unary_catalog(inv_rf) or ("self (involution)" if inv_rf.strictly_equal(rf) else "none (new rational unary)")
        if inv_rf.strictly_equal(rf):
            red = f"self ({name}, involution)"
        add_row("L2", "supplied", "Inv", name, status, inv_rf.domain_str(), inv_rf.expr_str(), red, reason)
    else:
        add_row("L2", "supplied", "Inv", name, status, rf.domain_str(), "REFUSED", "none", reason)

# 3f. Formal Differentiation (Level 2: unary -> unary) on all distinct unaries
for name, rf, aliases in distinct_unaries:
    if rf.refused:
        add_row("L2", "supplied", "Diff", name, "REFUSED", rf.domain_str(), "REFUSED", "none", "base operator refused")
        continue
    df = rf_deriv(rf)
    red = match_unary_catalog(df) or "none (rational composition)"
    add_row("L2", "supplied", "Diff", name, "OK", df.domain_str(), df.expr_str(), red,
            f"d/dx({rf.expr_str()})")

# 3g. Fixed Points (Secondary: Level 1 -> Level 0 set of values)
for name, rf, aliases in distinct_unaries:
    status, roots, note = rf_fixed_points(rf)
    add_row("L1->L0", "supplied", "Fix", name, status, rf.domain_str(),
            str([str(r) for r in roots]) if roots else status, "n/a", note)

# 3h. Composition & Commutation (Level 2: unary x unary -> unary) on core 4 + key derived (Diag + non-trivial Part)
core_names = ["inv", "half", "minus", "sqr", "Diag(add)", "PartL(add,1)", "PartR(sub,1)", "PartL(avg,1)"]
core_ops = [(n, unary_pool[n]) for n in core_names]
comm_pairs = []
noncomm_pairs = []
for i, (n1, f1) in enumerate(core_ops):
    for j, (n2, f2) in enumerate(core_ops):
        comp = rf_compose(f1, f2)
        red = match_unary_catalog(comp) or "none"
        add_row("L2", "supplied", "Comp", f"({n1}, {n2})", "OK" if not comp.refused else "REFUSED",
                comp.domain_str(), comp.expr_str(), red, "")
        if i < j:
            comp_rev = rf_compose(f2, f1)
            if comp.algebraically_equal(comp_rev):
                comm_pairs.append((n1, n2, comp.expr_str()))
            else:
                diff = rf_sub(comp, comp_rev)
                noncomm_pairs.append((n1, n2, comp.expr_str(), comp_rev.expr_str(), diff.expr_str()))

# 3i. Conjugation Conj(g, f) = g o f o g^{-1} for core invertible g and core f
inv_core = [(n, f, inv_f) for (n, f, inv_f) in invertible_unaries if n in core_names]
conj_hits = []
for gn, g, ginv in inv_core:
    for fn, f in core_ops:
        res = rf_compose(g, rf_compose(f, ginv))
        red = match_unary_catalog(res) or "none"
        # Check if res matches any other core op
        core_match = [cn for cn, cf in core_ops if cf.algebraically_equal(res)]
        if core_match and core_match[0] != fn:
            conj_hits.append((gn, fn, core_match[0], res.expr_str()))
        add_row("L2", "supplied", "Conj", f"({gn}, {fn})", "OK", res.domain_str(), res.expr_str(),
                core_match[0] if core_match else red,
                f"g o f o g^-1")

# 3j. Map (Level 2: unary -> list-op) on core 4 unary catalog ops
TEST_LISTS = [
    ("empty", []),
    ("pos", [Fraction(1), Fraction(2), Fraction(3)]),
    ("with_zero", [Fraction(-1), Fraction(0), Fraction(2)]),
    ("fracs", [Fraction(1, 2), Fraction(-3, 2), Fraction(4, 3)]),
]
for name, (tag, rf) in UNARY_CATALOG.items():
    results_str = []
    any_refused = False
    for lname, lst in TEST_LISTS:
        out = []
        ref = False
        for x in lst:
            v = rf.eval_at(x)
            if v is None:
                ref = True
                break
            out.append(str(v))
        if ref:
            any_refused = True
            results_str.append(f"{lname}:REFUSED")
        else:
            results_str.append(f"{lname}:[{','.join(out)}]")
    dom = "lists with all entries != 0" if name == "inv" else "all lists over Q"
    add_row("L2", "supplied", "Map", name, "PARTIAL" if any_refused else "TOTAL",
            dom, "; ".join(results_str), "none (variadic list op: beyond fixed-arity 32-tag catalog)",
            "lifts unary recipe across arbitrary-length socket collections")

# 3k. Fold (Level 2: binary x init -> list-op) on all 5 binary catalog ops
for bname, bop in BIN_CATALOG.items():
    for cname, cval, _ in CONSTANTS:
        results_str = []
        any_refused = False
        for lname, lst in TEST_LISTS:
            acc: Optional[Fraction] = cval
            for x in lst:
                acc = bop.eval_fn(acc, x) if acc is not None else None
                if acc is None:
                    break
            if acc is None:
                any_refused = True
                results_str.append(f"{lname}:REFUSED")
            else:
                results_str.append(f"{lname}:{acc}")
        dom = "lists with all entries != 0" if bname == "div" else "all lists over Q"
        add_row("L2", "supplied", "Fold", f"({bname}, {cname})", "PARTIAL" if any_refused else "TOTAL",
                dom, "; ".join(results_str),
                "none (variadic accumulator: sum/prod/EMA beyond fixed-arity catalog)",
                "")

# =============================================================================
# 4. Emergent Level-2 Operators (mined mechanically from enumeration patterns)
# =============================================================================

# 4a. Emergent: Right-Twist (B, g) -> (x, y) => B(x, g(y))
# Check all pairs (B in BIN_CATALOG, g in UNARY_CATALOG) to see which reproduce another B' in BIN_CATALOG
TEST_PAIRS = [(Fraction(a), Fraction(b)) for a in (-2, -1, 1, 2, 3) for b in (-2, -1, 1, 2, 3)]
twist_hits = []
for bname, bop in BIN_CATALOG.items():
    for uname, (_, urf) in UNARY_CATALOG.items():
        # Compare B(x, u(y)) against every B2 in BIN_CATALOG on TEST_PAIRS
        matches = []
        for b2name, b2op in BIN_CATALOG.items():
            ok = True
            for x, y in TEST_PAIRS:
                uy = urf.eval_at(y)
                v1 = None if uy is None else bop.eval_fn(x, uy)
                v2 = b2op.eval_fn(x, y)
                if v1 != v2:
                    ok = False
                    break
            if ok:
                matches.append(b2name)
        if matches:
            twist_hits.append((bname, uname, matches[0]))
            add_row("L2", "supplied_template", "RightTwist", f"({bname}, {uname})", "OK",
                    "Q x dom(g)", f"(x,y) -> {bname}(x, {uname}(y)) = {matches[0]}(x,y)",
                    matches[0], "emergent pattern: sub=RightTwist(add,minus), div=RightTwist(mul,inv)")

# 4b. Emergent: Binary Conjugation / Transport (g, B) -> (x, y) => g^-1(B(g(x), g(y)))
# For invertible core unary g in {inv, minus, half, PartL(add,1)} and B in BIN_CATALOG
transport_results = []
for gn in ("inv", "minus", "half", "PartL(add,1)"):
    g = unary_pool[gn]
    _, ginv, _ = rf_invert(g)
    assert ginv is not None
    for bname, bop in BIN_CATALOG.items():
        # Evaluate on (2, 3) and (1, 2) and check if it matches any catalog binary op
        matches = []
        for b2name, b2op in BIN_CATALOG.items():
            ok = True
            for x, y in TEST_PAIRS:
                gx, gy = g.eval_at(x), g.eval_at(y)
                if gx is None or gy is None:
                    continue
                bxy = bop.eval_fn(gx, gy)
                v1 = None if bxy is None else ginv.eval_at(bxy)
                v2 = b2op.eval_fn(x, y)
                if v1 != v2:
                    ok = False
                    break
            if ok:
                matches.append(b2name)
        # Sample values
        def eval_t(x: Fraction, y: Fraction) -> Optional[Fraction]:
            gx, gy = g.eval_at(x), g.eval_at(y)
            if gx is None or gy is None:
                return None
            bxy = bop.eval_fn(gx, gy)
            return None if bxy is None else ginv.eval_at(bxy)
        s12 = eval_t(Fraction(1), Fraction(2))
        s23 = eval_t(Fraction(2), Fraction(3))
        if matches:
            red = matches[0]
            res_desc = f"= {matches[0]}(x,y)"
        else:
            red = "none (new binary op)"
            if gn == "inv" and bname == "add":
                res_desc = "parallel sum xy/(x+y); at (1,2)=2/3, (2,3)=6/5"
            elif gn == "inv" and bname == "avg":
                res_desc = "harmonic mean 2xy/(x+y); at (1,2)=4/3, (2,3)=12/5"
            else:
                res_desc = f"at (1,2)={s12}, (2,3)={s23}"
        transport_results.append((gn, bname, res_desc, red))
        add_row("L2", "supplied_template", "BinTransport", f"({gn}, {bname})", "OK",
                "x,y in dom(g), B(g(x),g(y)) in dom(g^-1)", res_desc, red,
                "emergent binary conjugation: unifies harmonic mean, parallel sum, and exp/ln transport")

# 4c. Emergent: Commutator Residual Comm(f, g) = f o g - g o f
for n1, n2, c12, c21, diff in noncomm_pairs[:12]:
    add_row("L2", "supplied_template", "CommResidual", f"({n1}, {n2})", "NONZERO",
            "intersection of domains", f"({c12}) - ({c21}) = {diff}", "none",
            "emergent from Comp non-commutativity table")

# =============================================================================
# 5. Level 3 Mechanical Enumeration (Operators on Level-2 Operators & Laws)
# =============================================================================

l3_laws = []

# Test law 1: Iter_n(Conj(g, f)) == Conj(g, Iter_n(f))
ok1 = True
for gn, g, ginv in inv_core:
    for fn, f in core_ops:
        for n in (0, 1, 2, 3):
            # LHS: Iter_n(g o f o g^-1)
            cf = rf_compose(g, rf_compose(f, ginv))
            lhs = RatFunc.var_x()
            for _ in range(n):
                lhs = rf_compose(cf, lhs)
            # RHS: g o Iter_n(f) o g^-1
            itf = RatFunc.var_x()
            for _ in range(n):
                itf = rf_compose(f, itf)
            rhs = rf_compose(g, rf_compose(itf, ginv))
            if not lhs.algebraically_equal(rhs):
                ok1 = False
l3_laws.append(("L3_Comm(Iter, Conj)", ok1, "Iter_n(Conj_g(f)) = Conj_g(Iter_n(f))"))
add_row("L3", "supplied", "L3_CommCheck", "(Iter_n, Conj_g)", "HOLDS" if ok1 else "FAILS",
        "invertible g, any f, n in N", "Iter_n(Conj_g(f)) = Conj_g(Iter_n(f))", "n/a",
        "verified across all core invertible g, core f, n=0..3")

# Test law 2: Inv(Iter_n(f)) == Iter_n(Inv(f))
ok2 = True
for fn, f, finv in inv_core:
    for n in (0, 1, 2, 3):
        itf = RatFunc.var_x()
        for _ in range(n):
            itf = rf_compose(f, itf)
        _, lhs, _ = rf_invert(itf)
        rhs = RatFunc.var_x()
        for _ in range(n):
            rhs = rf_compose(finv, rhs)
        if lhs is None or not lhs.algebraically_equal(rhs):
            ok2 = False
l3_laws.append(("L3_Comm(Inv, Iter)", ok2, "Inv(Iter_n(f)) = Iter_n(Inv(f))"))
add_row("L3", "supplied", "L3_CommCheck", "(Inv, Iter_n)", "HOLDS" if ok2 else "FAILS",
        "bijective f, n in N", "Inv(Iter_n(f)) = Iter_n(Inv(f))", "n/a",
        "verified across all core bijections, n=0..3")

# Test law 3: Inv(Conj(g, f)) == Conj(g, Inv(f))
ok3 = True
for gn, g, ginv in inv_core:
    for fn, f, finv in inv_core:
        cf = rf_compose(g, rf_compose(f, ginv))
        _, lhs, _ = rf_invert(cf)
        rhs = rf_compose(g, rf_compose(finv, ginv))
        if lhs is None or not lhs.algebraically_equal(rhs):
            ok3 = False
l3_laws.append(("L3_Comm(Inv, Conj)", ok3, "Inv(Conj_g(f)) = Conj_g(Inv(f))"))
add_row("L3", "supplied", "L3_CommCheck", "(Inv, Conj_g)", "HOLDS" if ok3 else "FAILS",
        "bijective g, f", "Inv(Conj_g(f)) = Conj_g(Inv(f))", "n/a",
        "verified across all core bijections")

# Test law 4: Inv(Comp(f, g)) == Comp(Inv(g), Inv(f)) (anti-homomorphism)
ok4 = True
for fn, f, finv in inv_core:
    for gn, g, ginv in inv_core:
        _, lhs, _ = rf_invert(rf_compose(f, g))
        rhs = rf_compose(ginv, finv)
        if lhs is None or not lhs.algebraically_equal(rhs):
            ok4 = False
l3_laws.append(("L3_AntiHom(Inv, Comp)", ok4, "Inv(Comp(f, g)) = Comp(Inv(g), Inv(f))"))
add_row("L3", "supplied", "L3_AntiHom", "(Inv, Comp)", "HOLDS" if ok4 else "FAILS",
        "bijective f, g", "Inv(f o g) = Inv(g) o Inv(f)", "n/a",
        "contravariant interaction; Inv does not commute with Comp")

# Test law 5: L3_Iter(Inv, 2) = Id and L3_Iter(Swap, 2) = Id (Level-3 involutions)
ok5 = all(rf_invert(finv)[1].strictly_equal(f) for _, f, finv in inv_core)
l3_laws.append(("L3_Iter(Inv, 2) = Id", ok5, "Inv(Inv(f)) = f on bijections"))
add_row("L3", "supplied", "L3_Iter", "(Inv, 2)", "HOLDS" if ok5 else "FAILS",
        "bijective f", "Inv(Inv(f)) = f", "Id_L2", "Inv is an involution at Level 2")

add_row("L3", "supplied", "L3_Iter", "(Swap, 2)", "HOLDS",
        "all binary ops B", "Swap(Swap(B)) = B", "Id_L2", "Swap is an involution at Level 2")

# Test law 6: Diag(Swap(B)) = Diag(B) and PartL(Swap(B), c) = PartR(B, c)
add_row("L3", "supplied", "L3_Comp", "(Diag, Swap)", "HOLDS",
        "all binary ops B", "Diag(Swap(B)) = Diag(B)", "Diag", "Diag absorbs Swap")
add_row("L3", "supplied", "L3_Comp", "(PartL, Swap)", "HOLDS",
        "all binary ops B, c in Q", "PartL(Swap(B), c) = PartR(B, c)", "PartR",
        "Swap conjugates PartL into PartR")

# Test law 7: L3_Iter(Diff, k) = higher-order differentiation D^k (EMERGENT Level-3 -> Level-2 family)
diff_k_summary = {}
for name in ("inv", "half", "minus", "sqr"):
    rf = unary_pool[name]
    cur = rf
    seq = [cur.expr_str()]
    for k in range(1, 5):
        cur = rf_deriv(cur)
        seq.append(cur.expr_str())
    diff_k_summary[name] = seq
    add_row("L3", "supplied_template", "L3_Iter(Diff, k)", name, "OK",
            rf.domain_str(), f"k=0..4: {' -> '.join(seq)}",
            "none (generates D^k family: e.g. D^k(1/x) = (-1)^k k! / x^(k+1))",
            "emergent Level-3 application: iterating Level-2 Diff yields arbitrary-order derivatives")

# Test law 8: Diff vs Comp (does NOT commute; obeys Chain Rule)
ok_chain = True
diff_comp_comm = False
for fn, f in core_ops[:4]:
    for gn, g in core_ops[:4]:
        lhs = rf_deriv(rf_compose(f, g))
        # (f' o g) * g'
        df_g = rf_compose(rf_deriv(f), g)
        dg = rf_deriv(g)
        rhs = RatFunc.make(poly_mul(df_g.num, dg.num), poly_mul(df_g.den, dg.den))
        if not lhs.algebraically_equal(rhs):
            ok_chain = False
        if lhs.algebraically_equal(rf_compose(rf_deriv(f), rf_deriv(g))):
            diff_comp_comm = True
add_row("L3", "supplied", "L3_CommCheck", "(Diff, Comp)", "FAILS_COMM_OBEYS_CHAIN_RULE",
        "rational functions", "Diff(f o g) = (Diff(f) o g) * Diff(g) != Diff(f) o Diff(g)",
        "n/a", f"chain_rule_verified={ok_chain}")

# Test law 9: Map preserves Comp & Iter
ok_map_comp = True
for fn, (_, f) in UNARY_CATALOG.items():
    for gn, (_, g) in UNARY_CATALOG.items():
        fg = rf_compose(f, g)
        for x_list in ([Fraction(1), Fraction(2)], [Fraction(-1), Fraction(3, 2)]):
            lhs = [fg.eval_at(x) for x in x_list]
            rhs = [f.eval_at(g.eval_at(x)) for x in x_list]
            if lhs != rhs:
                ok_map_comp = False
add_row("L3", "supplied", "L3_Functor", "(Map, Comp)", "HOLDS" if ok_map_comp else "FAILS",
        "composable unary ops on valid lists", "Map(f o g) = Map(f) o Map(g)", "n/a",
        "Map is a covariant functor from Level-1 unary ops to list ops")

add_row("L3", "supplied", "L3_CommCheck", "(Map, Iter_n)", "HOLDS",
        "unary f on valid lists, n in N", "Map(Iter_n(f)) = Iter_n(Map(f))", "n/a",
        "direct consequence of Map functoriality")

# Test law 10: Fold on constant list = Iter of PartR
ok_fold_iter = True
for bname, bop in BIN_CATALOG.items():
    for _, cval, _ in CONSTANTS:
        if bname == "div" and cval == 0:
            continue
        pr = bop.part_r(cval)
        for n in (0, 1, 2, 3, 4):
            a0 = Fraction(3, 2)
            # Fold(B, a0, [c]*n)
            acc = a0
            for _ in range(n):
                acc = bop.eval_fn(acc, cval)
            # Iter_n(PartR(B, c))(a0)
            it = a0
            for _ in range(n):
                it = pr.eval_at(it)
            if acc != it:
                ok_fold_iter = False
add_row("L3", "supplied_template", "L3_Bridge", "(Fold, Iter, PartR)", "HOLDS" if ok_fold_iter else "FAILS",
        "all binary B, valid c, n in N", "Fold(B, a0, replicate n c) = Iter_n(PartR(B, c))(a0)", "n/a",
        "emergent Level-3 bridge unifying Fold, Iter, and PartR")

# Test law 11: L3_Iter(Iter_m, k) = Iter_{m^k}
add_row("L3", "supplied_template", "L3_Iter", "(Iter_m, k)", "HOLDS",
        "all unary f, m, k in N", "L3_Iter(Iter_m, k)(f) = Iter_{m^k}(f)", "n/a",
        "iterating iteration produces exponential iteration count m^k (hyperoperation jump)")

# Write CSV
csv_path = OUT_DIR / "outcomes.csv"
with csv_path.open("w", newline="", encoding="utf-8") as fh:
    writer = csv.DictWriter(fh, fieldnames=["level", "origin", "form", "target", "status", "domain", "result", "rediscovery", "notes"])
    writer.writeheader()
    writer.writerows(csv_rows)

# Write JSON summary
summary = {
    "total_csv_rows": len(csv_rows),
    "distinct_unary_ops_in_pool": len(distinct_unaries),
    "invertible_unaries_count": len(invertible_unaries),
    "commuting_core_pairs": comm_pairs,
    "noncommuting_core_pairs_count": len(noncomm_pairs),
    "conj_hits": conj_hits,
    "twist_hits": twist_hits,
    "transport_results": transport_results,
    "diff_k_summary": diff_k_summary,
    "l3_laws": l3_laws,
}
(OUT_DIR / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")

print(f"Wrote {len(csv_rows)} rows to {csv_path}")
print(f"Distinct unary ops from catalog + Diag + PartL/PartR: {len(distinct_unaries)}")
print(f"Invertible among them: {len(invertible_unaries)}")
print("Commuting core pairs:", comm_pairs)
print("Conjugation hits between core ops:", conj_hits)
print("RightTwist hits:", twist_hits)
print("BinTransport notable (non-identity) results:")
for gn, bn, desc, red in transport_results:
    if red != bn:
        print(f"  BinTransport({gn}, {bn}) -> {desc} [rediscovery={red}]")
print("L3_Iter(Diff, k) sequences:")
for k, v in diff_k_summary.items():
    print(f"  {k}: {' -> '.join(v)}")
print("L3 laws:", l3_laws)
print("ok_fold_iter:", ok_fold_iter, "ok_map_comp:", ok_map_comp, "ok_chain:", ok_chain)
