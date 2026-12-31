#!/usr/bin/env python3
"""Exact closure-rule theory and syntax-driven shape predictor for the
differential-dilation class DD(q, K):
    sum_{i <= r, j <= s} A_{ij}(x) D^i S_q^j f = B(x),   A_{ij}, B in K = Q[x, e^{rho*x}].
"""
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Set, Tuple, List

@dataclass
class DDProfile:
    q_primary: Fraction
    q_bases: Set[Fraction] = field(default_factory=set)
    exp_rate: Fraction = Fraction(0, 1)
    r: int = 0          # max derivative order D^i
    s: int = 1          # max dilation order S_q^j
    dx: int = 0         # max polynomial x-degree of A_{ij}, B
    de: int = 1         # max exponential degree in e^{exp_rate * x}
    is_homog: bool = True
    is_ogf: bool = False
    gamma_beta: Fraction = Fraction(0, 1)
    exp_refined: bool = False  # True if exponential ring had to be refined to e^{q*rho*x}
    notes: List[str] = field(default_factory=list)

    def dd_class(self) -> str:
        if self.gamma_beta != 0:
            return "DD_gamma_gauge"
        if len(self.q_bases) >= 2:
            return "DD_multi_base"
        if self.exp_refined:
            return "DD_refined_exp"
        return "DD_single_q"

def _parse_q(tok: str) -> Fraction:
    s = tok.split("_", 1)[1]
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)

def _commensurate(a: Fraction, q: Fraction) -> bool:
    if a == q or a * q == 1 or a == 1:
        return True
    for k in range(-4, 5):
        if k > 0 and q**k == a:
            return True
        if k < 0 and (Fraction(1, 1) / q)**(-k) == a:
            return True
    return False

def _apply_D_elim(p: DDProfile) -> None:
    """Apply the general derivative-closure elimination rule (DERIVATIVE_CLOSURE.md):
    For f = a S_q f + b with nonconstant a, g = f' satisfies
        g = d/dx[ b + (a/a')(g - q a S_q g - b') ].
    """
    if p.r == 0 and p.s == 1 and p.is_homog and p.dx == 0:
        p.r = 1
        p.notes.append("D:elim(homog,dx=0)=>r=1")
    elif p.r == 0 and p.s == 1 and not p.is_homog:
        p.r = 1
        p.dx += 2  # Takagi: x^2 -> x^4 from quotient-rule clearing of x^2 a'
        p.notes.append("D:elim(inhomog)=>r=1,dx+=2")
    else:
        p.r += 1
        p.dx += 1
        p.notes.append("D:elim(general)=>r+=1,dx+=1")

def seed_profile(seed: str) -> DDProfile:
    if seed == "cantor_egf":
        return DDProfile(q_primary=Fraction(1, 3), q_bases={Fraction(1, 3)},
                         exp_rate=Fraction(2, 3), r=0, s=1, dx=0, de=1,
                         is_homog=True, is_ogf=False)
    if seed == "cantor_ogf":
        return DDProfile(q_primary=Fraction(1, 3), q_bases={Fraction(1, 3)},
                         exp_rate=Fraction(2, 3), r=0, s=1, dx=0, de=1,
                         is_homog=True, is_ogf=True)
    if seed == "takagi_egf":
        return DDProfile(q_primary=Fraction(1, 2), q_bases={Fraction(1, 2)},
                         exp_rate=Fraction(1, 2), r=0, s=1, dx=2, de=2,
                         is_homog=False, is_ogf=False)
    if seed == "takagi_ogf":
        return DDProfile(q_primary=Fraction(1, 2), q_bases={Fraction(1, 2)},
                         exp_rate=Fraction(1, 2), r=0, s=1, dx=2, de=2,
                         is_homog=False, is_ogf=True)
    raise ValueError(f"Not a fractal seed: {seed}")

def apply_op(p: DDProfile, op: str) -> DDProfile:
    """Exact pushforward of DDProfile under one atomic operator, using exact Borel
    conjugation when p.is_ogf is True."""
    out = DDProfile(
        q_primary=p.q_primary, q_bases=set(p.q_bases), exp_rate=p.exp_rate,
        r=p.r, s=p.s, dx=p.dx, de=p.de, is_homog=p.is_homog, is_ogf=p.is_ogf,
        gamma_beta=p.gamma_beta, exp_refined=p.exp_refined, notes=list(p.notes),
    )

    # Exact Borel conjugation for OGFs:
    # B[Mx F] = J f;  B[J F] = H(J f);  B[D F] = D(x D f);  B[S_a F] = S_a f;  B[H F] = H f
    if out.is_ogf:
        if op == "Mx":
            out.r += 1
            out.notes.append("OGF-Borel:B[Mx]=J=>r+=1")
            return out
        if op == "J":
            out.r += 2
            out.dx += 1
            out.notes.append("OGF-Borel:B[J]=H*J=>r+=2,dx+=1")
            return out
        if op == "J2":
            out.r += 4
            out.dx += 2
            out.notes.append("OGF-Borel:B[J2]=(H*J)^2=>r+=4,dx+=2")
            return out
        if op == "D":
            _apply_D_elim(out)
            _apply_D_elim(out)
            out.dx += 1
            out.notes.append("OGF-Borel:B[D]=D*x*D=>2x D-elim")
            return out
        # S_a, H, Jq_a, J12, J13 fall through to EGF rules (S_a and H commute with Borel!)

    if op == "J":
        out.r += 1
        out.notes.append("J:f=Dg=>r+=1")
    elif op == "J2":
        out.r += 2
        out.notes.append("J2:f=D^2g=>r+=2")
    elif op == "H":
        out.r += 1
        out.dx += 1
        out.notes.append("H:f=xDg=>r+=1,dx+=1")
    elif op == "Mx":
        out.dx += 1
        out.notes.append("Mx:f=g/x=>dx+=1")
    elif op.startswith("S_"):
        a = _parse_q(op)
        out.exp_rate = out.exp_rate * a
        out.notes.append(f"S_{a}:rate*={a}")
    elif op == "D":
        _apply_D_elim(out)
    elif op.startswith("Jq_"):
        a = _parse_q(op)
        out.s += 1
        if not _commensurate(a, out.q_primary):
            out.q_bases.add(a)
        if not out.is_homog:
            out.dx += 1
        out.notes.append(f"Jq_{a}:s+=1")
    elif op == "J12":
        out.gamma_beta += Fraction(1, 2)
        out.notes.append("J12:gamma_beta+=1/2")
    elif op == "J13":
        out.gamma_beta += Fraction(1, 3)
        out.notes.append("J13:gamma_beta+=1/3")
    else:
        raise ValueError(f"Unknown op: {op}")
    return out

def apply_fix(p: DDProfile, inner: str) -> DDProfile:
    """Exact pushforward of Fix(f; A): (I - A) g = f."""
    out = DDProfile(
        q_primary=p.q_primary, q_bases=set(p.q_bases), exp_rate=p.exp_rate,
        r=p.r, s=p.s, dx=p.dx, de=p.de, is_homog=p.is_homog, is_ogf=p.is_ogf,
        gamma_beta=p.gamma_beta, exp_refined=p.exp_refined, notes=list(p.notes),
    )
    # On OGFs, B[Fix(F; Mx)] = Fix(B[F]; J)!
    if out.is_ogf and inner == "Mx":
        _apply_D_elim(out)
        out.r += 1
        out.notes.append("OGF-Borel:Fix(Mx)=Fix(J)=>D-elim+r+=1")
        return out

    if inner == "Mx":
        out.dx += 1
        out.notes.append("Fix(Mx):f=(1-x)g=>dx+=1")
    elif inner == "J":
        # (D - I)g = D f => first eliminate f -> D f, then substitute D f = (D - I)g!
        _apply_D_elim(out)
        out.r += 1
        out.notes.append("Fix(J):(D-I)g=Df=>D-elim+r+=1")
    elif inner == "J2":
        _apply_D_elim(out)
        _apply_D_elim(out)
        out.r += 2
        out.notes.append("Fix(J2):(D^2-I)g=D^2f=>2x D-elim+r+=2")
    elif inner.startswith("Jq_"):
        a = _parse_q(inner.split("∘")[0])
        if not _commensurate(a, out.q_primary):
            out.q_bases.add(a)
        else:
            # Eliminating f from (I - q S_q)f = (I - q S_q - (1-q)x)g dilates a(x) -> a(q x)!
            out.exp_rate = out.exp_rate * out.q_primary
            out.exp_refined = True
            out.de = out.de * int(Fraction(1, 1) / out.q_primary)
        out.s += 1
        out.dx += 1
        out.notes.append(f"Fix({inner}):s+=1,dx+=1,exp_refined={out.exp_refined}")
    elif inner.startswith("J∘S_"):
        a = _parse_q(inner.split("∘")[1])
        if not _commensurate(a, out.q_primary):
            out.q_bases.add(a)
        _apply_D_elim(out)
        out.r += 1
        out.s += 1
        out.notes.append(f"Fix({inner}):D-elim+r+=1,s+=1")
    elif inner.startswith("Mx∘S_"):
        a = _parse_q(inner.split("∘")[1])
        if not _commensurate(a, out.q_primary):
            out.q_bases.add(a)
        out.s += 1
        out.dx += 1
        out.notes.append(f"Fix({inner}):s+=1,dx+=1")
    elif inner == "H∘J":
        _apply_D_elim(out)
        out.r += 2
        out.dx += 1
        out.notes.append("Fix(H∘J):D-elim+r+=2,dx+=1")
    else:
        out.r += 2
        out.s += 1
        out.dx += 1
        out.notes.append(f"Fix({inner}):general")
    return out

def predict_dd(word: str) -> DDProfile:
    if word in ("cantor_egf", "cantor_ogf", "takagi_egf", "takagi_ogf"):
        return seed_profile(word)
    if word.startswith("Fix(") and word.endswith(")"):
        inner = word[4:-1]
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
        base_w = inner[:split_idx].strip()
        op_w = inner[split_idx + 1:].strip()
        return apply_fix(predict_dd(base_w), op_w)
    lp = word.index("(")
    op = word[:lp]
    arg = word[lp + 1:-1]
    return apply_op(predict_dd(arg), op)
