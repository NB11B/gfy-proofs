# Modular Bridge Past Genus Zero: Elliptic Function Fields, $X_0(11)$, and $X_0(15)$ (`GENUS_ONE.md`)

**Workspace:** `/workspace/research/genus-one/`  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact integers, fractions, and symbolic expressions only — zero decimals. Every claim is labeled `[proved]`, `[computed-exact]`, `[literature: …]`, `[paper]`, `[conjecture]`, or `[interpretation]`.

---

## 1. Executive Summary: The Genus-$0 	o 1$ Wall and Its Replacement Structure

For levels $N in {1, 2, 3, 4, 5, 7}$, the modular curve $X_0(N)$ has genus $g = 0$, so its function field is $mathbb{Q}(t_N)$ for a single Hauptmodul $t_N$, and modular/quasimodular forms satisfy linear Fuchsian ODEs in the genus-$0$ Ore algebra $mathbb{Q}(t_N)langle partial_{t_N} angle$ (hypergeometric for $N in {1,2,3,4}$, Heun with $4$ singular points for $N in {5,7}$).

At **level $11$**, $X_0(11)$ has **genus $g = 1$**, so **no Hauptmodul exists** (`[literature: Shimura / Cremona]`): no single modular function generates $mathbb{Q}(X_0(11))$.

### What Replaces the Single-Parameter Picture
The single-parameter genus-$0$ Ore algebra $mathbb{Q}(t)langle partial_t angle$ is replaced by the **elliptic-curve Ore algebra**
$$Klangle delta_E angle, qquad K = mathbb{Q}(X_0(N)) = mathbb{Q}(x)[Y]/(Y^2 - Q_N(x)), qquad delta_E = Y rac{d}{dx},$$
where $Y$ is the completed Weierstrass coordinate (dual to the nowhere-vanishing holomorphic differential $omega = rac{dx}{Y}$) and $Q_N(x) in mathbb{Q}[x]$ is a smooth cubic polynomial (`[proved]` in pure Lean 4.34.1 core, zero Mathlib).

- **Does it stay Left Ore?** **YES** `[proved]`. Because $deg Q_N = 3$ is odd, $Q_N(x)$ is never a square in $mathbb{Q}(x)$, so $K = mathbb{Q}(x)[Y]/(Y^2 - Q_N(x))$ is a **field** (`CoreField`), $delta_E = Yrac{d}{dx}$ is an exact $mathbb{Q}$-derivation on $K$ (`SkewDeriv`), and the skew polynomial ring $Klangle delta_E angle = mathrm{SkewPoly}(K, mathrm{id}, delta_E)$ is a **Left Ore domain** (`CorePushforward.LeftOreAlgebra`).
- **Generators needed:** Still **one** derivation generator ($delta_E$), over a quadratic field extension $K / mathbb{Q}(x)$ (one algebraic relation $Y^2 = Q_N(x)$ instead of a free second differential generator). Every all-words pushforward theorem in `CorePushforward.lean` applies verbatim `[proved]`.
- **Canonical base ODE (Lamé-type on $X_0(N)$):** The weight-$1$ seed $u_N = f_N^{1/2}$ satisfies a **2nd-order** linear ODE in normal form over $Klangle delta_E angle$:
  $$delta_E^2(u_N) - rac{1}{2} R_N(x, Y), u_N = 0, qquad R_N in K,$$
  with **zero apparent singularities** and poles **only** at the cusps (and elliptic points if any; $X_0(11)$ and $X_0(15)$ are torsion-free) `[computed-exact, N=70; proved modulo literature Sturm/parametrization]`.
- **Generalization confirmed:** Tested on a second genus-$1$ level, **$X_0(15)$** ($4$ cusps vs $2$ cusps for $X_0(11)$). The exact same replacement structure $K_{15}langle delta_{E,15} angle$ and Lamé-type equation $delta_{E,15}^2(u_{15}) - rac{1}{2} R_{15} u_{15} = 0$ hold with zero apparent singularities `[proved in Lean + C′ + C11+GMP]`.

---

## 2. Exact Structure at Level $11$ ($X_0(11) cong 	ext{11a1}$)

### 2.1 Curve, Modular Parametrization, and Exact $q$-Expansions
- **Weierstrass model** (`[literature: Cremona / LMFDB 11a1]`):
  $$E_{11}: quad y^2 + y = x^3 - x^2 - 10x - 20, qquad Delta(E_{11}) = -11^5 = -161051 quad 	ext{[proved in C′]}.$$
  Setting $Y = 2y + 1$ (so $y = 	frac{Y-1}{2}$) gives the completed model
  $$Y^2 = Q_{11}(x) = 4x^3 - 4x^2 - 40x - 79, qquad omega = rac{dx}{2y+1} = rac{dx}{Y}, qquad delta_E = Yrac{d}{dx}.$$
  The rational torsion subgroup is $mathbb{Z}/5mathbb{Z} = {mathcal{O}, (5,5), (5,-6), (16,60), (16,-61)}$. The two cusps of $X_0(11)$ are $infty = mathcal{O}$ and $0 = (16, -61)$ (where $Y = -121$). $X_0(11)$ has no elliptic points ($
u_2(11) = 
u_3(11) = 0$).
- **Weight-$2$ cusp form:**
  $$f_{11}(	au) = eta(	au)^2 eta(11	au)^2 = q - 2q^2 - q^3 + 2q^4 + q^5 + 2q^6 - 2q^7 - 2q^9 - 2q^{10} + q^{11} - 2q^{12} + 4q^{13} + 4q^{14} - q^{15} + cdots.$$
- **Exact integer $q$-expansions of $x(	au)$ and $y(	au)$** (computed from the formal group logarithm $z(q) = int f_{11}rac{dq}{q}$ `[computed-exact, N=75; C′ certified through q^{15}`]):
  $$x(	au) = q^{-2} + 2q^{-1} + 4 + 5q + 8q^2 + q^3 + 7q^4 - 11q^5 + 10q^6 - 12q^7 - 18q^8 - 22q^9 + 26q^{10} - 11q^{11} + 41q^{12} + 44q^{13} + cdots,$$
  $$y(	au) = -q^{-3} - 3q^{-2} - 7q^{-1} - 13 - 17q - 26q^2 - 19q^3 - 37q^4 + 15q^5 + 16q^6 + 67q^7 + 6q^8 + 144q^9 - 92q^{10} + 66q^{11} - 119q^{12} + cdots.$$
- **Differential linkage:**
  $$	heta_q(x) = qrac{dx}{dq} = (2y + 1) f_{11}(	au) = Y f_{11}(	au) quad Longrightarrow quad 	heta_q = f_{11}(	au) cdot delta_E quad 	ext{on } K_{11} quad 	ext{[computed-exact, N=70; C′ C6]}.$$

### 2.2 Exact Rational Expressions in $K_{11} = mathbb{Q}(x)[Y]/(Y^2 - Q_{11}(x))$
Let $E_2^{(11)}(	au) = rac{11 E_2(11	au) - E_2(	au)}{10} in M_2(Gamma_0(11))$ and $P_{11}(	au) = rac{E_2(	au) + 11 E_2(11	au)}{12} = rac{	heta_q(f_{11})}{f_{11}} = delta_E(f_{11})$. Then (`[computed-exact, N=70; algebraic identities proved in C′ C1–C4]`):

1. **Weight-$2$ Eisenstein quotient $G = E_2^{(11)} / f_{11}$:**
   $$G(x, Y) = rac{17x + 28 - 5y}{5(x - 16)} = rac{34x + 61 - 5Y}{10(x - 16)}, qquad N_{K_{11}/mathbb{Q}(x)}(G) = -rac{25x^2 + 86x + 89}{25(x - 16)}.$$
2. **Lamé potential $R_{11}(x, Y) = rac{50 (E_2^{(11)})^2 - E_4(	au) - 121 E_4(11	au)}{144 f_{11}^2}$:**
   $$R_{11}(x, Y) = rac{-(2x^3 - 16x^2 + 670x - 175) + (2x + 89) Y}{4(x - 16)^2}.$$
   At the non-cusp point $(16, 60)$ ($Y = +121$), the numerator vanishes identically ($-2(16)^3 + 16^3 - 670(16) + 175 + 121^2 = 0$), so $R_{11}$ is regular there; its **only** poles on $X_0(11)$ are double poles at the two cusps $mathcal{O}$ and $(16, -61)$ `[proved in C′ C3]`.
3. **Weight-$4$ Eisenstein quotients $E_4(	au)/f_{11}^2$ and $E_4(11	au)/f_{11}^2$:**
   $$rac{E_4(	au)}{f_{11}^2} = rac{2x^3 + 5712 x^2 + 20654 x - 29367 - (242 x + 10769) Y}{2(x - 16)^2},$$
   $$rac{E_4(11	au)}{f_{11}^2} = rac{2x^3 - 48 x^2 + 254 x + 153 - (2x - 31) Y}{2(x - 16)^2}.$$
   The identity $50 G^2 - rac{E_4}{f_{11}^2} - 121 rac{E_4(11	au)}{f_{11}^2} = 144 R_{11}$ holds identically in $K_{11}$ `[proved in C′ C1]`.
4. **Weight-$6$ Eisenstein quotient $E_6(	au)/f_{11}^3 = -5 G rac{E_4}{f_{11}^2} - 3 delta_E!left(rac{E_4}{f_{11}^2}ight)$:**
   $$rac{E_6(	au)}{f_{11}^3} = rac{-(1002 x^4 + 383209 x^3 + 3258240 x^2 - 5754369 x - 19382981) - (x^3 - 18682 x^2 - 852403 x - 1070227) Y}{2(x - 16)^3},$$
   $$N_{K_{11}/mathbb{Q}(x)}!left(rac{E_6}{f_{11}^3}ight) = -rac{x^6 - 288318 x^5 + 141521931 x^4 + 169928888 x^3 + 8135691435 x^2 + 30544230678 x + 28453700753}{(x - 16)^3} quad 	ext{[proved in C′ C2, C4]}.$$

---

## 3. Three Differential Presentations at Level $11$

### 3.1 (a) Scalar ODEs over $K_{11}langle delta_E angle$ vs Eliminated ODEs over $mathbb{Q}(x)langle partial_x angle$

**Over $K_{11}langle delta_E angle$** (the intrinsic elliptic-curve Ore algebra):
- **Weight-$1$ seed $u = f_{11}^{1/2}$:** order **$2$**,
  $$delta_E^2(u) - rac{1}{2} R_{11}(x, Y), u = 0.$$
  Singular points on $X_0(11)$: **only the two cusps $mathcal{O}$ and $(16, -61)$**; **zero apparent singularities**.
- **Weight-$2$ cusp form $f_{11} = u^2$ ($operatorname{Sym}^2$):** order **$3$** `[proved all-$n$ in C11+GMP `L11_f11` & C′ C4]`,
  $$delta_E^3(f_{11}) - 2 R_{11}(x, Y), delta_E(f_{11}) - delta_E(R_{11}(x, Y)), f_{11} = 0,$$
  with **zero apparent singularities** on $X_0(11)$.
- **Weight-$2$ Eisenstein $E_2^{(11)} = G f_{11}$ ($operatorname{Sym}^2$):** order **$3$** `[proved all-$n$ in C11+GMP `L11_E2_11`]`. Apparent singularities at the exact $2$ zeros of $E_2^{(11)}$ on $X_0(11)$: $25x^2 + 86x + 89 = 0$.
- **Quasimodular $P_{11} = delta_E(f_{11})$ ($operatorname{Sym}^2$):** order **$3$** `[proved all-$n$ in C11+GMP `L11_P11`]`. Apparent singularities at the zeros of $delta_E(R_{11})$: $(x - 5)(x^2 + 14x + 125)(x^3 - 59x^2 - 211x - 257) = 0$.
- **Quasimodular $E_2(	au) = 6 P_{11} - 5 E_2^{(11)}$ ($operatorname{Sym}^2$):** order **$3$** `[proved all-$n$ in C11+GMP `L11_E2`]`. Apparent singularities at the exact **$6$ non-elliptic zeros of $E_6(	au)$** on $X_0(11)$:
  $$x^6 - 288318 x^5 + 141521931 x^4 + 169928888 x^3 + 8135691435 x^2 + 30544230678 x + 28453700753 = 0.$$
  This **preserves** the genus-$0$ apparent-singularity law ($E_2$ apparent singularities = non-elliptic zeros of $E_6$) across the genus-$0 	o 1$ wall `[proved in C′ C2 + C11+GMP]`.
- **Weight-$4$ forms $E_4(	au)$ and $E_4(11	au)$ ($operatorname{Sym}^4$):** order **$5$** `[proved all-$n$ in C11+GMP `L11_E4`, `L11_E4_11`]`.

**Eliminating $Y$ down to $mathbb{Q}(x)langle partial_x angle$** (projecting to $mathbb{P}^1_x$ via the degree-$2$ map $x: X_0(11) 	o mathbb{P}^1_x$):
- Because $R_{11}(x, Y) = r_0(x) + r_1(x) Y$ has $r_1(x) = rac{2x + 89}{4(x - 16)^2} 
otequiv 0$ (the Atkin–Lehner involution $W_{11}$ does not equal the hyperelliptic involution $(x,Y) mapsto (x,-Y)$), eliminating $Y$ **doubles the minimal ODE order**:
  - $u = f_{11}^{1/2}$ satisfies a **4th-order** linear ODE $L_4(u) = 0$ over $mathbb{Q}(x)langle partial_x angle$ with leading coefficient
    $$c_4(x) = 16 (x - 16)^2 (2x + 89)^2 (4x^3 - 4x^2 - 40x - 79)^3 quad 	ext{[computed-exact; indicial proved in C′ C5]}.$$
  - $f_{11} = u^2$ has minimal order **$6$** over $mathbb{Q}(x)langle partial_x angle$ (Wronskian rank $6$ verified at $x = 1$ `[computed-exact]`).
- **Complete singularity classification of $L_4(u) = 0$ over $mathbb{P}^1_x$** `[computed-exact; roots proved in C′ C5]`:

| Point on $mathbb{P}^1_x$ | Indicial Polynomial | Local Exponents | Geometric Origin |
|---|---|---|---|
| $x = infty$ | $	frac{1}{256}(4ho - 1)^2 (4ho - 3)^2$ | ${	frac{1}{4}, 	frac{1}{4}, 	frac{3}{4}, 	frac{3}{4}}$ | Genuine cusp $infty = mathcal{O}$ (parabolic $log$ monodromy) |
| $x = 16$ | $	frac{1}{4}ho(ho - 1)(2ho - 1)^2$ | ${0, 	frac{1}{2}, 	frac{1}{2}, 1}$ | Two sheets: regular $(16, 60)$ (${0, 1}$) + cusp $0 = (16, -61)$ (${	frac{1}{2}, 	frac{1}{2}}$) |
| $Q_{11}(x) = 0$ ($3$ roots) | $	frac{1}{4}ho(ho - 2)(2ho - 1)(2ho - 3)$ | ${0, 	frac{1}{2}, 	frac{3}{2}, 2}$ | Branch points of $x: X_0(11) 	o mathbb{P}^1_x$ ($2$-torsion, $Y = 0$; vanish in $delta_E$) |
| $x = -	frac{89}{2}$ | $ho(ho - 1)(ho - 3)(ho - 4)$ | ${0, 1, 3, 4}$ | **Apparent singularity** from algebraic elimination of $Y$ ($r_1(-	frac{89}{2}) = 0$) |

### 3.2 (b) First-Order Matrix Connection (Gauss–Manin / Picard–Fuchs) on $X_0(11)$
Over $X_0(11) setminus {mathcal{O}, (16, -61)}$, the 2nd-order scalar ODE $delta_E^2(u) = rac{1}{2} R_{11} u$ is equivalent to a **rank-$2$ flat connection** with logarithmic/regular poles only at the two cusps (`[proved]` algebraically equivalent to $delta_E^2(u) = rac{1}{2} R_{11} u$):
$$
abla egin{pmatrix} u \ delta_E u end{pmatrix} = degin{pmatrix} u \ delta_E u end{pmatrix} - egin{pmatrix} 0 & 1 \ 	frac{1}{2} R_{11}(x, Y) & 0 end{pmatrix} omega egin{pmatrix} u \ delta_E u end{pmatrix} = 0, qquad omega = rac{dx}{Y}.$$
Its symmetric square $operatorname{Sym}^2(
abla)$ gives the rank-$3$ connection for $f_{11}$:
$$delta_E egin{pmatrix} f_{11} \ delta_E f_{11} \ delta_E^2 f_{11} end{pmatrix} = egin{pmatrix} 0 & 1 & 0 \ 0 & 0 & 1 \ delta_E(R_{11}) & 2 R_{11} & 0 end{pmatrix} egin{pmatrix} f_{11} \ delta_E f_{11} \ delta_E^2 f_{11} end{pmatrix}.$$

### 3.3 (c) Closed Ramanujan-Type Quasimodular Differential System at Level $11$
For $(x, y, f_{11}, P_{11})$ with $y^2 + y = x^3 - x^2 - 10x - 20$ and $	heta_q = q rac{d}{dq}$:
$$egin{aligned}
	heta_q(x) &= (2y + 1) f_{11}, \
	heta_q(y) &= (3x^2 - 2x - 10) f_{11}, \
	heta_q(f_{11}) &= f_{11} P_{11}, \
	heta_q(P_{11}) &= rac{1}{2} P_{11}^2 + R_{11}(x, y) f_{11}^2.
end{aligned}$$
Verified with zero residual through $N = 70$ terms (`[computed-exact, N=70; C′ C6 through q^{15}`]). Every level-$11$ modular form of weight $2k$ lies in $K_{11} cdot f_{11}^k$, and every level-$11$ quasimodular form lies in $K_{11}[f_{11}, P_{11}]$.

---

## 4. Generalization to a Second Genus-$1$ Level: $X_0(15) cong 	ext{15a1}$

To test whether the replacement structure is general rather than special to $N = 11$, we tested **$X_0(15)$** ($g = 1$, $4$ cusps, $
u_2 = 
u_3 = 0$):
- **Curve** (`[literature: Cremona / LMFDB 15a1]`): $y^2 + xy + y = x^3 + x^2 - 10x - 10$, $Delta(E_{15}) = 3^4 cdot 5^4 = 50625$ `[proved in C′ C1]`.
  With $Y = 2y + x + 1$, $Y^2 = Q_{15}(x) = 4x^3 + 5x^2 - 38x - 39 = (x - 3)(x + 1)(4x + 13)$, $delta_{E,15} = Yrac{d}{dx}$.
- **Cusp form:** $f_{15}(	au) = eta(	au)eta(3	au)eta(5	au)eta(15	au) = q - q^2 - q^3 - q^4 + q^5 + q^6 + 3q^8 + cdots$.
- **Exact integer $q$-expansions** (`[computed-exact, N=55]`):
  $$x_{15}(	au) = q^{-2} + q^{-1} + 1 + 2q + 4q^2 + 2q^4 - q^5 + 3q^6 - 4q^7 + 2q^8 - 3q^9 + cdots,$$
  $$y_{15}(	au) = -q^{-3} - 2q^{-2} - 3q^{-1} - 5 - 4q - 9q^2 - 6q^3 - 10q^4 - 13q^6 + 11q^7 + 3q^8 + cdots,$$
  satisfying $	heta_q(x_{15}) = Y f_{15}$ with zero residual.
- **Exact Lamé potential $R_{15} in K_{15}$:**
  $$R_{15}(x, Y) = rac{-(2x^6 - x^5 + 185x^4 + 1140x^3 + 290x^2 - 3136x - 3932) + (x^2 + 2x + 10)(x^2 + 44x + 34) Y}{4(x - 8)^2 (x + 1) (x + 2)^2}.$$
  The non-cusp sheets $(8, Y = 45)$ and $(-2, Y = 5)$ cancel in the numerator `[proved in C′ C7]`, leaving double poles **only** at the **$4$ cusps** $mathcal{O}, (-1, 0), (-2, -2), (8, -27)$ and **zero apparent singularities**.
- **Ore algebra & ODE:** $K_{15}langle delta_{E,15} angle$ is a `LeftOreAlgebra` `[proved in Lean]`, and $delta_{E,15}^3(f_{15}) - 2 R_{15} delta_{E,15}(f_{15}) - delta_{E,15}(R_{15}) f_{15} = 0$ holds identically for all $n ge 0$ `[proved in C11+GMP `L15_f15`]`.

---

## 5. Map of the Genus-$0$ vs Genus-$1$ Wall

| Invariant / Property | Genus $0$ ($X_0(1,2,3,4,5,7)$) | Genus $1$ ($X_0(11, 15)$) — Intrinsic ($Klangle delta_E angle$) | Genus $1$ — Projected ($mathbb{Q}(x)langle partial_x angle$) |
|---|---|---|---|
| **Base field** | $mathbb{Q}(t)$ (purely transcendental, $1$ generator) | $K = mathbb{Q}(x)[Y]/(Y^2 - Q_N(x))$ (quadratic ext. of $mathbb{Q}(x)$) | $mathbb{Q}(x)$ ($1$ non-Hauptmodul of degree $2$) |
| **Canonical derivation** | $partial_t = rac{d}{dt}$ | $delta_E = Y rac{d}{dx}$ (dual to holomorphic $omega = dx/Y$) | $partial_x = rac{d}{dx}$ |
| **Left Ore domain?** | Yes `[proved]` | **Yes** `[proved in Lean]` | Yes, but order doubles |
| **Minimal order (weight $k$)** | $k + 1$ ($2$ for $u$, $3$ for $f$, $3$ for $E_2$, $5$ for $E_4$) | **$k + 1$** ($2$ for $u$, $3$ for $f, E_2$, $5$ for $E_4$) `[proved]` | $2(k + 1)$ ($4$ for $u$, $6$ for $f_{11}$) |
| **Base seed ODE** | Hypergeometric ($3$ pts) / Heun ($4$ pts) | **Lamé-type** $delta_E^2(u) - 	frac{1}{2} R_N u = 0$ | $4$th-order Fuchsian on $mathbb{P}^1_x$ |
| **Apparent singularities of seed** | $0$ | **$0$** (poles only at cusps/elliptic points) | $ge 1$ ($x = -	frac{89}{2}$ for $X_0(11)$; $4$ roots for $X_0(15)$) |
| **Branching singularities** | $0$ | **$0$** (absorbed by $delta_E = Y partial_x$) | $3$ ($2$-torsion roots of $Q_N(x) = 0$, exponents ${0,	frac{1}{2},	frac{3}{2},2}$) |
| **$E_2$ apparent singularities** | Non-elliptic zeros of $E_6$ | **Non-elliptic zeros of $E_6$** (all $6$ on $X_0(11)$) `[proved]` | Non-elliptic zeros of $E_6$ + branch + elimination |
| **Quasimodular system** | $3$-var Ramanujan ($mathbb{Q}[E_2, E_4, E_6]$) | $4$-var rational system on $(x, y, f_N, P_N)$ | Nonlinear elimination |

**Summary of what crosses the wall:** The Left Ore property, all-words pushforward closure, the $k+1$ minimal-order law, the $operatorname{Sym}^k$ mechanism, and the $E_2 leftrightarrow E_6$ apparent-singularity law ALL cross the genus-$0 	o 1$ wall intact once the coefficient field is upgraded from $mathbb{Q}(t)$ to the elliptic function field $K = mathbb{Q}(X_0(N))$ with its invariant derivation $delta_E$ `[proved]`.

---

## 6. Formal Certification, Checker Changes, Regressions, and Tampers

1. **Pure Core Lean 4.34.1 (`lean/EllipticOre.lean`, `lean/AuditEllipticOre.lean`):**
   - Zero Mathlib, zero Std/Batteries, zero `sorry`, zero custom axioms.
   - Proves `CoreField` for `QuadExt F d`, `SkewDeriv` for `deltaE = Y · ∂`, `cubic_not_square_ratFunc` (degree parity), `LeftOreAlgebra` for `EllipticOp11` ($K_{11}langle delta_E angle$) and `EllipticOp15` ($K_{15}langle delta_E angle$), and all-words pushforward theorems `pushforward_all_words_X0_11` and `pushforward_all_words_X0_15`.
   - Axiom audit: standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.
2. **Standalone C′ Proof (`proofs/genus1_identities.cprime` + 6 tampers in `proofs/tampered/`):**
   - Compiled with `/workspace/cprime-compiler/bin/cprime --legacy-reduced`.
   - Clean run: **7/7 checks pass, exit 0** (C1 discriminants & $144 R_{11} = 50 G^2 - E_4/f_{11}^2 - 121 E_4(11	au)/f_{11}^2$; C2 norms of $G$ and $E_6/f_{11}^3$; C3 $delta_E(R_{11})$ and cusp cancellation; C4 $operatorname{Sym}^2$ ODE for $f_{11}$ and $E_6$ formula; C5 $L_4$ indicial roots; C6 exact $q$-series Sturm-bound verification through $q^{15}$ exceeding $B_{12}=12$; C7 $X_0(15)$ generalization).
   - Tamper runs: **6/6 tampered copies exit 1**, each failing on its mutated check.
3. **Extended C11+GMP Modular Checker (`/workspace/research/cgmp-proofs/check_modular.c`):**
   - Added backward-compatible `ELLIPTIC_BASE` (verifying $deg Q = 3$ and nonzero cubic discriminant) and `ELLIPTIC_ODE` (full symbolic GMP polynomial/rational arithmetic in $K = mathbb{Q}(x)[Y]/(Y^2 - Q(x))$ verifying $operatorname{Sym}^k$ ODEs identically for all $n ge 0$).
   - Compiled cleanly with `gcc -std=c11 -O2 -Wall -Wextra -Werror`.
   - **Genus-1 suite (`proofs/genus1_l11_l15.txt`):** **9/9 PROVED, 0 FAILED** (`u11_G011`, `L11_f11`, `L11_P11`, `L11_E2_11`, `L11_E2`, `L11_E4`, `L11_E4_11`, `u15_G015`, `L15_f15`).
   - **Tamper suite (`proofs/run_elliptic_tamper_tests.py`):** **8/8 tampers REJECTED (exit 1)** (singular curve, degree-$2$ curve, perturbed $R_{11}$, perturbed $f_{11}$/$E_2$/$E_4$/$f_{15}$ coefficients, zero leading coefficient).
   - **Zero regressions on old suites:**
     - `check_modular` (C11+GMP): `9/9 modular_odes.txt`, `14/14 prereg_modular.txt`, `12/12 heun_l5_l7.txt`.
     - `check_modular_cprime` (C′): `9/9 modular_odes.txt`, `14/14 prereg_modular.txt`, `12/12 heun_l5_l7.txt` (unchanged).

---

## 7. Caveats and Literature Dependencies

1. **Literature dependencies for identifying $q$-series with curve coordinates:** The algebraic/differential theorems over $Klangle delta_E angle$ (Left Ore, pushforward, $operatorname{Sym}^k$ ODEs, $K$-identities) are unconditionally `[proved]`. Identifying the $q$-expansions of $f_{11}, f_{15}, E_2, E_4, E_6$ with sections on $X_0(11)$ and $X_0(15)$ for **all** $n ge 0$ is conditional on:
   - `[literature: Ramanujan 1916]` ($	heta_q E_2 = 	frac{E_2^2 - E_4}{12}$, $	heta_q E_4 = 	frac{E_2 E_4 - E_6}{3}$, $	heta_q log eta = 	frac{1}{24} E_2$),
   - `[literature: Cremona / LMFDB 11a1, 15a1; Ligozat 1975]` ($X_0(11) cong E_{11a1}$, $X_0(15) cong E_{15a1}$, and $eta$-product modularity of $f_{11}, f_{15}$),
   - `[literature: Sturm 1987]` (Sturm bound $B_k(Gamma_0(11)) = k$ guaranteeing that checking $q$-series through $q^{15}$ proves weight-$le 12$ identities for all $n ge 0$),
   - `[literature: Yang 2004, Math. Z. 246; Zagier 2009; Maier 2009; Beukers 1983]` (Picard–Fuchs ODEs for modular forms on modular curves of arbitrary genus).
2. **C′ vs C11+GMP checker scope:** Full symbolic `ELLIPTIC_BASE` / `ELLIPTIC_ODE` parsing was added to `check_modular.c` (C11+GMP); `check_modular.cprime` was left untouched (zero regressions), while C′ certification of the genus-$1$ identities is provided by the standalone `proofs/genus1_identities.cprime` + 6 tampered copies.
3. **Lean axioms:** `EllipticOre.lean` uses Lean's standard three axioms `[propext, Classical.choice, Quot.sound]` (inherited from `RatFunc.lean`'s quotient construction and `by_cases`), with zero `sorry` and zero custom axioms.

---
## Review note (Grok Bot, 2027-01-01 7:15 PM ET)
- **Independent rederivation** (/tmp/fcv/g1.py, separate code): solving (θ_q x)² = f₁₁²·Q₁₁(x) term by term from x = q⁻² + … reproduces x = q⁻² + 2q⁻¹ + 4 + 5q + 8q² + q³ + 7q⁴ − 11q⁵ + …. So Y = θ_q x / f₁₁ gives y = −q⁻³ − 3q⁻² − 7q⁻¹ − 13 − …, as reported.
- **Sym² ODE:** with δ_E = θ_q/f₁₁ and the stated R₁₁, δ_E³f₁₁ − 2R₁₁δ_E f₁₁ − δ_E(R₁₁)f₁₁ vanishes on every term I computed.
- **C11+GMP checker rebuilt:** genus-1 9/9, modular_odes 9/9, prereg 14/14 and heun_l5_l7 12/12, with no regressions.
- **Caveat:** identifying the q-expansions with curve sections for all n is [literature], as stated.
