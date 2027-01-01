# Preregistered Predictions: Hauptmodul Linearization for $\Gamma_0(7)$ (Heun Base)

**Workspace:** `/workspace/research/heun-level7/`  
**Date:** 2027-01-01 EST  
**Status:** LOCKED BEFORE COMPUTATION (Phase 1 — zero level-$7$ verification code has been run).  
**Notation rule:** Exact fractions and symbolic forms only — zero decimals. Every claim is labeled `[prediction]`, `[theory]`, or `[literature]`.

---

## 1. Theoretical Framework for $X_0(7)$

### 1.1 Modular Curve Invariants `[literature: Shimura, Diamond–Shurman, Maier 2009]`
- **Congruence subgroup:** $\Gamma_0(7) \subset SL_2(\mathbb{Z})$, index $\mu = 7 + 1 = 8$.
- **Cusps:** $\nu_\infty = 2$ (cusp $\infty$ of width $1$, cusp $0$ of width $7$).
- **Elliptic points:**
  - Order $2$: $\nu_2 = 1 + \left(\tfrac{-4}{7}\right) = 1 + (-1) = 0$.
  - Order $3$: $\nu_3 = 1 + \left(\tfrac{-3}{7}\right) = 1 + 1 = 2$.
- **Genus:** $g = 1 + \tfrac{8}{12} - \tfrac{0}{4} - \tfrac{2}{3} - \tfrac{2}{2} = 0$.
- **Total regular singular points on $X_0(7) \cong \mathbb{P}^1$:** $2 + 2 = \mathbf{4}$ (two cusps and two order-$3$ elliptic points). Therefore the Picard–Fuchs differential equation is a **Heun equation** with a nontrivial accessory parameter, NOT a $3$-singular-point hypergeometric ${}_2F_1$ equation.

### 1.2 Hauptmodul, Fricke Involution, and Singular Points `[theory / literature]`
- **Hauptmodul:**
  $$t_7(\tau) = \left(\frac{\eta(7\tau)}{\eta(\tau)}\right)^4 = q \prod_{n=1}^{\infty} \left(\frac{1 - q^{7n}}{1 - q^n}\right)^4 = q + 4q^2 + \cdots.$$
- **Fricke involution $W_7: \tau \mapsto -\tfrac{1}{7\tau}$:**
  $$t_7(W_7\tau) = \frac{1}{49\, t_7(\tau)},$$
  which swaps cusp $\infty$ ($t_7 = 0$) with cusp $0$ ($t_7 = \infty$) and swaps the two order-$3$ elliptic points.
- **Elliptic-point polynomial:** In the $j$-invariant on $X_0(7)$,
  $$j(\tau) = \frac{(1 + 13 t_7 + 49 t_7^2)\, Q_2(t_7)^3}{t_7}, \qquad j(\tau) - 1728 = \frac{R_4(t_7)^2}{t_7},$$
  where $Q_2(t_7) \in \mathbb{Z}[t_7]$ has degree $2$ ($Q_2(0) = 1$, roots are the two non-elliptic zeros of $E_4$) and $R_4(t_7) \in \mathbb{Z}[t_7]$ has degree $4$ ($R_4(0) = \pm 1$, roots are the four non-elliptic zeros of $E_6$).
- **Genuine regular singular points in $t_7$:**
  $$\left\{ 0,\; \frac{-13 + 3i\sqrt{3}}{98},\; \frac{-13 - 3i\sqrt{3}}{98},\; \infty \right\},$$
  where $\tfrac{-13 \pm 3i\sqrt{3}}{98}$ are the two roots of $49 t_7^2 + 13 t_7 + 1 = 0$ (discriminant $13^2 - 4 \cdot 49 = -27 = -3 \cdot 3^2$, lying in $\mathbb{Q}(\sqrt{-3})$ as required for order-$3$ elliptic points).

### 1.3 Weight-$1$ Heun Picard–Fuchs Seed $u_7(t_7)$ `[theory / prediction]`
Define $u_7(t_7)$ by $\Delta(\tau) = \eta(\tau)^{24} = t_7\, u_7(t_7)^{12}$ with $u_7(0) = 1$.
- **Predicted local exponents of $u_7$:**
  - $t_7 = 0$ (cusp $\infty$): $\{0, 0\}$.
  - $t_7 = \tfrac{-13 \pm 3i\sqrt{3}}{98}$ (two order-$3$ elliptic points): $\{0, \tfrac{1}{3}\}$ at each.
  - $t_7 = \infty$ (cusp $0$): $\{\tfrac{2}{3}, \tfrac{2}{3}\}$ (Fuchs relation: $0 + \tfrac{1}{3} + \tfrac{1}{3} + \tfrac{4}{3} = 2 = 4 - 2$; consistent with $\Delta = t_7 u_7^{12} \sim t_7^{-7}$ at cusp $0$ of width $7$).
- **Predicted exact Heun ODE for $u_7(t_7)$ `[prediction]`:**
  From the singular points, exponents, and the first $q$-coefficient $u_7 = (\Delta/t_7)^{1/12} = (1 - 28q + \cdots)^{1/12} = 1 - \tfrac{7}{3} t_7 + O(t_7^2)$:
  $$9 t_7 (49 t_7^2 + 13 t_7 + 1)\, u_7'' + (1029 t_7^2 + 195 t_7 + 9)\, u_7' + (196 t_7 + 21)\, u_7 = 0,$$
  with rational accessory parameter $\lambda_7 = 21$ (equivalently $\tfrac{7}{3}$ in monic-at-$0$ normalization).

### 1.4 Algebraic Decompositions of Targets `[theory / prediction]`
Let $P_7(t_7) := 49 t_7^2 + 13 t_7 + 1$.
1. **$F_7(\tau) := \tfrac{7 E_2(7\tau) - E_2(\tau)}{6}$** (weight $2$ modular): $\theta_q t_7 = t_7 F_7(\tau)$, and by the valence formula on $X_0(7)$,
   $$F_7(t_7) = P_7(t_7)^{2/3}\, u_7(t_7)^2.$$
2. **$\Delta_7(\tau) := \eta(\tau)^3 \eta(7\tau)^3$** (weight $3$ cusp form): since $\Delta_7^4 / \Delta = t_7^3$,
   $$\Delta_7(t_7) = t_7\, u_7(t_7)^3.$$
3. **$b_7(\tau) := \eta(\tau)^7 / \eta(7\tau)$** (weight $3$ $\eta$-quotient): since $b_7^4 = \Delta / t_7$,
   $$b_7(t_7) = u_7(t_7)^3.$$
4. **$E_4(\tau)$** (weight $4$ modular): since $E_4^3 = j(\tau)\Delta(\tau) = P_7(t_7) Q_2(t_7)^3 u_7(t_7)^{12}$,
   $$E_4(t_7) = P_7(t_7)^{1/3}\, Q_2(t_7)\, u_7(t_7)^4.$$
5. **$E_2(\tau)$** (weight $2$ quasimodular): since $E_2 = \theta_q \log \Delta = (\theta_q t_7)(\tfrac{1}{t_7} + 12 \tfrac{u_7'}{u_7})$,
   $$E_2(t_7) = P_7(t_7)^{2/3}\bigl(u_7^2 + 12 t_7 u_7 u_7'\bigr).$$

---

## 2. Locked Prediction Table (Seed + 5 Targets)

All predictions below are `[prediction]`. For every target, the predicted pushforward outcome is **15/15 exact words** in $\mathbb{Q}(t_7)\langle D_{t_7} \rangle$.

| ID | Target Object | Weight / Type | Pred. Minimal Order | Pred. Singular Points (Genuine) | Pred. Local Exponents |
|---|---|---|---|---|---|
| **L7-Seed** | $u_7 = (\Delta/t_7)^{1/12}$ | $k = 1$ Heun PF seed | **$2$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ | $0:\{0,0\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{0, \tfrac{1}{3}\}$; $\infty:\{\tfrac{2}{3}, \tfrac{2}{3}\}$ |
| **L7-T1** | $F_7 = \tfrac{7E_2(7\tau) - E_2(\tau)}{6}$ | $k = 2$ modular | **$3$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ | $0:\{0,0,0\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{\tfrac{2}{3}, 1, \tfrac{4}{3}\}$; $\infty:\{0,0,0\}$ |
| **L7-T2** | $\Delta_7 = \eta(\tau)^3 \eta(7\tau)^3$ | $k = 3$ cusp form | **$4$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ | $0:\{1^4\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{0, \tfrac{1}{3}, \tfrac{2}{3}, 1\}$; $\infty:\{1^4\}$ |
| **L7-T3** | $b_7 = \eta(\tau)^7 / \eta(7\tau)$ | $k = 3$ $\eta$-quotient | **$4$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ | $0:\{0^4\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{0, \tfrac{1}{3}, \tfrac{2}{3}, 1\}$; $\infty:\{2^4\}$ |
| **L7-T4** | $E_4(\tau)$ | $k = 4$ modular | **$5$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ (+ $2$ apparent at $Q_2(t_7)=0$) | $0:\{0^5\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{\tfrac{1}{3}, \tfrac{2}{3}, 1, \tfrac{4}{3}, \tfrac{5}{3}\}$; $\infty:\{0^5\}$; apparent $Q_2=0:\{1,2,3,4,5\}$ |
| **L7-T5** | $E_2(\tau)$ | $k = 2$ quasimodular | **$3$** | $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$ (+ apparent at $R_4(t_7)=0$) | $0:\{0,0,0\}$; $\tfrac{-13 \pm 3i\sqrt{3}}{98}:\{0, \tfrac{1}{3}, \tfrac{2}{3}\}$; $\infty:\{0,0,0\}$; apparent $R_4=0:\{0,1,3\}$ |

Additionally, for **L7-T5 ($E_2$)** we predict that in primitive integer form with $c_1(0) = -1$, the $D^0$ coefficient is the constant **$-24$** (matching levels $2, 3, 5$).

---

## 3. Falsification Criteria

A prediction is **FALSIFIED** (scored **MISS**) if any of the following occurs:

1. **Heun seed failure:** $u_7(t_7)$ does not satisfy the exact $2$nd-order Heun ODE $9t_7(49t_7^2+13t_7+1)u_7'' + (1029t_7^2+195t_7+9)u_7' + (196t_7+21)u_7 = 0$ over $\mathbb{Q}[t_7]$, or its accessory parameter is not rational.
2. **Order mismatch:** Any weight-$k$ modular target (L7-T1..T4) has minimal linear ODE order $\neq k + 1$ over $\mathbb{Q}(t_7)$, or $E_2(\tau)$ (L7-T5) has minimal order $\neq 3$.
3. **Singularity or exponent mismatch:** Any genuine (non-apparent) singular point lies outside $\{0, \tfrac{-13 \pm 3i\sqrt{3}}{98}, \infty\}$, or the indicial equation at any genuine singular point produces exponents differing from the predicted multiset.
4. **Apparent singularity mismatch (L7-T4, L7-T5):** The apparent singularities of $E_4(t_7)$ do not coincide with the roots of $Q_2(t_7) = 0$ with exponents $\{1,2,3,4,5\}$, or those of $E_2(t_7)$ do not coincide with the non-elliptic zeros of $E_6$ ($R_4(t_7) = 0$) with exponents $\{0,1,3\}$.
5. **Pushforward failure:** Any of the $15$ operator words in $\mathbb{Q}(t_7)\langle D_{t_7} \rangle$ fails exact rational verification on any of the $5$ targets.
