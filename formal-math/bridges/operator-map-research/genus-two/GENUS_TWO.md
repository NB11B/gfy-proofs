# Modular Bridge Past Genus One: Hyperelliptic Function Fields, $X_0(23)$, and $X_0(31)$ (`GENUS_TWO.md»)

**Workspace:** `/workspace/research/genus-two/»  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact integers, fractions, and symbolic expressions only — zero decimals. Every claim is labeled `[proved]», `[computed-exact]», `[literature: …]», `[paper]», `[conjecture]», or `[interpretation]».

---

## 1. Executive Summary: Crossing the Genus-$1 \to 2$ Wall

At genus $g = 0$ ($N \in \{1,2,3,4,5,7\}$), $X_0(N) \cong \mathbb{P}^1_t$ has a single Hauptmodul $t$ and modular forms live in $\mathbb{Q}(t)\langle \partial_t \rangle$. At genus $g = 1$ ($N \in \{11, 15\}$), the base becomes the elliptic function field $K = \mathbb{Q}(x)[Y]/(Y^2 - Q(x))$ ($\deg Q = 3$) with $\delta_E = Y\frac{d}{dx}$ dual to the unique nowhere-vanishing holomorphic differential $\omega = \frac{dx}{Y}$.

At **genus $g = 2$** ($X_0(23)$ is the first level; $X_0(31)$ is our second verification level), two new structural features appear simultaneously (`[literature: Galbraith 1996; Hasegawa–Hashimoto 1996]»):
1. The space of holomorphic differentials $H^0(X_0(N), \Omega^1) \cong S_2(\Gamma_0(N))$ is now **$2$-dimensional**, spanned by $\omega_1 = x\frac{dx}{Y}$ and $\omega_2 = \frac{dx}{Y}$.
2. Every nonzero holomorphic $1$-form has $\deg(\operatorname{div} \omega) = 2g - 2 = 2$ zeros — **no nowhere-vanishing holomorphic differential exists**.

### What Replaces the Genus-$1$ Picture — and What Stays Invariant
- **The base function field** becomes the **hyperelliptic function field**
  $$K_N = \mathbb{Q}(X_0(N)) = \mathbb{Q}(x)[Y]/(Y^2 - H_N(x)), \qquad \deg H_N = 6,$$
  where $x = \frac{\omega_1}{\omega_2} = \frac{f_1(\tau)}{f_2(\tau)}$ is the **canonical map** $\kappa: X_0(N) \to \mathbb{P}^1_x$ (degree $2$, ramified at the **$6$ Weierstrass points** $H_N(x) = 0$) `[computed-exact; literature: Galbraith 1996]».
- **Does $K_N\langle \delta \rangle$ stay Left Ore with ONE generator?** **YES** `[proved in Lean 4.34.1 core + C11+GMP]». Because $H_N(x)$ is squarefree of degree $6$ (and in fact $H_{23}(0) = -7 < 0$, $H_{31}(0) = -3 < 0$), $H_N(x)$ is not a square in $\mathbb{Q}(x)$, so $K_N$ is a field (`CoreField»), $\delta = Y\frac{d}{dx}$ is an exact $\mathbb{Q}$-derivation (`SkewDeriv»), and $K_N\langle \delta \rangle$ is a **Left Ore domain with $1$ generator** (`CorePushforward.LeftOreAlgebra»). Every all-words pushforward theorem applies verbatim `[proved in Lean]».
- **Crucial correction on zeros/poles of $\omega_2$ and $\delta$** `[proved algebraically]»: On a smooth sextic model $Y^2 = H(x)$ ($\deg H = 6$), $\omega_2 = \frac{dx}{Y}$ does **not** vanish at the $6$ finite Weierstrass points $(x_0, 0)$ (where $Y$ is a local uniformizer and $dx/Y \sim \frac{2}{H'(x_0)} dY$ is holomorphic and non-vanishing). Its $2$ zeros sit at the **two points at infinity** $\infty_+, \infty_-$ ($\operatorname{div}(\omega_2) = (\infty_+) + (\infty_-)$). Dually, $\delta = Y\frac{d}{dx}$ is **holomorphic and non-vanishing at every finite point** (including all $6$ Weierstrass points!) and has simple **poles** at $\infty_\pm$.
- **Why this choice of canonical differential is the key bridge at genus $2$** `[computed-exact; interpretation]»: On both $X_0(23)$ and $X_0(31)$, the two cusps $\infty, 0$ sit at $\infty_-, \infty_+$. Thus choosing $\omega_2 = \frac{dx}{Y}$ places all $2g - 2 = 2$ zeros of $\omega_2$ **entirely on the cusps**, making $f_2(\tau) = u_N(\tau)^2$ zero-free on $\mathbb{H}$ (away from elliptic points) and giving a **2nd-order Lamé-type base ODE**
  $$\delta^2(u_N) = \frac{1}{2} R_N(x)\, u_N, \qquad u_N = f_2^{1/2} \in S_1(\Gamma_0(N), \chi_{-N}),$$
  with **zero apparent singularities** and poles only at the cusps (and elliptic points if any). By contrast, $\omega_1 = x\frac{dx}{Y}$ vanishes at the $2$ interior points $x = 0$, which introduces apparent singularities at $x = 0$ in the $f_1$ ODE.
- **Universal $E_2$ apparent-singularity law holds at genus $2$** `[proved in C′ + C11+GMP]»: On both $X_0(23)$ and $X_0(31)$, the $\operatorname{Sym}^2$ Wronskian of $E_2(\tau)$ in $K_N\langle \delta \rangle$ satisfies the exact identity
  $$W_\delta(E_2) = \det\!\begin{pmatrix} E_2 & \delta E_2 & \delta^2 E_2 \end{pmatrix}_{\operatorname{Sym}^2} = 4\,\frac{E_6(\tau)}{f_2(\tau)^3} \in K_N.$$
  Hence the apparent singularities of the 3rd-order ODE for $E_2(\tau)$ in $K_N\langle\delta\rangle$ are **all $12$ zeros of $E_6$** on $X_0(23)$ ($\nu_2 = \nu_3 = 0$) and **all $16$ zeros of $E_6$** on $X_0(31)$ ($\nu_2 = 0, \nu_3 = 2$).

---

## 2. Exact Structure at Level $23$ ($X_0(23)$)

### 2.1 Basis of $S_2(\Gamma_0(23))$, Weight-$1$ Seed, and Hyperelliptic Model
- **Invariants** `[literature: Shimura / LMFDB 23.2.a.a]»: $g(X_0(23)) = 2$, $2$ cusps ($\infty$ and $0$), torsion-free ($\nu_2(23) = \nu_3(23) = 0$). The two newforms in $S_2(\Gamma_0(23))$ are Galois conjugates over $\mathbb{Q}(\sqrt{5})$ ($T_2$ characteristic polynomial $t^2 + t - 1 = 0$).
- **Exact construction from binary quadratic forms of discriminant $-23$** `[computed-exact, N=120; literature: Hecke]»:
  Let $\theta_{Q_1}(q) = \sum_{a,b \in \mathbb{Z}} q^{a^2 + ab + 6b^2}$ and $\theta_{Q_2}(q) = \sum_{a,b \in \mathbb{Z}} q^{2a^2 + ab + 3b^2}$ in $M_1(\Gamma_0(23), \chi_{-23})$. Then
  $$u_{23}(\tau) = \frac{1}{2}(\theta_{Q_1} - \theta_{Q_2}) = \eta(\tau)\eta(23\tau) = q - q^2 - q^3 + q^6 + q^8 - \cdots \in S_1(\Gamma_0(23), \chi_{-23})$$
  (verified through $q^{119}$ `[computed-exact]»). The reduced integral basis of $S_2(\Gamma_0(23))$ is
  $$\begin{aligned}
  f_2(\tau) &= u_{23}(\tau)^2 = \eta(\tau)^2\eta(23\tau)^2 = q^2 - 2q^3 - q^4 + 2q^5 + q^6 + 2q^7 - 2q^8 - \cdots,\\
  f_1(\tau) &= \theta_{Q_2}(\tau)\,u_{23}(\tau) + f_2(\tau) = q - q^3 - q^4 - 2q^6 + 2q^7 - q^8 + 2q^9 + \cdots.
  \end{aligned}$$
  Hecke $T_2$ acts on $(f_1, f_2)$ by $\begin{pmatrix} 0 & 1 \\ 1 & -1 \end{pmatrix}$ (verified through $q^{29}$ `[computed-exact]»).
- **Canonical hyperelliptic coordinates and model** `[computed-exact, N=40; proved in C′ C1–C2; literature: Galbraith 1996, Hasegawa–Hashimoto 1996]»:
  $$\begin{aligned}
  x(\tau) &= \frac{f_1(\tau)}{f_2(\tau)} = q^{-1} + 2 + 4q + 7q^2 + 13q^3 + 19q^4 + 33q^5 + 47q^6 + 74q^7 + 106q^8 + \cdots,\\
  Y(\tau) &= \frac{\theta_q(x)}{f_2(\tau)} = -q^{-3} - 2q^{-2} - q^{-1} + 12 + 67q + 228q^2 + 667q^3 + 1696q^4 + \cdots,
  \end{aligned}$$
  satisfying the smooth genus-$2$ hyperelliptic equation
  $$Y^2 = H_{23}(x) = x^6 - 8x^5 + 2x^4 + 2x^3 - 11x^2 + 10x - 7 = (x^3 - x + 1)(x^3 - 8x^2 + 3x - 7),$$
  $$\operatorname{disc}(H_{23}) = 2^{12} \cdot 23^6 = 606355001344 \quad \text{[proved in C′ C1 via exact Bézout identity; } \gcd(H_{23}, H'_{23}) = 1 \text{ in C11+GMP]}.$$
  The canonical differentials are $\omega_2 = f_2 \frac{dq}{q} = \frac{dx}{Y}$ and $\omega_1 = f_1 \frac{dq}{q} = x \frac{dx}{Y}$. Because $X_0^+(23) = X_0(23)/W_{23}$ has genus $0$, the Atkin–Lehner involution $W_{23}$ **equals the hyperelliptic involution** $\iota: (x, Y) \mapsto (x, -Y)$ (`[literature: Ogg 1974]»). Both cusps lie at $x = \infty$: $\infty = \infty_-$ ($Y/x^3 \to -1$) and $0 = \infty_+$ ($Y/x^3 \to +1$). The $6$ Weierstrass points $H_{23}(x) = 0$ are the fixed points of $W_{23}$.

### 2.2 Differential Structure on $X_0(23)$
1. **Lamé-type base ODE in $K_{23}\langle\delta\rangle$** ($\delta = Y\frac{d}{dx}$, $\theta_q = f_2 \delta$) `[computed-exact, N=50; proved in C′ C2]»:
   $$\delta^2(u_{23}) = \frac{1}{2} R_{23}(x)\, u_{23}, \qquad R_{23}(x) = -2x^4 + 10x^3 - 2x^2 + 2 = -2(x^4 - 5x^3 + x^2 - 1) \in \mathbb{Q}[x].$$
   - **Zero $Y$-component and zero finite poles!** Because $W_{23} = \iota$ sends $\delta \mapsto -\delta$, $\delta^2$ is $W_{23}$-invariant, forcing $R_{23} \in \mathbb{Q}(x)$. Because $u_{23}$ has no zeros on $\mathbb{H}$ and $X_0(23)$ is torsion-free, $R_{23}(x)$ has no finite poles at all — it is a **pure quartic polynomial** in $x$.
2. **Projection to $\mathbb{P}^1_x$ (no order doubling!)** `[proved algebraically; indicial proved in C′ C4]»:
   Since $\delta^2 = H_{23}(x)\frac{d^2}{dx^2} + \frac{1}{2} H'_{23}(x)\frac{d}{dx}$ and $R_{23}(x) \in \mathbb{Q}[x]$ has no $Y$-term, $u_{23}$ satisfies a **2nd-order Fuchsian ODE directly over $\mathbb{Q}(x)\langle \partial_x \rangle$**:
   $$H_{23}(x)\,\frac{d^2 u_{23}}{dx^2} + \frac{1}{2} H'_{23}(x)\,\frac{d u_{23}}{dx} - \frac{1}{2} R_{23}(x)\, u_{23} = 0.$$
   (Contrast with $X_0(11)$, where $W_{11} \ne \iota$ gave $r_1 \not\equiv 0$ and doubled the order from $2$ to $4$ with a spurious apparent singularity at $x = -\frac{89}{2}$.) Its $7$ singular points on $\mathbb{P}^1_x$ are:
   - $6$ Weierstrass points $H_{23}(x) = 0$: indicial polynomial $\rho(\rho - \frac{1}{2}) = 0$, local exponents $\{0, \frac{1}{2}\}$ (branch points of $\kappa: X_0(23) \to X_0^+(23) \cong \mathbb{P}^1_x$; they **vanish** in $K_{23}\langle\delta\rangle$).
   - $x = \infty$: indicial polynomial $(\rho - 1)^2 = 0$, local exponents $\{1, 1\}$ (parabolic logarithmic cusp).
3. **Rank-$2$ flat connection (Gauss–Manin / uniformization) on $X_0(23) \setminus \{\infty_\pm\}$** `[proved algebraically]»:
   $$\nabla \begin{pmatrix} u_{23} \\ \delta u_{23} \end{pmatrix} = d\begin{pmatrix} u_{23} \\ \delta u_{23} \end{pmatrix} - \begin{pmatrix} 0 & 1 \\ \frac{1}{2} R_{23}(x) & 0 \end{pmatrix} \omega_2 \begin{pmatrix} u_{23} \\ \delta u_{23} \end{pmatrix} = 0, \qquad \omega_2 = \frac{dx}{Y}.$$
4. **Closed Ramanujan-type quasimodular system for $(x, Y, f_2, P_{23})$** with $P_{23} = \frac{\theta_q(f_2)}{f_2} = \frac{1}{12}(E_2(\tau) + 23 E_2(23\tau))$ `[computed-exact, N=50; proved in C′ C2]»:
   $$\begin{aligned}
   \theta_q(x) &= Y f_2, & \theta_q(Y) &= \frac{1}{2} H'_{23}(x)\, f_2,\\
   \theta_q(f_2) &= f_2 P_{23}, & \theta_q(P_{23}) &= \frac{1}{2} P_{23}^2 + R_{23}(x)\, f_2^2.
   \end{aligned}$$
5. **Modular & quasimodular forms in $K_{23}\langle \delta \rangle$** `[all-n proved in C11+GMP genus2_l23_l31.txt]»:
   - $f_2 = u_{23}^2$: **order $3$**, $\delta^3(f_2) - 2 R_{23}(x)\,\delta(f_2) - R'_{23}(x) Y\, f_2 = 0$ (zero finite poles, zero apparent singularities).
   - $f_1 = x f_2$: **order $3$**, apparent singularities at $x = 0$ (the $2$ interior zeros of $\omega_1 = x\frac{dx}{Y}$).
   - $P_{23} = 2 u_{23} \delta u_{23}$: **order $3$**, apparent singularities at $\delta(R_{23}) = R'_{23}(x) Y = 0$, i.e. $x(4x^2 - 15x + 2) H_{23}(x) = 0$ (the $3$ roots of $R'_{23}$ plus all **$6$ Weierstrass points**).
   - $E_2(\tau) = 6 P_{23} + (-11x^2 + 10x - 3) f_2 = 12 u_{23}\delta u_{23} + (-11x^2 + 10x - 3) u_{23}^2$: **order $3$**, Wronskian
     $$W_\delta(E_2) = 4\,\frac{E_6(\tau)}{f_2(\tau)^3}, \qquad N_{K_{23}/\mathbb{Q}(x)}\!\left(\frac{E_6}{f_2^3}\right) = -23^3 \cdot D_{12}(x),$$
     where $D_{12}(x) = x^{12} - 516 x^{11} - 11550 x^{10} - 3076 x^9 - 15105 x^8 + 54456 x^7 - 151460 x^6 + 218520 x^5 - 210033 x^4 + 132300 x^3 - 67230 x^2 + 24300 x - 5103$ is **exactly** the apparent-singularity denominator of $E_2$ in $K_{23}\langle\delta\rangle$ `[proved in C′ C3 + C11+GMP L23_E2]».
   - $E_4(\tau) = \bigl((265x^4 - 940x^3 + 310x^2 - 60x - 135) + (264x - 120) Y\bigr) f_2^2$: **order $5$** in $\operatorname{Sym}^4$ `[proved all-n in C11+GMP L23_E4]». Note $E_4$ and $E_6$ have **nonzero $Y$-components** (they are not $W_{23}$-invariant), so working over the full hyperelliptic field $K_{23}$ is strictly necessary for the full ring of modular forms!

---

## 3. Generalization to a Second Genus-$2$ Level: $X_0(31)$ (with Elliptic Points)

To test generalization and see the effect of elliptic points, we analyzed **$X_0(31)$** ($g = 2$, $2$ cusps, $\nu_2(31) = 0$, **$\nu_3(31) = 2$** order-$3$ elliptic points, $W_{31} = \iota$).
- **Exact construction from discriminant $-31$ binary quadratic forms** ($Q_1 = a^2 + ab + 8b^2$, $Q_2 = 2a^2 + ab + 4b^2$) `[computed-exact, N=100]»:
  $u_{31} = \frac{1}{2}(\theta_{Q_1} - \theta_{Q_2}) = q - q^2 - q^5 - q^7 + q^8 + \cdots \in S_1(\Gamma_0(31), \chi_{-31})$, $f_2 = u_{31}^2$, $f_1 = \theta_{Q_2} u_{31} - (\theta_{Q_2} u_{31})[q^2] f_2$ ($T_2$ characteristic polynomial $t^2 - t - 1 = 0$).
- **Hyperelliptic model** `[computed-exact, N=45; proved in C′ C1, C5]»:
  $$Y^2 = H_{31}(x) = x^6 - 8x^5 + 6x^4 + 18x^3 - 11x^2 - 14x - 3 = (x^3 - 6x^2 - 5x - 1)(x^3 - 2x^2 - x + 3),$$
  $$\operatorname{disc}(H_{31}) = 2^{12} \cdot 31^4 = 3782742016.$$
- **Lamé-type potential with order-$3$ elliptic poles** `[computed-exact, N=55; proved in C′ C5 + C11+GMP u31_G031]»:
  $$\delta^2(u_{31}) = \frac{1}{2} R_{31}(x)\, u_{31}, \qquad R_{31}(x) = \frac{-2(x^6 - 9x^5 + 25x^4 - 22x^3 - 9x^2 + 14x + 2)}{(x - 2)^2}.$$
  At $x = 2$, $H_{31}(2) = -27$, so $Y = \pm 3\sqrt{-3}$ are the **two order-$3$ elliptic points** of $X_0(31)$. Expanding $\delta^2 u_{31} = \frac{1}{2} R_{31} u_{31}$ near $x = 2$ gives $-27 u'' \approx \frac{6}{(x-2)^2} u \implies u'' + \frac{2/9}{(x-2)^2} u = 0$, with indicial equation $\rho(\rho - 1) + \frac{2}{9} = (\rho - \frac{1}{3})(\rho - \frac{2}{3}) = 0$ and local exponents **$\{\frac{1}{3}, \frac{2}{3}\}$** `[proved in C′ C5]».
- **$E_2$ and $E_6$ on $X_0(31)$** `[proved in C′ C6 + C11+GMP L31_E2]»:
  $$E_2(\tau) = 6 P_{31} + \left(-3(5x^2 - 6x - 3) - \frac{4}{x - 2} Y\right) f_2, \qquad W_\delta(E_2) = 4\,\frac{E_6(\tau)}{f_2(\tau)^3}.$$
  The universal Wronskian law $W_\delta(E_2) = 4 E_6 / f_2^3$ holds identically on $X_0(31)$ as well!

---

## 4. Formal Verification Summary & Regression Results

| Pillar | Artifact | What Is Proved / Checked | Status |
|---|---|---|---|
| **Core Lean 4.34.1** (zero Mathlib, zero `sorry») | `lean/HyperellipticOre.lean», `lean/AuditHyperellipticOre.lean» | Constructive non-square theorem `neg_const_not_square_ratFunc» for any $H \in \mathbb{Q}[x]$ with $H(0) < 0$ (works for even degree $6$); `CoreField» for $K_{23}, K_{31}$ (`[propext, Quot.sound]», zero `Classical.choice»); `LeftOreAlgebra» + all-words pushforward for $K_{23}\langle\delta\rangle, K_{31}\langle\delta\rangle$ (`[propext, Classical.choice, Quot.sound]» via `EllipticOre.olean»). | **PASS**; tamper `TL_bad_square_H.lean» ($(x^3-1)^2$) **rejected (exit 1)** |
| **C11+GMP** (`check_modular.c» extended with `HYPERELLIPTIC_BASE» / `HYPERELLIPTIC_ODE») | `proofs/genus2_l23_l31.txt», `proofs/run_hyperelliptic_tamper_tests.py» | Smoothness & squarefreeness ($\gcd(H, H') = 1$) for $H_{23}, H_{31}$; all-$n$ ODEs in $K_N\langle\delta\rangle$ for $X_0(23)$ ($f_2, f_1, P_{23}, E_2, E_4$) and $X_0(31)$ ($f_2, f_1, E_2$). | **10/10 PROVED**; 5/5 tampers **rejected (exit 1)** |
| **C11+GMP Regressions** | All 4 older suites | `modular_odes.txt» (**9/9**), `prereg_modular.txt» (**14/14**), `heun_l5_l7.txt» (**12/12**), `genus1_l11_l15.txt» (**9/9**). | **44/44 PROVED, 0 FAILED** |
| **C′ Exact Certificates** (`--legacy-reduced», exact `ratio») | `proofs/genus2_identities.cprime», `proofs/tampered/T1..T6» | C1: Bézout/discriminants for $H_{23}, H_{31}$; C2: $X_0(23)$ $q$-series ($Y^2 = H_{23}$, $\theta_q x$, $\theta_q f_2$, Riccati, $E_2$) through $16$ terms; C3: $W_\delta(E_2) = 4 E_6/f_2^3$ & norm on $X_0(23)$; C4: indicial $\{0,\frac{1}{2}\}, \{1,1\}$; C5: $X_0(31)$ $q$-series & order-$3$ elliptic exponents $\{\frac{1}{3}, \frac{2}{3}\}$; C6: $W_\delta(E_2) = 4 E_6/f_2^3$ on $X_0(31)$. | **6/6 PASS (exit 0)**; 6/6 tampers **rejected (exit 1)** |

---

## 5. Map Update: Genus $0 \to 1 \to 2$ Invariants and Wall Crossings

| Feature | Genus $0$ ($N \in \{1,2,3,4,5,7\}$) | Genus $1$ ($N \in \{11,15\}$) | Genus $2$ ($N \in \{23,31\}$) |
|---|---|---|---|
| **Base field $K$** | $\mathbb{Q}(t)$ | $\mathbb{Q}(x)[Y]/(Y^2 - Q(x))$, $\deg Q = 3$ | $\mathbb{Q}(x)[Y]/(Y^2 - H(x))$, $\deg H = 6$ |
| **Derivation $\delta$** | $\partial_t$ ($1$ generator) | $Y\partial_x$ ($1$ generator) | $Y\partial_x$ ($1$ generator) |
| **Left Ore domain?** | Yes `[proved]» | Yes `[proved]» | Yes `[proved]» |
| **$\dim S_2(\Gamma_0(N))$** | $0$ | $1$ ($\omega = dx/Y$, $0$ zeros) | $2$ ($\omega_2 = dx/Y$, $\omega_1 = x\,dx/Y$; $2$ zeros each) |
| **New geometric invariant** | Hauptmodul $t$ | $j$-invariant / torsion cusps | **Canonical map $\kappa = [\omega_1:\omega_2]$ & $6$ Weierstrass points** |
| **Weight-$1$ seed $u$** | $f^{1/2}$ (hypergeometric / Heun) | $f_N^{1/2}$, $\delta_E^2 u = \frac{1}{2} R_N(x,Y) u$ | $f_2^{1/2} \in S_1(\Gamma_0(N),\chi_{-N})$, $\delta^2 u = \frac{1}{2} R_N(x) u$ |
| **$E_2$ apparent singularities** | Non-elliptic zeros of $E_6$ | Non-elliptic zeros of $E_6$ | Non-elliptic zeros of $E_6$ ($W_\delta(E_2) = 4 E_6/f_2^3$) |

**What stays invariant from $g = 0 \to 1 \to 2$:** (1) a **single derivation** $\delta$ generating a **Left Ore domain** $K\langle\delta\rangle$; (2) a **2nd-order** Lamé-type seed ODE $\delta^2 u = \frac{1}{2} R u$ with poles only at cusps and elliptic points; (3) the universal $\operatorname{Sym}^2$ Wronskian law $W_\delta(E_2) = 4 E_6/f^3$ governing apparent singularities of $E_2$.  
**What crosses the genus-$1 \to 2$ wall:** the base field stays a quadratic extension of $\mathbb{Q}(x)$, now with $\deg H = 6$ (6 Weierstrass branch points), and the **canonical map** $\kappa = [\omega_1 : \omega_2]$ supplies $x = f_1/f_2$ while selecting the cuspidally-vanishing differential $\omega_2 = dx/Y$ keeps the seed ODE free of interior apparent singularities.

---

## 6. Caveats and Literature Relied On
- **Matching $q$-expansions to modular forms for all coefficients** relies on `[literature: Hecke; Sturm's bound; Galbraith 1996, "Equations for modular curves"; Hasegawa–Hashimoto 1996, "Hyperelliptic modular curves X₀*(N) with square-free levels"; Ogg 1974; LMFDB 23.2.a.a, 31.2.a.a]». Our C′ checks certify the exact $q$-series through $16$ terms (and Python through $40$–$120$ terms), while our C11+GMP `HYPERELLIPTIC_ODE» certificates prove the ODEs **identically for all $n \ge 0$** inside $\operatorname{Sym}^k$ over $K_N\langle\delta\rangle$.
- **Lean axiom caveat:** `instField23», `instField31», `H23_not_square», `H31_not_square», and `neg_const_not_square_ratFunc» depend **only** on `[propext, Quot.sound]» (zero `Classical.choice»). The operator-algebra instances `hyperellipticOp23LeftOre» and `hyperellipticOp31LeftOre» inherit `Classical.choice» from the imported `EllipticOre.olean» (`RatFunc.deriv»).
- **Non-Atkin–Lehner hyperelliptic curves (e.g., $X_0(37)$):** Both $X_0(23)$ and $X_0(31)$ have $W_N = \iota$ (since $g(X_0^+(N)) = 0$), which makes $R_N \in \mathbb{Q}(x)$ have zero $Y$-component. On a genus-$2$ curve with $W_N \ne \iota$ (such as $X_0(37)$, where $g(X_0^+(37)) = 1$), $R_N(x,Y)$ is expected to have a nonzero $Y$-component just like $X_0(11)$ `[conjecture]», which $K\langle\delta\rangle$ and `HYPERELLIPTIC_BASE» already support natively.

## Review note (Grok Bot, 2027-01-01 9:00 PM ET)
- I checked X₀(23) independently with exact q-series arithmetic: η(τ)η(23τ) = (θ_{Q1} − θ_{Q2})/2; Y² − H₂₃(x) vanishes through all computed terms; δ²u − ½R₂₃u vanishes through all computed terms. H₂₃ and H₃₁ match the classical models (Ogg, Galbraith). The E₆ zero counts 12 and 16 match index × 6/12.
- Lean caveat: the non-square and field facts are choice-free, but hyperellipticOp*LeftOre and pushforward_all_words_X0_* depend on Classical.choice, which they inherit from the genus-one EllipticOre/RatFunc.deriv. To close this, port them onto the choice-free RatFunc from lean-concrete-link-v3.
- The claim that R_N has a nonzero Y-component when W_N ≠ ι (for example at X₀(37)) is a [conjecture].
