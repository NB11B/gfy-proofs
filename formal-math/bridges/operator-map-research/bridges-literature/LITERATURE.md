# Literature Audit: Complex Dimensions, Cantor Moments, and Non-Holonomicity

*Prepared for TheEngineer's operator-map research. All numerical quantities are kept in exact fractional or symbolic form (no decimals). Every claim is labeled `[proved]`, `[cited]`, `[symbolic-verified]`, `[numerical]`, or `[informal]`. Every cited URL was opened and verified directly.*

---

## Executive Summary: Known vs. New Framing vs. Potentially New

| Result from Our Research | Status in Literature | Exact Assessment |
|---|---|---|
| Cantor Mellin comb $s = \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$ ($k \in \mathbb{Z}$) | **Already known** `[cited]` | Identical to the complex dimensions of the Cantor string in Lapidus & van Frankenhuijsen (2003, 2013, 2020, 2024). |
| Dimension formula $D = \frac{\ln(\text{copies})}{\ln(1/\text{scale})}$ & log-periodic explicit formulas via Mellin inversion | **Already known** `[cited]` | Core theorems of Lapidus & van Frankenhuijsen (fractal strings) and Lapidus, Radunović & Žubrinić (2015, higher-dimensional tube zeta functions via Mellin transform). |
| Single-base periodic comb vs. two-incommensurate-base quasiperiodic spectrum | **Already known** `[cited]` | Exact match with the **lattice vs. non-lattice dichotomy** of Lapidus & van Frankenhuijsen (`arXiv:2009.03493`, `arXiv:2305.09050`). |
| Cantor moment full-history recurrence $(2\cdot 3^n - 2)\mu_n = \sum_{k=0}^{n-1}\binom{n}{k}2^{n-k}\mu_k$ and infinite-product EGF $\Phi(x) = \prod_{k\ge 1}\frac{1+e^{2x/3^k}}{2}$ | **Already known** `[cited]` | Derived explicitly in Grabner & Prodinger (1996) for general parameter $\theta \in (0, \frac{1}{2}]$ (our case is $\theta = \frac{1}{3}$), along with the Mellin / de-Poissonization log-periodic asymptotic. |
| Takagi comb $s = 2 + \frac{2\pi i k}{\ln 2}$ and self-affine functional equation | **Already known** `[cited]` | Self-affine equations go back to de Rham (surveyed in Allaart & Kawamura 2011, `arXiv:1110.1691`); Mellin-transform combs with period $\frac{2\pi i}{\ln 2}$ for binary digital sums / Takagi go back to Delange (1975) and Flajolet et al. |
| Fact that Cantor moments $(\mu_n)$ are **not P-recursive** (EGF/OGF not D-finite) | **Implied by known results** `[cited]` | Follows immediately from Grabner & Prodinger (1996) (non-constant log-periodic asymptotic) combined with Flajolet, Gerhold & Salvy (2005) (P-recursive sequences cannot have infinitely many singular exponents / log-periodic leading terms). |
| **Elementary unbounded-zero-depth proof** at $z_r = \frac{3^r \pi i}{2}$ (zero external theorems, handles exponential coefficients, **Lean 4 formalized**) | **Potentially new proof route** `[proved]` | Not found in our literature search (absence of evidence is not proof of absence). Standard difference-Galois theorems (Schäfke–Singer 2019; Adamczewski–Dreyfus–Hardouin 2019/2020) require *rational-function* coefficients, whereas $\Phi(x) = \frac{1+e^{2x/3}}{2}\Phi(x/3)$ has an *exponential* coefficient. |
| **Operator Prism** (reflecting vs. refracting Mellin facets) + **DD closure algebra** ($\rho = 0$ vs. $\rho \neq 0$ dividing line) + **second-refinement identity** ($e^{x/6}$ for Cantor $q=\frac{1}{2}$ fixed point) | **New framing / potentially new specific identities** `[proved]` / `[symbolic-verified]` | Individual Mellin rules are classical, but the systematic closure classification of an operator-word graph over fractal seeds, the $\Gamma$-gauge / two-base / finer-exponential triad, and the Lean 4 formalization of the DD closure lemmas and $e^{x/6}$ refinement appear to be original synthesis. |

---

## 1. Complex Dimensions of Fractal Strings and Fractal Zeta Functions

### 1.1 Lapidus & van Frankenhuijsen: Fractal Strings and the Lattice/Non-Lattice Dichotomy

- **Primary sources opened:**
  1. Michel L. Lapidus, Machiel van Frankenhuijsen, and Edward K. Voskanian, *"Quasiperiodic Patterns of the Complex Dimensions of Nonlattice Self-Similar Strings, via the LLL Algorithm"*, `arXiv:2009.03493` (2020), https://arxiv.org/html/2009.03493
  2. Michel L. Lapidus, Machiel van Frankenhuijsen, and Edward K. Voskanian, *"Diffraction measures and patterns of the complex dimensions of self-similar fractal strings. I. The lattice case"*, `arXiv:2305.09050` (2024), https://arxiv.org/html/2305.09050v3

- **What is proved in this theory** `[cited]`:
  - A *fractal string* $\mathcal{L}$ is a bounded open subset of $\mathbb{R}$ decomposed into disjoint open intervals of lengths $l_1 \ge l_2 \ge \dots > 0$. Its *geometric zeta function* is $\zeta_{\mathcal{L}}(s) = \sum_{j=1}^\infty l_j^s$, whose poles in the meromorphic continuation are the **complex dimensions** of $\mathcal{L}$.
  - For a self-similar fractal string with $N$ scaling ratios $r_1, \dots, r_N \in (0, 1)$, the geometric zeta function has denominator $1 - \sum_{j=1}^N r_j^s$.
  - For the **ternary Cantor string** ($2$ copies at scaling ratio $r = \frac{1}{3}$), the denominator is $1 - 2\cdot 3^{-s}$, whose zeros are
    $$s_k = \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3} \qquad (k \in \mathbb{Z}).$$
    Our Cantor Laplace-Mellin comb in `operator-prism/RULES.md` ($\Gamma(s)\frac{3^s}{2 - 3^s} E_C(s)$, poles at $s = \frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$) has the **exact same pole lattice** `[cited]` `[proved]`.
  - **Lattice vs. non-lattice dichotomy** (`arXiv:2009.03493`, `arXiv:2305.09050`) `[cited]`:
    - *Lattice case*: The multiplicative group generated by $r_1, \dots, r_N$ has rank $1$ (all $\ln r_j$ are rational multiples of a single $\ln r$). Then the complex dimensions lie periodically on finitely many vertical lines — a discrete Dirac-comb diffraction pattern (`arXiv:2305.09050`). This matches our **single-base DD class** and single-comb refractor.
    - *Non-lattice case*: At least two $\ln r_j$ are rationally independent (e.g. $r_1 = \frac{1}{2}$ and $r_2 = \frac{1}{3}$). Then there is a unique real dimension $D$ on $\operatorname{Re}(s) = D$, and infinitely many non-real complex dimensions forming a **quasiperiodic pattern** inside a vertical strip, approximable by lattice strings via simultaneous Diophantine approximation / LLL (`arXiv:2009.03493`). This matches our **two-base extension** in `DD_CLOSURE.md` and `DD_UNIFY.md`.
  - **Explicit formulas** `[cited]`: Via inverse Mellin / Perron-type contour integration, geometric and spectral counting functions (tube volumes, eigenvalue counting functions) expand as sums over the complex dimensions $\omega$, where each conjugate pair $D \pm i\frac{2\pi k}{\ln(1/r)}$ contributes a **log-periodic oscillation** in the scale variable.

### 1.2 Lapidus, Radunović & Žubrinić: Higher-Dimensional Fractal Zeta Functions and the Mellin Transform

- **Primary source opened:**
  3. Michel L. Lapidus, Goran Radunović, and Darko Žubrinić, *"Fractal zeta functions and complex dimensions: A general higher-dimensional theory"*, `arXiv:1502.00878` (2015; survey of their 2017 Springer monograph), https://arxiv.org/abs/1502.00878

- **What is proved** `[cited]`:
  - Extends complex dimensions from 1D strings to arbitrary bounded subsets $A \subset \mathbb{R}^N$ and *relative fractal drums* $(A, \Omega)$ via the **distance zeta function** $\zeta_A(s)$ and **tube zeta function** $\tilde{\zeta}_A(s)$.
  - Explicitly expresses the tube zeta function as a **Mellin transform** $\{\mathfrak{M}\psi\}(s) = \int_0^\infty t^{s-1}\psi(t)\,dt$ of the rescaled tube volume function $t \mapsto t^{-N}\chi_{(0,\delta)}(t)|A_t \cap \Omega|$, and recovers fractal tube formulas by **Mellin inversion** (`arXiv:1502.00878`, Eq. (48)).
  - **Minkowski measurability criterion** (Theorem 7.1 in `arXiv:1502.00878`): an admissible fractal is Minkowski measurable if and only if its only complex dimension on the critical line $\operatorname{Re}(s) = D$ is $s = D$ itself (simple pole) — i.e., **no vertical comb of non-real poles on $\operatorname{Re}(s) = D$** (no log-periodic wobble).

### 1.3 Takagi Function Literature

- **Primary source opened:**
  4. Pieter C. Allaart and Kiko Kawamura, *"The Takagi function: a survey"*, `arXiv:1110.1691` (2011), https://arxiv.org/html/1110.1691v2

- **What is known** `[cited]`:
  - The Takagi function satisfies de Rham's self-affine functional equations (scaling by $\frac{1}{2}$ plus a linear/hat term).
  - Its link to binary sum-of-digits functions (Trollope 1968; Delange 1975) and the Mellin-transform formulation (Flajolet et al. 1994) are well established and produce vertical pole combs spaced by $\frac{2\pi i}{\ln 2}$. Our Takagi Laplace-Mellin comb at $s = 2 + \frac{2\pi i k}{\ln 2}$ (with a double pole at $s = 2$, `operator-prism/RULES.md`) sits squarely in this known family `[symbolic-verified]` `[cited]`.

---

## 2. Moments of the Cantor Measure and Non-Holonomicity

### 2.1 Cantor Moments Literature

- **Primary sources opened:**
  5. Peter J. Grabner and Helmut Prodinger, *"Asymptotic analysis of the moments of the Cantor distribution"*, *Statistics & Probability Letters* 26(3), 243–248 (1996); seminar summary by Prodinger, *"Some Properties of the Cantor Distribution"*, INRIA Algorithms Seminar 1996–1997, https://algo.inria.fr/seminars/sem96-97/prodinger.html
  6. Steven N. Harding and Alexander W. N. Riasanovsky, *"Moments of the weighted Cantor measures"*, `arXiv:1908.05358` (2019), https://arxiv.org/html/1908.05358 (which cites Dovgoshey, Martio, Ryazanov & Vuorinen, *"The Cantor function"*, *Expositiones Mathematicae* 24, 1–37, 2006).

- **What is already known** `[cited]`:
  - Grabner & Prodinger (1996) study the Cantor random variable $X = \frac{1-\theta}{\theta}\sum_{i \ge 1} X_i \theta^i$ with $\Pr[X_i=0]=\Pr[X_i=1]=\frac{1}{2}$. For $\theta = \frac{1}{3}$, they write the **exact same recurrence** we derived:
    $$a_n = \frac{1}{2(1 - \theta^n)}\sum_{k=0}^{n-1}\binom{n}{k}(1-\theta)^{n-k}\theta^k a_k \quad\Longleftrightarrow\quad (2\cdot 3^n - 2)\mu_n = \sum_{k=0}^{n-1}\binom{n}{k}2^{n-k}\mu_k.$$
  - They derive the **exact same infinite-product EGF** $A(z) = \prod_{k\ge 0}\frac{1 + e^{(1-\theta)\theta^k z}}{2}$ (for $\theta = \frac{1}{3}$, $\Phi(x) = \prod_{k\ge 1}\frac{1+e^{2x/3^k}}{2}$).
  - Using Mellin transforms on the Poisson generating function $B(z) = e^{-z}A(z)$ and de-Poissonization, they prove
    $$\mu_n = F(\log_{1/\theta} n)\,n^{-\log_{1/\theta} 2}\!\left(1 + O\!\left(\frac{1}{n}\right)\right),$$
    where $F$ is a $1$-periodic function with explicit Fourier coefficients (for $\theta = \frac{1}{3}$, exponent $-\frac{\ln 2}{\ln 3}$ and period $1$ in $\log_3 n$).
  - Dovgoshey, Martio, Ryazanov & Vuorinen (2006, cited via Harding & Riasanovsky 2019) survey the Cantor function and its moments; Harding & Riasanovsky (2019) extend moment recurrences to $\alpha$-weighted Cantor measures $\mu^\alpha$ (relevant to our multifractal unequal-weights seed).

### 2.2 Non-Holonomicity, Mahler Functions, and Difference Galois Theory

- **Primary sources opened:**
  7. Philippe Flajolet, Stefan Gerhold, and Bruno Salvy, *"On the non-holonomic character of logarithms, powers, and the $n$th prime function"*, `arXiv:math/0501379` (2005), https://arxiv.org/abs/math/0501379
  8. Boris Adamczewski, *"Méthode de Mahler : relations linéaires, transcendance et applications aux nombres automatiques"*, `arXiv:1508.07158` (2015/2016), https://arxiv.org/abs/1508.07158
  9. Boris Adamczewski, Thomas Dreyfus, Charlotte Hardouin, and Julien Roques, *"Hypertranscendence of solutions of Mahler equations"*, `arXiv:1507.03361` (2015/2019), https://arxiv.org/html/1507.03361v3
  10. Boris Adamczewski, Thomas Dreyfus, and Charlotte Hardouin, *"Hypertranscendence and linear difference equations"*, `arXiv:1910.01874` (2019/2020), https://arxiv.org/abs/1910.01874
  11. Reinhard Schäfke and Michael F. Singer, *"Consistent systems of linear differential and difference equations"*, `arXiv:1605.02616` (2017; *JEMS* 2019), https://arxiv.org/abs/1605.02616
  12. Jason P. Bell, Shaoshi Chen, and Ehsaan Hossain, *"Rational dynamical systems, $S$-units, and $D$-finite power series"*, `arXiv:2005.04281` (2020), https://arxiv.org/abs/2005.04281

- **How our proof compares to the literature** `[cited]` `[proved]`:
  - **Why the theorem itself is expected:** By Flajolet, Gerhold & Salvy (2005), a P-recursive (holonomic) sequence has an OGF with only finitely many singularities and finitely many local exponents, which precludes non-constant log-periodic leading asymptotics. Combined with Grabner & Prodinger (1996), this already implies $(\mu_n)$ is not P-recursive (provided one proves $F$ is non-constant, as our Mellin-residue proof in `cantor-not-holonomic/PROOF.md` does without numerics).
  - **Why standard difference-Galois / Mahler theorems do NOT directly apply to our Cantor EGF:**
    - Allouche & Shallit (2003), Adamczewski (2015), Bell–Chen–Hossain (2020), Adamczewski–Dreyfus–Hardouin (2019/2020), and Schäfke–Singer (2017/2019) all work with linear difference ($x \mapsto x+h$, $x \mapsto qx$, or Mahler $x \mapsto x^p$) equations whose **coefficients are rational functions** in $\mathbb{C}(x)$.
    - Our Cantor EGF satisfies the $q$-dilation equation $\Phi(x) = \frac{1 + e^{2x/3}}{2}\Phi(x/3)$, whose coefficient $\frac{1 + e^{2x/3}}{2}$ is **transcendental (exponential)**, not rational.
  - **What appears genuinely new in our proof (`cantor-not-holonomic/PROOF.md`):**
    - Our primary proof uses **unbounded zero multiplicity** of the entire function $\Phi(x)$ at $z_r = \frac{3^r \pi i}{2}$ (where $r$ factors of $\prod_{k=1}^r \frac{1+e^{2x/3^k}}{2}$ vanish simultaneously), colliding directly with the fact that a nonzero solution of $\sum_{k=0}^L p_k(x)f^{(k)}(x) = 0$ cannot have a zero of depth $\ge L$ outside the finite zero set of $p_L(x)$.
    - It requires **zero external theorems** (no asymptotics, no de-Poissonization, no difference Galois theory), extends directly to $\mathbb{C}[n, 3^n]$-recurrences, and is **machine-verified in Lean 4** (0 `sorry`, standard axioms only). We did not find this exact proof in the literature we searched.

---

## 3. Honest Research Positioning

1. **Do not claim as new:** Cantor's Mellin comb $\frac{\ln 2}{\ln 3} + \frac{2\pi i k}{\ln 3}$, the formula $D = \frac{\ln(\text{copies})}{\ln(1/\text{scale})}$, the periodic-comb vs. quasiperiodic dichotomy, the Cantor moment recurrence $(2\cdot 3^n - 2)\mu_n = \sum_{k=0}^{n-1}\binom{n}{k}2^{n-k}\mu_k$, or the Takagi $\frac{2\pi i}{\ln 2}$ comb. All are established in Lapidus–van Frankenhuijsen, Lapidus–Radunović–Žubrinić, Grabner–Prodinger, and Allaart–Kawamura.
2. **Claim as new framing / verified synthesis:** The **Operator Prism** classification (reflecting vs. refracting Mellin facets), the **DD closure algebra** with its three exact extensions ($\Gamma$-gauge, two-base, finer-exponential) and its $\rho = 0$ vs. $\rho \neq 0$ dividing line, and the Lean 4 formalization of the DD closure lemmas and Cantor second-refinement identity ($e^{x/6}$).
3. **Claim as potentially new proof technique (pending wider check):** The elementary, zero-dependency, Lean-verified unbounded-zero-multiplicity impossibility proof for Cantor moments (and its paper extensions to $\mathbb{C}[n, 3^n]$ and $\mathbb{C}[n, q^n]$ for $q > 0$).
