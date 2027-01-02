# M10–M11 Spectral and Koopman Bridge: What Produces the Jump on the Transfer Side

**Workspace:** `/workspace/research/m11-spectral/`  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact fractions and symbolic forms only — zero mathematical decimals. Every claim is labeled `[proved]`, `[computed-exact]`, `[literature: ...]`, `[paper]`, `[conjecture]`, or `[interpretation]`. Interpretation never counts as evidence.  
**Verification artifacts:**
- `compute_exact.py` — Exact SymPy symbolic/rational verification (exits `0`).
- `proofs/M11Spectral.lean` — Core Lean 4.34.1 (zero imports, zero Mathlib, zero `sorry`, zero `Classical.choice`; all 10 audited theorems depend only on `propext`/`Quot.sound` or no axioms; exits `0`), plus tampered `proofs/tampered/TL_bad_spectral.lean` (exits `1`).
- `proofs/m11_spectral_checks.cprime` — Standalone C′ (`--legacy-reduced`, arbitrary-precision exact rationals; 8/8 certificates S1–S8 pass, exits `0`), plus 6 tampered copies `proofs/tampered/TS1`–`TS6` (all 6 exit `1` on their targeted check).

---

## 1. Executive Summary: The Bridge Found

**Question:** Previously, M11 (the oracle jump/complement monoid $\mathbb{N} \times \mathbb{Z}/2\mathbb{Z} = \langle J, C \mid C^2 = \mathrm{id},\, JC = CJ \rangle$) connected only to computability (Wall W3). Does M11 have a spectral, operator-theoretic, or Koopman counterpart on the M10 (transfer/Koopman) side?

**Answer: Yes — a sharp, structural M10–M11 bridge exists.** It has three concrete components:

1. **What produces the jump $J$ on the transfer side:** Taking the **asymptotic iterate limit** $\mathrm{Lim} \circ \mathrm{M10}^\infty$ of a computable substochastic transfer operator $\mathcal{L}$ (or the monotone truncation infimum $\inf_N \rho(A_N)$ of finite SFT transfer matrices) **precisely when the spectral gap at $\lambda = 1$ collapses** (equivalently, when no computable modulus of convergence exists) `[proved (finite & modulus sides) + literature (infinite universal side)]`.
   - For a **finite-dimensional rational substochastic transfer matrix** $M$ (or any contractive $\mathbf{M10}_{\mathrm{contr}}$ operator), the transient spectrum has a spectral gap $\rho(Q) < 1$ away from $\lambda = 1$, forcing geometric convergence $M^n - P_1 = (M - P_1)^n \to 0$ and an exact rational survival limit $S(\infty) = \mathbf{1}^\top P_1 \mu_0 \in \mathbb{Q} \subset \mathbf{Comp}$ `[proved: Lean 4 + C′]`.
   - For an **infinite-dimensional computable substochastic transfer operator** $\mathcal{L}_U$ encoding a prefix-free universal Turing machine $U$ (halting transitions leaked to an absorbing sink $\infty$), every finite iterate $S_U(n) = \langle \mathbf{1}, \mathcal{L}_U^n \mu_0 \rangle = \langle K_U^n \mathbf{1}, \mu_0 \rangle$ is a computable dyadic rational, while the monotone limit
     $$S_U(\infty) = \inf_{n \ge 0} \langle \mathbf{1}, \mathcal{L}_U^n \mu_0 \rangle = 1 - \Omega_U, \qquad E_U(\infty) = \sup_{n \ge 0} \langle \mathbf{1} - K_U^n \mathbf{1}, \mu_0 \rangle = \Omega_U$$
     crosses Wall W3 from $\mathbf{Comp}$ to $\mathbf{MLRand} \cap \mathbf{LimComp}$ (Turing degree $\mathbf{0}'$) `[literature: Chaitin 1975; Calude–Hertling–Khoussainov–Wang 2001]`. Thus on this class:
     $$\mathrm{Lim} \circ \mathrm{M10}^\infty(\mathcal{L}_U, \mu_0) = (CJ)(\text{computable}), \qquad C \circ \mathrm{Lim} \circ \mathrm{M10}^\infty(\mathcal{L}_U, \mu_0) = J(\text{computable}).$$
2. **What produces the complement $C$ on the Koopman side:** The **complementary Koopman projection** $C(P) = I - P$ (survival indicator $\mathbf{1}_{X_\infty}$ versus escape indicator $\mathbf{1} - \mathbf{1}_{X_\infty}$). It satisfies $C^2 = \mathrm{id}$, preserves idempotence $(I-P)^2 = I-P$ and orthogonality $P(I-P) = 0$, and satisfies De Morgan's law $I - \bigvee_n P_n = \bigwedge_n (I - P_n)$ on monotone limits of Koopman projections — realizing both $C^2 = \mathrm{id}$ and $CJ = JC$ and swapping left-c.e. ($\Sigma^0_1$, $\Omega$) $\leftrightarrow$ right-c.e. ($\Pi^0_1$, $1 - \Omega$) `[proved: Lean 4 (finite & constructive De Morgan) + interpretation (infinite polarity)]`.
3. **Why eigenvalues alone do not carry the survival jump (Adler / flux-routing theorem):** Two explicit $3 \times 3$ rational substochastic transfer matrices $M_1, M_2$ have the **exact same characteristic polynomial and Ruelle–Fredholm determinant** $\det(I - zM_1) = \det(I - zM_2) = 1 - \frac{7}{4}z + \frac{5}{6}z^2 - \frac{1}{12}z^3$ (identical Koopman eigenvalues and periodic loop traces), yet **different exact survival limits** $S_1(\infty) = \frac{7}{8} \ne \frac{5}{8} = S_2(\infty)$ for $\mu_0 = (0, 1, 0)^\top$ `[proved: Lean 4 (zero axioms) + C′ S7]`. Survival lives in the **$\lambda = 1$ spectral projection $P_1$ (flux routing)**, not in eigenvalues alone — extending Adler's Koopman-spectrum observation (`two-rings.txt`) directly to the M10–M11 boundary.

---

## 2. Direction (a): Symbolic Dynamics — SFT $\to$ Sofic $\to$ Effective Subshifts

We test whether passing along the symbolic-dynamics hierarchy realizes a jump on the spectral side.

### 2.1 Exact Finite SFT and Sofic Witnesses

| Subshift | Class | Adjacency / Presentation | $\det(I - zA)$ or $\zeta(z)$ | Perron Spectral Radius $\rho$ | Periodic Counts ($n=1..8$) | Status |
|---|---|---|---|---|---|---|
| Full $2$-shift | SFT | $A_{\mathrm{full}} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ | $\det(I - zA) = 1 - 2z$, $\zeta(z) = \frac{1}{1-2z}$ | $\rho_0 = 2 \in \mathbb{Q}$ | $2, 4, 8, 16, 32, 64, 128, 256$ | `[computed-exact]` |
| Golden mean (forbid `11`) | SFT | $A_{\mathrm{gm}} = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ | $\det(I - zA) = 1 - z - z^2$, $\zeta(z) = \frac{1}{1-z-z^2}$ | $\rho_1 = \frac{1+\sqrt{5}}{2}$ ($\lambda^2 - \lambda - 1 = 0$) | Lucas $L_n$: $1, 3, 4, 7, 11, 18, 29, 47$ | `[computed-exact: C′ S1]` |
| $3$-state SFT (forbid `11`, `000`) | SFT | $A_3 = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}$ | $\det(I - zA_3) = 1 - z^2 - z^3$, $\zeta(z) = \frac{1}{1-z^2-z^3}$ | $\rho_2$ (unique real root of $\lambda^3 - \lambda - 1 = 0$) | Perrin $P_n$: $0, 2, 3, 2, 5, 5, 7, 10$ | `[computed-exact: C′ S2]` |
| $7$-state SFT (forbid `11`, `000`, `100100`) | SFT | $7 \times 7$ word-graph $A_4$ | $\det(I - zA_4) = 1 - z^2 - z^5$ | $\rho_3$ (unique real root of $\lambda^5 - \lambda^3 - 1 = 0$) | — | `[computed-exact: C′ S4]` |
| Even shift (forbid $10^{2k+1}1$) | **Sofic, not SFT** | $2$-state right-resolving graph ($A = A_{\mathrm{gm}}$) | $\zeta_{\mathrm{even}}(z) = \frac{1+z}{1-z-z^2} \in \mathbb{Q}(z)$ | $\rho = \frac{1+\sqrt{5}}{2}$ (same Perron root) | $p_n = L_n - (-1)^n$: $2, 2, 5, 6, 12, 17, 30, 46$ | `[computed-exact: C′ S3]` |

**Exact Artin–Mazur / Ruelle zeta identity:** For every finite SFT, $\zeta_A(z) = \exp(\sum_{n \ge 1} \frac{\operatorname{tr}(A^n)}{n} z^n) = \frac{1}{\det(I - zA)} \in \mathbb{Q}(z)$ `[literature: Bowen–Lanford 1970; Lind–Marcus 1995]`, verified through $z^{10}$ in SymPy and through $z^6$ in C′ S1. For the even shift (sofic, not SFT), the periodic orbit $0^\infty$ is double-counted at even $n$ and missed at odd $n$ by $A_{\mathrm{gm}}$, shifting $L_n \mapsto L_n - (-1)^n$ and multiplying $\zeta(z)$ by $1 + z$: $\zeta_{\mathrm{even}}(z) = \frac{1+z}{1-z-z^2}$, still rational `[literature: Manning 1971; Bowen 1978; computed-exact: C′ S3]`.

### 2.2 Where the Spectral Jump Happens (and Where It Does Not)

- **SFT $\to$ Sofic: NO jump.** By Lind's theorem `[literature: Lind 1984]`, the spectral radii of mixing SFTs are precisely the **Perron numbers** (algebraic integers $\lambda \ge 1$ strictly dominating their Galois conjugates). Every sofic shift has a finite right-resolving presentation with the same topological entropy `[literature: Weiss 1973; Lind–Marcus 1995]`, so sofic spectral radii are also Perron numbers ($\subset \mathbf{Alg} \subset \mathbf{Comp}$), and their zeta functions remain rational in $\mathbb{Q}(z)$.
- **Sofic $\to$ Effective ($\Pi^0_1$) $1$D subshift (and $1$D SFT $\to$ $2$D $\mathbb{Z}^2$ SFT): YES — crosses Wall W3!**
  - An **effective subshift** $X_F$ is specified by a computably enumerable (c.e.) list of forbidden words $F = \{w_1, w_2, \dots\}$.
  - Truncating to the first $N$ forbidden words produces a nested chain of **finite SFTs** $X_0 \supseteq X_1 \supseteq X_2 \supseteq \cdots \searrow X_F$, whose finite transfer matrices $A_N$ have a computable nonincreasing sequence of Perron spectral radii:
    $$\rho(A_0) \ge \rho(A_1) \ge \rho(A_2) \ge \cdots \searrow \rho(X_F) = \inf_{N \ge 0} \rho(A_N).$$
  - We certify a concrete $4$-step prefix of such a chain algebraically with zero decimals (`C′ S4`):
    $$P_3\!\left(\tfrac{6}{5}\right) = -\tfrac{749}{3125} < 0 < \tfrac{101}{1024} = P_3\!\left(\tfrac{5}{4}\right), \quad P_2\!\left(\tfrac{5}{4}\right) = -\tfrac{19}{64} < 0 < \tfrac{43}{125} = P_2\!\left(\tfrac{7}{5}\right), \quad P_1\!\left(\tfrac{7}{5}\right) = -\tfrac{11}{25} < 0 < 1 = P_1(2),$$
    with $P_i'(\lambda) > 0$ on $[1, 2]$, proving strictly $1 < \frac{6}{5} < \rho_3 < \frac{5}{4} < \rho_2 < \frac{7}{5} < \rho_1 < 2 = \rho_0$ `[computed-exact: C′ S4]`.
  - **Hochman–Meyerovitch / Effective Subshift Theorem** `[literature: Hochman–Meyerovitch 2010, Ann. of Math. 171, Thm 1.1; Hochman 2009; Cenzer–Dashti–King 2008]`: The topological entropies $h_{\mathrm{top}}(X) = \log \rho(X)$ of $1$D effective ($\Pi^0_1$) subshifts — and equivalently of $2$D $\mathbb{Z}^2$ SFTs — are **precisely the right-c.e. (upper semicomputable) nonnegative reals**! In particular, $c - \Omega$ (for rational $c > \Omega$) is realized as $h_{\mathrm{top}}(X_F)$.
  - **Map meaning:** Passing from finite transfer matrices (SFT/sofic) to the monotone infimum $\inf_N \rho(A_N)$ realizes **one step of $CJ$** (from $\mathbf{Comp}$ to right-c.e. reals across Wall W3) `[literature + interpretation]`.

---

## 3. Directions (b) & (c): Substochastic Transfer Operators, Spectra, and Survival as $\mathrm{Lim} \circ \mathrm{M10}^\infty$

### 3.1 Exact Finite-Dimensional Theory (Proved in Core Lean 4 and C′)

Let $M \in M_m(\mathbb{Q}_{\ge 0})$ be a **substochastic transfer matrix** (column sums $\sum_i M_{ij} \le 1$), with dual **Koopman operator** $K = M^\top$ and initial probability vector $\mu_0 \in \mathbb{Q}_{\ge 0}^m$ ($\mathbf{1}^\top \mu_0 = 1$). Define:
- **Step-$n$ survival probability:** $S(n) = \mathbf{1}^\top M^n \mu_0 = \langle \mathbf{1}, M^n \mu_0 \rangle$.
- **Step-$n$ escape probability:** $E(n) = 1 - S(n)$.

We prove in **Core Lean 4.34.1** (zero imports, zero `Classical.choice`, `proofs/M11Spectral.lean`):
1. **Transfer–Koopman duality** (`transfer_koopman_duality`): $\langle f, M^n \mu_0 \rangle = \langle (M^\top)^n f, \mu_0 \rangle$ for every $n \in \mathbb{N}$ `[proved: Lean 4]`.
2. **Monotonicity & conservation** (`surv_antitone`, `esc_monotone`, `surv_plus_esc`): $S(n+1) \le S(n)$, $E(n) \le E(n+1)$, and $S(n) + E(n) = 1$ for all $n \in \mathbb{N}$ `[proved: Lean 4]`.
3. **Spectral-projection error formula** (`spectral_error_pow`): If $P$ is a $\lambda = 1$ spectral projection satisfying $P^2 = P$ and $MP = PM = P$, then for every $n \ge 1$:
   $$M^n - P = (M - P)^n$$
   `[proved: Lean 4]`.
4. **Computable-modulus Cauchy extraction** (`modulus_gives_rapid_cauchy`, non-circular): If a rational sequence $s : \mathbb{N} \to \mathbb{Q}$ has a convergence modulus $N : \mathbb{N} \to \mathbb{N}$ with $|s(m) - s(N(k))| \le 2^{-(k+1)}$ for all $m \ge N(k)$, then $a(k) = s(N(k))$ is a rapid Cauchy sequence ($|a(j) - a(k)| \le 2^{-k}$ for all $k \le j$) `[proved: Lean 4]`.

**Consequence for finite rational $M$ (and contractive $\mathbf{M10}_{\mathrm{contr}}$):**
- **Case 1 (Strictly contractive, $\rho(M) < 1$):** $(I - M)^{-1}$ exists, $S(\infty) = 0$, $E(\infty) = 1$. Worked witness (`C′ S5`):
  $$M_c = \begin{pmatrix} \tfrac{1}{2} & \tfrac{1}{4} \\ \tfrac{1}{3} & \tfrac{1}{2} \end{pmatrix}, \quad \det(I - zM_c) = 1 - z + \tfrac{1}{6}z^2, \quad (I - M_c)^{-1} = \begin{pmatrix} 3 & \tfrac{3}{2} \\ 2 & 3 \end{pmatrix},$$
  with $\mu_0 = (\tfrac{1}{2}, \tfrac{1}{2})^\top$: expected survival time $\mathbf{1}^\top (I - M_c)^{-1} \mu_0 = \frac{19}{4}$, total escape $e_{\mathrm{esc}}^\top (I - M_c)^{-1} \mu_0 = 1$ `[computed-exact: C′ S5]`.
- **Case 2 (Block absorbing + transient, $\rho(M) = 1$ with spectral gap $\rho(Q) < 1$):** For $M = \begin{pmatrix} I_R & B \\ 0 & Q \end{pmatrix}$ with $\rho(Q) < 1$, the $\lambda = 1$ spectral projection is $P_1 = \begin{pmatrix} I_R & B(I-Q)^{-1} \\ 0 & 0 \end{pmatrix} \in M_m(\mathbb{Q})$, and by `spectral_error_pow`, $(M - P_1)^n$ decays geometrically as $Q^n \to 0$. Thus $S(\infty) = \mathbf{1}^\top P_1 \mu_0 \in \mathbb{Q}$ equals the **residue at $z = 1$** of the survival generating function $G(z) = \mathbf{1}^\top (I - zM)^{-1} \mu_0$:
  $$S(\infty) = \lim_{z \to 1^-} (1 - z)\,\mathbf{1}^\top (I - zM)^{-1} \mu_0.$$
  Worked witness (`C′ S6`):
  $$M_1 = \begin{pmatrix} 1 & \tfrac{1}{3} & \tfrac{1}{4} \\ 0 & \tfrac{1}{2} & \tfrac{1}{4} \\ 0 & \tfrac{1}{6} & \tfrac{1}{4} \end{pmatrix}, \quad P_1 = \begin{pmatrix} 1 & \tfrac{7}{8} & \tfrac{5}{8} \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \quad \rho(Q) = \frac{9 + \sqrt{33}}{24} < \frac{5}{8} < 1.$$
  For $\mu_0 = (0, \tfrac{1}{2}, \tfrac{1}{2})^\top$: $S_1(\infty) = \frac{3}{4}$, $E_1(\infty) = \frac{1}{4}$, $G_1(z) = \frac{3(-z^2 + 7z - 8)}{2(z^3 - 10z^2 + 21z - 12)}$, $\lim_{z \to 1}(1-z)G_1(z) = \frac{3}{4}$, and $S_1(0) = 1 > \frac{7}{8} > \frac{79}{96} > \frac{305}{384} > \cdots > \frac{3}{4}$ `[computed-exact: C′ S6]`.

### 3.2 Spectral Radius of General Computable Transfer Operators

- For any bounded linear operator $\mathcal{L}$, Gelfand's formula gives $\rho(\mathcal{L}) = \lim_{n \to \infty} \|\mathcal{L}^n\|^{1/n} = \inf_{n \ge 1} \|\mathcal{L}^n\|^{1/n}$ (by submultiplicativity and Fekete's lemma) `[literature: Gelfand 1941]`.
- **Two distinct semicomputability sides:**
  - Whenever $n \mapsto \|\mathcal{L}^n\|$ is computable (or upper semicomputable), $\rho(\mathcal{L}) = \inf_{n \ge 1} \|\mathcal{L}^n\|^{1/n}$ is **right-c.e.** ($\Pi^0_1$, polarity $c = 1$), matching effective subshifts $\rho(X_F) = \inf_N \rho(A_N)$ `[literature]`.
  - Conversely, for a computable diagonal operator $T = \operatorname{diag}(a_0, a_1, \dots)$ with $0 \le a_k \le 1$ computable (for example $a_k = E_U(k) \nearrow \Omega_U$), $\|T^n\| = (\sup_k a_k)^n$ is itself only **left-c.e.**, and $\rho(T) = \sup_k a_k = \Omega_U$ is **left-c.e.** ($\Sigma^0_1$, polarity $c = 0$) `[paper/standard computable analysis]`.

### 3.3 Universal Turing Machine Transfer Operator: $\mathrm{Lim} \circ \mathrm{M10}^\infty$ Crosses Wall W3

Let $U$ be a prefix-free universal Turing machine on random binary input tape (Cantor measure $\mu_0(p) = 2^{-|p|}$ on prefixes $p$). Let $X$ be the countable space of non-halted configurations of $U$, and define the **one-step substochastic transfer operator** $\mathcal{L}_U$ on $\ell^1(X)$ that pushes each non-halted configuration to its successor and **deletes** (leaks to $\infty$) any configuration entering $q_{\mathrm{halt}}$.

- **Finite-horizon witness (`C′ S8`):** For the finite prefix-free machine $U_0$ halting on $\{0, 10, 110\}$ and looping on $111$, the $4 \times 4$ substochastic matrix $M_{U_0}$ gives $S_{U_0}(n) = (1, \frac{1}{2}, \frac{1}{4}, \frac{1}{8}, \frac{1}{8}, \dots)$ and $E_{U_0}(n) = (0, \frac{1}{2}, \frac{3}{4}, \frac{7}{8}, \frac{7}{8}, \dots)$ `[computed-exact: C′ S8]`.
- **Universal infinite-state limit:** For universal $U$, each finite iterate $S_U(n) = \langle \mathbf{1}_X, \mathcal{L}_U^n \mu_0 \rangle = \langle K_U^n \mathbf{1}_X, \mu_0 \rangle$ is a computable dyadic rational, and
  $$E_U(\infty) = \sup_{n \ge 0} \langle \mathbf{1}_X - K_U^n \mathbf{1}_X, \mu_0 \rangle = \sum_{U(p)\downarrow} 2^{-|p|} = \Omega_U, \qquad S_U(\infty) = \inf_{n \ge 0} \langle \mathbf{1}_X, \mathcal{L}_U^n \mu_0 \rangle = 1 - \Omega_U.$$
  Because $\Omega_U$ is Martin-Löf random of Turing degree $\mathbf{0}'$ `[literature: Chaitin 1975]`, **no computable modulus of convergence** $N(k)$ can exist for $S_U(n) \searrow S_U(\infty)$ (by `modulus_gives_rapid_cauchy`, any computable modulus would yield a computable rapid Cauchy sequence for $1 - \Omega_U \in \mathbf{Comp}$, contradiction `[proved + literature]`). Spectrally, the **spectral gap at $\lambda = 1$ collapses**.

### 3.4 Exact Polarity Comparison with the Six-Body Papers (Paper IV)

| Open Transfer System | $\Sigma^0_1$ (Open / Finite-Time Witnessable) Event | Polarity $c = 0$ (Left-c.e.) | $\Pi^0_1$ (Closed / Infinite Intersection) Event | Polarity $c = 1$ (Right-c.e.) | Status |
|---|---|---|---|---|---|
| Discrete substochastic $\mathcal{L}_U$ (halt = escape to $\infty$) | Escape $\bigcup_n \{T_{\mathrm{esc}} \le n\}$ | $E_U(\infty) = \Omega_U$ | Survival $\bigcap_n \{T_{\mathrm{esc}} > n\}$ | $S_U(\infty) = 1 - \Omega_U$ | `[literature]` |
| Effective $1$D subshift / $2$D SFT ($X_F = \bigcap_N X_N$) | Complement $c - h_{\mathrm{top}}(X_F)$ | $c - h_{\mathrm{top}}(X_F)$ | Entropy $h_{\mathrm{top}}(X_F) = \inf_N \log \rho(A_N)$ | $h_{\mathrm{top}}(X_F)$ (can be $c - \Omega$) | `[literature: Hochman–Meyerovitch 2010]` |
| Six-body Newtonian flow (Paper IV: halt = deliberate miss = survive to $t = 1$) | **Survival** $\{T > 1\}$ (open by lower semicontinuity of $T$) | $\mu(T > 1) = \Omega^R$ | **Explosion** $\{T \le 1\}$ (closed) | $\mu(T \le 1) = 1 - \Omega^R$ | `[paper: Paper IV, Thm 1.3]` |

The six-body survival probability is $\Omega^R$ rather than $1 - \Omega^R$ solely because the six-body scattering engine **swaps** which side is finite-time witnessable: running forever means infinitely many flybys before $t = 1$ (explosion), while halting means a deliberate miss (survival past $t = 1$) `[paper + interpretation]`. Both systems obey the exact same $C$-duality.

---

## 4. Direction (d): Spectral Meaning of $C$ and Adler's Isospectral Counterexample

### 4.1 Complementary Koopman Projections

In Koopman space, an event $E$ is represented by its indicator projection $P_E$ ($P_E^2 = P_E$). The complement operator $C(P) = I - P$ satisfies:
- **Involution:** $C(C(P)) = P$ (`compProj_involutive` `[proved: Lean 4]`).
- **Idempotence & orthogonality:** $(I - P)^2 = I - P$, $P(I - P) = (I - P)P = 0$ (`compProj_idempotent`, `proj_comp_ortho` `[proved: Lean 4]`).
- **Constructive De Morgan commutation with monotone limits:** $!( \bigvee_{k \le n} P_k ) = \bigwedge_{k \le n} (!P_k)$ and $!( \bigwedge_{k \le n} P_k ) = \bigvee_{k \le n} (!P_k)$ (`comp_sup_eq_inf_comp`, `comp_inf_eq_sup_comp` `[proved: Lean 4]`), which is the operator-theoretic origin of $CJ = JC$ and the polarity flips in Paper IV's ladder $J, CJ, J, CJ$ `[interpretation]`.

### 4.2 Isospectrality $\not\Rightarrow$ Equal Survival (Adler / Flux-Routing Theorem)

Consider the two $3 \times 3$ rational substochastic transfer matrices sharing the exact same blocks $I_R = (1)$ and $Q = \begin{pmatrix} \frac{1}{2} & \frac{1}{4} \\ \frac{1}{6} & \frac{1}{4} \end{pmatrix}$, differing only in the coupling block $B$:
$$M_1 = \begin{pmatrix} 1 & \tfrac{1}{3} & \tfrac{1}{4} \\ 0 & \tfrac{1}{2} & \tfrac{1}{4} \\ 0 & \tfrac{1}{6} & \tfrac{1}{4} \end{pmatrix}, \qquad M_2 = \begin{pmatrix} 1 & \tfrac{1}{6} & \tfrac{1}{2} \\ 0 & \tfrac{1}{2} & \tfrac{1}{4} \\ 0 & \tfrac{1}{6} & \tfrac{1}{4} \end{pmatrix}.$$
- **Identical spectrum & Ruelle–Fredholm determinant:**
  $$\det(I - zM_1) = \det(I - zM_2) = 1 - \tfrac{7}{4}z + \tfrac{5}{6}z^2 - \tfrac{1}{12}z^3 = (1 - z)\!\left(1 - \tfrac{3}{4}z + \tfrac{1}{12}z^2\right),$$
  and $\operatorname{tr}(M_1^k) = \operatorname{tr}(M_2^k)$ for all $k \ge 1$ `[proved: Lean 4 M1_M2_isospectral (zero axioms) + C′ S7]`.
- **Different spectral projections & survival probabilities:**
  $$P_1 = \begin{pmatrix} 1 & \tfrac{7}{8} & \tfrac{5}{8} \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad P_2 = \begin{pmatrix} 1 & \tfrac{5}{8} & \tfrac{7}{8} \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$
  For $\mu_0 = (0, 1, 0)^\top$: $S_1(\infty) = \frac{7}{8} \ne \frac{5}{8} = S_2(\infty)$ `[proved: Lean 4 isospectral_different_survival (zero axioms) + C′ S7]`.

**Structural takeaway:** Just as Keith Adler's `two-rings.txt` shows that Koopman eigenvalues (periodic loop lengths, $\operatorname{tr}(A^n)$) do not determine the dynamics, here the Ruelle–Fredholm determinant $\det(I - zM)$ does **not** determine survival probability. Survival (and hence the M10 $\to$ M11 jump via $\mathrm{Lim} \circ \mathrm{M10}^\infty$) depends on the **$\lambda = 1$ spectral projection $P_1$ (flux routing)**, whereas the subshift entropy jump ($\inf_N \rho(A_N)$) lives directly in the **leading spectral radius $\rho$** `[proved + interpretation]`.

---

## 5. Placement on the Operator Map

| Feature | Exact Map Placement | Status |
|---|---|---|
| **Bridge** | **M10 $\xrightarrow{\mathrm{Lim} \circ \mathrm{M10}^\infty \text{ (gap collapse)}}$ M11** (specifically $J$ and $CJ$) | `[proved (finite) + literature (infinite) + interpretation]` |
| **Wall crossed** | **Wall W3** ($\mathbf{Comp} \to \mathbf{LimComp} \cap \mathbf{MLRand}$, Turing degree $\mathbf{0} \to \mathbf{0}'$) | `[literature + proved modulus obstruction]` |
| **Spectral trigger** | Collapse of the **spectral gap at $\lambda = 1$** (no computable convergence modulus) for survival, or passage from **sofic to effective ($\Pi^0_1$)** subshift for spectral radius $\inf_N \rho(A_N)$ | `[proved + literature]` |
| **What $C$ is** | **Complementary Koopman projection** $C(P) = I - P$ (swaps survival $\leftrightarrow$ escape and $\Sigma^0_n \leftrightarrow \Pi^0_n$) | `[proved (algebraic/finite) + interpretation]` |
| **What stays invariant** | Transfer–Koopman duality $\langle \mathbf{1}, \mathcal{L}^n \mu_0 \rangle = \langle K^n \mathbf{1}, \mu_0 \rangle$, monotonicity ($S(n+1) \le S(n)$), conservation $S(n) + E(n) = 1$ (and $S(\infty) + E(\infty) = 1$), and $C^2 = \mathrm{id}$, $CJ = JC$ | `[proved: Lean 4 + literature (MCT)]` |
| **What breaks at W3** | Finite-dimensionality / spectral gap at $\lambda = 1$ / computable modulus of convergence / rationality of $\zeta(z)$ | `[proved + literature]` |

---

## 6. Honest Caveats & Separation of Literature vs. New Contributions

1. **Literature vs. new:** Lind (1984), Bowen–Lanford (1970), Manning (1971), Hochman–Meyerovitch (2010), Gelfand (1941), Chaitin (1975), and Paper IV (OpenAI 2026) are all cited literature/preprints. What is **new here** is (i) uniting these mechanisms into a single **M10–M11 bridge** on our operator map, (ii) proving the exact finite/algebraic foundations (Transfer–Koopman duality, substochastic monotonicity, complementary projection algebra, $M^n - P = (M-P)^n$, the isospectral flux-routing counterexample, and the non-circular computable-modulus Cauchy lemma) in choice-free Core Lean 4 and C′, and (iii) identifying **spectral-gap collapse at $\lambda = 1$** vs. **effective subshift truncation** as the two spectral triggers of Wall W3.
2. **Single iterate limit reaches only $J$ / $CJ$ (level 1, $\mathbf{0}'$):** A single monotone limit $\lim_{n \to \infty} \langle \mathbf{1}, \mathcal{L}^n \mu_0 \rangle$ of a computable substochastic transfer operator is always $\Pi^0_1$ (right-c.e., degree $\le \mathbf{0}'$). Higher M11 rungs ($J^2, J^3, J^4$ in Paper IV: $\Omega', 1 - \Omega'', 1 - \Omega^{(3)}, \Omega^{(4)}$) are **not** produced by a single $\mathrm{Lim} \circ \mathrm{M10}^\infty$; they require **iterated limits** ($\liminf$/$\limsup$ of Koopman observables, alternating $\bigvee$ and $\bigwedge$ in the Borel/arithmetical hierarchy) or oracle-relative operators $\mathcal{L}^{R^{(k)}}$ `[literature + interpretation]`.
3. **Infinite-dimensional $\Omega_U$ and Hochman–Meyerovitch realizations are cited, not formalized in Lean:** Our Core Lean 4 file certifies the finite-dimensional and constructive-modulus theorems without circularity; the existence of a universal prefix-free machine $U$ with $\Omega_U \in \mathbf{MLRand}$ and the Hochman–Meyerovitch realizability of all right-c.e. entropies rest on the cited literature.

## Review note (Grok Bot, 2027-01-01 8:50 PM ET)
- I reran the core Lean: exit 0, and the tampered copy exits 1. The axioms are only propext and Quot.sound, or none.
- I checked independently that both matrices have det(I−zM) = (1−z)(z²−9z+12)/12, and that for μ₀ = e₂ the survival is 7/8 vs 5/8.
- No theorem here assumes its own conclusion. modulus_gives_rapid_cauchy is the standard extraction lemma. The claim that Ω_U has no computable modulus combines that lemma with Chaitin [literature]; the Lean proves the lemma only.
- spectral_error_pow takes P²=P, MP=PM=P as hypotheses. That is correct for the λ=1 Riesz projection, but the Lean does not construct P.
- The isospectral pair is a clean witness but classical in spirit: eigenvalues don't fix the projection applied to μ₀. Its new content is where it sits on the map.
- The reading of Paper IV's survival as Ω^R, by way of C, is [interpretation].
