# Meta-Operator Catalog: Structure-Level Moves in Operator Algebra

**Workspace:** `/workspace/research/meta-operators/`
**Date:** 2027-01-01 EST
**Notation rule:** Exact fractions and symbolic forms only — zero mathematical decimals. Every claim is labeled `[proved]`, `[verified on N terms]`, `[paper]`, `[literature]`, or `[conjecture]`.
**Companion files:** `PQ_TEST.md`, `pq_pushforward_verify.py`, `verify_sym_and_pred3.py`, `check_meta_identities.cprime`, `results.jsonl` (70/70 exact-verified records).

---

## 1. Formal Definition of a Structure

A **differential-substitution structure** is a 5-tuple
$$\mathcal{S} = \bigl(K,\; \delta,\; \{\sigma_i\}_{i \in I},\; \{u_i\}_{i \in I},\; \mathcal{E}\bigr)$$
consisting of:
1. A characteristic-$0$ **differential field** $(K, \delta)$, where $\delta: K \to K$ is a derivation;
2. A family of **injective field endomorphisms** $\{\sigma_i\}_{i \in I}$ of $K$;
3. A family of **twist factors** $\{u_i\}_{i \in I} \subset K^\times$ satisfying the intertwining relation
   $$\delta(\sigma_i(a)) = u_i \cdot \sigma_i(\delta(a)) \qquad (\forall a \in K,\; i \in I);$$
4. A set of **seed equations** $\mathcal{E} = \{L_m(f_m) = r_m\}$ with $L_m \in \mathcal{A}(\mathcal{S})$ and $r_m \in K$.

When $I$ is finite and the $\sigma_i$ pairwise commute ($\sigma_i \sigma_j = \sigma_j \sigma_i$), the associated operator ring
$$\mathcal{A}(\mathcal{S}) = K\langle \delta, \{\sigma_i\}_{i \in I} \rangle$$
is an **iterated Ore extension** (proved in Lean 4 to have no zero divisors, satisfy the Left Ore property, and be closed under $+, \cdot, \delta, \sigma_i$ in `ore-lean-general/NonConstOre.lean` `[proved]`).

A **meta-operator** $M: \mathcal{S} \mapsto \mathcal{S}'$ is a structure-level transformation that maps a structure $\mathcal{S}$ (possibly failing Left Ore, finite generation, or D-finiteness) to a new structure $\mathcal{S}'$ in which target objects fit and admit exact operator pushforward.

---

## 2. The Catalog (M1–M9)

### M1 — Invariant-Coordinate Quotient (Hauptmodul / Group-Orbit Reduction)
- **Definition:** Given a structure over $K(\tau)$ acted on by a (possibly non-abelian) symmetry group $G$ (e.g. $PSL_2(\mathbb{Z})$, $\Gamma(2)$, or a lattice $\Lambda$) and a $G$-invariant generator $t \in K(\tau)^G$ (Hauptmodul such as $t = \tfrac{1728}{j(\tau)}$ or $\lambda = \tfrac{\theta_2^4}{\theta_3^4}$, or $x = \wp(z)$), restrict the coefficient field to $K(t) \subseteq K(\tau)^G$ and replace $\delta_\tau$ by $D_t = (\delta_\tau t)^{-1} \delta_\tau$. Every $g \in G$ then satisfies $\sigma_g(f(t)) = f(g \cdot t) = f(t)$, collapsing the $G$-action to the identity.
- **Inputs $\to$ Outputs:** Non-abelian $G$-structure $(K(\tau), \delta_\tau, G) \longrightarrow$ trivial-action Weyl structure $(K(t), D_t, \emptyset)$ (i.e. $k = 0$ `MultiDDFieldCtx`).
- **Preserves / Repairs:** **Repairs** no zero divisors and Left Ore (maps non-Ore $K\langle X, Y\rangle$ to Euclidean domain $K(t)\langle D_t\rangle$ `[proved in Lean 4: invariance_collapse]`); **creates** D-finiteness for integer-weight modular and quasimodular forms `[proved in C′ & Lean 4]`; preserves exactness.
- **Where used:** `modular-bridge/BRIDGE.md`, `modular-bridge/lean/ModularBridge.lean` (`invariance_collapse`, `change_of_var_preserves_dfinite`), `cgmp-proofs/check_modular.c`, `/workspace/cprime-compiler/proofs/check_modular.cprime`.

### M2 — Mellin / Laplace Integral Transform
- **Definition:** Maps a function-space structure $(K(x), D_x, \{S_{a_i}\})$ with dilations $S_a f(x) = f(ax)$ ($a > 0$) to the dual spectral structure in $s$ via $\mathcal{M}[f](s) = \int_0^\infty x^{s-1} f(x)\,dx$ (or Laplace $x = e^{-t}$ followed by Mellin):
  $$S_a \longmapsto a^{-s} \text{ (scalar multiplication)}, \qquad x D_x \longmapsto -s, \qquad D_x \longmapsto -(s-1) T_{-1},$$
  where $T_{-1} F(s) = F(s-1)$. For Mahler $\sigma_k(x) = x^k$, setting $x = e^{-t}$ converts $\sigma_k$ into the dilation $t \mapsto kt$, whose Mellin transform is $k^{-s}$.
- **Inputs $\to$ Outputs:** Dilation/Mahler Ore structure in $x \longrightarrow$ shift-difference / meromorphic **pole-comb** structure in $s$, turning $(1 - c S_a) f = g$ into $\mathcal{M}[f](s) = \frac{\mathcal{M}[g](s)}{1 - c a^{-s}}$.
- **Preserves:** Exactness `[paper]`; maps pure dilation equations to commutative algebraic denominators (pole combs); maps $D_x$ to shift $T_{-1}$ (still Left Ore in $\mathbb{Q}(s)[a^{-s}]\langle T_{-1}\rangle$ `[paper]`). **Does not preserve** D-finiteness in $s$ in general (e.g. $\Gamma(s)$ and $\zeta(s)$ are differentially transcendental in $s$ `[literature: Hölder 1887]`).
- **Where used:** `structure-universality/UNIVERSALITY.md` (Families A1–A4, C1–C5, E1–E2), `coefficient-patterns/PATTERNS_v2.md`, `bridges/`.

### M3 — Directed Union (Inductive Limit over Finite Subsets)
- **Definition:** Given an infinite pairwise-commuting family $\{\sigma_i\}_{i \in I}$ with twists $\{u_i\}_{i \in I}$ over $(K, \delta)$, form the inductive limit of the finite-subset Ore algebras:
  $$\mathcal{A}_\infty = \varinjlim_{F \subset_{\mathrm{fin}} I} K\langle \delta, \{\sigma_i\}_{i \in F} \rangle.$$
- **Inputs $\to$ Outputs:** Directed system of finitely generated Ore structures $\{\mathcal{S}_F\}_{F \subset_{\mathrm{fin}} I} \longrightarrow$ infinitely generated Ore structure $\mathcal{S}_\infty$.
- **Preserves:** No zero divisors, Left Ore property (`inf_left_ore_directed` `[proved in Lean 4]`), closure under $+, \cdot, \delta, \sigma_i$, and exactness. **Does not preserve** finite generation or finite-dimensional degree balls (`inf_ball_infinite` `[proved in Lean 4]`).
- **Where used:** `ore-lean-general/InfiniteAndNonCommuting.lean` (`InfDDFieldCtx`, `inf_left_ore_directed`), `structure-universality/UNIVERSALITY.md` (Family E2: full $\zeta(s)$ and $L(s, \chi_4)$).

### M4 — Change of Derivation ($\delta \mapsto \tilde{\delta} = g \cdot \delta$)
- **Definition:** Given $g \in K^\times$, replace the derivation $\delta$ by $\tilde{\delta} = g \delta$. The twist factor transforms as
  $$\tilde{u}_i = \frac{g}{\sigma_i(g)} \cdot u_i.$$
  Key specialization: for Mahler $\sigma_k(x) = x^k$ with $u_k = k x^{k-1}$, choosing $g = x$ ($\theta = x D_x$) yields $\tilde{u}_k = \frac{x}{x^k} \cdot k x^{k-1} = k \in \mathbb{Q}^\times$, flattening a **non-constant** twist into a **constant** twist `[proved]`.
- **Inputs $\to$ Outputs:** $(K, \delta, \{\sigma_i\}, \{u_i\}) \longrightarrow (K, g\delta, \{\sigma_i\}, \{\frac{g}{\sigma_i(g)} u_i\})$.
- **Preserves:** **Ring isomorphism** of $\mathcal{A}(\mathcal{S})$ over $K$ (since $g \in K^\times$ is invertible), hence preserves no zero divisors, Left Ore, D-finiteness, finite generation, and exactness `[proved]`.
- **Where used:** `structure-universality/UNIVERSALITY.md` (Family C: Mahler C1–C5), `ore-lean-general/NonConstOre.lean`, `ore-lean-general/MahlerExample.lean`.

### M5 — Gauge Transformation by Hyperexponential Factors ($f \mapsto \phi \cdot f$)
- **Definition:** Given $\phi$ with logarithmic derivative $r = \delta(\phi)/\phi \in K$ and multiplicative twist $c_i = \sigma_i(\phi)/\phi \in K^\times$ (e.g. $(1-t)^{1/2}$, $t/1728$, $(\lambda(1-\lambda))^{1/6}$, $e^{\rho x}$, $\Gamma$-gauge), conjugate every operator $L \in \mathcal{A}(\mathcal{S})$ to $L_\phi = \phi^{-1} L \phi$ via the ring automorphism
  $$\delta \longmapsto \delta + r, \qquad \sigma_i \longmapsto c_i \sigma_i.$$
- **Inputs $\to$ Outputs:** $(\mathcal{S}, L(f) = 0) \longrightarrow (\mathcal{S}, L_\phi(\phi^{-1} f) = 0)$ inside the **same** Ore algebra $\mathcal{A}(\mathcal{S})$.
- **Preserves:** Ring automorphism of $\mathcal{A}(\mathcal{S})$, no zero divisors, Left Ore, D-finiteness, operator order, finite generation, and exactness `[proved]`.
- **Where used:** `modular-bridge/BRIDGE.md` ($E_6$, $\Delta$, $E_2$, $\eta^2$), `coefficient-patterns/PATTERNS_v2.md` (`DD_gamma_gauge`, exponential rates $e^{\rho x}$), `cgmp-proofs/check_modular.c`.

### M6 — Symmetric Powers & Tensor Products ($\operatorname{Sym}^k$, $\otimes$)
- **Definition:** Given differential modules $(M_1, \nabla_1), (M_2, \nabla_2)$ over $(K, \delta)$ (annihilated by $L_1, L_2 \in K\langle \delta \rangle$ of orders $d_1, d_2$), form the tensor product $M_1 \otimes_K M_2$ (order $\le d_1 d_2$, annihilating $f_1 f_2$) and the $k$-th symmetric power $\operatorname{Sym}^k(M)$ (order $\le \binom{d+k-1}{k}$; for $d=2$, order $k+1$, annihilating $f^k$ and all degree-$k$ homogeneous polynomials in $f, \delta f$).
- **Inputs $\to$ Outputs:** Finite-dimensional $K\langle \delta \rangle$-modules $\longrightarrow$ finite-dimensional $K\langle \delta \rangle$-modules of bounded order.
- **Preserves:** No zero divisors, Left Ore (remains in $K\langle \delta \rangle$), D-finiteness, finite generation, exactness `[proved]`.
- **Where used:** `modular-bridge/BRIDGE.md` ($E_4 = \operatorname{Sym}^4(y)$ order 5, $E_6$ via $\operatorname{Sym}^6(y)$ order 7, $\Delta$ via $\operatorname{Sym}^{12}(y)$ order 13, $E_2$ via $\operatorname{Sym}^2(y)$ order 3), `cgmp-proofs/check_modular.c`, `/workspace/cprime-compiler/proofs/check_modular.cprime`.

### M7 — Borel Transform ($\mathcal{B}$: EGF $\leftrightarrow$ OGF)
- **Definition:** Formal termwise bijection $\mathcal{B}: \sum_{n \ge 0} a_n x^n \longmapsto \sum_{n \ge 0} a_n \frac{x^n}{n!}$ (and inverse $\mathcal{B}^{-1}$) with exact operator dictionary:
  $$D_{\mathrm{EGF}} \leftrightarrow \frac{1 - \mathrm{ev}_0}{x}, \qquad x_{\mathrm{EGF}} \leftrightarrow x^2 D_{\mathrm{OGF}} + x, \qquad S_a \leftrightarrow S_a, \qquad e^{\rho x} \text{ (EGF)} \leftrightarrow \text{fractional-linear shift } x \mapsto \frac{x}{1-\rho x} \text{ (OGF)}.$$
- **Inputs $\to$ Outputs:** OGF Ore structure $\longleftrightarrow$ EGF Ore structure (exchanges irregular/regular singularities and converts exponential factors $e^{\rho x}$ to rational/Möbius shifts).
- **Preserves:** Exactness `[proved]`, D-finiteness for $k=0$ Weyl algebra `[literature]`, and Ore pushforward for Cantor/Takagi benchmarks `[proved in cgmp-proofs/steps.c]`.
- **Where used:** `coefficient-patterns/PATTERNS_v2.md` (`cantor_egf`/`cantor_ogf`, `takagi_egf`/`takagi_ogf`, operator `B`), `cgmp-proofs/steps.c`.

### M8 — Fixed-Point / Resolvent Closure ($\operatorname{Fix}(\cdot; W)$)
- **Definition:** Internal closure move inside $\mathcal{A}(\mathcal{S})$: given $L(f) = 0$ and a contraction/operator $W$ (e.g. $J, J^2, J_q, S_a, M_x$) defining $g = (1 - W)^{-1} f$ via $(1 - W) g = f$, pull $L$ back along $1 - W$ (clearing inverses by Left Ore) to obtain $L_{\mathrm{Fix}}(g) = 0$ inside the **same** Ore algebra $\mathcal{A}(\mathcal{S})$.
- **Inputs $\to$ Outputs:** $(\mathcal{S}, L(f) = 0, W) \longrightarrow (\mathcal{S}, L_{\mathrm{Fix}}(g) = 0)$.
- **Preserves:** Structure $\mathcal{S}$ unchanged; preserves no zero divisors, Left Ore, D-finiteness/Ore-finiteness, finite generation, and exactness `[proved in Lean 4: ore-lean/MultiBaseFixClosure.lean, ore-lean-general/ConstantTwistInstantiations.lean]`.
- **Where used:** `ore-lean/MultiBaseFixClosure.lean`, `coefficient-patterns/PATTERNS_v2.md` (all 42 Fix branches in the 943-word fractal benchmark), `structure-universality/UNIVERSALITY.md`.

### M9 — Exponential Adjunction over a D-Finite Field (NEW)
- **Definition:** Given a base differential field $(K, \delta)$ (e.g. $\mathbb{Q}(t)$), first pass to a **finitely generated D-finite differential field extension** $F = K(y_1, \dots, y_r) \supset K$ closed under $\delta$ (for example $F_t = \mathbb{Q}(t, s, y, y')$ with $s^2 = 1-t$ and $y = {}_2F_1(\tfrac{1}{12}, \tfrac{5}{12}; 1; t)$, or $F_q = \mathbb{Q}(q, E_2, E_4, E_6)$). Then adjoin a hyperexponential element $P$ solving the first-order linear ODE
  $$(\delta - a) P = 0, \qquad a \in F \setminus K.$$
  This places $P$ inside the extended differential Weyl algebra $F\langle \delta \rangle$.
- **Inputs $\to$ Outputs:** $(K, \delta)$ + D-finite field $F \supset K$ + $a \in F \longrightarrow$ extended Ore structure $(F, \delta, \emptyset)$ with seed $(\delta - a) P = 0$.
- **Preserves:** **Preserves** no zero divisors and Left Ore (in fact $F\langle \delta \rangle$ is a left & right Euclidean Ore domain for any differential field $F$ `[proved in Lean 4: NonConstOre.lean at k=0]`), exactness, and finite generation. **Breaks** D-finiteness over the *original* base field $K$ (replaces it by $F$-finiteness / order-1 over $F$).
- **Factorization:** M9 factors canonically as **M9a (D-finite field extension $K \hookrightarrow F$)** followed by **M5 (hyperexponential gauge over $F$)**. It is **genuinely new** relative to M1–M8 because none of M1–M8 enlarges $K$ to a transcendental D-finite differential field $F$.
- **Where used:** `meta-operators/PQ_TEST.md` ($P(q)$, $P(t)$, $\eta(t)$, $P_2(q)$, $P_{24}(q)$, $M_3(q)$, overpartitions $\overline{P}(\lambda)$).

---

## 3. Preservation Table

| Meta-Op | No Zero Divisors | Left Ore | D-Finiteness over $K$ | Finite Generation | Exactness | Status |
|---|---|---|---|---|---|---|
| **M1** (Hauptmodul quotient) | **Repairs** (non-Ore $\to$ Ore) | **Repairs** | **Creates** (modular $\to$ Fuchsian) | Preserves | Preserves | `[proved: Lean 4 + C′]` |
| **M2** (Mellin / Laplace) | Preserves | Preserves (shift ring) | **Breaks** (in $s$: $\Gamma, \zeta$) | Preserves | Preserves | `[paper + verified]` |
| **M3** (Directed union) | Preserves | Preserves | N/A (infinite $\sigma$) | **Breaks** | Preserves | `[proved: Lean 4]` |
| **M4** (Derivation $\delta \mapsto g\delta$) | Preserves (iso) | Preserves (iso) | Preserves | Preserves | Preserves | `[proved]` |
| **M5** (Gauge $f \mapsto \phi f$) | Preserves (auto) | Preserves (auto) | Preserves | Preserves | Preserves | `[proved: C′]` |
| **M6** ($\operatorname{Sym}^k, \otimes$) | Preserves | Preserves ($k=0$) | Preserves | Preserves | Preserves | `[proved: C′]` |
| **M7** (Borel $\mathcal{B}$) | Preserves | Preserves ($k=0$) | Preserves ($k=0$) | Preserves | Preserves | `[proved / literature]` |
| **M8** ($\operatorname{Fix}(\cdot; W)$) | Preserves (same ring) | Preserves | Preserves | Preserves | Preserves | `[proved: Lean 4]` |
| **M9** (Exp. adjunction) | Preserves ($F\langle\delta\rangle$) | Preserves (Euclidean) | **Breaks over $K$** ($F$-finite) | Preserves | Preserves | `[proved: Lean 4 + C′]` |

---

## 4. Composition Table (M1–M9)

Legend:
- **COMM**: commutes ($M_i \circ M_j = M_j \circ M_i$)
- **INTW**: intertwines with an explicit parameter shift
- **SEQ**: non-commuting; meaningful in a specific order (composite produces a stronger bridge)
- **NO-COMM**: fails to commute (explicit obstruction witness)
- **INV / PART-INV**: inverse or partial-inverse within the same family
- **COMP**: composes to another element of the same family (group/monoid law)

| $M_i \circ M_j$ | **M1** | **M2** | **M3** | **M4** | **M5** | **M6** | **M7** | **M8** | **M9** |
|---|---|---|---|---|---|---|---|---|---|
| **M1** | **COMP** (tower $G_1 \subset G_2$) | **NO-COMM** ($q\mapsto t$ breaks Mellin) | **COMM** (if $G$ commutes with $\sigma_i$) | **INTW** (chain rule $D_t = (t')^{-1} D_\tau$) | **INTW** (weight cocycle) | **COMM** (after M1, $\operatorname{Sym}^k$ in $t$) | **NO-COMM** (nonlinear $q\mapsto t$) | **SEQ** (M8 after M1) | **SEQ** (M9 after M1: $P(t)$) |
| **M2** | **NO-COMM** ($\zeta(s)\zeta(s-1)$) | **INV** ($\mathcal{M}^{-1}\circ\mathcal{M}=\mathrm{id}$) | **COMM** (Euler product $\prod_p$) | **INTW** ($xD \leftrightarrow -s$) | **INTW** ($x^\alpha \leftrightarrow s+\alpha$) | **NO-COMM** (product $\to$ Mellin conv.) | **PART-INV** (Laplace links EGF/OGF) | **INTW** ($(1-cS_a)^{-1} \leftrightarrow (1-ca^{-s})^{-1}$) | **NO-COMM** (exp $\notin$ Mellin comb) |
| **M3** | **COMM** (if invariant) | **COMM** ($\varinjlim \mathcal{M}$) | **COMP** (idempotent limit) | **COMM** (if $g$ fixed) | **COMM** (if $\phi$ compatible) | **COMM** (on $k=0$ factor) | **COMM** (termwise) | **COMM** (finite-word Fix) | **COMM** (extends $K \to F$) |
| **M4** | **INTW** (chain rule) | **INTW** ($xD \leftrightarrow -s$) | **COMM** | **COMP / INV** ($g_1 g_2$, $g^{-1}$) | **COMM** `[proved in C′ ID_5]` | **INTW** (re-expresses $\nabla$) | **NO-COMM** (changes $xD$ vs $D$) | **COMM** (iso of ring) | **COMM** (extends $g\delta$ to $F$) |
| **M5** | **INTW** (weight cocycle) | **INTW** (shift in $s$) | **COMM** | **COMM** `[proved in C′ ID_5]` | **COMP / INV** ($\phi_1\phi_2$, $\phi^{-1}$) | **INTW** `[proved in C′ ID_6]` | **NO-COMM** ($e^{\rho x} \leftrightarrow \frac{1}{1-\rho x}$) | **INTW** (conjugates $W$) | **COMP** (M5 over $F$ absorbs into M9) |
| **M6** | **COMM** (in $t$) | **NO-COMM** (conv. in $s$) | **COMM** | **INTW** | **INTW** ($\operatorname{Sym}^k(\phi M)=\phi^k\operatorname{Sym}^k(M)$) | **COMP** (plethysm / $\otimes$) | **NO-COMM** (Hadamard vs Cauchy) | **SEQ** (M8 after M6) | **SEQ** (M9 after M6: $M_3(t)$) |
| **M7** | **NO-COMM** | **PART-INV** (Laplace) | **COMM** | **NO-COMM** | **NO-COMM** | **NO-COMM** | **INV** ($\mathcal{B}^{-1}\circ\mathcal{B}=\mathrm{id}$) | **INTW** (maps Fix($W$) to Fix($\mathcal{B}W\mathcal{B}^{-1}$)) | **NO-COMM** (Borel of $P(q)$) |
| **M8** | **SEQ** (M8 after M1) | **INTW** (pole comb) | **COMM** | **COMM** | **INTW** | **SEQ** | **INTW** | **COMP** (nested Fix) | **SEQ** (M8 inside $F\langle\delta\rangle$ `[verified]`) |
| **M9** | **SEQ** (M9 after M1) | **NO-COMM** | **COMM** | **COMM** | **COMP** (gauge over $F$) | **SEQ** (M9 after M6) | **NO-COMM** | **SEQ** (M8 after M9: 15/15 words) | **COMP** (tower $K \subset F_1 \subset F_2$) |

### Key Composition Proofs & Witnesses
1. **M4–M5 Commutation `[proved in C′: check_meta_identities.cprime ID_5]`:** For $\tilde{\delta} = g\delta$ and $\phi$ with $\delta(\phi)/\phi = r$, $\tilde{\delta}(\phi)/\phi = gr$, so $\mathrm{M5}_\phi(\mathrm{M4}_g(\delta)) = g\delta + gr = g(\delta + r) = \mathrm{M4}_g(\mathrm{M5}_\phi(\delta))$.
2. **M5–M6 Intertwining `[proved in C′: check_meta_identities.cprime ID_6 for k=2]`:** For any order-2 operator $L = D^2 + p_1 D + p_0$ and gauge $\phi$ with $\phi'/\phi = r$, $\operatorname{Sym}^2(\mathrm{M5}_\phi(L)) = \mathrm{M5}_{\phi^2}(\operatorname{Sym}^2(L))$. General $k$: $\operatorname{Sym}^k(\phi M) \cong \phi^k \otimes \operatorname{Sym}^k(M)$ `[paper]`. Used directly for $E_6 = (1-t)^{1/2} y^6$ and $\Delta = \tfrac{t}{1728} y^{12}$.
3. **M1–M2 Non-Commutation `[proved by witness]`:** Under M1, $\Sigma_1(q) = \sum \sigma_1(n) q^n$ becomes order-3 inhomogeneous D-finite in $t = 1728/j$. Under M2 ($q = e^{-x}$, Mellin in $x$), $\mathcal{M}[\Sigma_1](s) = \Gamma(s)\zeta(s)\zeta(s-1)$. Because $t(q) = 1728 q - 1285632 q^2 + \cdots$ is nonlinear in $q$, $\mathcal{M}[f(t(e^{-x}))](s) \neq \mathcal{M}[f(e^{-x})](s)$, so M1 does not produce a finite Mellin comb for $\zeta(s)\zeta(s-1)$.
4. **M4 & M5 Group/Inverse Laws `[proved]`:** $\mathrm{M4}_{g_1} \circ \mathrm{M4}_{g_2} = \mathrm{M4}_{g_1 g_2}$ with inverse $\mathrm{M4}_{g^{-1}}$; $\mathrm{M5}_{\phi_1} \circ \mathrm{M5}_{\phi_2} = \mathrm{M5}_{\phi_1 \phi_2}$ with inverse $\mathrm{M5}_{\phi^{-1}}$.
5. **M9 $\circ$ M5 Absorption `[proved]`:** Any M5 gauge $\phi$ over $K$ has $\phi'/\phi \in K \subset F$, so $\mathrm{M5}_\phi$ is absorbed into $\mathrm{M9}$ by replacing $a \mapsto a + \phi'/\phi \in F$.
6. **M8 $\circ$ M9 Pushforward `[proved in C′ ID_2–4; verified on N >= 200 terms]`:** Because M9 lands in the Euclidean Ore domain $F\langle \delta \rangle$, every M8 closure ($\operatorname{Fix}(\cdot; J)$, $\operatorname{Fix}(\cdot; J^2)$, $\operatorname{Fix}(\cdot; M_x)$) and every operator word in $F\langle \delta \rangle$ pushes forward exactly.

---

## 5. Minimal Generating Set

Analyzing independence among M1–M9:
- **M8 ($\operatorname{Fix}$)** is **not** a structure-changing generator: it is an *internal* Left-Ore closure inside a fixed $\mathcal{A}(\mathcal{S})$ `[proved in Lean 4]`.
- **M7 (Borel $\mathcal{B}$)** is an independent *formal algebraic* generator on $\mathbb{Q}[[x]]$, though analytically $\mathcal{B}^{-1}$ is a Laplace integral (a specialization of **M2**).
- **M1, M2, M3, M4, M5, M6, M9** are **mutually independent** `[paper]`:
  - Only **M1** quotients a non-abelian group action to restore Left Ore.
  - Only **M2** maps dilations to spectral pole combs.
  - Only **M3** passes from finite to infinite generating sets $\{\sigma_i\}$.
  - Only **M4** rescales $\delta \mapsto g\delta$ to flatten non-constant twists.
  - Only **M5** shifts $\delta \mapsto \delta + r$ ($r \in K$) preserving $K$ and D-finiteness.
  - Only **M6** builds nonlinear algebraic powers ($\operatorname{Sym}^k$) inside $K\langle\delta\rangle$.
  - Only **M9** enlarges the coefficient field $K \hookrightarrow F$ to a transcendental D-finite field and adjoins a hyperexponential $P$ (factoring as $\mathrm{M9} = \mathrm{M5}_F \circ \mathrm{M9a}$).

**Minimal Inter-Structure Generating Set:**
- **8 generators** (keeping formal Borel M7 separate from analytic Mellin M2): $\{\mathrm{M1}, \mathrm{M2}, \mathrm{M3}, \mathrm{M4}, \mathrm{M5}, \mathrm{M6}, \mathrm{M7}, \mathrm{M9}\}$.
- **7 generators** (if M7 is viewed as the formal Laplace specialization of M2): $\{\mathrm{M1}, \mathrm{M2}, \mathrm{M3}, \mathrm{M4}, \mathrm{M5}, \mathrm{M6}, \mathrm{M9}\}$.
- Plus **M8** as the universal *intra-structure* Left-Ore closure operator.

---

## 6. Bridge $\to$ Generator Word Map

Every bridge found in our research so far is explicitly realized by a word in the generators (applied right-to-left):

| Bridge / Family | Target Object(s) | Generator Word | Verification Status |
|---|---|---|---|
| **Cantor / Takagi EGF** (943 words) | $C(x), T(x)$ + all 943 words | $\mathrm{M8}^* \circ \mathrm{M5}_{e^{\rho x}}$ (comb via $\mathrm{M2}$) | `[proved: 943/943 in C′ & Lean 4]` |
| **Cantor / Takagi OGF** | $C_{\mathrm{OGF}}(x), T_{\mathrm{OGF}}(x)$ | $\mathrm{M8}^* \circ \mathrm{M7}^{-1} \circ \mathrm{M5}_{e^{\rho x}}$ | `[proved: C′]` |
| **Universality Family A1, A3, A4** | Unequal Cantor, Weierstrass analog, de Rham $L_{1/3}$ | $\mathrm{M8}^* \circ \mathrm{M5}_{e^{\rho x}}$ (comb via $\mathrm{M2}$) | `[proved: 45/45 in C′]` |
| **Universality Family A2** | Incommensurate IFS ($\tfrac{1}{2}, \tfrac{1}{3}$) | $\mathrm{M8}^* \circ \mathrm{M5}_{e^{2x/3}}$ (quasi-periodic via $\mathrm{M2}$) | `[proved: 15/15 in C′]` |
| **Universality Family B1–B4** | Bivariate $P(x;q)$, $\theta_+$, Rogers–Ramanujan, $e_q, E_q$ | $\mathrm{M8}^* \circ \mathrm{id}$ in $\mathbb{Q}(x)\langle D, S_q \rangle$ | `[proved: 96/96 in C′ & Lean 4]` |
| **Universality Family C1–C5** | Mahler: Thue–Morse, $\sum x^{2^n}$, Stern, Baum–Sweet, Rudin–Shapiro | $\mathrm{M8}^* \circ \mathrm{M4}_{x}$ (comb via $\mathrm{M2}$) | `[proved: 75/75 in C′ & Lean 4]` |
| **Universality Family D1–D6** | Classical D-finite ($e^x, J_0, \mathrm{Ai}, {}_2F_1, P_{1/2}$, Catalan) | $\mathrm{M8}^* \circ \mathrm{id}$ ($k=0$ control) | `[proved: 105/105 in C′ & Lean 4]` |
| **Universality Family E1** | Finite $B$-smooth Euler products ($\{2,3\}, \{2,3,5\}$) | $\mathrm{M8}^* \circ \mathrm{M2}^{-1}$ | `[proved: 16/16 in C′]` |
| **Universality Family E2** | Full $\zeta(s)$, $L(s, \chi_4)$ | $\mathrm{M2} \circ \mathrm{M3}$ | `[proved: Lean 4 directed union]` |
| **Modular Bridge: $E_4^{1/4}, \theta_3^2$** | $ {}_2F_1(\tfrac{1}{12}, \tfrac{5}{12}; 1; t)$, $ {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; \lambda)$ | $\mathrm{M8}^* \circ \mathrm{M1}$ | `[proved: C′ & Lean 4; q-id literature]` |
| **Modular Bridge: $E_4$** | Weight 4 (order 5) | $\mathrm{M8}^* \circ \mathrm{M6}_{\operatorname{Sym}^4} \circ \mathrm{M1}$ | `[proved: C′]` |
| **Modular Bridge: $E_6, \Delta, E_2, \Sigma_1$** | Orders 7, 13, 3, 3 inhom / 4 hom | $\mathrm{M8}^* \circ \mathrm{M5}_\phi \circ \mathrm{M6}_{\operatorname{Sym}^k} \circ \mathrm{M1}$ | `[proved: C′]` |
| **Modular Bridge: $\eta^2$** | Weight 1 (order 2 in $\lambda$) | $\mathrm{M8}^* \circ \mathrm{M5}_{(\lambda(1-\lambda))^{1/6}} \circ \mathrm{M1}$ | `[proved: C′]` |
| **NEW — Partition $P(q)$ & $P_k(q)$** | $\prod (1-q^n)^{-k}$ ($k=1,2,24$) | $\mathrm{M8}^* \circ \mathrm{M9}_{F_t} \circ \mathrm{M5} \circ \mathrm{M6}_{\operatorname{Sym}^2} \circ \mathrm{M1}$ | `[verified on N >= 200; IDs proved in C′]` |
| **NEW — Dedekind $\eta(t)$** | Weight $\tfrac{1}{2}$ (order 1 in $F_t\langle D_t\rangle$) | $\mathrm{M8}^* \circ \mathrm{M9}_{F_t} \circ \mathrm{M1}$ | `[verified on N >= 200]` |
| **NEW — Twisted Euler $M_3(q)$** | $\prod (1-q^n)^{-n^2}$ ($\Sigma_3$) | $\mathrm{M8}^* \circ \mathrm{M9}_{F_t} \circ \mathrm{M6}_{\operatorname{Sym}^4} \circ \mathrm{M1}$ | `[verified on N >= 200]` |
| **NEW — Overpartitions $\overline{P}(q)$** | $\prod \tfrac{1+q^n}{1-q^n} = \theta_4(q)^{-1}$ | $\mathrm{M8}^* \circ \mathrm{M9}_{F_\lambda} \circ \mathrm{M5}_{(1-\lambda)^{-1/4}} \circ \mathrm{M1}$ | `[verified on N >= 200]` |
| **NEW — Weierstrass $\wp(z)$** | $\wp'(x) = (4x^3-g_2 x-g_3)^{1/2}$, $z(x)$ | $\mathrm{M5} \circ \mathrm{M1}_{x=\wp(z)}$ | `[proved symbolically]` |

---

## 7. What the Catalog Does NOT Yet Explain (Explicit Gaps)

1. **Minkowski's $?(x)$:** The conjugacy $y = ?(x)$ is an M1-like quotient to the dyadic map, but $?'(x) = 0$ almost everywhere `[literature: Denjoy 1938, Salem 1943]`, so there is no differential-field chain rule $D_y = (?'(x))^{-1} D_x$ to pull equations back to the $x$-moments. Bridging $?(x)$ requires a **transfer-operator / Ruelle–Perron–Frobenius** meta-operator not in M1–M9.
2. **Combined Dilation + Mahler Algebra ($S_a$ and $\sigma_k$):** The relation $S_a \sigma_k = \sigma_k S_{a^k}$ generates the non-abelian solvable Baumslag–Solitar group $BS(1, k)$. None of M1–M9 handles solvable non-abelian Ore extensions (currently investigated in a separate track).
3. **Dirichlet Series $\zeta(s)\zeta(s-1)$ (and $\zeta(s)\zeta(s-k)$):** Because M1 and M2 do not commute, bridging the Lambert series $\Sigma_1(t), \Sigma_3(t)$ does not produce a finite Mellin pole comb for the Dirichlet series.
4. **MacMahon's Plane Partition Function $M(q) = \prod_{n \ge 1} (1-q^n)^{-n}$:** Its logarithmic derivative is $\theta_q \log M = \Sigma_2(q) = \sum \sigma_2(n) q^n$. Because the index $2$ is even, $\Sigma_2$ is neither modular nor quasimodular for $SL_2(\mathbb{Z})$ `[literature]`, so M1 + M9 does **not** bridge $M(q)$ (a sharp falsifiable boundary of our catalog).
5. **Analytic Classical Identities:** The identities $\theta_3^2 = {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; \lambda)$ and $E_4 = {}_2F_1(\tfrac{1}{12}, \tfrac{5}{12}; 1; t)^4$ enter M1 as `[literature; verified on N=65..211]` inputs rather than purely algebraic consequences of M1–M9.

---

## 8. M11 — Oracle Jump Layer, and the Flux Relation (NEW)

**Added:** 2027-01-01 4:25 PM ET. Full derivation: [`../nbody-experiments/MAP_INTEGRATION.md`](../nbody-experiments/MAP_INTEGRATION.md).

### M11 — Oracle Jump Layer (jump $J$ and reflection $C$)
- **Definition:** A state is a pair $(h, c)$: $h \ge 0$ is a jump level, and $c \in \{0, 1\}$ records whether the probability is a universal halting probability relative to $R^{(h)}$ ($c = 0$, value $\Omega^{R^{(h)}}$) or its reflection ($c = 1$, value $1 - \Omega^{R^{(h)}}$). The generators are
  $$J(h, c) = (h+1,\, c), \qquad C(h, c) = (h,\, 1-c).$$
- **Relations:** $C^2 = \mathrm{id}$, $JC = CJ$, and $JC(h, c) = (h+1,\, 1-c)$. The monoid $\langle J, C \rangle$ is commutative, with unique normal form $C^{\varepsilon} J^{k}$, $\varepsilon \in \{0,1\}$, $k \ge 0$, hence isomorphic to $\mathbb{N} \times \mathbb{Z}/2\mathbb{Z}$ `[proved from the definitions; computed-exact in C′: ../nbody-experiments/map/proofs/ladder_JC.cprime, L1, L2, L6]`.
- **Where it acts:** Paper IV, Theorem `1:prob`, the ladder $\Omega^R$, $\Omega^{R'}$, $1-\Omega^{R''}$, $1-\Omega^{R^{(3)}}$, $\Omega^{R^{(4)}}$. From $(0,0)$ the rungs are $J^0$, $J$, $C J^2$, $C J^3$, $J^4$, and the steps are $J,\, CJ,\, J,\, CJ$ `[paper for the ladder; computed-exact for the words]`.
- **Step rule:** apply $J$, and apply $C$ as well exactly when the next event's probability lies on the opposite side of the reflection. The reflected side is the side on which the complement of the event is enumerated: the limiting-power event $0 < u = v < \infty$ (Paper IV §10) and the atoms (Theorem `11:fourth`). The direct side is the side enumerated from below: strict cuts, and $\Sigma^0_n$ targets including the rationals (Theorem `12:higher`). Corollary `12:finite` states the choice as a universal halting probability or its reflection at each jump `[paper; interpretation for the rule as an operator statement]`.
- **Preserves:** the jump level increases by exactly $1$ at every step. **Changes:** the reflection bit, exactly when the side changes. No single fixed element of the monoid gives all four steps.
- **Relation to M10:** both layers act on measures. M10 sums branches and is adjoint to Koopman pullback; M11 changes the oracle level and, through $C$, the side of the probability. See [`../transfer-layer/TRANSFER.md`](../transfer-layer/TRANSFER.md) §8 `[interpretation]`.
- **Wall:** M11 sits on the wall between computable reals and Martin-Löf random reals, which is separate from the D-finite wall addressed by M1–M10. See [`../remaining-walls/WALLS.md`](../remaining-walls/WALLS.md), Wall 3 `[interpretation]`.

### Flux relation (mapped relation, Paper I)
- **Relation:** sectional flux $V^{-f} L^{k_d}$ with $q = d(d-1)/2$, $f = d(N-1)-1-q$, $k_d = d(N-4)-q+1$; schedules $L = V^p$, $p > 2$; $\gamma = (p-2)/|p-3|$; threshold $p_* = f/k_d$ compared with $3$ `[paper: Paper I, eq. (3:capacity)]`.
- **Closed forms:** $d = 2$: $p_* = (N-2)/(N-4)$; $d = 3$: $p_* = (3N-7)/(3N-14)$ `[computed-exact]`.
- **Regions, $k_d > 0$ (that is, $N \ge 5$):** explosive, summable flight times, when $\max(2, p_*) < p < 3$, nonempty exactly when $p_* < 3$; superhyperbolic when $p > \max(3, p_*)$. For $N \le 4$, $k_d \le 0$ and neither window exists `[computed-exact; C′ ../nbody-experiments/map/proofs/flux_regions.cprime]`.
- **Boundary:** $p_* = 3$ at $(5,2)$ and $p_* = 8$ at $(5,3)$; $p_* = 2$ at $(6,2)$ and $p_* = 11/4$ at $(6,3)$. The explosive window opens at $N = 6$ in both dimensions. The open windows are the interiors of Paper I, Table `1:table` `[paper + computed-exact]`.
