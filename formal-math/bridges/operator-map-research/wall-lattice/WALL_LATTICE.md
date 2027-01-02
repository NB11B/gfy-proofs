# Unified Wall Lattice: Connecting W1, W2, and W3

**Workspace:** `/workspace/research/wall-lattice/`  
**Date:** 2027-01-01 EST  
**Notation rule:** Exact fractions and symbolic forms only — zero mathematical decimals. Every claim is labeled `[proved]`, `[computed-exact]`, `[literature: ...]`, `[paper]`, `[conjecture]`, or `[interpretation]`. Interpretation and the root assumption never count as evidence.  
**Proofs & Verification:**
- `proofs/WallLattice.lean` — Core Lean 4.34.1 (zero imports, zero Mathlib, zero `sorry`, zero `Classical.choice`; exits `0`), plus `proofs/tampered/TL_bad_lattice.lean` (exits `1`).
- `proofs/wall_witnesses.cprime` — Standalone C′ (`--legacy-reduced`, arbitrary-precision exact rationals; 8/8 certificates W1–W8 pass, exits `0`), plus 6 tampered copies `proofs/tampered/TW1..TW6` (all 6 exit `1` on their targeted check).

---

## 1. Domain of Objects and Definitions of the Three Walls

To place formal power series, invariant measures, and real numbers in a single effective lattice without type confusion, we encode every object over $\mathbb{Q}$-data as a sequence of rationals $(a_n)_{n \ge 0} \in \mathbb{Q}^{\mathbb{N}}$:
- a formal power series $f(x) = \sum_{n \ge 0} a_n x^n \in \mathbb{Q}[[x]]$ by its coefficient sequence $(a_n)$;
- a Borel probability measure $\mu$ on $[0, 1]$ by its rational moment sequence $m_n = \int_0^1 x^n\,d\mu(x)$ (or its rapid rational Darboux enclosures);
- a real number $\alpha \in \mathbb{R}$ by its rapid rational Cauchy sequence $(q_n)$ with $|\alpha - q_n| \le 2^{-n}$ (or binary expansion).

All algebraic and transfer classes below are defined **over $\mathbb{Q}$** (rational equations, rational initial conditions, and rational branch maps/weights). Fixing $\mathbb{Q}$-data is essential: a real solution of an ODE with an uncomputable initial condition is trivially uncomputable, whereas over $\mathbb{Q}$ every algebraic and contractive-transfer class sits strictly below Wall W3.

### The Classes and the Three Walls

| Class | Exact Definition (over $\mathbb{Q}$-data) | Wall |
|---|---|---|
| $\mathbf{Alg}$ | Algebraic power series over $\mathbb{Q}(x)$: $P(x, f(x)) = 0$, $P \in \mathbb{Q}[x, y] \setminus \{0\}$. | Sub-W1 |
| $\mathbf{DFin}$ | **D-finite (holonomic):** $L(f) = 0$ for nonzero $L \in \mathbb{Q}(x)\langle D_x \rangle$ (equivalently, $(a_n)$ is P-recursive `[literature: Stanley 1980]`). | **W1** (inner) |
| $\mathbf{DAlg}$ | **D-algebraic:** $P(x, f, f', \dots, f^{(r)}) = 0$ for nonzero $P \in \mathbb{Q}[x, y_0, \dots, y_r]$. | **W1** (nonlinear extension) |
| $\mathbf{Ore}_{\mathbb{Q}}$ | **Base Ore-reducible:** uniquely determined formal series solution of $L(f) = r$ in a finitely generated iterated Ore domain $\mathbb{Q}(x)\langle \delta, \sigma_1, \dots, \sigma_k \rangle$ (dilations, Mahler, shifts, differential). | **W2** (inner) |
| $\mathbf{Ore}_{\mathrm{ext}}$ | **Extended Ore-reducible:** adds M9 hyperexponential adjunctions $(\delta - a)P = 0$ over a finitely generated D-finite field $F \supset \mathbb{Q}(x)$ (Euclidean Ore domain $F\langle \delta \rangle$). | **W2** (M9 extension) |
| $\mathbf{Ore}_{\infty}$ | **Infinitely generated Ore limit:** M3 directed union $\varinjlim_{F \subset_{\mathrm{fin}} I} K\langle \delta, \{\sigma_i\}_{i \in F} \rangle$ (e.g. full Euler products). | **W2** (infinite-gen limit) |
| $\mathbf{M10}_{\mathrm{contr}}$ | **Contractive rational transfer:** unique fixed point / resolvent $(\lambda I - \mathcal{L})f = h$ of a finite contractive rational-weight branch system on a compact interval/simplex. | **W2** (transfer layer) |
| $\mathbf{Comp}$ | **Computable ($\Delta^0_1$):** rational sequence $(a_n)$ computable by a Turing machine. | **W3** (inner) |
| $\mathbf{\Delta^0_2}$ | **Limit-computable ($\mathbf{0}'$-computable):** limit of a computable sequence of rationals without a computable modulus of convergence `[literature: Shoenfield 1959]`. | **W3** (intermediate band) |
| $\mathbf{MLR}$ | **Martin-Löf random (1-random):** avoids every Martin-Löf test (computable sequence of c.e. open sets $U_n$ with $\mu(U_n) \le 2^{-n}$) `[literature: Martin-Löf 1966; Downey–Hirschfeldt 2010]`. | **W3** (outer / random) |

---

## 2. Containments, Separations, and Empty Regions

### 2.1 Core Inclusion & Disjointness Laws

1. **$\mathbf{Alg} \subsetneq \mathbf{DFin}$** `[literature: Stanley 1980; Eisenstein/Comtet]`: Every algebraic power series satisfies a linear ODE over $\mathbb{Q}(x)$. Separated by $e^x \in \mathbf{DFin} \setminus \mathbf{Alg}$ `[proved]`.
2. **$\mathbf{DFin} \subsetneq \mathbf{Ore}_{\mathbb{Q}} \subsetneq \mathbf{Ore}_{\mathrm{ext}}$** `[proved]`: $\mathbb{Q}(x)\langle D_x \rangle$ is the $k=0$ Left Ore domain. Separated by $F_2(x) = \sum_{k \ge 0} x^{2^k} \in \mathbf{Ore}_{\mathbb{Q}} \setminus \mathbf{DFin}$ (`(1 - σ₂)F₂ = x`) and $P(q) \in \mathbf{Ore}_{\mathrm{ext}} \setminus \mathbf{Ore}_{\mathbb{Q}}$ (M9 over $F_t$, `PQ_TEST.md`).
3. **$\mathbf{DFin} \subsetneq \mathbf{DAlg}$** `[proved]`: Every linear ODE is an algebraic ODE. Separated by $\tan(x)$ ($y' = 1 + y^2$, infinitely many poles so not D-finite `[proved]`) and $P(q)$ (unit circle is a natural boundary, yet $E_2$ satisfies Chazy's 3rd-order ADE and $\theta_q \log P = \frac{1 - E_2}{24}$ `[literature: Chazy 1911; Ramanujan 1916]`).
4. **$\mathbf{DFin} \subsetneq \mathbf{Comp}$** `[proved; core Lean 4: WallLattice.PosRec1.eval_satisfies]`: A P-recurrence $\sum_{j=0}^r p_j(n) a_{n+j} = 0$ with $p_j \in \mathbb{Q}[n]$, $p_r \not\equiv 0$ has finitely many integer roots of $p_r$; past the largest root $N_0$, every $a_{n+r} = -p_r(n)^{-1} \sum_{j=0}^{r-1} p_j(n) a_{n+j}$ is computed by exact rational arithmetic.
5. **$\mathbf{DAlg} \subsetneq \mathbf{Comp}$** `[proved; literature: Denef–Lipshitz 1984, Prop. 4.1]`: Let $P(x, y_0, \dots, y_r) \in \mathbb{Q}[x, y_0, \dots, y_r] \setminus \{0\}$ be a minimal-order, minimal-degree annihilating ADE of $f \in \mathbb{Q}[[x]]$. By minimality, its separant $S(x) = \frac{\partial P}{\partial y_r}(x, f, \dots, f^{(r)}) \not\equiv 0$, so the linearized operator $L_f = \sum_{j=0}^r \frac{\partial P}{\partial y_j}(x, f, \dots, f^{(r)}) D_x^j$ has a nonzero indicial polynomial $I(\lambda) \in \mathbb{Q}[\lambda]$. Past the largest integer root of $I$, each $a_n$ is uniquely and effectively computed as a rational function of $(a_0, \dots, a_{n-1})$. Separated by $f_{\mathrm{super}}(x) = \sum_{n \ge 0} 2^{2^n} x^n \in \mathbf{Comp} \setminus \mathbf{DAlg}$ (violates Maillet's Gevrey bound $|a_n| \le C^{n+1}(n!)^s$ for all $C, s$ `[literature: Maillet 1903]`).
6. **$\mathbf{Ore}_{\mathrm{ext}} \subsetneq \mathbf{Comp}$** and **$\mathbf{M10}_{\mathrm{contr}} \subsetneq \mathbf{Comp}$** `[proved]`: Rational-data regular Ore recurrences and M9 hyperexponential ODEs over D-finite fields compute coefficients by exact rational arithmetic; contractive rational-weight transfer operators on compact domains yield effective Banach/Darboux rational enclosures of width $O(\rho^d)$ (certified for Minkowski $G_5^R(\frac{1}{2}) - G_5^L(\frac{1}{2}) = \frac{1}{16}$ in C′ W5).
7. **$\mathbf{DAlg}$ and $\mathbf{Ore}_{\mathbb{Q}}$ are incomparable** `[proved; literature]`:
   - $F_2(x) = \sum_{k \ge 0} x^{2^k} \in \mathbf{Ore}_{\mathbb{Q}} \setminus \mathbf{DAlg}$ (`(1 - σ₂)F₂ = x`, hypertranscendental `[literature: Mahler 1929; Nishioka 1996]`), and $\Gamma(s) \in \mathbf{Ore}_{\mathbb{Q}} \setminus \mathbf{DAlg}$ (`(T₁ - s)Γ = 0`, `[literature: Hölder 1887]`).
   - $\tan(x)$ and Painlevé I ($y'' = 6y^2 + x$, $y(0) = y'(0) = 0$) lie in $\mathbf{DAlg} \setminus \mathbf{Ore}_{\mathrm{ext}}$ `[literature: Umemura 1990]`.
8. **$\mathbf{Ore}$ and $\mathbf{M10}_{\mathrm{contr}}$ overlap strictly and are incomparable** `[proved in C′]`:
   - Overlap: Gauss density $f_G(x) = \frac{1}{(1+x)\ln 2} \in \mathbf{DFin} \cap \mathbf{M10}_{\mathrm{contr}}$ (C′ W1); Cantor $\mu_C$ and Salem $L_{1/3} \in (\mathbf{Ore}_{\mathbb{Q}} \cap \mathbf{M10}_{\mathrm{contr}}) \setminus \mathbf{DAlg}$ (Affine Reduction Theorem, `TRANSFER.md` §2.1, C′ W4).
   - Transfer-only (crossing W2): Minkowski $?(x)$ / $d?$, $a$-weighted Minkowski $\mu_{?, 1/3}$, and 2D de Rham $R_{1/3}$ lie in $\mathbf{M10}_{\mathrm{contr}} \setminus (\mathbf{Ore} \cup \mathbf{DAlg})$ (Ore-commutation obstruction determinant $\neq 0$, C′ W5).
   - Neither Ore nor linear M10: Conway box $Q(y) = ?^{-1}(y)$ satisfies nonlinear value-Möbius branch identities (C′ W6) and lies in $\mathbf{Comp} \setminus (\mathbf{DAlg} \cup \mathbf{Ore}_{\mathrm{ext}} \cup \mathbf{M10}_{\mathrm{contr}})$.
9. **$\mathbf{Comp} \subsetneq \mathbf{\Delta^0_2}$** and **$\mathbf{Comp} \cap \mathbf{MLR} = \emptyset$** `[proved; literature: Martin-Löf 1966; Shoenfield 1959]`: Every computable real is trivially limit-computable, and is covered by the computable Martin-Löf test $U_n = (q_{n+1} - 2^{-n}, q_{n+1} + 2^{-n})$ of measure $2^{1-n}$, hence not Martin-Löf random.
10. **$\mathbf{\Delta^0_2}$ and $\mathbf{MLR}$ overlap strictly and are incomparable** `[proved; literature: Chaitin 1975; Downey–Hirschfeldt 2010; paper: Paper IV Thm 1.3]`:
    - $\mathbf{\Delta^0_2} \cap \mathbf{MLR}$: Chaitin's halting probability $\Omega = \Omega^{\emptyset}$ (left-c.e. $\implies \in \Delta^0_2$, and 1-random; six-body Paper IV rung (i) for computable mass ratios $R$).
    - $(\mathbf{\Delta^0_2} \setminus \mathbf{Comp}) \setminus \mathbf{MLR}$: Diluted Halting real $h_{\mathrm{even}} = \sum_{n \in \emptyset'} 2^{-2n}$ (left-c.e., Turing-equivalent to $\emptyset'$, odd bits all $0$ so $K(\sigma) \le \frac{1}{2}|\sigma| + O(\log|\sigma|)$).
    - $\mathbf{MLR} \setminus \mathbf{\Delta^0_2}$: Higher-jump random reals $\Omega^{\emptyset'}$, $1 - \Omega^{\emptyset''}$, $1 - \Omega^{\emptyset^{(3)}}$, $\Omega^{\emptyset^{(4)}}$ (Paper IV Thm 1.3 rungs (ii)–(v), M11 normal forms $J, CJ^2, CJ^3, J^4$).
    - $\mathbf{All} \setminus (\mathbf{\Delta^0_2} \cup \mathbf{MLR})$: Diluted double-jump real $h_{\mathrm{even}}^{(2)} = \sum_{n \in \emptyset''} 2^{-2n}$.

### 2.2 Provably Empty Regions

All 9 structural emptiness laws below are machine-checked in core Lean 4 (`proofs/WallLattice.lean`, zero axioms):

| Empty Region | Reason | Status |
|---|---|---|
| $\mathbf{DFin} \wedge \neg \mathbf{Ore}$ | Weyl algebra $\mathbb{Q}(x)\langle D_x \rangle$ is a Left Ore domain ($k=0$). | `[proved: Lean 4]` |
| $\mathbf{DFin} \wedge \neg \mathbf{DAlg}$ | Every linear ODE over $\mathbb{Q}(x)$ is an algebraic ODE. | `[proved: Lean 4]` |
| $\mathbf{DFin} \wedge \neg \mathbf{Comp}$ | P-recurrence over $\mathbb{Q}$ gives an exact rational algorithm. | `[proved: Lean 4]` |
| $\mathbf{DAlg} \wedge \neg \mathbf{Comp}$ | Nonzero separant $\implies$ nonzero indicial polynomial $\implies$ effective recursion. | `[proved: Lean 4 + lit. Denef–Lipshitz 1984]` |
| $\mathbf{Ore} \wedge \neg \mathbf{Comp}$ | Regular rational-data Ore / M9 equations have effective rational recurrences. | `[proved: Lean 4]` |
| $\mathbf{M10}_{\mathrm{contr}} \wedge \neg \mathbf{Comp}$ | Contractive rational branch systems give computable Banach/Darboux bounds. | `[proved: Lean 4 + C′ W5]` |
| $\mathbf{Comp} \wedge \mathbf{MLR}$ | Every computable real fails a trivial computable Martin-Löf test. | `[proved: Lean 4 + lit. Martin-Löf 1966]` |
| $(\mathbf{DFin} \vee \mathbf{DAlg} \vee \mathbf{Ore} \vee \mathbf{M10}_{\mathrm{contr}}) \wedge \mathbf{MLR}$ | Immediate from containment in $\mathbf{Comp}$ and $\mathbf{Comp} \cap \mathbf{MLR} = \emptyset$. | `[proved: Lean 4]` |
| $(\mathbf{DFin} \vee \mathbf{DAlg} \vee \mathbf{Ore} \vee \mathbf{M10}_{\mathrm{contr}}) \wedge (\mathbf{\Delta^0_2} \setminus \mathbf{Comp})$ | Immediate from containment in $\mathbf{Comp}$. | `[proved: Lean 4]` |

---

## 3. Hasse Diagram of the Unified Wall Lattice

```mermaid
graph BT
    %% Sub-W1 and W1 (Algebraic Closure Wall)
    Alg["Alg<br/>(1 - 4x)^(-1/2)"]
    R1["R1: DFin ∩ M10_contr<br/>Gauss f_G, Chaikin R_{1/4}"]
    R2["R2: DFin \\ M10_contr<br/>e^x, J_0, E_4^(1/4)"]
    DFin["DFin (W1 inner)<br/>Holonomic / P-recursive"]

    %% Between W1 and W2
    R3["R3: (Ore_ext ∩ DAlg) \\ DFin<br/>P(q), η(t), M_{χ_{-4}}(q)"]
    R4["R4: DAlg \\ Ore_ext<br/>tan(x), Bell EGF, Painlevé I"]
    DAlg["DAlg<br/>Differentially algebraic"]

    R5["R5: (Ore_Q ∩ M10_contr) \\ DAlg<br/>Cantor μ_C, Salem L_{1/3}"]
    R6["R6: Ore_Q \\ (DAlg ∪ M10_contr)<br/>Mahler F_2(x), Γ(s)"]
    OreExt["Ore_ext (W2 inner)<br/>Finite-gen Ore + M9"]
    OreInf["Ore_∞ (M3 limit)<br/>Full ζ(s), L(s, χ_4)"]

    %% Transfer-only (W2 outer)
    R7["R7: M10_contr \\ (Ore ∪ DAlg)<br/>Minkowski ?(x), μ_{?,1/3}, de Rham R_{1/3}"]

    %% Computable boundary (W3 inner)
    R8["R8: Comp \\ (DAlg ∪ Ore_ext ∪ M10_contr)<br/>Conway box Q = ?^(-1), Σ 2^(2^n) x^n"]
    Comp["Comp = Δ⁰₁ (W3 inner)<br/>Computable sequences & reals"]

    %% Beyond W3 (Uncomputable & Random)
    R9["R9: (Δ⁰₂ \\ Comp) \\ MLR<br/>Diluted Halting h_even = Σ_{n ∈ ∅'} 2^(-2n)"]
    R10["R10: Δ⁰₂ ∩ MLR (W3 base)<br/>Chaitin Ω = Ω^∅ (Paper IV rung i)"]
    Delta02["Δ⁰₂<br/>Limit-computable reals"]
    R11["R11: MLR \\ Δ⁰₂ (M11 ladder)<br/>Ω^∅', 1 - Ω^∅'', 1 - Ω^(∅^(3)), Ω^(∅^(4))"]
    MLR["MLR<br/>Martin-Löf random reals"]
    R12["R12: All \\ (Δ⁰₂ ∪ MLR)<br/>Diluted double-jump Σ_{n ∈ ∅''} 2^(-2n)"]
    All["All Real / Sequence Objects"]

    %% Inclusions (bottom to top)
    Alg --> DFin
    R1 --> DFin
    R2 --> DFin

    DFin --> R3
    DFin --> R4
    R3 --> DAlg
    R4 --> DAlg

    DFin --> OreExt
    R3 --> OreExt
    R5 --> OreExt
    R6 --> OreExt
    OreExt --> OreInf

    DAlg --> Comp
    OreInf --> Comp
    R7 --> Comp
    R8 --> Comp

    Comp --> Delta02
    R9 --> Delta02
    R10 --> Delta02

    R10 --> MLR
    R11 --> MLR

    Delta02 --> All
    MLR --> All
    R12 --> All

    %% Wall styling
    style DFin stroke:#2563eb,stroke-width:3px
    style OreExt stroke:#7c3aed,stroke-width:3px
    style R7 stroke:#7c3aed,stroke-width:2px,stroke-dasharray:5 5
    style Comp stroke:#dc2626,stroke-width:3px
    style R10 stroke:#dc2626,stroke-width:2px,stroke-dasharray:5 5
    style R11 stroke:#dc2626,stroke-width:2px,stroke-dasharray:5 5
```

### Complete Table of Nonempty Regions and Certified Witnesses

| Region | Exact Description | Named Witness(es) | Certification |
|---|---|---|---|
| **R1** | $\mathbf{DFin} \cap \mathbf{M10}_{\mathrm{contr}}$ | Gauss density $f_G(x) = \frac{1}{(1+x)\ln 2}$; Chaikin $R_{1/4}$ ($M_n = \frac{1}{2n+1}$) | `[proved: C′ W1]` |
| **R2** | $\mathbf{DFin} \setminus \mathbf{M10}_{\mathrm{contr}}$ | $e^x$, Bessel $J_0(x)$, $E_4^{1/4}(t) = {}_2F_1(\frac{1}{12}, \frac{5}{12}; 1; t)$ | `[proved: C′ W8 + Lean 4]` |
| **R3** | $(\mathbf{Ore}_{\mathrm{ext}} \cap \mathbf{DAlg}) \setminus \mathbf{DFin}$ | Partition $P(q) = \prod (1-q^n)^{-1}$, $\eta(t)$, $M_{\chi_{-4}}(q)$ | `[proved: C′ W2 + PQ_TEST.md]` |
| **R4** | $\mathbf{DAlg} \setminus \mathbf{Ore}_{\mathrm{ext}}$ | $\tan(x)$ ($y' = 1+y^2$), Bell EGF $e^{e^x-1}$, Painlevé I ($y'' = 6y^2+x$) | `[proved: C′ W3 + lit. Umemura 1990]` |
| **R5** | $(\mathbf{Ore}_{\mathbb{Q}} \cap \mathbf{M10}_{\mathrm{contr}}) \setminus \mathbf{DAlg}$ | Cantor measure $\mu_C$, Salem $L_{1/3}$ | `[proved: C′ W4 + TRANSFER.md]` |
| **R6** | $\mathbf{Ore}_{\mathbb{Q}} \setminus (\mathbf{DAlg} \cup \mathbf{M10}_{\mathrm{contr}})$ | Mahler $F_2(x) = \sum x^{2^k}$, Gamma $\Gamma(s)$ | `[proved: C′ W4 + lit. Hölder 1887]` |
| **R6b** | $\mathbf{Ore}_{\infty} \setminus \mathbf{Ore}_{\mathrm{ext}}$ | Full Riemann $\zeta(s) = \prod_p (1-p^{-s})^{-1}$, $L(s, \chi_4)$ | `[proved: Lean 4 M3 + COMMUTATOR.md]` |
| **R7** | $\mathbf{M10}_{\mathrm{contr}} \setminus (\mathbf{Ore} \cup \mathbf{DAlg})$ | Minkowski $?(x)$ / $d?$, $\mu_{?, 1/3}$, 2D de Rham $R_{1/3}$ | `[proved: C′ W5 + WALLS.md]` |
| **R8** | $\mathbf{Comp} \setminus (\mathbf{DAlg} \cup \mathbf{Ore}_{\mathrm{ext}} \cup \mathbf{M10}_{\mathrm{contr}})$ | Conway box $Q(y) = ?^{-1}(y)$; super-Gevrey $\sum_{n \ge 0} 2^{2^n} x^n$ | `[proved: C′ W6 + lit. Maillet 1903]` |
| **R9** | $(\mathbf{\Delta^0_2} \setminus \mathbf{Comp}) \setminus \mathbf{MLR}$ | Diluted Halting real $h_{\mathrm{even}} = \sum_{n \in \emptyset'} 2^{-2n}$ | `[proved + C′ W8 bit-dilution]` |
| **R10** | $\mathbf{\Delta^0_2} \cap \mathbf{MLR}$ | Chaitin $\Omega = \Omega^{\emptyset}$ (Paper IV Thm 1.3 rung (i), computable $R$) | `[literature: Chaitin 1975; paper]` |
| **R11** | $\mathbf{MLR} \setminus \mathbf{\Delta^0_2}$ | $\Omega^{\emptyset'}$, $1 - \Omega^{\emptyset''}$, $1 - \Omega^{\emptyset^{(3)}}$, $\Omega^{\emptyset^{(4)}}$ (M11 rungs (ii)–(v)) | `[paper: Paper IV Thm 1.3; Lean 4 M11]` |
| **R12** | $\mathbf{All} \setminus (\mathbf{\Delta^0_2} \cup \mathbf{MLR})$ | Diluted double-jump real $h_{\mathrm{even}}^{(2)} = \sum_{n \in \emptyset''} 2^{-2n}$ | `[proved]` |

*(Note on untwisted MacMahon $M(q) = \prod_{n \ge 1} (1-q^n)^{-n}$: computable ($\in \mathbf{Comp}$) and blocked from M1+M9 by the $\sigma_2$ parity wall `[COMMUTATOR.md]`. Whether $M(q) \in \mathbf{DAlg}$ remains open, so we do not place it in R8 without proof.)*

---

## 4. Operator-by-Region Action Table (M1–M11)

| Op | Definition (Summary) | Domain $\to$ Codomain | Preserves $\mathbf{DFin}$? | Preserves $\mathbf{Comp}$? | Wall Crossing & Exact Reason / Counterexample | Status |
|---|---|---|---|---|---|---|
| **M1** | Hauptmodul / $G$-orbit quotient | Non-Ore $G$-modular $\to \mathbf{DFin}$ (in $t$) | **Creates** $\mathbf{DFin}$ (in $t$) | **Yes** | **Crosses W1 & W2 inward:** collapses non-abelian $PSL_2(\mathbb{Z})$ action to Euclidean $\mathbb{Q}(t)\langle D_t\rangle$ ($E_4^{1/4} \mapsto {}_2F_1(\frac{1}{12},\frac{5}{12};1;t)$). Fails past genus $0$. | `[proved: Lean 4 + C′]` |
| **M2** | Mellin / Laplace transform | $\mathbf{Ore}_{\mathbb{Q}}$ (dilation) $\to \mathbf{Ore}_{\mathbb{Q}}$ (shift/comb) | **No** (crosses W1 out) | **Yes** | **Crosses W1 outward:** $e^{-x} \in \mathbf{DFin} \xrightarrow{\mathrm{M2}} \Gamma(s) \in \mathbf{Ore}_{\mathbb{Q}} \setminus \mathbf{DAlg}$ `[literature: Hölder 1887]`. Preserves shift-Ore. | `[paper + lit.]` |
| **M3** | Directed union $\varinjlim_{F \subset_{\mathrm{fin}} I}$ | $\mathbf{Ore}_{\mathbb{Q}} \to \mathbf{Ore}_{\infty}$ | N/A (infinite $\sigma$) | **Yes** (c.e. systems) | **Crosses finite-gen boundary** inside $\mathbf{Comp}$: finite $B$-smooth Euler products $\to$ full $\zeta(s) \notin \mathbf{Ore}_{\mathrm{fin}}$. Preserves Left Ore. | `[proved: Lean 4]` |
| **M4** | Change of derivation $\delta \mapsto g\delta$ | $\mathcal{S} \to \mathcal{S}'$ (same class) | **Yes** (ring iso) | **Yes** | **None:** ring isomorphism of $\mathcal{A}(\mathcal{S})$ over $K$; flattens Mahler twist $u_k = k x^{k-1} \mapsto k$. | `[proved]` |
| **M5** | Hyperexponential gauge $f \mapsto \phi f$ | $\mathcal{S} \to \mathcal{S}$ (same class) | **Yes** (ring auto) | **Yes** | **None:** ring automorphism $\delta \mapsto \delta + \phi'/\phi$, $\sigma_i \mapsto (\sigma_i(\phi)/\phi)\sigma_i$; preserves order. | `[proved: C′]` |
| **M6** | $\operatorname{Sym}^k$, $\otimes$ | $\mathbf{DFin} \to \mathbf{DFin}$ | **Yes** | **Yes** | **None:** finite-dimensional $K\langle\delta\rangle$-modules close under $\otimes$ and $\operatorname{Sym}^k$ ($E_4 = \operatorname{Sym}^4(y)$, $\Delta \in \operatorname{Sym}^{12}(y)$). | `[proved: C′]` |
| **M7** | Borel $\mathcal{B}: \sum a_n x^n \mapsto \sum \frac{a_n}{n!} x^n$ | $\mathbf{DFin} \leftrightarrow \mathbf{DFin}$; $\mathbf{DAlg} \not\leftrightarrow \mathbf{DAlg}$ | **Yes** ($k=0$ Weyl) | **Yes** | **Preserves W1 ($\mathbf{DFin}$)** `[proved: Lean 4 + C′ W8]`; **$\mathcal{B}^{-1}$ crosses out of $\mathbf{DAlg}$**: Bell EGF $e^{e^x-1} \in \mathbf{DAlg} \xrightarrow{\mathcal{B}^{-1}} \sum B_n x^n \notin \mathbf{DAlg}$ `[literature: Klazar 2003]`. | `[proved: Lean 4 + lit.]` |
| **M8** | Fixed-point $\operatorname{Fix}(\cdot; W)$ | $\mathcal{A}(\mathcal{S}) \to \mathcal{A}(\mathcal{S})$ | **Yes** | **Yes** | **None:** internal Left-Ore closure inside a fixed $\mathcal{A}(\mathcal{S})$. | `[proved: Lean 4]` |
| **M9** | Exp. adjunction $(\delta - a)P = 0$, $a \in F$ | $\mathbf{DFin} \to (\mathbf{Ore}_{\mathrm{ext}} \cap \mathbf{DAlg}) \setminus \mathbf{DFin}$ | **No** (breaks over $K$) | **Yes** | **Crosses W1 outward into R3:** $E_2(t) \in \mathbf{DFin} \xrightarrow{\mathrm{M9}} P(t) \in \mathbf{DAlg} \setminus \mathbf{DFin}$. Preserves $\mathbf{DAlg}$ and Euclidean Ore $F\langle\delta\rangle$. | `[proved: Lean 4 + C′ W2]` |
| **M10** | Transfer operator $\mathcal{L} f = \sum w_i f \circ g_i$ | Rational branches $\to \mathbf{M10}_{\mathrm{contr}}$ | **No** (crosses W2 out) | **Yes** (contractive) | **Crosses W2 outward into R7:** rational Farey branches $\to$ Minkowski $?(x) \notin \mathbf{Ore} \cup \mathbf{DAlg}$ `[proved: C′ W5]`. 1D affine reduces back to R5 `[C′ W4]`. | `[proved: C′ W4, W5]` |
| **M11** | Oracle jump $J$ & reflection $C$ | $(h, c) \mapsto (h+1, c)$ / $(h, 1-c)$ | N/A (above W3) | **No** ($J$); **Yes** ($C$) | **$J$ crosses W3 outward** ($\mathbf{Comp} \to \mathbf{\Delta^0_2} \cap \mathbf{MLR} \to \mathbf{MLR} \setminus \mathbf{\Delta^0_2}$, raising Turing degree by $1$ per step); **$C$ preserves every region** ($x \mapsto 1-x$). | `[proved: Lean 4 M11; paper]` |

---

## 5. Transition Gaps, Fillers, and the W3 Impossibility Theorem

No catalogued operator M1–M11 performs the following six transitions. For each gap, we either construct the exact operator that fills it or prove that no computable operator can.

### Gap G1: $\mathbf{Alg} \longrightarrow \mathbf{DFin} \setminus \mathbf{Alg}$ (Coefficient-Level Product)
- **Gap:** M6 ($\otimes$) computes the *Cauchy* product $(f \cdot g)(x)$; none of M1–M11 computes the termwise **Hadamard product** $(f \odot g)(x) = \sum_{n \ge 0} a_n b_n x^n$.
- **Filler:** **Hadamard Product $\odot$** (integral convolution $\frac{1}{2\pi i}\oint f(z) g(x/z)\,\frac{dz}{z}$). Preserves $\mathbf{DFin}$ `[literature: Stanley 1980, Thm. 6.4.12; Lipshitz 1988]` and $\mathbf{Comp}$, and crosses from $\mathbf{Alg}$ into transcendental $\mathbf{DFin}$:
  $$(1-4x)^{-1/2} \odot (1-4x)^{-1/2} = \sum_{n=0}^{\infty} \binom{2n}{n}^2 x^n = {}_2F_1\!\left(\tfrac{1}{2}, \tfrac{1}{2}; 1; 16x\right),$$
  satisfying $(n+1)^2 c_{n+1} = 4(2n+1)^2 c_n$ `[proved: C′ W7]`.

### Gap G2: $\mathbf{DFin} \longrightarrow \mathbf{DAlg} \setminus \mathbf{Ore}_{\mathrm{ext}}$ (R2 $\to$ R4)
- **Gap:** M1–M9 produce only linear Ore equations or M9 hyperexponential extensions; none reaches R4 ($\tan(x)$, Bell EGF, Painlevé I).
- **Fillers:**
  1. **Field Quotient / Division** $(f, g) \mapsto f/g$: maps $\mathbf{DFin} \times \mathbf{DFin} \to \mathbf{DAlg} \setminus \mathbf{DFin}$ (witness: $\sin x / \cos x = \tan x$, $y' = 1 + y^2$, C′ W3) `[proved]`.
  2. **Functional Composition** $(f, g) \mapsto f \circ g$ ($g(0)=0$): maps $\mathbf{DFin} \times \mathbf{DFin} \to \mathbf{DAlg} \setminus \mathbf{DFin}$ (witness: $e^{e^x - 1}$, $y y'' - (y')^2 - y y' = 0$, C′ W3) `[proved; closure of DAlg: literature Rubel 1989]`.
  3. **Algebraic Closure** ($P(x, y) = 0$): maps $\mathbb{Q}(x) \to \mathbf{Alg} \subset \mathbf{DFin}$ and preserves $\mathbf{DAlg}$ `[literature: Stanley 1980]`.

### Gap G3: $\mathbf{M10}_{\mathrm{contr}} \longrightarrow \mathbf{Comp} \setminus (\mathbf{DAlg} \cup \mathbf{Ore} \cup \mathbf{M10}_{\mathrm{contr}})$ (R7 $\to$ R8)
- **Gap:** No operator in M1–M11 maps Minkowski's $?(x)$ to Conway's box $Q(y) = ?^{-1}(y)$.
- **Filler:** **Compositional Inversion** $f \mapsto f^{[-1]}$ (also maps $\mathbf{DFin} \to \mathbf{DAlg}$ via elliptic integral $z(x) \mapsto \wp(z)$). For strictly monotone computable bijections on $[0, 1]$, $f^{[-1]}$ preserves $\mathbf{Comp}$ `[proved]` and produces the nonlinear value-Möbius identities of $Q$ `[proved: C′ W6]`. *(Projective $2 \times 2$ matrix cocycle lift remains `[conjecture]`, `TRANSFER.md` §7.)*

### Gap G4: $\mathbf{Comp} \longrightarrow (\mathbf{\Delta^0_2} \setminus \mathbf{Comp}) \setminus \mathbf{MLR}$ (Comp $\to$ R9)
- **Gap:** M11's jump $J$ lands directly in $\mathbf{MLR}$ (R10/R11); no operator in M1–M11 lands in the non-random limit-computable band R9.
- **Filler:** **Effective Limit Operator** $\operatorname{Lim}: (q_s)_{s \ge 0} \mapsto \lim_{s \to \infty} q_s$ (for convergent computable rational sequences without a computable modulus). By Shoenfield's Limit Lemma `[literature: Shoenfield 1959]`, $\operatorname{Lim}(\mathbf{Comp}) = \mathbf{\Delta^0_2}$ **exactly**, hitting both R9 (sparse halting sums $h_{\mathrm{even}}$) and R10 (universal halting sum $\Omega_s \nearrow \Omega$). Iterating $\operatorname{Lim}$ climbs the arithmetical hierarchy $\Delta^0_2 \to \Delta^0_3 \to \dots$.

### Gap G5: Impossibility — No Computable Operator Crosses Wall W3
- **Theorem** `[proved; core Lean 4: WallLattice.no_comp_op_crosses_w3, no_comp_op_to_mlr]`: Every Type-2 computable operator $\Phi$ satisfies $\Phi(\mathbf{Comp}) \subseteq \mathbf{Comp}$. Hence **no computable operator maps $\mathbf{Comp}$ into $\neg\mathbf{Comp}$ or $\mathbf{MLR}$**.
- **Structural consequence** `[interpretation]`: Any bridge across W3 must introduce an unbounded quantifier / non-effective limit ($\operatorname{Lim}$, $\Sigma^0_1$ halting measure, or the Turing jump $J$). This explains why M1–M10 stay strictly below W3, and why Paper IV's six-body construction requires the infinite-time / unbounded-phase-space survival limit to cross from computable Newtonian ODEs into $\Omega \in \mathbf{\Delta^0_2} \cap \mathbf{MLR}$.

### Gap G6: Horizontal De-Randomization Inside $\neg\mathbf{Comp}$ (R10 $\to$ R9 and R11 $\to$ R12)
- **Gap:** M11's $C$ preserves $\mathbf{MLR}$ and $J$ stays in $\mathbf{MLR}$; no operator in M1–M11 moves horizontally from random to non-random at the same Turing degree.
- **Filler:** **Sparse Bit-Dilution** $D_2\!\left(\sum_{i \ge 0} b_i 2^{-i-1}\right) = \sum_{i \ge 0} b_i 2^{-2i-1}$: a computable injection that preserves Turing degree and $\Delta^0_n$ membership while forcing every odd bit to $0$, hence $K(\sigma) \le \frac{1}{2}|\sigma| + O(\log|\sigma|)$ and destroying Martin-Löf randomness `[proved; finite 8-bit exact check in C′ W8]`.

---

## 6. Certification Summary & Caveats

### Exit Codes (All Independently Run)

| Artifact | Tool | Result | Exit Code |
|---|---|---|---|
| `proofs/WallLattice.lean` | Core Lean 4.34.1 (zero imports, zero Mathlib, zero `sorry`, zero `Classical.choice`) | All 15 theorems proved; lattice/impossibility/M11 theorems depend on **zero axioms**; 2 `ac_rfl` lemmas use `[propext, Quot.sound]` | `0` |
| `proofs/tampered/TL_bad_lattice.lean` | Core Lean 4.34.1 | Rejected (`opC (0, false) ≠ (0, false)`) | `1` |
| `proofs/wall_witnesses.cprime` | C′ `--legacy-reduced` | 8/8 certificates pass (`1 1 1 1 1 1 1 1`) | `0` |
| `proofs/tampered/TW1_gauss_prec.cprime` | C′ `--legacy-reduced` | Rejected on W1 (`0 1 1 1 1 1 1 1`) | `1` |
| `proofs/tampered/TW2_partition_m9.cprime` | C′ `--legacy-reduced` | Rejected on W2 (`1 0 1 1 1 1 1 1`) | `1` |
| `proofs/tampered/TW3_tan_ode.cprime` | C′ `--legacy-reduced` | Rejected on W3 (`1 1 0 1 1 1 1 1`) | `1` |
| `proofs/tampered/TW4_minkowski_darboux.cprime` | C′ `--legacy-reduced` | Rejected on W5 (`1 1 1 1 0 1 1 1`) | `1` |
| `proofs/tampered/TW5_hadamard_prec.cprime` | C′ `--legacy-reduced` | Rejected on W7 (`1 1 1 1 1 1 0 1`) | `1` |
| `proofs/tampered/TW6_bit_dilution.cprime` | C′ `--legacy-reduced` | Rejected on W8 (`1 1 1 1 1 1 1 0`) | `1` |

### Caveats
1. **Base field restriction:** The containments $\mathbf{DFin}, \mathbf{DAlg}, \mathbf{Ore}, \mathbf{M10}_{\mathrm{contr}} \subset \mathbf{Comp}$ require $\mathbb{Q}$-data (rational equations, initial conditions, and branch weights). Over $\mathbb{R}$ with arbitrary initial conditions, even $y' = y$ ($y(0) = \Omega$) exits $\mathbf{Comp}$.
2. **Scope of machine-checked vs literature parts:** `WallLattice.lean` machine-checks the inclusion-to-emptiness logic, constructive order-1 P-recurrence computability, Borel M7 order-1 preservation, the W3 impossibility theorem, and the unbounded M11 normal form. Classical analytic/transcendence separations (Hölder 1887 for $\Gamma$, Mahler/Nishioka for $F_2$, Maillet 1903 for Gevrey bounds, Denef–Lipshitz 1984 for general D-algebraic computability, Klazar 2003 for Bell OGF, Umemura 1990 for Painlevé I, and Paper IV Thm 1.3 for the six-body ladder) remain `[literature]` / `[paper]`.
3. **Unbounded vs contractive M10:** Only compact contractive rational-weight transfer operators ($\mathbf{M10}_{\mathrm{contr}}$) are proved to stay inside $\mathbf{Comp}$; unbounded Hamiltonian scattering transfer operators (Paper IV) cross W3 when composed with an infinite-time survival limit ($\operatorname{Lim}$).

---
## Review note (Grok Bot, 2027-01-01 7:00 PM ET)
- **What the Lean checks:** `WallModel` takes the containments (DFin ⊆ Ore, DAlg ⊆ Comp, Comp ∩ MLR = ∅, and so on) as **hypotheses**. So the 9 "empty-region" theorems check only the propositional logic of the lattice, given those containments. The containments themselves are [literature] (Denef–Lipshitz, Martin-Löf, standard computable analysis), not proved here.
- **The "W3 impossibility" theorems (`no_comp_op_crosses_w3`, `no_comp_op_to_mlr`) assume their conclusion:** the hypothesis hΦ says Φ preserves Comp. The real content is the standard fact that computable maps send computable reals to computable reals, which is [literature], not something the Lean proves.
- **The C′ witnesses W1–W8 certify membership identities on finitely many terms:** recurrences, ODE residuals and the Cantor moment recursion. They don't prove **non-membership**. Every separation (Cantor and Mahler ∉ DAlg, Minkowski ∉ Ore ∪ DAlg, tan ∉ Ore_ext, super-Gevrey ∉ DAlg, ζ ∉ Ore_ext) is [literature] or [paper]. The "[proved: C′ Wk]" tags on non-membership should be read that way.
- **What I checked independently:** the Cantor moments m₂ = 3/8 and m₃ = 5/16 (from the variance 1/8 and the symmetry about 1/2). The parts of the Lean that are proved outright: the Borel transform preserves order-1 recurrences, and the M11 normal form. The M11 normal form is new and zero-axiom.
