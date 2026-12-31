# Stage 6 — Reach of Coupled Arithmetic Iteration (m-Variable Hierarchy & Inverse Trig)

Directory: `/workspace/research/operator-map-stage6/` (read-only over Stage 5 and earlier directories).
All new constructions in this stage are **supplied** (explicitly constructed and proved in Lean, not produced by blind enumeration).

## 1. Model & Question

We consider autonomous $m$-variable coupled rational iterations $s' = F(s, x)$ with $s \in \mathbb{R}^m$, where each coordinate update is built from the 9 rational operators `{inv, half, minus, sqr, add, sub, mul, div, avg}` and constants `1, 2`, starting from a rational function $s_0(x)$ of $x$. The output is the limit of one coordinate; other coordinates may diverge. A **strict** route converges to the target function on its exact domain and refuses outside it (non-convergence or division by zero).

## 2. Families vs. Smallest $m$

| Family | Catalog operators | Smallest $m$ | Status & Lean proof |
|---|---|---:|---|
| **Rational** | `inv, half, minus, sqr, add, sub, mul, div, avg` (9) | **0** (trivial 1) | Direct rational expressions. |
| **Non-rational algebraic** | `sqrt, hypot` (2) | **1** | **Exact ($m=1$ suffices).** `sqrt` on $[0,\infty)$ via Heron (`OperatorMapStage4.heron_sqrt_strict`, `heron_sqrt_converges_iff`); `hypot(x, y)` on $\mathbb{R}^2$ via Heron on $x^2+y^2$ (`OperatorMapStage6.hypot_m1_strict`). |
| **Exponential / hyperbolic / logistic** | `exp, sinh, cosh, tanh, sigma` (5) | **2 or 3** | $m=1$ **proved impossible** for `exp` (`OperatorMapStage5.familyA_cannot_reach_exp`, `RecheckStage5`). $m=3$ **proved strict** for `exp` (`RecheckStage5.coupled3_exp_strict`) and `sinh, cosh` (Stage 5 series); `tanh, sigma` follow by strict composition. $m=2$ **open** (see §4). |
| **Logarithmic / inv. hyperbolic / power** | `ln, artanh, logx, pow, arsinh, arcosh` (6) | **2 or 3** | $m=1$ **proved impossible** for `ln`. $m=3$ **proved strict** for `ln` on $(0,\infty)$ (`RecheckStage5`, under partial division semantics; under Lean's total division the same route converges to $0$ at $x=-1$, which is not $\ln(-1)$, so $x=-1$ is outside the claimed domain $(0,\infty)$ rather than refused by a runtime check) and `artanh` on $(-1,1)$ (Stage 5); `logx, pow, arsinh, arcosh` follow by strict composition. $m=2$ **open**. |
| **Circular trig** | `sin, cos, tan` (3) | **2 or 3** | $m=1$ **proved impossible** for `sin, cos`. $m=3$ **proved strict** for `sin, cos` on $\mathbb{R}$ (`RecheckStage5`); `tan` follows by strict composition `sin/cos`. $m=2$ **open**. |
| **Inverse circular trig** | `arctan, arcsin, arccos` (3) | **2 or 3** | $m=1$ **proved impossible** for all three (`OperatorMapStage6.familyA_cannot_reach_{arctan,arcsin,arccos}`). $m=3$ **proved strict** for `arctan` on all $\mathbb{R}$ (`OperatorMapStage6.coupled3_arctan_strict`); `arcsin` and `arccos` on $[-1,1]$ follow by exact-domain strict composition (`arcsin_via_arctan_sqrt_strict`, `arccos_via_arcsin_strict`); the whole-route partial statements, with refusal outside $[-1,1]$, are `arcsin_partial_route_exact`, `arccos_partial_route_exact` and `arccos_partial_route_alt_exact`. $m=2$ **open**. |
| **Transcendental (non-catalog)** | e.g. $\prod_{k=1}^\infty (1 - x^2/k^2) = \frac{\sin(\pi x)}{\pi x}$ | **2** | **Exact ($m=2$ strictly escapes the $m=1$ algebraic barrier).** Proved in `OperatorMapStage6.coupled2_eulerProd_tendsto` & `coupled2_eulerProd_not_algebraic`. |

## 3. Priority 1 — Inverse Trig Routes (Supplied, Exact Domain Match)

1. **`arctan` on all $\mathbb{R}$ ($m = 3$, Euler's series, supplied)**:
   - Update `arctanCoupled3Step`:
     - $A' = A + t$
     - $t' = t \cdot \frac{k + k}{1 + (k + k)} \cdot \frac{x \cdot x}{1 + x \cdot x}$
     - $k' = k + 1$
   - Start $(0, \frac{x}{1+x^2}, 1)$ uses `{add, div, mul}` plus `A0 = 0` (`sub(1,1)`, `add(1,minus(1))`, or `avg(1,minus(1))`).
   - Shifting by 1 step to start $(\frac{x}{1+x^2}, \frac{x}{1+x^2} \cdot \frac{2}{1+2} \cdot \frac{x^2}{1+x^2}, 2)$ eliminates `A0 = 0` and uses **only `{add, div, mul}`** (`coupled3_arctan_no_zero_strict`).
   - Denominators $1 + x^2 \ge 1$ and $2m + 3 \ge 3$ are strictly positive everywhere (`arctanCoupled3_denoms_pos`).
   - Proof: telescoping derivative of partial sums + Mean Value Theorem + elementary bound $c_N(2N+1) = 4^N / \binom{2N}{N} \le 2N+1$.

2. **`arcsin` on $[-1, 1]$ (strict composition from `arctan` + `sqrt`, supplied)**:
   - Formula: `2 * arctan(x / (1 + sqrt(1 - x * x)))` (or `add(u, u)` with `sqr(x)`).
   - Exact domain: `0 ≤ 1 - x * x ↔ x ∈ [-1, 1]` (`arcsin_domain_iff`), so a partial `sqrt` refuses $|x| > 1$. Lean's total `Real.sqrt` returns $0$ there, so refusal is proved only for the partial route (`arcsin_partial_route_exact`).
   - Denominator: `1 + sqrt(1 - x * x) ≥ 1 > 0` everywhere on $[-1, 1]$, including $x = \pm 1$ (`arcsin_comp_denom_pos`).
   - Value: proved equal to `Real.arcsin x` on $[-1, 1]$ (`arcsin_via_arctan_sqrt_strict`).
   - Operators charged: `{add, arctan, div, mul, sqrt, sub}` (or `{add, arctan, div, sqr, sqrt, sub}`).

3. **`arccos` on $[-1, 1]$ (strict composition, supplied)**:
   - Formula: `sub(arcsin(1), arcsin(x))` (`arccos_via_arcsin_strict`), or `sub(mul(2, arctan(1)), arcsin(x))` (`arccos_via_arctan_arcsin_strict`).
   - Exact domain $[-1, 1]$ inherited from `arcsin(x)`. Operators charged: `{arcsin, sub}`.

## 4. Priority 2 — Smallest $m$ & Status of $m = 2$

- **$m = 1$ is completely characterized for the catalog**: $m = 1$ suffices for all algebraic catalog operators (`sqrt` and `hypot`), and is **proved impossible** for all transcendental catalog families (`exp, ln, sin, cos, arctan, arcsin, arccos`).
- **$m = 2$ strictly escapes the algebraic barrier**: The autonomous 2-variable rational system `eulerProd2Step`:
  $$(a', b') = \left(a \cdot \left(1 - \frac{x^2}{b^2}\right), \; b + 1\right), \qquad (a_0, b_0) = (1, 1)$$
  converges on all $\mathbb{R}$ to `eulerProdLimit x` ($= \sin(\pi x)/(\pi x)$), which is proved **not algebraic** on $\mathbb{R}$ (`coupled2_eulerProd_not_algebraic`).
- **$m = 2$ obstructions proved**:
  1. *Convergent fixed-point systems* (`coupled2_convergent_fixed_point`): any convergent 2-variable rational system satisfies two bivariate polynomial fixed-point equations; whenever eliminating $b$ gives a nonzero polynomial in $(x, a)$ (non-degenerate / isolated fixed points), the limit is algebraic.
  2. *Counter-driven systems* (`coupled2_counter_leading_obstruction`): for $(a', b') = (P(a,b,x)/Q(a,b,x), b+1)$ of $b$-degree $d$, the limit satisfies $P_d(x, F(x)) - F(x) Q_d(x, F(x)) = 0$; hence unless $P_d \equiv Y \cdot Q_d$ (i.e. $a' = a + O(1/b)$), the limit is algebraic.
- **What remains open for $m = 2$**: Whether `exp` (or `ln, sin, cos, arctan`) can be reached by a 2-variable rational system in the two remaining unblocked regimes: (i) a convergent 2-variable system with a *degenerate curve of fixed points* (rational analog of AGM), or (ii) a diverging-coordinate system with $a' = a + O(1/b)$ (or non-counter divergence $b_m \to \infty$ or $0$). Settling that globally requires classifying transcendental invariants of birational/rational planar maps and non-autonomous Riccati-type recurrences.

## 5. Priority 3 — Recomputed Generating Sets & Rational-Seed Reach

Using the full Stage 5 proved graph (`composition_n8_separate`) plus the Stage 6 supplied proved routes, with every operator charged (`analyze_stage6_generating_sets.py` → `stage6_generating_sets.json`):

| Regime | Stage 5 min size | Stage 6 min size | Zero-in-degree ops | Sample Stage 6 minimum generating sets |
|---|---:|---:|---|---|
| **`proved_strict`** (exact domain match) | 4 | **3** | `[]` (none) | `{div, mul, sub}`, `{inv, mul, sub}`, `{exp, logx, mul}`, `{exp, logx, pow}` |
| **`proved_all_equiv`** (allows domain-restricted) | 3 | **2** | `[]` (none) | `{div, sub}`, `{mul, sub}`, `{exp, logx}` |

### Rational-Seed Reach (out of 28 catalog operators)

| Seed | Stage 5 strict | Stage 6 strict | Stage 5 all-equiv | Stage 6 all-equiv |
|---|---:|---:|---:|---:|
| `{avg, div, mul, sub}` | 25/28 | **28/28** | 25/28 | **28/28** |
| `{div, mul, sub}` | 25/28 | **28/28** | 25/28 | **28/28** |
| `{add, div, mul, sub}` | 25/28 | **28/28** | 25/28 | **28/28** |
| `{add, div, mul}` | 10/28 | **11/28** (+ `arctan`) | 10/28 | **11/28** (+ `arctan`) |
| `{div, sub}` | 8/28 | 8/28 | 25/28 | **28/28** |
| `{add, div}` | 6/28 | 6/28 | 10/28 | **11/28** (+ `arctan`) |
| `{exp, logx}` | 16/28 | 16/28 | 25/28 | **28/28** |

## 6. Verification & Artifacts

- `OperatorMapStage6.lean` — compiles cleanly under `leanprover/lean4:v4.34.1`, **zero `sorry`**, **zero `native_decide`**.
- `AuditStage6.lean` — verifies all 16 main theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- `analyze_stage6_generating_sets.py` & `stage6_generating_sets.json` — exact minimum generating sets and seed reach.
