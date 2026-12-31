# Stage 6g: Unified Fractional Growth, Chained `e^x`, `D/T` Approximations, and the Superlinear Gap

## Executive Summary

Stage 6g integrates the fractional-growth principle across all prior stages, formalizes the chained `e^x` route on all of `ℝ` in Lean 4, expresses `D/T` (doubling/tripling) ratios and exponent-rescaled approximations with exact rational error bounds and `b`-degree costs, and stress-tests whether a single two-variable rational rule over `ℚ` can reach `e^x` directly.

**Key Outcomes:**
1. **Unified Fractional-Growth Principle (Proved in Lean)**: `tendsto_prod_one_add_mul_of_weights` proves that for any sequence of finite weight sets `{w_{m,j} ≥ 0}` with `∑ w_{m,j} → c` and `max_j w_{m,j} → 0`, `∏ (1 + x w_{m,j}) → e^{c x}` for all `x ∈ ℝ`. Both `(1 + x/m)^m → e^x` (`c = 1`) and the block products `∏_{j=m}^{rm-1} (1 + x/(j+1)) → r^x` (`c = ln r`) are proved as direct corollaries.
2. **Integrated Chained Route on All of `ℝ` (Proved in Lean)**: `ln2_two_var_sum` proves that the two-variable `ℚ`-rational sum `(s', b') = (s + 1/((2b-1)(2b)), b+1)` from `(0, 1)` converges to `ln 2` (via Catalan's identity `∑_{k=1}^m 1/((2k-1)(2k)) = ∑_{j=m}^{2m-1} 1/(j+1)`). `chained_exp_all_real` integrates this with the proved `2^y` product (`y = x / ln 2`) for `x ≥ 0`, and extends to `x < 0` via the reciprocal `1 / 2^{(-x) / ln 2}`.
3. **`D/T` Smooth Ratios and Convergents (Proved + Tested)**: `coupled2_mult_reaches_DT_ratio` proves in Lean that every `D/T` base ratio `B = (2^{d_1} 3^{t_1}) / (2^{d_2} 3^{t_2})` is reached on `(-1, ∞)` by a single two-variable `ℚ`-rational product of `b`-degree `2(d_1 + d_2) + 3(t_1 + t_2)`. Exact rational tests compare three approximation families to `e^x` (see Section 3): **exponent-rescaled `D` or `T` via convergents of `1 / ln 2` or `1 / ln 3` keeps `b`-degree constant (`2` or `3`)**, whereas rational bases `p/q ≈ e` grow as `b`-degree `p + q` and smooth ratios `2^d 3^t ≈ e` grow as `b`-degree `2|d| + 3|t|`.
4. **Honest Finding & Correction to Stage 6f (Superlinear Branch Gap Confirmed Real)**: Attempting to construct a single two-variable `ℚ`-rational rule whose effective window sum is `1` uncovered a **genuine gap in Stage 6f's Baker-transcendence argument**. When the rational step `P(z, k) / Q(z, k)` has roots in `k` that grow **superlinearly** in `z` (e.g., `P(z, k) = (k + z^2)^2 + z^3`, `Q(z, k) = (k + z^2)^2`), the Stirling expansion produces a pure rational linear growth rate `c = 1` with **zero logarithms**, bypassing Baker's theorem! Thus Stage 6f's Baker argument is unconditional **only when all branches grow at most linearly (`O(|z|)`)**; for superlinear branches, zero-pole cancellation (entirety of `e^z`) must be invoked separately. No single two-variable `ℚ`-rational rule reaching `e^x` was found.

All 7 Lean theorems in `OperatorMapStage6g.lean` compile with **exit code 0**, zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]` (verified in `audit6g.out`).

---

## 1. Unified Fractional-Growth Principle

### Theorem (`OperatorMapStage6g.tendsto_prod_one_add_mul_of_weights`)
Let `S : ℕ → Finset ℕ` and `w : ℕ → ℕ → ℝ` satisfy:
- `w m j ≥ 0` for all `j ∈ S m`,
- `∑_{j ∈ S m} w m j → c` as `m → ∞`,
- `∀ ε > 0, ∀ᶠ m, ∀ j ∈ S m, w m j < ε` (uniform vanishing of individual weights, `max_j w_{m,j} → 0`).

Then for **every** `x ∈ ℝ`,
```
lim_{m → ∞} ∏_{j ∈ S m} (1 + x * w m j) = e^{c x}.
```

**Proof mechanism (exact inequality, no decimals):** For `|u| ≤ 1/2`, `|ln(1 + u) - u| ≤ u^2`. Since `max_j w_{m,j} → 0`, eventually `|x w_{m,j}| ≤ 1/2` and `|x w_{m,j}| < ε'`, giving
```
|∑_{j ∈ S m} ln(1 + x w_{m,j}) - x ∑_{j ∈ S m} w_{m,j}| ≤ x^2 (max_j w_{m,j}) ∑_{j ∈ S m} w_{m,j} → 0.
```
Exponentiating yields `∏ (1 + x w_{m,j}) → e^{c x}`.

### Proved Instances in Lean
1. **Compound Growth (`fractional_growth_compound_exp`)**: `S m = {0, …, m - 1}`, `w m j = 1 / m`. Sum is `m * (1 / m) = 1`, max is `1 / m → 0`. Concludes `(1 + x / m)^m → e^x` for all `x ∈ ℝ`.
2. **Block Product (`fractional_growth_block_rpow`)**: `S m = {m, …, r m - 1}`, `w m j = 1 / (j + 1)` for integer `r ≥ 1`. Sum is `H_{rm} - H_m → ln r`, max is `1 / (m + 1) → 0`. Concludes `∏_{j=m}^{rm-1} (1 + x / (j + 1)) → e^{x ln r} = r^x` for all `x ∈ ℝ`.

---

## 2. Integrated Chained Route for `e^x` on All of `ℝ`

### Step A: Two-Variable `ℚ`-Rational Sum for `ln 2` (`ln2Step_orbit_eq`, `ln2_two_var_sum`)
Define the counter-driven additive step over `ℚ`:
```
ln2Step(s, b) = (s + 1 / ((2b - 1) * (2b)), b + 1),   starting at (0, 1).
```
By Catalan's algebraic identity (proved by induction on `m` in `ln2Step_orbit_eq`):
```
∑_{k=1}^m 1 / ((2k - 1)(2k)) = ∑_{j=m}^{2m-1} 1 / (j + 1) = H_{2m} - H_m → ln 2.
```
Thus the first coordinate of `ln2Step^[m](0, 1)` converges to `ln 2`.

### Step B: Chained `e^x = 2^{x / ln 2}` for All `x ∈ ℝ` (`chained_exp_all_real`)
Let `L_m = (ln2Step^[m](0, 1)).1 → ln 2`, and let `F(y, m) = (multStep(y)^[m](1, 1)).1` be the Stage 6e `ℚ`-rational doubling product converging to `2^y` for `y > -1`.
- **For `x ≥ 0`**: `x / ln 2 ≥ 0 > -1`, so `F(x / (lim L_m), m) → 2^{x / ln 2} = e^x`.
- **For `x < 0`**: `-x > 0`, so `(-x) / ln 2 > 0 > -1`, and the reciprocal `1 / F((-x) / (lim L_m), m) → 1 / 2^{(-x) / ln 2} = e^x`.

**What negative `x` requires:**
1. The raw `2^y` product `∏_{j=m}^{2m-1} (1 + y / (j + 1))` converges on `(-1, ∞)` because its first step factor `(2b - 1 + y)(2b + y) / (2(b + y)(2b - 1))` has a pole at `b + y = 0` (for negative integer `y ≤ -1`) and the telescoping identity `(m + y)` requires `y > -1` to avoid division by zero at `j = 0, …, m - 1`.
2. Covering all `x < 0` via reciprocal requires:
   - a **sign branch** (`x ≥ 0` vs `x < 0`),
   - **negation** `x ↦ -x`,
   - a **single final reciprocal** `a ↦ 1 / a` (equivalently, inverting the rational step factor `P / Q ↦ Q / P` on `-x`, which remains a two-variable `ℚ`-rational map without any poles on `x < 0`).
   - Note also that the chained route uses **composition of limits** (passing `lim L_m = ln 2` into `y = x / ln 2`), rather than a single uncoupled two-variable iteration.

---

## 3. `D/T` Bases, Ratios, and Rational Approximations to `e^x`

### Proved in Lean (`coupled2_mult_reaches_DT_ratio`)
In `/workspace/research/shadow.txt`, move `D` doubles (`2^d`) and move `T` triples (`3^t`). Using the Gauss-product step factor `gaussFactor(r, x, b) = ∏_{i=0}^{r-1} (r b - i + x) / ((b + x) ∏_{i=1}^{r-1} (r b - i))` (with `gaussFactor(2)` for `D` and `gaussFactor(3)` for `T`), the single two-variable `ℚ`-rational step
```
a' = a * (gaussFactor(2, x, b)^{d_1} * gaussFactor(3, x, b)^{t_1}) / (gaussFactor(2, x, b)^{d_2} * gaussFactor(3, x, b)^{t_2}),   b' = b + 1
```
starting from `(1, 1)` converges for all `x > -1` to
```
((2^{d_1} 3^{t_1}) / (2^{d_2} 3^{t_2}))^x = e^{x ((d_1 - d_2) ln 2 + (t_1 - t_2) ln 3)}.
```
Its `b`-degree is `2(d_1 + d_2) + 3(t_1 + t_2)` (far smaller than the direct `gaussFactor(p) / gaussFactor(q)` degree `2^{d_1} 3^{t_1} + 2^{d_2} 3^{t_2}`).

### Exact Rational Error & Degree Cost Comparison (`test6g.py`, `test6g.out`)
For any approximation `B^x = e^{(ln B) x}` to `e^x`, the exact relative error is `|B^x / e^x - 1| = |e^{x (ln B - 1)} - 1|`, governed by the exact rate error `|ln B - 1|` and base error `|B - e|`.

#### A. Continued-Fraction Convergents `p/q` of `e` (Direct Rational Base `(p/q)^x`, `b`-degree `= p + q`)
| Convergent `p/q` | Base error `|p/q - e|` | `b`-degree (`p + q`) |
|---|---|---|
| `3/1` | `< 1/3` | `4` |
| `8/3` | `< 1/19` | `11` |
| `11/4` | `< 1/31` | `15` |
| `19/7` | `< 1/250` | `26` |
| `87/32` | `< 1/2135` | `119` |
| `193/71` | `< 1/35675` | `264` |
| `1264/465` | `< 1/442758` | `1729` |
| `1457/536` | `< 1/570245` | `1993` |

#### B. Best `D/T` Smooth Ratios `B = 2^d 3^t` Near `e` (`|d| + |t| ≤ 80`, `b`-degree `= 2|d| + 3|t|`)
| `D/T` Ratio `2^d 3^t` | Exact Fraction | Base error `|B - e|` | Rate error `|ln B - 1|` | `b`-degree (`2|d| + 3|t|`) |
|---|---|---|---|---|
| `2^0 3^1` | `3/1` | `< 1/3` | `< 1/10` | `3` |
| `2^3 3^{-1}` | `8/3` | `< 1/19` | `< 1/52` | `9` |
| `2^{-16} 3^{11}` | `177147/65536` | `< 1/65` | `< 1/177` | `65` |

#### C. Exponent-Rescaled `D` (`2^{(p/q) x}`, `p/q` convergent of `1 / ln 2`) — **Constant `b`-degree `2`**
| Convergent `p/q` of `1 / ln 2` | Rate error `|(p/q) ln 2 - 1|` | Base error `|2^{p/q} - e|` | `b`-degree |
|---|---|---|---|
| `3/2` | `< 1/25` | `< 1/9` | `2` |
| `10/7` | `< 1/102` | `< 1/37` | `2` |
| `13/9` | `< 1/824` | `< 1/303` | `2` |
| `88/61` | `< 1/20012` | `< 1/7362` | `2` |
| `277/192` | `< 1/108534` | `< 1/39927` | `2` |
| `642/445` | `< 1/908312` | `< 1/334149` | `2` |
| `1649/1143` | `< 1/3819463` | `< 1/1405102` | `2` |

#### D. Exponent-Rescaled `T` (`3^{(p/q) x}`, `p/q` convergent of `1 / ln 3`) — **Constant `b`-degree `3`**
| Convergent `p/q` of `1 / ln 3` | Rate error `|(p/q) ln 3 - 1|` | Base error `|3^{p/q} - e|` | `b`-degree |
|---|---|---|---|
| `1/1` | `< 1/10` | `< 1/3` | `3` |
| `10/11` | `< 1/792` | `< 1/291` | `3` |
| `71/78` | `< 1/52971` | `< 1/19486` | `3` |
| `649/713` | `< 1/1141431` | `< 1/419909` | `3` |
| `1369/1504` | `< 1/6738754` | `< 1/2479049` | `3` |
| `4756/5225` | `< 1/116355380` | `< 1/42804752` | `3` |
| `17655/19396` | `< 1/445224657` | `< 1/163788998` | `3` |

**Cost takeaway:** Rescaling the input `x ↦ (p/q) x` inside the fixed `D` or `T` product dominates both direct rational bases and smooth ratios: **the `b`-degree stays `2` (for `D`) or `3` (for `T`) regardless of precision**, while the rational coefficient height grows linearly with `p, q`.

---

## 4. The Real Test: Can a Single Two-Variable `ℚ`-Rational Rule Have Effective Window Sum `= 1`?

We tested four concrete escape routes for designing a single two-variable `ℚ`-rational rule converging to `e^x`:

### Route 1: Non-Integer Effective Window Ratio (e.g., `∏_{j=m}^{⌊e m⌋} (1 + x / j)`)
- **Result: Fails to be a rational step in `b`**.
- To track `⌊e m⌋` as `m` increments by `1`, the number of new factors added at step `m` is `⌊e (m + 1)⌋ - ⌊e m⌋ ∈ {2, 3}`, a **non-periodic Sturmian word** (since `e` is irrational).
- A fixed rational function `R(x, b) ∈ ℚ(x, b)` cannot switch between multiplying by `2` linear factors and `3` linear factors according to an aperiodic Sturmian sequence; any fixed `R(x, b)` has fixed `b`-degree, so any periodic approximation yields a rational effective window ratio `p/q` and hence base `(p/q)^x` (or `e^{c x}` with `c = ln(p/q)`).

### Route 2: Non-Counter `b` (e.g., `b' = 2b`, `b' = b/2`, or `b' = b^2`)
- **Result: Fails the vanishing-weight condition `max_j w_j → 0`**.
- For `b' = 2b` with `a' = a (1 + x / b)` from `(1, 2)`, the weights `w_k = 1 / 2^k` sum to **exactly `1`**, yet the product does **not** converge to `e^x`:
  ```
  ∏_{k ≥ 1} (1 + x / 2^k) = 1 + x + (1/3) x^2 + … ≠ 1 + x + (1/2) x^2 + … = e^x.
  ```
  The exact `x^2` discrepancy is `1/2 - 1/3 = 1/6` (verified in `test6g.py`), because `∑ w_k^2 = 1/3 ≠ 0`.
- Similarly, even with a counter `b' = b + 1`, fixed `m`-independent weights of sum `1` such as `w_k = 1 / (k (k + 1))` give `∏_{k ≥ 1} (1 + x / (k(k+1))) = 1 + x + (2 - π^2 / 6) x^2 + …` (exact discrepancy `|c_2 - 1/2| > 1/7`), because `∑ w_k^2 = π^2 / 3 - 3 ≠ 0`.
- **Structural lesson**: Reaching `e^x` requires **sliding/refining weights** (a telescoping window whose lower endpoint `m` also moves to `∞` so `max_j w_{m,j} → 0`), which in a counter-driven rational product requires `deg_b(P) ≥ 2` cancellation against `Q`—returning to the Gauss/Gamma product framework.

### Route 3: `a`-Dependent Increments
- **Result: Breaks multiplicativity or collapses to rational/non-exponential limits**.
- For `a' = a (1 + x / (b(b+1) a)) = a + x / (b(b+1))` from `(1, 1)`, the exact limit is `1 + x` (linear).
- More generally, introducing `a` nonlinearly into the fractional increment destroys the functional equation `f(x + y) = f(x) f(y)` unless the dependence cancels out asymptotically (which requires the limiting map to be linear in `a` again, reducing to Route 1/2). No `a`-dependent two-variable `ℚ`-rational rule reaching `e^x` was found.

### Route 4: Superlinear Branches & **Correction to Stage 6f's Baker Claim**
- **Result: GENUINE GAP CONFIRMED IN STAGE 6f's BAKER ARGUMENT!**
- In Stage 6f (`STAGE6F.md`), we claimed that for any convergent rational infinite product `G(z) = ∏_{k ≥ 1} P(z, k) / Q(z, k)` over `ℚ`, Stirling's asymptotic expansion of the Gamma-function representation `G(z) = ∏_i Γ(1 + β_i(z)) / ∏_i Γ(1 + α_i(z))` always yields a growth rate `c` that is an algebraic linear combination of logarithms of algebraic numbers, and therefore Baker's theorem rules out `c = 1`.
- **Why that claim has a real gap for superlinear branches:**
  Consider the degree-`2` rational product over `ℚ`:
  ```
  P(z, k) = (k + z^2)^2 + z^3,    Q(z, k) = (k + z^2)^2.
  ```
  Here `deg_k(P - Q) = 0 ≤ deg_k(Q) - 2`, so the product converges absolutely for all `z ∈ ℂ` away from its poles `z = ± i √k`. Its roots in `k` are:
  - `β_1(z) = β_2(z) = z^2`,
  - `α_±(z) = z^2 ± i z^{3/2}` (superlinear Puiseux branches, `W = z^2`, `h = ± i z^{3/2}`).
  Expanding `f(W + h) = (W + h) ln(W + h) - (W + h)` around `W = z^2`:
  ```
  f(W + h) + f(W - h) - 2 f(W) = h^2 / W + O(h^4 / W^3) = (-z^3) / z^2 + O(1) = -z + O(1).
  ```
  Notice that the `± h ln W` logarithmic terms **cancel identically**, leaving a **pure rational linear growth term `+z`** (`c = 1`, **zero logarithms**!):
  ```
  ln G(z) = 2 ln Γ(1 + z^2) - ln Γ(1 + z^2 + i z^{3/2}) - ln Γ(1 + z^2 - i z^{3/2}) = z - 1 / (2z) + O(1 / z^2)   (z → +∞).
  ```
  Verified numerically with exact rational error bounds in `test6g.py`:
  - `z = 10`: `|ln G(z) / z - 1| < 1/48`,
  - `z = 20`: `|ln G(z) / z - 1| < 1/106`,
  - `z = 40`: `|ln G(z) / z - 1| < 1/225`.
- **Does `G(z)` equal `e^z`? NO!**
  At `z = 1`, `G(1) = ∏_{k ≥ 1} (1 + 1 / (k + 1)^2) = sinh(π) / (2 π) ≠ e` (exact lower bound `|G(1) - e| > 1/2`), and `G(z)` has infinitely many poles at `z = ± i √k` whereas `e^z` is entire and zero-free.
- **Corrected Statement for Stage 6f:**
  1. Stage 6f's Stirling + Baker impossibility argument is **valid and unconditional when all root branches `α_i(z), β_i(z)` grow at most linearly (`O(|z|)`) as `|z| → ∞`** (for example, whenever total degree equals `k`-degree).
  2. When superlinear branches (`z^γ` with `γ > 1`) are present, **Stirling + Baker alone does NOT rule out `c = 1`** because conjugate Puiseux shifts `W ± h` cancel the logarithms and generate algebraic linear growth `h^2 / W ∼ c z`.
  3. To close the full counter-driven multiplicative impossibility theorem over `ℚ(z, k)`, one must first use **analyticity / zero-pole cancellation** (since `e^z` has no zeros or poles anywhere in `ℂ`, every zero of `P(z, k)` must cancel against a pole of `Q(z, k')` for some shifted integer `k'`) to rule out superlinear branches before invoking Stirling + Baker. Whether zero-pole cancellation completely excludes all superlinear branches over `ℚ(z, k)` is **open / not yet proved in Lean**.

---

## 5. Artifacts Saved in `/workspace/research/operator-map-stage6/`

| File | Description | Status |
|---|---|---|
| `OperatorMapStage6g.lean` | 7 Lean 4 theorems (unified fractional growth, compound `e^x`, block `r^x`, `ln 2` two-var sum, chained `e^x` on all `ℝ`, `D/T` ratio product) | Compiled (exit 0), 0 `sorry` |
| `AuditStage6g.lean` & `audit6g.out` | `#print axioms` audit of all 7 theorems | Clean: `[propext, Classical.choice, Quot.sound]` |
| `test6g.py` & `test6g.out` | Exact rational/symbolic tests (convergents of `e`, `1/ln 2`, `1/ln 3`, `D/T` smooth ratios, non-counter `b'=2b`, sum-1 `w_k = 1/(k(k+1))`, superlinear branch `P=(k+z^2)^2+z^3`) | Exit 0 |
| `STAGE6G.md` | Full Stage 6g report & explicit correction to Stage 6f | Saved |
