# Stage 6h: Flow versus clock — coupled/adaptive two-variable rules, and the clock-free Picard operator

Files in `/workspace/research/operator-map-stage6/`:
- `OperatorMapStage6h.lean`, `AuditStage6h.lean`, `audit6h.out` — Lean proofs and axiom audit.
- `search6h.c` (copy: `test6h.c`), `search6h.out`, `search6h_1.out` … `search6h_6.out` — systematic search.
- `test6h.py`, `test6h.out` — high-precision (mpmath, 60 digits) checks.
- No commit or push was made.

Numbers below are fractions or symbols only. Numerical errors are written as exact bounds `< 1/N`.

Labels: **[Lean]** = proved in Lean, **[num]** = numerical test, **[informal]** = pen-and-paper reasoning, not formalized.

---

## 0. Summary

1. **One variable, fixed step.** A fixed-step rational rule `a' = r(a)` (Euler, trapezoid, Padé steps for `y' = y` are of this kind) cannot converge to `e^x` on an interval: a multiplicative fixed step grows geometrically at one fixed rate, and a general rational step that converges ends at a fixed point, which is algebraic. **[Lean]** So a limit that gives `e^x` needs a step that shrinks, and a fixed rule needs something that keeps track of the shrinking: a clock.
2. **Euler with step `x/n`, `n` steps**, gives `(1 + x/n)^n → e^x`. **[Lean]** The `n` here is supplied from outside the rule.
3. **Search** over 32,045,818 mutually coupled and adaptive-step two-variable rational rules: **0 hits for `e^x`, 0 near misses** of the form `c^x` with `c` near `e`. Every convergent limit that behaved like `c^x` had `c = 1` (or `c` within `1/1000` of `1`, slow drift toward `1`). **[num]**
4. **Clock-free, function level.** The Picard operator `(Vf)(x) = 1 + ∫_0^x f` has `e^x` as a fixed point, the fixed point is unique among continuous functions, and the iterates from `f = 1` are the Taylor partial sums and converge to `e^x`. The Volterra part `∫_0^x` satisfies `|(V^n g)(x)| ≤ M |x|^n / n!`. **[Lean]** There is no counter in `x`: the iteration index is the degree of the approximation, not a discretized time.
5. The hypothesis "clock and feedback sharing state" found no route to `e^x` in the ranges searched. This is **not** an impossibility proof for mutually coupled rules.

---

## 1. Continuous side: one-variable fixed-step rules [Lean]

| Theorem | Statement |
|---|---|
| `one_var_iterate_eq_pow_mul` | Iterating `a' = a · P(x)/Q(x)` gives `a_n = a_0 (P(x)/Q(x))^n`: geometric growth at one fixed rate per step. |
| `euler_fixed_step_orbit` | Euler with fixed step `h`: `a_n = a_0 (1 + h)^n`. |
| `trapezoid_fixed_step_orbit` | Trapezoid / diagonal Padé `[1/1]` with fixed step `h`: `a_n = a_0 ((1 + h/2)/(1 − h/2))^n`. |
| `one_var_fixed_step_limit_ne_exp` | If `a_0(x) (P(x)/Q(x))^n` (rational start `a_0 = A_0/B_0`) converges to a finite `L(x)` for all `x` in a non-empty open interval, then `L ≠ exp` there. |
| `one_var_rational_convergent_limit_fixed` | If the orbit of `a' = P(x,a)/Q(x,a)` converges to `L`, then `L · Q(x, L) = P(x, L)` (fixed point). Denominator nonzero only along the orbit. |
| `one_var_rational_convergent_cannot_reach_exp` | A convergent one-variable rational iteration with rational start cannot converge to `exp` on a non-empty open interval. If the step is the identity, the orbit is the rational start. |
| `jointly_convergent_coupled_limit_fixed_point` | For a mutually coupled rational rule `(a', b') = (P_1/Q_1, P_2/Q_2)`, if **both** state variables converge to finite limits, the limit is a fixed point of the rule. |
| `euler_step_xn_tendsto_exp` | `(1 + x/n)^n → exp x` for every `x` (alias of Stage 6g `fractional_growth_compound_exp`). |
| `harmonic_clock_orbit` | The rational self-clock `b' = b/(1+b)` from `b_0 = 1` gives `b_n = 1/(n+1)`. |

Compile: exit code 0. Audit: every theorem depends only on `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`. There are 5 unused-simp-argument warnings, no errors.

**Reading of the joint fixed-point theorem [informal].** If a mutually coupled rule has both `a_n` and `b_n` convergent, the limit satisfies polynomial fixed-point equations. For `a` to reach `e^x`, the auxiliary state `b` must therefore fail to converge to a finite limit (for example `b_n = n → ∞`, or `b_n = 1/(n+1) → 0` with a denominator that vanishes at the limit), or the orbit must be undefined at the limit. We did not formalize the elimination step that turns the fixed-point equations into "algebraic".

**Why a self-generated clock does not by itself give `e^x` [informal + num].** `b' = b/(1+b)` produces the step sizes `x, x/2, x/3, …`. Euler with these steps gives `∏_{k=1}^{n} (1 + x/k) = (1+x)(2+x)⋯(n+x)/n!`, which grows like `n^x / Γ(1+x)`, not `e^x`. Numerically at `x = 1`: `a_50` is about `51`, `a_200` about `201`, `a_800` about `801` (see `test6h.out`). Euler for `e^x` needs the **same** step `x/n` repeated `n` times, and a fixed rule cannot know the final `n` unless something stores it.

---

## 2. Search over mutually coupled and adaptive rules [num]

Program: `search6h.c` (long double screening). Steps `n = 250, 1000, 4000`. Screening points `x ∈ {1, 1/2, 2, −1/2}`. We used `−1/2` instead of `−1` because `x = −1` is a pole of the Stage 6e doubling product at `b = 1`; `x = −1` was used in the high-precision checks where the orbit is defined.

Detector:
- defined orbit at all four `x`;
- settled: `|a_4000 − a_1000|` small relative to `|a_4000| + 1`, and successive differences shrink;
- Richardson limit `L = (4 a_4000 − a_1000)/3` (assumes error about `K/n`);
- **hit**: `|L − e^x| / e^x < 1/10^6` at all four `x`, and the raw error decreases from `n = 1000` to `n = 4000`;
- **power test**: `log L / x` equal across the four `x` (spread `< 1/10^5`), giving a base `c`;
- **near miss**: power with `|c − e| < 3/5` but not a hit.

Detector validation: the Stage 6e doubling product is classified as a power with `c` agreeing with `2` (`|c − 2| < 1/10^6`), and is not flagged as `e^x`. High precision: it matches `2^x` to `< 1/4000` at `x = 1`, `n = 4000`, while differing from `e^x`.

| Family | Rules | Tested | Defined | Settled | Hits `e^x` | Near misses | Power limits with base ≠ 1 |
|---|---|---|---|---|---|---|---|
| A | `a' = a·P(b,x)/Q(b,x)`, `P, Q` degree ≤ 2 in `b, x`, coefficients `−2..2`, ≤ 3 terms; clocks `b' = b/(1+b)`, `b/2`, `b+1`; `b_0 ∈ {1, x}` | 14,303,616 | 254,400 | 145,728 | 0 | 0 | 0 |
| B | `a' = a·P(a,b,x)/Q(a,b,x)` (`a`-dependent multiplier), coefficients `−1..1`, ≤ 3 terms; same three clocks; `b_0 = 1` | 428,652 | 27,560 | 19,464 | 0 | 0 | 0 |
| C | coupled `b' = U(a,b,x)/V(a,b,x)` linear, coefficients `−1..1`, depending on `a`; `a' = a·P/Q` linear, coefficients `−1..1`, ≤ 2 terms | 3,502,080 | 165,712 | 139,100 | 0 | 0 | 0 |
| D | adaptive step `h = x·b`; Euler, trapezoid, Heun, Padé `[1/2]`-type, Padé `[2/2]` multipliers; `b' = U/V` linear coefficients `−2..2` plus the three named clocks; `b_0 ∈ {1, x}` | 1,354,270 | 77,034 | 6,602 | 0 | 0 | 0 |
| E | affine `a' = a·P/Q + P_2/Q_2` and Möbius `a' = (A a + B)/(C a + D)`, each coefficient a single monomial with coefficient `±1`; coupled linear `b'` depending on `a` | 5,734,400 | 393,908 | 219,324 | 0 | 0 | 0 |
| F | nonlinear `a' = P(a,b,x)/Q(a,b,x)`, degree ≤ 2, coefficients `−1..1`, ≤ 2 terms; coupled linear `b'` depending on `a` | 6,722,800 | 435,324 | 282,340 | 0 | 0 | 0 |
| **Total** | | **32,045,818** | | | **0** | **0** | **0** |

Power limits that were found all had base `c = 1` (limit `1`, independent of `x`), or `c` within `1/1000` of `1` (slow drift). Many settled orbits were not of power form (for example limits independent of `x` but different from `1`, or non-exponential functions); none was close to `e^x` at all four points.

### Structured adaptive schemes checked at 60 digits (`test6h.py`)

36 combinations: step rule ∈ {Euler, trapezoid, Heun} × clock ∈ {`b/(1+b)`, `b/2`, `b/(1+b·a)`, `b/(1+b/a)`, `b/(1+b(1+a))`, `b·a/(1+b)`} × `b_0 ∈ {1, x}`, with `h = x·b`. **No hit.** Outcomes:
- harmonic clock: polynomial-type growth (about `n^x`), divergent;
- halving clock: convergent products such as `∏_{k ≥ 0} (1 + x/2^k)` (for `b_0 = 1`) and `∏_{k ≥ 0} (1 + x^2/2^k)` (for `b_0 = x`), which are not `e^x` (Stage 6g: the `x^2` coefficient is `1/3`, not `1/2`);
- `a`-coupled clocks: divergence, decay to `0`, or slow non-convergent drift;
- several trapezoid runs hit the pole `1 − h/2 = 0`.

One structured run (Euler, `b' = b/2`, `b_0 = x`) had an implied base with `|c − e| < 1/5`, but `log a_n / x` was not constant across `x` (spread `> 1`), so it is **not** a `c^x` near miss. Its limit is `∏ (1 + x^2/2^k)`.

**Scope.** These are bounded enumerations with small integer coefficients. They do not rule out mutually coupled or adaptive rules with larger coefficients, higher degree, other initial states, or other readouts (for example a rational function of the final `(a, b)`).

---

## 3. Rate versus limit

A growth rate tending to `1` does not mean the limit is `e^x`. The Stage 6g trap `G(z) = ∏_{k ≥ 1} (1 + z^3/(k + z^2)^2)` has `|log G(z)/z − 1| < 1/225` at `z = 40`, yet `|G(z)/e^z − 1|` stays above `1/6`, and `G(1) = sinh(π)/(2π) ≠ e`. **[num]**

In this stage the same distinction appears for self-generated clocks: the harmonic clock gives products whose logarithm grows like `x log n`, a power, not an exponential. The search therefore compared **limits** (Richardson-extrapolated values of `a_n`) with `e^x`, and required the agreement to improve with `n`.

---

## 4. Clock-free, function level: the Picard operator

The user wrote: "I think the problem is we're trying to fit flow into a clock." This section tests that view.

Define `(Vf)(x) = 1 + ∫_0^x f(t) dt`, acting on functions of `x`.

| Theorem | Statement | Status |
|---|---|---|
| `picard_exp_fixed_point` | `V(exp) = exp` | **[Lean]** |
| `picard_fixed_point_unique` | If `f` is continuous and `Vf = f`, then `f = exp`. Proof: `f' = f`, `f(0) = 1`; then `f(x) e^{−x}` has derivative `0`. | **[Lean]** |
| `picardIter_eq_taylorPartial` | Starting from `f_0 = 1`, `f_n(x) = ∑_{k=0}^{n} x^k / k!` | **[Lean]** |
| `picardIter_tendsto_exp` | `f_n(x) → exp x` for every `x` | **[Lean]** |
| `volterra_iterate_bound` | If `|g| ≤ M` everywhere, then `|(V_0^n g)(x)| ≤ M |x|^n / n!`, where `V_0 g = ∫_0^x g` | **[Lean]** |
| `picardIter_diff_bound` | `|f_{n+1}(x) − f_n(x)| ≤ |x|^{n+1} / (n+1)!` | **[Lean]** |
| `picardIter_error_bound` | If `|1 − exp t| ≤ M` for `|t| ≤ R`, then `|f_n(x) − exp x| ≤ M |x|^n / n!` for `|x| ≤ R` | **[Lean]** |

Numerical check **[num]**: at `x = 1`, `|f_10 − e| < 1/36613056`, `|f_20 − e| < 1/48773396185794559168`.

**Compactness [informal].** On `C[−R, R]`, the Volterra operator `V_0` is compact (Arzelà–Ascoli: `V_0 g` is Lipschitz with constant `‖g‖`) and quasinilpotent, with `‖V_0^n‖ ≤ R^n / n!`, which follows from `volterra_iterate_bound`. Hence the Neumann series `∑ V_0^n 1` converges on every bounded interval, and `V` has exactly one fixed point. Compactness itself was not formalized. Mathlib has Picard–Lindelöf (`Mathlib/Analysis/ODE/PicardLindelof.lean`) and ODE uniqueness (`ODE_solution_unique…`); the proofs here are direct and did not need them, apart from the fundamental theorem of calculus and `exp' = exp`.

**Contrast with the discrete rules.**
- In the discrete two-variable rules, the counter or clock is an artifact of discretizing time: the step must shrink, and something in the finite state must generate the shrinking schedule. A self-generated schedule such as `1/(n+1)` shrinks, but its steps add up like the harmonic series, so the accumulated "time" is not `x`.
- In the Picard iteration there is no counter in `x`. The variable `x` is the upper limit of the integral, and the iteration index `n` counts approximation degree. Each step integrates the previous function over `[0, x]`, and the factorial bound makes the corrections shrink regardless of any step size.
- Cost: the state is a whole function (equivalently, all its Taylor coefficients), not two numbers. This does not show that two rational state variables suffice, and it does not show they cannot suffice.

**Relation to earlier stages [informal].** The three-variable running-sum rules of earlier stages store partial sums of the series; that is the Picard iteration written with a counter for the degree. Whether two variables can carry the same information remains open.

---

## 5. What remains open

1. No impossibility theorem for mutually coupled rules `(a', b') = (F(a,b,x), G(a,b,x))` with `b` depending on `a`, beyond the joint fixed-point observation.
2. Readouts other than `a_n` (rational functions of the final state) were not searched.
3. Larger coefficient ranges and higher degrees were not searched.
4. The superlinear-branch gap in the Stage 6f Baker argument (Stage 6g) is still open.
5. Compactness of the Volterra operator is informal here.
