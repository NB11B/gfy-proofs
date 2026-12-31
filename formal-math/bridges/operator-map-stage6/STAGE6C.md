# Stage 6c — General Orbit-Regime Dichotomy for Coupled m = 2 Rational Maps

Directory: `/workspace/research/operator-map-stage6/` (read-only over earlier directories).
Lean files: `OperatorMapStage6c.lean`, `AuditStage6c.lean` (compiles cleanly under `leanprover/lean4:v4.34.1`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## 1. Verdict

**OPEN globally** (for arbitrary coupled autonomous 2-variable rational maps `(a', b') = (F1(a, b, x), F2(a, b, x))`), with **three general, degree-free orbit-regime impossibility theorems proved in Lean** that rule out `Real.exp` for coupled 2D maps whose step agrees with a rational map `P/Q` along the orbit (the identity `step * Q = P` is required only at the orbit points, so maps with poles off the orbit are included). These theorems do **not** classify every possible behaviour of `b_m`; §4 lists the cases they cover and the cases that remain.

No counterexample was found, and no general impossibility theorem covering all coupled rational planar maps was found in the literature checked.

## 2. Literature Summary (Sources Checked)

- **Lehmer (1971)**, *"On the compounding of certain means"*, *J. Math. Anal. Appl.* 33 (ScienceDirect `pii/0022247X71900291`), and **Borwein & Borwein**, *Pi and the AGM* / P. Borwein `P26.pdf` (CECM): Compound means of rational means (such as Lehmer means `L_p(a, b) = (a^p + b^p)/(a^{p-1} + b^{p-1})`) converge on a degenerate fixed-point curve `a = b`; some pairs have rational invariants (e.g. `(A, H) -> sqrt(ab)`, `(C, H) -> (a+b)/2`), while generic pairs (like `(A, C)`) converge to non-elementary transcendental functions with no known closed form. No rational compound mean is known to yield `exp`.
- **Bell, Diller, Jonsson, Krieger (2023)**, *"Birational maps with transcendental dynamical degree"* (`arXiv:2107.04113`), and *"Meromorphic first integrals of analytic diffeomorphisms"* (`arXiv:2012.02514`): Dynamics of rational/birational maps in dimension `>= 2` can exhibit transcendental invariants and transcendental dynamical degrees; there is no general classification of which transcendental functions arise as restrictions of local analytic first integrals of non-birational planar rational maps to a rational curve `(a0(x), b0(x))`.

## 3. General Orbit-Regime Obstructions Proved in Lean (`OperatorMapStage6c.lean`)

Let `(a', b') = step(x, a, b)` be an **arbitrary** autonomous coupled 2-variable rational map of **arbitrary degree** in `(x, a, b)`, where both coordinates may affect each other, satisfying `step(x, a, b).1 * Q1(x, a, b) = P1(x, a, b)` and `step(x, a, b).2 * Q2(x, a, b) = P2(x, a, b)` with `P1, Q1, P2, Q2 ∈ (ℝ[X][Y])[b]`. In the Lean statements this identity is assumed only for `x` in the interval and only at the points of the orbit of the given start, so a pole of the rational map that the orbit never visits does not exclude the map. Set `R1 = P1 - a * Q1` and `R2 = P2 - b * Q2`.

1. **Regime 1 — Divergent `|b_m(x)| -> ∞` (arbitrary coupled `b'`)** (`coupled2_divergent_leading_obstruction`, `coupled2_divergent_cannot_reach_exp`):
   - *Hypotheses*: `max(deg_b P1, deg_b Q1) <= d`, `a_m(x) -> F(x)` and `|b_m(x)| -> ∞` for all `x ∈ (u, v)`, and `P1.coeff d - X * Q1.coeff d ≠ 0` in `ℝ[X][Y]`.
   - *Conclusion*: `evalBiv (P1.coeff d - X * Q1.coeff d) x (F x) = 0` on `(u, v)`, so `F` is algebraic and **cannot be `Real.exp`**. No assumption is made on `b'`.

2. **Regime 2 — Convergent `(a_m(x), b_m(x)) -> (F(x), L2(x))` with coprime fixed-point polynomials** (`coprime_fractionRing_elim`, `coupled2_convergent_coprime_algebraic`, `coupled2_convergent_coprime_cannot_reach_exp`):
   - *Hypotheses*: `(a_m(x), b_m(x)) -> (F(x), L2(x))` for all `x ∈ (u, v)`, and `R1, R2` are coprime in `(FractionRing (ℝ[X][Y]))[b]` (no shared 1-dimensional curve of fixed points).
   - *Conclusion*: Bézout elimination yields a nonzero `E ∈ ℝ[X][Y]` with `evalBiv E x (F x) = 0` on `(u, v)`, so `F` is algebraic and **cannot be `Real.exp`**.
   - *(Informal corollary)*: Any asymptotically `p`-periodic orbit `(a_{pm}, b_{pm}) -> (F(x), L2(x))` is likewise ruled out by applying Regime 2 to the `p`-th iterate `F^[p]` whenever its fixed-point polynomials are coprime.

3. **Regime 3 — Oscillatory / chaotic `b_m(x)` with `> deg_b(R1)` distinct finite accumulation points** (`coupled2_many_accum_algebraic`, `coupled2_many_accum_cannot_reach_exp`):
   - *Hypotheses*: `R1 ≠ 0` (i.e. `a'` is not identically `a`), `a_m(x) -> F(x)` for all `x ∈ (u, v)`, and for each `x ∈ (u, v)` there exist strictly more than `R1.natDegree` distinct finite subsequential limits of `b_m(x)`.
   - *Conclusion*: Every `b`-coefficient of `R1` vanishes at `(x, F(x))` on `(u, v)`, giving a nonzero `E = R1.coeff i0 ∈ ℝ[X][Y]` with `evalBiv E x (F x) = 0` on `(u, v)`, so `F` is algebraic and **cannot be `Real.exp`**.

## 4. Precisely Which Cases Remain Open

The three theorems rule out `exp` only in the regimes stated in their hypotheses. They are not an exhaustive classification of the behaviour of `b_m`. No such classification is proved here.

**Proved (for maps satisfying the orbit-restricted step identity):**

- Regime 1: `|b_m(x)| → ∞` for every `x` in the interval, and the leading coefficient of `P1 - a Q1` in `b` is not zero. Then the limit of `a_m` is algebraic (`coupled2_divergent_leading_obstruction`, `coupled2_divergent_cannot_reach_exp`).
- Regime 2: both coordinates converge, and the two fixed-point polynomials are coprime over `(FractionRing ℝ[X][Y])[b]`. Then the limit of `a_m` is algebraic (`coupled2_convergent_coprime_algebraic`, `coupled2_convergent_coprime_cannot_reach_exp`).
- Regime 3: `a_m(x)` converges, `R1 = P1 - a Q1 ≠ 0`, and `b_m(x)` has more than `deg_b R1` distinct finite accumulation points, for every `x` in the interval (`coupled2_many_accum_algebraic`, `coupled2_many_accum_cannot_reach_exp`).

**Not covered by those theorems (open, unless noted):**

- `b_m` bounded, or unbounded, with at most `deg_b R1` finite accumulation points, and not convergent. This includes period-`p` orbits with `p ≤ deg_b R1`. The periodic case is only the informal corollary in §3, not a Lean theorem.
- `b_m` unbounded while `|b_m|` does not tend to infinity, with few finite accumulation points, and the leading-coefficient condition of Regime 1 not available.
- Convergent orbits whose fixed-point polynomials are not coprime (Regime A below), and divergent orbits with `a' = a + O(1/b)` (Regime B below).
- `R1 = 0`, i.e. `a'` identically `a`. Then `a_m` is constant, so the limit is the start and is not `exp` on an interval. This is harmless but is excluded from Regime 3 by `R1 ≠ 0`.
- Behaviour that differs from point to point in `x`: one regime on part of the interval and another elsewhere. Each theorem requires its regime for every `x` in the interval.
- The degree parameter `d` in the divergent corollary must be the actual maximum of `deg P1` and `deg Q1`. A larger `d` makes the leading-coefficient hypothesis fail, so the corollary does not apply; it does not become false.

The two regimes previously described as the only remaining ones are therefore open cases, not a complete list:

1. **Open Regime A — Degenerate fixed-point curve (convergent or asymptotically `p`-periodic)**: `(a_m(x), b_m(x))` (or `(a_{pm}, b_{pm})`) converges to a 1-dimensional algebraic curve of fixed points where `gcd(R1, R2) ≠ 1` in `(FractionRing (ℝ[X][Y]))[b]`. Here `exp(x)` would be the restriction `L(a0(x), b0(x), x)` of a transcendental first integral `L(F(a, b, x), x) = L(a, b, x)`. *(Informal note)*: `L` cannot be `exp(R(a, b))` for rational `R`, since `L = a` on the algebraic fixed-point curve would force `exp(R(a, b)) = a` along an algebraic curve; ruling out *arbitrary* non-elementary analytic first integrals whose restriction to `(a0(x), b0(x))` equals `exp(x)` is open.
2. **Open Regime B — Slow-drift diverging coordinate (`|b_m(x)| -> ∞` with `a' = a + O(1/b)`)**: `|b_m(x)| -> ∞` (or `b_m` escapes along a subsequence with `<= deg_b(R1)` finite accumulation points) AND `P1.coeff d = X * Q1.coeff d` identically (`F1(x, a, b) = a + O(1/b)`). Stage 6 (`coupled2_eulerProd_not_algebraic`) already proved Regime B **does** reach transcendental functions (like `∏ (1 - x^2/k^2)`), and Stage 6b ruled out several counter-driven additive/multiplicative subclasses; ruling out general coupled/Riccati/even-degree-multiplicative maps in Regime B remains open.
