# Stage 5 — Parameterized Size-n Mechanical Recursion Enumeration & All-n Theorems

Directory: `./` (Stage 4 and earlier directories treated as strictly read-only).

## 1. Conventions & Parameterization

- **Size parameter `n`**: AST operator-node count for the recurrence body (`f(a, x)` in Family A, `size(f1) + size(f2)` in Family B, `g(t, k, x)` in Family C).
- **Step counter renamed to `k`** (`k = 1, 2, ...`) in Family C so it does not clash with `n`.
- **Operator pool & constants**: identical to Stage 4 — 9 rational operators `{inv, half, minus, sqr, add, sub, mul, div, avg}`, constants `{1, 2}`. Recursion candidates are mechanically enumerated within the declared grammars.
- **Charging & strictness**:
  - Free: constants `1, 2`, inputs `x, y`, starting values `1, 2, x, y`, counter start `k = 1`.
  - Counter increment: any Family C recurrence using `k` charges `add` (`k' = add(k, 1)`).
  - `A0 = 0`: charged via the declared rational zero constructors `sub(1, 1)`, `add(1, minus(1))`, or `avg(1, minus(1))`.
  - Strict recursive route: converges to the target value **exactly on the target's domain**; refusal means non-convergence to any real limit or division by zero.
- **Finite numerical screening**: Candidates are evaluated on `12` x-points × `4` `a0` values for Family A, all `6` `(x, y)` points for Family B, and `10` x-points for Family C, with refinement from `48` to `120` steps for slow tails. Early rejection occurs only when too few grid points remain for a ≥3-point match. These finite tests can miss series that converge slowly, and fingerprint deduplication can discard alternative spellings. At `n = 2` (Family C) and `n = 3` (Family A), the search recovers **50/50** Stage 4 primary routes.

## 2. Per-n Mechanical Enumeration Results

### Tier 1 — Complete Unrestricted Grammar

| Family | n | Raw Combos | Distinct Exprs | Evaluated Candidates / Instances | Raw Matches | Newly Reached Genuine Targets (non-self) | Runtime (4 cores) |
|---|---:|---:|---:|---:|---:|---|---:|
| `A_1var` | 1 | 78 | 43 | 22 | 1 | `half` (domain-restricted, unstable) | 0.00s |
| `A_1var` | 2 | 1,376 | 555 | 380 | 8 | `sqrt` (strict), `minus`, `inv` | 0.00s |
| `A_1var` | 3 | 24,296 | 8,563 | 6,876 | 49 | `sqr` | 0.04s |
| `A_1var` | 4 | 441,071 | 145,378 | 127,402 | 317 | *(none)* | 0.94s |
| `A_1var` | 5 | 8,308,479 | 2,634,689 | 2,429,598 | 3,006 | *(none)* | 22.92s |
| `B_coupled_2var` | 2 | — | — | 42 pairs | 0 | *(none)* | 0.00s |
| `B_coupled_2var` | 3 | — | — | 1,638 pairs | 2 | `inv` | 0.00s |
| `B_coupled_2var` | 4 | — | — | 35,762 pairs | 9 | `sqrt` | 0.01s |
| `B_coupled_2var` | 5 | — | — | 664,890 pairs | 15 | `sqr` | 0.26s |
| `B_coupled_2var` | 6 | — | — | 11,373,704 pairs | 112 | `minus`, `half` | 4.84s |
| `C_accum_rec` | 1 | 115 | 71 | 50 recs / 640 inst | 1 | `e` (constant) | 0.00s |
| `C_accum_rec` | 2 | 2,769 | 1,267 | 1,092 recs / 16,740 inst | 30 | `exp` (strict w/ A0=0), `sqrt`, `inv`, `minus`, `sqr` | 0.01s |
| `C_accum_rec` | 3 | 67,163 | 26,864 | 25,177 recs / 423,410 inst | 208 | `half`; **NEW `A0=1` `exp` routes** (no `A0=0` charge!) | 0.20s |
| `C_accum_rec` | 4 | 1,677,395 | 626,879 | 608,920 recs / 10,817,790 inst | 2,591 | *(none)* | 5.78s |
| `C_accum_rec` | 5 | 43,420,101 | 15,561,447 | 15,356,587 recs / 282,565,980 inst | 41,917 | *(none genuine; see false-positive audit below)* | 272.78s |

**Key Tier 1 finding at `n = 3`**: Family C mechanically discovers the shifted `A0 = 1` exponential recurrences:
- `fold(add, A0=1, t0=x, t'=mul(t, div(x, add(k, 1))))` — **strict on all `ℝ`** using only `{add, div, mul}` (no `A0 = 0`, no `sub`/`minus`).
- `fold(add, A0=1, t0=x, t'=div(t, div(add(k, 1), x)))` — **domain-restricted (`x ≠ 0`)** using only `{add, div}` (restoring `{add, div}` reach to **10/28** even with full charging).

**False-positive audit at `n = 5`**:
- One `pi` candidate (`fold(add, A0=1, t0=1, t'=avg(t, div(t, sqr(mul(k, add(t, 2))))))`) evaluates to `3.1415954633...` (`diff ≈ 2.81e-6` from `π`) — a numerical coincidence, not `π`.
- One `arcsin` 3/7 candidate (`fold(add, A0=0, t0=x, t'=div(t, add(inv(k), mul(x, add(x, x)))))`) is Euler's `π/2` series coinciding with `arcsin(x)` only at `{-1, 0, 1}`, not `arcsin(x)` on `[-1, 1]`.

### Tier 2 — Explicitly Restricted Sub-Grammar: Separable Hypergeometric Family C (`C_sep`, `n = 5..8`)

**What was dropped**: Nonlinear-in-`t` recurrences, additive-in-`t` recurrences, non-separable `R(k, x)`, `f(x)` of size `> 2`, `r(k)` of size `> 5`, and non-`{add, sub}` fold combiners.
**Why this shape was chosen**: the `C_sep` shape was chosen because classical series, such as the exponential, trigonometric, and hyperbolic series, have successive terms whose ratio factors into a function of `x` and a function of `k`.

**What was kept**: mechanically enumerated expressions `t' = mul(t, mul(f(x), r(k)))`, `t' = mul(t, div(f(x), r(k)))`, `t' = div(t, mul(f(x), r(k)))`, and `t' = div(t, div(f(x), r(k)))` with `size(f) ≤ 2` (173 distinct `f(x)`), `size(r) ≤ 5` (202,560 distinct `r(k)`), exact total size `n = 2 + size(f) + size(r)`.

| Family | n | Term Recurrences | Raw Matches | Newly Reached Genuine Operators | Runtime (4 cores) |
|---|---:|---:|---:|---|---:|
| `C_sep` | 5 | 9,811 | 1,169 | *(none beyond Tier 1)* | 0.01s |
| `C_sep` | 6 | 96,486 | 7,828 | *(none genuine; Euler `π/2` 3-pt coincidence on `arcsin`)* | 0.03s |
| `C_sep` | 7 | 1,028,462 | 67,621 | **`cos` (strict), `cosh` (strict), `sinh` (strict), `artanh` (strict on `(-1,1)`), `arctan` (`\|x\| ≤ 1`)** | 0.30s |
| `C_sep` | 8 | 8,276,072 | 589,394 | **`sin` (strict on `ℝ`)** | 2.12s |

### Smallest `n` at Which Each Non-Rational Target First Appears (Genuine)

| Target | First `n` | Tier / Family | Domain Status | Proved in Lean |
|---|---:|---|---|---|
| `e` (const) | 1 | Tier 1 `C_accum_rec` | constant | `OperatorMapStage4.e_series_from_add_div` |
| `sqrt` | 2 | Tier 1 `A_1var` & `C_accum_rec` | strict (`x ≥ 0`) | `OperatorMapStage4.heron_sqrt_converges_iff` |
| `exp` | 2 (w/ `A0=0`), 3 (w/ `A0=1`) | Tier 1 `C_accum_rec` | strict (`ℝ`) | `OperatorMapStage4.exp_series_strict`, `OperatorMapStage5.exp_series_a0_one_strict` |
| `cos` | 7 | Tier 2 `C_sep` | strict (`ℝ`) | `OperatorMapStage5.cos_series_n7_strict` |
| `cosh` | 7 | Tier 2 `C_sep` | strict (`ℝ`) | `OperatorMapStage5.cosh_series_n7_strict` |
| `sinh` | 7 | Tier 2 `C_sep` | strict (`ℝ`) | `OperatorMapStage5.sinh_series_n7_strict` |
| `artanh` | 7 | Tier 2 `C_sep` | strict (`(-1, 1)`) | `OperatorMapStage5.artanh_series_n7_strict` |
| `arctan` | 7 | Tier 2 `C_sep` | domain-restricted (`\|x\| ≤ 1`) | *(numerical + analytic Gregory–Leibniz)* |
| `ln` | not found by the recursion enumeration | separate composition tier only (see below) | strict (`x > 0`) in that tier | `OperatorMapStage5.composition_ln_strict` |
| `sin` | 8 | Tier 2 `C_sep` | strict (`ℝ`) | `OperatorMapStage5.sin_series_n8_strict` |

## 3. All-n Theorems (Proved in `OperatorMapStage5.lean`)

1. **All-n Impossibility for Family A** (arbitrary AST size `n`):
   - `ratExpr_poly_repr`: Every defined value `y` of a `RatExpr` of any size satisfies `y * Q(x, a) = P(x, a)` with `Q(x, a) ≠ 0`.
   - `familyA_limit_algebraic`: Start from a fixed `a0`. If every iteration step is defined and the sequence converges to `F(x)` for every `x` in a set `I`, and `F(x) ≠ a0` for at least one such `x`, then a nonzero bivariate polynomial `R` satisfies `R(x, F(x)) = 0` on `I`. The earlier hypothesis that the step is defined at the limit has been removed. The cleared polynomial relation passes to the limit even if the step is undefined there.
   - `complex_exp_transcendental_on_Ioo` establishes transcendence of the complex exponential on non-empty real open intervals.
   - **Corollaries**: `familyA_cannot_reach_exp`, `familyA_cannot_reach_ln`, `familyA_cannot_reach_sin`, and `familyA_cannot_reach_cos`. None of these functions is reachable by Family A at any size on a non-empty open interval (restricted to positive `x` for `ln`). These corollaries do not assume that the step is defined at the limit. The formal results cover these four functions and concern Family A only.
2. **Reachability with Families B and C**:
   - In the restricted `C_sep` tier, `cos, cosh, sinh, artanh` are proved strictly reachable at `n = 7`, and `sin` at `n = 8`. From `{avg, div, mul, sub}`, the primary restricted results reach 18/28 operators at `n = 7` and 20/28 at `n = 8`.
   - At `n = 8`, the primary results leave `ln, logx, pow, arsinh, arcosh, arcsin, arccos, arctan` without a proved strict derivation from that seed (`arctan` has a numerical domain-restricted match). For the operators not covered by the Family A corollaries, no general impossibility is proved here. Whether another recursion, or a larger `n`, reaches them remains open, apart from `ln` and its dependents in the separate tiers below.

## 4. Separate Composition Tier and Hand-Supplied Comparison

`enumerate_composition.c` mechanically enumerates unary expressions of composition size at most 5, with leaves `x, 1, 2`, over the nine rational operators and the newly derived operators `cos, cosh, sinh, artanh` (at recurrence `n = 7`), adding `sin` at `n = 8`. Composition size is a separate bound from recursion size `n`. Intermediate expressions are deduplicated by numerical fingerprints, so alternative spellings and operator sets can be lost.

At `n = 7`, size 5 generated 7,838,696 combinations and 283 matches; at `n = 8`, 11,802,221 combinations and 369 matches. All matches are in `stage5_composition_matches.csv`.

- The search found `ln = mul(2, artanh(sub(1, inv(avg(x, 1)))))` at composition size 5, using `{artanh, avg, inv, mul, sub}`. `OperatorMapStage5.composition_ln_strict` proves that it is defined exactly for `x > 0` and equals `ln(x)` there. Only this composition is added to the separate composition rows below; the other composition matches (`exp, tanh, sigma, tan`, and rational or other domain-restricted targets) remain numerical records.
- The exact expression previously presented as enumerated, `ln = mul(2, artanh(div(sub(x, 1), add(x, 1))))`, was not recorded by the composition search. It is retained in the manifest as `hand_supplied` and used only in the separate hand-supplied comparison rows.

## 5. Separate Mechanical Extension E1

E1 adds `sqrt` and `exp` to the Family A step pool. `enumerate_extension_e1.py` now enumerates through size 4. Candidates must use at least one of `sqrt, exp` and both `a` and `x`.

| Size | Raw combinations | Distinct expressions | Candidates classified | Matches |
|---:|---:|---:|---:|---:|
| 1 | 86 | 50 | 0 | 0 |
| 2 | 1,700 | 822 | 42 | 2 |
| 3 | 36,773 | 16,323 | 2,831 | 12 |
| 4 | 842,682 | 356,046 | 114,676 | 104 |

The rerun took 41.79 seconds with 4 worker processes. It tests 9 input values from 3 starting values, for at most 100 iterations. It deduplicates by numerical fingerprint.

The previously cited spelling `sub(add(a, div(x, exp(a))), 1)` is not in `stage5_extension_e1_matches.csv` and is not used in the E1 graph. The size-4 enumeration did record the equivalent strict-on-grid route `sub(a, sub(1, div(x, exp(a))))`, using `{div, exp, sub}`. `OperatorMapStage5.extension_e1_enumerated_newton_ln_strict` proves that, from `a0 = 1`, this recorded iteration converges exactly for `x > 0`, to `ln(x)`. E1 uses this recorded route on top of the complete tier through `n = 5`.

## 6. Generating Sets & Rational-Seed Reach as a Function of `n`

| Level | `proved_strict` min size | Sample `proved_strict` gen set | `proved_all_equiv` min size | `{avg,div,mul,sub}` (strict / all) | `{add,div,mul}` (strict / all) | `{add,div}` (strict / all) |
|---|---:|---|---:|---:|---:|---:|
| n = 1 (complete) | 6 | {arcsin, cos, exp, logx, mul, sqrt} | 4 | 9 / 9 | 7 / 7 | 5 / 7 |
| n = 2 (complete) | 5 | {arcsin, cos, exp, logx, mul} | 4 | 16 / 16 | 9 / 9 | 6 / 9 |
| n = 3 (complete) | 5 | {arcsin, cos, exp, logx, mul} | 4 | 16 / 16 | 10 / 10 | 6 / 10 |
| n = 4, 5 (complete) | 5 | {arcsin, cos, exp, logx, mul} | 4 | 16 / 16 | 10 / 10 | 6 / 10 |
| n = 7 (C_sep, restricted) | 4 | {arcsin, exp, logx, mul} | 3 | 18 / 18 | 10 / 10 | 6 / 10 |
| n = 8 (C_sep, restricted) | 4 | {arcsin, exp, logx, mul} | 3 | 20 / 20 | 10 / 10 | 6 / 10 |
| n = 7 + composition (separate) | 4 | {arcsin, div, mul, sub} | 3 | 23 / 23 | 10 / 10 | 6 / 10 |
| n = 8 + composition (separate) | 4 | {arcsin, div, mul, sub} | 3 | 25 / 25 | 10 / 10 | 6 / 10 |
| n = 7 + hand-supplied bridge (separate) | 4 | {arcsin, div, mul, sub} | 3 | 23 / 23 | 10 / 10 | 6 / 10 |
| n = 8 + hand-supplied bridge (separate) | 4 | {arcsin, div, mul, sub} | 3 | 25 / 25 | 10 / 10 | 6 / 10 |
| E1 through size 4 (separate) | 5 | {arcsin, cos, div, mul, sub} | 4 | 22 / 22 | 10 / 10 | 6 / 10 |

The first six rows are the primary results. Every recursive route added in these rows appears in the enumerator output for the corresponding tier and size. Inherited Stage 4 recursive routes are loaded from `stage4_alternative_routes.csv` and enter at their actual sizes; some were previously introduced too early or cited incorrect theorem names.

All rows share the inherited Stage 2 and Stage 3 baseline graph. In addition to enumerated edges, that baseline includes catalog definitions, two previously proved bridges, and the catalog identity `sigma = inv(add(1, exp(minus(x))))`. In `stage5_derivations.csv`, these are labeled `inherited_catalog_lowering`, `inherited_proved_bridge`, `inherited_catalog_bridge`, and `inherited_enumerated`. The combined map retains these inherited identities.

## 7. Verification

Run `taskset -c 0-3 python3 ./verify_stage5.py`:
- Recompiles `OperatorMapStage5.lean` and checks for `sorry`, `admit`, `native_decide`, and custom axioms.
- Checks axioms of the Stage 5 theorems and every theorem cited by the manifest or derivations.
- Checks that every route labeled enumerated in the manifest and derivations appears for the same target in an enumerator output of the declared tier and size, with the correct operator charges. Rejects hand-supplied, composition, or extension routes outside their separate tiers, and runs negative tests of these checks.
- Recomputes generating-set sizes, derivation steps, and seed reachability, and checks that the documentation has no escaped backticks.

## Compact Provenance Extract Note

The full raw `C_sep` enumerator output (`stage5_c_sep_matches_raw.csv`, 666,012 rows, ~102 MB) is excluded from git. In its place, `stage5_c_sep_matches_extract.csv` retains the exact enumerator rows for all 5 proved `C_sep` manifest routes (`cos`, `cosh`, `sinh`, `artanh` at size 7; `sin` at size 8) plus 2 representative `arctan` size-7 numerical matches, which is sufficient for `provenance_stage5.py`, `verify_stage5.py`, and the cross-directory independent verifier.

## Raw Match Rows

`stage5_complete_matches_raw.csv`, `stage5_c_n5_complete_nonrat_matches.csv`, `stage5_composition_matches.csv`, and `stage5_extension_e1_matches.csv` are numerical screening output. They are **unverified raw candidates**: not every row was certified as a route, and an independent re-evaluation found some complete-grammar rows that do not remain at the recorded target under longer iteration. No proved result depends on a raw row except as a provenance lookup that a cited enumerated expression occurs in the enumerator output. The proved routes are the 40 rows of `stage5_proved_routes_manifest.json`. See `recheck/RECHECK_AUDIT.md`.
