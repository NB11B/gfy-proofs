# Stage 5 Recheck — Audit of Family A Impossibility and Reachability of `exp, ln, sin, cos`

Directory: `operator-map-stage5/recheck/` (relative to `formal-math/bridges/`). Existing Stage 5 files are otherwise unchanged, apart from the raw-candidate note added to `STAGE5_SIZE_N.md`.

Independent re-verification of this directory is part of `formal-math/bridges/verify_all_connections.py`, which `build_all.sh` runs. That checker recompiles nothing by itself; `build_all.sh` compiles `RecheckStage5.lean` and audits its axioms.

## 1. Audit of `familyA_cannot_reach_{exp,ln,sin,cos}` in `OperatorMapStage5.lean`

- **Grammar**: `RatExpr` covers the 9 rational operators (`inv, half, minus, sqr, add, sub, mul, div, avg`), the constants `1, 2`, and the variables `a, x`.
- **Real semantics**: `RatExpr.evalOpt` matches exact real arithmetic with `none` on division by zero; `partialIter` threads `Option` via `.bind`; `PartialConverges` requires every step to be defined and the sequence to converge in `ℝ`.
- **Non-vacuity**: `RecheckStage5.heron_satisfies_familyA_hyp` proves that Heron's iteration `avg(a, div(x, a))` from `a0 = 1` satisfies the hypotheses of `familyA_limit_algebraic` on `(0, 4)` for `Real.sqrt`, and `RecheckStage5.heron_limit_algebraic` applies it.
- **Scope**: The theorem holds for arbitrary AST size `n`, does not require the step to be defined at the limit, and applies to one-variable rational iteration from a fixed start `a0` that converges on a non-empty open interval `(u, v)`. Within that scope the checked relaxations below do not produce a counterexample. It does not rule out multi-variable systems with a diverging state (for example an internal counter), external counters or series (Family C), finite-step approximations, or matching on isolated or finite point sets. This is a statement about the hypotheses that were checked, not a claim that every possible relaxation has been examined.

## 2. Relaxation Map for `exp, ln, sin, cos`

| Combination / Relaxation | `exp` | `ln` | `sin` | `cos` | Proof / Witness & Provenance |
|---|---|---|---|---|---|
| Family A (1-var, fixed `a0`, any `n`) | **No** | **No** | **No** | **No** | Proved in Lean (`OperatorMapStage5.familyA_cannot_reach_*`) |
| (a) `x`-dependent rational start `a0(x)` | **No** | **No** | **No** | **No** | Proved in Lean (`RecheckStage5.familyA_ratStart_cannot_reach_*`). An arbitrary, not necessarily rational, `a0(x)` is outside this statement: it can encode `F(x)` itself. |
| (b) 2 coupled rational vars, no counter (`b` may diverge) | Not found (`n ≤ 3`) | Not found (`n ≤ 3`) | Not found (`n ≤ 3`) | Not found (`n ≤ 3`) | Numerical search only: `enumerate_coupled2_free.c`, total size `≤ 3`, 42,826 pairs, 0 matches, 60 iteration steps, match tolerance `1e-6`, grid `{-1, -0.5, -0.25, 0, 0.25, 0.5, 1, 1.5, 2, 3}`, starts `a0 ∈ {0, 1, x}`, `b0 ∈ {1, x}`. Re-run independently with the same result. Not a proof for larger sizes, other starts, or slower convergence. |
| (b) 3 coupled rational vars `(A, t, k)`, restricted shape, no external counter | **Yes** (strict on the tested grid, `ℝ`) | **Yes** (strict, `x > 0`, rational `t0(x)`; supplied, not found by this search) | **Yes** (strict, `ℝ`; supplied) | **Yes** (strict, `ℝ`; supplied) | `exp`: mechanically enumerated by `enumerate_coupled3.c` (total size 4) and proved (`coupled3_exp_strict`). `cos, sin, ln`: supplied in coupled-3 form and proved (`coupled3_{cos,sin,ln}_strict`). |
| (c) Periodic orbits / every `p`-th iterate (`a_{p*m+r}`) | **No** | **No** | **No** | **No** | Proved in Lean (`RecheckStage5.familyA_periodic_cannot_reach_*`, all `p ≥ 1, r ≥ 0`) |
| (d) Fixed finite number of steps `M` | **No** (approx only) | **No** (approx only) | **No** (approx only) | **No** (approx only) | Proved in Lean (`RecheckStage5.familyA_finite_steps_cannot_reach_*`); a fixed `M` yields a rational function of `x` |
| (e) Series (Family C, `A0 ∈ {0,1}, t0 ∈ {1,x}`) | **Yes** (`n = 2, 3`, strict) | Not in `{1, x}` `t0` grammar (`n ≤ 5` complete, `n ≤ 8` `C_sep`) | **Yes** (`n = 8` `C_sep`, strict) | **Yes** (`n = 7` `C_sep`, strict) | All three mechanically enumerated and proved in `OperatorMapStage5.lean` |
| (e) Direct series for `ln` with rational `t0(x)` | — | **Yes** (strict, `x > 0`, with `x ≠ -1` excluded) | — | — | Supplied witness: `t0 = 2*(x-1)/(x+1)`, `t' = t * ((x-1)/(x+1))^2 * (1 - 1/(k+1/2))`, proved in `RecheckStage5.coupled3_ln_strict` under the hypothesis `x + 1 ≠ 0`. See section 5. |
| (e) `ln` via inverting `exp` (Extension E1) or composing `artanh` | — | **Yes** (strict, `x > 0`) | — | — | Both mechanically enumerated and proved: E1 size 4 `sub(a, sub(1, div(x, exp(a))))` (`extension_e1_enumerated_newton_ln_strict`); composition size 5 `mul(2, artanh(sub(1, inv(avg(x, 1)))))` (`composition_ln_strict`) |

### Restricted shape of the 3-variable search

`enumerate_coupled3.c` does not search arbitrary 3-variable rational systems. It uses a restricted accumulator/term/counter shape:

- `f_A(A, t)` is one of the 7 size-1 binary rational combinations of `A` and `t`: `add(A, t)`, `mul(A, t)`, `avg(A, t)`, `sub(A, t)`, `sub(t, A)`, `div(A, t)`, `div(t, A)`.
- `f_k` is a size-1 rational expression over leaves `{k, 1, 2}` that contains `k`.
- `f_t` is a rational expression of size 1 or 2 over leaves `{t, k, x, 1, 2}` that contains both `t` and `x`.
- Total size is `size(f_A) + size(f_t) + size(f_k) = 2 + size(f_t)`, so only total sizes 3 and 4 are searched.
- Starts are `A0 ∈ {0, 1}`, `t0 ∈ {1, x}`, `k0 = 1`. The literal start `A0 = 0` is an uncharged start in this search: writing `0` is not counted as an operator, unlike the Stage 5 zero constructions `sub(1, 1)`, `add(1, minus(1))` and `avg(1, minus(1))`.
- Only the first coordinate `A` is read out. The search uses 60 iteration steps, tolerance `1e-6`, and the 10-point grid above. It recorded 2 matches, both for `exp` at total size 4.

The supplied `cos`, `sin` and `ln` coupled-3 witnesses are outside that searched range: their term updates have sizes 7, 8 and 10, so their total sizes are 9, 10 and 12. They are proved witnesses, not outputs of this search. A "not found" result for the 3-variable search would therefore not apply to them, and the two recorded `exp` matches are the only routes this restricted search produced.

## 3. Audit of `n ≤ 5` Full-Grammar Search (Slow Convergence & Matching Rules)

- **Blind spot in the original matching rule**: In `enumerate_stage5.c` and `enumerate_c_n5_complete.c`, a slowly contracting point (`fc == 2`, refined to `N = 120`) sets `x_ok[xi] = 1` and can then set `bad = 1` if its unconverged value differs by more than `1e-6` from the target. That could reject a genuine slow series.
- **Empirical recheck (`recheck_c_slow.c`)**: Re-ran complete Family C for `n = 1..4` and `n = 5`, targeting `{exp, ln, sin, cos}`, with `N = 48` refined to `N = 400` for slowly contracting points, `tol = 1e-5` on the tightened check, `tol = 1e-6` on fast points, `tol = 1e-3` on slow points, and without letting `fc == 2` set `bad = 1`. Result: **0 missed `ln`, `sin`, or `cos` routes at `n ≤ 5`**, and only the 4 already-known `exp` routes at `n = 2, 3`. This conclusion holds only within the tested step counts (`N = 48`, refined to `400`) and those tolerances. It is numerical evidence, not a proof that no slower route exists.
- **Why Family B (`n ≤ 6`) could not reach them**: Family B had leaves `{a, b}` only (no `x, 1, 2` in the step) and required both `a` and `b` to converge.

## 4. Verification

- `RecheckStage5.lean` compiles cleanly, with zero `sorry`. `build_all.sh` compiles it after `OperatorMapStage4` and `OperatorMapStage5` and audits the axioms of every constant it declares.
- The recorded routes were re-evaluated independently: the 4 slow-recheck `exp` routes and the 2 coupled-3 `exp` routes, plus the supplied coupled-3 `cos`, `sin` and `ln` witnesses.
- `enumerate_coupled2_free` and `enumerate_coupled3` were recompiled from the committed sources and re-run: 42,826 pairs with 0 matches, and 2 `exp` matches, identical to the recorded CSV. `recheck_c_slow` was re-run for `n ≤ 4` and for `n = 5`.

## 5. The point `x = -1` for `coupled3_ln_strict`

`coupled3_ln_strict` assumes `x + 1 ≠ 0`. That point is excluded, and it is not a refusal in Lean. Lean's real division is total, with `a / 0 = 0`, so at `x = -1` the start `t0 = 2 * ((x - 1) / (x + 1))` evaluates to `0`. `RecheckStage5.coupled3_ln_at_neg_one` proves that the state is then `(0, 0, m + 1)` for every `m`, and `RecheckStage5.coupled3_ln_at_neg_one_tendsto` proves that the accumulator converges to `0`. Since `Real.log` is not defined at `-1` in the sense used by the route (the real logarithm is stated for `x > 0`), this is a spurious convergent value, and the theorem's hypothesis `x + 1 ≠ 0` excludes it. Under a partial semantics that refuses division by zero, the same start would be undefined; the Lean statement does not use that semantics.

## 6. Raw Stage 5 match rows

The raw enumerator outputs `stage5_complete_matches_raw.csv` (6,349 rows), `stage5_c_n5_complete_nonrat_matches.csv` (664 rows), `stage5_composition_matches.csv` (811 rows) and `stage5_extension_e1_matches.csv` (118 rows) are numerical screening output. They were not all certified as routes. An independent numerical re-evaluation reproduced the composition and extension rows, and reproduced most complete-grammar rows, but some raw rows do not stay at the recorded target when the iteration is continued, or disagree at a grid point. They are **unverified raw candidates**. No proved route, derivation, generating-set size or reach count depends on a raw row except as a provenance lookup that the cited enumerated expression occurs in the enumerator output. The proved routes are the 40 rows of `stage5_proved_routes_manifest.json`.
