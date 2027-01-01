# Closeout of Open Fractal Series in 𝒜_DD

**Workspace:** `/workspace/research/emergence-engine/`  
**Checker snapshot:** 17:40 EST, 2026-12-31.  
**Notation:** Exact fractions and symbols only; decimals appear only in timings. Local work only.

## 1. Summary

The fractal set is the 943 distinct words in `bridges_results.jsonl` with `bridge_type == "open"` and `gap == "G1_fractal"`. Counts were recomputed by word from `dd_results.jsonl`, `dd_extend_results.jsonl`, `dd_sweep_results.jsonl`, and `dd_close_results.jsonl`. A word is counted once; any confirmed record takes precedence, otherwise the latest record is used. The 31 non-fractal records in `dd_results.jsonl` are excluded. Repeated runs in `dd_sweep_results.jsonl` do not create additional words. No word is confirmed in more than one record, and class, depth, seed, predicted shape, and operator signature agree across files.

| Confirmation source | Confirmed words |
| --- | --- |
| `dd_results.jsonl` | 104 |
| `dd_extend_results.jsonl` | 47 |
| `dd_sweep_results.jsonl` | 572 |
| `dd_close_results.jsonl` (new) | 95 |
| **Recorded total** | **818** |

**Recorded final totals:** 818/943 confirmed, 125/943 still capped, 0 counterexamples, 0 untested. Previously, 723 were confirmed.

**Qualification:** five of the 818 recorded confirmations are trivial relations caused by duplicate dilation scales (§6). Four are new in this closeout and one is from the earlier sweep. Excluding them leaves **813 confirmed** and **130 unresolved**: the 125 recorded as still capped plus these 5 reopened cases. None of the five is a counterexample. The underlying result files have not been changed.

The closeout reran all 220 words that were not previously confirmed:

| Phase | Words | Recorded confirmed | Of which trivial | Still capped |
| --- | --- | --- | --- | --- |
| flagged (13 earlier flagged + 2 untested) | 15 | 15 | 0 | 0 |
| capped_priority | 123 | 44 | 0 | 79 |
| capped_single_q | 82 | 36 | 4 | 46 |
| **Total** | 220 | 95 | 4 | 125 |

Earlier records labeled `counterexample` were misses inside a bounded search box, as described in `DD_SWEEP.md`. All 13 remaining such labels, both previously untested depth-6 words, and 80 of the 205 previously capped words are now recorded as confirmed.

`DD_SWEEP.md` reported 206 capped and 12 flagged cases before this closeout. The data files and the closeout logs give **205 capped and 13 flagged**. The flagged word not listed among the 12 in `DD_SWEEP.md` is `Fix(Fix(cantor_egf; Mx); Jq_1/3)`: it was `still_capped` in `dd_extend_results.jsonl` and labeled `counterexample` in `dd_sweep_results.jsonl`.

## 2. Final totals by predicted class and depth

"Recorded confirmed" uses the statuses in the files. "Excluding trivial" removes the five cases in §6.

### By `pred_class`

| pred_class | Total | Before | New | Recorded confirmed | Still capped | Counterexamples | Untested | Trivial | Excluding trivial | Confirmed fraction, excluding trivial |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `DD_single_q` | 479 | 394 | 39 | 433 | 46 | 0 | 0 | 5 | 428 | 428/479 |
| `DD_gamma_gauge` | 242 | 224 | 16 | 240 | 2 | 0 | 0 | 0 | 240 | 120/121 |
| `DD_multi_base` | 192 | 102 | 28 | 130 | 62 | 0 | 0 | 0 | 130 | 65/96 |
| `DD_refined_exp` | 30 | 3 | 12 | 15 | 15 | 0 | 0 | 0 | 15 | 1/2 |
| **Total** | 943 | 723 | 95 | 818 | 125 | 0 | 0 | 5 | 813 | 813/943 |

### By depth

| depth | Total | Before | New | Recorded confirmed | Still capped | Counterexamples | Untested | Trivial | Excluding trivial | Confirmed fraction, excluding trivial |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 10 | 10 | 0 | 10 | 0 | 0 | 0 | 0 | 10 | 1 |
| 2 | 354 | 341 | 4 | 345 | 9 | 0 | 0 | 0 | 345 | 115/118 |
| 3 | 464 | 350 | 60 | 410 | 54 | 0 | 0 | 5 | 405 | 405/464 |
| 4 | 67 | 12 | 17 | 29 | 38 | 0 | 0 | 0 | 29 | 29/67 |
| 5 | 40 | 8 | 11 | 19 | 21 | 0 | 0 | 0 | 19 | 19/40 |
| 6 | 8 | 2 | 3 | 5 | 3 | 0 | 0 | 0 | 5 | 5/8 |
| **Total** | 943 | 723 | 95 | 818 | 125 | 0 | 0 | 5 | 813 | 813/943 |

### By class and depth

| pred_class | Depth 1 | Depth 2 | Depth 3 | Depth 4 | Depth 5 | Depth 6 |
| --- | --- | --- | --- | --- | --- | --- |
| `DD_single_q` | 10/10 | 215/219 | 178/209 | 18/27 | 10/12 | 2/2 |
| `DD_gamma_gauge` | 0/0 | 72/72 | 168/170 | 0/0 | 0/0 | 0/0 |
| `DD_multi_base` | 0/0 | 55/59 | 61/81 | 2/22 | 9/24 | 3/6 |
| `DD_refined_exp` | 0/0 | 3/4 | 3/4 | 9/18 | 0/4 | 0/0 |

Each cell is recorded confirmed / total. The five trivial cases are all `DD_single_q` at depth 3.

## 3. The 15 phase-1 words

Observed shape is `(r, s, dx, exponential tag)`, applied after the listed preprocessing. Held-out terms equal `260 − (columns + 4)`.

| # | Word | Previous state | Preprocessing | Observed shape | Columns | Held-out terms | Independent recheck |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `J(Mx(J12(takagi_ogf)))` | flagged | Gamma_unweight(1/2), Borel | `(5, 1, 5, 2)` | 162 | 94 | PASS |
| 2 | `J(Mx(J13(takagi_ogf)))` | flagged | Gamma_unweight(1/3), Borel | `(5, 1, 5, 2)` | 162 | 94 | PASS |
| 3 | `Fix(takagi_ogf; Mx∘S_1/3)` | flagged | Borel | `(2, 2-base(4), 4, 2)` | 135 | 121 | PASS |
| 4 | `J12(Mx(J12(takagi_ogf)))` | flagged | Borel | `(5, 1, 5, 2)` | 162 | 94 | PASS |
| 5 | `Fix(cantor_ogf; J∘S_2)` | flagged | Borel | `(6, 2-base(4), 2, 1)` | 168 | 88 | PASS |
| 6 | `Fix(cantor_ogf; J∘S_1/2)` | flagged | Borel | `(6, 2-base(4), 2, 1)` | 168 | 88 | PASS |
| 7 | `Fix(cantor_egf; Jq_1/3∘S_1/3^2)` | flagged | none | `(0, 3, 1, ref_2/9_0123)` | 32 | 224 | PASS |
| 8 | `Fix(Fix(cantor_egf; Mx); Jq_1/3)` | flagged | none | `(0, 2, 3, ref_2/9_0134)` | 48 | 208 | PASS |
| 9 | `Fix(cantor_ogf; J+J∘S_1/2)` | flagged | Borel | `(6, 2-base(4), 2, 1)` | 168 | 88 | PASS |
| 10 | `Fix(cantor_ogf; J∘S_1/3)` | flagged | Borel | `(6, 2, 2, 1)` | 126 | 130 | PASS |
| 11 | `Fix(cantor_ogf; J∘S_2/3)` | flagged | Borel | `(6, 2-base(4), 2, 1)` | 168 | 88 | PASS |
| 12 | `Fix(cantor_ogf; J+J∘S_1/3)` | flagged | Borel | `(6, 2, 2, 1)` | 126 | 130 | pending |
| 13 | `Fix(Fix(cantor_egf; J∘S_1/2); J∘S_1/3)` | untested | none | `(4, 2-base(6a), 0, 1)` | 60 | 196 | pending |
| 14 | `Fix(Fix(cantor_egf; J∘S_1/3); J∘S_1/2)` | untested | none | `(4, 2-base(6a), 0, 1)` | 60 | 196 | pending |
| 15 | `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` | flagged | Borel | `(4, 3, 0, ref_2/9_0123)` | 80 | 176 | pending |

## 4. Independent recheck of the 25 selected words

`dd_close_equations.jsonl` contains 25 records: all 15 phase-1 words and 10 sampled words. Only **24** contain saved equations. The sample `Fix(takagi_ogf; J∘S_2)` has status `NO_EQUATION` and no terms (§6). All 25 records agree with `dd_close_results.jsonl` on shape, column count, held-out count, and preprocessing.

`verify_close.py` rebuilds each series with the plain operators in `series_ops.py` and checks the residual of every coefficient from $n=0$ through $n=259$ in exact fractions. It also requires a nontrivial relation using at least two distinct scales and at least 20 held-out terms. This is a finite exact check, not a proof for all coefficients.

**Checker log:** 17 PASS, 1 FAIL, 7 pending, out of 25, as of 17:40 EST. The checker (PID 311182) is still running and was left untouched.

| # | Group | Word | Observed shape | Columns | Nonzero coefficients | Held-out terms | Recheck | Fast series agrees | Preprocessing agrees |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | phase1 | `J(Mx(J12(takagi_ogf)))` | `(5, 1, 5, 2)` | 162 | 28 | 94 | PASS | True | True |
| 2 | phase1 | `J(Mx(J13(takagi_ogf)))` | `(5, 1, 5, 2)` | 162 | 28 | 94 | PASS | True | True |
| 3 | phase1 | `Fix(takagi_ogf; Mx∘S_1/3)` | `(2, 2-base(4), 4, 2)` | 135 | 19 | 121 | PASS | True | True |
| 4 | phase1 | `J12(Mx(J12(takagi_ogf)))` | `(5, 1, 5, 2)` | 162 | 28 | 94 | PASS | True | True |
| 5 | phase1 | `Fix(cantor_ogf; J∘S_2)` | `(6, 2-base(4), 2, 1)` | 168 | 60 | 88 | PASS | True | True |
| 6 | phase1 | `Fix(cantor_ogf; J∘S_1/2)` | `(6, 2-base(4), 2, 1)` | 168 | 60 | 88 | PASS | True | True |
| 7 | phase1 | `Fix(cantor_egf; Jq_1/3∘S_1/3^2)` | `(0, 3, 1, ref_2/9_0123)` | 32 | 14 | 224 | PASS | True | True |
| 8 | phase1 | `Fix(Fix(cantor_egf; Mx); Jq_1/3)` | `(0, 2, 3, ref_2/9_0134)` | 48 | 36 | 208 | PASS | True | True |
| 9 | phase1 | `Fix(cantor_ogf; J+J∘S_1/2)` | `(6, 2-base(4), 2, 1)` | 168 | 66 | 88 | PASS | True | True |
| 10 | phase1 | `Fix(cantor_ogf; J∘S_1/3)` | `(6, 2, 2, 1)` | 126 | 54 | 130 | PASS | True | True |
| 11 | phase1 | `Fix(cantor_ogf; J∘S_2/3)` | `(6, 2-base(4), 2, 1)` | 168 | 60 | 88 | PASS | True | True |
| 12 | phase1 | `Fix(cantor_ogf; J+J∘S_1/3)` | `(6, 2, 2, 1)` | 126 | 58 | 130 | pending | — | — |
| 13 | phase1 | `Fix(Fix(cantor_egf; J∘S_1/2); J∘S_1/3)` | `(4, 2-base(6a), 0, 1)` | 60 | 32 | 196 | pending | — | — |
| 14 | phase1 | `Fix(Fix(cantor_egf; J∘S_1/3); J∘S_1/2)` | `(4, 2-base(6a), 0, 1)` | 60 | 32 | 196 | pending | — | — |
| 15 | phase1 | `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` | `(4, 3, 0, ref_2/9_0123)` | 80 | 53 | 176 | pending | — | — |
| 16 | sample | `Fix(takagi_egf; Jq_1/2)` | `(0, 2, 3, ref_1/4_4x6)` | 72 | 22 | 184 | PASS | True | True |
| 17 | sample | `Fix(takagi_egf; Jq_1/2∘S_1/2^2)` | `(0, 3, 3, ref_1/4_4x6)` | 88 | 22 | 168 | PASS | True | True |
| 18 | sample | `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/3)` | `(0, 3, 2, ref_2/27_sparse)` | 96 | 60 | 160 | pending | — | — |
| 19 | sample | `Fix(cantor_ogf; Jq_1/3∘S_1/3)` | `(4, 2, 0, ref_2/9_0123)` | 60 | 41 | 196 | PASS | True | True |
| 20 | sample | `Fix(Fix(cantor_egf; Jq_1/3); J)` | `(6, 2, 1, ref_2/9_full5)` | 210 | 116 | 46 | pending | — | — |
| 21 | sample | `Fix(cantor_ogf; Jq_1/2)` | `(4, 2-base(6), 0, 2nd_ref(1/6))` | 210 | 135 | 46 | pending | — | — |
| 22 | sample | `Jq_1/2(Jq_1/3(J(cantor_ogf)))` | `(4, 2-base(6a), 1, 1)` | 120 | 20 | 136 | PASS | True | True |
| 23 | sample | `Fix(takagi_ogf; J∘S_2)` | `(0, 2-base(4), 0, 2)` | 11 | 0 | 245 | FAIL (no saved equation) | True | True |
| 24 | sample | `J2(J2(cantor_ogf))` | `(8, 1, 4, 1)` | 180 | 15 | 76 | PASS | True | True |
| 25 | sample | `Fix(takagi_egf; J2∘S_1/2)` | `(6, 2, 4, 2)` | 225 | 119 | 31 | PASS | True | True |

Failure lines, verbatim:

```text
FAIL sample Fix(takagi_ogf; J∘S_2) held 245 scales [] fast_agrees True prep_ok True
```

The available checker lines agree with the saved held-out counts, and all report that the fast series and preprocessing agree.

The other 70 newly confirmed words (95 − 25) have no saved equation in this file and were not independently rechecked here.

## 5. Refinement families in `obs_shape`

An equation has the form
$$\sum_{i,a,\lambda,j} c_{i,a,\lambda,j}\,x^j e^{\lambda x}\,(D^i f)(a x) \;+\; \sum_{\lambda,j} b_{\lambda,j}\,x^j e^{\lambda x} \;=\; 0,$$
where $i\le r$ and $j\le d_x$. The base exponential rate $\rho$ is $2/3$ for Cantor and $1/2$ for Takagi, with seed dilation $q$ equal to $1/3$ and $1/2$ respectively.

An integer scale label $s$ means the powers $\{1,q,\ldots,q^s\}$ of a single base. The tags `1` and `2` are the predictor's exponential-degree labels; both use left-hand rates $\{0,\rho\}$. The right-hand side is omitted when the word is predicted homogeneous, and otherwise uses $\{0,\rho,2\rho\}$.

| Exponential tag | New confirmations | Left-hand rates | Right-hand rates | Meaning |
| --- | --- | --- | --- | --- |
| `1` | 31 | $\{0,\rho\}$ | none if predicted homogeneous; otherwise $\{0,\rho,2\rho\}$ | base tag |
| `2` | 48 | $\{0,\rho\}$ | none if predicted homogeneous; otherwise $\{0,\rho,2\rho\}$ | base tag |
| `ref_1/4_4x6` | 5 | Takagi: $0,1/4,1/2,3/4$ | $0,1/4,1/2,3/4,1,5/4$ | 4 left and 6 right rates spaced by $\rho q=1/4$; always inhomogeneous |
| `ref_2/9_0123` | 4 | Cantor: $0,2/9,4/9,2/3$ | none | left multiples 0, 1, 2, 3 of $\rho q=2/9$ |
| `ref_2/9_0134` | 1 | Cantor: $0,2/9,2/3,8/9$ | none | left multiples 0, 1, 3, 4 of $2/9$; this confirmed word is homogeneous |
| `ref_2/9_full5` | 1 | Cantor: $0,2/9,4/9,2/3,8/9$ | none | all multiples 0 through 4 of $2/9$; this confirmed word is homogeneous |
| `ref_2/27_sparse` | 1 | Cantor: $0,2/27,2/9,8/27,2/3,20/27,8/9,26/27$ | none | second refinement, step $\rho q^2=2/27$; sums of subsets of $\{2/27,2/9,2/3\}$; searched only for $r\le3$, $d_x\le4$ |
| `2nd_ref(1/6)` | 4 | Cantor: $0,1/6,1/3,1/2,2/3,5/6,1$ | none or same rates, according to predicted homogeneity | second-level refinement for Cantor with $J_{q=1/2}$: $(2/3)(1/2)(1/2)=1/6$; also seen in the earlier sweep |

New confirmations using refined exponential families:

| Word | Observed shape | Columns | Held-out terms | Independent recheck |
| --- | --- | --- | --- | --- |
| `Fix(cantor_egf; Jq_1/3∘S_1/3^2)` | `(0, 3, 1, ref_2/9_0123)` | 32 | 224 | PASS |
| `Fix(Fix(cantor_egf; Mx); Jq_1/3)` | `(0, 2, 3, ref_2/9_0134)` | 48 | 208 | PASS |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` | `(4, 3, 0, ref_2/9_0123)` | 80 | 176 | pending |
| `Fix(takagi_egf; Jq_1/2)` | `(0, 2, 3, ref_1/4_4x6)` | 72 | 184 | PASS |
| `Fix(takagi_egf; Jq_1/2∘S_1/2)` | `(0, 2, 3, ref_1/4_4x6)` | 72 | 184 | not selected |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3)` | `(4, 2, 0, ref_2/9_0123)` | 60 | 196 | PASS |
| `Fix(cantor_ogf; Jq_1/3)` | `(4, 2, 0, ref_2/9_0123)` | 60 | 196 | not selected |
| `Fix(Fix(takagi_egf; Jq_1/2); Mx)` | `(0, 2, 4, ref_1/4_4x6)` | 90 | 166 | not selected |
| `Fix(Fix(takagi_egf; Mx); Jq_1/2)` | `(0, 2, 5, ref_1/4_4x6)` | 108 | 148 | not selected |
| `Fix(Fix(cantor_egf; Jq_1/3); J)` | `(6, 2, 1, ref_2/9_full5)` | 210 | 46 | pending |
| `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/3)` | `(0, 3, 2, ref_2/27_sparse)` | 96 | 160 | pending |
| `Fix(takagi_egf; Jq_1/2∘S_1/2^2)` | `(0, 3, 3, ref_1/4_4x6)` | 88 | 168 | PASS |
| `Fix(cantor_ogf; Jq_1/2)` | `(4, 2-base(6), 0, 2nd_ref(1/6))` | 210 | 46 | pending |
| `Fix(cantor_ogf; Jq_1/2∘S_1/2)` | `(4, 2-base(6), 0, 2nd_ref(1/6))` | 210 | 46 | not selected |
| `Fix(Fix(cantor_egf; Jq_1/2); Mx)` | `(0, 2-base(6), 2, 2nd_ref(1/6))` | 126 | 130 | not selected |
| `Fix(Fix(cantor_egf; Mx); Jq_1/2)` | `(0, 2-base(6), 4, 2nd_ref(1/6))` | 210 | 46 | not selected |

Both phase-1 words `Fix(cantor_egf; Jq_1/3∘S_1/3^2)` and `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` were confirmed with `ref_2/9_0123`, the first family tried in that branch. `DD_SWEEP.md` had expected these to need $e^{2x/27}$; the recorded witnesses do not use it. The only new `ref_2/27_sparse` witness is `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/3)`.

The code also contains `ref_1/4_5x7`, `ref_1/8_8x10`, `ref_2/27_full10`, multi-base `ref_mb1(...)`, and inhomogeneous fallbacks. No new confirmation records those tags.

### Scale families

For two dilation bases, let $q_1<q_2$ be the sorted bases.

| Scale label | New confirmations | Scales |
| --- | --- | --- |
| `1` | 27 | $\{1,q\}$ |
| `2` | 26 | $\{1,q,q^2\}$ |
| `3` | 6 | $\{1,q,q^2,q^3\}$ |
| `2-base(4)` | 25 | $[1,q_1,q_2,q_1q_2]$; the list is not deduplicated (§6) |
| `2-base(6a)` | 4 | $\{1,q_1,q_2,q_1^2,q_1q_2,q_1^2q_2\}$; extends the smaller base |
| `2-base(6b)` | 3 | $\{1,q_1,q_2,q_2^2,q_1q_2,q_1q_2^2\}$; extends the larger base |
| `2-base(6)` | 4 | $\{1,p,q,p^2,pq,p^2q\}$; used only with `2nd_ref(...)`, where $p$ is the Jackson base and $q$ the seed base |

`2-base(6a)` and `2-base(6b)` are new labels relative to the earlier confirmed records. For the Cantor pair $q_1=1/3$, $q_2=1/2$:

- `2-base(4)`: $1,1/3,1/2,1/6$;
- `2-base(6a)`: $1,1/2,1/3,1/6,1/9,1/18$;
- `2-base(6b)`: $1,1/2,1/3,1/4,1/6,1/12$.

All four new `2-base(6a)` cases are Cantor words, including both previously untested depth-6 words. The three `2-base(6b)` cases are `Jq_1/2(Jq_1/2(J(cantor_ogf)))`, `Jq_1/2(Jq_1/2(J2(cantor_ogf)))`, and `Jq_1/2(Jq_1/3(J2(takagi_egf)))`. No new confirmation uses `2-base(8)` or `3-base(8)`; `2-base(9)` exists only in deep mode, which was not used.

## 6. Trivial confirmations from duplicate scales

For Takagi words containing $S_2$, the extracted bases can be $q_1=1/2$ and $q_2=2$. Then `2-base(4)` is
$$[1,\tfrac12,2,\tfrac12\cdot2]=[1,\tfrac12,2,1].$$
The search requires only that a null vector use the first scale position and some other scale position. It therefore accepts $f(x)-f(x)=0$ between the two identical positions. The independent checker correctly requires two distinct scale values.

Each of the following five words was recorded as confirmed at $r=0$, `2-base(4)`, $d_x=0$, tag `2`, with 11 columns, and was marked as a cancellation. An exact Fraction nullspace calculation on the first 20 coefficients, using the plain operators, gives exactly two basis relations for every one:
$$-f(x)+f(x)=0,\qquad -e^{x/2}f(x)+e^{x/2}f(x)=0.$$
Any exact relation on all coefficients must also hold on these 20, so this recorded shape contains only trivial relations for these words.

| Word | Confirmation recorded in | Depth | Columns | Recorded held-out terms |
| --- | --- | --- | --- | --- |
| `Fix(takagi_egf; J∘S_2)` | `dd_sweep_results.jsonl` | 3 | 11 | 225 |
| `Fix(takagi_ogf; J∘S_2)` | `dd_close_results.jsonl` | 3 | 11 | 245 |
| `H(S_2(J2(takagi_ogf)))` | `dd_close_results.jsonl` | 3 | 11 | 245 |
| `J(S_2(J2(takagi_ogf)))` | `dd_close_results.jsonl` | 3 | 11 | 245 |
| `Jq_1/2(S_2(J2(takagi_ogf)))` | `dd_close_results.jsonl` | 3 | 11 | 245 |

`Fix(takagi_egf; J∘S_2)` was also highlighted as a cancellation in `DD_SWEEP.md`. For `Fix(takagi_ogf; J∘S_2)`, the saving step recorded `NO_EQUATION` with nullity 2. Those two null vectors are the trivial differences above.

Reconstructing the recorded scale lists found these five confirmed words with duplicate scales. Whenever `2-base(4)` duplicates a scale, the trivial relation already exists at the smallest box, $r=0$ and $d_x=0$. The larger two-base families deduplicate through sets. The proposed fix is to deduplicate `2-base(4)` and compare distinct scale **values** in `dd_close.py`, `dd_sweep.py`, and `dd_extend.py`, then rerun these five words. That fix has not been applied.

## 7. Cancellations

In the code, `cancellation` is true if observed $r$ is less than predicted $r$, observed numeric $s$ is less than predicted $s$, or observed $d_x$ is less than predicted $d_x$. Multi-base scale labels are not compared with predicted $s$, and the exponential tag is ignored. The flag is therefore weaker than saying the whole equation is smaller than predicted.

| Source | Confirmed | Recorded cancellations | Fraction | Another dimension exceeds prediction | Trivial duplicate-scale cases |
| --- | --- | --- | --- | --- | --- |
| `dd_results.jsonl` | 104 | 32 | 4/13 | 0 | 0 |
| `dd_extend_results.jsonl` | 47 | 19 | 19/47 | 5 | 0 |
| `dd_sweep_results.jsonl` | 572 | 148 | 37/143 | 63 | 1 |
| `dd_close_results.jsonl` | 95 | 34 | 34/95 | 22 | 4 |
| **Total** | 818 | 233 | 233/818 | 90 | 5 |

The 34 new cancellations are 3 from `flagged`, 13 from `capped_priority`, and 18 from `capped_single_q`. By class: `DD_single_q` 18, `DD_gamma_gauge` 2, `DD_multi_base` 10, `DD_refined_exp` 4. All 34 have a lower polynomial degree than predicted; the 4 trivial ones also have a lower derivative order. No new cancellation has a lower numeric scale order.

Excluding the five trivial cases, there are **228 / 813** cancellations overall, **30 / 91** in this closeout, and **198 / 722** among earlier confirmations.

| New cancellation | Predicted shape | Observed shape | Columns | Held-out terms | Note |
| --- | --- | --- | --- | --- | --- |
| `Fix(Fix(cantor_egf; J∘S_1/2); J∘S_1/3)` | `(4, 3, 1, 1)` | `(4, 2-base(6a), 0, 1)` | 60 | 196 | no compared dimension higher |
| `Fix(Fix(cantor_egf; J∘S_1/3); J∘S_1/2)` | `(4, 3, 1, 1)` | `(4, 2-base(6a), 0, 1)` | 60 | 196 | no compared dimension higher |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` | `(0, 2, 1, 3)` | `(4, 3, 0, ref_2/9_0123)` | 80 | 176 | mixed: another dimension higher |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3)` | `(0, 2, 1, 3)` | `(4, 2, 0, ref_2/9_0123)` | 60 | 196 | mixed: another dimension higher |
| `Fix(cantor_ogf; Jq_1/3)` | `(0, 2, 1, 3)` | `(4, 2, 0, ref_2/9_0123)` | 60 | 196 | mixed: another dimension higher |
| `Fix(Fix(cantor_egf; Jq_1/3); J)` | `(2, 2, 2, 3)` | `(6, 2, 1, ref_2/9_full5)` | 210 | 46 | mixed: another dimension higher |
| `J12(Jq_1/2(J2(takagi_ogf)))` | `(4, 2, 5, 2)` | `(5, 2, 4, 2)` | 195 | 61 | mixed: another dimension higher |
| `J12(Jq_1/3(J(takagi_ogf)))` | `(2, 2, 4, 2)` | `(3, 2-base(4), 3, 2)` | 140 | 116 | mixed: another dimension higher |
| `H(Jq_1/3(J(takagi_ogf)))` | `(3, 2, 5, 2)` | `(4, 2-base(4), 4, 2)` | 215 | 41 | mixed: another dimension higher |
| `Jq_1/2(Jq_1/3(J2(takagi_egf)))` | `(2, 3, 4, 2)` | `(2, 2-base(6b), 2, 2)` | 117 | 139 | no compared dimension higher |
| `Fix(cantor_ogf; Jq_1/2)` | `(0, 2, 1, 1)` | `(4, 2-base(6), 0, 2nd_ref(1/6))` | 210 | 46 | mixed: another dimension higher |
| `Fix(cantor_ogf; Jq_1/2∘S_1/2)` | `(0, 2, 1, 1)` | `(4, 2-base(6), 0, 2nd_ref(1/6))` | 210 | 46 | mixed: another dimension higher |
| `Fix(Fix(cantor_egf; J2); J∘S_1/2)` | `(6, 2, 2, 1)` | `(6, 2-base(4), 0, 1)` | 56 | 200 | no compared dimension higher |
| `Fix(Fix(cantor_egf; J∘S_1/2); J2)` | `(6, 2, 2, 1)` | `(6, 2-base(4), 0, 1)` | 56 | 200 | no compared dimension higher |
| `Fix(Fix(takagi_egf; J); J∘S_1/3)` | `(4, 2, 5, 2)` | `(8, 2-base(4), 2, 2)` | 225 | 31 | mixed: another dimension higher |
| `Fix(Fix(takagi_egf; J∘S_1/3); J)` | `(4, 2, 5, 2)` | `(8, 2-base(4), 2, 2)` | 225 | 31 | mixed: another dimension higher |
| `Fix(takagi_ogf; J∘S_2)` | `(2, 2, 4, 2)` | `(0, 2-base(4), 0, 2)` | 11 | 245 | trivial duplicate scales |
| `H(Jq_1/2(J(takagi_ogf)))` | `(3, 2, 5, 2)` | `(4, 2, 4, 2)` | 165 | 91 | mixed: another dimension higher |
| `H(S_2(J2(takagi_ogf)))` | `(5, 1, 5, 2)` | `(0, 2-base(4), 0, 2)` | 11 | 245 | trivial duplicate scales |
| `J(Jq_1/2(J(takagi_ogf)))` | `(4, 2, 5, 2)` | `(5, 2, 4, 2)` | 195 | 61 | mixed: another dimension higher |
| `J(S_2(J2(takagi_ogf)))` | `(6, 1, 5, 2)` | `(0, 2-base(4), 0, 2)` | 11 | 245 | trivial duplicate scales |
| `Jq_1/2(H(J(takagi_ogf)))` | `(3, 2, 5, 2)` | `(4, 2, 4, 2)` | 165 | 91 | mixed: another dimension higher |
| `Jq_1/2(Mx(J(takagi_ogf)))` | `(3, 2, 4, 2)` | `(4, 2, 3, 2)` | 132 | 124 | mixed: another dimension higher |
| `Jq_1/2(Jq_1/2(J(takagi_ogf)))` | `(2, 3, 5, 2)` | `(4, 3, 3, 2)` | 172 | 84 | mixed: another dimension higher |
| `Jq_1/2(S_2(J2(takagi_ogf)))` | `(4, 2, 5, 2)` | `(0, 2-base(4), 0, 2)` | 11 | 245 | trivial duplicate scales |
| `Jq_1/2(Mx(J2(takagi_ogf)))` | `(5, 2, 5, 2)` | `(6, 2, 4, 2)` | 225 | 31 | mixed: another dimension higher |
| `Fix(Fix(cantor_egf; J2); J2)` | `(8, 1, 3, 1)` | `(8, 1, 0, 1)` | 36 | 220 | no compared dimension higher |
| `Fix(Fix(takagi_egf; J); J)` | `(4, 1, 5, 2)` | `(8, 1, 2, 2)` | 117 | 139 | mixed: another dimension higher |
| `Fix(Fix(takagi_egf; J2); Mx)` | `(4, 1, 6, 2)` | `(8, 1, 3, 2)` | 156 | 100 | mixed: another dimension higher |
| `Fix(Fix(cantor_egf; J2); J∘S_1/3)` | `(6, 2, 2, 1)` | `(6, 2, 0, 1)` | 42 | 214 | no compared dimension higher |
| `Fix(Fix(cantor_egf; J∘S_1/3); J2)` | `(6, 2, 2, 1)` | `(6, 2, 0, 1)` | 42 | 214 | no compared dimension higher |
| `Fix(Fix(takagi_egf; J); J∘S_1/2)` | `(4, 2, 5, 2)` | `(8, 2, 2, 2)` | 171 | 85 | mixed: another dimension higher |
| `Fix(Fix(takagi_egf; J∘S_1/2); J)` | `(4, 2, 5, 2)` | `(8, 2, 2, 2)` | 171 | 85 | mixed: another dimension higher |
| `Fix(Fix(takagi_egf; J∘S_1/2); J∘S_1/2)` | `(4, 3, 5, 2)` | `(8, 3, 2, 2)` | 225 | 31 | mixed: another dimension higher |

## 8. The 125 still-capped cases

These are unresolved, not counterexamples. Every one of the 220 closeout records has `deep_mode=False` and $N=260$. The code marks a miss `still_capped` if at least one box exceeded the column limit. Every capped record's limits were recomputed from the predictor and agree with the stored values.

Normal-mode limits:

- $r \le \min(\max(\text{predicted }r+4,\ 7\text{ for OGF or }5\text{ for EGF}),\ 8)$;
- $d_x \le \min(\max(\text{predicted }d_x+4,\ 8\text{ for OGF or Takagi, otherwise }5),\ 10)$;
- single-base $s \le \min(\max(\text{predicted }s+2,\ 3),\ 4)$.

Only boxes with at most $260-20-4=236$ columns are searched, where
$$\text{columns}=(r+1)\cdot(\text{scales})\cdot(\text{left rates})\cdot(d_x+1)+(\text{right rates})\cdot(d_x+1).$$
Thus the maximum order and maximum polynomial degree were generally **not** searched together. The search checks the Pareto-maximal boxes that fit. Other exponential bases are not ruled out.

Finer families have lower limits: `ref_2/27_sparse` allows $r\le3$, $d_x\le4$; `ref_2/27_full10` allows $r\le2$, $d_x\le3$; `ref_1/8_8x10` allows $r\le2$, $d_x\le4$; `2nd_ref(...)` allows $r\le4$, $d_x\le4$. The optional deep mode allows $r$ up to 9 for OGFs, $d_x$ up to 12, single-base $s$ up to 5, nine-scale two-base sets, and larger base exponential sets. It was not run.

### Families searched for the capped cases

| Search branch | Capped cases |
| --- | --- |
| Refined, 2 bases: `ref_mb1(...)`, then `2nd_ref(...)` | 38 |
| Base exponential, 1 base | 35 |
| Base exponential, 2 bases | 34 |
| Takagi refined, one base: `ref_1/4_4x6`, `ref_1/4_5x7`, `ref_1/8_8x10` | 12 |
| Cantor refined, one base: `ref_2/9_*`, then `ref_2/27_*` | 5 |
| Base exponential, 3 bases | 1 |
| **Total** | 125 |

When a refined branch applies, the closeout search does not also try the base exponential family. A base-exponential branch likewise does not try the refined families.

### Exact recorded bounds

| Bounds at $N=260$ | cantor_egf | cantor_ogf | takagi_egf | takagi_ogf | Total |
| --- | --- | --- | --- | --- | --- |
| $r\le5,\ d_x\le5,\ s\le4$ | 1 | 0 | 0 | 0 | 1 |
| $r\le5,\ d_x\le6,\ s\le4$ | 3 | 0 | 0 | 0 | 3 |
| $r\le5,\ d_x\le8,\ s\le4$ | 0 | 0 | 9 | 0 | 9 |
| $r\le6,\ d_x\le5,\ s\le4$ | 7 | 0 | 0 | 0 | 7 |
| $r\le6,\ d_x\le6,\ s\le4$ | 5 | 0 | 0 | 0 | 5 |
| $r\le6,\ d_x\le8,\ s\le4$ | 0 | 0 | 8 | 0 | 8 |
| $r\le6,\ d_x\le9,\ s\le4$ | 0 | 0 | 7 | 0 | 7 |
| $r\le7,\ d_x\le8,\ s\le3$ | 0 | 1 | 0 | 0 | 1 |
| $r\le7,\ d_x\le8,\ s\le4$ | 0 | 4 | 0 | 15 | 19 |
| $r\le7,\ d_x\le9,\ s\le3$ | 0 | 0 | 0 | 1 | 1 |
| $r\le7,\ d_x\le9,\ s\le4$ | 0 | 0 | 0 | 1 | 1 |
| $r\le8,\ d_x\le6,\ s\le4$ | 2 | 0 | 0 | 0 | 2 |
| $r\le8,\ d_x\le7,\ s\le4$ | 2 | 0 | 0 | 0 | 2 |
| $r\le8,\ d_x\le8,\ s\le3$ | 0 | 2 | 0 | 1 | 3 |
| $r\le8,\ d_x\le8,\ s\le4$ | 0 | 9 | 0 | 0 | 9 |
| $r\le8,\ d_x\le9,\ s\le3$ | 0 | 2 | 0 | 6 | 8 |
| $r\le8,\ d_x\le9,\ s\le4$ | 0 | 0 | 5 | 8 | 13 |
| $r\le8,\ d_x\le10,\ s\le3$ | 0 | 0 | 3 | 8 | 11 |
| $r\le8,\ d_x\le10,\ s\le4$ | 0 | 0 | 6 | 9 | 15 |
| **Total** | 20 | 18 | 38 | 49 | 125 |

For multi-base cases, the recorded `s` limit does not change the explicit two- or three-base scale families.

### By class and seed

| pred_class | cantor_egf | cantor_ogf | takagi_egf | takagi_ogf | Total | Capped / class total |
| --- | --- | --- | --- | --- | --- | --- |
| `DD_single_q` | 1 | 8 | 7 | 30 | 46 | 46/479 |
| `DD_gamma_gauge` | 0 | 0 | 0 | 2 | 2 | 1/121 |
| `DD_multi_base` | 14 | 10 | 24 | 14 | 62 | 31/96 |
| `DD_refined_exp` | 5 | 0 | 7 | 3 | 15 | 1/2 |
| **Total** | 20 | 18 | 38 | 49 | 125 | 125/943 |
| Capped / all words with this seed | 20/237 | 18/202 | 38/255 | 49/249 | — | — |

| Capped by depth | Depth 2 | Depth 3 | Depth 4 | Depth 5 | Depth 6 | Total |
| --- | --- | --- | --- | --- | --- | --- |
| `DD_single_q` | 4 | 31 | 9 | 2 | 0 | 46 |
| `DD_gamma_gauge` | 0 | 2 | 0 | 0 | 0 | 2 |
| `DD_multi_base` | 4 | 20 | 20 | 15 | 3 | 62 |
| `DD_refined_exp` | 1 | 1 | 9 | 4 | 0 | 15 |
| **Total** | 9 | 54 | 38 | 21 | 3 | 125 |

### By operator

| Operator present | Capped | cantor_egf | cantor_ogf | takagi_egf | takagi_ogf | All words with operator | Capped fraction |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `J` | 104 | 16 | 17 | 29 | 42 | 626 | 52/313 |
| `Jq` | 83 | 20 | 11 | 26 | 26 | 329 | 83/329 |
| `Fix` | 80 | 20 | 6 | 38 | 16 | 178 | 40/89 |
| `S_a` | 59 | 9 | 8 | 19 | 23 | 396 | 59/396 |
| `H` | 11 | 0 | 2 | 0 | 9 | 171 | 11/171 |
| `Mx` | 5 | 0 | 0 | 4 | 1 | 141 | 5/141 |
| `J_frac` | 2 | 0 | 0 | 0 | 2 | 242 | 1/121 |
| `D` | 1 | 0 | 0 | 0 | 1 | 122 | 1/122 |

A word can contain several operators, so these rows overlap. The recorded operator signature `J` includes both $J$ and $J^2$.

| Exact operator signature | Capped |
| --- | --- |
| `Fix+J+Jq` | 19 |
| `Fix+J+S_a` | 17 |
| `Fix+J+Jq+S_a` | 16 |
| `J+Jq` | 15 |
| `Fix+Jq` | 10 |
| `J+Jq+S_a` | 9 |
| `Fix+Jq+S_a` | 8 |
| `J+S_a` | 5 |
| `Fix+J` | 4 |
| `H+J` | 4 |
| `H+J+Jq` | 3 |
| `J` | 3 |
| `Fix+H+J` | 2 |
| `Fix+Jq+Mx` | 2 |
| `H+J+S_a` | 2 |
| `D` | 1 |
| `Fix+J+Mx` | 1 |
| `Fix+J+Mx+S_a` | 1 |
| `J+J_frac` | 1 |
| `J+J_frac+Jq` | 1 |
| `J+Mx+S_a` | 1 |

### Patterns

- **By class:** `DD_multi_base` accounts for 62/125 and `DD_single_q` for 46/125. `DD_refined_exp` is small but has the highest unresolved proportion, 15/30. Only 2 `DD_gamma_gauge` cases remain: `J12(J2(J2(takagi_ogf)))` and `J12(Jq_1/3(J2(takagi_ogf)))`. By phase, 79 are from `capped_priority` and 46 from `capped_single_q`.
- **By seed:** 87/125 are Takagi (49 `takagi_ogf`, 38 `takagi_egf`) and 38/125 are Cantor.
- **By depth:** 62/125 have depth 4 or greater. All depth-1 words are confirmed. Of the 8 depth-6 words, 3 remain capped, all Takagi EGF nested fixed points.
- **By operator:** 80/125 contain `Fix`, 83/125 contain a Jackson integral, and 51/125 contain at least two fixed points. Only 17 contain neither `Fix` nor a Jackson integral: `J12(J2(J2(takagi_ogf)))`, `D(D(takagi_ogf))`, `J2(J2(takagi_ogf))`, `H(J2(J(takagi_ogf)))`, `H(J2(J2(takagi_ogf)))`, `H(J2(J2(cantor_ogf)))`, `H(S_1/3(J2(takagi_ogf)))`, `J(H(J2(takagi_ogf)))`, `J(J2(J2(takagi_ogf)))`, `J(J2(J2(cantor_ogf)))`, `J(S_1/2(J2(takagi_ogf)))`, `J(S_1/3(J2(takagi_ogf)))`, `S_1/2(H(J2(takagi_ogf)))`, `S_1/2(J2(J(takagi_ogf)))`, `S_1/2(J2(J2(takagi_ogf)))`, `S_1/2(Mx(J2(takagi_ogf)))`, `S_1/2(J2(J2(cantor_ogf)))`. Only 1 capped word contains `D` and 5 contain `Mx`.
- 38/38 capped `takagi_egf` cases and 20/20 capped `cantor_egf` cases contain `Fix`.

## 9. What changed between v3 and the final version

**The evidence points to a correction of the modular verification check, rather than to gauge order, two-base shapes, $r_{\max}$, or exponential refinement.** No copy of the v3 source was found, so a full source diff is not possible.

The v3 run is recorded in `/home/box/.cursor/projects/workspace/terminals/15926.txt`, titled "Phase 1 (v3 pure mod-p CRT + grouped exact verification)". It ran from 15:56:32 to 16:06:44 ET and was killed. It logged **11 results, all `still_capped`**, including the seven words in question. Four words had no logged v3 result: `Fix(cantor_egf; Jq_1/3∘S_1/3^2)`, `Fix(Fix(cantor_egf; Mx); Jq_1/3)`, `Fix(Fix(cantor_egf; J∘S_1/3); J∘S_1/2)`, and `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)`.

Immediately after v3 stopped, a diagnostic (`/home/box/.cursor/projects/workspace/terminals/15927.txt`) tested `Fix(cantor_ogf; J∘S_1/3)` at $r=5$, $d_x=3$ and reconstructed a relation from one prime. For each cumulative set of 1 through 8 primes, it printed `ok_chk=False ok_exact=True`. Its modular precheck used `p_chk = 1000000591`, which is composite:
$$1000000591 = 29\cdot37\cdot931967.$$
`_mod_p` computes inverses as $d^{m-2} \bmod m$, which is valid for a prime modulus but not generally for a composite one. A valid exact relation can therefore fail the modular precheck and be discarded before exact verification.

The current `dd_close.py` was last modified at 16:07:57 ET, while that diagnostic was still running. It uses `p_chk = 1000000787  # verified prime`, and 1000000787 is prime.

A separate check applied the current modular conversion to the seven saved equations under both moduli, over all 260 coefficients:

| Word | Bounds logged by v3 | Final observed shape | Nonzero residuals mod 1000000591 | Nonzero residuals mod 1000000787 |
| --- | --- | --- | --- | --- |
| `J(Mx(J12(takagi_ogf)))` | `r=7,dx=8,s=3,N=260` | `(5, 1, 5, 2)` | 260 | 0 |
| `J(Mx(J13(takagi_ogf)))` | `r=7,dx=8,s=3,N=260` | `(5, 1, 5, 2)` | 259 | 0 |
| `J12(Mx(J12(takagi_ogf)))` | `r=7,dx=8,s=3,N=260` | `(5, 1, 5, 2)` | 260 | 0 |
| `Fix(cantor_ogf; J∘S_2)` | `r=7,dx=8,s=4,N=260` | `(6, 2-base(4), 2, 1)` | 260 | 0 |
| `Fix(cantor_ogf; J∘S_1/2)` | `r=7,dx=8,s=4,N=260` | `(6, 2-base(4), 2, 1)` | 260 | 0 |
| `Fix(cantor_ogf; J∘S_2/3)` | `r=7,dx=8,s=4,N=260` | `(6, 2-base(4), 2, 1)` | 260 | 0 |
| `Fix(takagi_ogf; Mx∘S_1/3)` | `r=7,dx=8,s=4,N=260` | `(2, 2-base(4), 4, 2)` | 259 | 0 |

This explains all seven without changing the search space:

- **$r_{\max}$ and degree:** v3 logged $r\le7$, $d_x\le8$ for all seven. Every final equation among them is within those limits (orders 2, 5, or 6; degrees 2, 4, or 5).
- **Gauge order:** final preprocessing applies Gamma unweighting first and the Borel transform second. The three Takagi Gamma-gauge words use order 5, below v3's limit of 7. `J(Mx(J12(takagi_ogf)))` and `J(Mx(J13(takagi_ogf)))` record Gamma unweighting followed by Borel; `J12(Mx(J12(takagi_ogf)))` records Borel only, because its two half-integrals give an integer total offset. Both `dd_sweep.py` and the current `dd_close.py` use this preprocessing order. The available evidence does not show a gauge-order change between v3 and the final run.
- **Two-base shapes:** the other four of the seven use `2-base(4)`, a family that already existed in `dd_sweep.py`. The closeout extractor adds dilations that the earlier sweep extractor did not always add, which can explain changes **from the sweep to the closeout**; the available logs do not show that v3 lacked those dilations.
- **Refinement:** all seven use the base exponential tags `1` or `2`. The new refined exponential families solved other words, but not these seven.

Earlier attempts were stopped because fixed-point evaluation was too slow; the fast one-pass fixed-point solver was introduced before v3. The first interrupted run also printed `confirmed=743`, whereas v3 and later runs start from the consistent count 723/943.

The 123 entries in `dd_close_p2.log` and 82 entries in `dd_close_p3.log` agree with the final result records.

## 10. Remaining work

1. Deduplicate scales in `2-base(4)`, require distinct scale values, and rerun the five trivial cases in §6.
2. Resolve the 125 still-capped cases if desired, using larger or different candidate families.
3. Save and independently recheck equations for the remaining new confirmations outside the 25 selected words.

## Appendix: all 125 still-capped words

| Word | pred_class | Depth | Predicted shape | Max $r$ | Max $d_x$ | Max $s$ |
| --- | --- | --- | --- | --- | --- | --- |
| `Fix(cantor_egf; J+Jq_1/2)` | `DD_single_q` | 4 | `(2, 2, 1, 1)` | 6 | 5 | 4 |
| `Fix(cantor_ogf; J2)` | `DD_single_q` | 2 | `(4, 1, 1, 1)` | 8 | 8 | 3 |
| `Fix(cantor_ogf; H∘J)` | `DD_single_q` | 3 | `(3, 1, 1, 1)` | 7 | 8 | 3 |
| `Fix(cantor_ogf; J2∘S_1/2)` | `DD_single_q` | 3 | `(2, 2, 1, 1)` | 7 | 8 | 4 |
| `Fix(cantor_ogf; J2∘S_1/3)` | `DD_single_q` | 3 | `(2, 2, 1, 1)` | 7 | 8 | 4 |
| `H(J2(J2(cantor_ogf)))` | `DD_single_q` | 3 | `(9, 1, 5, 1)` | 8 | 9 | 3 |
| `J(J2(J2(cantor_ogf)))` | `DD_single_q` | 3 | `(10, 1, 5, 1)` | 8 | 9 | 3 |
| `S_1/2(J2(J2(cantor_ogf)))` | `DD_single_q` | 3 | `(8, 1, 4, 1)` | 8 | 8 | 3 |
| `Fix(cantor_ogf; J+Jq_1/2)` | `DD_single_q` | 4 | `(2, 2, 1, 1)` | 7 | 8 | 4 |
| `Fix(takagi_egf; J2∘S_1/3)` | `DD_single_q` | 3 | `(2, 2, 3, 2)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; J); J2)` | `DD_single_q` | 4 | `(6, 1, 6, 2)` | 8 | 10 | 3 |
| `Fix(Fix(takagi_egf; J2); J2)` | `DD_single_q` | 4 | `(8, 1, 7, 2)` | 8 | 10 | 3 |
| `Fix(Fix(takagi_egf; Mx); J2)` | `DD_single_q` | 4 | `(4, 1, 6, 2)` | 8 | 10 | 3 |
| `Fix(takagi_egf; J+Jq_1/2)` | `DD_single_q` | 4 | `(2, 2, 3, 2)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; J2); J∘S_1/2)` | `DD_single_q` | 5 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/2); J2)` | `DD_single_q` | 5 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `D(D(takagi_ogf))` | `DD_single_q` | 2 | `(4, 1, 9, 2)` | 8 | 10 | 3 |
| `Fix(takagi_ogf; J2)` | `DD_single_q` | 2 | `(4, 1, 5, 2)` | 8 | 9 | 3 |
| `J2(J2(takagi_ogf))` | `DD_single_q` | 2 | `(8, 1, 6, 2)` | 8 | 10 | 3 |
| `Fix(takagi_ogf; H∘J)` | `DD_single_q` | 3 | `(3, 1, 5, 2)` | 7 | 9 | 3 |
| `Fix(takagi_ogf; J2∘S_1/2)` | `DD_single_q` | 3 | `(2, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J2∘S_1/3)` | `DD_single_q` | 3 | `(2, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J∘S_1/2)` | `DD_single_q` | 3 | `(2, 2, 4, 2)` | 7 | 8 | 4 |
| `H(J2(J(takagi_ogf)))` | `DD_single_q` | 3 | `(7, 1, 6, 2)` | 8 | 10 | 3 |
| `H(J2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(9, 1, 7, 2)` | 8 | 10 | 3 |
| `H(Jq_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(5, 2, 6, 2)` | 8 | 10 | 4 |
| `H(S_1/3(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(5, 1, 5, 2)` | 8 | 9 | 3 |
| `J(H(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(7, 1, 6, 2)` | 8 | 10 | 3 |
| `J(J2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(10, 1, 7, 2)` | 8 | 10 | 3 |
| `J(Jq_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `J(S_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(6, 1, 5, 2)` | 8 | 9 | 3 |
| `J(S_1/3(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(6, 1, 5, 2)` | 8 | 9 | 3 |
| `Jq_1/2(H(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(5, 2, 6, 2)` | 8 | 10 | 4 |
| `Jq_1/2(J2(J(takagi_ogf)))` | `DD_single_q` | 3 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `Jq_1/2(J2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(8, 2, 7, 2)` | 8 | 10 | 4 |
| `Jq_1/2(Jq_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(4, 3, 6, 2)` | 8 | 10 | 4 |
| `Jq_1/2(S_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Jq_1/2(S_1/3(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `S_1/2(H(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(5, 1, 5, 2)` | 8 | 9 | 3 |
| `S_1/2(J2(J(takagi_ogf)))` | `DD_single_q` | 3 | `(6, 1, 5, 2)` | 8 | 9 | 3 |
| `S_1/2(J2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(8, 1, 6, 2)` | 8 | 10 | 3 |
| `S_1/2(Jq_1/2(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `S_1/2(Mx(J2(takagi_ogf)))` | `DD_single_q` | 3 | `(5, 1, 4, 2)` | 8 | 8 | 3 |
| `Fix(takagi_ogf; J+Jq_1/2)` | `DD_single_q` | 4 | `(2, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J+J∘S_1/2)` | `DD_single_q` | 4 | `(2, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J+J∘S_1/3)` | `DD_single_q` | 4 | `(2, 2, 3, 2)` | 7 | 8 | 4 |
| `J12(J2(J2(takagi_ogf)))` | `DD_gamma_gauge` | 3 | `(8, 1, 6, 2)` | 8 | 10 | 3 |
| `J12(Jq_1/3(J2(takagi_ogf)))` | `DD_gamma_gauge` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Fix(Fix(cantor_egf; J); Jq_1/2)` | `DD_multi_base` | 4 | `(2, 2, 1, 1)` | 6 | 5 | 4 |
| `Fix(Fix(cantor_egf; J2); Jq_1/2)` | `DD_multi_base` | 4 | `(4, 2, 2, 1)` | 8 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); J)` | `DD_multi_base` | 4 | `(2, 2, 2, 1)` | 6 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); J2)` | `DD_multi_base` | 4 | `(4, 2, 3, 1)` | 8 | 7 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); Jq_1/2)` | `DD_multi_base` | 4 | `(0, 3, 2, 1)` | 5 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); Jq_1/3)` | `DD_multi_base` | 4 | `(0, 3, 2, 3)` | 5 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/2)` | `DD_multi_base` | 4 | `(0, 3, 2, 3)` | 5 | 6 | 4 |
| `Fix(cantor_egf; Jq_1/2∘S_1/2^2)` | `DD_multi_base` | 4 | `(0, 2, 1, 1)` | 5 | 5 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); J∘S_1/2)` | `DD_multi_base` | 5 | `(2, 3, 2, 1)` | 6 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/2); J∘S_1/3)` | `DD_multi_base` | 5 | `(2, 3, 2, 1)` | 6 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/3); J∘S_1/2)` | `DD_multi_base` | 5 | `(2, 3, 2, 3)` | 6 | 6 | 4 |
| `Fix(Fix(cantor_egf; J∘S_1/2); Jq_1/2)` | `DD_multi_base` | 5 | `(2, 3, 1, 1)` | 6 | 5 | 4 |
| `Fix(Fix(cantor_egf; J∘S_1/2); Jq_1/3)` | `DD_multi_base` | 5 | `(2, 3, 1, 3)` | 6 | 5 | 4 |
| `Fix(Fix(cantor_egf; J∘S_1/3); Jq_1/2)` | `DD_multi_base` | 5 | `(2, 3, 1, 1)` | 6 | 5 | 4 |
| `J(Jq_1/2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(6, 2, 3, 1)` | 8 | 8 | 4 |
| `Jq_1/2(J2(J(cantor_ogf)))` | `DD_multi_base` | 3 | `(6, 2, 3, 1)` | 8 | 8 | 4 |
| `Jq_1/2(J2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(8, 2, 4, 1)` | 8 | 8 | 4 |
| `Jq_1/2(Jq_1/2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 3, 2, 1)` | 8 | 8 | 4 |
| `Jq_1/2(Jq_1/3(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 3, 2, 1)` | 8 | 8 | 4 |
| `Jq_1/2(S_1/2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 2, 1)` | 8 | 8 | 4 |
| `Jq_1/2(S_1/3(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 2, 1)` | 8 | 8 | 4 |
| `Jq_1/2(S_2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 2, 1)` | 8 | 8 | 4 |
| `S_1/2(Jq_1/2(J2(cantor_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 2, 1)` | 8 | 8 | 4 |
| `Fix(cantor_ogf; Jq_1/2∘S_1/2^2)` | `DD_multi_base` | 4 | `(0, 2, 1, 1)` | 7 | 8 | 4 |
| `Fix(takagi_egf; Jq_1/3)` | `DD_multi_base` | 2 | `(0, 2, 3, 2)` | 5 | 8 | 4 |
| `Fix(takagi_egf; Jq_1/3∘S_1/3)` | `DD_multi_base` | 3 | `(0, 2, 3, 2)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; J); Jq_1/3)` | `DD_multi_base` | 4 | `(2, 2, 5, 2)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; J2); Jq_1/3)` | `DD_multi_base` | 4 | `(4, 2, 6, 2)` | 8 | 10 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); Jq_1/3)` | `DD_multi_base` | 4 | `(0, 3, 4, 4)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); J)` | `DD_multi_base` | 4 | `(2, 2, 4, 2)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); J2)` | `DD_multi_base` | 4 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); Jq_1/2)` | `DD_multi_base` | 4 | `(0, 3, 4, 4)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); Jq_1/3)` | `DD_multi_base` | 4 | `(0, 3, 4, 2)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); Mx)` | `DD_multi_base` | 4 | `(0, 2, 4, 2)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; Mx); Jq_1/3)` | `DD_multi_base` | 4 | `(0, 2, 4, 2)` | 5 | 8 | 4 |
| `Fix(takagi_egf; Jq_1/3∘S_1/3^2)` | `DD_multi_base` | 4 | `(0, 2, 3, 2)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; J2); J∘S_1/3)` | `DD_multi_base` | 5 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); J∘S_1/3)` | `DD_multi_base` | 5 | `(2, 3, 4, 4)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); J∘S_1/2)` | `DD_multi_base` | 5 | `(2, 3, 4, 2)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/3); J∘S_1/3)` | `DD_multi_base` | 5 | `(2, 3, 4, 2)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/3)` | `DD_multi_base` | 5 | `(2, 3, 5, 2)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/3); J2)` | `DD_multi_base` | 5 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/3); Jq_1/2)` | `DD_multi_base` | 5 | `(2, 3, 5, 4)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/3); Jq_1/3)` | `DD_multi_base` | 5 | `(2, 3, 5, 2)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; Mx); J∘S_1/3)` | `DD_multi_base` | 5 | `(2, 2, 5, 2)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/2); J∘S_1/3)` | `DD_multi_base` | 6 | `(4, 3, 5, 2)` | 8 | 9 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/3); J∘S_1/2)` | `DD_multi_base` | 6 | `(4, 3, 5, 2)` | 8 | 9 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/3); J∘S_1/3)` | `DD_multi_base` | 6 | `(4, 3, 5, 2)` | 8 | 9 | 4 |
| `Fix(takagi_ogf; Jq_1/3)` | `DD_multi_base` | 2 | `(0, 2, 3, 2)` | 7 | 8 | 4 |
| `J2(Jq_1/3(takagi_ogf))` | `DD_multi_base` | 2 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Jq_1/3(J2(takagi_ogf))` | `DD_multi_base` | 2 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Fix(takagi_ogf; Jq_1/3∘S_1/3)` | `DD_multi_base` | 3 | `(0, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J∘S_1/3)` | `DD_multi_base` | 3 | `(2, 2, 4, 2)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; J∘S_2/3)` | `DD_multi_base` | 3 | `(2, 2, 4, 2)` | 7 | 8 | 4 |
| `H(Jq_1/3(J2(takagi_ogf)))` | `DD_multi_base` | 3 | `(5, 2, 6, 2)` | 8 | 10 | 4 |
| `J(Jq_1/3(J(takagi_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `J(Jq_1/3(J2(takagi_ogf)))` | `DD_multi_base` | 3 | `(6, 2, 6, 2)` | 8 | 10 | 4 |
| `Jq_1/2(Jq_1/3(J(takagi_ogf)))` | `DD_multi_base` | 3 | `(2, 3, 5, 2)` | 7 | 9 | 4 |
| `Jq_1/2(Jq_1/3(J2(takagi_ogf)))` | `DD_multi_base` | 3 | `(4, 3, 6, 2)` | 8 | 10 | 4 |
| `S_1/2(Jq_1/3(J(takagi_ogf)))` | `DD_multi_base` | 3 | `(2, 2, 4, 2)` | 7 | 8 | 4 |
| `S_1/2(Jq_1/3(J2(takagi_ogf)))` | `DD_multi_base` | 3 | `(4, 2, 5, 2)` | 8 | 9 | 4 |
| `Fix(takagi_ogf; Jq_1/3∘S_1/3^2)` | `DD_multi_base` | 4 | `(0, 2, 3, 2)` | 7 | 8 | 4 |
| `Fix(Fix(cantor_egf; J); Jq_1/3)` | `DD_refined_exp` | 4 | `(2, 2, 1, 3)` | 6 | 5 | 4 |
| `Fix(Fix(cantor_egf; J2); Jq_1/3)` | `DD_refined_exp` | 4 | `(4, 2, 2, 3)` | 8 | 6 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/3); J2)` | `DD_refined_exp` | 4 | `(4, 2, 3, 3)` | 8 | 7 | 4 |
| `Fix(Fix(cantor_egf; Jq_1/3); J∘S_1/3)` | `DD_refined_exp` | 5 | `(2, 3, 2, 3)` | 6 | 6 | 4 |
| `Fix(Fix(cantor_egf; J∘S_1/3); Jq_1/3)` | `DD_refined_exp` | 5 | `(2, 3, 1, 3)` | 6 | 5 | 4 |
| `Fix(Fix(takagi_egf; J); Jq_1/2)` | `DD_refined_exp` | 4 | `(2, 2, 5, 4)` | 6 | 9 | 4 |
| `Fix(Fix(takagi_egf; J2); Jq_1/2)` | `DD_refined_exp` | 4 | `(4, 2, 6, 4)` | 8 | 10 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); J)` | `DD_refined_exp` | 4 | `(2, 2, 4, 4)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); J2)` | `DD_refined_exp` | 4 | `(4, 2, 5, 4)` | 8 | 9 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); Jq_1/2)` | `DD_refined_exp` | 4 | `(0, 3, 4, 8)` | 5 | 8 | 4 |
| `Fix(Fix(takagi_egf; Jq_1/2); J∘S_1/2)` | `DD_refined_exp` | 5 | `(2, 3, 4, 4)` | 6 | 8 | 4 |
| `Fix(Fix(takagi_egf; J∘S_1/2); Jq_1/2)` | `DD_refined_exp` | 5 | `(2, 3, 5, 4)` | 6 | 9 | 4 |
| `Fix(takagi_ogf; Jq_1/2)` | `DD_refined_exp` | 2 | `(0, 2, 3, 4)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; Jq_1/2∘S_1/2)` | `DD_refined_exp` | 3 | `(0, 2, 3, 4)` | 7 | 8 | 4 |
| `Fix(takagi_ogf; Jq_1/2∘S_1/2^2)` | `DD_refined_exp` | 4 | `(0, 2, 3, 4)` | 7 | 8 | 4 |
