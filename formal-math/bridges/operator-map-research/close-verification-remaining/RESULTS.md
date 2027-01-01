# Completed exact recheck and retry of trivial cases

Local proposal, not pushed. Original files in `/workspace/research/emergence-engine/` were left unchanged.

## Saved equations

All 24 saved nontrivial equations pass exact verification through coefficients 0 through 259. The 25th selected record, `Fix(takagi_ogf; J∘S_2)`, had no saved equation because its earlier confirmation was trivial.

The new checker groups terms by exponential rate, clears denominators, and multiplies packed integer polynomials with GMP. It reconstructs series using the fast solver and verifies every fixed point against the plain operators: `g = f + A(g)`. Each included operator `A` is linear and strictly raises valuation, so the truncated fixed point is unique.

Controls: a previously passing Takagi equation passed again; changing one of its coefficients made it fail; the empty trivial record failed.

These are exact finite checks, not proofs for every coefficient.

| Word | Held-out terms | Result | Checker |
| --- | --- | --- | --- |
| `J(Mx(J12(takagi_ogf)))` | 94 | PASS | original verify_close.log |
| `J(Mx(J13(takagi_ogf)))` | 94 | PASS | original verify_close.log |
| `J12(Mx(J12(takagi_ogf)))` | 94 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J∘S_2)` | 88 | PASS | original verify_close.log |
| `Fix(takagi_ogf; Mx∘S_1/3)` | 121 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J∘S_1/2)` | 88 | PASS | original verify_close.log |
| `Fix(Fix(cantor_egf; Mx); Jq_1/3)` | 208 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J+J∘S_1/2)` | 88 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J∘S_1/3)` | 130 | PASS | original verify_close.log |
| `Fix(cantor_egf; Jq_1/3∘S_1/3^2)` | 224 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J∘S_2/3)` | 88 | PASS | original verify_close.log |
| `Fix(takagi_egf; Jq_1/2)` | 184 | PASS | original verify_close.log |
| `Fix(cantor_ogf; J+J∘S_1/3)` | 130 | PASS | original verify_close.log |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3)` | 196 | PASS | original verify_close.log |
| `Fix(takagi_egf; Jq_1/2∘S_1/2^2)` | 168 | PASS | original verify_close.log |
| `Jq_1/2(Jq_1/3(J(cantor_ogf)))` | 136 | PASS | original verify_close.log |
| `Fix(takagi_ogf; J∘S_2)` | 245 | FAIL | original verify_close.log |
| `J2(J2(cantor_ogf))` | 76 | PASS | original verify_close.log |
| `Fix(cantor_ogf; Jq_1/3∘S_1/3^2)` | 176 | PASS | GMP exact checker |
| `Fix(takagi_egf; J2∘S_1/2)` | 31 | PASS | original verify_close.log |
| `Fix(Fix(cantor_egf; Jq_1/3); Jq_1/3)` | 160 | PASS | GMP exact checker |
| `Fix(Fix(cantor_egf; J∘S_1/2); J∘S_1/3)` | 196 | PASS | GMP exact checker |
| `Fix(Fix(cantor_egf; Jq_1/3); J)` | 46 | PASS | GMP exact checker |
| `Fix(cantor_ogf; Jq_1/2)` | 46 | PASS | GMP exact checker |
| `Fix(Fix(cantor_egf; J∘S_1/3); J∘S_1/2)` | 196 | PASS | GMP exact checker |

SHA-256 of original `dd_close_equations.jsonl`: `d02d69303dcc0ff20180f4f3b21e227493c5184ab547ba5e748d15a3018fe305`.

## Retry of the five trivial cases

Rerunning the existing search with duplicate scales removed and requiring distinct scale values found a nontrivial equation for `Fix(takagi_egf; J∘S_2)`. The separate GMP checker verified all 260 coefficients, including 151 held-out terms. See `trivial_retry_equations.jsonl` and `trivial_retry_verification.jsonl`.

The other four remain unresolved within the normal search bounds:
- `Fix(takagi_ogf; J∘S_2)`
- `H(S_2(J2(takagi_ogf)))`
- `J(S_2(J2(takagi_ogf)))`
- `Jq_1/2(S_2(J2(takagi_ogf)))`

Updated effective totals: **814/943** with nontrivial exact equations, **129** open (125 previously capped and 4 of the previously trivial cases), and no counterexamples.

The original `dd_close.py` search still needs its duplicate-scale fix if it is reused. The retry applied that fix only at runtime.
