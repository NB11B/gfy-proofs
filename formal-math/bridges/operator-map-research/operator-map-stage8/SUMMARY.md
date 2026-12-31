# Stage 8 — Description lengths of operators and nested operators

Exploratory computation only; no Lean. **All reported sizes are search-limited minimal sizes, not proven minima.**

## Grammar and size

Size is the number of nodes in the syntax tree. Every leaf (1, x, y) and every operator occurrence counts 1; repeated subexpressions are counted each time. Unary targets use x; binary targets use x and y.

- **L0:** 1, x, y, and binary sub, mul, div.
- **L1:** L0 plus J(f)(x) = ∫₀ˣ f(t) dt, with y held fixed. This level also permits composition of functions, (f ∘ g)(x) = f(g(x)), costing one node. Function composition is needed to shift the integral for ln.
- **L2:** L1 plus Fix(g; Q), the solution of f = g + Q(J)f. Q is formed from J, scaling by a constant expression, and sums or differences of operators. J^k abbreviates k copies of J joined by k−1 operator compositions, so its size is 2k−1.
- **L3:** L2 plus direct application O[f] (one application node), composition of operators, integer powers, Riemann–Liouville J^(p/q), operator exponential e^(cJ), and operator resolvents (I−O)⁻¹. J^(p/q) costs 1+p+q (the node plus unary encodings of numerator and denominator); e^(cJ) costs 1 + size(c).

Each level includes the previous one, and the shortest verified witness from a lower level is retained. Equality is understood on a nonempty open subset of the target's natural domain; some witnesses have removable singularities.

## Search limits

- L0 unary: increasing-size enumeration through size 15.
- L0 binary: increasing-size enumeration through size 13.
- L1 unary: increasing-size enumeration through size 10.
- L1 binary: increasing-size enumeration through size 9.
- L1 skipped 62 unary integration or evaluation attempts through size 10 because each exceeded a 2-second limit. L1 binary had 29 such timeouts through size 9. These skipped candidates may hide other expressions.
- L2: structured enumeration of 294 core expressions (coefficients c ∈ {1, −1, 2, 1/2, −2}, J powers k ≤ 4, two-term polynomials, and a small seed set), screened by exact series coefficients, followed by combinations of recognized functions.
- L3: structured enumeration of 1235 core expressions (coefficients c ∈ {1, −1, 2, 1/2, −2}, J powers k ≤ 4, two-term polynomials, and a small seed set), screened by exact series coefficients, followed by combinations of recognized functions.
- Supplementary constructions, marked †, are explicitly constructed and verified upper bounds outside the main enumeration.
- Every reported witness was checked symbolically on the relevant domain and numerically with 40-digit arithmetic at several rational points in that domain. For artanh and arcosh, SymPy writes the intermediate integral with complex branch terms that cancel on the stated real domain.

At L0, the 19 non-rational catalog functions are unreachable by any finite expression: every finite expression built from {div, mul, sub}, 1, x and y is a rational function with rational coefficients.

## Results

| Function | L0 | L1 | L2 | L3 | Notes |
|---|---|---|---|---|---|
| add | 7: `(1−((1−x)−y))` | 7: `(1−((1−x)−y))` | 7: `(1−((1−x)−y))` | 7: `(1−((1−x)−y))` | No compression found. |
| arccos | unreachable | none found up to size 10 | none found in bounded structured search | 51 †: `((J((1/((J^(1/2)[1]/(J^(1/2)[1]∘1))∘(1−(x·x)))))∘1)−J((1/((J^(1/2)[1]/(J^(1/2)[1]∘1))∘(1−(x·x))))))` | arccos(x) = arcsin(1) − arcsin(x); endpoint integral converges. |
| arcosh | unreachable | none found up to size 10 | none found in bounded structured search | 38 †: `((J((1/(x−1)))∘(1−x))∘(((J^(1/2)[1]/(J^(1/2)[1]∘1))∘((x·x)−1))−((1−1)−x)))` | ln(x + √(x²−1)), for x ≥ 1. |
| arcsin | unreachable | none found up to size 10 | none found in bounded structured search | 24 †: `J((1/((J^(1/2)[1]/(J^(1/2)[1]∘1))∘(1−(x·x)))))` | Integrates the reciprocal of √(1−x²). |
| arctan | unreachable | 12 †: `J((1/((x·x)−((1−1)−1))))` | 12 †: `J((1/((x·x)−((1−1)−1))))` | 12 †: `J((1/((x·x)−((1−1)−1))))` | Supplementary L1 integral; above the L1 enumeration cap. |
| arsinh | unreachable | none found up to size 10 | none found in bounded structured search | 28 †: `J((1/((J^(1/2)[1]/(J^(1/2)[1]∘1))∘((x·x)−((1−1)−1)))))` | Integrates the reciprocal of √(1+x²). |
| artanh | unreachable | 8: `J((1/(1−(x·x))))` | 8: `J((1/(1−(x·x))))` | 8: `J((1/(1−(x·x))))` | Integral of 1/(1−x²), for x between −1 and 1. |
| avg | 13: `(x−((x−y)/(1−((1−1)−1))))` | 10 †: `(x−((J(x)∘1)·(x−y)))` | 10 †: `(x−((J(x)∘1)·(x−y)))` | 10 †: `(x−((J(x)∘1)·(x−y)))` | L1 binary enumeration capped at 9 retained the L0 size 13; size 10 is a supplementary L1 witness. |
| cos | unreachable | none found up to size 10 | 11: `Fix(1; (((1−1)−1)·J^2))` | 11: `Fix(1; (((1−1)−1)·J^2))` | Much of the size comes from constructing −1. |
| cosh | unreachable | none found up to size 10 | 5: `Fix(1; J^2)` | 5: `Fix(1; J^2)` | Resolvent of J² applied to 1. |
| div | 3: `(x/y)` | 3: `(x/y)` | 3: `(x/y)` | 3: `(x/y)` | Primitive at L0. |
| exp | unreachable | none found up to size 10 | 3: `Fix(1; J)` | 3: `Fix(1; J)` | Fix(1; J). |
| half | 9: `(x/(1−((1−1)−1)))` | 4: `(J(x)/x)` | 4: `(J(x)/x)` | 4: `(J(x)/x)` | J(x)/x agrees with x/2 for x ≠ 0 (removable singularity at 0). |
| hypot | unreachable | none found up to size 9 | none found in bounded structured search | 27 †: `((J^(1/2)[1]/(J^(1/2)[1]∘1))∘((x·x)−((1−1)−(y·y))))` | Square root composed with x²+y². |
| inv | 3: `(1/x)` | 3: `(1/x)` | 3: `(1/x)` | 3: `(1/x)` | L0; no compression found. |
| ln | unreachable | 10: `(J((1/(x−1)))∘(1−x))` | 10: `(J((1/(x−1)))∘(1−x))` | 10: `(J((1/(x−1)))∘(1−x))` | x > 0; shifted integral. |
| logx | unreachable | 23 †: `(((J((1/(x−1)))∘(1−x))∘y)/(J((1/(x−1)))∘(1−x)))` | 23 †: `(((J((1/(x−1)))∘(1−x))∘y)/(J((1/(x−1)))∘(1−x)))` | 23 †: `(((J((1/(x−1)))∘(1−x))∘y)/(J((1/(x−1)))∘(1−x)))` | Defined here as log_x(y) = ln(y)/ln(x). |
| minus | 5: `((1−1)−x)` | 5: `((1−1)−x)` | 5: `((1−1)−x)` | 5: `((1−1)−x)` | No compression found. |
| mul | 3: `(x·y)` | 2: `J(y)` | 2: `J(y)` | 2: `J(y)` | J integrates y, held constant, from 0 to x. |
| pow | unreachable | none found up to size 9 | 16: `(Fix(1; J)∘((J((1/(x−1)))∘(1−x))·y))` | 16: `(Fix(1; J)∘((J((1/(x−1)))∘(1−x))·y))` | exp(y ln(x)), x > 0. |
| sigma | unreachable | none found up to size 10 | 13 †: `(1/((1/Fix(1; J))−((1−1)−1)))` | 13 †: `(1/((1/Fix(1; J))−((1−1)−1)))` | Logistic function 1/(1+e^(−x)). |
| sin | unreachable | none found up to size 10 | 11: `Fix(x; (((1−1)−1)·J^2))` | 11: `Fix(x; (((1−1)−1)·J^2))` | Much of the size comes from constructing −1. |
| sinh | unreachable | none found up to size 10 | 5: `Fix(x; J^2)` | 5: `Fix(x; J^2)` | Resolvent of J² applied to x. |
| sqr | 3: `(x·x)` | 3: `(x·x)` | 3: `(x·x)` | 3: `(x·x)` | L0; no compression found. |
| sqrt | unreachable | none found up to size 10 | none found in bounded structured search | 15 †: `(J^(1/2)[1]/(J^(1/2)[1]∘1))` | Normalization cancels 1/Γ(3/2). |
| sub | 3: `(x−y)` | 3: `(x−y)` | 3: `(x−y)` | 3: `(x−y)` | Primitive at L0. |
| tan | unreachable | none found up to size 10 | 23: `(Fix(x; (((1−1)−1)·J^2))/Fix(1; (((1−1)−1)·J^2)))` | 23: `(Fix(x; (((1−1)−1)·J^2))/Fix(1; (((1−1)−1)·J^2)))` | sin/cos duplicates the circular constructions. |
| tanh | unreachable | none found up to size 10 | 11: `(Fix(x; J^2)/Fix(1; J^2))` | 11: `(Fix(x; J^2)/Fix(1; J^2))` | sinh/cosh. |

## Comparison with discrete coupled iterations

The Stage 6/6b coupled rules, including the Stage 5 exp/cos/sin/ln rules and the Stage 4 Heron rule used by those stages, were translated into the same {div, mul, sub} basis. The count includes one limit node, all initial values, every simultaneous update (including the counter update k′ = k + 1), and the readout. Zero is written as 1−1; addition is expanded as a − ((1−1)−b). Composed functions are fully expanded as trees, duplicating their input argument wherever it occurs. Heron's original iteration has no counter, so none was added. Each discrete construction agreed numerically with its target at the tested points.

| Function | Discrete tree size | Best L3 size | Discrete / L3 |
|---|---:|---:|---:|
| add | 7 | 7 | 1 |
| arccos | 559 | 51 | 559/51 |
| arcosh | 246 | 38 | 123/19 |
| arcsin | 279 | 24 | 93/8 |
| arctan | 68 | 12 | 17/3 |
| arsinh | 820 | 28 | 205/7 |
| artanh | 46 | 8 | 23/4 |
| avg | 13 | 10 | 13/10 |
| cos | 50 | 11 | 50/11 |
| cosh | 46 | 5 | 46/5 |
| div | 3 | 3 | 1 |
| exp | 26 | 3 | 26/3 |
| half | 9 | 4 | 9/4 |
| hypot | 28 | 27 | 28/27 |
| inv | 3 | 3 | 1 |
| ln | 84 | 10 | 42/5 |
| logx | 169 | 23 | 169/23 |
| minus | 5 | 5 | 1 |
| mul | 3 | 2 | 3/2 |
| pow | 111 | 16 | 111/16 |
| sigma | 38 | 13 | 38/13 |
| sin | 58 | 11 | 58/11 |
| sinh | 54 | 5 | 54/5 |
| sqr | 3 | 3 | 1 |
| sqrt | 18 | 15 | 6/5 |
| sub | 3 | 3 | 1 |
| tan | 109 | 23 | 109/23 |
| tanh | 101 | 11 | 101/11 |

For example, the exp rule starts at A₀ = 1−1, t₀ = 1, k₀ = 1 and updates A′ = A+t, t′ = t·(x/k), k′ = k+1. Its expanded size is 26, compared with 3 for Fix(1; J). Full discrete expressions are stored in `discrete_results.json`.

## Main observations

- Coverage grows with each level: **9 → 13 → 22 → 28** of 28 functions for L0 → L1 → L2 → L3.
- L0 → L1: 3 existing witnesses shrink (avg, half, mul); 4 previously missing functions are found (arctan, artanh, ln, logx).
- L1 → L2: 0 existing witnesses shrink (none); 9 previously missing functions are found (cos, cosh, exp, pow, sigma, sin, sinh, tan, tanh).
- L2 → L3: 0 existing witnesses shrink (none); 6 previously missing functions are found (arccos, arcosh, arcsin, arsinh, hypot, sqrt).
- The change is not a regular proportional shrinkage. Existing functions mostly keep their sizes; the main effect is that new families become expressible. The cumulative grammar guarantees that retained sizes never increase.
- L1 benefits half (9 → 4), avg (13 → 10) and mul (3 → 2), and introduces logarithms, artanh and arctan. L2 gives the largest gain in coverage: fixed points produce exp, trigonometric and hyperbolic functions, sigma, and powers. L3 introduces algebraic roots through normalized fractional integrals, reaching the remaining six functions.
- No winning L3 witness uses the operator exponential. Applying e^(cJ) to 1 gives a modified Bessel function, whereas the resolvent directly gives exp.
- Coefficients cost substantially: cos and sin have size 11, while cosh and sinh have size 5, because −1 must itself be built from 1 and subtraction.
- Summed over all 28 functions, the expanded discrete descriptions contain 2959 nodes and the best L3 descriptions contain 374, a ratio of 269/34. This comparison depends on the counting convention, especially the expansion of addition and the absence of sharing; Fix also packages an infinite solution into a single operator.
- For the 19 non-rational functions, the sums are 2910 discrete nodes and 334 L3 nodes.
