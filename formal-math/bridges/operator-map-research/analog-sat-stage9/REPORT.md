# Stage 9: where does the cost go in an analog (continuous-time) SAT flow?

**Status: exploratory, numerical, size-limited.** No Lean proofs, no builds, nothing committed or pushed.
All numbers below come from simulation on this machine. "Solved" means the sign pattern of the spin
variables satisfies every clause, which is checked exactly against the clause list.

## Setup

- **Instances.** Uniform random 3-SAT, m = round(17n/4) distinct clauses (ratio 17/4 = 4.25 when 4 divides n,
  otherwise the nearest fraction, e.g. 13/3 for n = 6 and 106/25 for n = 50). Seeds are 1000n + s for
  s = 0, 1, 2, ... in order. Only satisfiable instances are kept, checked by the DPLL baseline below.
  n = 6, 8, ..., 60, with 20 satisfiable instances per n (560 in total).
- **Flow.** The Ercsey-Ravasz & Toroczkai continuous-time dynamical system (arXiv:1208.0526, eqs. (1), (2), (8)):
  K_m(s) = 2^-k prod_i (1 - c_mi s_i), K_mi = K_m / (1 - c_mi s_i),
  ds_i/dt = sum_m 2 a_m c_mi K_mi K_m,  da_m/dt = a_m K_m.
  Here s_i is in [-1, 1] and a_m(0) = 1. Initial s is uniform in (-1, 1), from a seeded generator.
- **Floating-point integration.** Adaptive Dormand-Prince RK45 (scipy), rtol 1e-6, atol 1e-9. The authors used
  adaptive Cash-Karp RK5, which is the same family. Limits were t <= 5000 and 3e6 steps. The largest overshoot of
  |s_i| beyond 1 was 1.9e-5.
- **Measured per run:** analog time t to solution; max_m a_m over the trajectory and its log2 (bits of dynamic
  range, since a_m starts at 1 and never decreases); RK45 accepted steps and right-hand-side evaluations.
- **Exact-fraction version.** Fixed-step explicit Euler or Heun with `fractions.Fraction`, rational h in {1/2, 1},
  and s_i clamped to [-1, 1] after each step. The exponential growth of a_m is replaced by the rational factor
  (1 + h K_m) per Euler step. Initial s_i are rationals with denominator 1000. The first 5 satisfiable instances
  per n were used, for n = 6, 8, 10, 12. The bit cap was 15,000 bits, with a 60-step cap. The exact run uses its own
  initial s, so its trajectories differ from the floating-point ones.
- **Baseline.** A plain DPLL with unit propagation, fixed variable order and True tried first. It counts decisions
  and conflicts. It is not a CDCL solver, so it has no clause learning.

## 1. Floating-point flow and DPLL baseline, per n (20 instances each)

Each cell shows the median [Q1, Q3], with the maximum in parentheses where given.

| n | m | solved | analog time t: median [Q1, Q3] (min–max) | log2 max a_m: median [Q1, Q3] (max) | RK45 accepted steps: median [Q1, Q3] (max) | DPLL decisions: median [Q1, Q3] (max) | DPLL conflicts: median [Q1, Q3] |
|---|---|---|---|---|---|---|---|
| 6 | 26 | 20/20 | 3.6 [2.1, 4.7] (0.0–14.4) | 1.24 [0.88, 1.45] (3.43) | 14 [10, 20] (50) | 5 [3, 7] (13) | 2 [1, 3] |
| 8 | 34 | 20/20 | 3.6 [2.8, 5.8] (0.0–12.9) | 1.24 [0.98, 2.08] (3.60) | 16 [11, 22] (49) | 4 [3, 8] (15) | 1 [0, 3] |
| 10 | 42 | 20/20 | 6.8 [2.4, 8.5] (0.2–17.2) | 1.98 [0.97, 2.63] (4.29) | 23 [9, 28] (81) | 8 [5, 10] (23) | 2 [1, 4] |
| 12 | 51 | 20/20 | 5.1 [3.3, 7.8] (2.4–21.2) | 1.59 [1.31, 2.07] (5.42) | 20 [15, 28] (160) | 9 [6, 12] (20) | 3 [1, 4] |
| 14 | 60 | 20/20 | 8.7 [5.3, 11.4] (2.3–32.6) | 2.74 [1.65, 3.48] (5.92) | 32 [23, 48] (287) | 8 [7, 13] (21) | 2 [1, 5] |
| 16 | 68 | 20/20 | 7.2 [4.9, 9.9] (2.6–23.2) | 2.23 [1.67, 2.69] (5.71) | 26 [19, 38] (156) | 11 [8, 24] (38) | 2 [1, 10] |
| 18 | 76 | 20/20 | 9.1 [7.3, 16.4] (2.9–42.0) | 2.62 [2.13, 4.35] (6.73) | 34 [28, 75] (463) | 14 [7, 16] (36) | 4 [1, 6] |
| 20 | 85 | 20/20 | 7.2 [5.3, 8.7] (2.6–25.3) | 2.31 [1.69, 2.69] (5.44) | 30 [21, 34] (190) | 12 [6, 23] (68) | 2 [1, 8] |
| 22 | 94 | 20/20 | 8.7 [6.6, 21.2] (1.9–35.2) | 2.73 [2.13, 5.04] (6.36) | 34 [27, 149] (384) | 16 [10, 32] (118) | 6 [3, 12] |
| 24 | 102 | 20/20 | 7.7 [4.6, 11.0] (2.7–99.0) | 2.40 [1.74, 3.16] (9.95) | 31 [20, 49] (5149) | 22 [11, 49] (179) | 8 [2, 20] |
| 26 | 110 | 20/20 | 8.3 [6.4, 10.5] (2.8–56.9) | 2.35 [2.06, 3.61] (7.38) | 34 [24, 45] (957) | 16 [7, 28] (86) | 5 [1, 10] |
| 28 | 119 | 20/20 | 9.5 [6.2, 24.9] (1.7–67.7) | 2.81 [2.08, 5.18] (7.08) | 41 [24, 170] (864) | 21 [16, 59] (131) | 8 [4, 27] |
| 30 | 128 | 20/20 | 12.4 [9.9, 18.2] (5.9–54.1) | 3.45 [3.03, 4.80] (6.78) | 53 [40, 97] (737) | 34 [22, 55] (139) | 14 [7, 22] |
| 32 | 136 | 20/20 | 10.5 [8.1, 21.5] (4.8–67.2) | 2.96 [2.74, 4.96] (7.92) | 41 [32, 137] (1742) | 65 [43, 95] (274) | 30 [19, 44] |
| 34 | 144 | 20/20 | 8.9 [8.0, 20.4] (4.8–113.4) | 3.12 [2.41, 5.06] (9.00) | 36 [31, 150] (4423) | 29 [24, 59] (222) | 11 [8, 27] |
| 36 | 153 | 20/20 | 12.0 [7.8, 32.8] (5.6–173.2) | 3.55 [2.61, 5.96] (11.88) | 55 [29, 309] (25802) | 62 [25, 107] (267) | 29 [8, 50] |
| 38 | 162 | 20/20 | 12.0 [8.3, 32.4] (2.7–118.1) | 3.98 [2.83, 6.29] (9.43) | 56 [33, 296] (5251) | 50 [24, 101] (463) | 22 [6, 48] |
| 40 | 170 | 20/20 | 12.4 [7.9, 28.3] (5.8–137.3) | 3.54 [2.64, 5.28] (10.75) | 59 [32, 239] (12073) | 90 [31, 206] (1011) | 41 [11, 99] |
| 42 | 178 | 20/20 | 12.0 [10.2, 31.2] (6.7–113.6) | 3.82 [3.13, 5.47] (10.19) | 57 [42, 271] (7210) | 156 [52, 263] (543) | 74 [22, 128] |
| 44 | 187 | 20/20 | 20.6 [14.3, 60.0] (5.7–138.8) | 5.14 [3.80, 7.68] (10.70) | 126 [66, 1268] (9318) | 138 [41, 307] (1183) | 63 [14, 150] |
| 46 | 196 | 20/20 | 11.4 [10.0, 45.5] (5.5–122.8) | 3.61 [3.16, 6.91] (10.16) | 50 [45, 603] (6667) | 135 [58, 264] (851) | 60 [22, 126] |
| 48 | 204 | 20/20 | 27.0 [9.4, 76.2] (7.5–285.1) | 5.80 [2.96, 7.96] (14.17) | 302 [39, 1352] (179884) | 137 [66, 257] (1396) | 64 [27, 124] |
| 50 | 212 | 20/20 | 18.8 [11.0, 97.8] (6.9–271.2) | 5.36 [3.54, 8.26] (15.30) | 122 [47, 2877] (427925) | 206 [73, 320] (1547) | 99 [32, 154] |
| 52 | 221 | 20/20 | 12.2 [9.8, 42.9] (5.4–209.5) | 3.57 [2.95, 6.16] (12.99) | 54 [40, 403] (64045) | 287 [84, 655] (2387) | 136 [36, 322] |
| 54 | 230 | 20/20 | 12.6 [9.3, 101.9] (4.9–180.8) | 3.94 [2.69, 8.50] (11.85) | 57 [40, 4086] (25619) | 307 [97, 629] (1100) | 148 [42, 310] |
| 56 | 238 | 20/20 | 21.4 [11.4, 70.1] (7.1–134.3) | 5.07 [3.37, 7.41] (9.77) | 135 [50, 1326] (6315) | 792 [179, 1089] (2503) | 390 [84, 539] |
| 58 | 246 | 20/20 | 36.4 [10.2, 51.7] (5.3–181.4) | 5.73 [2.97, 6.49] (11.26) | 323 [42, 674] (26934) | 686 [288, 1213] (3844) | 337 [140, 602] |
| 60 | 255 | 20/20 | 17.2 [11.4, 59.3] (5.4–169.7) | 4.38 [3.43, 7.31] (12.16) | 104 [50, 1074] (30389) | 796 [395, 961] (2128) | 392 [193, 475] |

Two instances (one at n = 6, one at n = 8) were already satisfied by the sign pattern of the initial s, so t = 0.

## 2. Exact-fraction integration (small n, 5 instances each)

| n | method | h | solved / 5 | steps used (per instance) | max bit-length reached (per instance) | outcome (per instance) |
|---|---|---|---|---|---|---|
| 6 | euler | 1 | 3/5 | 5, 2, 2, 5, 5 | 50387, 304, 313, 56307, 56307 | solved, solved, solved, bit_cap, bit_cap |
| 6 | euler | 1/2 | 2/5 | 5, 4, 3, 5, 5 | 57589, 9893, 1807, 57624, 57624 | bit_cap, solved, solved, bit_cap, bit_cap |
| 6 | heun | 1 | 2/5 | 3, 2, 2, 3, 3 | 285428, 9695, 10008, 319018, 319018 | bit_cap, solved, solved, bit_cap, bit_cap |
| 8 | euler | 1 | 2/5 | 5, 5, 5, 5, 3 | 55321, 55126, 55284, 54926, 1748 | bit_cap, bit_cap, bit_cap, solved, solved |
| 8 | euler | 1/2 | 1/5 | 5, 5, 5, 5, 5 | 56638, 56443, 56601, 56243, 57024 | bit_cap, bit_cap, bit_cap, bit_cap, solved |
| 8 | heun | 1 | 1/5 | 3, 3, 3, 3, 2 | 313442, 312358, 313228, 311220, 9904 | bit_cap, bit_cap, bit_cap, bit_cap, solved |
| 10 | euler | 1 | 1/5 | 5, 5, 5, 5, 1 | 55874, 54429, 55224, 56202, 55 | bit_cap, bit_cap, bit_cap, bit_cap, solved |
| 10 | euler | 1/2 | 1/5 | 5, 5, 5, 5, 2 | 57191, 55746, 56541, 57519, 316 | bit_cap, bit_cap, bit_cap, bit_cap, solved |
| 10 | heun | 1 | 1/5 | 3, 3, 3, 3, 1 | 316571, 308440, 312897, 318424, 310 | bit_cap, bit_cap, bit_cap, bit_cap, solved |
| 12 | euler | 1 | 1/5 | 5, 5, 5, 4, 5 | 56283, 54734, 56286, 9918, 56009 | bit_cap, bit_cap, bit_cap, solved, bit_cap |
| 12 | euler | 1/2 | 0/5 | 5, 5, 5, 5, 5 | 57600, 56030, 57603, 57308, 57326 | bit_cap, bit_cap, bit_cap, bit_cap, bit_cap |
| 12 | heun | 1 | 0/5 | 3, 3, 3, 3, 3 | 318967, 310136, 318895, 317225, 317340 | bit_cap, bit_cap, bit_cap, bit_cap, bit_cap |

**Bit growth per step is essentially constant and independent of n.** For Euler, the bit-length after step k divided
by the bit-length after step k-1 is 5.6 to 5.7 from step 2 on, for every n and both h. A typical Euler trace is
10, 55, 310, 1760, 9900, 56000 bits. For Heun the ratio is about 31.8 per step (about 5.65^2, since Heun evaluates
the right-hand side twice per step): 10, 310, 10000, 315000 bits. So the bit-length grows as roughly
**bits(k) ~ 10 * (5.65)^k for Euler**, which is exponential in the number of steps,
number of bits of the step count. This is expression swell: each step substitutes rational functions of degree > 1
into the previous state, and the reduced denominators multiply.

**Where it became impractical.** Euler hits the cap at step 5 (about 55,000 bits) and Heun at step 3 (about 315,000
bits). One earlier pilot run with a 100,000-bit cap let Euler reach step 6 (about 320,000 bits), which took about
20 s per run, and one Heun run at about 330,000 bits took about 20 s. By step 7 the Euler bit-length would be about
1.8 million, and a pilot run at h = 1/2 that reached 1.84 million bits at step 7 took 536 s. Instances that were not
solved within 5 Euler steps (3 Heun steps) are exactly the ones whose floating-point trajectories take longer.
Solved counts for Euler with h = 1 were 3/5, 2/5, 1/5, 1/5 at n = 6, 8, 10, 12. With h = 1/2 they were 2/5, 1/5, 1/5, 0/5.
The solved cases are the easy ones that finish in 1 to 5 steps, with 55 to 57,000 bits.

Because the exact runs stop at the bit cap, **no bit-length-versus-n scaling can be fitted**. What the data show is
that the practical limit is a step count of about 5, set by swell per step, not by n. Since the median analog time
grows with n, the number of fixed steps needed grows too, so the share of instances solvable before the cap falls
with n (3/5 down to 1/5 for Euler h = 1). With only 5 instances per n, that trend is suggestive, not established.

## 3. Fits versus n

Fits are least squares on the per-n medians (or 90th percentiles) of 20 instances. "Power" means y = c n^b, fitted
as log y against log n. "Exp" means y = c 2^(k n), fitted as log y against n. R^2 is computed on the log scale.
For log2(max a_m), which is already a logarithm, the comparison is linear in n (which means max a_m grows
exponentially) against logarithmic in n (which means max a_m grows polynomially).

| quantity | range | power fit | R^2 | exponential fit | R^2 |
|---|---|---|---|---|---|
| analog time t, median | 6..60 | n^0.74 | 0.767 | 2^(0.041 n) | 0.764 |
| analog time t, median | 20..60 | n^1.00 | 0.621 | 2^(0.039 n) | 0.633 |
| analog time t, median | 30..60 | n^1.12 | 0.405 | 2^(0.037 n) | 0.414 |
| analog time t, p90 | 6..60 | n^1.29 | 0.841 | 2^(0.074 n) | 0.884 |
| analog time t, p90 | 20..60 | n^1.92 | 0.824 | 2^(0.073 n) | 0.789 |
| RK45 steps, median | 6..60 | n^0.99 | 0.674 | 2^(0.057 n) | 0.727 |
| RK45 steps, median | 20..60 | n^1.54 | 0.552 | 2^(0.061 n) | 0.569 |
| RK45 steps, p90 | 6..60 | n^2.77 | 0.802 | 2^(0.160 n) | 0.860 |
| RK45 steps, p90 | 20..60 | n^4.29 | 0.778 | 2^(0.164 n) | 0.754 |
| DPLL decisions, median | 6..60 | n^2.26 | 0.841 | 2^(0.135 n) | 0.965 |
| DPLL decisions, median | 20..60 | n^3.77 | 0.914 | 2^(0.149 n) | 0.953 |
| DPLL decisions, median | 30..60 | n^4.58 | 0.890 | 2^(0.154 n) | 0.917 |
| DPLL conflicts, median | 6..60 | n^2.58 | 0.842 | 2^(0.154 n) | 0.962 |
| DPLL conflicts, median | 20..60 | n^4.30 | 0.933 | 2^(0.168 n) | 0.950 |

| log2(max a_m) | range | linear fit (max a_m exponential) | R^2 | log fit (max a_m polynomial) | R^2 |
|---|---|---|---|---|---|
| median | 6..60 | 1.05 + 0.069 n, i.e. max a_m ~ 2^(0.069 n) | 0.794 | -2.47 + 1.74 ln n | 0.749 |
| median | 20..60 | 0.93 + 0.072 n | 0.661 | -5.97 + 2.68 ln n | 0.668 |
| median | 30..60 | 1.35 + 0.063 n | 0.415 | -6.43 + 2.81 ln n | 0.429 |
| p90 | 6..60 | 2.25 + 0.135 n, i.e. max a_m ~ 2^(0.135 n) | 0.821 | -4.64 + 3.40 ln n | 0.781 |
| p90 | 20..60 | 2.16 + 0.136 n | 0.702 | -11.19 + 5.17 ln n | 0.728 |
| hardest of 20 | 6..60 | 3.08 + 0.172 n, i.e. max a_m ~ 2^(0.172 n) | 0.789 | -6.03 + 4.44 ln n | 0.780 |

**How to read the fits.**
- Over n = 6..60 the power and exponential fits are close in quality for every flow quantity. The median curves are
  noisy and non-monotone: for example, the median t is 27 at n = 48, 12 at n = 52 and 36 at n = 58. The R^2 values
  drop to 0.4 when only n >= 30 is used. **This range cannot tell polynomial growth from exponential growth** for
  analog time, step count or dynamic range.
- What is clear is relative speed. The median analog time grows slowly, from about 3.6 at n = 6 to about 17 at
  n = 60. Median DPLL decisions grow from 5 to about 800 over the same range, and the exponential fit describes them
  better (R^2 0.965 against 0.841 over the full range).
- The hard tail grows faster than the median. The largest step count rises from 50 (n = 6) to 427,925 (n = 50),
  and the p90 step count fits n^2.8 to n^4.3 or 2^(0.16 n) about equally well.
- log2(max a_m) rises roughly linearly, by about 0.07 bits per variable at the median and about 0.13 to 0.17 at
  p90 and max. That is slow exponential growth of a_m, about 2^(n/14) to 2^(n/6). But a logarithmic fit is almost
  as good, so the data are consistent with exponential growth of the dynamic range without proving it.

## 4. Relation to the literature

Ercsey-Ravasz & Toroczkai (Nature Physics 2011; arXiv:1208.0526) report that the continuous time needed to solve a
fixed fraction of hard random 3-SAT instances scales as a power law, t ~ N^beta with beta about 1.6. They also say
this "does not mean that the algorithm itself is a polynomial-cost algorithm, as the energy function V can have
exponentially large fluctuations". They further report that the number of discretization steps of the adaptive
Runge-Kutta integrator grows exponentially for hard formulae, because the integrator must take many tiny steps in
the high-curvature, transiently chaotic stretches.

Our measurements are **consistent with that picture, but too small to confirm the exponents**:
- Analog time grows slowly. The median fit is n^0.7 to n^1.1 and the p90 fit is n^1.3 to n^2.0, which is in the
  neighbourhood of their beta of about 1.6. But an exponential fit is statistically indistinguishable here.
- The dynamic range log2(max a_m) grows, faster in the hard tail. It is compatible with exponential growth of a_m,
  but a polynomial fit is nearly as good.
- The integrator step count has a heavy tail that grows much faster than the median, as they describe. The hardest
  runs needed 10^5 to 4*10^5 accepted steps while the median stayed near 30 to 300.

Nothing in our data contradicts their conclusion that the polynomial continuous time is paid for elsewhere.

## 5. Bottom line: where the cost went

The flow does solve every satisfiable instance we tried (560 of 560), and its analog time grows slowly with n.
The cost did not disappear, though. It moved into three places:

1. **Dynamic range.** The auxiliary variables a_m grow while clauses remain unsatisfied. The hardest instance
   reached max a_m = 2^15.3, about 40,000. An analog device would need that dynamic range, or the equivalent
   precision, and it grows with n, apparently exponentially though slowly.
2. **Discretization steps.** When the trajectory is simulated on a digital machine, hard instances force very many
   tiny adaptive steps: up to about 428,000 accepted steps at n = 50, against a median of about 100.
3. **Exact fractions.** Writing the state as exact fractions makes the cost show up as bit-length. Each Euler step
   multiplies the bit-length by about 5.65, and each Heun step by about 32. After about 5 Euler steps the numbers
   have about 56,000 bits, and the run is impractical well before most instances are solved. Exact fractions keep
   all the information, as expected, but the size of that information grows exponentially with the number of steps.

So in this experiment, replacing clock steps by a continuous flow made the *time* cheap, while the cost reappeared
as range, precision and bit-length. This is a size-limited numerical observation, not a proof.

## Files

- `instances.json`: the fixed instance set, with DPLL counts.
- `float_results.jsonl`: 560 floating-point runs.
- `exact_results.jsonl`: 60 exact-fraction runs (bit cap 15,000). `exact_results_cap100k.jsonl`: partial earlier pilot.
- `table_float.md`, `table_exact.md`, `fits.json`: tables and fit parameters.
- Code: `satcommon.py`, `ctds_float.py`, `ctds_exact.py`, `make_instances.py`, `run_float.py`, `run_exact.py`,
  `fits.py`, `fits2.py`, `table.py`, `exact_table.py`.
