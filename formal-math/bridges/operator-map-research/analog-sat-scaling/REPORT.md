# Scaling of the shared-exact SAT flow (Euler, certified signs)

**Status: exploratory, numerical, size-limited.** No Lean, no builds, no commits or pushes.
Values are exact fractions, integer counts and bit-lengths. The only rounded quantities are wall-clock seconds
(recorded to 1/100 s) and the fit coefficients, which come from least squares on logarithms and are shown as
nearby fractions.

## Setup

- **Solver.** `shared.py` from the shared-representation follow-up, copied unchanged as `shared.py`; `shared_instr.py`
  is the same code with three additions: the sign pattern is recorded at every step, the node cap is raised from
  400,000 to 3,000,000, and the precision ladder is extended from 2048 to 8192 bits. Neither cap was reached.
  The state is the Ercsey-Ravasz & Toroczkai flow stored as a shared operation graph; signs are certified by
  outward-rounded dyadic intervals, and precision doubles whenever a needed sign is not certified. A solution is
  accepted only when every clause has a literal with a certified satisfying sign, and the assignment is checked
  against the clauses.
- **Instances.** The stage 9 fixed instance set (uniform random 3-SAT, m = round(17n/4), satisfiable only).
  For each n the first 10 stored instances were used (first 8 for h = 1/2). All 80 were re-checked satisfiable by
  the stage 9 DPLL (pycosat is not installed). Seeds are listed in `instances_used.json`.
- **Runs.** Euler with h = 1/4: 80 runs, n = 8, 12, 16, 20, 24, 28, 32, 40. Euler with h = 1/2: 40 runs,
  n = 8, 16, 24, 32, 40. Step limit 400, wall cap 150 s per run, 5 or 6 runs in parallel, each under `timeout 220`.
- **Float comparison.** The same fixed-step Euler rule from the same rational initial state, run in float64,
  step limit 400.

## Per-n results

### Euler h = 1/4, 10 instances per n, step limit 400, wall cap 150 s

Each cell: median [Q1, Q3] (max). Step, precision and node statistics are over solved runs only; the last precision column is over all runs.

| n | solved | steps to certified solution | peak certification precision (bits) | live graph nodes | wall time (s) | float Euler steps, same rule | peak precision, all runs |
|---|---|---|---|---|---|---|---|
| 8 | 10/10 | 13 [8, 57/2] (91) | 32 [32, 56] (256) | 20323/2 [6191, 22502] (71744) | 9/50 [7/100, 41/50] (317/25) | 13 [8, 57/2] (91) | 32 [32, 56] (256) |
| 12 | 10/10 | 61/2 [55/4, 79/2] (76) | 48 [32, 64] (128) | 36163 [32687/2, 93641/2] (90735) | 7/5 [31/100, 251/100] (1263/100) | 61/2 [55/4, 79/2] (76) | 48 [32, 64] (128) |
| 16 | 9/10 | 39 [28, 45] (70) | 64 [32, 64] (128) | 62207 [44601, 71435] (111045) | 17/5 [37/25, 122/25] (72/5) | 39 [28, 45] (70) | 64 [32, 112] (256) |
| 20 | 9/10 | 27 [24, 31] (78) | 32 [32, 64] (128) | 53342 [47423, 61452] (155387) | 47/25 [69/50, 53/20] (1209/50) | 27 [24, 31] (78) | 48 [32, 64] (256) |
| 24 | 10/10 | 71/2 [24, 171/4] (93) | 64 [40, 64] (256) | 84963 [114667/2, 409031/4] (223300) | 449/100 [48/25, 673/100] (1333/25) | 71/2 [24, 171/4] (93) | 64 [40, 64] (256) |
| 28 | 8/10 | 65/2 [49/2, 203/4] (90) | 48 [32, 80] (256) | 90584 [136591/2, 566901/4] (250889) | 457/100 [109/50, 1513/100] (1444/25) | 65/2 [49/2, 203/4] (90) | 64 [32, 224] (256) |
| 32 | 8/10 | 36 [59/2, 117/2] (87) | 64 [56, 112] (256) | 231089/2 [93819, 748967/4] (277991) | 172/25 [104/25, 1223/50] (1518/25) | 36 [59/2, 117/2] (87) | 64 [64, 256] (256) |
| 40 | 7/10 | 49 [71/2, 125/2] (77) | 64 [64, 128] (128) | 196881 [142127, 248840] (308777) | 917/50 [171/20, 3617/100] (5661/100) | 49 [71/2, 125/2] (77) | 128 [64, 224] (256) |

#### Fits, h = 1/4

| cost | points | power fit: exponent b in c·n^b | R² (power) | exponential fit: base per variable | R² (exponential) |
|---|---|---|---|---|---|
| median steps (solved) | 8 | 55/93 | 508/785 | 451/439 | 165/307 |
| max steps (solved) | 8 | 4/469 | 1/523 | 1001/1000 | 2/333 |
| median peak precision bits (solved) | 8 | 316/911 | 295/792 | 426/419 | 297/875 |
| max peak precision bits (solved) | 8 | 15/763 | 1/1000 | 576/575 | 1/399 |
| median live nodes (solved) | 8 | 1136/707 | 356/383 | 857/794 | 140/167 |
| median wall seconds (solved) | 8 | 1984/821 | 101/114 | 156/139 | 655/812 |
| median nodes per step (solved) | 8 | 165/163 | 1 | 833/793 | 101/107 |

Per-run fits (each solved run is one point):

| cost | runs | power exponent | R² (power) | base per variable | R² (exponential) |
|---|---|---|---|---|---|
| steps | 71 | 23/40 | 125/717 | 37/36 | 117/781 |
| peak precision bits | 71 | 229/685 | 53/747 | 730/717 | 77/992 |
| live nodes | 71 | 1293/814 | 457/743 | 1053/974 | 142/253 |
| wall seconds | 71 | 1303/554 | 268/639 | 1086/967 | 169/437 |

Linear fit, peak precision bits vs n (per solved run): slope 1353/1000 bits per variable, R² 44/893.
Linear fit, log2(peak precision) vs steps (per solved run): slope 35/963 per step, R² 106/119.
Linear fit, peak precision bits vs steps (per solved run): slope 2029/895 bits per step, R² 130/161.

### Euler h = 1/2, first 8 instances per n, step limit 400, wall cap 150 s

Each cell: median [Q1, Q3] (max). Step, precision and node statistics are over solved runs only; the last precision column is over all runs.

| n | solved | steps to certified solution | peak certification precision (bits) | live graph nodes | wall time (s) | float Euler steps, same rule | peak precision, all runs |
|---|---|---|---|---|---|---|---|
| 8 | 7/8 | 7 [9/2, 29/2] (24) | 32 [32, 48] (64) | 5433 [3485, 11380] (18953) | 1/20 [3/100, 6/25] (31/50) | 7 [9/2, 29/2] (24) | 32 [32, 64] (128) |
| 16 | 5/8 | 21 [12, 21] (24) | 64 [32, 64] (64) | 33149 [19121, 33443] (38045) | 51/50 [29/100, 26/25] (133/100) | 21 [12, 21] (24) | 64 [56, 128] (128) |
| 24 | 6/8 | 13 [12, 17] (20) | 32 [32, 32] (64) | 30942 [28550, 80957/2] (47905) | 53/100 [23/50, 87/100] (7/5) | 13 [12, 17] (20) | 32 [32, 64] (128) |
| 32 | 5/8 | 19 [14, 20] (27) | 64 [32, 64] (64) | 60736 [44467, 64218] (86624) | 89/50 [41/50, 203/100] (189/50) | 19 [14, 20] (27) | 64 [56, 128] (128) |
| 40 | 4/8 | 39/2 [71/4, 43/2] (26) | 64 [56, 64] (64) | 155861/2 [70729, 344869/4] (104329) | 237/100 [48/25, 299/100] (22/5) | 39/2 [71/4, 43/2] (26) | 64 [64, 128] (128) |

#### Fits, h = 1/2

| cost | points | power fit: exponent b in c·n^b | R² (power) | exponential fit: base per variable | R² (exponential) |
|---|---|---|---|---|---|
| median steps (solved) | 5 | 288/521 | 487/827 | 831/811 | 372/821 |
| max steps (solved) | 5 | 1/21 | 53/773 | 865/862 | 94/651 |
| median peak precision bits (solved) | 5 | 62/177 | 219/637 | 815/801 | 1/3 |
| max peak precision bits (solved) | 5 | 0 | n/a | 1 | n/a |
| median live nodes (solved) | 5 | 1537/978 | 321/349 | 1077/1000 | 275/339 |
| median wall seconds (solved) | 5 | 949/428 | 589/705 | 1059/955 | 623/866 |
| median nodes per step (solved) | 5 | 645/634 | 1 | 1031/981 | 507/536 |

Per-run fits (each solved run is one point):

| cost | runs | power exponent | R² (power) | base per variable | R² (exponential) |
|---|---|---|---|---|---|
| steps | 27 | 229/484 | 4/17 | 133/130 | 28/141 |
| peak precision bits | 27 | 95/726 | 43/866 | 523/519 | 49/790 |
| live nodes | 27 | 1232/827 | 403/538 | 583/541 | 341/498 |
| wall seconds | 27 | 1681/842 | 401/668 | 535/484 | 96/175 |

Linear fit, peak precision bits vs n (per solved run): slope 28/79 bits per variable, R² 49/790.
Linear fit, log2(peak precision) vs steps (per solved run): slope 59/961 per step, R² 280/409.
Linear fit, peak precision bits vs steps (per solved run): slope 446/227 bits per step, R² 280/409.

Wall times were measured with 5 to 7 processes sharing 8 cores, so they are comparable only roughly.

## Fits

Power model: cost = c·n^b. Exponential model: cost = c·a^n. R² is computed on the log of the cost.
Fits of steps, precision and nodes use solved runs only, which leaves out the hardest runs, more of them at larger n.

Reading the fits:

- **Certification precision does not grow with n in these runs.** At h = 1/4 the median peak precision stays between
  32 and 64 bits from n = 8 to n = 40, and the largest peak anywhere, solved or not, is 256 bits. Peak precision is
  essentially a function of the step count: 32 bits for every solved run of at most 25 steps, 128 bits for 51 to 78
  steps, 256 bits for 87 to 93 steps. The precision went from 32 to 64 bits at step 28 [25, 117/4], from 64 to 128 at
  step 101/2 [49, 52], and from 128 to 256 at step 82 [82, 84]. As a linear fit, peak bits vs n has slope about
  1353/1000 bits per variable with R² about 44/893, so n explains almost none of it. No run failed for lack of
  precision, and no sign was left uncertified at the end of any step (maximum unknown signs: 0).
- **Steps to solution grow slowly among solved runs.** Median steps at h = 1/4 go from 13 at n = 8 to 49 at n = 40.
  The power fit gives exponent about 55/93 with R² about 508/785, the exponential fit R² about 165/307. Neither is a
  good fit, and the range n = 8 to 40 cannot separate polynomial from exponential growth. The solved-only figures
  also understate the hard cases, because the unsolved runs are excluded.
- **Graph size grows roughly as n times steps.** The median number of new live nodes per step, divided by n, is
  between about 97 and 100 at every n (for example 638303/6528 at n = 8 and 107987/1080 at n = 40). So live nodes are
  about 100·n·steps. Median live nodes fit a power of about n^(1136/707) with R² about 356/383, against R² about
  140/167 for the exponential fit. The graph therefore grows polynomially in n for a fixed step count, and its size is
  set by how many steps are taken.
- **h = 1/2** shows the same pattern with fewer solved runs: precision medians 32 to 64 bits, nodes per step again
  about linear in n.

## Failure modes

All 22 unsolved runs (9 at h = 1/4, 13 at h = 1/2) stopped at the 150 s wall cap, after 112 to 187 steps at h = 1/4
and 132 to 320 steps at h = 1/2. None stopped at the step limit, the node cap or the precision cap.

| h | n | seed | steps at wall cap | analog time h·steps | peak precision (bits) | live nodes | tail cycle period seen by cap |
|---|---|---|---|---|---|---|---|
| 1/4 | 16 | 16004 | 187 | 187/4 | 256 | 296841 | 2 |
| 1/4 | 20 | 20000 | 156 | 39 | 256 | 309047 | none |
| 1/4 | 28 | 28002 | 134 | 67/2 | 256 | 374858 | none |
| 1/4 | 28 | 28011 | 132 | 33 | 256 | 368603 | none |
| 1/4 | 32 | 32010 | 124 | 31 | 256 | 399169 | none |
| 1/4 | 32 | 32011 | 125 | 125/4 | 256 | 399890 | none |
| 1/4 | 40 | 40000 | 112 | 28 | 256 | 448265 | none |
| 1/4 | 40 | 40012 | 112 | 28 | 256 | 446249 | none |
| 1/4 | 40 | 40014 | 113 | 113/4 | 256 | 451479 | none |
| 1/2 | 8 | 8003 | 320 | 160 | 128 | 252425 | 4 |
| 1/2 | 16 | 16004 | 221 | 221/2 | 128 | 350833 | 2 |
| 1/2 | 16 | 16005 | 221 | 221/2 | 128 | 350391 | 2 |
| 1/2 | 16 | 16010 | 227 | 227/2 | 128 | 360361 | 2 |
| 1/2 | 24 | 24001 | 186 | 93 | 64 | 446779 | 6 |
| 1/2 | 24 | 24006 | 178 | 89 | 128 | 425779 | 4 |
| 1/2 | 32 | 32007 | 152 | 76 | 128 | 485861 | 4 |
| 1/2 | 32 | 32010 | 150 | 75 | 128 | 482915 | 2 |
| 1/2 | 32 | 32011 | 151 | 151/2 | 128 | 483116 | 4 |
| 1/2 | 40 | 40000 | 132 | 66 | 128 | 528365 | 4 |
| 1/2 | 40 | 40004 | 132 | 66 | 128 | 529547 | 2 |
| 1/2 | 40 | 40005 | 133 | 133/2 | 128 | 528779 | 2 |
| 1/2 | 40 | 40006 | 140 | 70 | 64 | 559425 | 4 |

**Sign-pattern cycling, not precision, is what stops these runs.** The float64 replay of the same rule and initial
state was run for 20,000 steps on every unsolved run. None solved, and every one ended in a repeating sign pattern:

- h = 1/4: period 2 for seeds 20000, 16004, 32010, 32011, 28011, 40014; period 4 for seeds 40000, 28002, 40012.
- h = 1/2: period 2 for seeds 16004, 40004, 40005, 16005, 32010, 16010; period 4 for seeds 40000, 8003, 40006, 32007,
  24006, 32011; period 6 for seed 24001.

Where the shared run stored its patterns, they match the float replay exactly at every step up to the wall cap
(17 unsolved runs checked). The cycling is a property of the fixed-step Euler rule, seen in both the exact and the
float versions. It is a statement about observed sign patterns, not a proof that the underlying states are periodic.
In most of these runs the trajectory came within 1 unsatisfied clause at some step before settling into the cycle.

**Step size changes which instances cycle, but not monotonically.** Float replay of the 9 instances unsolved at h = 1/4:

| n | seed | h = 1/2 | h = 1/4 (shared) | h = 1/8 | h = 1/16 | h = 1/32 |
|---|---|---|---|---|---|---|
| 16 | 16004 | cycles | unsolved (time cap) | solved, step 185 | solved, step 448 | solved, step 893 |
| 20 | 20000 | cycles | unsolved (time cap) | solved, step 222 | solved, step 436 | solved, step 865 |
| 28 | 28002 | cycles | unsolved (time cap) | cycles | solved, step 824 | cycles |
| 28 | 28011 | cycles | unsolved (time cap) | cycles | cycles | solved, step 1777 |
| 32 | 32010 | cycles | unsolved (time cap) | solved, step 123 | solved, step 244 | solved, step 485 |
| 32 | 32011 | cycles | unsolved (time cap) | solved, step 169 | solved, step 345 | solved, step 745 |
| 40 | 40000 | cycles | unsolved (time cap) | solved, step 230 | cycles | solved, step 2150 |
| 40 | 40012 | cycles | unsolved (time cap) | cycles | solved, step 761 | cycles |
| 40 | 40014 | cycles | unsolved (time cap) | cycles | solved, step 725 | solved, step 1589 |

The h = 1/2 column for these seeds is float replay except where a shared run exists; all cycle. Of the 13 instances
unsolved at h = 1/2, 9 were solved by the shared run at h = 1/4, and float replay at h = 1/8 solves all 13
(steps 100 to 243). Smaller steps help on many instances, but a step size that solves one instance can cycle on
another, and the step counts needed grow as h shrinks (for example 1777 and 2150 steps at h = 1/32).
These smaller-step checks are float64, not certified shared runs.

**Solved counts fall as n grows.** At h = 1/4: 10/10, 10/10, 9/10, 9/10, 10/10, 8/10, 8/10, 7/10 for
n = 8, 12, 16, 20, 24, 28, 32, 40. At h = 1/2: 7/8, 5/8, 6/8, 5/8, 4/8 for n = 8, 16, 24, 32, 40.

**Float agreement.** On every solved run, the float64 Euler run with the same rule and start solved at exactly the
same step (71 of 71 at h = 1/4, 27 of 27 at h = 1/2). Every unsolved shared run also failed to solve in float within
400 steps.

## Bottom line

For the shared-exact Euler version of the SAT flow, over n = 8 to 40, the certification precision did not bring the
cost back. It stayed at 32 to 256 bits, tracked the number of steps rather than n, and never caused a failure.
Storing the exact state as a shared graph keeps the per-step storage near 100·n nodes, which is polynomial.

The cost that grows is elsewhere. First, some runs never solve because the fixed-step rule falls into a repeating
sign pattern; this happened on 9 of 80 runs at h = 1/4 and 13 of 40 at h = 1/2, more often at larger n. Smaller steps
rescue many of these but not all, and they need more steps. Second, the runs that do not cycle still need a number of
steps that grows slowly with n, and the graph grows with steps. Among solved runs, steps grow slowly, but with only
n up to 40 and the hardest runs excluded, the data cannot tell polynomial growth from exponential growth.

So in this size range the exact fractional representation is not where the difficulty shows up. The difficulty shows
up as the discrete fixed-step rule cycling, and as the number of steps. This is a size-limited numerical observation,
not a proof, and the fixed-step rule is an approximation of the continuous flow, not the flow itself.

## Files

- `results_h14.jsonl` (80 runs), `results_h12.jsonl` (40 runs): one record per run, with traces.
- `instances_used.json`: instances and seeds.
- `floatdiag_h14.json`, `floatdiag_h12.json`, `floatdiag_stuck_otherh.json`, `floatdiag_stuck_smallh.json`,
  `floatdiag_h12stuck_smallerh.json`: float64 replays.
- `tables.md`, `fits.json`: tables and fits.
- Code: `shared.py`, `shared_instr.py`, `worker.py`, `launch.py`, `floatdiag.py`, `analyze.py`, `tables.py`.
