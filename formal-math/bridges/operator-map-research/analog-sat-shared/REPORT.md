# Shared exact representation of the stage 9 SAT iterations

Exploratory computation. No Lean, no commit, no push. This is a modeling addition: the arithmetic is stored as a shared graph, and signs are determined with rigorous rational intervals.

## Method

The graph records the same Euler and Heun iterations as stage 9, with the same initial rational values and the same clamping to [-1, 1]. Repeated operations are shared. No computed state is replaced by a rounded value.

To read signs, each node is bounded by two dyadic rationals, rounded outward. If a sign cannot be determined, the precision is increased and the graph is reevaluated. Clamping is monotone, so applying it to both interval endpoints preserves valid bounds. A solution is accepted only when every clause has a literal whose sign is certified, and the resulting assignment is checked against the original clauses.

## Comparison

The previous 60 runs covered 20 instances (6, 8, 10 and 12 variables), each with Euler h = 1/2, Euler h = 1 and Heun h = 1.

| n | Previous runs solved | Shared runs solved | Runs |
|---|---|---|---|
| 6 | 7 | 14 | 15 |
| 8 | 4 | 10 | 15 |
| 10 | 3 | 14 | 15 |
| 12 | 1 | 11 | 15 |
| Total | 15 | 49 | 60 |

All 15 previously solved runs stopped at the same step. Of the 45 runs previously stopped by the bit cap, 34 now reached a verified solution.

The remaining 11 runs reached the 60-step limit. They never failed because the enclosure precision was insufficient. Across the 60 runs, the final enclosure precision was 32 bits (35 runs), 64 bits (22 runs) or 128 bits (3 runs).

During the last portion of those 11 runs, 10 repeated their sign patterns every 1 or 2 steps. One (8 variables, seed 8003, Euler h = 1/2) had a less regular pattern. This describes observed sign patterns, not a proof that the underlying numerical states are periodic.

Euler with h = 1/4 solved all 8 distinct instances underlying those 11 runs, within 22 to 91 steps.

## Verification

All 60 runs were compared against the original expanded-fraction code at early steps (up to 4 Euler or 2 Heun steps, or through completion if previously solved). Across 251 states, 11,887 individual values fell within their reported bounds, with no sign mismatches and no exceptions.

## Larger instances

Five instances each at 20, 40 and 60 variables, Euler h = 1, 60-step limit, 20-second nominal time cap:
- 20 variables: 3 solved, 2 stopped at the step limit.
- 40 variables: 1 solved, 4 stopped at the time cap.
- 60 variables: 1 solved, 4 stopped at the time cap.

## Interpretation

Writing out each numerator and denominator was a cost of the representation. The exact states can be stored compactly, and in these tests their signs can be determined without expanding them. The graph still grows linearly with the number of iterations for a fixed instance. This does not establish a polynomial-time solution for SAT, and these fixed-step iterations are not the continuous flow itself.

## Files

- shared.py: shared graph and certified intervals.
- run_all.py, results.jsonl: comparison runs.
- verify.py, verification.json: comparison with expanded fractions.
- diagnose.py, diagnosis.json: unresolved sign patterns.
- larger.py, extensions.json: larger instances and smaller steps.
