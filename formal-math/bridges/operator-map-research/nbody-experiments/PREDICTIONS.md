# Preregistration: six-body bridge experiments (follow-up to nbody-review/REVIEW.md §8)

Written before any computation for these experiments. Locked by SHA-256 in PREDICTIONS.sha256.
Prior knowledge disclosed: the review already recomputed the decoder table of Paper IV Fig. 1, the band shares 2^(-(n+1)), and the two worked flux examples of Paper I (power 4 for six spatial bodies, 9/8 for five spatial bodies). Those are not counted as new tests below; the predictions here concern quantities not computed before.

Sources: /workspace/research/refs-public/openai-nbody/ (Paper I = Sharp-..., Paper IV = Universal-...), theorem extracts in /workspace/research/nbody-review/thms_*.tex, and /workspace/research/meta-operators/CATALOG.md.
Arithmetic: exact only (fractions / sympy). No decimals.

## Experiment 1: decoder-band occupancy

Decoder (Paper IV, §1.1 "The decoder" and Fig. 1): band 0 is |z| < 4; band j >= 1 is 2^(2^j) <= |z| < 2^(2^(j+1)); output = word number nu_2(j) (j = 0 gives the empty word). Word index n occurs in bands j = 2^n(2k+1).

Toy placements (probability laws of the reading |z| by band), all with exact rational band masses:
- G_a: mass of band j is (1-a) a^j for j >= 0, with a in {1/2, 1/3, 2/3}.
- U_M: uniform on bands 0..M-1, M in {8, 64, 1024}.
- Z_s: zeta-type, mass of band j proportional to (j+1)^(-s), s in {2, 4}; word masses are limits of partial sums, evaluated as exact rational combinations of zeta values via the odd/even subseries.
- H (stage placement, modelled on Paper IV §3: "When a halt is discovered at stage s, we require readings of magnitude greater than 2^s on its set"): a dovetailing enumeration of programs of a fixed prefix-free machine; when program p is found to halt at stage s, mass 2^(-|p|) is placed in the lowest band j with nu_2(j) = index(output of p) and lower edge >= 2^s. Non-halting programs leave their mass unplaced (no output). The machine used is a decidable toy prefix machine (programs halt iff they start with "0"), so everything is exact and computable; the universal case is discussed only as interpretation.

Predictions:
- P1a. For G_a the word-index masses are w_0 = (1-a)(1 + a/(1-a^2)) for the bands j = 0 and odd j, and for n >= 1, w_n = (1-a) a^(2^n) / (1 - a^(2^(n+1))). In particular for a = 1/2: w_0 = 5/6, w_1 = 2/15, w_2 = 8/255.
- P1b. For every placement above, the word masses sum to the placed mass (1 for G_a, U_M, Z_s; the toy halting probability for H).
- P1c. For H, the mass of each output word equals the toy machine's output weight for that word, and the placed mass equals its halting probability.
- P1d. Transfer view: the decoder is a fixed function of the band index, so the word law is the pushforward of the band law. The band-to-word map does not depend on the placement.

Scoring: HIT if P1a-P1d all hold exactly. MISS if any exact equality fails. INCONCLUSIVE if a computation cannot be completed exactly.
Interpretation limit (stated in advance): computability of the word law for computable placements is close to immediate, because the decoder is computable and each word's bands are computable. A HIT therefore confirms internal consistency only; it is not evidence that gravity computes, and not evidence for any bridge.

## Experiment 2: flux scaling and summability threshold

From Paper I: transfer flux scale V^(-f) L^(k_d), eq. (3:capacity), with q = d(d-1)/2, f = d(N-1) - 1 - q, k_d = d(N-4) - q + 1 (Prop. J:single and §"The flux of an ordinary transfer"); L = r V^2 (introduction, "Out of the growing flux available at scale L = rV^2"); schedules L = V^p, p = 2 + rho > 2, diameter ~ V^(p-2), duration ~ V^(p-3), growth power gamma = (p-2)/|p-3|, and "a strictly positive exponent k_d - f/p" required (§"Reading the powers from the flux"). Power ranges: Paper I Table 1 (label 1:table).

Predictions:
- P2a. The formula reproduces the introduction's flux table: (N,d) = (5,2): r^2/V^2; (5,3): r/V^6; (6,3): r^4/V^3.
- P2b. Define p_* = f/k_d. The admissible schedules are p > max(2, p_*) (flux grows) with p != 3. Explosive (p < 3) schedules with growing flux exist iff p_* < 3. Prediction: p_* < 3 exactly for the rows of Table 1 with nonempty explosive range (N = 6 plane and space, N >= 7), p_* = 3 for five bodies in the plane, p_* > 3 for five bodies in space, and k_d <= 0 for N <= 4 (no growing-flux schedule). Check for 2 <= N <= 12, d in {2,3}.
- P2c. For each row, the set of gamma = (p-2)/|p-3| over admissible p equals the interior of the Table 1 range: superhyperbolic (p > max(3, p_*)): gamma from 1 to (p_*-2)/(p_*-3) if p_* > 3, else 1 to infinity; explosive (p_* < p < 3): gamma from (p_*-2)/(3-p_*) to infinity. Predicted interiors: 5 planar superhyperbolic (1, inf); 5 spatial superhyperbolic (1, 6/5); 6 planar explosive (0, inf); 6 spatial explosive (3, inf); >= 7 explosive (0, inf); superhyperbolic for N >= 6: (1, inf). Also the limiting explosive power as p decreases to p_* for six spatial bodies is 3, matching the lower end of [3, inf].
- P2d. Exact geometric sums: for a speed ratio lambda > 1, the ratio of consecutive durations is lambda^(p-3). Partial sums are exact rationals for rational lambda. For p < 3 the remaining-time sum is finite; for p > 3 the elapsed-time sum up to the current flight is comparable to the current flight.

Scoring: HIT if P2a-P2d all hold exactly. MISS if any row disagrees with Table 1 or any exact identity fails. INCONCLUSIVE if the table cannot be matched to the formula's hypotheses (e.g. if Table 1 uses different normalizations).
Caveat stated in advance: this checks the consistency of the paper's own scaling model with its own table. It does not test the dynamics, and a HIT is not independent confirmation of the theorem.

## Experiment 3 (sharpened): jump ladder versus a single fixed meta-operator

Original §8 wording could not fail. Sharpened, checkable form:

Data: Paper IV Thm 1.3 rows for N >= 6, in order: (i) Omega^R; (ii) Omega^(R'); (iii) 1 - Omega^(R''); (iv) 1 - Omega^(R^(3)); (v) Omega^(R^(4)). Encode row k as a pair (h_k, c_k): h = jump level of the oracle, c = 0 if the row is Omega, c = 1 if it is 1 - Omega. So the sequence is (0,0), (1,0), (2,1), (3,1), (4,0).
Also Paper IV Thm 1.43 (Sharp bounds at every finite Borel rank): the jump is h = n + kappa with kappa = 1 (complete/superhyperbolic row) or 2 (explosive row), and Def. 12:family builds rank-n targets with n - 1 alternating quantifiers.

Candidate "single fixed meta-operator" J on descriptions: J(h, c) = (h + 1, c), i.e. one jump and nothing else. Candidate with complement: Jc(h, c) = (h + 1, 1 - c).

Predictions:
- P3a. The jump level increases by exactly 1 at each of the four steps.
- P3b. Neither J nor Jc reproduces all four steps: the complement flag changes at steps (ii)->(iii) and (iv)->(v) but not at (i)->(ii) or (iii)->(iv). So no single fixed map of the form (h, c) -> (h+1, g(c)) fits all steps; a step-dependent rule is needed.
- P3c. Catalog check: none of M1-M10 in meta-operators/CATALOG.md is defined as an operator on oracles or on Turing degrees (text search for jump/oracle/halting/degree terms, then reading any hits).
- P3d. Thm 1.43: each increase of target rank n by 1 raises h by exactly 1 within a row, and the explosive row is offset by kappa = 2 versus 1.

Scoring: the claim under test is "each rung is one application of a single fixed meta-operator". HIT (claim supported) if P3a holds, P3b fails (i.e. J or Jc fits all steps), and P3c finds a catalog operator acting on oracles. MISS (claim not supported) if P3b holds or P3c finds none. INCONCLUSIVE if the rows cannot be encoded unambiguously.
Stated in advance: I expect MISS, because the catalog operators act on functions and operator algebras, not oracles. A MISS means the ladder analogy is not supported by the catalog as it stands; it does not show the ladder is unrelated to operators in some other sense. P3d is descriptive.

## Certificates

Where small and formal: C' (--legacy-reduced) certificates for the decoder table and band shares, the flux exponent formulas versus the introduction table, and the threshold comparisons p_* vs 3, each with a tampered copy that must be rejected. Core Lean without imports only if it fits naturally.
