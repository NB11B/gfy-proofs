# Six-body bridge experiments: results scored against the locked predictions

Date: 2027-01-01, afternoon ET. Preregistration: `PREDICTIONS.md`, SHA-256 `22a12d8984b59af51236d162f75e0f6cacbf1a00a35e7b3e99fe92aa54f4cbfa`, locked 2027-01-01 3:44:45 PM ET. `sha256sum -c PREDICTIONS.sha256` still reports OK after all computations.

Labels: [proved] = proved here (certificate or short argument); [computed-exact] = exact computation; [paper] = stated in the OpenAI papers; [literature]; [conjecture]; [interpretation].

Score summary:

| Experiment | Score |
|---|---|
| 1. Decoder-band occupancy | HIT (consistency check only; see caveat) |
| 2. Flux scaling and summability threshold | MISS as locked (P2c failed on 10 of 22 rows); HIT on P2a, P2b, P2d |
| 3. Jump ladder vs single fixed meta-operator | MISS for the claim under test (the ladder is not one fixed catalog meta-operator) |

## Experiment 1: decoder-band occupancy — HIT

Script `exp1_decoder.py`, output `exp1_output.txt`. [computed-exact]

- P1d: the decoder depends only on the band index. Sample readings: decode(−16) in band 2 gives "0"; band edges are integers. [computed-exact]
- P1a: geometric placement G_a, band mass (1−a)a^j. The closed forms hold for a = 1/2, 1/3, 2/3 and n = 0..4.
  - a = 1/2: w₀ = 5/6, w₁ = 2/15, w₂ = 8/255, w₃ = 128/65535, w₄ = 32768/4294967295.
  - a = 1/3: w₀ = 11/12, w₁ = 3/40, w₂ = 27/3280.
  - a = 2/3: w₀ = 11/15, w₁ = 12/65, w₂ = 432/6305.
- P1b: word masses sum to the placed mass for G_a, for uniform U_M (M = 8, 64, 1024), and for zeta-type Z_s.
  - U_1024: empty word 513/1024, "0" 1/4, "1" 1/8, "00" 1/16, "01" 1/32, "10" 1/64, ...
  - Z_s word masses are exact but not rational: for s = 2, w₀ = (1 + ζ(2)/4)/ζ(2) = (1 + π²/24)/(π²/6), and w_n = (2·2ⁿ)^(−s) ζ(s, (2ⁿ+1)/2^(n+1)) / ζ(s) for n ≥ 1, e.g. n = 1: 3ζ(2, 3/4)/(8π²). The preregistration said "exact rational combinations of zeta values"; the closed forms are rational combinations of Hurwitz zeta values, which is a small deviation in wording, not in the prediction.
- P1c: stage placement H with a decidable toy prefix machine (halting programs 1^k 0, output word k, weight 2^(−(k+1))). Each output word's placed mass equals its machine weight (1/2, 1/4, 1/8, 1/16, 1/32, 1/64), and the placed mass for the first six programs is 63/64, equal to their total weight.

Caveat: as stated in the preregistration, a HIT here is a consistency check. The decoder is a fixed computable function, so any computable band law with computable tails pushes forward to a computable word law. It does not show anything about gravity. The universal case (Paper IV Thm 1.1(ii)) is not simulated; that the noncomputability comes from the placement rather than the decoder is [interpretation], consistent with Paper IV §3, where halts discovered at stage s are placed in readings above 2^s. [paper]

## Experiment 2: flux scaling and summability threshold — MISS as locked

Script `exp2_flux.py`, output `exp2_output.txt`; post-hoc diagnostic `exp2b_corrected.py`, `exp2b_output.txt`. [computed-exact]

Formulas from Paper I: eq. (3:capacity) V^(−f) L^(k_d), with q = d(d−1)/2, f = d(N−1) − 1 − q, k_d = d(N−4) − q + 1; L = rV²; schedules L = V^p, p > 2; γ = (p−2)/|p−3|. [paper]

- P2a HIT: the formula gives r²/V² (five, plane), r/V⁶ (five, space), r⁴/V³ (six, space), matching the introduction's flux table.
- P2b HIT: with p_* = f/k_d, p_* < 3 exactly on the rows where Table 1 (label 1:table) has a nonempty explosive range; p_* = 3 for five planar bodies; p_* = 8 > 3 for five spatial bodies; k_d ≤ 0 for N ≤ 4. Checked for 2 ≤ N ≤ 12.
  - Values: (5,2) 3; (5,3) 8; (6,2) 2; (6,3) 11/4; (7,2) 5/3; (7,3) 2; decreasing toward 1 as N grows.
- P2c MISS as locked: the predicted explosive range used p_* < p < 3. For ten rows (N = 7 plane, and N = 8..12 in both dimensions) p_* < 2, so this gave negative lower endpoints, e.g. (−1/4, ∞) for seven planar bodies, while Table 1 gives [0, ∞]. All other rows matched: five planar (1, ∞); five spatial (1, 6/5); six planar explosive (0, ∞); six spatial explosive (3, ∞); seven spatial explosive (0, ∞); superhyperbolic ranges (1, ∞) for N ≥ 6.
  - Cause: my preregistration left out the paper's own hypothesis p = 2 + ρ > 2. This is an error in my prediction, not a discrepancy in the paper. [interpretation]
  - Post-hoc diagnostic (not preregistered, not scored): with admissible p > max(2, p_*), all explosive lower endpoints agree with Table 1, including 3 for six spatial bodies. [computed-exact]
- P2d HIT: exact geometric sums. Six spatial p = 14/5, λ = 32: duration ratio 1/2, remaining/current → 2. Five spatial p = 11, λ = 2: duration ratio 256, elapsed/current → 256/255.
- Worked examples: p = 14/5 gives flux exponent k_d − f/p = 1/14 and γ = 4; p = 11 gives 3/11 and γ = 9/8, as Paper I states. [computed-exact]

Caveat: this checks that the paper's scaling model agrees with its own table. It is not independent evidence for the theorems.

## Experiment 3: jump ladder versus a single fixed meta-operator — MISS for the claim

Script `exp3_ladder.py`, output `exp3_output.txt`.

- Encoding of Paper IV Thm 1.3 rows: (0,0), (1,0), (2,1), (3,1), (4,0). [paper for the rows; computed-exact for the encoding]
- P3a: the jump level rises by exactly 1 at each of the four steps. [computed-exact]
- P3b: J(h,c) = (h+1, c) fits steps 1 and 3 only; Jc(h,c) = (h+1, 1−c) fits steps 2 and 4 only. The complement flag is not a function of the previous flag (0 goes to both 0 and 1, and so does 1). So no single fixed rule (h,c) → (h+1, g(c)) fits all steps. [computed-exact]
- P3c: text search of `meta-operators/CATALOG.md` for jump, oracle, halting, Turing, random, computable finds no operator defined on oracles or Turing degrees; the only "degree" hits are polynomial degrees. M10 (transfer layer) is defined on branch systems and function spaces. [computed-exact search; interpretation that this rules out a catalog match]
- P3d: Thm 1.43, h = n + κ: within each row h rises by 1 per rank, with offset κ = 1 (complete) or 2 (explosive). [computed-exact from the paper's formula]

Score: by the locked rule, the claim "each rung is one application of a single fixed meta-operator" is a MISS, because P3b holds and P3c finds no oracle operator. The jump itself is one fixed operation on oracles (P3a, P3d), but the complement/polarity of the displayed probabilities is step-dependent, and nothing in our catalog acts on oracles. [interpretation]

## Certificates

`proofs/nbody_checks.cprime` (C′, `--legacy-reduced`), clean rebuild: C1–C7 all return 1. [proved by certificate, finite checks]
- C1 decoder table of Paper IV Fig. 1; C2 band edges; C3 geometric word masses for a = 1/2 (5/6, 2/15, 8/255, 128/65535) by exact partial sums with tail bound;
- C4 flux table; C5 thresholds p_* vs 3 and k_d ≤ 0 for N ≤ 4; C6 powers 4, 9/8, limit 3, limit 6/5; C7 ladder encoding.
- Tamper controls `proofs/tampered/T1..T7`: each changes one expected value, and each is rejected in exactly its own slot (T1 → C1 = 0, ..., T7 → C7 = 0). 7/7 rejected.
- Scope: these certify finite arithmetic identities only, not the dynamics or the theorems of the papers.
- No Lean proof was added; the checks are finite rational identities, which C′ handles naturally.

## Overall

One honest MISS (experiment 2, P2c) came from an omission in my own preregistration. Experiment 3 comes out against the catalog version of the ladder analogy. Experiment 1 is consistent but nearly immediate. None of this is evidence for or against the papers' theorems.
