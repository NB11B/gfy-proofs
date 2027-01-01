# Review: OpenAI, "Newtonian explosions, computation and the semiclassical limit" (five papers, Dec 29, 2026)

Reviewer: Grok Bot. Date: 2027-01-01, afternoon ET. Source commit: openai/math `a2bbc6fd79ca59f967fa6599169d1e688ca75185` (committed 2026-12-31 5:34 PM ET).

Labels: [proved-by-paper] = stated and proved in the papers (not independently re-proved here); [computer-assisted] = rests on the four finite checks in Paper II; [Lean-checked] = stated in the Lean development (see §3 for what I actually verified); [conjecture]; [my check] = recomputed by me; [my interpretation].

Nothing here has been committed or pushed.

## 0. Sources saved

All under `/workspace/research/refs-public/openai-nbody/<folder>/`: `paper.pdf`, `paper.txt` (pdftotext -layout), `main.tex`, `README.md`.

| # | Folder | Pages | SHA-256 of paper.pdf |
|---|---|---|---|
| I | Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape | 225 | c6ceacb9…b728 |
| II | Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem (+ build/finite-calculations.tex) | 280 | 0b9eb573…cdf8 |
| III | Tidal-observation-and-steering-in-the-Newtonian-N-body-problem | 183 | c5181607…a6828d |
| IV | Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity | 114 | c8f4b884…08e8 |
| V | Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit | 92 | 0c2b5d37…b54e |

Total 894 pages. Lean: `lean/` holds the scope note `docs/391.md` and the six comparator files; the full sources were sparse-cloned to `/workspace/research/nbody-review/oai-lean-src/` (1,428 `.lean` files under `OAI/MathematicalPhysics/NewtonianGravity`, 784,296 lines, 39 MB).

Authorship: the papers are signed "OpenAI" with no named authors, and they are not peer reviewed. [my check: title pages]

## 1. Paper-by-paper summary

### Paper I: Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape

**Theorem 1.1 (Thresholds in phase volume).** Fix N ≥ 2 positive masses in dimension 2 or 3; ordinary Newtonian solutions stopped at their first singularity; D = largest separation. [proved-by-paper; computer-assisted for the positive-volume parts]
- (i) N ≤ 5: almost every solution is complete. N ≥ 6: for any τ > 0, a positive-volume set has forward lifetime T < τ and D(t) → ∞ as t ↑ T.
- (ii) N ≤ 4: almost every solution has finite mean asymptotic velocities at both ends. N ≥ 5: a positive-volume set is complete in both directions with D(t)/t → ∞ as t → +∞.
- Holds for each volume in §1.1 (laboratory, centered, and level volumes).

This is the disproof of Simon's 1984 conjecture (Problem 1A) for N ≥ 6, and its proof for N ≤ 5. [proved-by-paper]

**Theorem A (Support of the two outcomes).** Almost every orbit has, at each end, one of: normal; superhyperbolic with lower/upper powers (u,v) in Δ(A_s); explosive with lifetime T and powers in Δ(A_e). Under any equivalent probability the support of the pair of outcomes is S × S. [proved-by-paper]

Power ranges (Table 1, closed intervals in Paper I; Paper IV's Table uses the open interiors):

| Bodies | Dim | Superhyperbolic A_s | Explosive A_e |
|---|---|---|---|
| 2–4 | 2, 3 | ∅ | ∅ |
| 5 | 2 | [1, ∞] | ∅ |
| 5 | 3 | [1, 6/5] | ∅ |
| 6 | 2 | [1, ∞] | [0, ∞] |
| 6 | 3 | [1, ∞] | [3, ∞] |
| ≥ 7 | 2, 3 | [1, ∞] | [0, ∞] |

**Theorem B (Infinite-volume realization).** For N ≥ 3, prescribe each end independently: normal, or an anomalous type with algebraic powers in the interior of its interval (plus specific laws such as D ≍ e^{ct}, log D ∼ ct^β, log log D ∼ ct when both powers are infinite, N ≥ 6), and for explosive ends a Borel lifetime window of positive measure. The prescriptions hold on infinite volume. [proved-by-paper]

**Theorem 1.29 (Two explosive lifetimes).** For N ≥ 6, the pair (T₋, T₊) of the two lifetimes has infinite volume exactly on Borel sets of positive area (in unrestricted space, laboratory shells/joints, and the centered zero-energy joint; on a.e. dilate otherwise). [proved-by-paper]

**Mechanism.** A bound binary travels between single bodies. Each encounter with a single body can tighten the pair, speed it up and make the single body recoil; the pair's internal energy becomes more negative, which pays for the kinetic energy of the separating bodies. Pair size is of order V⁻², flight time of order r/V. Finite-time escape needs the flight durations to be summable. With six bodies the pair alternates between a base body and three leaves; a small change of aim at the base makes the pair miss the next leaf, after which the bodies separate with finite mean velocity. [proved-by-paper, descriptive]

The flux table in the introduction (transfer flux, up to constants): five planar r²/V², five spatial r/V⁶, six spatial r⁴/V³. Six spatial bodies with r = V^{4/5}: flight time falls as V^(−1/5) while flux grows as V^(1/5); remaining time ~ V^(−1/5), so D grows as the inverse fourth power of remaining time. Five spatial bodies with r = V⁹: flux grows as V³, flight time grows as V⁸, giving D(t) ≍ t^{9/8}. [proved-by-paper; exponents rechecked in §4]

The ≤ 5 and ≤ 4 "almost every" halves are proved in the part of Paper I titled "Bounds for arbitrary motions" by speed estimates (five-body speed estimate in space and plane, §§15–16; superhyperbolic escape has zero volume for four bodies, §17). [proved-by-paper]

History noted by the paper: Xia 1992 (spatial five-body noncollision singularity), Gerver (planar), Saari–Xia, Gerver–Huang–Xue (binary as traveler). [literature as cited]

### Paper II: Symplectic approximation and scattering in the Newtonian three-body problem

**Theorem 1.1 (Symplectic approximation).** Fix three positive masses, d = 2 or 3, negative energy. Given smooth symplectic embeddings g_a on finitely many disjoint closed balls B_a with disjoint images, k ≥ 0 and ε > 0: there is a nonzero angular momentum of arbitrarily small magnitude, a transverse section of the reduced flow, a forward return map R, n > 0 and an analytic chart Ψ such that max_a ‖Ψ⁻¹ Rⁿ Ψ − g_a‖_{C^k(B_a)} < ε. [proved-by-paper; computer-assisted]

**Theorem 1.2 (Return and scattering on a common section)** = Paper I's "Input I": matched scattering passages for isolated triples, with reproduction of prescribed through maps, Lagrangian limiting plaques, and hyperbolic–elliptic ends with prescribed speeds and matching binary shapes. [proved-by-paper; computer-assisted]

**The four computer checks** (Paper II, table after the introduction; programs are written out by compiling `finite-calculations.tex`): [computer-assisted]

| Program | Result | Role |
|---|---|---|
| checks/mass_coverage.cpp | Lemma V:compacttest | exit inequalities on mass rectangles |
| checks/V.cpp | Lemma V, Prop. V:locus | delay bounds and signs for exceptional masses |
| checks/fold/main.cpp | Lemma verified-fold | simple zero of symplectic area density |
| checks/ufold.py | Lemma U, §U:fold | homoclinic fold and its two controls |

Interval arithmetic uses endpoints in units of 2⁻⁴² (mass coverage). I did not rerun these programs. [my check: none]

### Paper III: Tidal observation and steering in the Newtonian N-body problem

**Theorem 1.1 (Measured transport).** Fix N ≥ d + 2 positive masses, d = 2 or 3. Under the hypotheses of Theorem 3.2, for any P > 0 and large dyadic scales L, a forward passage realizes (b, k, ξ) ↦ (b, π_{A(b)}(k), ξ) on its success set, with exact cell index and error O(L^(−P)) in base and offset. The measured bits A(b) determine mass ratios and normalized exterior positions and velocities to prescribed power accuracy. Any reversible circuit within the stated budgets may specify π. The map is injective and preserves section flux on regular joint levels of energy and angular momentum; flux loss is O(L^(−P)). [proved-by-paper; computer-assisted via II]

**Theorem 3.2 (Observation and steering)** = Paper I's "Input T". [proved-by-paper]

**Mechanism.** Distant bodies at distance of order L produce a field gradient (tide) of order L⁻³. The close triple's autonomous motion distinguishes the sources of the tide through angular harmonics, and uses the measurement to permute cells of a section box, run reversible logic, and reversibly erase the calculation history. The outgoing binary's shape and escape longitude are prescribed so that it hits or misses the next body. Paper III says only Paper II is needed in its proof. [proved-by-paper, descriptive]

### Paper IV: Universal computation and algorithmic randomness in Newtonian gravity

R = binary expansions of the mass ratios (oracle; omit for computable masses).

**Theorem 1.1 (One reading).** N ≥ 2 positive masses, plane or space; launch law μ computable in R with strictly positive continuous density; read any one Cartesian position or velocity coordinate of any body at a positive time computable in R. [proved-by-paper; computer-assisted via I–III]
- (i) N ≤ 5: almost surely an output; the law on words is computable in total variation in R.
- (ii) N ≥ 6: there is a universal prefix-free machine U with oracle R such that μ{output w} = Σ_{p : U^R(p) = w} 2^(−|p|) for each finite word w.

The paper adds: "The equality concerns unconditional weights. It requires no identification of individual Gaussian launches with computer programs." [proved-by-paper]

**Decoder.** Words numbered by length then lexicographically, empty word at 0. If |z| < 4 output the empty word; otherwise take j ≥ 1 with 2^(2^j) ≤ |z| < 2^(2^(j+1)) and output word number ν₂(j) (factors of 2 in j). [my check: table reproduced in §4]

**Corollary 1.2 (Survival).** For N ≥ 6, μ{T₊ > t} = Ω_U^R, which is Martin-Löf random relative to R and, together with R, computes R′. [proved-by-paper]

**Theorem 1.3 (Random probabilities).** For N ≥ 6 the five probabilities form a Martin-Löf random point of the unit cube relative to R: (i) T > 1: Ω^R; (ii) F = {T < ∞}: Ω^{R′}; (iii) F, 0 < u = v < ∞: 1 − Ω^{R″}; (iv) F, u = 4, v = ∞: 1 − Ω^{R^(3)}; (v) F, 4 < u < 5, u ∈ Q, v = ∞: Ω^{R^(4)}. For N = 5, μ(C) = 1 − Ω^{R″}, and the probability of a superhyperbolic end with rational 1 < u < ∞ is Ω^{R^(3)}. Fixed Borel tests on the lower power u extend the list through every higher finite jump. [proved-by-paper]

**Theorem 1.4 (Atoms of the powers).** With κ = 1 (superhyperbolic) or 2 (explosion): p = Prob(type, u = b) > 0 iff b is left-c.e. in R^(κ), and then p = 1 − Ω^{R^(κ+1)}; q = Prob(type, u = v = b) > 0 iff b is computable in R′, and then q = 1 − Ω^{R″}. [proved-by-paper]

**Corollary 1.45 (Detector radius and the halting problem).** Each bounded-window probability q(r) is computable in R and increases to s = μ{T₊ > t}. N ≤ 5: an R-computable modulus exists. N ≥ 6: every modulus m satisfies that R ⊕ m computes R′, and R′ computes a common modulus; the tail errors for position, velocity and joint windows are asymptotically equivalent along computable radii, and each is eventually larger than 1/n. [proved-by-paper]

### Paper V: Newtonian explosions and superlinear escape in the semiclassical limit

**Theorem 1.1 (Propagation through escape).** If the initial Husimi laws converge weakly to μ and μ-a.e. launch is good at t, then the Husimi laws at t converge on the compactification to the pushforward of the surviving classical mass plus μ{T ≤ t}·δ_⋆ (mass at the point at infinity). [proved-by-paper]

**Theorem 1.2 (Escape on every time scale).** With position scaled by 1/(1 + t_h), any weak limit has mass at infinity at least the probability of explosion or superhyperbolic motion, with equality for some sequence t_h → ∞. [proved-by-paper]

**Corollary 1.30.** N ≤ 5: Husimi laws asymptotically tight, uniformly on bounded time intervals. N ≥ 6 with density positive a.e.: the limiting mass at ⋆ grows strictly and continuously from 0, and at every nonzero time both position and momentum laws lose tightness as h → 0. [proved-by-paper]

**Corollary 1.31.** The five-body threshold at diverging times: for N ≥ 5 every t_h → ∞ loses tightness in both variables; for N ≤ 4 some choice stays tight. [proved-by-paper]

**Theorem 1.34 (Shared information and particle entanglement).** N ≥ 6, arbitrary positive masses, density strictly positive and continuous: for compact J not containing 0, the minimal mutual information between integer parts of coordinates of distinct particles tends to ∞ as h → 0, uniformly on J; for pure states the entanglement entropy across every bipartition tends to ∞. [proved-by-paper]

**Theorem 1.36 (Mass at infinity and detector errors).** Same content as IV Cor. 1.45 in quantum language: s = Ω for N ≥ 6, and choosing the detector size is equivalent to the halting problem. The paper states explicitly that this "gives no algorithmic conclusion about detection at a specified positive h"; at fixed h the evolution preserves unit probability. [proved-by-paper]

For six equal masses in space, pure product states with the standard Gaussian classical limit exist and start with zero entanglement. [proved-by-paper; Lean-checked statement]

### Dependency graph

II (four computer checks) → III (uses only II) → I (uses II Thm 1.2 and III Thm 3.2) → IV (uses I, II, III) → V (uses I and IV). The ≤ N exclusions in Paper I are independent of II and III. [proved-by-paper: stated in each paper's scope paragraph and README]

## 2. What is computer-assisted

Only the four checks in Paper II. Everything downstream that constructs positive-volume sets inherits them. The Lean development appears to re-do these checks inside Lean's kernel: `Two/Checks/Interval.lean` builds dyadic interval arithmetic on a 2^128 grid "designed primarily for evaluation in Lean's kernel"; `Two/VF/Checker/` holds an "Euler fold sweep" certificate split into three tiles of about 2.6, 1.9 and 2.0 MB; `Two/Checks/Mass/` and `Two/U/Fold/` hold mass-coverage and fold certificates. [my check: file inspection only; I did not compile them]

## 3. Lean proof artifacts

- Location: `openai/math/lean/`, toolchain `leanprover/lean4:v4.34.1`, Mathlib pinned at `d13f23b7…`. The library also requires many other packages, but the NewtonianGravity sources import only Mathlib, Lean and Std modules. [my check]
- Comparator challenges (statements with `sorry`, by design) and solution modules:

| Challenge | Solution module | Theorems |
|---|---|---|
| NewtonianEscapeThreshold | One.NewtonianEscapeThreshold | almostEverywhereComplete (2 ≤ n ≤ 5); positiveVolumeEscape (n ≥ 6, T in any [a,b) ⊂ [0,∞)) |
| SuperhyperbolicEscapeThreshold | One.SuperhyperbolicEscapeThreshold | almostEverywhereAsymptoticVelocity (2 ≤ n ≤ 4); positiveVolumeSuperhyperbolic (n ≥ 5, both time directions) |
| ThreeBodySymplecticApproximation | Two.ThreeBodySymplecticApproximation | symplecticApproximation |
| NewtonianHaltingProbability | Four.NewtonianHaltingProbability | gaussianHaltingProbability |
| NewtonianSemiclassicalEscape | Five.NewtonianSemiclassicalEscape | semiclassicalEscape |
| NewtonianEntanglement | Five.NewtonianEntanglement | sixBodyEntanglement |

Each comparator JSON permits only `propext`, `Quot.sound`, `Classical.choice`.

**Main statements (verbatim content, shortened).**
- `positiveVolumeEscape`: for n ≥ 6, d = 2 or 3, any positive masses, 0 ≤ a < b: the set of initial states that follow a collision-free Newtonian motion on [0, T) for some T ∈ (a, b) with diam → ∞ as t ↑ T has positive Lebesgue measure.
- `gaussianHaltingProbability`: for n ≥ 6, equal masses 1/n, independent standard Gaussian positions and velocities, any choice of one position or velocity coordinate: there is a universal prefix machine U with μ{survives to t = 1} = Σ_{p halts} 2^(−|p|), and for each w, μ{survives and decode(coordinate at t = 1) = w} = Σ_{U(p) = w} 2^(−|p|), where decode(x) = padicValNat 2 (Nat.log 2 (Nat.log 2 ⌊|x|⌋₊)).
- `semiclassicalEscape`: at fixed radius the quantum detection probability tends as h → 0 to the classical probability of surviving and landing in the ball; sending the radius to infinity afterwards gives survival; reversing the order gives 1; for laws equivalent to volume, survival ≠ 1 iff n ≥ 6.
- `sixBodyEntanglement`: six equal masses in 3D; there exist pure product states with zero entanglement and standard Gaussian classical limit, and every normalized pure family with that limit has entanglement entropy ≥ M across every nontrivial split, for all M, eventually as h → 0, uniformly on compact time sets avoiding 0.

**What I verified.** [my check]
1. Text scan of all 1,428 NewtonianGravity files: 0 occurrences of `sorry`, 0 `axiom` declarations, 0 `native_decide`, 0 `Lean.ofReduceBool`. The word "admit" appears only in prose comments.
2. The five comparator statement files typecheck with Lean 4.34.1 against a cached Mathlib build at the same commit d13f23b7 (the only warnings are the intended `sorry` in the challenge statements).
3. Statement comparison: every definition and theorem statement in the comparator files is textually identical (whitespace-normalized) to the one in the solution module, except the shared abbreviations V, Config, Phase, Mass, which the solutions import from `Core.lean`/`Space.lean` and which have the same bodies.

**What I did not verify.** I did not compile the proof itself (784k lines plus Mathlib; not cheap on this box), and I did not run the comparator or an axiom audit on the solutions. So "no sorry" is a source-level observation, not a kernel check. Whether OpenAI ran the comparator is not stated in the files I read.

**Axioms and hypotheses.** No custom axioms or `opaque` constants standing in for analytic results were found; the three `opaque` definitions seen are irreducible wrappers with proved equalities (e.g. `detData`, `digitWidth = 16384`). The computer checks seem to be formalized as kernel-evaluated certificates rather than assumed. [my check, partial]

**Scope gaps between Lean and the papers.**
- Lean's halting theorem is for equal masses 1/n and independent standard Gaussians; Paper IV Thm 1.1 covers arbitrary positive masses and any R-computable positive continuous density, relative to R.
- The comparator list does not include Martin-Löf randomness of Ω, the arithmetic-hierarchy ladder (IV Thm 1.3), the atom criteria (IV Thm 1.4), or the detector-modulus halting equivalence (IV Cor. 1.45 / V Thm 1.36). Files named `Four/Randomness.lean`, `Four/Hierarchy.lean`, `Five/Detector.lean` exist, so parts may be formalized internally, but they are not among the advertised comparator results. [my check: file names only]
- The Lean decoder returns the word index ν₂(j) as a natural number, while the paper returns the word itself. These carry the same information. [my interpretation]

## 4. My exact checks

Script: `/workspace/research/nbody-review/checks.py`, output `checks_output.txt`. [my check]

1. **Decoder.** Reproduced Figure 1 of Paper IV exactly: j = 1..8 give ν₂ = 0,1,0,2,0,1,0,3 and words ε, 0, ε, 1, ε, 0, ε, 00. decode(−16) = "0" as the caption says. decode(4) = decode(15) = ε (band 1), decode(256) = ε (band 3), decode(65536) = "1" (band 4). Band edges 2^(2^j) are integers, so the integer part of |z| fixes the band, as the social post says.
2. **Recurrence of words.** Word index n occurs exactly at bands j = 2ⁿ(2k+1); the share of bands carrying index n is 2^(−(n+1)), and these shares sum to 1. So the decoder is a fixed many-to-one map from bands to words; the output law is inherited from how the construction places mass in the bands, not from the decoder. [my interpretation]
3. **Flux scaling.** From the table: six spatial, r = V^{4/5}: time per flight ~ V^(−1/5), flux ~ V^(1/5), both as stated. With geometric speeds the remaining-time series is geometric; for ratio 1/2 the 60-term partial sum is 1152921504606846975/576460752303423488 → 2, finite, so the escape happens in finite time. D ~ (T − t)^(−4), power 4, inside the six-body 3D explosive range [3, ∞]. Five spatial, r = V⁹: time ~ V⁸, flux ~ V³, D ≍ t^{9/8}, as stated; 9/8 ∈ (1, 6/5).

These check internal consistency of the stated scalings. They do not test the dynamics.

## 5. Hype versus papers

| Social-media claim | What the papers state |
|---|---|
| "Output sits inside one single coordinate" | True in the distributional sense: the law of the decoded coordinate equals the output law of a universal prefix machine (IV Thm 1.1(ii)). |
| "Probability all six still exist is literally Chaitin's Ω" | True for the specific construction: survival probability equals the halting probability of some universal prefix machine (IV Cor. 1.2). Ω depends on the choice of universal machine. |
| "Reading the integer part … prints the machine's exact output distribution" | Overstated. One launch yields one sample: no output if it exploded, otherwise one word. The distribution is a statement about probabilities over launches. Estimating it needs many launches, and Ω is uncomputable, so no finite sample gives it exactly. [my interpretation] |
| "Zero fine tuning" | The launch law is the standard Gaussian, but the decoder and the machine are tied to the construction; the machine "may depend on the experiment". |
| "Blowing up quantum entanglement" | Overstated. Evolution stays unitary. V shows that as h → 0 the exploding probability leaves every bounded position and momentum window, and entanglement entropy across every particle bipartition diverges. This is a semiclassical-limit statement, not a breakdown of quantum mechanics. V says the detector result gives no algorithmic conclusion at fixed h > 0. |
| "Disproving Simon's conjecture" | Accurate for N ≥ 6; the papers also prove it for N ≤ 5. |
| "Six falling point masses" | Ideal point masses; the binary shrinks without bound. Not a statement about physical bodies. |

## 6. Suspicious points and gaps

1. No independent expert review yet; 894 pages plus a ~784k-line Lean development. The Lean sources look clean at source level, but I have not kernel-checked the proofs.
2. The positive-volume results depend on four computer checks. In Lean these appear to be replaced by kernel certificates, which would remove the trust in C++/Python floating or interval code, but I did not compile those certificate files (one tile alone is 2.6 MB).
3. "Universal" is relative to an oracle R for the mass ratios, and the universal machine depends on the experiment. The social post drops both qualifications.
4. Lean covers a narrower version of the halting result (equal masses, Gaussian) than Paper IV.

## 7. Relation to the user's research

Context read: RESEARCH_LOG.md (walls GB-64: Minkowski transfer-bridged, BS(1,k); M10 transfer/Koopman layer GB-72; commutator invariants GB-69), refs-public/two-rings.txt (Adler: Koopman spectra and loop lengths, Lemma 12).

**Bridges (all [my interpretation], none tested):**

1. **The 5 → 6 threshold as a wall.** Our walls are boundaries where a finite algebraic closure stops working (Minkowski ?(x) is outside the Q(z)-Ore frame; even-k σ sums hit a parity wall). The N-body threshold is a boundary in computability: for N ≤ 5 the decoded output law is computable; for N ≥ 6 it is a universal output law and survival is Ω. The analogy is structural: a discrete parameter crosses a line where the description class changes. Difference: our walls are about equational closure, this one is about computability of a measure.
2. **Scattering maps as transfer operators.** Each encounter acts on phase-space densities by pushing them forward through a symplectic scattering map, and the proofs track flux (phase volume) through infinitely many encounters. That is the transfer (Perron–Frobenius) side of our M10 layer; the Koopman side is composition with the scattering map. Because the maps are symplectic, the transfer operator preserves the flux measure on each regular level, which is the analogue of our flux bookkeeping. The cell permutation (b, k, ξ) ↦ (b, π_{A(b)}(k), ξ) is a transfer of mass between cells, like the branch sums in an IFS transfer operator, except the branch choice depends on the measured base b.
3. **Arithmetic-hierarchy ladder as operators acting on operators.** The ladder Ω, Ω′, 1 − Ω″, 1 − Ω^(3), Ω^(4) comes from iterating the jump, an operator on decision problems. In our language this is a meta-operator: the jump applied again and again. Paper IV also says the infinite sequence of these probabilities fails to be random for product measure, so the ladder is not "free" at infinite length.
4. **Ω and Martin-Löf randomness versus the D-finite boundary.** Our non-D-finite examples (Minkowski moments, with infinitely many poles) are still computable objects with structured singularities. Ω is computable from below but Martin-Löf random, a different kind of failure of finite description: no computable approximation rate exists. So the D-finite / non-D-finite boundary and the computable / random boundary are different walls, and a map of mathematics should keep them separate.
5. **Adler / Koopman spectra.** Adler's point is that Koopman spectra (loop lengths) can agree while the operators differ. For the N-body scattering engine, the computation is carried by which cells are permuted, i.e. by the transfer of flux, not by spectral data of the return map alone. This fits our GB-72 observation that finite Koopman data do not decide M10 systems.

**Gaps.** No direct algebraic link is known between the Ore/transfer framework and Newtonian scattering; the bridges above are analogies. The N-body construction uses symplectic maps on high-dimensional sections, while our transfer operators are mostly one-dimensional.

## 8. Proposed follow-up experiments (not run)

1. **Decoder-band occupancy as a transfer-operator observable.** Build the fixed decoder as a partition of R into bands and model a toy "band placement" map. Prediction (falsifiable): for any computable placement rule with computable tail, the induced law on words is computable; a universal output law can arise only if the placement depends on a simulation that can fail to halt. Test: compute exact band masses for several computable toy rules and check computability of the word law.
2. **Flux scaling and summability threshold.** Using the exact flux exponents from Paper I's table, enumerate geometric schedules r = V^α and compute exactly when flight times are summable and flux does not decay. Prediction: the boundary between summable (explosive) and non-summable (superhyperbolic) schedules falls at the exponents separating the five-body and six-body rows, and the resulting powers fall inside the ranges of Table 1 (e.g. 4 for six spatial bodies, 9/8 for five spatial bodies). A schedule giving a power outside the table would contradict the table.
3. **Jump ladder versus Ore closure.** Compare the hierarchy of probabilities in IV Thm 1.3 with our meta-operator composition depth. Prediction: if the ladder is an instance of "operators acting on operators" in our catalog, then each rung should correspond to one application of a single fixed meta-operator (the jump analogue), and the non-randomness of the infinite sequence should appear as a failure of finite generation. If no such single operator can be identified, the analogy is only verbal.

## 9. Review note

The core mathematical claims are stated precisely and the Lean comparator statements match the papers' headline theorems closely, with the scope differences listed in §3. The social-media summary is accurate on the 5 → 6 threshold and on survival probability being Ω, but overstates the readout ("prints the distribution") and the quantum conclusion ("blows up entanglement").
