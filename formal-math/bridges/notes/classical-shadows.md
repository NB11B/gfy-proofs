> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Shadow-operator readouts and classical shadows

## Status
**Created bridge, proved in Lean. The link is structural and arithmetical, not physical.**

"An Ontology of Math from First Principles" (rev. 04) contains no probability, measurement or quantum mechanics. Its shadow operators D, T, B and R act deterministically on occurrences, and sharing the word "shadow" with classical shadows means nothing by itself. The connection proved here was built on purpose. It has three parts:

1. **A shared obstruction, and where it stops.** §01 says that if two inputs have the same readout, no single-valued inverse can return both. The same holds for one classical-shadow snapshot. It does not hold for the *distribution* of snapshots under randomized Pauli measurement, which determines the state. So the paper's readouts and classical shadows agree about a single reading and differ about what many readings can recover.
2. **One criterion for both.** For a deterministic readout, a quantity has an unbiased estimator exactly when it factors through that readout. This is the relation used by ReadoutHistory and, as gln's KnowsAt, by FanForestKnowsAt.
3. **Exact arithmetic.** The empirical Pauli shadow estimate equals 3(|P| − |N|)/N, the signed-lane readout of §02 over a denominator as in §05. Lane swap negates it, and the §05 signed product gives two-qubit parity. This shows the paper's arithmetic can carry the estimator exactly. It does not show that the estimator comes from the shadow operators.

## What a classical shadow is
- **Shadow tomography (Aaronson).** Given an unknown D-dimensional state ρ and M known two-outcome measurements, estimate each acceptance probability to additive error ε. Aaronson's procedure uses Õ(ε⁻⁴ log⁴ M log D) copies. Huang, Kueng and Preskill (HKP) note that it needs long circuits acting collectively on many stored copies.
- **Randomized measurement (HKP).** For each fresh copy, draw a unitary U from an ensemble, apply it, measure in the computational basis, and store (U, b).
- **Channel and inverse.** Averaged over unitaries and outcomes, E[U†|b⟩⟨b|U] = M(ρ). If the ensemble is tomographically complete, M is invertible. The inverse is not a physical channel and is applied in classical post-processing.
- **Snapshots.** Each snapshot ρ̂ = M⁻¹(U†|b⟩⟨b|U) satisfies E[ρ̂] = ρ. A classical shadow is the collection of N independent snapshots. For random Pauli measurements, ρ̂ = ⊗ⱼ (3Uⱼ†|bⱼ⟩⟨bⱼ|Uⱼ − I).
- **Prediction.** Split the shadow into K blocks, average tr(Oᵢρ̂) in each, and take the median of means. With K = 2 log(2M/δ) and N = (34/ε²) maxᵢ ‖Oᵢ − tr(Oᵢ)I/2ⁿ‖²_shadow per block, all M predictions are within ε with probability at least 1 − δ. Observables may be chosen after measuring. For Pauli measurements the squared shadow norm is at most 4ᵏ‖O‖²∞ for k-local O, and scales as 3ᵏ for a tensor product of k single-qubit observables.

## Main theorems
Namespace `ClassicalShadowsBridge` in ClassicalShadows.lean.

Single-qubit Pauli shadow (2×2 complex Mathlib matrices)
- `chan_eq`, `invChan_chan`: M(ρ) = (ρ + tr(ρ)I)/3, and 3A − tr(A)I inverts it.
- `unbiased`: E[ρ̂] = ρ for every trace-one ρ. `observable_unbiased`: E[tr(Oρ̂)] = tr(Oρ) for every O.
- `snap_neg_eigen`: a single snapshot has eigenvalue −1, so it is not itself a state.
- `trace_pauli_snap`, `est_unbiased`: tr(σₐρ̂) is the integer 3, −3 or 0, and is unbiased.
- `wt_bloch`, `prob_nonneg`, `prob_sum`: on the Bloch ball the weights are a probability distribution.
- `variance_rest`, `variance_rest_le`: Var = 3 − ⟨σₐ⟩² ≤ 3.

Readouts as channels
- `no_single_valued_inverse`: the §01 obstruction.
- `no_single_record_decoder`: no decoder recovers the state from one record in every possible case.
- `wt_injective`, `law_knows_state`: the distribution does determine the state; the second is stated with gln's KnowsAt.
- `fixed_not_estimable`: measuring in one fixed basis cannot estimate the other components.
- `factorsThrough_of_unbiased`: anything estimable without bias factors through the output law.
- `estimable_iff_factorsThrough`, `estimable_iff_seenBy`: for a deterministic readout the converse also holds.
- `countVec_not_decodable`, `trajectory_decodable`: whether a gfy history starts with D cannot be read from its count vector; any numeric fact can be read from its trajectory.
- `viewChan_unbiased`, `gfy_views_unbiased`: the same ±3 estimator recovers three Boolean views of a gfy history when one view is read at random.

Information (gln's finite entropy)
- `mutualInfo_le_of_factorsThrough`: data processing. Post-processing an observation cannot increase its mutual information with the hidden input.
- `hits_eq_wt`: a classical model of the six eigenstates, with a hidden coin, reproduces their Born weights exactly.
- `observe_info_lt`, `est_info_le`: one record carries strictly less than the state's entropy, and the estimate carries no more than the record. `gfy_view_info_lt` is the analogue for gfy histories.

Signed lanes
- `tally_val`, `laneEstimate_eq_mean`, `tally_eq_trace`: the estimate is 3(|P| − |N|)/N.
- `tally_flip`: flipping outcomes swaps the lanes, which is §05's negation.
- `parity_eq_mul`, `tally_mul_eq`: two-qubit parity is the §05 signed product of lanes.
- `tally_eq_gain`: the tally in ShortestRoute's count semantics. `fixture_live_tally`: one example on the live forest.
- `tally_perm`, `tally_entropy_lt`: the tally forgets order, like gfy's count vector.
- `snap_gaussian`: every snapshot entry is a Gaussian rational with denominator 2.

Concentration and many qubits
- `chebyshev`: Chebyshev's inequality for a finite law. `median_within`: if fewer than half the block means miss by more than ε, the median is within ε.
- `multi_unbiased`, `multi_second_moment`, `multi_variance_le`: for a k-local Pauli string on n qubits the estimator is unbiased, its second moment is 3ᵏ, and its variance is at most 3ᵏ.

NGC link (optional, narrow)
- `csign_attenuation`, `csign_step`: if the leakage of SignedCancel.lean is read as outcome-flip noise, the estimate is scaled by NGC's C_sign(k) = 1/2^(k+1), and each further 1/4 flip halves it.
- `csign_corrected`: rescaling removes that bias when the noise is known, but the second moment becomes 3·4^(k+1).
- I found no real link to signed determinants, the Kasteleyn obstruction or the alignment ratio, so none is claimed.

## Axioms
96 theorems compile on Lean 4.34.1 with Mathlib d13f23b, with no `sorry` and no new axioms. `#print axioms` was run on all 96: 83 use propext, Classical.choice and Quot.sound; 5 use propext and Quot.sound; 6 use only propext; 2 use none.

## Numerical tests
All 31 checks in shadows_check.py pass (seed 20261229).
- Exact enumeration on 1–3 qubits, 11 states each including GHZ, over all 3, 15 and 63 Pauli strings: E[ρ̂] = ρ and Var = 3ᵏ − ⟨O⟩², with errors below 1e-14.
- Monte Carlo, 243 estimates from 5,000 runs of 2,000 shots: the largest deviation was 4.00 standard errors (one qubit, |+⟩, X). An independent rerun of that case with 20,000 runs gave 0.13. Empirical variance was 0.945–1.063 times theory and at most 1.062 times the 3ᵏ bound, within the 10% sampling tolerance.
- Median of means with HKP's sample sizes (63 strings, ε = 0.2, δ = 0.1, K = 15, 22,950 shots per block): 0 failures in 50 trials, worst error 0.0400 in the recorded output (the original note said 0.034).
- The lane tally matches the matrix average. In the six-state model one record carries 0.231 of 1.792 nats, and the X estimate carries 0.077.

## Modeling choices
These are mine, not the paper's.
- A record is (axis, outcome) with the axis uniform over X, Y, Z, the usual reduction of HKP's random single-qubit Cliffords.
- Real probabilities are proved on the Bloch ball. Equivalence with positive semidefiniteness is not proved.
- Distributions, random views and estimators attached to gfy histories, including the three views chosen.
- The hidden-coin model, which covers only the six eigenstates, each equally likely.
- The n-qubit section uses conditional parity expectations, assumed independent of bases outside the support. It has no n-qubit matrices; those are covered only numerically.
- Tallying outcomes into lanes. The general result is at count level and the live forest appears in one fixture.
- Reading NGC's leakage as flip noise. `leakNum` and `leakDen` are copied from commit 7e4fdb4.

Not formalized: global Clifford shadows, the full median-of-means sample complexity, and Aaronson's protocol.

## Files
In /workspace/research/bridges/: ClassicalShadows.lean, compile_shadows.sh, ClassicalShadows.log, shadows_check.py, shadows_check.out. The file imports ReadoutHistory, ShortestRoute and FanForestKnowsAt unchanged.

## References
- H.-Y. Huang, R. Kueng, J. Preskill, "Predicting many properties of a quantum system from very few measurements," Nature Physics (2020). https://arxiv.org/abs/2002.08953, https://www.nature.com/articles/s41567-020-0932-7
- S. Aaronson, "Shadow tomography of quantum states," STOC 2018; SIAM J. Comput. https://arxiv.org/abs/1711.01053, https://doi.org/10.1137/18M120275X
- N. J. Bocker, "An Ontology of Math from First Principles," rev. 04, §01, §02, §05, §A.1, §A.3.
- gfy-proofs, formal-math/ShadowsSpace001Coupling.lean. https://github.com/NB11B/gfy-proofs
- NGC-Quantum-CUDA, lean/SignedCancel.lean. https://github.com/NB11B/NGC-Quantum-CUDA/blob/7e4fdb4/lean/SignedCancel.lean
- gln, ForMathlib/Entropy/Uniform.lean. https://github.com/constantterm/gln
