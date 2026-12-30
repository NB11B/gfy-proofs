# Blind coding vs original labels

coding.json sha256 02dda947231574c49cc4eab1d54f9fe827867edc54b3dd8378d4c07d2ea0a73b (matches SEALED.txt). rubric.md sha256 bc330b14b830444b19d0e73346cac77d18c0f68bc369314ce9db178eae20e7fe (matches SEALED.txt).

Original labels from graph.json; original features from features.json (ft, exact, generic, dmismatch, rmismatch), mapped to rubric features a-e.

## Agreement

- Full category: 13/21 = 61.9% agreement; Cohen's kappa = 0.455
- Bridge (Proved+Created) vs Analogy: 21/21 = 100.0%; Cohen's kappa = 1.000
- Original category counts: Analogy with proved separating fact: 10, Created bridge: 3, Proved bridge: 8
- Blind category counts: Analogy with proved separating fact: 10, Created bridge: 11

## Per-feature agreement

| feature | agreement | kappa | blind true | original true | disagree on |
|---|---|---|---|---|---|
| (a) factor-through | 20/21 = 95.2% | 0.901 | 9 | 8 | E21 |
| (b) exact shared invariant | 17/21 = 81.0% | 0.611 | 10 | 6 | E01, E07, E13, E14 |
| (c) generic shared shape | 16/21 = 76.2% | 0.386 | 6 | 5 | E01, E12, E14, E16, E20 |
| (d) direction mismatch | 14/21 = 66.7% | 0.150 | 1 | 8 | E10, E13, E15, E16, E17, E19, E20 |
| (e) reversibility mismatch | 19/21 = 90.5% | 0.696 | 3 | 5 | E14, E15 |

## Per-edge table

| id | blind | original | blind a b c d e | original ft exact generic dmismatch rmismatch | contaminated |
|---|---|---|---|---|---|
| E01 | Created bridge | Proved bridge | 1 1 1 0 0 | 1 0 0 0 0 | False |
| E02 | Created bridge | Proved bridge | 0 1 0 0 0 | 0 1 0 0 0 | False |
| E03 | Created bridge | Proved bridge | 0 1 0 0 0 | 0 1 0 0 0 | False |
| E04 | Created bridge | Proved bridge | 0 1 0 0 0 | 0 1 0 0 0 | False |
| E05 | Created bridge | Proved bridge | 1 0 0 0 0 | 1 0 0 0 0 | False |
| E06 | Analogy with proved separating fact | Analogy with proved separating fact | 0 0 1 1 1 | 0 0 1 1 1 | False |
| E07 | Created bridge | Created bridge | 1 1 0 0 0 | 1 0 0 0 0 | True |
| E08 | Created bridge | Proved bridge | 1 0 0 0 0 | 1 0 0 0 0 | False |
| E09 | Created bridge | Proved bridge | 0 1 0 0 0 | 0 1 0 0 0 | False |
| E10 | Analogy with proved separating fact | Analogy with proved separating fact | 1 0 1 0 0 | 1 0 1 1 0 | False |
| E11 | Created bridge | Created bridge | 0 1 0 0 0 | 0 1 0 0 0 | False |
| E12 | Created bridge | Created bridge | 1 0 1 0 0 | 1 0 0 0 0 | False |
| E13 | Analogy with proved separating fact | Analogy with proved separating fact | 0 1 0 0 1 | 0 0 0 1 1 | False |
| E14 | Analogy with proved separating fact | Analogy with proved separating fact | 1 1 0 0 0 | 1 0 1 0 1 | False |
| E15 | Analogy with proved separating fact | Analogy with proved separating fact | 0 0 0 0 0 | 0 0 0 1 1 | False |
| E16 | Analogy with proved separating fact | Analogy with proved separating fact | 1 0 1 0 0 | 1 0 0 1 0 | False |
| E17 | Created bridge | Proved bridge | 0 1 0 0 0 | 0 1 0 1 0 | False |
| E18 | Analogy with proved separating fact | Analogy with proved separating fact | 0 0 1 0 0 | 0 0 1 0 0 | False |
| E19 | Analogy with proved separating fact | Analogy with proved separating fact | 0 0 0 0 1 | 0 0 0 1 1 | False |
| E20 | Analogy with proved separating fact | Analogy with proved separating fact | 0 0 0 0 0 | 0 0 1 1 0 | False |
| E21 | Analogy with proved separating fact | Analogy with proved separating fact | 1 0 0 0 0 | 0 0 0 0 0 | False |

## Category disagreements

- **E01** (paper.history_readout, gln.entropy; ReadoutHistory.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: readout_factorsThrough_trajectory and readout_entropy_le_history tie gfy readouts/histories to gln's entropy via FactorsThrough, and trajectory_entropy_eq_history equates trajectory and history entropy. But the header states gfy has no probability distribution, so the entropy reading needs a distribution chosen by the bridge, a translation the history side lacks natively.
  - Original relation field: information: readout factors through history; entropy cannot grow (relation_class: factor_through; directionality: one-way (history determines readout, not conversely); reversibility: irreversible in general)
- **E02** (paper.shortest_word, gfy.routing; ShortestRoute.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: dist_seed and min_word_length show the shortest-route distance on the leaf-count graph equals the shortest D/T word length ⌈(n−1)/2⌉, and greedy_optimal_iff characterises weighted optimality. The header says the leaf-count graph and semantics are written here because gfy has no leaf-count or shortest-word definition, so the routing side is an encoding built for the bridge.
  - Original relation field: shortest D/T word = shortest path on the leaf-count graph (relation_class: shortest_path; directionality: directed graph (forward splits only); reversibility: not reversible; symDist is an added symmetrization)
- **E03** (paper.shortest_word, gfy.routing; ShortestRouteBlockers.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: reachable_iff, route_optimal and bdist_formula extend the shortest-word/route identification to blocked counts, tolls and extra moves; the header says blockers, tolls and X are routing extensions not in the paper, so the routing side is constructed.
  - Original relation field: shortest word with blockers, tolls or extra moves = constrained shortest path (relation_class: shortest_path; directionality: directed; reversibility: not reversible)
- **E04** (paper.shortest_word, gfy.routing; UnifiedRoute.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: dt_costs and dt_optimal show the unified dynamic program reproduces the earlier blocked/toll D/T costs, combining the shortest-word model with routing; the routing model is the constructed encoding of the earlier bridges.
  - Original relation field: blockers, tolls and weighted moves in one shortest-path program (relation_class: shortest_path; directionality: directed; reversibility: not reversible)
- **E05** (paper.fan_forest, gln.knowsat; FanForestKnowsAt.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: knowsAt_iff_factorsThrough and guard_known_iff characterise when a point knows the Return guard in terms of gln's KnowsAt. The header lists placing records at points of the plane as a bridge choice, since the paper's addresses have no geometry, so the KnowsAt reading needs a translation.
  - Original relation field: KnowsAt iff FactorsThrough the view at a point (relation_class: factor_through; directionality: one-way (records determine guard, not conversely); reversibility: irreversible in general)
- **E08** (paper.comparator, gln.knowsat; ComparatorModel.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: verdict_iff shows the comparator exits decide P ≤ Q, and verdict_known_iff / verdict_knowsAt characterise exactly when a point knows the verdict through gln's KnowsAt. Records placed in the plane are inherited as a modeling choice, so the KnowsAt statement needs that translation.
  - Original relation field: verdict known from observed records iff it factors through them (KnowsAt) (relation_class: factor_through; directionality: one-way (records give verdict; verdict does not recover inputs); reversibility: irreversible)
- **E09** (paper.tripling, gln.symmetric_powers; FrontierTriple.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: complete_arity, complete_eq_sum_cohorts and recurrence_iff identify the §A.2 pair/triple terms and recurrence with gln's complete symmetric polynomials of degree = fan arity. The header says identifying fan arity with symmetric degree is created here; separations (no_fan_of_degree, degree_not_dimension) limit the scope but the count identity holds.
  - Original relation field: same counting polynomial: unordered fan terms = complete homogeneous h2, h3 = Sym^2, Sym^3 characters (relation_class: counting_identity; directionality: symmetric identity; reversibility: not applicable (identity of counts))
- **E17** (paper.substitution, gln.tensor; AssumedProduct.lean): blind = Created bridge; original = Proved bridge.
  - Blind justification: readout_hom proves the count readout of template substitution is a homomorphism into gln's tensor product on parameter dimension, an equality of sizes under an encoding (encCount) chosen here. no_injective_hom shows no injective encoding can intertwine substitution with tenP because tenP is commutative and substitution is not, so the identification holds only at the level of the dimension readout.
  - Original relation field: replication shape: tensor multiplies dimensions as substitution multiplies counts (narrow) (relation_class: product; directionality: mismatch of order: tenP is commutative, substitution is not; reversibility: not applicable)

## Feature disagreements

- E01: (b) exact shared invariant: blind True, original False; (c) generic shared shape: blind True, original False
- E07: (b) exact shared invariant: blind True, original False
- E10: (d) direction mismatch: blind False, original True
- E12: (c) generic shared shape: blind True, original False
- E13: (b) exact shared invariant: blind True, original False; (d) direction mismatch: blind False, original True
- E14: (b) exact shared invariant: blind True, original False; (c) generic shared shape: blind False, original True; (e) reversibility mismatch: blind False, original True
- E15: (d) direction mismatch: blind False, original True; (e) reversibility mismatch: blind False, original True
- E16: (c) generic shared shape: blind True, original False; (d) direction mismatch: blind False, original True
- E17: (d) direction mismatch: blind False, original True
- E19: (d) direction mismatch: blind False, original True
- E20: (c) generic shared shape: blind False, original True; (d) direction mismatch: blind False, original True
- E21: (a) factor-through: blind True, original False

## Refined law: bridge iff ((a) or (b)) and not (c)

| features used | vs blind labels | vs original labels |
|---|---|---|
| blind | 16/21 = 76.2% (misses: E01, E12, E13, E14, E21) | 16/21 = 76.2% (misses: E01, E12, E13, E14, E21) |
| original | 20/21 = 95.2% (misses: E16) | 20/21 = 95.2% (misses: E16) |

Majority baseline (always bridge): blind 11/21, original 11/21.

Contaminated edges (a docstring stated a label): 1 (E07).

