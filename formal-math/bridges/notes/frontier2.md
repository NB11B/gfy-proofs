> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Frontier rows, second round

Files in `/workspace/research/bridges/`: `FrontierBIncrement.lean`, `FrontierBUnique.lean`, `FrontierBTiling.lean` (each in the namespace of the same name), the umbrella import `FrontierB.lean`, `compile_frontier2.sh`, `FrontierB.log`, `frontier2_check.py` and `frontier2_check.out`.

All files compile on Lean 4.34.1 with Mathlib d13f23b and gln 9924a35. They import the existing bridges and edit none of them. Every gln module used lies in the import closure of `Results.All`. The largest closure used is 225 modules.

| Row | New status |
|---|---|
| T's two-leaf increment versus gln | Created bridge |
| A deeper multiplicity-one link | Created bridge (for the §A.6 polynomials; forests stay separated) |
| Fan forests versus gln's tile arrays | Analogy with a proved separating fact |

**Axioms, all rows:** 114 theorems (38 + 48 + 28), no `sorry`. `#print axioms` was run on every one, and each uses only some of propext, Classical.choice and Quot.sound, or none.

**Tests:** `frontier2_check.py` ran 26,669 checks with 0 mismatches. It also reproduces the paper's §A.6 figures: 3,477 candidate trees, 12 with the polynomial of (x+y)z, and 110 others with the same fixture value.

## 1. T's two-leaf increment

**Status: Created bridge.** gln's two-step recursion is exactly the weighted count of all D/T words with a given leaf gain, and Theorem 1's minimum can be read off it. I call it created rather than proved because the weighting and the generating function are mine. The paper states no such sum.

### What was used
- `character t d n` in `Reciprocity/FontaineMazur/Local/Parameters/WeilDeligne/SymmetricPowers.lean`: h₀ = 1, h₁ = t, h_{n+2} = t·h_{n+1} − d·h_n. This is the Hecke/Chebyshev recursion. gln's `trace_matrix` identifies it with the trace of the n-th symmetric power of a 2×2 matrix.
- `AutomorphicForm.satakePow` in `AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/AutomorphicForm/HeckeEigensystem.lean`, the same recursion for power sums.
- gln's `complete v j`, through `FrontierTriple`.
- The classical Hecke-operator files (`PrimePowerHeckeOperators`, `ChebyshevPolynomial`, about 14,000 modules each) were not built. I found no closer match for a step of two, such as a k ↦ k+2 weight shift. The search was by pattern and not exhaustive.

### Main theorems
- `character_eq_total`: `character t d m` equals the total weight of all D/T words adding m leaves, with t per D and −d per T. `mem_words` and `nodup_words` confirm the list is exact.
- `card_words`, `card_words_fib`: with unit weights this is the number of words, a Fibonacci number.
- `trace_matrix_eq_total`: the trace of gln's m-th symmetric power of any 2×2 matrix is that weighted count.
- `satakePow_eq_total`: gln's power-sum recursion is a difference of two such counts.
- `complete_eq_total`: the same gln polynomial used in the earlier tripling bridge, evaluated on two Satake parameters, is the weighted word count.
- `events_order`, `events_natDegree`: in `character X (−X) m` the lowest power of X is ⌈m/2⌉ and the highest is m. `shortest_eq_dist` shows the min-plus form of the recursion gives the route distance.
- `cheb_support_parity`, `cheb_const_even`: in the usual form `character X 1 m`, exponents are D counts, share m's parity, and are at least the D count of Theorem 1's witness.
- `character_neg`, `only_T_iff`, `character_zero_left`: the parity structure matches on both sides.
- Separating facts: `cancellation` and `bounded_vs_unbounded` (gln subtracts the two-step term, so its values can cancel and stay bounded); `two_indexings` (the earlier bridge indexed by fan arity, this one by total gain); `no_step_three`.

### Modeling choices and limits
- Assigning weights to D and T and summing over words is my choice. The underlying identity between this recursion and tilings by steps of 1 and 2 is classical.
- The model tracks leaf counts only, as `ShortestRoute` does.
- Nothing here connects T to automorphic functoriality.

## 2. A deeper multiplicity-one link

**Status: Created bridge.** For the expression trees of §A.6, finitely many evaluations on any window determine the polynomial, and so does agreement at all but finitely many. Both follow from gln's own lemmas. The family of evaluation points is my construction, and gln's lemmas concern power sums of roots, not multiplicity one of automorphic forms. For fan forests themselves the earlier separation stands.

### Does gln have a Sturm bound?
I found no Sturm bound for modular forms in gln. The declarations named `sturm` are unrelated, and nothing in gln refers to Mathlib's `sturm_bound_levelOne`. The nearest things I found:
- `SteinbergForms.Abelian.Scheme.exists_order` (`GaussianModel/SteinbergForms/AbelianVarieties/SpecialFibre/Homomorphisms.lean`): a theta function in the k-th multiple of an ample system vanishes if its coefficients of degree below c·k vanish. This has the Sturm shape. I read it but did not build it.
- Many lemmas that a multiset of n Satake parameters is fixed by its elementary symmetric functions up to n.
- The one used: `e1_one` (`AnabelianGeometry/Foundations/LinearAlgebra/PowerSums/CoefficientVanishing.lean`), where vanishing at n = 0, …, s.card forces the coefficients of an exponential sum to vanish, and `ps_inj` (`.../EtaleCohomology/WeightGap/TopModulusRoots.lean`), where power sums on any tail determine a multiset of nonzero roots.

### Main theorems
- `sturm_rigid`: Mathlib's level-one Sturm bound, stated in the shared `Rigid` schema. This is Mathlib, not gln.
- `eq_of_ps_window`: any window of s+1 consecutive power sums determines the multiset, where s is the number of distinct roots involved. Derived from gln's `e1_one`.
- `Expr.roots_mul`, `Expr.probe_eq_ps`: × on expressions is gln's pairwise product `mm`, and the value at (2ⁿ, 3ⁿ, 5ⁿ) is gln's power sum `ps`.
- `Expr.poly_rigid_ae`: the cofinite form holds for these polynomials, via gln's `ps_inj`.
- `Expr.poly_rigid_window`, `Expr.poly_rigid_below`: for expressions with at most m leaves, any 2^m + 1 consecutive probes determine the polynomial. The bound depends only on size, as Sturm's depends only on weight.
- `Expr.fixture_same`, `Expr.fixture_diff`: the paper's examples, including the difference x(z−2).
- Redundancy inside the paper:
  - `live_iff_of_receipts`, `receipts_rigid_live`: given the seeds, receipts alone determine the leaves in every reachable forest. `receipts_rigid_below` gives a finite prefix bound.
  - `rails_rigid_drop_one`: after a finished comparison (§10), the verdict survives hiding either exit.
  - `canonLanes_rigid`, `lanes_rigid_sum_diff`: signed lanes (§02).
  - `term_rigid`, `term_rigid_ae`: one later term of the §09 recurrence determines a nonnegative u.
- Separating facts: `fixture_not_rigid` (one fixture value is not enough), `tree_not_rigid` (probes fix the polynomial, not the tree), `no_uniform_bound`, `live_not_rigid_receipts`, `receipts_not_rigid_bonds`, `rails_not_rigid_inputs`, `lanes_not_rigid_diff`, `term_zero_not_rigid`.

### Modeling choices and limits
- The probes (2ⁿ, 3ⁿ, 5ⁿ) are mine. The paper uses one fixture and compares polynomials through exact coefficient maps.
- A polynomial is stored as a multiset of monomials, which works because + and × give nonnegative integer coefficients. I did not prove in Lean that this equals an `MvPolynomial`.
- The bound 2^m + 1 is loose. `no_uniform_bound` is about general exponential sums, not about +/× trees.
- The redundancy results inside the paper are ordinary consequences of its definitions. They share only the generic `Rigid` schema with gln, and I do not count them as a bridge on their own. This redundancy runs one way, from receipts to leaves.
- The forest and comparator models carry over the choices of `FanForestKnowsAt` and `ComparatorModel`.

## 3. Fan forests versus gln's tile arrays

**Status: Analogy with a proved separating fact.** Forest composition does not correspond to gluing. The one clean agreement is that a product multiplies counts.

### What gln's operations are
- `glue` (`Gluing.lean`) is a lower bound on the spectral value of a tensor. If every arrangement that copies the hidden labels to points in the plane has value at least s plus a perimeter cost, then some power of the tensor, closed by summing over hidden labels, has value close to s per copy.
- `arrayObj` (`Array.lean`) lays (m+1)^|V| copies of a tile on a grid. Hidden nodes join legs of neighbouring tiles, and only the boundary slots `Free` stay exposed.
- `ClosedArrays.lean` bounds the size and value of such arrays after closing.
- I found no notion of trees, forests, receipts or guarded moves in these files.

### Main theorems
- Agreement: `mass_kr`, `count_fill_all`, `fill_eq_mass_kr`. Applying one split to every leaf multiplies the count by the arity (§03), matching the mass of gln's Kronecker product `Fam.kr`.
- `words_eq_sum_gain`, `words_const`: gln's `ClosedArrays.words` groups binary words of length ν by their number of ones. Read as D/T words, that is grouping by leaf gain.
- `count_causal`: gln's backward-summation lemma bounds the number of configurations when each address depends only on earlier ones. This is a generic counting tool.
- Separating facts:
  - `replication_lt_power`: m ≥ 3 copies give m·a leaves in the paper and mass a^m in gln's power `Fam.pw`.
  - `bond_keeps` against `copied_eq_zero`, `unitOn_eq_zero`, `bond_vs_unit`: gln's joining forces equal labels, while B keeps distinct endpoints (§01, §05).
  - `close_not_injective`, `close_total_return_guarded`: closing sums hidden labels away and accepts any selection, while Return is guarded by the receipt.
  - `forest_acyclic` against `array_cycle`: forests have no cycles, and gln's array with three legs and m = 2 has one.
- `card_free` counts an array's exposed slots, and `arrayObj_const` records that an array multiplies over its tiles.

### Modeling choices and limits
- Encoding a packet as a one-leg tensor with unit masses, and reading gln's bits as D and T, are my choices. With one leg there is no geometry, so gln's spectral content is unused.
- Replication is proved for a donor that is a single split.
- `glue`, `array_lower` and the main theorems of `ClosedArrays.lean` were read but not applied. The Lean uses the operations they are stated with. `ClosedArrays.lean` itself was not built.
- `fill_not_comm` and `bond_vs_unit` are single examples. The array has no cycles with two legs (checked in Python up to m = 5).

## Integration
`FrontierB` loads together with the current `All.lean` without clashes. `build_all.sh` will need `FrontierB` and its three parts imported from `All.lean`, and a parser for `frontier2_check.py`, which prints `TOTAL checks: N, mismatches: M`. The compile script keeps its oleans in `oleans_frontier2/`.
