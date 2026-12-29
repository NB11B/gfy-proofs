> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# Return and gln's functional-equation duality

## Status
**Analogy with a proved separating fact.**

Return and gln's duality both fit one generic shape: a step that can be undone. That shape is too weak to count as a real bridge. The substantive result is that the two differ. Duality is a total, two-sided involution that preserves size. Return is a guarded, one-directional contraction that removes one receipt per step. No encoding that keeps track of the number of receipts can send Return to duality.

The closer counterpart in the paper is the lane swap −A = (N, P) of §05, which is a total involution. §05 itself says "R acts on the receipts, not on the ratio." That link is proved through an encoding I chose, and it is also generic.

## Sources
- Paper: shadow.pdf (rev. 04), §01–§06, §10, §A.1, §A.5.
- Live graph: imported from FanForestKnowsAt.lean, unchanged.
- gln, imported: Functoriality/SmallRank/Statements/SymmetricPowerDeduction/ (LocalParameters, AutomorphicData, FieldAndLocalHypotheses; 4-module closure, inside the Results.All closure). This gives `Loc.dualP`, `Loc.Laws`, `AutomorphicData.dualFamily₂` and `AutomorphicData.Nice`, whose clause is `∀ s, f s = e s * g (1 - s)` with g attached to `dualFamily₂ φ`.
- gln, not imported: `IsFunctionalEquation` is in Results/Clauses/LFunctions/DualFunctionalEquation/Statement.lean, which has a 1,357-module closure (1,348 unbuilt). I copied its `inverseTranspose` and `dual` verbatim and restated the shapes of its `equation` and `epsilon` clauses. Nothing is proved about the constant `IsFunctionalEquation` itself.
- gfy-proofs (e6ff02a): `validStep` and `validRevStep` copied verbatim.

## Main theorems
Shared shape
- `GuardedPair X Y`: partial `fwd` and `bwd`, such that every accepted forward step can be undone up to an equivalence. `ofInvolution_props`: every involution gives a total, two-sided, self-inverse pair.

Duality
- `dualP_involutive_iff`: dualP is an involution iff `l.dual` is. gln guarantees this only through `Loc.Laws.dual_dual`; `bad_dualP` shows a Loc without it.
- `parameterDim_dualP`, `dualP_shift`, `dualP_fixed`: dualP preserves dimension, negates shifts, and has a nonempty fixed point.
- `reflect_involutive`, `reflect_fixed_iff`: s ↦ 1 − s is an involution with sole fixed point 1/2.
- `funEq_reverse`: if e never vanishes, f(s) = e(s)·g(1−s) gives g(t) = e(1−t)⁻¹·f(1−t). `funEq_factor_sq`: in the self-dual case e(s)·e(1−s) = 1 wherever f(s) ≠ 0.
- `invFactor_epsForm`: reversing η·C^((w+1)/2 − s) gives η⁻¹·C^((−w+1)/2 − s), the same form at the dual weight.
- `nice_roundTrip`: gln's `Nice φ` yields an equation reversible in this way, landing on a completed L-function of the double dual. `nice_dual` shows the dual family is Nice only under two extra hypotheses (its ε is the reversed factor, and g is bounded in strips); gln's LocalFacts does not supply the first.
- `gam_mul_dual`: gln's gamma factor times the dual factor at 1 − s is 1 away from zeros.

Return
- `return_split_iff`: right after a split at v, Return is enabled, and it restores the state key (L, F, B) iff v owned no bond. Otherwise it strips v's bonds, which is the §04 owner cycle.
- `build_unwind`: any construction by splits unwinds legally in reverse order to the starting key, if no source used owns a bond.
- `no_literal_return`: the allocator is never rewound, so no later history reaches the literal starting forest.
- `split_after_return_ne`: re-splitting after a Return never restores the earlier key.
- `ret_fans_length`, `ret_ne`, `ret_not_twice`, `ret_refuses`, `Returns.length`: each Return removes one receipt, always changes the key, cannot repeat at the same source, and a return-only run is bounded by the number of receipts.

Comparison and separation
- `returnPair_props`: the split/Return pair is not total, not two-sided on the state key, and not self-inverse. `funEqPair_twoSided`: the functional-equation transport is total and two-sided.
- `countPair_twoSided`, `count_roundTrip`: on the leaf-count readout alone, split and Return are two-sided inverses.
- `no_intertwining`: a relation that lowers a natural measure cannot be carried into a map of finite order k along a chain of length k by any encoding that separates different measures.
- `return_not_dualP`, `return_not_reflect`: instances of that for dualP and 1 − s, using the §02 example. `return_not_involution`: no involution on forests that respects the state key performs every Return.
- `fixed_point_contrast`: dualP can fix a nonempty parameter; Return never fixes a state.

Lane swap
- `swapLanes_dualP`, `swapLanes_reflect`: with the signed readout encoded as a shift, or as an offset from 1/2, swapping lanes acts exactly as dualP or as 1 − s. The total leaf count is unchanged.

Pebbling
- `ret_validRevStep`: under my encoding, an accepted Return is a valid `validRevStep`. `return_narrower_than_pebbling`: in the §04 fixture the pebbling rule allows closing a held fan that Return refuses.

## Axioms
82 theorems, each checked with `#print axioms`. No `sorry`, no warnings. 49 use propext, Classical.choice and Quot.sound; 20 use propext and Quot.sound; 3 use only propext; 10 use none. No nonstandard axioms.

## Tests
- Lean fixtures: the §02, §03 and §04 examples, a toy dualP instance and a non-involutive counterexample.
- Python (returnduality_check.py, independent set-based model, fixed seed): 9,668 checks, 0 mismatches. These cover unwinding, the owner-bond condition, count round trips, fresh identities, pebbling validity, lane swaps, dualP and the reversed functional equation. Among the 2,104 receipts examined, 478 met the pebbling condition but were refused by Return.

## Modeling choices (mine, not the paper's or gln's)
1. The abstract `GuardedPair` structure.
2. Its Return instance admits a split only from a well-formed forest in which the source owns no bond. The paper's split guard has no such test.
3. `Good` adds to FanForestKnowsAt's invariants that bond endpoints are allocated; this is proved for every forest reached from seeds.
4. `invFactor`, `dualWeil` and `countPair` are my constructions.
5. Encoding the signed readout into a gln parameter or a point near 1/2.
6. The pebbling reading: over a fixed universe and receipt table, a pebble marks an address with no active receipt and its predecessors are its children.
7. `toyLoc` and `badLoc` are test fixtures.
8. The Return side inherits FanForestKnowsAt's modeling choices.

Not covered: the full `IsFunctionalEquation` structure, and the arithmetic compiler.

## Files
In /workspace/research/bridges/: ReturnDuality.lean, compile_returnduality.sh, ReturnDuality.log, returnduality_check.py, returnduality_check.out. The script also wrote oleans/FanForestKnowsAt.olean.
