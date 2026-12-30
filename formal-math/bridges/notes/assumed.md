> Working note by Grok Bot. "I", "my" and "mine" refer to Grok Bot. File paths refer to the original working directory; in this package the per-file compile scripts print to stdout and recorded Python output is in `results/`.

# The seven Assumed links, tested

All seven rows marked Assumed on the overlap map now have tested results. One becomes a narrow Proved bridge: template substitution and gln's tensor products. The other six become analogies with a proved separating fact. The root assumption that all of math is connected guided the search and was not used as evidence.

## Summary

| Row | New status | Main theorem | Axioms | Tests | Modeling choices (mine) |
|---|---|---|---|---|---|
| Shadow operator ↔ gln's shadow flag | Analogy with a proved separating fact | `AssumedShadow.coarse_shadow_iff_count`, `split_raises_total` | Standard three | 20 theorems; 527 Python checks, 0 mismatches | Fixed window of addresses ranked by count; the function counts live addresses; the coarse observer |
| D ↔ gln's doubling | Analogy with a proved separating fact | `AssumedDoubling.D_all_eq_square_iff`, `no_bijection_D` | Standard three | 20 theorems; 674 checks, 0 mismatches | Simplified models of the doubling inequality and the local doubling integral |
| B ↔ gln's bonds | Analogy with a proved separating fact | `AssumedBond.eq_bond_card`, `owner_matters` | Standard three | 16 theorems; 928 checks, 0 mismatches | Reading the Return guard as a factorization; combinatorial sketch of `Links` |
| Template substitution ↔ tensor products | Proved bridge (narrow) | `AssumedProduct.readout_hom`, `laneChars_mul` | Standard three | 36 theorems; 1,801 checks, 0 mismatches | Ordered recipe trees; encoding counts and lanes as gln parameters; sketch of the theta kernel |
| Certified bounds ↔ gln's certificates | Analogy with a proved separating fact | `AssumedCert.width_below_floor`, `eff_certE` | Standard three | 25 theorems; 4,283 checks, 0 mismatches | Enclosure calculus; abstract shape of `EffectiveCertificate`; explicit degree 3(l+1) |
| Occurrence identity ↔ ladder operators | Analogy with a proved separating fact | `AssumedLadder.child_retired`, `not_trans` | Standard three | 22 theorems; 3,038 checks, 0 mismatches | Addresses read as fermion modes; unsigned transition matrices |
| Wire words ↔ gln's circuits | Analogy with a proved separating fact | `AssumedCircuit.unique_parse_E`, `no_code_for_words` | Standard three | 32 theorems; 2,858 checks, 0 mismatches | Two-bit letter code; parse trees; abstract lowering; ring of hold bits |

"Standard three" means the file uses only propext, Classical.choice and Quot.sound. In total there are 171 theorems and no `sorry`. `#print axioms` was run on every one: 135 use all three, 16 use propext and Quot.sound, 17 use only propext, and 3 use none. The Python checks total 14,109 with 0 mismatches.

## 1. Shadow operator and gln's shadow flag
gln: `GaussianFoundations.Nullstellensatz.IsShadow` and `shadowOf` in GaussianModel/Foundations/Nullstellensatz/Shadow/Lattice.lean, imported. The map calls it `Shadow.IsShadow`, but the structure is outside that namespace.
- gln's shadow is a unique canonical filtration of a function on a ranked lattice. It dominates the function, agrees with it on its own steps and keeps the total. It resembles an observer, not an operator.
- Shared: with every address set visible, the shadow recovers the live set (`full_shadow_recovers`). Through an observer that sees only the whole, two forests have the same shadow exactly when their counts agree (`coarse_shadow_iff_count`). This holds for any function, so I treat it as generic.
- Separation: taking the shadow is idempotent and preserves the total, while a split raises it (`shadowOf_idem`, `split_raises_total`). B is invisible to it (`bond_invisible`).

## 2. D and gln's doubling
gln: `ten` in AutomorphicForms/GeneralLinear/EveryPlace/Statement.lean, imported. Not imported: `LocalDoublingIntegral` in ArtinConjecture/GaloisFields/LFunctions/Doubling/Defs.lean (376 modules) and the doubling inequality `St_dbl` in AutomorphicForms/GeneralLinear/WhittakerExponentBound/DoublingInequality.lean, proved in AutomorphicForms/GeneralLinear/Proofs/WhittakerExponentBound/Doubling/DoublingInequality.lean (65 modules).
- One D doubles the count only from a single leaf (`D_doubles_iff`). D at every socket doubles any count.
- `St_dbl` doubles an exponent by squaring a tensor, which squares the number of parameters. That matches the paper's self-product (`self_subst_matches_ten`), and it matches D at every socket only at size 2 (`D_all_eq_square_iff`).
- In a finite model, the local doubling integral unfolds by a bijection on a fixed set. No bijection joins the leaves before and after a D (`no_bijection_D`).

## 3. B and gln's bonds
gln: `Fermion.CrossingDecomposition.Bond` in ForMathlib/Combinatorics/IdentityTensorDecomposition.lean, imported. Not imported: `Links.bond` in GaussianModel/RationalPoints/Construction/GradedFibre/Links.lean (161 modules).
- A gln tensor bond is an index summed over to factor a tensor, and the pieces add up to an equality test.
- Shared: the Return guard factors through a one-state bond (`guard_factors`).
- Separation: an equality test needs as many bond states as letters (`eq_bond_card`), while one B holds any number of endpoints. Relabelling tensor bond states is invisible, while the owner of a B matters (`bond_relabel`, `owner_matters`). Repeating a B changes nothing.
- `Links.bond` keeps its two sides apart, like B, but it always joins one left and one right side and exists for every pair.

## 4. Template substitution and tensor products
gln: `Loc.tenP` and `RI.realWeilTensorDecomposition` in Functoriality/SmallRank/Statements/SymmetricPowerDeduction/LocalParameters.lean, imported. Its `tenP` has the same body as the one in Challenge.lean. Also `ten`, as above.
- `tenP` and `ten` are instances of "one copy of the donor for each receiver element" (`tenP_eq_expand`, `ten_eq_expand`).
- Under gln's dimension law, `tenP` multiplies dimensions as substitution multiplies counts (`readout_hom`). The count law is also proved on the live graph (`live_product`).
- The signed product of §05 equals gln's tensor of sign characters (`laneChars_mul`).
- Scope: this covers the replication shape and the count only. `tenP` is commutative and substitution is not, so no injective encoding preserves both (`no_injective_hom`). One pair in gln can split into several summands.
- The theta kernel in GaussianModel/AllRanks/ThetaLift/Defs.lean (58 modules) was not imported. In a simplified model it only shares the idea of evaluating one template at many points, and it sums over an infinite index set.

## 5. Certified bounds and gln's certificates
gln: `Certified` in GaussianModel/TensorProducts/Polarisation/FormulaErrors.lean and `Sums` in DominatedProducts.lean beside it, imported. Not imported: `EffectiveCertificate` in AbcConjecture/NumberFields/Foundations/UniformReduction.lean (920 modules).
- Shared: both budgets are nonnegative, can be relaxed and add under addition (`certified_rules`).
- Separation: gln's `Sums` charges at least 1 for any nonzero error, while the enclosure for e is narrower than 1 from degree 1 on (`width_below_floor`). `Certified` limits how an output changes between two evaluations, so any constant function passes with budget 0 (`certified_const`).
- The stopping loop fits the shape of `EffectiveCertificate`: a computable degree certifies every tolerance 1/(l+1) (`eff_certE`). The content differs, since gln's certificate is a polynomial.

## 6. Occurrence identity and ladder operators
gln: `Fermion.ladderOperator` and `create` in ForMathlib/Combinatorics/CreationAnnihilationOperators.lean, imported.
- Shared: one occupant per slot, and acting twice on a slot is refused. The occupancy change of a D is carried by three ladder operators (`occ_D`, `hop_ladder`).
- Separation: a fermion slot can be refilled, but a child removed by Return never comes back (`refill`, `child_retired`). Ladder operators carry signs that an unsigned move cannot (`not_trans`). Occupancy alone hides receipts and bonds.

## 7. Wire words and gln's circuits
gln: `Circuit.Computes` in ForMathlib/Circuit/Basic.lean and `IsLocal` in ForMathlib/Circuit/Local.lean, imported.
- Theorem 3 of the paper is proved: each word has at most one parse in a given start sort (`unique_parse_O`, `unique_parse_E`).
- Shared: words of up to four letters fit a gln code, and a circuit can recognize well-formed blocks (`block_circuit`). Composition works on both sides. This is generic, because some circuit computes any function of a coded input (`computes_any`).
- Separation: unbounded words have no gln code (`no_code_for_words`). Circuits see only input-output behaviour, while the grammar keeps TB and DDB apart. A test that any single node can flip is not local in gln's sense (`global_not_local`).

## Files and build
- In /workspace/research/bridges/: `AssumedLinks.lean` imports the seven files `AssumedShadow`, `AssumedDoubling`, `AssumedBond`, `AssumedProduct`, `AssumedCert`, `AssumedLadder`, `AssumedCircuit`.
- `compile_assumed.sh` rebuilds them and writes `AssumedLinks.log`. `assumed_check.py` writes its results to `assumed_check.out`.
- The Python checks are independent reimplementations. The grammar checks include the 72 words of §D.1 and W01–W32.
- All forest results inherit the modeling choices of `FanForestKnowsAt.lean`. Results about gln files that were not imported hold for my simplified models only.
- These files load together with `All.lean`, `FrontierB.lean` and `ComparatorReverse.lean`. To integrate them, add the imports to `All.lean` and teach `build_all.sh` to parse the line `TOTAL checks: N, mismatches: M`.
