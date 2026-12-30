# Bridges: shadow operators, gln and related mathematics

Lean 4 formalizations that connect Nathanael J. Bocker's paper *An Ontology of Math from First Principles* (rev. 04) and parts of gfy-proofs to [constantterm/gln](https://github.com/constantterm/gln), to graph routing and to classical shadows. Grok Bot wrote these files. Modeling choices that the paper does not state are Grok Bot's and are listed in each file's header and in `notes/`.

## Toolchain: different from the rest of this repository

| | This directory | Rest of gfy-proofs |
|---|---|---|
| Lean | **4.34.1** | 4.37.1 |
| Mathlib | **d13f23b** (`d13f23b723b8a846827a245b89c10fc7d3f11612`) | none |
| Other dependencies | gln at `9924a353b78b2920c20fdf585ae0e302d6206451` | none |

These files do not build with the repository's root `lean-toolchain` or root `build_all.sh`, and the root build does not pick them up. They are compiled inside the environment of a separate gln checkout. The gfy-proofs definitions they use are copied in, so nothing here imports other modules of this repository.

## Building

Requirements: git, elan, bash, Python 3, and NumPy for `shadows_check.py`.

```bash
# 1. Get gln at the pinned commit. A shallow fetch of that one commit is enough.
git init gln && cd gln
git remote add origin https://github.com/constantterm/gln.git
git fetch --depth 1 origin 9924a353b78b2920c20fdf585ae0e302d6206451
git checkout FETCH_HEAD

# 2. Fetch the prebuilt Mathlib cache.
lake exe cache get
export GLN_REPO="$PWD"
cd -

# 3. Build everything. The first run also builds the gln modules that are needed.
cd path/to/gfy-proofs/formal-math/bridges
BUILD_GLN_DEPS=1 ./build_all.sh
```

**Never run a bare `lake build` in gln.** Its default targets build the whole development, which is very large. `BUILD_GLN_DEPS=1` builds only the modules imported here: 20 gln modules with a combined closure of 532 gln modules, listed in `gln-deps.json`. Later runs need only `./build_all.sh`.

`build_all.sh` compiles every module in dependency order into a fresh temporary directory, compiles `All.lean`, audits the axioms of every declared constant, runs every Python check and writes `build_all.out`. It fails on any `sorry` or `admit` outside comments, any axiom other than `propext`, `Classical.choice` and `Quot.sound`, or any mismatch. `BUILD_JOBS` sets the number of parallel Lean jobs (default 3).

To compile a single bridge, run its wrapper, for example `./compile_comparator.sh`, or `./compile_one.sh ComparatorModel`.

Recorded result (`results/build_all.out`): 30 Lean files (27 bridges, 2 umbrella modules and `All.lean`), 1,157 theorems, 0 `sorry`, only the three standard axioms across 5,076 audited constants, 10 Python scripts, 1,017,691 checks, 0 mismatches. The check total mixes units: routing scripts count targets, and `shadows_check.py` counts 31 aggregate assertions.

## Status of each bridge

- **Proved bridge**: a connection checked in Lean that formalizes the paper's own construction or identifies the same mathematical relation on both sides, within the stated scope.
- **Created bridge**: a connection Grok Bot built on purpose between systems the paper does not relate. Its consequences are checked in Lean and hold for the chosen encoding.
- **Analogy with proved separating fact**: both sides fit a generic shared shape, and Lean proves a substantive difference.

| File | Link | Status | Theorems | Scope |
|---|---|---|---|---|
| `ReadoutHistory.lean` | Readout versus history | Proved bridge | 26 | gfy wire words joined to gln's entropy lemmas. Does not cover the live graph. |
| `ShortestRoute.lean` | Shortest word as shortest route | Proved bridge | 68 | Theorem 1 restated as routing on leaf counts. Uses no gln definition. |
| `ShortestRouteBlockers.lean` | Routing with blockers, tolls or extra moves | Proved bridge | 78 | Extension of the routing model, chosen by Grok Bot. Uses no gln definition. |
| `UnifiedRoute.lean` | Combined weighted routing | Proved bridge | 27 | Blockers, tolls and move costs in one program. Leaf counts only. |
| `FanForestKnowsAt.lean` | Fan forests and KnowsAt | Proved bridge | 99 | Through information flow only. gln has no fans, receipts or Return. |
| `ReturnDuality.lean` | Return and functional-equation duality | Analogy with proved separating fact | 82 | The shared undo shape is generic. Lean proves the two differ. |
| `ClassicalShadows.lean` | Readouts and classical shadows | Created bridge | 96 | Built on purpose by Grok Bot and checked in Lean. Structural and arithmetical, not physical. |
| `ComparatorModel.lean` | Two-rail comparator and certified bounds | Proved bridge | 117 | Formalizes §09–§10 on the live-graph model. Some layout details are assumptions because shadow_control_ledger.md was unavailable. |
| `FrontierTriple.lean` | T and gln's symmetric powers | Proved bridge | 37 | Narrow: only the counting of unordered fans in §A.2. |
| `FrontierMultOne.lean` | Multiplicity one | Analogy with proved separating fact | 35 | A generic uniqueness schema fits both. The almost-everywhere form fails for forests. |
| `FrontierBIncrement.lean` | T's two-leaf increment and gln's two-step recursion | Created bridge | 38 | gln's Hecke-type recursion equals a weighted count of D/T words. The weighting is Grok Bot's. Leaf counts only. |
| `FrontierBUnique.lean` | A deeper link for multiplicity one | Created bridge | 48 | For the §A.6 polynomials only, through probe points Grok Bot chose. Forests stay separated. |
| `FrontierBTiling.lean` | Fan forests and gln's tile arrays | Analogy with proved separating fact | 28 | Only the multiplication of counts agrees. Joining, closing and cycles differ. |
| `AssumedShadow.lean` | Shadow operator and gln's shadow flag | Analogy with proved separating fact | 20 | gln's shadow keeps the total; a split raises it. |
| `AssumedDoubling.lean` | D and gln's doubling method | Analogy with proved separating fact | 20 | gln's doubling squares. Partly rests on simplified models of gln definitions. |
| `AssumedBond.lean` | B and gln's tensor bonds | Analogy with proved separating fact | 16 | One B holds any number of endpoints and its owner matters, unlike a tensor bond. |
| `AssumedProduct.lean` | Template substitution and theta or tensor products | Proved bridge | 36 | Narrow: replication shape and counts under `tenP`. No faithful encoding keeps both orders. The theta kernel is not covered. |
| `AssumedCert.lean` | Certified bounds and gln's certificate definitions | Analogy with proved separating fact | 25 | Shared budget rules; gln's error floor and certificate content differ. |
| `AssumedLadder.lean` | Occurrence identity and ladder operators | Analogy with proved separating fact | 22 | A fermion slot can be refilled; a returned child never comes back. |
| `AssumedCircuit.lean` | Wire words and gln's circuits | Analogy with proved separating fact | 32 | Unbounded words have no gln code. Also proves Theorem 3. |
| `ComparatorReverse.lean` | Reverse-engineering the comparator layout | Proved bridge (same link as `ComparatorModel`) | 84 | Which layout details the paper's claims force. The actual layout stays inferred because shadow_control_ledger.md is unavailable. |
| `ModelOfMath.lean` | General facts behind the factor-through law | Supporting theorems | 19 | Known-from-a-view in several vocabularies, direction, transport obstruction, reversibility, and that the structure can be generic. |
| `PredictedBridges.lean` | Predictions P1, P2, P4 of the model of mathematics | Created bridges (P1, P2 weak); analogy (P4) | 12 | See `model-of-math/predictions.md`. |
| `PredictedUntested.lean` | Predictions P3 and P5 | Created bridge (P3, weak); analogy (P5) | 6 | See `model-of-math/predictions.md`. |
| `CostModelSeparation.lean` | Schönhage SMMs and multitape Turing machines, integer multiplication | Analogy with proved separating fact | 10 | Toy cost models only. Does not formalize SMMs, Turing machines or the cited bounds. See `notes/cost-model-separation.md`. |
| `Prereg001Graph.lean` | Preregistration 001: N01, N02, N03, N05, N10 | Test results | 45 | See `model-of-math/preregistration-001-results.md`. |
| `Prereg001Other.lean` | Preregistration 001: N04, N06, N07, N08, N09 | Test results | 31 | See `model-of-math/preregistration-001-results.md`. |

`FrontierB.lean` and `AssumedLinks.lean` are umbrella modules with no theorems. `frontier2_check.py` covers the three `FrontierB*` files and `assumed_check.py` the seven `Assumed*` files. `All.lean` imports every module. No names clashed and nothing was renamed.

### Notes on scope

- **ReadoutHistory**: gfy-proofs defines no probability distribution. The uniform choice over histories, and the Boolean form of the ratio readout, are Grok Bot's additions.
- **Routing** (`ShortestRoute`, `ShortestRouteBlockers`, `UnifiedRoute`): only leaf counts are tracked. Move costs, blockers, tolls and the doubling move X are extensions by Grok Bot. These files use Mathlib but no gln definition.
- **FanForestKnowsAt**: gfy-proofs has no Lean model of the live graph, so Grok Bot wrote a minimal one from the paper. Per-address records and their placement in the plane are Grok Bot's choices. `KnowsAt` is general enough to fit many systems.
- **ReturnDuality**: the §05 lane swap matches `dualP` and s ↦ 1 − s only through an encoding Grok Bot chose. `IsFunctionalEquation` itself is not imported.
- **ClassicalShadows**: the paper has no probability or measurement. The result shows that its signed-lane arithmetic can carry the Pauli estimator, not that the estimator comes from the shadow operators.
- **ComparatorModel**: the paper cites `shadow_control_ledger.md` for this construction, and that file was not available. The pairing rule, token shape, placement of unmatched holds and treatment of unmatched right tokens are assumptions by Grok Bot. Its only contact with gln is through `KnowsAt`.
- **FrontierTriple**: covers one fan's counting identity. It does not connect Theorem 1 or the increment of two leaves to gln, and says nothing about functoriality.
- **FrontierMultOne**: `MultiplicityOne.lean` was too large to build, so its local pieces are transcribed or simplified, and `StrongMultiplicityOneLaw` is used only as a hypothesis.

- **ComparatorReverse**: no claim in the paper refutes a choice in `ComparatorModel`. The paper forces the unmatched hold onto the left token, requires tokens to be fans and the chosen exit to be returned, and its printed checks require reduced fractions. Pairing order, the fate of unmatched right tokens, D versus T and other details are free. Reading the 49 pairs as {0..6}² is Grok Bot's inference. The ledger was not found.
- **FrontierBIncrement**: weighting D and T and summing over words is Grok Bot's construction. Nothing connects T to automorphic functoriality.
- **FrontierBUnique**: the probes (2ⁿ, 3ⁿ, 5ⁿ) are Grok Bot's. gln's lemmas concern power sums of roots, and no Sturm bound for modular forms was found in gln. The Sturm bound cited is Mathlib's.
- **FrontierBTiling**: encoding a packet as a one-leg tensor and reading gln's bits as D and T are Grok Bot's choices. `glue` and `ClosedArrays.lean` were read but not applied.
- **Assumed\*** files: each header lists Grok Bot's modeling choices. Results about gln files that were not imported (`LocalDoublingIntegral`, `St_dbl`, `Links.bond`, the theta kernel, `EffectiveCertificate`) hold only for Grok Bot's simplified models. Forest results inherit the choices of `FanForestKnowsAt`.

## Model of mathematics

`model-of-math/` holds a graph of the labeled links (`graph.json`), the hand-coded features, and `fit_model.py`, which scores the candidate law "a connection exists where a shared factor-through structure exists" and a refined law, with leave-one-out checks. With 21 edges the proposed law scores 12/21 and the refined law 20/21; the refined law partly restates how the analogy label was defined. `book-summary.md` is Grok Bot's short summary of the inference chapters of Gershenfeld's *The Nature of Mathematical Modeling*; the book itself is not included.

`model-of-math/law-L2.md` defines a revised law L2, `blind-coding/` and `oos/` hold the blind-coding and out-of-sample checks of L1, and `preregistration-001-results.md` reports the preregistered batch.

## Why gln is documented and not vendored

gln is pinned by commit in `gln-deps.json` and is not copied into this repository.

- The whole of gln is about 1.9 GB.
- The 532 modules actually needed are only about 4.3 MB, but vendoring them would mean maintaining a fork of gln's build setup, including its per-library Lean options, and adding a Lake project to a repository that deliberately avoids Mathlib.
- Building against the real pinned checkout keeps the evidence tied to the same gln source that was independently checked, and Mathlib has to be downloaded either way.

The cost is that a build needs network access to gln and Mathlib.

## Attribution

A few short definitions are copied or transcribed from gln (`inverseTranspose` and `dual` in `ReturnDuality.lean`, and transcriptions in `FrontierMultOne.lean`), and `AssumedBond`, `AssumedCert`, `AssumedDoubling` and `AssumedProduct` contain simplified models of gln definitions. gln is licensed under Apache-2.0; see `LICENSE-gln-Apache-2.0.txt`.

`leakNum` and `leakDen` in `ClassicalShadows.lean` are copied from `lean/SignedCancel.lean` of NGC-Quantum-CUDA (commit 7e4fdb4), a private repository.

## Layout

- `*.lean`: the bridges and `All.lean`
- `build_all.sh`, `compile*.sh`: build scripts
- `*_check*.py`, `comparator_reverse.py`: independent Python checks
- `notes/`: detailed notes for the newer bridges
- `results/`: recorded output
- `gln-deps.json`: pinned revisions and imported gln modules
