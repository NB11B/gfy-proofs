# GFY Proofs

**Algebra, geometry, logarithms, and recursive/fractal structures are not separate islands of math—they are built from the same four elementary behaviors.**

This repository formally verifies that idea inside the **Lean 4.37.1** kernel (zero Mathlib, zero `sorry`, reproducible from a clean clone). It starts from four simple local moves on a live graph—**Double (`D`)**, **Triple (`T`)**, **Bond (`B`)**, and **Return (`R`)**—and shows how those same four behaviors generate and connect 60/60 classes of the MSC 2020 mathematical taxonomy and cross-domain bridges across algebra, geometry, discrete calculus, physics, and recursion.

![DTBR Unified Genesis Atlas v2](shadows-gen2-successor/dtbr_unified_genesis_atlas_v2.png)

---

## The Core Idea: Four Behaviors, One Spine

Instead of starting with a pocket calculator full of unrelated buttons (`+`, `×`, `log`, `sin`, `√`), this project builds from the ground up using the **four shadow operators**:

| Move | Local Action | What It Builds |
| :--- | :--- | :--- |
| **`D` (Double)** | Open a binary fan at a live leaf, recording its fresh children | Binary splitting, doubling, powers of 2 |
| **`T` (Triple)** | Open a ternary fan at a live leaf, recording its fresh children | Ternary splitting, shortest integer recipes |
| **`B` (Bond)** | Hold specific live endpoints together under an owner without merging them | Grouping, addition, dependencies, conservation |
| **`R` (Return)** | Close a recorded fan and release its bonds (only if terminal and unheld) | Exact reversal, unwinding, cancellation, stopping |

In `gfy-proofs`, those four behaviors are tracked simultaneously across **four synchronized lanes**:
1. **Algebra** — sums, products, quotients, groups, Lie brackets, rings
2. **Geometry** — fans, simplicial chains, curvature defects, Euler characteristics
3. **Log-Scale / Divisibility** — ratios, primes, CRT/RNS residues, bit-cost bounds
4. **Recursion / Conservation ($\Omega$)** — exact return, nilpotency ($d^2 = 0$), invariants, fractal self-similarity

When a proof in **electromagnetism** ($\mathrm{div}(\mathrm{curl}) = 0$, `MSC 78`) and a proof in **algebraic topology** ($d^2 = 0$, `MSC 55`)—or a **Fibonacci/Lucas recurrence** (`MinedFam20`) and a **Minkowski Lorentz boost** (`MSC 83`)—compile down to the same kernel proof shape, the repository locks them together as a verified bridge.

---

## How This Connects to Recent Work

Three threads come together at the root of this repository:

* **Shadow Operators & First-Principles Ontology (Bocker, 2026):** *An Ontology of Math from First Principles* (Shadow Grammar Project, Revision 04) establishes how `D`, `T`, `B`, and `R` construct signed integers, rational arithmetic, exact input restoration, and certified enclosures for $e$ without assuming arithmetic as a primitive.
* **All Elementary Functions from One Operator (Odrzywołek, 2026):** In *All elementary functions from a single operator* (`arXiv:2603.21852v2`), Andrzej Odrzywołek showed that a single binary continuous operator—$\mathrm{eml}(x, y) = \exp(x) - \ln(y)$ paired with the constant $1$—reconstructs the entire 36-element scientific-calculator repertoire (arithmetic, roots, constants like $e, \pi, i$, trig, hyperbolic, and inverse functions) as uniform binary trees. That 36-entry repertoire is the benchmark catalog used by the Shadow Grammar Project.
* **Iterated Theta Lifts / Related Context (Alpöge, 2026):** Levent Alpöge's 2026 note (*Note on the Riemann hypothesis*, discussing iterated theta lifts) is acknowledged as related work in the same spirit of revealing unexpected structural bridges across mathematical domains—not as a logical premise of the proofs verified here.

---

## What the Verified Spine Demonstrates

* **418 / 418** Lean 4.37.1 modules build cold from an empty directory (`./build_all.sh`, zero Mathlib, `REMAINING=0`).
* **Single root-to-apex entry point (Stages 1–10):** **`GrandApexCapstone12.lean`** unifies `GrandApexCapstone11` + **`Stage10SuperCapstone2`** (full constructive **`DPLL ≤ Res ≤ CP`** p-simulation via `CPProofP.divRound 2`, linking `peb1CNF`, `peb2CNF`, `pebPyrCNF h`, and `phpCNF 2` directly into Cutting Planes), with **29/29** live `#print axioms` checks in `./build_all.sh`.
* **Stage 10 (DPLL, Cutting Planes & `Res ≤ CP` — `Stage10SuperCapstone2.lean`):** **`Stage10DPLLTreeEquiv.lean`**, **`Stage10CuttingPlanesPHP.lean`**, **`Stage10CPConstructive.lean`**, and **`Stage10ResToCP.lean`** (`clauseToIneq_sat_iff`, `cpP_drop_dup` via `divRound 2`, `cpP_weak_step`, `cpP_resolve_step`, `resProof_to_cpProofP`, `dpll_to_cp_refutation`).
* **Stage 8 (DAG Pebbling, Exact Tightness, Bennett Reversibility & 2D Grid — `Stage8SuperCapstone4.lean` + `Stage8Grid2Row.lean`):** **`Stage8DAGPebbling.lean`**, **`Stage8PyramidBounds.lean`**, **`Stage8PyramidTightness.lean`** (exact height-`h` pyramid `h + 1`), **`Stage8ReversiblePebbling.lean`** (Bennett line `2^k` in `k + 2`), **`Stage8ReversibleExactAndPyramidSep.lean`** (exact `3^k` steps & reversible pyramid `S = 2h + 1`), **`Stage8ClosedFormAndGrid.lean`** (closed form `3 * revPyrSteps h + 1 = 4^(h+1)`, atomic 1-pebble separation, 2D grid `n ∈ {2, 4, 8, 16}`), and **`Stage8Grid2Row.lean`** (valid sliding 2-row 3-pebble trace for all `n`).
* **Stage 7 (ROBP, Nechiporuk, & Randomized ROBP — `Stage7SuperCapstone.lean`):** **`Stage7ROBPReduction.lean`** (inherits `EQ_k`, `IP2_k`, `DISJ_k` lower bounds for `SplitROBP k W`, exact `k ≤ w` log-space bound across `k ∈ {2, 4, 8}`), **`Stage7NechiporukAndRandROBP.lean`** (pure-`Nat` Nechiporuk product bound `∏ c_i ≤ 2^(∑ s_i)` + Yao randomized ROBP width & bounded-error lower bounds), and **`Stage7Nechiporuk2BlockWitness.lean`** (concrete 2-block `IP2_k` collision witness for `k ∈ {2, 4}`).
* **5,186 / 5,186** verified equations in the canonical ledger (`shadows-gen2-successor/equations_db_v23.jsonl`).
* **60 / 60** theorem-bearing two-digit MSC 2020 classes (`03`–`94`) unified in `MSC60SuperCapstone.lean` **and** bridged into `DTBRCore.VerifiedStratum` via **`Stage4MetaInterfaces.lean`** + **`Stage4MSC30BridgeSweep.lean`**.
* **203** total typed `DTBRCore.VerifiedStratum` instances unified in **`SuperGrandCapstone203.lean`** (`143` historical spine strata + **`30`** Stage 3 cross-domain strata + **`30`** Stage 4 MSC 2020 sweep strata), closed on the **7 primitive interfaces + 1 `AndStratum` combinator** (`Stage4FullSpineBasis.lean`, zero 8th primitive needed).
* **Stage 5 (`#SAT` & Randomized `IP2_k` Lower Bounds — `Stage5SuperCapstone10.lean`):** unifies all **10 modules** — exact `#SAT` conservation & inclusion-exclusion, general encoder pigeonhole collision, Shannon expansion (`n ∈ {1, 2, 4, 8}`), parity-cut OBDD collision, semantic `EQ_k` & `IP2_k` lower bounds, exact integer Lindsey's Lemma, monochromatic & $\varepsilon$-biased rectangle bounds, bounded-error $\Omega(k)$ cover lower bound (`k ∈ {4, 8, 12}`), and exact `k = 2` tightness (`area = 4 = 2^2`, `M* = 6`).
* **Stage 6 (Distributional Lower-Bound Harness — `Stage6SuperCapstone.lean`):** pure-`Int` **Yao's Minimax** (`Stage6YaoMinimax.lean`: `yao_ip2_randomized_lb`) and **Set Disjointness `DISJ_k`** (`Stage6SetDisjointness.lean`: fooling-set lower bound across **`k ∈ {2, 4, 8}`**, `n ∈ {4, 8, 16}`).
* **Formal autonomy & queue scheduler:** `Stage4ReceiptController.lean` (**64 / 64** Python↔Lean parity) and **`Stage4QueueScheduler.lean`** (**36 / 36** multi-step parity, bounded-budget `List Receipt` scheduler proving `promoted ≤ budget`, zero quarantined promoted, and exact bucket conservation).
* **Zero custom axioms:** all **29** live capstone audits in `./build_all.sh` resolve strictly to `[propext, Classical.choice, Quot.sound]`, with `zero_budget_promotes_none`, `bennett_sweep_2_4_8_16`, `rev_pyramid_sweep_2_4_8_16`, `grid_sweep_2_4_8_16`, `width_size_sweep_2_4_8_16`, `peb_width_keyVol_sweep_1_2_4_8`, `wres_derivation_uses_axiom_le_w`, `php_sweep_1_2_3_4`, and `php_cp_sweep_2_4_8_16` using zero axioms.
* **Automated structural discovery:** a Lean 4 kernel `Expr` Weisfeiler–Lehman (WL) color proposer mines cross-domain proof shapes directly from compiled `.olean` terms—including a `17 × 17` bridge-to-bridge second-order WL scan.
* **Latest Release:** [`v10.1.0-stage10-res-to-cp-1671`](https://github.com/NB11B/gfy-proofs/releases/tag/v10.1.0-stage10-res-to-cp-1671) · Manifest: `shadows-gen2-successor/GLOBAL-MANIFEST-1671.json` (`1,671 / 1,671` SHA-256 verified).

---

## Build & Verify Yourself

You only need **Lean 4.37.1** (pinned in [`lean-toolchain`](lean-toolchain)) and **Python 3.10+**.

```bash
git clone https://github.com/NB11B/gfy-proofs.git
cd gfy-proofs
chmod +x build_all.sh
./build_all.sh
```

`build_all.sh` compiles `DTBRCore`, all spine/mined/MSC-60/Stage-3/Stage-4 modules from an empty `.olean` directory, and prints the live `#print axioms` audit for both `SuperGrandCapstone203` and `MSC60SuperCapstone`. See [`BUILD.md`](BUILD.md) for details.

---

## Key Entry Points

| Path | What It Is |
| :--- | :--- |
| `formal-math/dtbr_core_spine/DTBRCore.lean` | Single zero-Mathlib root kernel (`DTBR4`, `Comp`, `Iter`, `Conj`, `VerifiedStratum`) |
| `shadows-gen2-successor/staging_post5k_hunt/MSC60SuperCapstone.lean` | Unified import audit of all **60 / 60** MSC 2020 classes |
| `shadows-gen2-successor/staging_stage3/SuperGrandCapstone203.lean` | Single unified audit of **203** `VerifiedStratum` instances (`143` historical + `30` Stage 3 + `30` Stage 4) + all **60 / 60** bridged MSC 2020 classes |
| `shadows-gen2-successor/staging_stage3/Stage4MetaInterfaces.lean` | 4 parametric `DTBRCore` meta-interfaces (`ExactCancel`, `LinearBalance`, `QuadNorm`, `ShiftFold`) compressing Stage 3 bridges |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone12.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–10** incl. **`DPLL ≤ Res ≤ CP`** (`GrandApexCapstone11` + `Stage10SuperCapstone2`) |
| `shadows-gen2-successor/staging_stage3/Stage10SuperCapstone2.lean` | Unified audit of all **4 Stage 10** modules (incl. constructive `Res ≤ CP` simulation) |
| `shadows-gen2-successor/staging_stage3/Stage10ResToCP.lean` | Constructive `Res ≤ CP` p-simulation via `divRound 2` (`peb1`, `peb2`, `pebPyr h`, `php2`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone11.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–10** (`GrandApexCapstone10` + `Stage10SuperCapstone`) |
| `shadows-gen2-successor/staging_stage3/Stage10SuperCapstone.lean` | Unified audit of all **3 Stage 10** modules (DPLL, Cutting Planes, constructive `PHP_{n+1}^n` refutation) |
| `shadows-gen2-successor/staging_stage3/Stage10CPConstructive.lean` | `cp_divRound_2x_ge_1`, `CPProofE`, constructive `CPProofE (phpCPIneqs n) ⟨[], 1⟩` for all `n` |
| `shadows-gen2-successor/staging_stage3/Stage10CuttingPlanesPHP.lean` | Pure-`Int` `CPProof`, Chvátal–Gomory `divRound`, `php_cp_unsat_all_n`, `2n + 1` sweep (`n ∈ {2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/Stage10DPLLTreeEquiv.lean` | Pure-`Nat` `DPLLRefut`, `dpll_refut_unsat`, `dpll_implies_resProof`, 5-node `peb1CNF` witness |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone10.lean` | Manifest-safe root-to-apex audit sealing **Stages 1–9** (`GrandApexCapstone9` + `Stage9SuperCapstone4`) |
| `shadows-gen2-successor/staging_stage3/Stage9SuperCapstone4.lean` | Final **Stage 9** closure (exact `PHP_2^3` width `= 2`, exact `pebPyrCNF h` width `= 3` for all `h ≥ 1`) |
| `shadows-gen2-successor/staging_stage3/Stage9ExactWidthClosure.lean` | Explicit width-2 `phpCNF 2` refutation, parametric width-3 `pebPyrCNF h` refutation (`∀ h ≥ 1`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone9.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–9** incl. general `phpCNF n` & `pebPyrCNF h` width LBs |
| `shadows-gen2-successor/staging_stage3/Stage9SuperCapstone3.lean` | Unified audit of **Stage 9** (incl. general `phpCNF n` unsat, width-`(n-1)` LB, `pebPyrCNF h` width-2 LB) |
| `shadows-gen2-successor/staging_stage3/Stage9PHPGeneralAndPebPyr.lean` | General `php_general_unsat`, `php_no_width_pred_refutation` (`n ≥ 3`), `pebPyr_no_width2_refutation` (`h ≥ 1`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone8.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–9** incl. semantic `¬ WResProof peb2CNF 2 []` & `PHP_{2^k+1}^{2^k}` |
| `shadows-gen2-successor/staging_stage3/Stage9SuperCapstone2.lean` | Unified audit of **Stage 9** (Resolution, `Peb_2` exact width `= 3`, `PHP_{2^k+1}^{2^k}` via Stage 5) |
| `shadows-gen2-successor/staging_stage3/Stage9AtseriasDalmauPeb2.lean` | General `no_wres_of_sat_filtered`, semantic `¬ WResProof peb2CNF 2 []`, exact `Peb_2` width `= 3` |
| `shadows-gen2-successor/staging_stage3/Stage9PigeonholeCNF.lean` | `PHP_{n+1}^n` CNF reusing Stage 5 `encoder_collision_of_gt_keyVol` (`n ∈ {1, 2, 3, 4}`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone7.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–9** (`GrandApexCapstone6` + `Stage9SuperCapstone`) |
| `shadows-gen2-successor/staging_stage3/Stage9SuperCapstone.lean` | Unified audit of multi-row 2D grid & **Stage 9** propositional Resolution (`Peb_1`, `Peb_2`, BSW) |
| `shadows-gen2-successor/staging_stage3/Stage9PebblingWidthLB.lean` | `WResProof`, exact width-3 `Peb_2` refutation, apex axiom blocked at width 2, BSW halving lemma |
| `shadows-gen2-successor/staging_stage3/Stage9ResolutionEntry.lean` | Pure-`Nat` Resolution (`resolve_sound`, `res_refutation_unsat`), `pebAxiom`, `Peb_1` refutation, width-to-size envelope |
| `shadows-gen2-successor/staging_stage3/Stage8Grid2Row.lean` | Valid sliding 2-row 3-pebble trace on `gridPreds` for all `n` (`n ∈ {2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone6.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–8** incl. closed form & 2D grid DAG (`GrandApexCapstone5` + `Stage8SuperCapstone4`) |
| `shadows-gen2-successor/staging_stage3/Stage8SuperCapstone4.lean` | Unified audit of all **6 Stage 8** modules (incl. closed form `3·T(h)+1 = 4^(h+1)`, atomic sep, 2D grid) |
| `shadows-gen2-successor/staging_stage3/Stage8ClosedFormAndGrid.lean` | Closed form `3·revPyrSteps h + 1 = 4^(h+1)`, atomic 1-pebble sep, and 2D grid DAG (`n ∈ {2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone5.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–8** incl. exact Bennett `3^k` steps & reversible pyramid (`GrandApexCapstone4` + `Stage8SuperCapstone3`) |
| `shadows-gen2-successor/staging_stage3/Stage8SuperCapstone3.lean` | Unified audit of all **5 Stage 8** modules (incl. reversible pyramid `S = 2h + 1`, `T(h+1) = 4T(h) + 1`) |
| `shadows-gen2-successor/staging_stage3/Stage8ReversibleExactAndPyramidSep.lean` | Exact `countRealSteps = 3^k` for `bennettLineTrace`, uncompute overhead lemma, reversible pyramid `h + 1 < 2h + 1 < V(h)` (`h ∈ {2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone4.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–8** incl. exact pyramid tightness & Bennett reversible pebbling (`GrandApexCapstone3` + `Stage8SuperCapstone2`) |
| `shadows-gen2-successor/staging_stage3/Stage8SuperCapstone2.lean` | Unified audit of all **4 Stage 8** modules (DAG pebbling, pyramid bounds, exact tightness `h + 1`, Bennett reversible `k + 2`) |
| `shadows-gen2-successor/staging_stage3/Stage8PyramidTightness.lean` | Exact height-`h` pyramid tightness trace (`maxPebbles = pyramidMinPebbles h = h + 1`, `h ∈ {0, 1, 2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/Stage8ReversiblePebbling.lean` | Reversible (Bennett) line-DAG pebbling (`2^k` in `k + 2` space vs. `2^k + 1` naive reversible, `k ∈ {2, 4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone3.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–8** (`GrandApexCapstone2` + `Stage8SuperCapstone`) |
| `shadows-gen2-successor/staging_stage3/Stage8SuperCapstone.lean` | Unified audit of **Stage 8** (DAG pebbling, 2-pebble line DAG, pyramid `h + 1`, cubic `S · T`) |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone2.lean` | Manifest-safe root-to-apex audit unifying **Stages 1–7** (`GrandApexCapstone` + `Stage7SuperCapstone`) |
| `shadows-gen2-successor/staging_stage3/Stage7SuperCapstone.lean` | Unified audit of all **3 Stage 7** modules (ROBP, Nechiporuk, randomized ROBP, 2-block `IP2_k`) |
| `shadows-gen2-successor/staging_stage3/Stage7ROBPReduction.lean` | ROBP communication-to-space reduction (`EQ_k`, `IP2_k`, `DISJ_k`, `k ≤ w` across `k ∈ {2, 4, 8}`) |
| `shadows-gen2-successor/staging_stage3/Stage7NechiporukAndRandROBP.lean` | Pure-`Nat` Nechiporuk product bound (`∏ c_i ≤ 2^(∑ s_i)`) & randomized ROBP width LBs |
| `shadows-gen2-successor/staging_stage3/GrandApexCapstone.lean` | Single root-to-apex audit unifying Stages 1–6 (`203` strata, `60/60` MSC, `7+And` basis, queue scheduler, `#SAT`/`IP2_k`/Yao/`DISJ_k`) |
| `shadows-gen2-successor/staging_stage3/Stage6SuperCapstone.lean` | Unified Stage 5 + Stage 6 audit (`Stage5SuperCapstone10`, `Stage6YaoMinimax`, `Stage6SetDisjointness`) |
| `shadows-gen2-successor/staging_stage3/Stage6YaoMinimax.lean` | Pure-`Int` Yao's Minimax distributional averaging lemma & randomized `IP2_k` lower bound |
| `shadows-gen2-successor/staging_stage3/Stage6SetDisjointness.lean` | Canonical `DISJ_k` fooling-set lower bound across `k ∈ {2, 4, 8}` (`n ∈ {4, 8, 16}`) |
| `shadows-gen2-successor/staging_stage3/Stage5SuperCapstone10.lean` | Unified audit of all **10 Stage 5** modules (`#SAT` through `k = 2` tightness) |
| `shadows-gen2-successor/staging_stage3/Stage5IP2TightnessK2.lean` | Exact `k = 2` tightness witness (`area = 4 = 2^2`, min cover `M* = 6`, `sumArea = 18`) |
| `shadows-gen2-successor/staging_stage3/Stage5SuperCapstone8.lean` | Unified audit of all **8 Stage 5** modules (incl. Lindsey's Lemma & rectangle bounds) |
| `shadows-gen2-successor/staging_stage3/Stage5LindseyLemma.lean` | Exact pure-`Int` Lindsey's Lemma: `(rectSum A B)² ≤ |A| · |B| · 2^k` |
| `shadows-gen2-successor/staging_stage3/Stage5RectangleBounds.lean` | Monochromatic & `ε`-biased rectangle size bounds (`p² · |A| · |B| ≤ q² · 2^k`) |
| `shadows-gen2-successor/staging_stage3/Stage5SemanticIndistinguishability.lean` | Parity semantic impossibility & half-cut `EQ_k` fooling-set lower bound (`k ∈ {1, 2, 4}`) |
| `shadows-gen2-successor/staging_stage3/Stage5InclusionPigeonholeShannon.lean` | Exact `#SAT` inclusion-exclusion, general encoder pigeonhole collision, Shannon expansion (`n ∈ {1, 2, 4, 8}`) |
| `shadows-gen2-successor/staging_stage3/Stage4FullSpineBasis.lean` | Final **7 primitive + `AndStratum`** full-spine basis (`fullSpineBasisReps.length = 70`, zero 8th primitive) |
| `shadows-gen2-successor/staging_stage3/Stage4Closure30.lean` | Closed **30 / 30** Stage 3 strata on the `5 + 1` meta-interface basis |
| `shadows-gen2-successor/staging_stage3/Stage4QueueScheduler.lean` | Bounded-budget `List Receipt` scheduler (soundness, termination, bucket conservation) |
| `shadows-gen2-successor/staging_stage3/stage3_wl_corpus297_scan.py` | Deterministic `237 × 60` kernel-`Expr` WL-color cross-corpus proposer |
| `shadows-gen2-successor/staging_post5k_hunt/test_post5k_gates_poisoned.py` | `7 / 7` poisoned-candidate regression suite (axiom taint, alpha-equiv, skeleton clone, weak mutation) |
| `shadows-gen2-successor/equations_db_v23.jsonl` | Canonical `5,186`-equation verified ledger |
| `Map.json` & `build_shadow_matrix.py` | Clean shadow-matrix reference data and generator |

---

## License

Released under **GPL-3.0-only** — see [`LICENSE`](LICENSE) and [`CITATION.cff`](CITATION.cff).
