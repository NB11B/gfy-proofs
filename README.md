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

* **344 / 344** Lean 4.37.1 modules build cold from an empty directory (`./build_all.sh`, zero Mathlib, `REMAINING=0`).
* **5,186 / 5,186** verified equations in the canonical ledger (`shadows-gen2-successor/equations_db_v23.jsonl`).
* **60 / 60** theorem-bearing two-digit MSC 2020 classes (`03`–`94`) unified in `MSC60SuperCapstone.lean`.
* **168** total typed `DTBRCore.VerifiedStratum` instances unified in **`SuperGrandCapstone168.lean`** (`143` historical spine strata + **`25`** Stage 3 cross-domain strata across **17** bridge modules, **61** audited bridge theorems, **37 / 37** adversarial mutation controls rejected at `rc=1`).
* **Zero custom axioms:** every capstone audits strictly to `[propext, Classical.choice, Quot.sound]`.
* **Automated structural discovery:** a Lean 4 kernel `Expr` Weisfeiler–Lehman (WL) color proposer mines cross-domain proof shapes directly from compiled `.olean` terms—surfacing bridges even when two theorems share zero domain labels.
* **Latest Release:** [`v4.4.0-grand-capstone168-1549`](https://github.com/NB11B/gfy-proofs/releases/tag/v4.4.0-grand-capstone168-1549) · Manifest: `shadows-gen2-successor/GLOBAL-MANIFEST-1549.json` (`1,549 / 1,549` SHA-256 verified).

---

## Build & Verify Yourself

You only need **Lean 4.37.1** (pinned in [`lean-toolchain`](lean-toolchain)) and **Python 3.10+**.

```bash
git clone https://github.com/NB11B/gfy-proofs.git
cd gfy-proofs
chmod +x build_all.sh
./build_all.sh
```

`build_all.sh` compiles `DTBRCore`, all spine/mined/MSC-60/Stage-3 modules from an empty `.olean` directory, and prints the live `#print axioms` audit for both `Stage3SuperCapstone21` and `MSC60SuperCapstone`. See [`BUILD.md`](BUILD.md) for details.

---

## Key Entry Points

| Path | What It Is |
| :--- | :--- |
| `formal-math/dtbr_core_spine/DTBRCore.lean` | Single zero-Mathlib root kernel (`DTBR4`, `Comp`, `Iter`, `Conj`, `VerifiedStratum`) |
| `shadows-gen2-successor/staging_post5k_hunt/MSC60SuperCapstone.lean` | Unified import audit of all **60 / 60** MSC 2020 classes |
| `shadows-gen2-successor/staging_stage3/SuperGrandCapstone168.lean` | Single unified audit of **168** `VerifiedStratum` instances (`143` historical + `25` Stage 3) + all **60 / 60** MSC 2020 classes |
| `shadows-gen2-successor/staging_stage3/stage3_wl_corpus297_scan.py` | Deterministic `237 × 60` kernel-`Expr` WL-color cross-corpus proposer |
| `shadows-gen2-successor/staging_post5k_hunt/test_post5k_gates_poisoned.py` | `7 / 7` poisoned-candidate regression suite (axiom taint, alpha-equiv, skeleton clone, weak mutation) |
| `shadows-gen2-successor/equations_db_v23.jsonl` | Canonical `5,186`-equation verified ledger |
| `Map.json` & `build_shadow_matrix.py` | Clean shadow-matrix reference data and generator |

---

## License

Released under **GPL-3.0-only** — see [`LICENSE`](LICENSE) and [`CITATION.cff`](CITATION.cff).
