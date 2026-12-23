# GFY Proofs (*Go Find Your Proofs*)

> A self-contained, machine-checked library of mathematics and exact physics invariants—built from first principles in **Lean 4.37.1** with **zero Mathlib**, **zero approximations**, and **zero hand-waving**.

![DTBR Unified Genesis Atlas v2](shadows-gen2-successor/dtbr_unified_genesis_atlas_v2.png)

---

## What Is This Repo in Plain English?

Most formal math libraries import millions of lines of pre-built machinery before proving a single new theorem. **GFY Proofs** does the opposite: it starts from a single tiny 4-coordinate object (`DTBRCore.DTBR4` over exact integers $\mathbb{Z}^4$) and a handful of composition rules (`Comp`, `Iter`, `Conj`, `foldOps`), and builds upward—**one computer-checked proof at a time**.

Every single claim in this repository has to survive three independent checks before it is accepted:

1. **Lean 4.37.1 Kernel Verification:** Zero `Mathlib`, zero `sorry`, zero `native_decide`, zero floating-point numbers, and `#print axioms` restricted strictly to Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Dual-Hash Duplicate & Clone Rejection:** Every theorem is hashed in the Lean kernel as both a **De Bruijn expression** (catching renamed variables and reworded prose) and a **literal-stripped proof skeleton** (catching rescaled template clones).
3. **Adversarial Mutation Controls (`rc=1`):** Every verified invariant is paired with a deliberately broken version (a flipped sign, a dropped hypothesis, or a leaking conservation law). If Lean *doesn't* reject the broken version, the real theorem is rejected too.

---

## The Theory Behind It

The core hypothesis is simple: **distant branches of math and physics often share the exact same underlying structural skeleton.**

By encoding operators over `DTBR4` and tracking four synchronized lanes—**algebra**, **geometry**, **log-scale/divisibility**, and **recursion/conservation (`Ω`)**—we can:

- Build the standard foundations of mathematics from scratch inside one dependency graph (`DTBRCore` → adapters → cross-domain seams → capstones).
- Cover **all 60 theorem-bearing two-digit classes of the MSC 2020 taxonomy (`03`–`94`)**, from mathematical logic and number theory to algebraic topology, symplectic mechanics, discrete Maxwell electromagnetism, Pauli/Clifford quantum algebra, Ising statistical mechanics, and Minkowski relativity.
- Run a **Weisfeiler–Lehman (WL) kernel `Expr` color proposer** across hundreds of compiled `.olean` modules to surface surprising *structural* bridges automatically—even when two theorems share no domain labels at all.

For example, the WL-color scanner discovered—purely from normalized kernel proof shapes—that:

- **Discrete Maxwell $\operatorname{div}(\operatorname{curl}) = 0$ (`MSC 78`)** is literally an instance of **simplicial chain-complex nilpotency $d^2 = 0$ (`MSC 55`)**.
- **2-plaquette Stokes edge cancellation (`MSC 58`)**, **zero-sum sample residuals (`MSC 62`)**, and **Kirchhoff network current conservation (`MSC 76`)** share the exact same zero-sum balance law.
- **Fibonacci/Lucas recurrences (`MinedFam20`)** sit directly on the discrete **Minkowski Lorentz hyperbola (`MSC 83`)** under a Pell-5 boost ($L^2 - 5F^2 = 4$).
- **2-point Walsh–Hadamard Parseval energy (`MSC 42`)** and **Cauchy–Schwarz (`MinedFam85`)** unify directly under exact orthogonal energy doubling.

---

## Current Verified State

- **Latest Release Tag:** [`v4.2.0-stage3-cross-corpus-1536`](https://github.com/NB11B/gfy-proofs/releases/tag/v4.2.0-stage3-cross-corpus-1536)
- **Cold Fresh-Clone Build:** **`333 / 333`** standalone zero-Mathlib Lean 4.37.1 modules compile cleanly from scratch in ~46 seconds (`REMAINING=0`).
- **Equation Ledger:** **`5,186 / 5,186`** verified equations (`shadows-gen2-successor/equations_db_v23.jsonl`).
- **MSC 2020 Coverage:** **`60 / 60`** theorem-bearing classes (`03`–`94`, unified in `MSC60SuperCapstone.lean`).
- **Stage 3 Cross-Cluster Bridges:** **`9 / 9`** verified bridge modules uniting **`17`** typed `DTBRCore.VerifiedStratum` instances (`Stage3SuperCapstone17.lean`), with **`20 / 20`** sharp mutation controls rejected (`rc=1`).
- **Immutable Manifest:** `shadows-gen2-successor/GLOBAL-MANIFEST-1536.json` (`1,536 / 1,536` SHA-256 verified).
- **Hygiene:** Zero local username or dev-environment path references in the working tree; includes `Map.json` and `build_shadow_matrix.py`.

---

## Build & Verify Yourself

You only need **Lean 4.37.1** (pinned in [`lean-toolchain`](lean-toolchain)) and **Python 3.10+**.

```bash
git clone https://github.com/NB11B/gfy-proofs.git
cd gfy-proofs
chmod +x build_all.sh
./build_all.sh
```

`build_all.sh` compiles `DTBRCore`, all spine/mined/MSC-60/Stage-3 modules from an empty `.olean` directory, and prints the live `#print axioms` audit for both `Stage3SuperCapstone17` and `MSC60SuperCapstone`. See [`BUILD.md`](BUILD.md) for details.

---

## Key Entry Points

| Path | What It Is |
| :--- | :--- |
| `formal-math/dtbr_core_spine/DTBRCore.lean` | Single zero-Mathlib root kernel (`DTBR4`, `Comp`, `Iter`, `Conj`, `VerifiedStratum`) |
| `shadows-gen2-successor/staging_post5k_hunt/MSC60SuperCapstone.lean` | Unified import audit of all **60 / 60** MSC 2020 classes |
| `shadows-gen2-successor/staging_stage3/Stage3SuperCapstone17.lean` | Unified capstone of **9** cross-cluster bridges (**17** `VerifiedStratum` instances) |
| `shadows-gen2-successor/staging_stage3/stage3_wl_corpus297_scan.py` | Deterministic `237 × 60` kernel-`Expr` WL-color cross-corpus proposer |
| `shadows-gen2-successor/staging_post5k_hunt/test_post5k_gates_poisoned.py` | `7 / 7` poisoned-candidate regression suite (axiom taint, alpha-equiv, skeleton clone, weak mutation) |
| `shadows-gen2-successor/equations_db_v23.jsonl` | Canonical `5,186`-equation verified ledger |
| `Map.json` & `build_shadow_matrix.py` | Clean shadow-matrix reference data and generator |

---

## License

Released under **GPL-3.0-only** — see [`LICENSE`](LICENSE) and [`CITATION.cff`](CITATION.cff).
