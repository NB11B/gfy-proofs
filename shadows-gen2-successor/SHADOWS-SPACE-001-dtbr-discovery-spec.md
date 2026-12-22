# SHADOWS-SPACE-001 — Work Package 6.3 Spec: Deterministic DTBR Gap-Fill Discovery Loop (Tetrahedral/Barycentric → Lean 4)

## 1. Purpose & Pipeline

Work Package 6.3 implements the minimal end-to-end **deterministic mathematical discovery loop** grounding the tetrahedral/barycentric **DTBR (Double, Triple, Bond, Return)** model with **Lean 4.37.1** and exact `C′` rationals (`fractions.Fraction` only; zero floats, zero RNG/sampling):

> **Ingest known proofs → embed into tetrahedral/barycentric DTBR space → detect missing intermediate step (gap) → apply DTBR deterministically to synthesize candidate link(s) → verify in Lean 4 + exact `C′` rationals → fold verified result back into the known space.**

### Artifacts

- Harness: `Work/shadows-gen2-successor/dtbr_discovery_loop_harness.py`
- Receipts: `Work/shadows-gen2-successor/dtbr_discovery_loop_receipts.json`
- Spec: `Work/shadows-gen2-successor/SHADOWS-SPACE-001-dtbr-discovery-spec.md`
- Held-out corpus: `Work/formal-math/dtbr_discovery_corpus/`

All `91` locked files in `GLOBAL-MANIFEST-91.json`, the `3` WP 9.5 files (`GLOBAL-MANIFEST-91.json`, `verify_all_91.py`, `Makefile.all91`), and WP 8.10 artifacts are strictly read-only.

## 2. Stages

1. **Stage 1 — Proof Ingestion & Tetrahedral/Barycentric Embedding:** Ingests the 4 Mathlib-free base lemmas from `known_base_lemmas.lean` (`a_eq_two_b`, `three_b_plus_one`, `three_not_dvd_eight`, `unfinished_eq_one`) with exact normalized barycentric coordinates `(w0, w1, w2, w3)` (`sum == Fraction(1)`), `(family, domain)`, exact `C′` retained fraction, and canonical freeze-order sorting.
2. **Stage 2 — Deterministic Gap Detection:** Computes the nearest matching frontier node and emits `(missing_domain, source_bary_coord, target_bary_coord, residual_omega)`.
3. **Stage 3 — Deterministic DTBR Synthesis:** Applies **Double** (exact dyadic midpoint / ratio scaling), **Triple** (exact ternary blend), **Bond** (exact `C′` signature composition on compatible `(family, domain)` nodes), and **Return** (self-contained Mathlib-free `.lean` emission) while enforcing exact `Ω_before == Ω_resolved + Ω_unfinished` conservation.
4. **Stage 4 — Live Lean 4 Verification Gate:** Runs live `lean` and `#print axioms <target>` under the strict allowlist `{propext, Classical.choice, Quot.sound}` (or empty set), plus exact `C′` `Fraction` parity.
5. **Stage 5 — Fold-Back & Re-Use:** Verified gap-fill lemmas are folded back into the known node space in canonical sorted order so downstream targets depending on them close automatically.

## 3. Comparison Arms & Results

- **Arm A (Full DTBR + Live Lean 4 / `C′` Gate):** Strict `#print axioms` allowlist + exact `Fraction` `C′` parity + exact `Ω` conservation.
- **Arm B (Unverified Coordinate-Match Control):** Accepts the first `(family, domain)`-matching normalized candidate without running live Lean 4 `#print axioms` or exact `C′` parity.

| scenario | gap_detected | dtbr_steps_used | lean_rc | axioms_ok | omega_conserved | Arm A closed | Arm B closed |
|---|---|---|---:|---|---|---|---|
| `gap_single_step` | `nat_denom_4n` (`C'=2/3`) | `Double->Triple->Bond->Return` | `0` | `True` | `True` | `True` (`CLOSED`) | `True` |
| `gap_two_step_foldback` | `nat_denom_4n` (`C'=1/1`) | `Double->Triple->Bond->Return` | `0` | `True` | `True` | `True` (`CLOSED`) | `True` |
| `gap_unclosable_control` | `nat_denom_4n` (`C'=1/3`) | `Double->Return` | `1` | `False` | `True` | `False` (`UNFINISHED`) | `True` (false admission) |
| `gap_distractor_near_miss` | `nat_denom_4n` (`C'=2/3`) | `Double->Triple->Bond->Return` | `0` | `True` | `True` | `True` (`CLOSED`) | `True` (admitted decoy) |

### Key Verified Findings

- **Pure Determinism:** Running `dtbr_discovery_loop_harness.py` with `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical receipt JSON (`f1c3ac7695c96170b324fe5e9467ae0d8a6f0ff5f55ea616dab51f532c85c6d7`) and identical candidate sequence digest (`d41dd50b916bb557e41ea36d61daa0d85d0f6a6db7b7b01b3f17525382206267`).
- **Float/RNG Freedom:** Static AST audit confirmed `0` float literals, `0` `float()` calls, and stdlib + `fractions.Fraction` imports only.
- **Fold-Back Verified:** In `gap_two_step_foldback`, Target B (`truncation_gap_pair`) was pruned with `PRUNED_MISSING_PREMISE:three_a_plus_two_not_in_known_space` before Target A fold-back and closed cleanly (`lean_rc=0`, `axioms_ok=True`) after Target A was verified and folded back.
- **Honest Boundary & Distractor Rejection:** `gap_unclosable_control` (`false_dyadic_third`) stayed honestly `UNFINISHED` (`omega_unfinished=1/1`, `lean_rc=1`, `bad_axioms=[sorryAx]`). In `gap_distractor_near_miss`, the decoy (`C'=333/500`, transitive `sorryAx` helper) was rejected by Arm A on both `C′` parity and axiom allowlist while Arm B falsely admitted it; Arm A then admitted the true `C'=2/3` gap-fill (`lean_rc=0`, `axioms_ok=True`).

## 4. Next Steps (Depth & Breadth)

1. **Next Falsification Check (Depth):** Test a distractor candidate whose `C′` fraction matches `2/3` exactly and compiles with `lean_rc=0`, while hiding a transitive `native_decide` or custom-axiom helper two hops deep—confirming `#print axioms` catches it even when `C′` parity passes.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand `dtbr_discovery_corpus/` to ingest lemmas from `ShadowsSpace001Coupling.lean` (`invert_trajectory_exact`) and `ShadowsSpace001FreezeOrder.lean` (`same_ratio_diff_ternary`), plus multi-hop (`k >= 3`) fold-back chains and larger barycentric frontiers.
