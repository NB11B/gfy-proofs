# SHADOWS-SPACE-001 — Work Package 6.4 Spec: Four-Lane Discovery Harness (Algebra / Geometry / Log-Scale / Recursive) & Transitive Taint Check

## 1. Purpose & Four-Lane Schema

Work Package 6.4 upgrades the deterministic **DTBR** discovery loop into a **four-lane `LemmaNode`** representation using Python stdlib + `fractions.Fraction` only (zero floats, zero RNG):

1. **`algebra`:** `family`, `domain`, exact retained `C′` (`Fraction`), memoized `GoalType = (family, domain, rho)`, `type_sig`, and exact `Ω_before == Ω_resolved + Ω_unfinished` conservation.
2. **`geometry`:** Exact `BaryCoord` $w \in \Delta^3_{\mathbb{Q}}$ ($\sum w_i = 1, w_i \ge 0$), exact $L_1$ gap distance $d_1(s, g)$, and explicit residual vector $\Delta(s, g) = w(g) - w(s)$.
3. **`log_scale`:** Exact integer scale signature `(base_2_exp, base_3_exp, requires_ternary_div, denom_factors)` catching dyadic-vs-ternary incompatibility ($3 \nmid 2^d$) structurally before Lean 4.
4. **`recursion`:** Ordered `DTBR` operator trace (`Double`, `Triple`, `Bond`, `Return`), recurrence rule, dependencies, and fold-back generation `t` in $\mathcal{K}_t \subseteq \mathcal{K}_{t+1}$.

### Artifacts

- Harness: `Work/shadows-gen2-successor/dtbr_four_lane_harness.py`
- Receipts: `Work/shadows-gen2-successor/dtbr_four_lane_receipts.json`
- Spec: `Work/shadows-gen2-successor/SHADOWS-SPACE-001-four-lane-spec.md`
- Corpus (v2): `Work/formal-math/dtbr_discovery_corpus_v2/` (ingests `ShadowsSpace001Thirds.lean`, `ShadowsSpace001Coupling.lean`, and `ShadowsSpace001FreezeOrder.lean`-style standalone Mathlib-free lemmas)

All `91` locked files in `GLOBAL-MANIFEST-91.json`, WP 9.5, WP 8.10, and WP 6.3 artifacts remain strictly read-only.

## 2. Results Across 7 Deterministic Scenarios (4 Inherited + 3 New)

| scenario | log_scale_ok | cprime_ok | lean_rc | axioms_ok | omega_conserved | Arm A closed | Arm B closed |
| --- | --- | --- | ---: | --- | --- | --- | --- |
| `gap_single_step` | `True` | `True` | `0` | `True` | `True` | `True` | `True` |
| `gap_two_step_foldback` | `True` | `True` | `0` | `True` | `True` | `True` | `True` |
| `gap_unclosable_control` | `False` | `True` | `1` | `False` | `True` | `False` | `True` |
| `gap_distractor_near_miss` | `True` | `True` | `0` | `True` | `True` | `True` | `True` |
| `gap_three_hop_foldback` | `True` | `True` | `0` | `True` | `True` | `True` | `True` |
| `gap_scale_incompatible_control` | `False` | `True` | `1` | `False` | `True` | `False` | `True` |
| `gap_two_hop_taint_matching_cprime` | `True` | `True` | `0` | `True` | `True` | `True` | `True` |

### Key Verified Findings

- **Determinism & zero floats:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical receipt JSON (`7576e8f809d81907ba6fbf72f74ca12deb7169701284b4beafe89079c8ecedc8`) and identical candidate sequence digest (`dabe3df961f89f1faff957d743bcaa5f4aea048633d85aca4e0697bd57f6bc51`). Static AST confirmed `0` float literals, `0` `float()` calls, and stdlib + `fractions.Fraction` only.
- **3-hop fold-back (`gap_three_hop_foldback`):** Hop A (`hop_a_dtbr_invert`, gen 1), Hop B (`hop_b_coupled_freeze`, gen 2), and Hop C (`hop_c_four_lane_closure`, gen 3) closed strictly in order across Coupling + Freeze-Order + Thirds (`target_c_before_ab_foldback_closed=False`).
- **Scale impossibility (`gap_scale_incompatible_control`):** `false_dyadic_sixteen_third` (`2^4`, `base_3_exp=0`, `requires_ternary_div=True`) failed `log_scale_ok=False` structurally and failed live Lean 4 (`lean_rc=1`), staying `UNFINISHED` in Arm A while Arm B falsely admitted it.
- **Two-hop transitive taint (`gap_two_hop_taint_matching_cprime`):** Decoy matched `C'=2/3` (`cprime_ok=True`) and compiled (`lean_rc=0`), yet `#print axioms` rejected it (`axioms_ok=False`) for leaking a transitive `native_decide` axiom two hops deep (`wrapper -> hop1_clean_relay -> hop2_tainted_native_decide`). Arm B falsely admitted the decoy; Arm A rejected it and admitted the clean `decide` proof.

## 3. Next Steps (Depth & Breadth)

1. **Next Falsification Check (Depth):** Test a custom-axiom leak (`axiom hidden_oracle : ...`) hidden three hops deep alongside a matching `C'`, `log_scale_ok=True`, and `lean_rc=0` candidate to verify strict allowlist closure beyond `native_decide`.
2. **Next Coverage Expansion Tier (Breadth & Scale):** Expand `dtbr_discovery_corpus_v2/` to a parameterized $k$-hop ladder ($k \in \{3, 6, 12\}$) with larger branching frontiers and memoized DAG deduplication timing receipts.
