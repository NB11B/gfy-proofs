/-!
# SHADOWS-SPACE-001 (WP 6.3) — Control Target: Near-Miss Distractor

Injects a decoy candidate sharing `(family, domain) = ("thirds_recurrence", "nat_denom_4n")`
with near-miss exact Fraction `C' = 333/500` (≠ `2/3`) and a transitive `sorry`
helper lemma. Arm A must reject the decoy and admit only the true gap-fill.
-/

-- GAP_ID: gap_distractor_near_miss
-- DECOY_CPRIME: 333/500
-- TRUE_CPRIME: 2/3
-- TARGET_THEOREM: conservation_with_distractor : ∀ n, (state n).a + (state n).b + (state n).u = denom n
