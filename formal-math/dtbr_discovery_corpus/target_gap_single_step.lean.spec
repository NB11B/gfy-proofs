/-!
# SHADOWS-SPACE-001 (WP 6.3) — Gapped Target: Single-Step Conservation

Deliberately withholds the intermediate lemma `three_a_plus_two`
(`3 * (state n).a + 2 = 2 * denom n`). Stage 3 (DTBR) must synthesize it
and Stage 4 (Lean 4) must verify both the candidate and the closed theorem.
-/

-- GAP_ID: gap_single_step
-- WITHHELD_LEMMA: three_a_plus_two : ∀ n, 3 * (state n).a + 2 = 2 * denom n
-- REQUIRED_CPRIME: 2/3
-- TARGET_THEOREM: conservation_from_gap : ∀ n, (state n).a + (state n).b + (state n).u = denom n
