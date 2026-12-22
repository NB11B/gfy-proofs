/-!
# SHADOWS-SPACE-001 (WP 6.3) — Gapped Target: Two-Step Fold-Back Chain

Target A (`three_a_plus_two`) is withheld initially. Target B
(`truncation_gap_pair`) depends directly on Target A's verified lemma
being folded back into the known tetrahedral/barycentric space.
-/

-- GAP_ID: gap_two_step_foldback
-- TARGET_A_LEMMA: three_a_plus_two : ∀ n, 3 * (state n).a + 2 = 2 * denom n
-- TARGET_B_THEOREM: truncation_gap_pair : ∀ n, (2 * denom n - 3 * (state n).a) + (denom n - 3 * (state n).b) = 3
-- REQUIRED_CPRIME_A: 2/3
-- REQUIRED_CPRIME_B: 1/1
