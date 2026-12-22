import DTBRCore
import SuperStrataCapstone103
import Round17StrataCapstone

namespace SuperStrataCapstone113
open DTBRCore

def allStrata113 : List VerifiedStratum :=
  SuperStrataCapstone103.allStrata103 ++ Round17StrataCapstone.round17Strata

theorem all_113_strata_count : allStrata113.length = 113 := by
  unfold allStrata113
  rw [List.length_append,
      SuperStrataCapstone103.all_103_strata_count,
      Round17StrataCapstone.round17_strata_count]

theorem all_113_strata_have_neg_breaks : ∀ s ∈ allStrata113, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_113_strata_preserve_inv : ∀ s ∈ allStrata113, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_113_master :
    allStrata113.length = 113 ∧
    (∀ s ∈ allStrata113, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata113, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_113_strata_count, all_113_strata_have_neg_breaks, all_113_strata_preserve_inv⟩

end SuperStrataCapstone113
