import DTBRCore
import SuperStrataCapstone113
import Round18StrataCapstone

namespace SuperStrataCapstone123
open DTBRCore

def allStrata123 : List VerifiedStratum :=
  SuperStrataCapstone113.allStrata113 ++ Round18StrataCapstone.round18Strata

theorem all_123_strata_count : allStrata123.length = 123 := by
  unfold allStrata123
  rw [List.length_append,
      SuperStrataCapstone113.all_113_strata_count,
      Round18StrataCapstone.round18_strata_count]

theorem all_123_strata_have_neg_breaks : ∀ s ∈ allStrata123, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_123_strata_preserve_inv : ∀ s ∈ allStrata123, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_123_master :
    allStrata123.length = 123 ∧
    (∀ s ∈ allStrata123, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata123, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_123_strata_count, all_123_strata_have_neg_breaks, all_123_strata_preserve_inv⟩

end SuperStrataCapstone123
