import DTBRCore
import SuperStrataCapstone123
import Round19StrataCapstone

namespace SuperStrataCapstone133
open DTBRCore

def allStrata133 : List VerifiedStratum :=
  SuperStrataCapstone123.allStrata123 ++ Round19StrataCapstone.round19Strata

theorem all_133_strata_count : allStrata133.length = 133 := by
  unfold allStrata133
  rw [List.length_append,
      SuperStrataCapstone123.all_123_strata_count,
      Round19StrataCapstone.round19_strata_count]

theorem all_133_strata_have_neg_breaks : ∀ s ∈ allStrata133, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_133_strata_preserve_inv : ∀ s ∈ allStrata133, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_133_master :
    allStrata133.length = 133 ∧
    (∀ s ∈ allStrata133, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata133, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_133_strata_count, all_133_strata_have_neg_breaks, all_133_strata_preserve_inv⟩

end SuperStrataCapstone133
