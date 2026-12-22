import DTBRCore
import SuperStrataCapstone93
import Round16StrataCapstone

namespace SuperStrataCapstone103
open DTBRCore

def allStrata103 : List VerifiedStratum :=
  SuperStrataCapstone93.allStrata93 ++ Round16StrataCapstone.round16Strata

theorem all_103_strata_count : allStrata103.length = 103 := by
  unfold allStrata103
  rw [List.length_append,
      SuperStrataCapstone93.all_93_strata_count,
      Round16StrataCapstone.round16_strata_count]

theorem all_103_strata_have_neg_breaks : ∀ s ∈ allStrata103, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_103_strata_preserve_inv : ∀ s ∈ allStrata103, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_103_master :
    allStrata103.length = 103 ∧
    (∀ s ∈ allStrata103, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata103, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_103_strata_count, all_103_strata_have_neg_breaks, all_103_strata_preserve_inv⟩

end SuperStrataCapstone103
