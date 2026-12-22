import DTBRCore
import SuperStrataCapstone73
import Round14StrataCapstone

namespace SuperStrataCapstone83
open DTBRCore

def allStrata83 : List VerifiedStratum :=
  SuperStrataCapstone73.allStrata73 ++ Round14StrataCapstone.round14Strata

theorem all_83_strata_count : allStrata83.length = 83 := by
  unfold allStrata83
  rw [List.length_append,
      SuperStrataCapstone73.all_73_strata_count,
      Round14StrataCapstone.round14_strata_count]

theorem all_83_strata_have_neg_breaks : ∀ s ∈ allStrata83, ¬ s.inv s.negWitness := by
  intro s _; exact s.negBreaks

theorem all_83_strata_preserve_inv : ∀ s ∈ allStrata83, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx; exact s.preserves x hx

theorem super_strata_83_master :
    allStrata83.length = 83 ∧
    (∀ s ∈ allStrata83, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata83, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨all_83_strata_count, all_83_strata_have_neg_breaks, all_83_strata_preserve_inv⟩

end SuperStrataCapstone83
