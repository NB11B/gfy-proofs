import DTBRCore
import SuperStrataCapstone43
import Round11StrataCapstone

namespace SuperStrataCapstone53
open DTBRCore

def allStrata53 : List VerifiedStratum :=
  SuperStrataCapstone43.allStrata43 ++ Round11StrataCapstone.round11Strata

theorem all_53_strata_count : allStrata53.length = 53 := by
  unfold allStrata53
  rw [List.length_append,
      SuperStrataCapstone43.all_43_strata_count,
      Round11StrataCapstone.round11_strata_count]

theorem all_53_strata_have_neg_breaks :
    ∀ s ∈ allStrata53, ¬ s.inv s.negWitness := by
  intro s _
  exact s.negBreaks

theorem all_53_strata_preserve_inv :
    ∀ s ∈ allStrata53, ∀ x : s.α, s.inv x → s.inv (s.op x) := by
  intro s _ x hx
  exact s.preserves x hx

theorem super_strata_53_master :
    allStrata53.length = 53 ∧
    SuperStrataCapstone43.allStrata43.length = 43 ∧
    Round11StrataCapstone.round11Strata.length = 10 ∧
    (∀ s ∈ allStrata53, ¬ s.inv s.negWitness) ∧
    (∀ s ∈ allStrata53, ∀ x : s.α, s.inv x → s.inv (s.op x)) :=
  ⟨ all_53_strata_count
  , SuperStrataCapstone43.all_43_strata_count
  , Round11StrataCapstone.round11_strata_count
  , all_53_strata_have_neg_breaks
  , all_53_strata_preserve_inv
  ⟩

end SuperStrataCapstone53
