import DTBRCore
import SuperStrataCapstone143
import Stage3SuperCapstone25
import MSC60SuperCapstone

namespace SuperGrandCapstone168
open DTBRCore

def grandAllStrata168 : List VerifiedStratum :=
  SuperStrataCapstone143.allStrata143 ++
  Stage3SuperCapstone25.stage3AllStrata25

theorem grand_all_168_strata_count : grandAllStrata168.length = 168 := by
  unfold grandAllStrata168
  rw [List.length_append,
      SuperStrataCapstone143.all_143_strata_count,
      Stage3SuperCapstone25.stage3_all_25_strata_count]

theorem super_grand_capstone_168_master :
    grandAllStrata168.length = 168 ∧
    SuperStrataCapstone143.allStrata143.length = 143 ∧
    Stage3SuperCapstone25.stage3AllStrata25.length = 25 ∧
    MSC60SuperCapstone.msc60ModuleCount = 60 :=
  ⟨ grand_all_168_strata_count
  , SuperStrataCapstone143.all_143_strata_count
  , Stage3SuperCapstone25.stage3_all_25_strata_count
  , MSC60SuperCapstone.msc60_all_classes_unified.1
  ⟩

end SuperGrandCapstone168
