import DTBRCore
import Stage3SuperCapstone15
import Stage3FibMinkowskiBridge
import Stage3HadamardParsevalBridge

namespace Stage3SuperCapstone17
open DTBRCore

def stage3AllStrata17 : List VerifiedStratum :=
  Stage3SuperCapstone15.stage3AllStrata15 ++
  [Stage3FibMinkowskiBridge.fibMinkStratum, Stage3HadamardParsevalBridge.hadParsevalStratum]

theorem stage3_all_17_strata_count : stage3AllStrata17.length = 17 := rfl

theorem stage3_super_capstone_17_master
    (s : Int × Int × Int) (w : DTBR4)
    (k a b : Nat)
    (x y z : MSC17_LieJacobi2x2.M2) (ma mb mc md : Int) (u v : Int × Int)
    (e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31 : Int)
    (muA muB muInter : Int) (hInter : 0 ≤ muInter)
    (ev ee ef hx hy hz : Int)
    (fn : Nat) (pt px ha hb hc hd : Int) :
    stage3AllStrata17.length = 17 ∧
    Stage3FunctorialBridge.maxwellChain.d s = (0, 0, 0) ∧
    Stage3FibMinkowskiBridge.lucFibHyp (Stage3FibMinkowskiBridge.pell5Boost (pt, px)).1
                                        (Stage3FibMinkowskiBridge.pell5Boost (pt, px)).2 =
      Stage3FibMinkowskiBridge.lucFibHyp pt px ∧
    Stage3HadamardParsevalBridge.energy2 (Stage3HadamardParsevalBridge.had2 (ha, hb)) =
      2 * Stage3HadamardParsevalBridge.energy2 (ha, hb) := by
  have h15 := Stage3SuperCapstone15.stage3_super_capstone_15_master s w k a b x y z ma mb mc md u v e01 e12 e23 e30 e13 x1 x2 x3 f12 f23 f31 muA muB muInter hInter ev ee ef hx hy hz
  have hf := Stage3FibMinkowskiBridge.stage3_fib_minkowski_master fn pt px
  have hh := Stage3HadamardParsevalBridge.stage3_hadamard_parseval_master ha hb hc hd
  exact ⟨stage3_all_17_strata_count, h15.2.1, hf.1, hh.1⟩

end Stage3SuperCapstone17
