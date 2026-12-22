import DTBRCore
import MSC06_GaloisNat
import MSC18_DTBRSmallCat
import MSC54_ContinuousComp
import MSC68_DAGKeyBound

namespace Stage3OrderContinuityBridge
open DTBRCore

-- Non-degenerate monotone Galois adjoint pair on Nat: f(a) = 2*a, g(b) = b/2
def doubleMap (a : Nat) : Nat := 2 * a
def halveMap (b : Nat) : Nat := b / 2

theorem galois_nondeg_witness : doubleMap 3 = 6 ∧ halveMap 7 = 3 ∧ doubleMap 3 ≠ 3 := by decide

-- 1. MSC-06: Galois adjunction preserved as a DTBRCore.VerifiedStratum (non-degenerate)
def msc06Stratum : VerifiedStratum where
  name := "MSC06_Galois_Mul2Div2"
  α := Nat
  op := doubleMap
  inv := fun n => 4 ≤ n
  preserves := fun n hn => by unfold doubleMap; omega
  negWitness := 1
  negBreaks := by decide

-- 2. MSC-18: Endomorphism composition of doubleMap inside dtbrEndCat
def natEndCat : MSC18_DTBRSmallCat.SmallCat where
  Obj := PUnit
  Hom := fun _ _ => Nat → Nat
  idHom := fun _ => id
  comp := fun g f => fun x => g (f x)
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

def msc18NatStratum : VerifiedStratum where
  name := "MSC18_NatEndCat_Comp"
  α := Nat
  op := natEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) doubleMap doubleMap
  inv := fun n => 1 ≤ n
  preserves := fun n hn => by dsimp only [natEndCat, doubleMap]; omega
  negWitness := 0
  negBreaks := by decide

-- 3. MSC-54: Continuity preimage preservation under composition (non-vacuous upward-closed opens)
def upwardOpen (U : Nat → Prop) : Prop := ∀ a b : Nat, a ≤ b → U a → U b

theorem doubleMap_cont : MSC54_ContinuousComp.Cont upwardOpen upwardOpen doubleMap :=
  fun U hU a b hab ha => hU (doubleMap a) (doubleMap b) (by unfold doubleMap; omega) ha

def msc54Stratum : VerifiedStratum where
  name := "MSC54_Alexandroff_Cont"
  α := Nat → Prop
  op := fun U => fun x => U (doubleMap x)
  inv := upwardOpen
  preserves := fun U hU => doubleMap_cont U hU
  negWitness := fun n => n = 2
  negBreaks := by
    intro h
    have := h 2 3 (by decide) rfl
    omega

-- 4. MSC-68: Binary key-space doubling matches doubleMap directly inside natEndCat
def keySpacePow (k : Nat) : Nat := 2 ^ k

theorem bridge_order_continuity_keyspace (k a b : Nat) :
    (doubleMap a ≤ b ↔ a ≤ halveMap b) ∧
    MSC54_ContinuousComp.Cont upwardOpen upwardOpen
      (natEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) doubleMap doubleMap) ∧
    keySpacePow (k + 1) = doubleMap (keySpacePow k) :=
  ⟨ MSC06_GaloisNat.galois_mul2_div2 a b
  , MSC54_ContinuousComp.cont_comp upwardOpen upwardOpen upwardOpen doubleMap doubleMap doubleMap_cont doubleMap_cont
  , MSC68_DAGKeyBound.key_space_double k
  ⟩

def orderContStrata3 : List VerifiedStratum :=
  [msc06Stratum, msc18NatStratum, msc54Stratum]

theorem order_cont_strata_count : orderContStrata3.length = 3 := rfl

theorem stage3_order_continuity_master (k a b : Nat) :
    orderContStrata3.length = 3 ∧
    (doubleMap 3 ≠ 3) ∧
    (doubleMap a ≤ b ↔ a ≤ halveMap b) ∧
    keySpacePow (k + 1) = doubleMap (keySpacePow k) := by
  have hb := bridge_order_continuity_keyspace k a b
  exact ⟨order_cont_strata_count, galois_nondeg_witness.2.2, hb.1, hb.2.2⟩

end Stage3OrderContinuityBridge
