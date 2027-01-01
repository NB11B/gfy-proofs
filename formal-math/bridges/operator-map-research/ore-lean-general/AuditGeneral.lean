import ConstantTwistInstantiations
import NonConstOre
import MahlerExample
import InfiniteAndNonCommuting

/-!
# Axiom Audit for `/workspace/research/ore-lean-general/`

Verifies that every main theorem across all 4 files depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Target 1a: q-Shift / q-Difference / q-Holonomic
#print axioms OreGeneral.qExp_qDiff_eq
#print axioms OreGeneral.qExp_isQHolonomic
#print axioms OreGeneral.qEuler_qDiff_eq
#print axioms OreGeneral.qEuler_isQHolonomic
#print axioms OreGeneral.qHolonomic_add
#print axioms OreGeneral.qHolonomic_D
#print axioms OreGeneral.qHolonomic_Sq
#print axioms OreGeneral.qHolonomic_fix_Jq

-- Target 1b: Ordinary Shift (σ(x) = x + 1) on ℚ(x), Twist q = 1
#print axioms OreGeneral.invX_shift_eq
#print axioms OreGeneral.invX_isShiftDD
#print axioms OreGeneral.shiftDD_add
#print axioms OreGeneral.shiftDD_D
#print axioms OreGeneral.shiftDD_S

-- Target 1c: Trivial k = 0 Case (D-Finite / Holonomic Closure)
#print axioms OreGeneral.expSeries_one_isDFinite
#print axioms OreGeneral.dfinite_add
#print axioms OreGeneral.dfinite_sub
#print axioms OreGeneral.dfinite_D
#print axioms OreGeneral.dfinite_J
#print axioms OreGeneral.dfinite_Mx
#print axioms OreGeneral.dfinite_fix_J

-- Target 2a: Non-Constant Twist Multi-Base Ore Algebra
#print axioms NonConstOre.ncOreMul_ne_zero
#print axioms NonConstOre.nc_left_ore
#print axioms NonConstOre.NonConstDDModuleCtx.eval_ncOreMul
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_iff_isNonConstDDHom
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_add
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_smul
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_sub
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_D
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_S
#print axioms NonConstOre.NonConstDDModuleCtx.isNonConstDD_of_eval_op

-- Target 2b: Concrete Mahler Instantiation & Thue–Morse Product
#print axioms OreGeneral.D_mahlerSub
#print axioms OreGeneral.mahlerDD_D
#print axioms OreGeneral.mahlerDD_add
#print axioms OreGeneral.mahlerDD_M
#print axioms OreGeneral.thueMorseProd_coeff_eq
#print axioms OreGeneral.thueMorsePS_mahler_eq
#print axioms OreGeneral.thueMorsePS_unique
#print axioms OreGeneral.thueMorsePS_isMahlerDD
#print axioms OreGeneral.D_thueMorsePS_isMahlerDD

-- Target 3: Infinitely Many Commuting Substitutions
#print axioms OreGeneral.inf_deg1_ball_infinite
#print axioms OreGeneral.inf_left_ore_directed
#print axioms OreGeneral.isInfDD_add
#print axioms OreGeneral.isInfDD_smul
#print axioms OreGeneral.isInfDD_D
#print axioms OreGeneral.isInfDD_S

-- Target 4 (Stretch): Non-Commuting Substitutions & Modular Group
#print axioms OreGeneral.modT_modS_ne_comm
#print axioms OreGeneral.freeMonoid_pigeonhole_fails
#print axioms OreGeneral.free_algebra_not_left_ore
