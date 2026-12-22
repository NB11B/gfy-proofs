import DTBRCore
import MinedFam126
import MinedFam131
import MinedFam142
import MinedFam151
import MinedFam161
import MinedFam171
import SuperStrataCapstone143

namespace CrossRoundCompose131_180
open DTBRCore

-- 1. Tropical (R18) + Bellman-Ford (R15) triangle duality
theorem compose_tropical_bellman_ford (du dv w : Int) :
    MinedFam126.relax du dv w ≤ du + w ∧
    MinedFam151.tMul du w = du + w ∧
    MinedFam151.tAdd dv (MinedFam151.tMul du w) = max dv (du + w) :=
  ⟨MinedFam126.relax_le_tri du dv w, rfl, rfl⟩

-- 2. Optimal Transport weak duality (R20) + Tropical distributivity (R18)
theorem compose_ot_tropical
    (r0 r1 c0 c1 p00 p01 p10 p11 : Nat)
    (u0 u1 v0 v1 k00 k01 k10 k11 : Int)
    (hp : MinedFam171.validCoupling r0 r1 c0 c1 p00 p01 p10 p11)
    (d00 : u0 + v0 ≤ k00) (d01 : u0 + v1 ≤ k01)
    (d10 : u1 + v0 ≤ k10) (d11 : u1 + v1 ≤ k11) :
    u0 * (r0 : Int) + u1 * (r1 : Int) + v0 * (c0 : Int) + v1 * (c1 : Int) ≤
    MinedFam171.transportCost k00 k01 k10 k11 p00 p01 p10 p11 ∧
    MinedFam151.tMul u0 (MinedFam151.tAdd v0 v1) = MinedFam151.tAdd (MinedFam151.tMul u0 v0) (MinedFam151.tMul u0 v1) :=
  ⟨MinedFam171.t1_weak_duality r0 r1 c0 c1 p00 p01 p10 p11 u0 u1 v0 v1 k00 k01 k10 k11 hp d00 d01 d10 d11,
   MinedFam151.t7_distrib_left u0 v0 v1⟩

-- 3. Group Burnside (R16) + Spectral PSD (R17) + RM Code (R19) + SuperStrata143 anchor
theorem compose_r16_r19_super143 (x y : Int) (a b : Bool) :
    MinedFam131.c3Fix 0 + MinedFam131.c3Fix 1 + MinedFam131.c3Fix 2 = 3 * 1 ∧
    0 ≤ MinedFam142.specQuad x y ∧
    MinedFam161.rmSyn (MinedFam161.rmEnc a b) = (false, false) ∧
    SuperStrataCapstone143.allStrata143.length = 143 :=
  ⟨MinedFam131.c3_burnside,
   MinedFam142.t3_quad_psd x y,
   MinedFam161.t5_rm_all_valid a b,
   SuperStrataCapstone143.all_143_strata_count⟩

-- 4. Spectral Rayleigh (R17) + OT mass conservation (R20)
theorem compose_spectral_ot (x y : Int) (r0 r1 c0 c1 p00 p01 p10 p11 : Nat)
    (hp : MinedFam171.validCoupling r0 r1 c0 c1 p00 p01 p10 p11) :
    MinedFam142.specQuad x y ≤ 2 * (x * x + y * y) ∧ r0 + r1 = c0 + c1 :=
  ⟨MinedFam142.t6_rayleigh_ub x y, MinedFam171.t7_mass_cons r0 r1 c0 c1 p00 p01 p10 p11 hp⟩

end CrossRoundCompose131_180
