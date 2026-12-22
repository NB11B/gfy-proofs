import DTBRCore
import RR_Alg_MonoidActionLaws
import RR_Geo_DiscreteMetricDTBR4
import Post5K_TropicalClosure
namespace RR_Cross_GeoMetric_Tropical_Alg
open DTBRCore

theorem cross_metric_tropical_monoid
    (x y z : DTBR4)
    (edges : List (Nat × Nat × Int)) (d : Nat → Int) (v : Nat)
    (g : Nat → Nat) (xs ys : List Nat) (s : Nat) :
    RR_Geo_DiscreteMetricDTBR4.l1 x z ≤ RR_Geo_DiscreteMetricDTBR4.l1 x y + RR_Geo_DiscreteMetricDTBR4.l1 y z ∧
    Post5K_TropicalClosure.relaxAll d edges v ≤ d v ∧
    RR_Alg_MonoidActionLaws.act g (xs ++ ys) s =
      RR_Alg_MonoidActionLaws.act g ys (RR_Alg_MonoidActionLaws.act g xs s) :=
  ⟨ RR_Geo_DiscreteMetricDTBR4.l1_triangle x y z
  , Post5K_TropicalClosure.relaxAll_noninc edges d v
  , RR_Alg_MonoidActionLaws.act_append g xs ys s
  ⟩

end RR_Cross_GeoMetric_Tropical_Alg
