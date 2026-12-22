import DTBRCore
namespace MSC45_DiscreteVolterra
theorem volterra_2step_unique (k u0 u1 v0 v1 f0 f1 : Int)
    (hu0 : u0 = f0) (hu1 : u1 = f1 + k * u0)
    (hv0 : v0 = f0) (hv1 : v1 = f1 + k * v0) :
    u0 = v0 ∧ u1 = v1 := by
  subst hu0 hv0; exact ⟨rfl, hu1.trans hv1.symm⟩
end MSC45_DiscreteVolterra
