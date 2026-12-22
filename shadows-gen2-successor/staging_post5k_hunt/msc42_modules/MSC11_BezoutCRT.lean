import DTBRCore
namespace MSC11_BezoutCRT
theorem bezout_common_dvd (d a b s t : Int) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ (s * a + t * b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨s * ka + t * kb, by grind⟩
end MSC11_BezoutCRT
