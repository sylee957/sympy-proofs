import Mathlib

/-! Exact division in a coefficient ring agrees with division in a field containing it. -/
namespace RouthHurwitz.Exact

/-- Transport an exact quotient through an injective field interpretation. -/
theorem map_quotient {A K : Type*} [CommRing A] [Div A] [MulDivCancelClass A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) (a d : A)
    (hd : d ≠ 0) (ha : d ∣ a) : f (a / d) = f a / f d := by
  obtain ⟨q, rfl⟩ := ha
  rw [mul_div_cancel_left₀ _ hd, map_mul, mul_div_cancel_left₀ _]
  exact fun h => hd (hf (h.trans (map_zero f).symm))

end RouthHurwitz.Exact
