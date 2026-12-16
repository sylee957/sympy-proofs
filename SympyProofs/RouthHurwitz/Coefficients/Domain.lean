import Mathlib
import SympyProofs.RouthHurwitz.Table.Row

/-! Exact division in a coefficient ring agrees with division in a field containing it. -/
namespace RouthHurwitz.Exact

/-- Transport an exact quotient through an injective field interpretation. -/
theorem map_quotient {A K : Type*} [CommRing A] [Div A] [MulDivCancelClass A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) (a d : A)
    (hd : d ≠ 0) (ha : d ∣ a) : f (a / d) = f a / f d := by
  obtain ⟨q, rfl⟩ := ha
  rw [mul_div_cancel_left₀ _ hd, map_mul, mul_div_cancel_left₀ _]
  exact fun h => hd (hf (h.trans (map_zero f).symm))

/-- Every entry of a row of exact quotients is the quotient in the field. -/
theorem map_row_div {A K : Type*} [CommRing A] [DecidableEq A] [Div A] [MulDivCancelClass A]
    [Field K] (f : A →+* K) (hf : Function.Injective f) (d : ℕ) (divisor : A) (entry : ℕ → A)
    (hd : divisor ≠ 0) (hdvd : ∀ j, divisor ∣ entry j) (hz : ∀ j, d < 2*j → entry j = 0)
    (j : ℕ) : f ((row d fun j => entry j / divisor).coeff j) = f (entry j) / f divisor := by
  rw [coeff_row]
  split_ifs with hj
  · exact map_quotient f hf _ _ hd (hdvd j)
  · simp [hz j (by omega)]

end RouthHurwitz.Exact
