import HexPoly
import Mathlib.Tactic

/-! Executable table rows. A row is a dense polynomial, so `coeff` is defined at every index and
is zero past the end. -/
namespace RouthHurwitz
open Hex
variable {A : Type*} [Zero A] [DecidableEq A]

/-- The row of a part of degree `d`: entry `j` is the coefficient of `s^(d-2j)`. -/
def row (d : ℕ) (entry : ℕ → A) : DensePoly A :=
  DensePoly.ofList ((List.range (d/2 + 1)).map entry)

theorem coeff_row (d : ℕ) (entry : ℕ → A) (j : ℕ) :
    (row d entry).coeff j = if 2*j ≤ d then entry j else 0 := by
  rw [row, DensePoly.coeff_ofList]
  by_cases h : 2*j ≤ d
  · simp [h, show j < d/2 + 1 by omega]
  · simp only [ite_eq_right h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

end RouthHurwitz
