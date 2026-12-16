import HexPolyTheory

/-! Dense polynomials and the Mathlib polynomials that state the meaning of their tables. -/
namespace RouthHurwitz
open Hex HexPolyTheory
variable {R : Type*} [Semiring R] [DecidableEq R]

theorem coeff_toPolynomial_eq (p : DensePoly R) : (toPolynomial p).coeff = p.coeff :=
  funext (coeff_toPolynomial p)

theorem toPolynomial_ne_zero {p : DensePoly R} (hp : p ≠ 0) : toPolynomial p ≠ 0 :=
  fun h => hp (equiv.injective (h.trans toPolynomial_zero.symm))

end RouthHurwitz
