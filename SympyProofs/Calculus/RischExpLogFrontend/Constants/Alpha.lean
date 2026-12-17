module

public import SympyProofs.Calculus.RischExpLog.Field.Alpha
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The algebraic constants of the frontend: none, `pα = 0`, by default; `I`, a root of
`t² + 1`, for an attempt whose atoms have it; and a radical, a root of `t^Q − A`, checked
irreducible in `AlphaCheck.lean`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

/-- No algebraic constant: `pα = 0`. -/
scoped instance : Alpha (0 : Hex.DensePoly ℤ) := Alpha.none

/-- `t^Q − A`, the polynomial of a radical `A^{1/Q}`. -/
def rootPoly (A Q : ℕ) : Hex.DensePoly ℤ :=
  Hex.DensePoly.monomial Q 1 - Hex.DensePoly.C (A : ℤ)

open Polynomial in
theorem toPolynomial_rootPoly (A Q : ℕ) :
    HexPolyTheory.toPolynomial (rootPoly A Q) = X ^ Q - C (A : ℤ) := by
  simp [rootPoly, X_pow_eq_monomial]

/-- `t² + 1`, the minimal polynomial of `I`. -/
def iPoly : Hex.DensePoly ℤ := Hex.DensePoly.ofCoeffs #[1, 0, 1]

open Polynomial in
theorem toPolynomial_iPoly : HexPolyTheory.toPolynomial iPoly = X ^ 2 + 1 := by
  ext i
  rw [HexPolyTheory.coeff_toPolynomial, iPoly, Hex.DensePoly.coeff_ofCoeffs]
  rcases i with _ | _ | _ | i
  all_goals simp [coeff_one, coeff_X_pow]
  rfl

open Polynomial in
/-- `t² + 1` is monic and irreducible over `ℤ`: it is the cyclotomic polynomial `Φ₄`. -/
theorem alphaRoot_iPoly : AlphaRoot iPoly := by
  have h : HexPolyTheory.toPolynomial iPoly = cyclotomic 4 ℤ := by
    rw [toPolynomial_iPoly, show (4 : ℕ) = 2 ^ (1 + 1) by norm_num,
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  exact ⟨h ▸ cyclotomic.monic 4 ℤ, h ▸ cyclotomic.irreducible (by norm_num)⟩

/-- `I` as the algebraic constant, a root of `t² + 1`. -/
theorem alpha_iPoly : Alpha iPoly := ⟨Or.inr alphaRoot_iPoly⟩

end SympyProofs.Calculus.RischExpLogFrontend
