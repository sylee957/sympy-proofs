import HexPolyTheory
import SympyProofs.RouthHurwitz.Coefficients.Domain

/-! Exact division for coefficients that are themselves dense polynomials, by Hex's long division.
Several parameters are nested dense polynomials. Everything here can be executed. -/
namespace RouthHurwitz.Exact
open Hex HexPolyTheory
variable {A : Type*} [CommRing A] [DecidableEq A]

/-- The ring of dense polynomials, with Hex's operations. -/
scoped instance densePolyCommRing : CommRing (DensePoly A) where
  add_assoc p q r := equiv.injective (by simp only [map_add, add_assoc])
  zero_add p := equiv.injective (by simp only [map_add, equiv_apply, toPolynomial_zero, zero_add])
  add_zero p := equiv.injective (by simp only [map_add, equiv_apply, toPolynomial_zero, add_zero])
  add_comm p q := equiv.injective (by simp only [map_add, add_comm])
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := equiv.injective (by simp)
  sub_eq_add_neg p q := equiv.injective (by simp [sub_eq_add_neg])
  mul_assoc p q r := equiv.injective (by simp only [map_mul, mul_assoc])
  one_mul p := equiv.injective (by simp)
  mul_one p := equiv.injective (by simp)
  zero_mul p := equiv.injective (by simp)
  mul_zero p := equiv.injective (by simp)
  left_distrib p q r := equiv.injective (by simp only [map_mul, map_add, mul_add])
  right_distrib p q r := equiv.injective (by simp only [map_mul, map_add, add_mul])
  mul_comm p q := equiv.injective (by simp only [map_mul, mul_comm])
  natCast n := DensePoly.C (n : A)
  natCast_zero := equiv.injective (by
    change toPolynomial (DensePoly.C ((0 : ℕ) : A)) = toPolynomial 0
    simp)
  natCast_succ n := equiv.injective (by
    change toPolynomial (DensePoly.C ((n + 1 : ℕ) : A)) = toPolynomial (DensePoly.C (n : A) + 1)
    simp)
  intCast n := DensePoly.C (n : A)
  intCast_ofNat n := equiv.injective (by
    change toPolynomial (DensePoly.C ((n : ℤ) : A)) = toPolynomial (DensePoly.C (n : A))
    simp)
  intCast_negSucc n := equiv.injective (by
    change toPolynomial (DensePoly.C ((Int.negSucc n : ℤ) : A)) =
      toPolynomial (-DensePoly.C ((n + 1 : ℕ) : A))
    simp)

/-- `toPolynomial` as a ring homomorphism. -/
noncomputable def toPolynomialHom : DensePoly A →+* Polynomial A where
  toFun := toPolynomial
  map_one' := toPolynomial_one
  map_mul' := toPolynomial_mul
  map_zero' := toPolynomial_zero
  map_add' := toPolynomial_add

scoped instance [IsDomain A] : IsDomain (DensePoly A) :=
  Function.Injective.isDomain (toPolynomialHom (A := A)) equiv.injective

/-- Hex's division is exact on multiples. -/
scoped instance [IsDomain A] [Div A] [MulDivCancelClass A] : MulDivCancelClass (DensePoly A) where
  mul_div_cancel a d hd := by
    have hl : d.leadingCoeff ≠ 0 := by
      rw [← leadingCoeff_toPolynomial, Polynomial.leadingCoeff_ne_zero]
      exact fun h => hd (equiv.injective (h.trans (toPolynomial_zero (R := A)).symm))
    exact congrArg Prod.fst (DensePoly.divMod_eq_of_polynomial_mul (a * d) d a hd
      (fun x => mul_div_cancel_right₀ x hl) (fun x hx => mul_ne_zero hx hl) rfl)

end RouthHurwitz.Exact
