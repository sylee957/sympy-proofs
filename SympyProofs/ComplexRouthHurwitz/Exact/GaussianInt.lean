import SympyProofs.ComplexRouthHurwitz.Exact.Denotation
import SympyProofs.RouthHurwitz.Dense
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Gaussian integer coefficients with their complex denotation.
Integer real parts supply pivot comparisons; the Gaussian ring is not ordered.
The integer-row runner and its capstones are in `Exact.Basic` and
`Exact.Correctness`; `Exact.Model` supplies the Gaussian proof model. -/
namespace RouthHurwitz.ComplexRouth.Exact.Gaussian
open Polynomial Hex HexPolyTheory

/-- Interpret the input only for semantic statements about complex roots. -/
noncomputable def denote (p : DensePoly GaussianInt) : Polynomial ℂ :=
  (toPolynomial p).map GaussianInt.toComplex

theorem denote_ne_zero (p : DensePoly GaussianInt) (hp : p ≠ 0) : denote p ≠ 0 :=
  (Polynomial.map_ne_zero_iff GaussianInt.toComplex_injective).mpr (toPolynomial_ne_zero hp)

theorem denote_natDegree (p : DensePoly GaussianInt) : (denote p).natDegree = p.natDegree := by
  rw [denote, Polynomial.natDegree_map_eq_of_injective GaussianInt.toComplex_injective,
    natDegree_toPolynomial]

theorem denote_coeff (p : DensePoly GaussianInt) (j : ℕ) :
    (denote p).coeff j = GaussianInt.toComplex (p.coeff j) := by
  rw [denote, coeff_map, coeff_toPolynomial]

theorem denote_leadingCoeff (p : DensePoly GaussianInt) :
    (denote p).leadingCoeff = GaussianInt.toComplex p.leadingCoeff := by
  rw [denote, Polynomial.leadingCoeff_map_of_injective GaussianInt.toComplex_injective,
    leadingCoeff_toPolynomial]

/-- Conjugate normalization is performed in the Gaussian ring. -/
theorem denote_conjugate_product (a b : GaussianInt) :
    GaussianInt.toComplex (a * star b) =
      GaussianInt.toComplex a * star (GaussianInt.toComplex b) :=
  map_conjugate_product GaussianInt.toComplex GaussianInt.toComplex_star a b

/-- Only the real component of a pivot is compared. -/
theorem negative_iff (a : GaussianInt) : a.re < 0 ↔ (GaussianInt.toComplex a).re < 0 := by
  rw [← GaussianInt.intCast_re]
  exact_mod_cast (Iff.rfl : a.re < 0 ↔ a.re < 0)

theorem zero_real_iff (a : GaussianInt) : a.re = 0 ↔ (GaussianInt.toComplex a).re = 0 := by
  rw [← GaussianInt.intCast_re]
  exact_mod_cast (Iff.rfl : a.re = 0 ↔ a.re = 0)

/-- Use the standard Gaussian Euclidean quotient after proving divisibility. -/
theorem denote_exact_quotient (a d : GaussianInt) (hd : d ≠ 0) (ha : d ∣ a) :
    GaussianInt.toComplex (a / d) = GaussianInt.toComplex a / GaussianInt.toComplex d :=
  RouthHurwitz.Exact.map_quotient GaussianInt.toComplex GaussianInt.toComplex_injective a d hd ha

end RouthHurwitz.ComplexRouth.Exact.Gaussian
