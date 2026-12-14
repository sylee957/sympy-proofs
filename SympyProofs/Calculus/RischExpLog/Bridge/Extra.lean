module

public import HexPolyTheory.Euclid
public import HexMvPolyTheory.Recursive

/-! Facts about Hex's correspondences `DensePoly ↔ Polynomial` and `MvPoly ↔ MvPolynomial` that
`HexPolyTheory` and `HexMvPolyTheory` lack. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog.Bridge

open Hex HexPolyTheory

/-- Mapping the coefficients of a dense polynomial is `Polynomial.map`. -/
theorem toPolynomial_ofCoeffs_map {A B : Type} [CommRing A] [DecidableEq A] [CommRing B]
    [DecidableEq B] (f : A →+* B) (P : DensePoly A) :
    toPolynomial (DensePoly.ofCoeffs (P.toArray.map f)) = Polynomial.map f (toPolynomial P) := by
  ext i : 2
  rw [coeff_toPolynomial, Polynomial.coeff_map, coeff_toPolynomial, DensePoly.coeff_ofCoeffs]
  unfold DensePoly.coeff DensePoly.toArray Array.getD
  by_cases h : i < P.coeffs.size
  · simp [h]
  · simp only [h, Array.size_map, dite_false]
    exact (map_zero f).symm

/-- Mapping the coefficients by a function that keeps `0` maps each coefficient. -/
theorem coeff_toPolynomial_ofCoeffs_map {A B : Type} [Semiring A] [DecidableEq A] [Semiring B]
    [DecidableEq B] (f : A → B) (hf : f 0 = 0) (P : DensePoly A) (i : ℕ) :
    (toPolynomial (DensePoly.ofCoeffs (P.toArray.map f))).coeff i =
      f ((toPolynomial P).coeff i) := by
  rw [coeff_toPolynomial, coeff_toPolynomial, DensePoly.coeff_ofCoeffs]
  unfold DensePoly.coeff DensePoly.toArray Array.getD
  by_cases h : i < P.coeffs.size
  · simp [h]
  · simp only [h, Array.size_map, dite_false]
    exact hf.symm

/-- `toPolynomial` is injective, as the forward map of `HexPolyTheory.equiv`. -/
theorem toPolynomial_injective {F : Type} [Semiring F] [DecidableEq F] :
    Function.Injective (toPolynomial (R := F)) :=
  (HexPolyTheory.equiv (R := F)).injective

/-- Exact division of dense polynomials over a field is Mathlib's division. -/
theorem toPolynomial_div_of_dvd {F : Type} [Field F] [DecidableEq F] {p q : DensePoly F}
    (hq : q ≠ 0) (h : toPolynomial q ∣ toPolynomial p) :
    toPolynomial (DensePoly.divMod p q).1 = toPolynomial p / toPolynomial q := by
  have hq' : toPolynomial q ≠ 0 := fun h0 =>
    hq (toPolynomial_injective (by rw [h0, toPolynomial_zero]))
  have hr : (DensePoly.divMod p q).2 = 0 := by
    apply toPolynomial_injective
    change toPolynomial (p % q) = toPolynomial 0
    rw [toPolynomial_mod, toPolynomial_zero, EuclideanDomain.mod_eq_zero.mpr h]
  have hspec := congrArg toPolynomial (DensePoly.DivModLaws.divMod_spec p q)
  simp only [hr, toPolynomial_add, toPolynomial_mul, toPolynomial_zero, add_zero] at hspec
  exact EuclideanDomain.eq_div_of_mul_eq_left hq' hspec

/-- The comparison map of the recursive view maps the coefficients of `toPolynomial` by
`HexMvPolyTheory.equiv`, which is its definition. -/
theorem recursiveMap_eq {n : ℕ} {R : Type*} [CommSemiring R] [DecidableEq R]
    {cmp' : Mono n → Mono n → Ordering} [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (q : DensePoly (MvPoly n R cmp')) :
    HexMvPolyTheory.recursiveMap q =
      Polynomial.map (HexMvPolyTheory.equiv (cmp := cmp')).toRingHom (toPolynomial q) := by
  ext e d
  obtain ⟨m, rfl⟩ := HexMvPolyTheory.monoEquiv.surjective d
  rw [HexMvPolyTheory.coeff_coeff_recursiveMap, Polynomial.coeff_map, coeff_toPolynomial]
  simp

end SympyProofs.Calculus.RischExpLog.Bridge
