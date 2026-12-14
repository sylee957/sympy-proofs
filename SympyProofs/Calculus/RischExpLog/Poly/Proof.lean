module

public import SympyProofs.Calculus.RischExpLog.Poly.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Polynomials in Mathlib's terms: Hex's formal derivative is Mathlib's partial derivative, and
`lift` puts a polynomial into the constant coefficients in the new variable `0`. -/

@[expose] public section

open HexPolyTheory (toPolynomial_C)

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory

namespace Poly

variable {n : ℕ}

theorem monoEquiv_succAt (i : Fin n) (m : Mono n) :
    HexMvPolyTheory.monoEquiv (Mono.succAt i m) =
      HexMvPolyTheory.monoEquiv m + Finsupp.single i 1 := by
  simp [Mono.succAt]

/-- Hex's formal derivative is Mathlib's partial derivative. -/
theorem toMvPolynomial_derivative (i : Fin n) (p : Poly n) :
    HexMvPolyTheory.toMvPolynomial (MvPoly.derivative i p) =
      MvPolynomial.pderiv i (HexMvPolyTheory.toMvPolynomial p) := by
  apply MvPolynomial.ext
  intro d
  rcases HexMvPolyTheory.monoEquiv.surjective d with ⟨m, rfl⟩
  rw [HexMvPolyTheory.coeff_toMvPolynomial, MvPoly.coeff_derivative,
    MvPolynomial.coeff_pderiv, ← monoEquiv_succAt, HexMvPolyTheory.coeff_toMvPolynomial]
  simp [Mono.degreeOf, mul_comm]

theorem derivative_add (i : Fin n) (p q : Poly n) :
    MvPoly.derivative i (p + q) = MvPoly.derivative i p + MvPoly.derivative i q :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative])

theorem derivative_mul (i : Fin n) (p q : Poly n) :
    MvPoly.derivative i (p * q) = MvPoly.derivative i p * q + p * MvPoly.derivative i q :=
  HexMvPolyTheory.toMvPolynomial_injective (by
    simp [toMvPolynomial_derivative, Derivation.leibniz, add_comm, mul_comm])

theorem derivative_zero (i : Fin n) : MvPoly.derivative i (0 : Poly n) = 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative])

theorem derivative_C (i : Fin n) (c : ℤ) : MvPoly.derivative i (C c : Poly n) = 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative, C])

theorem derivative_X (i j : Fin n) :
    MvPoly.derivative i (X j : Poly n) = if j = i then C 1 else 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by
    rw [toMvPolynomial_derivative]
    simp only [X, HexMvPolyTheory.toMvPolynomial_X, MvPolynomial.pderiv_X, Pi.single_apply]
    split <;> simp [C])

/-- Mathlib's polynomials in `n` variables as the constant coefficients in a new variable `0`.
-/
noncomputable def mvLift {R : Type} [CommRing R] :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) R :=
  (MvPolynomial.finSuccEquiv R n).symm.toRingHom.comp Polynomial.C

theorem mvLift_injective {R : Type} [CommRing R] : Function.Injective (mvLift (R := R) (n := n)) :=
  (MvPolynomial.finSuccEquiv R n).symm.injective.comp Polynomial.C_injective

theorem mvLift_C {R : Type} [CommRing R] (c : R) :
    mvLift (MvPolynomial.C c : MvPolynomial (Fin n) R) = MvPolynomial.C c :=
  RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C n) c

theorem mvLift_X {R : Type} [CommRing R] (i : Fin n) :
    mvLift (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X i.succ := by
  change (MvPolynomial.finSuccEquiv R n).symm (Polynomial.C (MvPolynomial.X i)) = _
  rw [AlgEquiv.symm_apply_eq, MvPolynomial.finSuccEquiv_X_succ]

/-- `lift` is `mvLift` in Mathlib's polynomials. -/
theorem toMvPolynomial_lift (p : Poly n) :
    HexMvPolyTheory.toMvPolynomial (lift p) = mvLift (HexMvPolyTheory.toMvPolynomial p) := by
  apply (MvPolynomial.finSuccEquiv ℤ n).injective
  rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), lift, ofUni,
    MvPoly.toUnivariate_ofUnivariate]
  simp [mvLift, Bridge.recursiveMap_eq, toPolynomial_C]

end Poly

end SympyProofs.Calculus.RischExpLog
