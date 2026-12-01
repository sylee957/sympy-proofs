module

public import SympyProofs.Calculus.RischExpLog.Model.ExtendFrac
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.Ring

/-! The derivation of a step `F(θ)`: for a field of fractions `L` of `F[X]`, with `θ` the image of
`X`, `stepDer D θ'` is the derivation of `L` that extends the derivation `D` of `F` and sends `θ`
to `θ'` (`StepDerSpec`, `stepDer_spec`), and it is the only one (`stepDer_unique`). It is `D` on
the coefficients plus `p′(θ) θ'` on the polynomials, extended to their field of fractions by
`extendFrac`; that body is `@[no_expose]`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

section StepDer

open Polynomial

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L]

/-- The derivation of `F[X]` that applies `D` to the coefficients. -/
noncomputable def coeffDer (D : Derivation ℤ F F) : Derivation ℤ F[X] F[X] :=
  letI : Differential F := ⟨D⟩
  Differential.mapCoeffs

theorem coeffDer_C (D : Derivation ℤ F F) (a : F) : coeffDer D (C a) = C (D a) := by
  let _ : Differential F := ⟨D⟩
  exact Differential.mapCoeffs_C a

theorem coeffDer_X (D : Derivation ℤ F F) : coeffDer D (X : F[X]) = 0 := by
  let _ : Differential F := ⟨D⟩
  exact Differential.mapCoeffs_X

theorem coeff_coeffDer (D : Derivation ℤ F F) (p : F[X]) (i : ℕ) :
    (coeffDer D p).coeff i = D (p.coeff i) := by
  let _ : Differential F := ⟨D⟩
  exact Differential.coeff_mapCoeffs p i

/-- The derivation of `F[X]` into `L` that applies `D` to the coefficients and sends `X` to
`θ'`. -/
noncomputable def polyStepDer (D : Derivation ℤ F F) (θ' : L) : Derivation ℤ F[X] L :=
  Derivation.mk' (AddMonoidHom.mk'
    (fun p => algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ')
    fun p q => by simp only [map_add, add_mul]; ring).toIntLinearMap fun p q => by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, Derivation.leibniz,
      smul_eq_mul, derivative_mul, map_add, map_mul, Algebra.smul_def]
    ring

theorem polyStepDer_apply (D : Derivation ℤ F F) (θ' : L) (p : F[X]) :
    polyStepDer D θ' p =
      algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ' :=
  rfl

/-- **The derivation of `F(θ)` that extends `D` and sends `θ` to `θ'`**, for a field of fractions
`L` of `F[X]`, with `θ` the image of `X`. -/
structure StepDerSpec (D : Derivation ℤ F F) (θ' : L) (D' : Derivation ℤ L L) : Prop where
  /-- It extends `D`. -/
  map_C (a : F) : D' (algebraMap F[X] L (C a)) = algebraMap F[X] L (C (D a))
  /-- It sends `θ` to `θ'`. -/
  map_X : D' (algebraMap F[X] L X) = θ'

variable [IsFractionRing F[X] L]

/-- **The derivation of `F(θ)`** that extends `D` and sends `θ` to `θ'`: `D` on the coefficients
plus `p′(θ) θ'` on the polynomials, extended to the fractions by the quotient rule. Its body is
visible only in this file; other files use `stepDer_spec`, `stepDer_unique` and the lemmas
below. -/
@[no_expose]
noncomputable def stepDer (D : Derivation ℤ F F) (θ' : L) : Derivation ℤ L L :=
  extendFrac (polyStepDer D θ')

/-- On a polynomial `p`, `stepDer D θ'` is `D` on the coefficients plus `p′(θ) θ'`. -/
theorem stepDer_algebraMap (D : Derivation ℤ F F) (θ' : L) (p : F[X]) :
    stepDer D θ' (algebraMap F[X] L p) =
      algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ' := by
  unfold stepDer
  exact extendFrac_algebraMap _ p

/-- **What `stepDer` is.** -/
theorem stepDer_spec (D : Derivation ℤ F F) (θ' : L) : StepDerSpec D θ' (stepDer D θ') where
  map_C a := by
    rw [stepDer_algebraMap, coeffDer_C, derivative_C, map_zero, zero_mul, add_zero]
  map_X := by
    rw [stepDer_algebraMap, coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]

/-- **`stepDer` is unique.** A derivation that meets the specification agrees with the
construction on `F[X]`, by induction, and so on the fractions by `extendFrac_unique`. -/
theorem stepDer_unique {D : Derivation ℤ F F} {θ' : L} {D' : Derivation ℤ L L}
    (h : StepDerSpec D θ' D') : D' = stepDer D θ' := by
  unfold stepDer
  refine extendFrac_unique _ D' fun p => ?_
  induction p using Polynomial.induction_on with
  | C a =>
    rw [h.map_C, polyStepDer_apply, coeffDer_C, derivative_C, map_zero, zero_mul, add_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial m a hm =>
    have hθ : polyStepDer D θ' X = θ' := by
      rw [polyStepDer_apply, coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]
    rw [show C a * X ^ (m + 1) = C a * X ^ m * X by ring, map_mul, Derivation.leibniz D',
      leibniz_algebraMap (polyStepDer D θ'), hm, h.map_X, hθ, smul_eq_mul, smul_eq_mul]

/-- `stepDer` is characterized by the specification. -/
theorem stepDerSpec_iff {D : Derivation ℤ F F} {θ' : L} {D' : Derivation ℤ L L} :
    StepDerSpec D θ' D' ↔ D' = stepDer D θ' :=
  ⟨stepDer_unique, fun h => h ▸ stepDer_spec D θ'⟩

/-- `stepDer D θ'` extends `D`. -/
theorem stepDer_C (D : Derivation ℤ F F) (θ' : L) (a : F) :
    stepDer D θ' (algebraMap F[X] L (C a)) = algebraMap F[X] L (C (D a)) :=
  (stepDer_spec D θ').map_C a

/-- `stepDer D θ'` sends `θ` to `θ'`. -/
theorem stepDer_X (D : Derivation ℤ F F) (θ' : L) : stepDer D θ' (algebraMap F[X] L X) = θ' :=
  (stepDer_spec D θ').map_X

end StepDer

end SympyProofs.Calculus.RischExpLog
