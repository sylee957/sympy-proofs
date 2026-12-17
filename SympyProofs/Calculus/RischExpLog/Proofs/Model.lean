module

public import SympyProofs.Calculus.RischExpLog.Programs.Tower
public import SympyProofs.Calculus.RischExpLog.Proofs.Derivation
public import SympyProofs.Calculus.RischExpLog.Proofs.Field
public import SympyProofs.Calculus.RischExpLog.Proofs.Step
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
import all SympyProofs.Calculus.RischExpLog.Programs.Tower

/-! The model of a tower, rational functions over a field `k` of constants, with its derivation; the
statements about elementary integrals; and the laws of the programs of `Programs/Tower`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! A derivation of a domain `A` into its field of fractions `F` extends to a derivation of `F` by
the quotient rule (`extendFrac`), and only one derivation of `F` agrees with it on `A`
(`extendFrac_unique`). Mathlib has no such extension; `modelDer` and `stepDer` are built with it.
Derivations of fields are over `ℤ`, as in Mathlib's `Differential`. -/

section ExtendFracPart

section Extend

variable {R A F : Type} [CommRing R] [CommRing A] [Field F] [Algebra R A] [Algebra A F]
  [Module R F]

/-- The Leibniz rule of a derivation from `A` into an `A`-algebra, by `algebraMap`. -/
theorem leibniz_algebraMap (d : Derivation R A F) (a b : A) :
    d (a * b) = algebraMap A F a * d b + algebraMap A F b * d a := by
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]

/-- The quotient rule for `d`: the value it gives at `a / b`. -/
noncomputable def quotientRule (d : Derivation R A F) (a b : A) : F :=
  (d a * algebraMap A F b - algebraMap A F a * d b) / algebraMap A F b ^ 2

variable [IsFractionRing A F]

theorem algebraMap_ne_zero {b : A} (hb : b ≠ 0) : algebraMap A F b ≠ 0 := fun h0 =>
  hb (IsFractionRing.injective A F (by rw [h0, map_zero]))

/-- The quotient rule gives the same value on fractions with the same value. -/
theorem quotientRule_eq (d : Derivation R A F) {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : algebraMap A F a / algebraMap A F b = algebraMap A F a' / algebraMap A F b') :
    quotientRule d a b = quotientRule d a' b' := by
  have hB := algebraMap_ne_zero (F := F) hb
  have hB' := algebraMap_ne_zero (F := F) hb'
  have e1 : algebraMap A F a * algebraMap A F b' = algebraMap A F a' * algebraMap A F b := by
    rwa [div_eq_div_iff hB hB'] at h
  have e1' : a * b' = a' * b := IsFractionRing.injective A F (by rw [map_mul, map_mul, e1])
  have e2 := congrArg d e1'
  rw [leibniz_algebraMap, leibniz_algebraMap] at e2
  unfold quotientRule
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  linear_combination (algebraMap A F b * algebraMap A F b') * e2 -
    (d b * algebraMap A F b' + d b' * algebraMap A F b) * e1

variable [IsDomain A]

/-- The extension of `d` to the field of fractions, at one element. -/
noncomputable def extendFracFun (d : Derivation R A F) (x : F) : F :=
  quotientRule d (IsLocalization.sec (nonZeroDivisors A) x).1
    (IsLocalization.sec (nonZeroDivisors A) x).2

theorem extendFracFun_div (d : Derivation R A F) {a b : A} (hb : b ≠ 0) :
    extendFracFun d (algebraMap A F a / algebraMap A F b) = quotientRule d a b := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors A) (algebraMap A F a / algebraMap A F b)
  have hs2 : ((IsLocalization.sec (nonZeroDivisors A)
      (algebraMap A F a / algebraMap A F b)).2 : A) ≠ 0 := nonZeroDivisors.ne_zero (Subtype.prop _)
  refine quotientRule_eq d hs2 hb ?_
  rw [← hs, mul_div_cancel_right₀ _ (algebraMap_ne_zero hs2)]

/-- Every element of the field of fractions is a quotient. -/
theorem exists_div (x : F) : ∃ a b : A, b ≠ 0 ∧ x = algebraMap A F a / algebraMap A F b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩

/-- The derivation of the field of fractions that extends `d` by the quotient rule. -/
noncomputable def extendFrac (d : Derivation R A F) : Derivation ℤ F F :=
  Derivation.mk' (AddMonoidHom.mk' (extendFracFun d) fun x y => by
    obtain ⟨a, b, hb, rfl⟩ := exists_div (A := A) x
    obtain ⟨c, e, he, rfl⟩ := exists_div (A := A) y
    have hB := algebraMap_ne_zero (F := F) hb
    have hE := algebraMap_ne_zero (F := F) he
    have hsum : algebraMap A F a / algebraMap A F b + algebraMap A F c / algebraMap A F e =
        algebraMap A F (a * e + c * b) / algebraMap A F (b * e) := by
      rw [div_add_div _ _ hB hE, map_add, map_mul, map_mul, map_mul]
      ring
    rw [hsum, extendFracFun_div d (mul_ne_zero hb he), extendFracFun_div d hb,
      extendFracFun_div d he]
    unfold quotientRule
    rw [map_add, leibniz_algebraMap, leibniz_algebraMap, leibniz_algebraMap]
    simp only [map_add, map_mul]
    field_simp
    ring).toIntLinearMap fun x y => by
    obtain ⟨a, b, hb, rfl⟩ := exists_div (A := A) x
    obtain ⟨c, e, he, rfl⟩ := exists_div (A := A) y
    have hB := algebraMap_ne_zero (F := F) hb
    have hE := algebraMap_ne_zero (F := F) he
    have hprod : algebraMap A F a / algebraMap A F b * (algebraMap A F c / algebraMap A F e) =
        algebraMap A F (a * c) / algebraMap A F (b * e) := by
      rw [div_mul_div_comm, map_mul, map_mul]
    change extendFracFun d _ = _ • extendFracFun d _ + _ • extendFracFun d _
    rw [hprod, extendFracFun_div d (mul_ne_zero hb he), extendFracFun_div d hb,
      extendFracFun_div d he]
    unfold quotientRule
    rw [leibniz_algebraMap, leibniz_algebraMap]
    simp only [map_mul, smul_eq_mul]
    field_simp
    ring

theorem extendFrac_div (d : Derivation R A F) {a b : A} (hb : b ≠ 0) :
    extendFrac d (algebraMap A F a / algebraMap A F b) = quotientRule d a b :=
  extendFracFun_div d hb

/-- `extendFrac d` extends `d`. -/
theorem extendFrac_algebraMap (d : Derivation R A F) (a : A) :
    extendFrac d (algebraMap A F a) = d a := by
  have h := extendFrac_div d (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h, quotientRule, map_one, d.map_one_eq_zero]
  simp

/-- A derivation of the field of fractions is determined by its values on `A`. -/
theorem extendFrac_unique (d : Derivation R A F) (D : Derivation ℤ F F)
    (h : ∀ a, D (algebraMap A F a) = d a) : D = extendFrac d := by
  ext x
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := A) x
  have hB := algebraMap_ne_zero (F := F) hb
  rw [extendFrac_div d hb, Derivation.leibniz_div, h, h, quotientRule]
  simp only [smul_eq_mul]
  field_simp

end Extend

/-- The quotient rule for a derivation of a field. -/
theorem der_div {F : Type} [Field F] (D : Derivation ℤ F F) (a b : F) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · field_simp

end ExtendFracPart

/-! The derivation of a step `F(θ)`: for a field of fractions `L` of `F[X]`, with `θ` the image of
`X`, `stepDer D θ'` is the derivation of `L` that extends the derivation `D` of `F` and sends `θ`
to `θ'` (`StepDerSpec`, `stepDer_spec`), and it is the only one (`stepDer_unique`). It is `D` on
the coefficients plus `p′(θ) θ'` on the polynomials, extended to their field of fractions by
`extendFrac`; that body is `@[no_expose]`. -/

section StepDerPart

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

end StepDerPart

/-! The derivation of the model: `modelDer w` is the derivation of `Model k n` that vanishes on `k`
and sends generator `i` to `w i` (`ModelDerSpec`, `modelDer_spec`), and it is the only one
(`modelDer_unique`). It is `mkDerivation` on the polynomials, extended to their field of fractions
by `extendFrac`; that body is `@[no_expose]`. -/

section ModelDerPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section ModelDer

variable {k : Type} [Field k] {n : ℕ}

/-- **The derivation of the model with the derivatives `w`**: it vanishes on `k` and sends
generator `i` to `w i`. -/
structure ModelDerSpec (w : Fin n → Model k n) (D : Derivation ℤ (Model k n) (Model k n)) :
    Prop where
  /-- The constants `k` have derivative `0`. -/
  map_const (c : k) : D (algebraMap k (Model k n) c) = 0
  /-- Generator `i` has derivative `w i`. -/
  map_X (i : Fin n) :
    D (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i)) = w i

theorem algebraMap_C_eq (c : k) :
    algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.C c) =
      algebraMap k (Model k n) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Model k n),
    MvPolynomial.algebraMap_eq]

/-- **The derivation of the model** that vanishes on `k` and sends generator `i` to `w i`:
`mkDerivation` on the polynomials, extended to the fractions by the quotient rule. Its body is
visible only in this file; other files use `modelDer_spec`, `modelDer_unique` and the lemmas
below. -/
@[no_expose]
noncomputable def modelDer (w : Fin n → Model k n) : Derivation ℤ (Model k n) (Model k n) :=
  extendFrac (MvPolynomial.mkDerivation k w)

/-- On a polynomial `p`, `modelDer w` is `mkDerivation`. -/
theorem modelDer_algebraMap (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    modelDer w (algebraMap _ (Model k n) p) = MvPolynomial.mkDerivation k w p := by
  unfold modelDer
  exact extendFrac_algebraMap _ p

/-- **What `modelDer` is.** -/
theorem modelDer_spec (w : Fin n → Model k n) : ModelDerSpec w (modelDer w) where
  map_const c := by rw [← algebraMap_C_eq, modelDer_algebraMap, MvPolynomial.derivation_C]
  map_X i := by rw [modelDer_algebraMap, MvPolynomial.mkDerivation_X]

/-- **`modelDer` is unique.** A derivation that meets the specification is `mkDerivation` on the
polynomials, by induction, and so on the fractions by `extendFrac_unique`. -/
theorem modelDer_unique {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)}
    (h : ModelDerSpec w D) : D = modelDer w := by
  unfold modelDer
  refine extendFrac_unique _ D fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a => rw [algebraMap_C_eq, h.map_const, MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h.map_X,
      MvPolynomial.mkDerivation_X, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]

/-- `modelDer` is characterized by the specification. -/
theorem modelDerSpec_iff {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)} :
    ModelDerSpec w D ↔ D = modelDer w :=
  ⟨modelDer_unique, fun h => h ▸ modelDer_spec w⟩

theorem modelDer_X (w : Fin n → Model k n) (i : Fin n) :
    modelDer w (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i)) = w i :=
  (modelDer_spec w).map_X i

/-- The constants `k` have derivative `0`. -/
theorem modelDer_const (w : Fin n → Model k n) (c : k) :
    modelDer w (algebraMap k (Model k n) c) = 0 :=
  (modelDer_spec w).map_const c

/-- On a polynomial, the derivation of the model is `Σᵢ ∂p/∂xᵢ · w i`. -/
theorem mkDerivation_eq_sum (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.mkDerivation k w p =
      ∑ i, algebraMap _ (Model k n) (MvPolynomial.pderiv i p) * w i := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X, hp, Algebra.smul_def, Algebra.smul_def]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    have hs : ∑ x, algebraMap (MvPolynomial (Fin n) k) (Model k n) p *
        algebraMap (MvPolynomial (Fin n) k) (Model k n)
          ((Pi.single x 1 : Fin n → MvPolynomial (Fin n) k) j) * w x =
        algebraMap (MvPolynomial (Fin n) k) (Model k n) p * w j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => by
        rw [Pi.single_eq_of_ne (Ne.symm hb), map_zero, mul_zero, zero_mul]]
      rw [Pi.single_eq_same, map_one, mul_one]
    rw [hs]
    simp only [mul_assoc]

/-- At height `0` the derivation of the model is `0`: there are no generators. -/
theorem modelDer_height_zero (w : Fin 0 → Model k 0) (x : Model k 0) : modelDer w x = 0 := by
  obtain ⟨p, q, _, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) x
  rw [der_div, modelDer_algebraMap, modelDer_algebraMap, mkDerivation_eq_sum,
    mkDerivation_eq_sum]
  simp

end ModelDer

end ModelDerPart

/-! Statements about a field `F` with a derivation `D`, with no tower and no Hex: the theorems of
the integrator are stated with them.

* `ConstantsAre k D`: the constants of `D` are exactly `k`.
* `HasLiouvilleForm D f`: `f = Σⱼ cⱼ · D uⱼ / uⱼ + D v` with constants `cⱼ`, the form in
  Mathlib's `IsLiouville`.
* `ElementaryForm F`: an answer `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` over `F`, and
  `a.Integrates D f`: the roots `β` are constants, no `Sⱼ(β)` vanishes, and
  `D v + Σⱼ Σ β · D (Sⱼ(β)) / Sⱼ(β) = f`. It gives a Liouville form of `f`.
* `IsElementary F E`: `E` is a finite tower of elementary steps over `F`, each algebraic, a
  logarithm or an exponential of an element of the field below, and each adding no constants.
  `HasElementaryIntegral D f`: `f` has an antiderivative in an elementary extension of `F`. -/

section FormsPart

section Forms

variable {F : Type} [Field F]

/-- The constants of `D` are exactly `k`: every element with derivative `0` comes from `k`. -/
def ConstantsAre (k : Type) [Field k] [Algebra k F] (D : Derivation ℤ F F) : Prop :=
  ∀ x : F, D x = 0 → x ∈ Set.range (algebraMap k F)

/-- A Liouville form of `f` for `D`: `f = Σⱼ cⱼ · D uⱼ / uⱼ + D v`, with constants `cⱼ`. It is the
form in Mathlib's `IsLiouville`, where `D uⱼ / uⱼ` is `logDeriv uⱼ`. -/
def HasLiouvilleForm (D : Derivation ℤ F F) (f : F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ j, D (c j) = 0) (u : ι → F) (v : F),
    f = ∑ j, c j * (D (u j) / u j) + D v

variable {D : Derivation ℤ F F}

theorem HasLiouvilleForm.add {f g : F} (hf : HasLiouvilleForm D f) (hg : HasLiouvilleForm D g) :
    HasLiouvilleForm D (f + g) := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := hf
  obtain ⟨ι', _, c', hc', u', v', rfl⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', ?_, Sum.elim u u', v + v', ?_⟩
  · rintro (j | j)
    · exact hc j
    · exact hc' j
  · rw [Fintype.sum_sum_type, map_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

theorem HasLiouvilleForm.der (v : F) : HasLiouvilleForm D (D v) :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), Empty.elim, v, by simp⟩

theorem HasLiouvilleForm.zero : HasLiouvilleForm D (0 : F) := by
  simpa using HasLiouvilleForm.der (D := D) (0 : F)

/-- One logarithm `c log u`, with `c` a constant. -/
theorem HasLiouvilleForm.log {c u : F} (hc : D c = 0) : HasLiouvilleForm D (c * (D u / u)) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => hc, fun _ => u, 0, by simp⟩

theorem HasLiouvilleForm.multiset_sum (s : Multiset F) (h : ∀ x ∈ s, HasLiouvilleForm D x) :
    HasLiouvilleForm D s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using HasLiouvilleForm.zero (D := D)
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem HasLiouvilleForm.list_sum (l : List F) (h : ∀ x ∈ l, HasLiouvilleForm D x) :
    HasLiouvilleForm D l.sum := by
  rw [← Multiset.sum_coe]
  exact HasLiouvilleForm.multiset_sum _ h

theorem HasLiouvilleForm.neg {f : F} (hf : HasLiouvilleForm D f) : HasLiouvilleForm D (-f) := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := hf
  refine ⟨ι, inferInstance, fun j => -c j, fun j => by rw [map_neg, hc j, neg_zero], u, -v, ?_⟩
  rw [map_neg, neg_add, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

theorem HasLiouvilleForm.sub {f g : F} (hf : HasLiouvilleForm D f) (hg : HasLiouvilleForm D g) :
    HasLiouvilleForm D (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- For the zero derivation only `0` has a Liouville form. -/
theorem HasLiouvilleForm.eq_zero (hD : ∀ x, D x = 0) {f : F} (hf : HasLiouvilleForm D f) :
    f = 0 := by
  obtain ⟨ι, _, c, -, u, v, rfl⟩ := hf
  simp [hD]

end Forms

section Answers

open Polynomial

variable {F : Type} [Field F]

/-- An elementary form `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` over `F`. -/
structure ElementaryForm (F : Type) [Field F] where
  /-- The rational part `v`. -/
  rational : F
  /-- The pairs `(Rⱼ, Sⱼ)`. -/
  logs : List (F[X] × F[X])

/-- The derivative of `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` when the roots `β` are constants:
`D v + Σⱼ Σ_{Rⱼ(β) = 0} β · D (Sⱼ(β)) / Sⱼ(β)`. -/
noncomputable def ElementaryForm.deriv (D : Derivation ℤ F F) (a : ElementaryForm F) : F :=
  D a.rational + (a.logs.map fun (R, S) =>
    (R.roots.map fun β => β * D (S.eval β) / S.eval β).sum).sum

/-- **`a` is an integral of `f`**: the roots `β` of each `Rⱼ` are constants, no `Sⱼ(β)` vanishes,
and the derivative of `a` is `f`. -/
structure ElementaryForm.Integrates (D : Derivation ℤ F F) (a : ElementaryForm F) (f : F) :
    Prop where
  /-- The roots `β` are constants. -/
  root_const : ∀ R S, (R, S) ∈ a.logs → ∀ β ∈ R.roots, D β = 0
  /-- No `Sⱼ(β)` vanishes. -/
  eval_ne_zero : ∀ R S, (R, S) ∈ a.logs → ∀ β ∈ R.roots, S.eval β ≠ 0
  /-- The derivative of `a` is `f`. -/
  deriv_eq : a.deriv D = f

/-- An elementary integral is a Liouville form: `β · D (S(β)) / S(β)` is a constant times a
logarithmic derivative. -/
theorem ElementaryForm.Integrates.hasLiouvilleForm {D : Derivation ℤ F F} {a : ElementaryForm F}
    {f : F} (h : a.Integrates D f) : HasLiouvilleForm D f := by
  rw [← h.deriv_eq, ElementaryForm.deriv]
  refine (HasLiouvilleForm.der _).add (HasLiouvilleForm.list_sum _ fun x hx => ?_)
  obtain ⟨⟨R, S⟩, hl, rfl⟩ := List.mem_map.mp hx
  refine HasLiouvilleForm.multiset_sum _ fun y hy => ?_
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hy
  rw [mul_div_assoc]
  exact HasLiouvilleForm.log (h.root_const R S hl β hβ)

end Answers

section Elementary

open Differential IntermediateField

/-- One elementary step `K / F` that adds no constants: `K` is finite over `F`, or `K = F(θ)` for
a logarithm `θ′ = a′ / a` or an exponential `θ′ = u′ θ` of an element of `F`. -/
structure IsElementaryStep (F K : Type) [Field F] [Field K] [Differential F] [Differential K]
    [Algebra F K] : Prop where
  /-- The step adds no constants. -/
  constants : ContainConstants F K
  /-- The step is algebraic, a logarithm or an exponential. -/
  gen : FiniteDimensional F K ∨ ∃ θ : K, F⟮θ⟯ = ⊤ ∧
    ((∃ a : F, θ′ = algebraMap F K (Differential.logDeriv a)) ∨
      ∃ u : F, θ′ = algebraMap F K u′ * θ)

/-- An elementary extension `E / F`: a finite tower of elementary steps. -/
inductive IsElementary (F : Type) [Field F] [Differential F] :
    (E : Type) → [Field E] → [Differential E] → [Algebra F E] → Prop
  /-- `F` itself. -/
  | refl : IsElementary F F
  /-- One more elementary step `E / K` over an elementary extension `K / F`. -/
  | step {K E : Type} [Field K] [Differential K] [Algebra F K] [Field E] [Differential E]
      [Algebra K E] [DifferentialAlgebra K E] [Algebra F E] [IsScalarTower F K E] :
      IsElementary F K → IsElementaryStep K E → IsElementary F E

/-- **`f` has an elementary integral**: an antiderivative in an elementary extension of `F`, with
the derivation `D`. -/
def HasElementaryIntegral {F : Type} [Field F] (D : Derivation ℤ F F) (f : F) : Prop :=
  letI : Differential F := ⟨D⟩
  ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra F E),
    IsElementary F E ∧ ∃ y : E, y′ = algebraMap F E f

end Elementary

end FormsPart

/-! The model of a tower over a field `k` of constants.

* `Model k n` is the field of rational functions in `n` variables over `k`, and `modelDer w` is
  its derivation that vanishes on `k` and sends generator `i` to `w i`.
* `K.val` maps a tower into the model. It is injective and commutes with `der`. `polyVal` reads a
  polynomial over the field of a tower in the model, coefficient by coefficient.
* The step in the model: `Model k (n + 1)` is the field of fractions of `(Model k n)[X]`, with
  `X` the newest generator, and its derivation is `stepDer`, the derivation of `F(θ)` that
  extends the one of `F` by `θ′`. `stepVal` reads `K.stepHom` in the model.
* The derivation of a tower in the model, `Tower.derivation`, one generator at a time by
  `stepDer`, and its admissibility. -/

section ModelLawsPart

open HexPolyTheory (coeff_toPolynomial toPolynomial toPolynomial_C toPolynomial_add
  toPolynomial_derivative toPolynomial_monomial toPolynomial_mul toPolynomial_one toPolynomial_sub
  toPolynomial_zero)

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex
open scoped HexMvPolyTheory


section Val

variable {nc : ℕ}

/-- `ℤ` inside the constants `K nc`. -/
noncomputable def K.constHom : ℤ →+* K nc := (K.polyEmbed (n := nc)).comp MvPolynomial.C

variable (k : Type) [Field k] [Algebra (K nc) k] {n : ℕ}

/-- `ℤ` inside `k`, through the constants `K nc`. -/
noncomputable def coeffHom : ℤ →+* k := (algebraMap (K nc) k).comp K.constHom

/-- The polynomials over `ℤ` in the generators and the constants, read over `k`: the generators
are the variables of the model, and each constant variable is its value in `k`. -/
noncomputable def mvVal : MvPolynomial (Fin (nc + n)) ℤ →+* MvPolynomial (Fin n) k :=
  (MvPolynomial.map ((algebraMap (K nc) k).comp (K.polyEmbed (n := nc)))).comp
    ((MvPolynomial.sumAlgEquiv ℤ (Fin n) (Fin nc)).toRingEquiv.toRingHom.comp
      (MvPolynomial.rename splitVar).toRingHom)

theorem mvVal_C (r : ℤ) :
    mvVal k (MvPolynomial.C r : MvPolynomial (Fin (nc + n)) ℤ) =
      MvPolynomial.C (coeffHom (nc := nc) k r) := by
  simp [mvVal, coeffHom, K.constHom]

theorem mvVal_X (i : Fin (nc + n)) :
    mvVal k (MvPolynomial.X i : MvPolynomial (Fin (nc + n)) ℤ) =
      if h : i.val < n then MvPolynomial.X ⟨i, h⟩
      else MvPolynomial.C (algebraMap (K nc) k (K.gen ⟨i - n, by have := i.isLt; omega⟩)) := by
  simp only [mvVal, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.rename_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv]
  unfold splitVar
  split_ifs with h
  · simp [MvPolynomial.sumAlgEquiv_X_inl]
  · simp [MvPolynomial.sumAlgEquiv_X_inr, K.polyEmbed_X]

theorem mvMap_eq_zero_iff {σ A B C : Type} [CommSemiring A] [CommSemiring B] [CommSemiring C]
    {f : A →+* B} {g : A →+* C} (h : ∀ a, f a = 0 ↔ g a = 0) (Q : MvPolynomial σ A) :
    MvPolynomial.map f Q = 0 ↔ MvPolynomial.map g Q = 0 := by
  constructor <;> intro hQ <;> ext m <;>
    simpa [MvPolynomial.coeff_map, h] using congrArg (fun Q => Q.coeff m) hQ

theorem pderiv_mvVal_X (j : Fin n) (i : Fin (nc + n)) :
    MvPolynomial.pderiv (R := k) j
        (mvVal (nc := nc) k (MvPolynomial.X i : MvPolynomial (Fin (nc + n)) ℤ)) =
      mvVal (nc := nc) k (MvPolynomial.pderiv (Fin.castLE (Nat.le_add_left n nc) j)
        (MvPolynomial.X i : MvPolynomial (Fin (nc + n)) ℤ)) := by
  rw [mvVal_X, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : i.val < n
  · simp only [h, dite_true, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hij : i = Fin.castLE (Nat.le_add_left n nc) j
    · simp [hij]
    · have e : (⟨i, h⟩ : Fin n) ≠ j := fun h' => hij (Fin.ext (by rw [← h']; rfl))
      simp [e, hij]
  · simp only [h, dite_false, MvPolynomial.pderiv_C]
    have hij : i ≠ Fin.castLE (Nat.le_add_left n nc) j := fun h' =>
      h (by rw [h']; exact j.isLt)
    simp [hij]

/-- The chain rule at a generator: a constant variable has derivative `0` in the model. -/
theorem pderiv_mvVal (j : Fin n) (P : MvPolynomial (Fin (nc + n)) ℤ) :
    MvPolynomial.pderiv (R := k) j (mvVal k P) =
      mvVal k (MvPolynomial.pderiv (Fin.castLE (Nat.le_add_left n nc) j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [mvVal_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, pderiv_mvVal_X, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

variable [AlphaFits pα nc]

/-- `mvVal` has the kernel of the value over `ℤ[α]`. -/
theorem mvVal_eq_zero {P : MvPolynomial (Fin (nc + n)) ℤ} :
    mvVal (nc := nc) k P = 0 ↔ repEval pα (nc + n) P = 0 := by
  have hf : ∀ c, ((algebraMap (K nc) k).comp (K.polyEmbed (n := nc))) c = 0 ↔
      repEval pα nc c = 0 := fun c => by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (algebraMap (K nc) k).injective, K.polyEmbed_eq_zero]
  change MvPolynomial.map _ _ = 0 ↔ _
  rw [mvMap_eq_zero_iff hf, RingHom.comp_apply]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [map_repEval_sumAlgEquiv, map_eq_zero_iff _ (AlgEquiv.injective _),
    map_eq_zero_iff _ (MvPolynomial.rename_injective _ splitVar_injective)]

/-- Values in `RepRing p (nc + n)`, read over `k`. -/
noncomputable def repVal : RepRing pα (nc + n) →+* MvPolynomial (Fin n) k :=
  Ideal.Quotient.lift _ (mvVal k) fun _ hP => (mvVal_eq_zero k).mpr (RingHom.mem_ker.mp hP)

theorem repVal_mk (q : MvPolynomial (Fin (nc + n)) ℤ) :
    repVal k (RepRing.mk pα (nc + n) q) = mvVal k q :=
  Ideal.Quotient.lift_mk _ _ _

theorem repVal_injective : Function.Injective (repVal (pα := pα) (nc := nc) k (n := n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨q, rfl⟩ := RepRing.mk_surjective z
  rw [repVal_mk, mvVal_eq_zero] at hz
  exact RepRing.mk_eq_zero.mpr hz

/-- The model of `K (nc + n)` inside the model over `k`. -/
noncomputable def modelMap : KModel pα (nc + n) →+* Model k n :=
  IsFractionRing.lift (A := RepRing pα (nc + n))
    (g := (algebraMap (MvPolynomial (Fin n) k) (Model k n)).comp (repVal k))
    ((IsFractionRing.injective _ (Model k n)).comp (repVal_injective k))

theorem modelMap_algebraMap (q : MvPolynomial (Fin (nc + n)) ℤ) :
    modelMap k (algebraMap _ (KModel pα (nc + n)) (RepRing.mk pα (nc + n) q)) =
      algebraMap _ (Model k n) (mvVal k q) := by
  rw [modelMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply, repVal_mk]

/-- The value of an element of the tower in the model over `k`. -/
noncomputable def K.val : K (nc + n) →+* Model k n := (modelMap k).comp K.toModelHom

/-- `K.val` is injective, as a homomorphism of fields. -/
theorem K.val_injective : Function.Injective (K.val (pα := pα) (nc := nc) k (n := n)) :=
  (K.val (nc := nc) k (n := n)).injective

theorem K.val_ofPoly (p : Poly (nc + n)) :
    K.val k (K.ofPoly p) =
      algebraMap _ (Model k n) (mvVal k (HexMvPolyTheory.toMvPolynomial p)) := by
  rw [K.val, RingHom.comp_apply, K.toModelHom_apply, K.toModel_ofPoly, Poly.toModel, Poly.val,
    modelMap_algebraMap]

/-- A generator is its variable of the model, and a constant variable is its value in `k`. -/
theorem K.val_gen (i : Fin (nc + n)) :
    K.val k (K.gen i : K (nc + n)) =
      algebraMap (MvPolynomial (Fin n) k) (Model k n)
        (mvVal k (MvPolynomial.X i : MvPolynomial (Fin (nc + n)) ℤ)) := by
  rw [K.gen, K.val_ofPoly]
  simp [Poly.X]

theorem K.val_polyDer (v : Fin n → K (nc + n)) (p : Poly (nc + n)) :
    K.val k (K.polyDer v p) = modelDer (fun i => K.val k (v i)) (K.val k (K.ofPoly p)) := by
  rw [K.val_ofPoly, modelDer_algebraMap, mkDerivation_eq_sum, K.polyDer_eq_sum, map_sum]
  have hsub : ∑ i : Fin (nc + n), K.val k (K.ofPoly (MvPoly.derivative i p) * K.varDer v i) =
      ∑ j : Fin n, K.val k (K.ofPoly (MvPoly.derivative (Fin.castLE (Nat.le_add_left n nc) j) p) *
        K.varDer v (Fin.castLE (Nat.le_add_left n nc) j)) := by
    refine (Fintype.sum_of_injective (Fin.castLE (Nat.le_add_left n nc))
      (Fin.castLE_injective _) _ _ (fun i hi => ?_) fun j => rfl).symm
    have hn : n ≤ i.val := by
      by_contra hlt
      exact hi ⟨⟨i, by omega⟩, Fin.ext rfl⟩
    rw [K.varDer_of_le v i hn, mul_zero, map_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, K.val_ofPoly, Poly.toMvPolynomial_derivative, ← pderiv_mvVal,
    K.varDer_of_lt v _ (by simp) (isAlphaVar_castLE _)]
  rfl

/-- `K.val` commutes with the derivation: `val (der v f)` is the derivative of `val f` in the
model whose generator `i` has derivative `val (v i)`. -/
theorem K.val_der (v : Fin n → K (nc + n)) (f : K (nc + n)) :
    K.val k (K.der v f) = modelDer (fun i => K.val k (v i)) (K.val k f) := by
  induction f using K.ind with
  | h a =>
    rw [K.der_mk, K.fracDer_eq_quotient, K.mk_eq_div]
    simp only [map_div₀, map_sub, map_mul, map_pow, K.val_polyDer, der_div]

end Val

section PolyVal

open Polynomial

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]

/-- A polynomial over `K (nc + n)`, its coefficients sent into the model by `K.val k`. -/
noncomputable def polyVal (p : DensePoly (K (nc + n))) : (Model k n)[X] :=
  (toPolynomial p).map (K.val k)

theorem coeff_polyVal (p : DensePoly (K (nc + n))) (i : ℕ) :
    (polyVal k p).coeff i = K.val k (p.coeff i) := by
  rw [polyVal, coeff_map, coeff_toPolynomial]

theorem polyVal_zero : polyVal k (0 : DensePoly (K (nc + n))) = 0 := by
  rw [polyVal, toPolynomial_zero, Polynomial.map_zero]

theorem polyVal_add (p q : DensePoly (K (nc + n))) : polyVal k (p + q) = polyVal k p
    + polyVal k q := by
  rw [polyVal, toPolynomial_add, Polynomial.map_add, polyVal, polyVal]

theorem polyVal_sub (p q : DensePoly (K (nc + n))) : polyVal k (p - q) = polyVal k p
    - polyVal k q := by
  rw [polyVal, toPolynomial_sub, Polynomial.map_sub, polyVal, polyVal]

theorem polyVal_mul (p q : DensePoly (K (nc + n))) : polyVal k (p * q) = polyVal k p
    * polyVal k q := by
  rw [polyVal, toPolynomial_mul, Polynomial.map_mul, polyVal, polyVal]

theorem polyVal_monomial (i : ℕ) (c : K (nc + n)) :
    polyVal k (DensePoly.monomial i c) = monomial i (K.val k c) := by
  rw [polyVal, toPolynomial_monomial, Polynomial.map_monomial]

theorem polyVal_C (c : K (nc + n)) : polyVal k (DensePoly.C c) = C (K.val k c) := by
  rw [polyVal, toPolynomial_C, Polynomial.map_C]

theorem polyVal_derivative (p : DensePoly (K (nc + n))) :
    polyVal k p.derivative = derivative (polyVal k p) := by
  rw [polyVal, toPolynomial_derivative, ← derivative_map]
  rfl

end PolyVal

section StepModel

open Polynomial

theorem liftModel_algebraMap {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    liftModel (algebraMap _ (Model R n) p) = algebraMap _ (Model R (n + 1)) (Poly.mvLift p) :=
  IsFractionRing.lift_algebraMap _ _

variable {k : Type} [Field k] {n : ℕ}

/-- Polynomials over the model of height `n` in the model of height `n + 1`: the coefficients by
`liftModel`, and `X` as the newest generator. -/
noncomputable def stepEmbed : (Model k n)[X] →+* Model k (n + 1) :=
  eval₂RingHom liftModel
    (algebraMap (MvPolynomial (Fin (n + 1)) k) (Model k (n + 1)) (MvPolynomial.X 0))

theorem stepEmbed_C (a : Model k n) : stepEmbed (C a) = liftModel a := eval₂_C _ _

theorem stepEmbed_X :
    stepEmbed (X : (Model k n)[X]) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (Model k (n + 1)) (MvPolynomial.X 0) :=
  eval₂_X _ _

/-- On polynomials with polynomial coefficients, `stepEmbed` is Mathlib's `finSuccEquiv`. -/
theorem stepEmbed_map (Q : (MvPolynomial (Fin n) k)[X]) :
    stepEmbed (Q.map (algebraMap _ (Model k n))) =
      algebraMap _ (Model k (n + 1)) ((MvPolynomial.finSuccEquiv k n).symm Q) := by
  have h : (stepEmbed (k := k) (n := n)).comp
      (mapRingHom (algebraMap (MvPolynomial (Fin n) k) (Model k n))) =
      (algebraMap (MvPolynomial (Fin (n + 1)) k) (Model k (n + 1))).comp
        (MvPolynomial.finSuccEquiv k n).symm.toAlgHom.toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, coe_mapRingHom, map_C, stepEmbed_C, liftModel_algebraMap]
      rfl
    · simp only [RingHom.comp_apply, coe_mapRingHom, map_X, stepEmbed_X]
      congr 1
      exact ((AlgEquiv.symm_apply_eq _).mpr MvPolynomial.finSuccEquiv_X_zero.symm).symm
  exact RingHom.congr_fun h Q

theorem stepEmbed_injective : Function.Injective (stepEmbed (k := k) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h := IsLocalization.integerNormalization_eval₂_eq_zero
    (nonZeroDivisors (MvPolynomial (Fin n) k)) (liftModel (R := k) (n := n)) P hP
  have h2 : stepEmbed ((IsLocalization.integerNormalization
      (nonZeroDivisors (MvPolynomial (Fin n) k)) P).map (algebraMap _ (Model k n))) = 0 := by
    rw [stepEmbed, coe_eval₂RingHom, eval₂_map]
    exact h
  rw [stepEmbed_map, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (MvPolynomial.finSuccEquiv k n).symm.injective,
    IsFractionRing.integerNormalization_eq_zero_iff] at h2
  exact h2

/-- `(Model k n)[X]` inside `Model k (n + 1)`, by `stepEmbed`. -/
noncomputable instance : Algebra (Model k n)[X] (Model k (n + 1)) := stepEmbed.toAlgebra

theorem algebraMap_step (P : (Model k n)[X]) :
    algebraMap (Model k n)[X] (Model k (n + 1)) P = stepEmbed P := rfl

/-- The constant polynomials are the field below. -/
theorem algebraMap_step_C (z : Model k n) :
    algebraMap (Model k n)[X] (Model k (n + 1)) (C z) =
      algebraMap (Model k n) (Model k (n + 1)) z :=
  stepEmbed_C z

instance : IsScalarTower (Model k n) (Model k n)[X] (Model k (n + 1)) :=
  IsScalarTower.of_algebraMap_eq fun z => (algebraMap_step_C z).symm

/-- The step in the model: `Model k (n + 1)` is the field of rational functions in the newest
generator over `Model k n`. -/
instance : IsFractionRing (Model k n)[X] (Model k (n + 1)) := by
  have : FaithfulSMul (Model k n)[X] (Model k (n + 1)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr stepEmbed_injective
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, _, rfl⟩ := exists_div (A := MvPolynomial (Fin (n + 1)) k) z
  refine ⟨(MvPolynomial.finSuccEquiv k n p).map (algebraMap _ _),
    (MvPolynomial.finSuccEquiv k n q).map (algebraMap _ _), ?_⟩
  rw [algebraMap_step, algebraMap_step, stepEmbed_map, stepEmbed_map, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

/-- The constants of height `n` stay constants at height `n + 1`. -/
theorem liftModel_algebraMap_const (a : k) :
    liftModel (algebraMap k (Model k n) a) = algebraMap k (Model k (n + 1)) a := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Model k n),
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Model k (n + 1)),
    liftModel_algebraMap, MvPolynomial.algebraMap_eq, Poly.mvLift_C, MvPolynomial.algebraMap_eq]

/-- `stepDer` extends the derivation of the field below. -/
theorem stepDer_below (D : Derivation ℤ (Model k n) (Model k n)) (θ' : Model k (n + 1))
    (z : Model k n) :
    stepDer D θ' (algebraMap (Model k n) (Model k (n + 1)) z) =
      algebraMap (Model k n) (Model k (n + 1)) (D z) := by
  rw [← algebraMap_step_C, stepDer_C, algebraMap_step_C]

/-- The step in the model. When the lower generators keep their derivatives `w`, the derivation of
height `n + 1` is `stepDer` over the derivation of height `n`, with `θ′` the derivative of the
newest generator: `stepDer` vanishes on `k` and gives each generator its derivative. -/
theorem modelDer_step (w : Fin n → Model k n) (θ' : Model k (n + 1)) :
    modelDer (Fin.cons θ' fun i => liftModel (w i)) = stepDer (modelDer w) θ' := by
  refine (modelDer_unique ⟨fun c => ?_, fun i => ?_⟩).symm
  · rw [← liftModel_algebraMap_const, ← stepEmbed_C, ← algebraMap_step, stepDer_C,
      modelDer_const, C_0, map_zero]
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, ← stepEmbed_X, ← algebraMap_step, stepDer_X]
    · rw [Fin.cons_succ, ← Poly.mvLift_X, ← liftModel_algebraMap, ← stepEmbed_C,
        ← algebraMap_step, stepDer_C, modelDer_X, algebraMap_step, stepEmbed_C]

end StepModel

section StepVal

variable {nc : ℕ}
variable (k : Type) [Field k] [Algebra (K nc) k] {n : ℕ}

open Polynomial

/-- `mvVal` commutes with the new variable `0` of a step. -/
theorem mvVal_mvLift (q : MvPolynomial (Fin (nc + n)) ℤ) :
    mvVal (nc := nc) k (n := n + 1) (Poly.mvLift q) =
      Poly.mvLift (mvVal (nc := nc) k (n := n) q) := by
  have h : (mvVal (nc := nc) k (n := n + 1)).comp (Poly.mvLift (n := nc + n)) =
      (Poly.mvLift (R := k) (n := n)).comp (mvVal (nc := nc) k (n := n)) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by
      simp only [RingHom.comp_apply, Poly.mvLift_X, mvVal_X]
      by_cases hi : i.val < n
      · have h1 : (Fin.succ i).val < n + 1 := by simp; omega
        simp only [h1, hi, dite_true, Poly.mvLift_X]
        congr 1
      · have h1 : ¬ (Fin.succ i).val < n + 1 := by simp; omega
        simp only [h1, hi, dite_false, Poly.mvLift_C]
        congr 3
        simp
  exact RingHom.congr_fun h q

/-- `mvVal` commutes with `finSuccEquiv`, which takes the newest generator out. -/
theorem finSuccEquiv_mvVal (q : MvPolynomial (Fin (nc + n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv k n (mvVal k (n := n + 1) q) =
      (MvPolynomial.finSuccEquiv ℤ (nc + n) q).map (mvVal k (n := n)) := by
  have h : (MvPolynomial.finSuccEquiv k n).toAlgHom.toRingHom.comp (mvVal k (n := n + 1)) =
      (mapRingHom (mvVal k (n := n))).comp
        (MvPolynomial.finSuccEquiv ℤ (nc + n)).toAlgHom.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by
        simp) fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom, MvPolynomial.finSuccEquiv_X_zero, coe_mapRingHom, map_X]
        rw [mvVal_X]
        simp only [show (0 : Fin (nc + n + 1)).val < n + 1 by simp, dite_true]
        exact MvPolynomial.finSuccEquiv_X_zero
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom, MvPolynomial.finSuccEquiv_X_succ, coe_mapRingHom, map_C]
        rw [show (MvPolynomial.X j.succ : MvPolynomial (Fin (nc + n + 1)) ℤ) =
          Poly.mvLift (MvPolynomial.X j) from (Poly.mvLift_X j).symm, mvVal_mvLift]
        change MvPolynomial.finSuccEquiv k n ((MvPolynomial.finSuccEquiv k n).symm
          (Polynomial.C (mvVal k (MvPolynomial.X j)))) = _
        rw [AlgEquiv.apply_symm_apply]
  exact RingHom.congr_fun h q

variable [AlphaFits pα nc]

theorem modelMap_liftModel (y : KModel pα (nc + n)) :
    modelMap (nc := nc) k (n := n + 1) (KModel.lift y) =
      liftModel (modelMap (nc := nc) k (n := n) y) := by
  have h : (modelMap (nc := nc) k (n := n + 1)).comp (KModel.lift (n := nc + n)) =
      (liftModel (R := k) (n := n)).comp (modelMap (nc := nc) k (n := n)) :=
    IsFractionRing.ringHom_ext (A := RepRing pα (nc + n)) fun z => by
      obtain ⟨q, rfl⟩ := RepRing.mk_surjective z
      have h1 : modelMap (nc := nc) k (n := n + 1)
          (KModel.lift (algebraMap _ (KModel pα (nc + n)) (RepRing.mk pα (nc + n) q))) =
            algebraMap _ (Model k (n + 1)) (mvVal (nc := nc) k (n := n + 1) (Poly.mvLift q)) := by
        rw [KModel.lift_algebraMap (n := nc + n), RepRing.lift_mk]
        exact modelMap_algebraMap k (n := n + 1) _
      simp only [RingHom.comp_apply]
      rw [h1, modelMap_algebraMap, mvVal_mvLift, liftModel_algebraMap (R := k) (n := n)]
  exact RingHom.congr_fun h y

/-- `K.val` commutes with `lift`. -/
theorem K.val_lift (x : K (nc + n)) :
    K.val (nc := nc) k (n := n + 1) (K.lift x) = liftModel (K.val (nc := nc) k (n := n) x) := by
  simp only [K.val, RingHom.comp_apply, K.toModelHom_apply, K.toModel_lift]
  exact modelMap_liftModel k _

/-- Rational functions over `K (nc + n)`, read in the model of height `n + 1`. -/
noncomputable def stepVal : RatFunc (K (nc + n)) →+* Model k (n + 1) :=
  IsFractionRing.lift (A := (K (nc + n))[X])
    (g := (algebraMap (Model k n)[X] (Model k (n + 1))).comp (mapRingHom (K.val k)))
    ((IsFractionRing.injective _ (Model k (n + 1))).comp
      (map_injective _ (K.val_injective k)))

theorem stepVal_algebraMap (P : (K (nc + n))[X]) :
    stepVal k (algebraMap _ (RatFunc (K (nc + n))) P) = stepEmbed (P.map (K.val k)) :=
  IsFractionRing.lift_algebraMap _ _

theorem K.val_polyEmbed (q : MvPolynomial (Fin (nc + n)) ℤ) :
    K.val k (K.polyEmbed q) = algebraMap _ (Model k n) (mvVal k q) := by
  have h : (K.polyEmbed q).toModel =
      algebraMap _ (KModel pα (nc + n)) (RepRing.mk pα (nc + n) q) := by
    rw [← K.equiv_apply, K.polyEmbed, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    rfl
  rw [K.val, RingHom.comp_apply, K.toModelHom_apply, h, modelMap_algebraMap]

/-- At height `0` every variable is a constant, and the value of a constant is its value in
`k`. -/
theorem K.val_height_zero (x : K nc) :
    K.val k (n := 0) x = algebraMap k (Model k 0) (algebraMap (K nc) k x) := by
  have hp : (algebraMap (MvPolynomial (Fin 0) k) (Model k 0)).comp (mvVal k (n := 0)) =
      ((algebraMap k (Model k 0)).comp (algebraMap (K nc) k)).comp
        (K.polyEmbed (n := nc)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, mvVal_C, coeffHom, K.constHom,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
        MvPolynomial.algebraMap_eq]
    · intro i
      rw [RingHom.comp_apply, mvVal_X k (n := 0) i]
      simp [K.polyEmbed_X, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
        MvPolynomial.algebraMap_eq]
  have h : (K.val k (n := 0)).comp (K.equiv (n := nc)).symm.toRingHom =
      ((algebraMap k (Model k 0)).comp (algebraMap (K nc) k)).comp
        (K.equiv (n := nc)).symm.toRingHom :=
    IsFractionRing.ringHom_ext (A := RepRing pα nc) fun z => by
      obtain ⟨q, rfl⟩ := RepRing.mk_surjective z
      change K.val k (n := 0) (K.polyEmbed q) =
        algebraMap k (Model k 0) (algebraMap (K nc) k (K.polyEmbed q))
      rw [K.val_polyEmbed k (n := 0) q]
      exact RingHom.congr_fun hp q
  have := RingHom.congr_fun h (K.equiv x)
  rwa [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this

theorem stepVal_stepHom_ofPoly (p : Poly (nc + (n + 1))) :
    stepVal k (K.stepHom (K.ofPoly p)) = K.val k (K.ofPoly p) := by
  rw [K.stepHom_ofPoly, K.val_ofPoly]
  change stepVal k (algebraMap _ _ (Polynomial.map K.polyEmbed
    (MvPolynomial.finSuccEquiv ℤ (nc + n) (HexMvPolyTheory.toMvPolynomial p)))) = _
  rw [stepVal_algebraMap, Polynomial.map_map]
  have e : (K.val k).comp (K.polyEmbed (n := nc + n)) =
      (algebraMap _ (Model k n)).comp (mvVal k (n := n)) :=
    RingHom.ext (K.val_polyEmbed k)
  rw [e, ← Polynomial.map_map, stepEmbed_map]
  congr 1
  rw [AlgEquiv.symm_apply_eq]
  exact (finSuccEquiv_mvVal k _).symm

/-- `stepVal` reads the step of the tower in the model: `stepHom f` is `val f`. -/
theorem stepVal_stepHom (f : K (nc + (n + 1))) : stepVal k (K.stepHom f) = K.val k f := by
  induction f using K.ind with
  | h a =>
    rw [K.mk_eq_div, map_div₀, map_div₀, map_div₀, stepVal_stepHom_ofPoly, stepVal_stepHom_ofPoly]

/-- The step in the model for a tower whose lower generators keep their derivatives `v'`: the
derivation of height `n + 1` is `stepDer` over the one of height `n`, with `θ′ = val v₀`. -/
theorem modelDer_val_step (v' : Fin n → K (nc + n)) (v₀ : K (nc + (n + 1))) :
    modelDer (fun i => K.val k ((Fin.cons v₀ fun j => K.lift (v' j) :
        Fin (n + 1) → K (nc + (n + 1))) i)) =
      stepDer (modelDer fun j => K.val k (v' j)) (K.val k v₀) := by
  have e : (fun i => K.val k ((Fin.cons v₀ fun j => K.lift (v' j) :
      Fin (n + 1) → K (nc + (n + 1))) i)) =
      Fin.cons (K.val k v₀) fun j => liftModel (K.val k (v' j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [K.val_lift]
  rw [e, modelDer_step]

end StepVal

section TowerDer

open Polynomial

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]

/-- **The derivation of the field of a tower `t`**, in its model over `k`, one generator `θ` at a
time over the derivation `D` below (`stepDer D θ′`): `x′ = 1` over `k`, which has derivative `0`;
`θ′ = D a / a` for `θ = log a`; and `θ′ = D u · θ` for `θ = exp u`. -/
noncomputable def Tower.derivation : {n : ℕ} → Tower nc n → Derivation ℤ (Model k n) (Model k n)
  | _, .x => stepDer (0 : Derivation ℤ (Model k 0) (Model k 0)) 1
  | _, .log (ng := ng) t a => stepDer t.derivation
      (algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (t.derivation (K.val k a) / K.val k a))
  | _, .exp (ng := ng) t u => stepDer t.derivation
      (algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (t.derivation (K.val k u)) *
        algebraMap (Model k (ng + 1))[X] (Model k (ng + 2)) X)

/-- **The derivation of a tower in the model, level by level**: `k` has derivative `0` and
`x′ = 1`; the derivation of `t.log a` extends the one of `t`, with `θ′ = a′ / a`; and the one of
`t.exp u` extends the one of `t`, with `θ′ = u′ θ`. Here `θ` is the newest generator, `X` in
`Model k (n + 1)`, the field of fractions of `(Model k n)[X]`, and the field below is inside it
by `algebraMap`. -/
structure Tower.DerivationSpec
    (D : ∀ {n : ℕ}, Tower nc n → Derivation ℤ (Model k n) (Model k n)) : Prop where
  /-- `k` has derivative `0`. -/
  x_const (c : k) : D .x (algebraMap k (Model k 1) c) = 0
  /-- `x′ = 1`. -/
  x_der : D .x (algebraMap (Model k 0)[X] (Model k 1) X) = 1
  /-- `(log a)′ = a′ / a`. -/
  log_der {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    D (t.log a) (algebraMap (Model k (ng + 1))[X] (Model k (ng + 2)) X) =
      algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (D t (K.val k a) / K.val k a)
  /-- `(exp u)′ = u′ exp u`. -/
  exp_der {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    D (t.exp u) (algebraMap (Model k (ng + 1))[X] (Model k (ng + 2)) X) =
      algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (D t (K.val k u)) *
        algebraMap (Model k (ng + 1))[X] (Model k (ng + 2)) X
  /-- The derivation of `t.log a` extends the one of `t`. -/
  log_below {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) (z : Model k (ng + 1)) :
    D (t.log a) (algebraMap (Model k (ng + 1)) (Model k (ng + 2)) z) =
      algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (D t z)
  /-- The derivation of `t.exp u` extends the one of `t`. -/
  exp_below {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) (z : Model k (ng + 1)) :
    D (t.exp u) (algebraMap (Model k (ng + 1)) (Model k (ng + 2)) z) =
      algebraMap (Model k (ng + 1)) (Model k (ng + 2)) (D t z)

/-- **What `Tower.derivation` is.** It meets the specification, by `stepDer_X` and
`stepDer_below` at each level. -/
theorem Tower.derivation_spec : Tower.DerivationSpec k (Tower.derivation (nc := nc) k) where
  x_const c := by
    rw [Tower.derivation, ← liftModel_algebraMap_const, ← algebraMap_model, stepDer_below,
      zero_apply, map_zero]
  x_der := by rw [Tower.derivation, stepDer_X]
  log_der t a := by rw [Tower.derivation, stepDer_X]
  exp_der t u := by rw [Tower.derivation, stepDer_X]
  log_below t a z := by rw [Tower.derivation, stepDer_below]
  exp_below t u z := by rw [Tower.derivation, stepDer_below]

/-- **`Tower.derivation` is unique.** Derivations of the towers that meet the specification are
`Tower.derivation`, by induction on the tower: at `x` both are the derivation of `k(x)` with
`x′ = 1`, and at each step `stepDer_unique` applies. -/
theorem Tower.derivation_unique
    {D : ∀ {n : ℕ}, Tower nc n → Derivation ℤ (Model k n) (Model k n)}
    (h : Tower.DerivationSpec k D) : ∀ {n : ℕ} (t : Tower nc n), D t = t.derivation k
  | _, .x => by
    have hx : ∀ {D' : Derivation ℤ (Model k 1) (Model k 1)},
        (∀ c : k, D' (algebraMap k (Model k 1) c) = 0) →
          D' (algebraMap (Model k 0)[X] (Model k 1) X) = 1 → D' = modelDer fun _ => 1 :=
      fun hc h1 => modelDer_unique ⟨hc, fun i => by
        rw [Subsingleton.elim i 0, ← stepEmbed_X, ← algebraMap_step, h1]⟩
    exact (hx h.x_const h.x_der).trans
      (hx (Tower.derivation_spec k).x_const (Tower.derivation_spec k).x_der).symm
  | _, .log t a => by
    rw [Tower.derivation, ← Tower.derivation_unique h t]
    refine stepDer_unique ⟨fun z => ?_, ?_⟩
    · rw [algebraMap_step_C, algebraMap_step_C, h.log_below]
    · rw [h.log_der]
  | _, .exp t u => by
    rw [Tower.derivation, ← Tower.derivation_unique h t]
    refine stepDer_unique ⟨fun z => ?_, ?_⟩
    · rw [algebraMap_step_C, algebraMap_step_C, h.exp_below]
    · rw [h.exp_der]

/-- `Tower.derivation` is characterized by the specification. -/
theorem Tower.derivationSpec_iff
    {D : ∀ {n : ℕ}, Tower nc n → Derivation ℤ (Model k n) (Model k n)} :
    Tower.DerivationSpec k D ↔ ∀ {n : ℕ} (t : Tower nc n), D t = t.derivation k := by
  refine ⟨Tower.derivation_unique k, fun h => ⟨fun c => ?_, ?_, fun t a => ?_, fun t u => ?_,
    fun t a z => ?_, fun t u z => ?_⟩⟩ <;> simp only [h]
  exacts [(Tower.derivation_spec k).x_const c, (Tower.derivation_spec k).x_der,
    (Tower.derivation_spec k).log_der t a, (Tower.derivation_spec k).exp_der t u,
    (Tower.derivation_spec k).log_below t a z, (Tower.derivation_spec k).exp_below t u z]

/-- A tower `t` is admissible over `k` when its derivation adds no constants: the constants of its
field over `k` are exactly `k`. The generators are transcendental over the field below by
construction: they are independent variables. -/
def Admissible {n : ℕ} (t : Tower nc n) : Prop := ConstantsAre k (t.derivation k)

end TowerDer

end ModelLawsPart

/-! The derivation of `F[θ]` is the derivation of the tower on polynomials in the newest
generator: `der (tower v m) (evalGen p) = evalGen (polyD v m p)`. `evalGen` is a ring
homomorphism, and the proof goes through the model over the constants
`K nc`. -/

section MonomialLawsPart

open HexPolyTheory (toPolynomial toPolynomial_add toPolynomial_derivative toPolynomial_mul)

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex Polynomial

variable {nc n : ℕ} [AlphaFits pα nc]

namespace K

/-- The value of a polynomial in the newest generator, in the model. -/
theorem val_evalGen (k : Type) [Field k] [Algebra (K nc) k] (p : DensePoly (K (nc + n))) :
    val k (n := n + 1) (evalGen p) =
      algebraMap (Model k n)[X] (Model k (n + 1)) ((toPolynomial p).map (val k)) := by
  rw [← stepVal_stepHom, stepHom_evalGen, stepVal_algebraMap, algebraMap_step]

end K

section PolyVal

variable (k : Type) [Field k] [Algebra (K nc) k]

theorem K.val_evalGen_polyVal (p : DensePoly (K (nc + n))) :
    K.val k (n := n + 1) (K.evalGen p) = algebraMap (Model k n)[X] (Model k (n + 1))
        (polyVal k p) :=
  K.val_evalGen k p

end PolyVal

/-- The derivation of `F[θ]` is the derivation of the tower: on a polynomial in the newest
generator, `der (tower v m)` is `polyD v m`. -/
theorem K.der_evalGen (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))
    (p : DensePoly (K (nc + n))) :
    K.der (m.tower v) (K.evalGen p) = K.evalGen (polyD v m p) := by
  apply K.val_injective (K nc) (n := n + 1)
  rw [K.val_der, Monomial.tower, modelDer_val_step, K.val_evalGen, K.val_evalGen,
    K.val_evalGen, stepDer_algebraMap, ← map_mul, ← map_add]
  congr 1
  rw [polyD, toPolynomial_add, toPolynomial_mul, toPolynomial_derivative,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map]
  congr 1
  ext i
  rw [coeff_coeffDer, Polynomial.coeff_map, Polynomial.coeff_map,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero v), K.val_der]

end MonomialLawsPart

/-! The derivatives of the generators of `F(θ)`, `Monomial.tower`, for the newest generator `m` over
the derivatives `v` of the generators of `F`: the laws of
`tower`. Its body is `@[no_expose]`: other files see `tower` only through these laws, proved with
`import all`.

* **Its values**: `θ′` for the newest generator (`tower_zero`), and the lift of its derivative
  for each lower one (`tower_succ`).
* **In the model**, the derivation of the tower is the step derivation with `θ′ = m.deriv`
  (`modelDer_tower`), so it restricts to the one of `F` (`K.der_tower_lift`).
* **By its property**, `tower` gives `θ′` for `θ`, and its derivation extends the one of `F`
  (`TowerSpec`, `tower_spec`). It is the only one (`tower_unique`): the derivative of each lower
  generator is its lift, by the derivation at its lift. -/

section TowerPart

open HexPolyTheory (toPolynomial)

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex Polynomial

section Values

variable {ng n : ℕ} (v : Fin ng → K n) (m : Monomial (K n))

/-- The newest generator has the derivative `θ′`. -/
theorem Monomial.tower_zero : m.tower v 0 = K.evalGen m.deriv := by
  rw [Monomial.tower, Fin.cons_zero]

/-- Each lower generator has the lift of its derivative. -/
theorem Monomial.tower_succ (i : Fin ng) : m.tower v i.succ = K.lift (v i) := by
  rw [Monomial.tower, Fin.cons_succ]

end Values

variable {nc n : ℕ} [AlphaFits pα nc] (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

/-- The derivation of the tower in the model is the step derivation with `θ′ = m.deriv`. -/
theorem modelDer_tower (k : Type) [Field k] [Algebra (K nc) k] :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) =
      stepDer (modelDer fun i => K.val k (v i))
        (algebraMap (Model k n)[X] (Model k (n + 1))
          ((toPolynomial m.deriv).map (K.val k))) := by
  rw [Monomial.tower, modelDer_val_step, K.val_evalGen]

/-- The derivation of the tower restricts to the one of the field below. -/
theorem modelDer_tower_liftModel (k : Type) [Field k] [Algebra (K nc) k] (z : Model k n) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (liftModel z) =
      liftModel (modelDer (fun i => K.val k (v i)) z) := by
  rw [modelDer_tower, ← stepEmbed_C, ← algebraMap_step, stepDer_C, algebraMap_step, stepEmbed_C]

theorem K.der_tower_lift (x : K (nc + n)) :
    K.der (m.tower v) (K.lift x) = K.lift (K.der v x) := by
  apply K.val_injective (K nc) (n := n + 1)
  rw [K.val_der, K.val_lift, modelDer_tower_liftModel, K.val_lift, K.val_der]

/-- **Derivatives of the generators of `F(θ)`**, for the newest generator `m` over the derivatives
`v` of the generators of `F`: `θ′` for `θ`, and a derivation that extends the one of `F`. -/
structure Monomial.TowerSpec (w : Fin (n + 1) → K (nc + (n + 1))) : Prop where
  /-- The newest generator has the derivative `θ′`. -/
  der_newest : w 0 = K.evalGen m.deriv
  /-- The derivation extends the one of `F`. -/
  der_lift (x : K (nc + n)) : K.der w (K.lift x) = K.lift (K.der v x)

/-- **What `tower` is.** `tower` meets the specification of the derivatives of `F(θ)`. -/
theorem Monomial.tower_spec : Monomial.TowerSpec v m (m.tower v) :=
  ⟨rfl, K.der_tower_lift v m⟩

/-- **`tower` is unique.** Derivatives of the generators of `F(θ)` that meet the specification are
`tower`: the derivative of each lower generator is its lift, by the derivation at its lift. -/
theorem Monomial.tower_unique {w : Fin (n + 1) → K (nc + (n + 1))}
    (h : Monomial.TowerSpec v m w) : w = m.tower v := by
  funext i
  induction i using Fin.cases with
  | zero => exact h.der_newest
  | succ i =>
    have hi := h.der_lift (K.gen ⟨i, by omega⟩)
    rw [K.lift_gen, K.der_gen, K.der_gen,
      K.varDer_of_lt w _ (by simp) (isAlphaVar_of_lt _ (by simp)),
      K.varDer_of_lt v _ (by simp) (isAlphaVar_of_lt _ (by simp))] at hi
    exact hi

/-- `tower` is characterized by the specification. -/
theorem Monomial.towerSpec_iff {w : Fin (n + 1) → K (nc + (n + 1))} :
    Monomial.TowerSpec v m w ↔ w = m.tower v :=
  ⟨Monomial.tower_unique v m, fun h => h ▸ Monomial.tower_spec v m⟩

end TowerPart

/-! The derivatives `Tower.der t` of the generators of a tower `t`. Its body is `@[no_expose]`:
other components see `Tower.der` only through this file, which sees the body with `import all`.
Its equations are `der_x`, `der_log` and `der_exp`, and `derArray` holds the same derivatives
(`derArray_getD`, `derArray_fn`).

By its property, generator by generator: `x′ = 1`; a logarithm `θ = log a` has `θ′ = a′ / a`
and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′` in the field below; and the
generators below keep their derivatives (`DerSpec`, `der_spec`). These are the only derivatives
that do (`der_unique`), by induction on the tower. The derivation of each level extends the one
below (`der_log_lift`, `der_exp_lift`). In the model, `Tower.derivation` gives generator `i` the
derivative `t.der i` (`derivation_eq_modelDer`). -/

section TowerPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

variable {nc : ℕ}

theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (i : Fin m) (d : α) :
    (Array.ofFn f).getD i d = f i := by
  simp [Array.getD]

/-- `derArray` holds the derivatives of the generators. -/
theorem Tower.derArray_getD : ∀ {n : ℕ} (t : Tower nc n) (i : Fin n),
    t.derArray.getD i 0 = t.der i
  | _, .x, i => by
    rw [Tower.derArray, getD_ofFn]
    rfl
  | _, .log t a, i | _, .exp t a, i => by
    have h : (fun i : Fin _ => t.derArray.getD i 0) = t.der := funext (Tower.derArray_getD t)
    simp only [Tower.derArray]
    rw [h, getD_ofFn]
    rfl

theorem Tower.derArray_fn {n : ℕ} (t : Tower nc n) :
    (fun i : Fin n => t.derArray.getD i 0) = t.der :=
  funext (Tower.derArray_getD t)

/-- The derivatives of the generators of `x`: `x′ = 1` over the constants. -/
theorem Tower.der_x : (Tower.x : Tower nc 1).der = (Monomial.prim (1 : K nc)).tower Fin.elim0 := by
  rw [Tower.der]

/-- The derivatives of the generators of `t.log a`: `θ′ = a′ / a`, over those of `t`. -/
theorem Tower.der_log {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    (t.log a).der = (Monomial.prim (K.der t.der a / a)).tower t.der := by
  rw [Tower.der]

/-- The derivatives of the generators of `t.exp u`: `θ′ = u′ θ`, over those of `t`. -/
theorem Tower.der_exp {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    (t.exp u).der = (Monomial.hexp (K.der t.der u)).tower t.der := by
  rw [Tower.der]

/-- **Derivatives of the generators of a tower**, generator by generator: `x′ = 1`, a logarithm
`θ = log a` has `θ′ = a′ / a` and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′`
in the field below, and the generators below keep their derivatives. -/
structure Tower.DerSpec (D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)) : Prop where
  /-- `x′ = 1`. -/
  x_der : D .x 0 = 1
  /-- `(log a)′ = a′ / a`. -/
  log_der {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    D (t.log a) 0 = K.lift (K.der (D t) a / a)
  /-- `(exp u)′ = u′ exp u`. -/
  exp_der {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    D (t.exp u) 0 = K.lift (K.der (D t) u) * K.gen 0
  /-- Below a logarithm, the generators keep their derivatives. -/
  log_below {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) (i : Fin (ng + 1)) :
    D (t.log a) i.succ = K.lift (D t i)
  /-- Below an exponential, the generators keep their derivatives. -/
  exp_below {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) (i : Fin (ng + 1)) :
    D (t.exp u) i.succ = K.lift (D t i)

/-- **What `Tower.der` is.** `Tower.der` meets the specification of the derivatives of the
generators of a tower. -/
theorem Tower.der_spec : Tower.DerSpec (nc := nc) Tower.der where
  x_der := by
    rw [Tower.der_x, Monomial.tower_zero, Monomial.deriv, K.evalGen_spec.map_C]
    exact K.lift_spec.map_one
  log_der t a := by
    rw [Tower.der_log, Monomial.tower_zero, Monomial.deriv, K.evalGen_spec.map_C]
  exp_der t u := by
    rw [Tower.der_exp, Monomial.tower_zero, Monomial.deriv, K.evalGen_monomial, pow_one]
  log_below t a i := by
    rw [Tower.der_log, Monomial.tower_succ]
  exp_below t u i := by
    rw [Tower.der_exp, Monomial.tower_succ]

/-- **`Tower.der` is unique.** Derivatives that meet the specification are `Tower.der`: by
induction on the tower, the newest generator by `x_der`, `log_der` or `exp_der`, and those below
by `log_below` or `exp_below`. -/
theorem Tower.der_unique {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)}
    (h : Tower.DerSpec D) : ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der
  | _, .x => by
    funext i
    rw [Subsingleton.elim i 0, h.x_der, Tower.der_spec.x_der]
  | _, .log t a => by
    funext i
    induction i using Fin.cases with
    | zero => rw [h.log_der, Tower.der_spec.log_der, Tower.der_unique h t]
    | succ i => rw [h.log_below, Tower.der_spec.log_below, Tower.der_unique h t]
  | _, .exp t u => by
    funext i
    induction i using Fin.cases with
    | zero => rw [h.exp_der, Tower.der_spec.exp_der, Tower.der_unique h t]
    | succ i => rw [h.exp_below, Tower.der_spec.exp_below, Tower.der_unique h t]

/-- `Tower.der` is characterized by the specification. -/
theorem Tower.derSpec_iff {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)} :
    Tower.DerSpec D ↔ ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der := by
  refine ⟨Tower.der_unique, fun h => ⟨?_, fun t a => ?_, fun t u => ?_, fun t a i => ?_,
    fun t u i => ?_⟩⟩ <;> simp only [h]
  exacts [Tower.der_spec.x_der, Tower.der_spec.log_der t a, Tower.der_spec.exp_der t u,
    Tower.der_spec.log_below t a i, Tower.der_spec.exp_below t u i]

variable [AlphaFits pα nc]

/-- The derivation of `t.log a` extends the one of `t`. -/
theorem Tower.der_log_lift {ng : ℕ} (t : Tower nc (ng + 1)) (a y : K (nc + (ng + 1))) :
    K.der (t.log a).der (K.lift y) = K.lift (K.der t.der y) := by
  rw [Tower.der_log]
  exact K.der_tower_lift _ _ y

/-- The derivation of `t.exp u` extends the one of `t`. -/
theorem Tower.der_exp_lift {ng : ℕ} (t : Tower nc (ng + 1)) (u y : K (nc + (ng + 1))) :
    K.der (t.exp u).der (K.lift y) = K.lift (K.der t.der y) := by
  rw [Tower.der_exp]
  exact K.der_tower_lift _ _ y

open Hex Polynomial in
/-- **The derivation of a tower in the model is the one of its generators**: through `K.val`,
`Tower.derivation` gives generator `i` the derivative `t.der i`. The programs and their proofs
work with `modelDer`. -/
theorem Tower.derivation_eq_modelDer (k : Type) [Field k] [Algebra (K nc) k] :
    ∀ {ng : ℕ} (t : Tower nc ng), t.derivation k = modelDer fun i => K.val k (t.der i)
  | _, .x => by
    rw [Tower.derivation, Tower.der_x, modelDer_tower]
    congr 1
    · ext x
      rw [modelDer_height_zero]
      rfl
    · change (1 : Model k 1) = algebraMap _ _ (polyVal k (DensePoly.C 1))
      rw [polyVal_C, map_one, C_1, map_one]
  | _, .log t a => by
    rw [Tower.derivation, Tower.der_log, modelDer_tower, ← Tower.derivation_eq_modelDer k t]
    congr 1
    change _ = algebraMap _ _ (polyVal k (DensePoly.C _))
    rw [polyVal_C, algebraMap_step_C, map_div₀ (K.val k), K.val_der,
      ← Tower.derivation_eq_modelDer k t]
  | _, .exp t u => by
    rw [Tower.derivation, Tower.der_exp, modelDer_tower, ← Tower.derivation_eq_modelDer k t]
    congr 1
    change _ = algebraMap _ _ (polyVal k (DensePoly.monomial 1 _))
    rw [polyVal_monomial, ← C_mul_X_eq_monomial, map_mul, algebraMap_step_C, K.val_der,
      ← Tower.derivation_eq_modelDer k t]

/-- Admissibility in terms of the derivatives of the generators. -/
theorem Tower.admissible_iff_modelDer (k : Type) [Field k] [Algebra (K nc) k] {ng : ℕ}
    (t : Tower nc ng) :
    Admissible k t ↔ ConstantsAre k (modelDer fun i => K.val k (t.der i)) := by
  rw [Admissible, Tower.derivation_eq_modelDer]

end TowerPart

end SympyProofs.Calculus.RischExpLog
