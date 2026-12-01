module

public import SympyProofs.Calculus.RischExpLog.Field.Proof
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.LinearCombination

/-! The derivation of the model: `modelDer w` is the derivation of `Model k n` that vanishes on `k`
and sends generator `i` to `w i` (`ModelDerSpec`). It is the only one (`modelDer_unique`), and it is
defined by choice from its construction (`modelDer_eq_extendFrac`): `mkDerivation` on the
polynomials, extended to their field of fractions by the quotient rule (`extendFrac`, which
extends a derivation of a domain `A` into its field of fractions). Derivations of fields are over
`ℤ`, as in Mathlib's `Differential`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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

/-- The construction meets the specification: `mkDerivation` on the polynomials, extended to the
fractions by the quotient rule. -/
theorem extendFrac_modelDerSpec (w : Fin n → Model k n) :
    ModelDerSpec w (extendFrac (MvPolynomial.mkDerivation k w)) where
  map_const c := by
    rw [← algebraMap_C_eq, extendFrac_algebraMap, MvPolynomial.derivation_C]
  map_X i := by
    rw [extendFrac_algebraMap, MvPolynomial.mkDerivation_X]

/-- A derivation that meets the specification is the construction: on the polynomials it is
`mkDerivation`, by induction, and so on the fractions by `extendFrac_unique`. -/
theorem ModelDerSpec.eq_extendFrac {w : Fin n → Model k n}
    {D : Derivation ℤ (Model k n) (Model k n)} (h : ModelDerSpec w D) :
    D = extendFrac (MvPolynomial.mkDerivation k w) :=
  extendFrac_unique _ D fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [algebraMap_C_eq, h.map_const, MvPolynomial.derivation_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h.map_X,
        MvPolynomial.mkDerivation_X, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]

theorem modelDer_existsUnique (w : Fin n → Model k n) :
    ∃! D : Derivation ℤ (Model k n) (Model k n), ModelDerSpec w D :=
  ⟨_, extendFrac_modelDerSpec w, fun _ h => h.eq_extendFrac⟩

/-- **The derivation of the model** that vanishes on `k` and sends generator `i` to `w i`: the
one derivation that meets `ModelDerSpec`. Its body, a choice, is visible only in this file; other
files use `modelDer_spec`, `modelDer_unique` and the lemmas below. -/
@[no_expose]
noncomputable def modelDer (w : Fin n → Model k n) : Derivation ℤ (Model k n) (Model k n) :=
  (modelDer_existsUnique w).exists.choose

/-- **What `modelDer` is.** -/
theorem modelDer_spec (w : Fin n → Model k n) : ModelDerSpec w (modelDer w) :=
  (modelDer_existsUnique w).exists.choose_spec

/-- **`modelDer` is unique.** -/
theorem modelDer_unique {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)}
    (h : ModelDerSpec w D) : D = modelDer w :=
  (modelDer_existsUnique w).unique h (modelDer_spec w)

/-- `modelDer` is characterized by the specification. -/
theorem modelDerSpec_iff {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)} :
    ModelDerSpec w D ↔ D = modelDer w :=
  ⟨modelDer_unique, fun h => h ▸ modelDer_spec w⟩

/-- `modelDer` is the construction. -/
theorem modelDer_eq_extendFrac (w : Fin n → Model k n) :
    modelDer w = extendFrac (MvPolynomial.mkDerivation k w) :=
  (modelDer_spec w).eq_extendFrac

theorem modelDer_algebraMap (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    modelDer w (algebraMap _ (Model k n) p) = MvPolynomial.mkDerivation k w p := by
  rw [modelDer_eq_extendFrac]
  exact extendFrac_algebraMap _ p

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

end SympyProofs.Calculus.RischExpLog
