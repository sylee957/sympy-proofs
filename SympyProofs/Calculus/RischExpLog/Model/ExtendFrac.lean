module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! A derivation of a domain `A` into its field of fractions `F` extends to a derivation of `F` by
the quotient rule (`extendFrac`), and only one derivation of `F` agrees with it on `A`
(`extendFrac_unique`). Mathlib has no such extension; `modelDer` and `stepDer` are built with it.
Derivations of fields are over `ℤ`, as in Mathlib's `Differential`. -/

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

end SympyProofs.Calculus.RischExpLog
