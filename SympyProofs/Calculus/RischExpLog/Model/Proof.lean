module

public import SympyProofs.Calculus.RischExpLog.Der.Proof
public import SympyProofs.Calculus.RischExpLog.Step.Proof
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Localization.Integral
public import SympyProofs.Calculus.RischExpLog.Tower.Program

/-! The model of a tower over a field `k` of constants.

* `Model k n` is the field of rational functions in `n` variables over `k`, and `modelDer w` is
  its derivation that vanishes on `k` and sends generator `i` to `w i`.
* `K.val` maps a tower into the model. It is injective and commutes with `der`.
* The step in the model: `Model k (n + 1)` is the field of fractions of `(Model k n)[X]`, with
  `X` the newest generator, and its derivation is `stepDer`, the derivation of `F(θ)` that
  extends the one of `F` by `θ′`. `stepVal` reads `K.stepHom` in the model.
* Constants, Liouville forms and admissibility, for the theorems of later stages.

A derivation of a field of fractions is built here by the quotient rule, from an additive map
with the Leibniz rule. Derivations are over `ℤ`, as in Mathlib's `Differential`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory

section Extend

variable {A F : Type} [CommRing A] [Field F] [Algebra A F]

/-- The Leibniz rule for an additive map from `A` into an `A`-algebra. -/
def IsLeibniz (d : A →+ F) : Prop :=
  ∀ a b, d (a * b) = algebraMap A F a * d b + algebraMap A F b * d a

theorem IsLeibniz.map_one {d : A →+ F} (hd : IsLeibniz d) : d 1 = 0 := by
  simpa using hd 1 1

/-- The quotient rule for `d`: the value it gives at `a / b`. -/
noncomputable def quotientRule (d : A →+ F) (a b : A) : F :=
  (d a * algebraMap A F b - algebraMap A F a * d b) / algebraMap A F b ^ 2

variable [IsFractionRing A F]

theorem algebraMap_ne_zero {b : A} (hb : b ≠ 0) : algebraMap A F b ≠ 0 := fun h0 =>
  hb (IsFractionRing.injective A F (by rw [h0, map_zero]))

/-- The quotient rule gives the same value on fractions with the same value. -/
theorem quotientRule_eq {d : A →+ F} (hd : IsLeibniz d) {a b a' b' : A} (hb : b ≠ 0)
    (hb' : b' ≠ 0)
    (h : algebraMap A F a / algebraMap A F b = algebraMap A F a' / algebraMap A F b') :
    quotientRule d a b = quotientRule d a' b' := by
  have hB := algebraMap_ne_zero (F := F) hb
  have hB' := algebraMap_ne_zero (F := F) hb'
  have e1 : algebraMap A F a * algebraMap A F b' = algebraMap A F a' * algebraMap A F b := by
    rwa [div_eq_div_iff hB hB'] at h
  have e1' : a * b' = a' * b := IsFractionRing.injective A F (by rw [map_mul, map_mul, e1])
  have e2 := congrArg d e1'
  rw [hd, hd] at e2
  unfold quotientRule
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  linear_combination (algebraMap A F b * algebraMap A F b') * e2 -
    (d b * algebraMap A F b' + d b' * algebraMap A F b) * e1

variable [IsDomain A]

/-- The extension of `d` to the field of fractions, at one element. -/
noncomputable def extendFracFun (d : A →+ F) (x : F) : F :=
  quotientRule d (IsLocalization.sec (nonZeroDivisors A) x).1
    (IsLocalization.sec (nonZeroDivisors A) x).2

theorem extendFracFun_div {d : A →+ F} (hd : IsLeibniz d) {a b : A} (hb : b ≠ 0) :
    extendFracFun d (algebraMap A F a / algebraMap A F b) = quotientRule d a b := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors A) (algebraMap A F a / algebraMap A F b)
  have hs2 : ((IsLocalization.sec (nonZeroDivisors A)
      (algebraMap A F a / algebraMap A F b)).2 : A) ≠ 0 := nonZeroDivisors.ne_zero (Subtype.prop _)
  refine quotientRule_eq hd hs2 hb ?_
  rw [← hs, mul_div_cancel_right₀ _ (algebraMap_ne_zero hs2)]

/-- Every element of the field of fractions is a quotient. -/
theorem exists_div (x : F) : ∃ a b : A, b ≠ 0 ∧ x = algebraMap A F a / algebraMap A F b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩

/-- The derivation of the field of fractions that extends `d` by the quotient rule. -/
noncomputable def extendFrac (d : A →+ F) (hd : IsLeibniz d) : Derivation ℤ F F :=
  Derivation.mk' (AddMonoidHom.mk' (extendFracFun d) fun x y => by
    obtain ⟨a, b, hb, rfl⟩ := exists_div (A := A) x
    obtain ⟨c, e, he, rfl⟩ := exists_div (A := A) y
    have hB := algebraMap_ne_zero (F := F) hb
    have hE := algebraMap_ne_zero (F := F) he
    have hsum : algebraMap A F a / algebraMap A F b + algebraMap A F c / algebraMap A F e =
        algebraMap A F (a * e + c * b) / algebraMap A F (b * e) := by
      rw [div_add_div _ _ hB hE, map_add, map_mul, map_mul, map_mul]
      ring
    rw [hsum, extendFracFun_div hd (mul_ne_zero hb he), extendFracFun_div hd hb,
      extendFracFun_div hd he]
    unfold quotientRule
    rw [map_add, hd, hd, hd]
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
    rw [hprod, extendFracFun_div hd (mul_ne_zero hb he), extendFracFun_div hd hb,
      extendFracFun_div hd he]
    unfold quotientRule
    rw [hd, hd]
    simp only [map_mul, smul_eq_mul]
    field_simp
    ring

theorem extendFrac_div {d : A →+ F} (hd : IsLeibniz d) {a b : A} (hb : b ≠ 0) :
    extendFrac d hd (algebraMap A F a / algebraMap A F b) = quotientRule d a b :=
  extendFracFun_div hd hb

/-- `extendFrac d` extends `d`. -/
theorem extendFrac_algebraMap (d : A →+ F) (hd : IsLeibniz d) (a : A) :
    extendFrac d hd (algebraMap A F a) = d a := by
  have h := extendFrac_div hd (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h, quotientRule, map_one, hd.map_one]
  simp

/-- A derivation of the field of fractions is determined by its values on `A`. -/
theorem extendFrac_unique (d : A →+ F) (hd : IsLeibniz d) (D : Derivation ℤ F F)
    (h : ∀ a, D (algebraMap A F a) = d a) : D = extendFrac d hd := by
  ext x
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := A) x
  have hB := algebraMap_ne_zero (F := F) hb
  rw [extendFrac_div hd hb, Derivation.leibniz_div, h, h, quotientRule]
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

/-- The derivation of the polynomials over `k` that vanishes on `k` and sends `Xᵢ` to `w i`, as
an additive map into the model. -/
noncomputable def polyModelDer (w : Fin n → Model k n) : MvPolynomial (Fin n) k →+ Model k n :=
  (MvPolynomial.mkDerivation k w).toLinearMap.toAddMonoidHom

theorem polyModelDer_apply (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    polyModelDer w p = MvPolynomial.mkDerivation k w p := rfl

theorem polyModelDer_isLeibniz (w : Fin n → Model k n) : IsLeibniz (polyModelDer w) :=
  fun a b => by
    rw [polyModelDer_apply, polyModelDer_apply, polyModelDer_apply, Derivation.leibniz,
      Algebra.smul_def, Algebra.smul_def]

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
    ModelDerSpec w (extendFrac (polyModelDer w) (polyModelDer_isLeibniz w)) where
  map_const c := by
    rw [← algebraMap_C_eq, extendFrac_algebraMap, polyModelDer_apply, MvPolynomial.derivation_C]
  map_X i := by
    rw [extendFrac_algebraMap, polyModelDer_apply, MvPolynomial.mkDerivation_X]

/-- A derivation that meets the specification is the construction: on the polynomials it is
`mkDerivation`, by induction, and so on the fractions by `extendFrac_unique`. -/
theorem ModelDerSpec.eq_extendFrac {w : Fin n → Model k n}
    {D : Derivation ℤ (Model k n) (Model k n)} (h : ModelDerSpec w D) :
    D = extendFrac (polyModelDer w) (polyModelDer_isLeibniz w) :=
  extendFrac_unique _ _ D fun p => by
    rw [polyModelDer_apply]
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
one derivation that meets `ModelDerSpec`. -/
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
    modelDer w = extendFrac (polyModelDer w) (polyModelDer_isLeibniz w) :=
  (modelDer_spec w).eq_extendFrac

theorem modelDer_algebraMap (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    modelDer w (algebraMap _ (Model k n) p) = MvPolynomial.mkDerivation k w p := by
  rw [modelDer_eq_extendFrac]
  exact extendFrac_algebraMap _ _ p

theorem modelDer_X (w : Fin n → Model k n) (i : Fin n) :
    modelDer w (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i)) = w i :=
  (modelDer_spec w).map_X i

theorem modelDer_C (w : Fin n → Model k n) (c : k) :
    modelDer w (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.C c)) = 0 := by
  rw [algebraMap_C_eq, (modelDer_spec w).map_const]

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

section Val

variable {nc : ℕ}

/-- `ℤ` inside the constants `K nc`. -/
noncomputable def K.constHom : ℤ →+* K nc := (K.polyEmbed (n := nc)).comp MvPolynomial.C

theorem K.constHom_injective : Function.Injective (K.constHom (nc := nc)) :=
  K.polyEmbed_injective.comp (MvPolynomial.C_injective _ _)

theorem K.polyEmbed_X {m : ℕ} (i : Fin m) :
    K.polyEmbed (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) = K.gen i := by
  have h := RingHom.congr_fun (K.polyEmbed_comp (n := m)) (Poly.X i)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    K.ofPolyHom_apply] at h
  rw [K.gen, ← h]
  congr 1
  simp [Poly.X]

variable (k : Type) [Field k] [Algebra (K nc) k] {n : ℕ}

/-- `ℤ` inside `k`, through the constants `K nc`. -/
noncomputable def coeffHom : ℤ →+* k := (algebraMap (K nc) k).comp K.constHom

theorem coeffHom_injective : Function.Injective (coeffHom (nc := nc) k) :=
  (algebraMap (K nc) k).injective.comp K.constHom_injective

/-- The variables of `K (nc + n)` as the generators, the first `n`, and the constants, the last
`nc`. -/
def splitVar (i : Fin (nc + n)) : Fin n ⊕ Fin nc :=
  if h : i.val < n then .inl ⟨i, h⟩ else .inr ⟨i - n, by have := i.isLt; omega⟩

theorem splitVar_injective : Function.Injective (splitVar (nc := nc) (n := n)) := by
  intro i j h
  unfold splitVar at h
  apply Fin.ext
  split_ifs at h with hi hj hj <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h <;> omega

/-- The polynomials over `ℤ` in the generators and the constants, read over `k`: the generators
are the variables of the model, and each constant variable is its value in `k`. -/
noncomputable def mvVal : MvPolynomial (Fin (nc + n)) ℤ →+* MvPolynomial (Fin n) k :=
  (MvPolynomial.map ((algebraMap (K nc) k).comp (K.polyEmbed (n := nc)))).comp
    ((MvPolynomial.sumAlgEquiv ℤ (Fin n) (Fin nc)).toRingEquiv.toRingHom.comp
      (MvPolynomial.rename splitVar).toRingHom)

theorem mvVal_injective : Function.Injective (mvVal (nc := nc) k (n := n)) := by
  have h1 : Function.Injective ((algebraMap (K nc) k).comp (K.polyEmbed (n := nc))) := by
    rw [RingHom.coe_comp]
    exact (algebraMap (K nc) k).injective.comp K.polyEmbed_injective
  unfold mvVal
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact (MvPolynomial.map_injective _ h1).comp
    ((MvPolynomial.sumAlgEquiv ℤ (Fin n) (Fin nc)).injective.comp
      (MvPolynomial.rename_injective _ splitVar_injective))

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

/-- The model over `ℤ` inside the model over `k`. -/
noncomputable def modelMap : Model ℤ (nc + n) →+* Model k n :=
  IsFractionRing.lift (A := MvPolynomial (Fin (nc + n)) ℤ)
    (g := (algebraMap (MvPolynomial (Fin n) k) (Model k n)).comp (mvVal k))
    ((IsFractionRing.injective _ (Model k n)).comp (mvVal_injective k))

theorem modelMap_algebraMap (q : MvPolynomial (Fin (nc + n)) ℤ) :
    modelMap k (algebraMap _ (Model ℤ (nc + n)) q) = algebraMap _ (Model k n) (mvVal k q) :=
  IsFractionRing.lift_algebraMap _ _

/-- The value of an element of the tower in the model over `k`. -/
noncomputable def K.val : K (nc + n) →+* Model k n := (modelMap k).comp K.toModelHom

/-- `K.val` is injective, as a homomorphism of fields. -/
theorem K.val_injective : Function.Injective (K.val (nc := nc) k (n := n)) :=
  (K.val (nc := nc) k (n := n)).injective

theorem K.val_ofPoly (p : Poly (nc + n)) :
    K.val k (K.ofPoly p) =
      algebraMap _ (Model k n) (mvVal k (HexMvPolyTheory.toMvPolynomial p)) := by
  rw [K.val, RingHom.comp_apply, K.toModelHom_apply, K.toModel_ofPoly, Poly.toModel,
    modelMap_algebraMap]

/-- A generator is its variable of the model, and a constant variable is its value in `k`. -/
theorem K.val_gen (i : Fin (nc + n)) :
    K.val k (K.gen i : K (nc + n)) =
      algebraMap (MvPolynomial (Fin n) k) (Model k n)
        (mvVal k (MvPolynomial.X i : MvPolynomial (Fin (nc + n)) ℤ)) := by
  rw [K.gen, K.val_ofPoly]
  simp [Poly.X]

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
    K.varDer_of_lt v _ (by simp)]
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

section TowerModel

/-- The model of a tower `t` over `k`: the rational functions over `k` in its generators, a
differential field with the derivation of the tower. -/
def Tower.ModelField {nc n : ℕ} (k : Type) [Field k] (_t : Tower nc n) : Type :=
  SympyProofs.Calculus.RischExpLog.Model k n

variable {nc n : ℕ} (k : Type) [Field k] (t : Tower nc n)

noncomputable instance : Field (t.ModelField k) := inferInstanceAs (Field (Model k n))

noncomputable instance : Algebra k (t.ModelField k) := inferInstanceAs (Algebra k (Model k n))

/-- The derivation of the tower in its model: generator `i` has the derivative `t.der i`, read
over `k`. -/
noncomputable instance [Algebra (K nc) k] : Differential (t.ModelField k) :=
  ⟨modelDer fun i => K.val k (t.der i)⟩

/-- The field of the tower in its model over `k`. -/
noncomputable def Tower.val [Algebra (K nc) k] (t : Tower nc n) : K (nc + n) →+* t.ModelField k :=
  K.val k

/-- A tower `t` is admissible over `k` when its model adds no constants: the constants of
`t.ModelField k` are exactly `k`. The generators are transcendental over the field below by
construction: they are independent variables. -/
def Admissible [Algebra (K nc) k] (t : Tower nc n) : Prop :=
  Differential.ContainConstants k (t.ModelField k)

variable {k t} [Algebra (K nc) k]

/-- Admissibility in the form of the step lemmas: the derivation of the tower, read over `k`, has
the constants `k`. -/
theorem admissible_iff_constantsAre :
    Admissible k t ↔ ConstantsAre k (modelDer fun i => K.val k (t.der i)) :=
  ⟨fun h _ hx => h.mem_range_of_deriv_eq_zero hx, fun h => ⟨fun hx => h _ hx⟩⟩

theorem Admissible.constantsAre (h : Admissible k t) :
    ConstantsAre k (modelDer fun i => K.val k (t.der i)) :=
  admissible_iff_constantsAre.mp h

theorem admissible_of_constantsAre (h : ConstantsAre k (modelDer fun i => K.val k (t.der i))) :
    Admissible k t :=
  admissible_iff_constantsAre.mpr h

end TowerModel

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

/-- The derivation of `F[X]` into `L` that applies `D` to the coefficients and sends `X` to `θ'`,
as an additive map. -/
noncomputable def polyStepDer (D : Derivation ℤ F F) (θ' : L) : F[X] →+ L :=
  AddMonoidHom.mk'
    (fun p => algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ')
    fun p q => by simp only [map_add, add_mul]; ring

theorem polyStepDer_apply (D : Derivation ℤ F F) (θ' : L) (p : F[X]) :
    polyStepDer D θ' p =
      algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ' :=
  rfl

theorem polyStepDer_isLeibniz (D : Derivation ℤ F F) (θ' : L) :
    IsLeibniz (polyStepDer D θ') := fun p q => by
  simp only [polyStepDer_apply, Derivation.leibniz, smul_eq_mul, derivative_mul, map_add, map_mul]
  ring

variable [IsFractionRing F[X] L]

/-- The derivation of `F(θ)`, a field of fractions `L` of `F[X]`, that extends `D` and sends `θ`
to `θ'`. -/
noncomputable def stepDer (D : Derivation ℤ F F) (θ' : L) : Derivation ℤ L L :=
  extendFrac (polyStepDer D θ') (polyStepDer_isLeibniz D θ')

theorem stepDer_algebraMap (D : Derivation ℤ F F) (θ' : L) (p : F[X]) :
    stepDer D θ' (algebraMap F[X] L p) =
      algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ' :=
  extendFrac_algebraMap _ _ p

/-- `stepDer D θ'` extends `D`. -/
theorem stepDer_C (D : Derivation ℤ F F) (θ' : L) (a : F) :
    stepDer D θ' (algebraMap F[X] L (C a)) = algebraMap F[X] L (C (D a)) := by
  rw [stepDer_algebraMap, coeffDer_C, derivative_C, map_zero, zero_mul, add_zero]

/-- `stepDer D θ'` sends `θ` to `θ'`. -/
theorem stepDer_X (D : Derivation ℤ F F) (θ' : L) : stepDer D θ' (algebraMap F[X] L X) = θ' := by
  rw [stepDer_algebraMap, coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]

end StepDer

section StepModel

open Polynomial

theorem Poly.mvLift_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (q : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (Poly.mvLift q) = Poly.mvLift (MvPolynomial.map φ q) := by
  have h : (MvPolynomial.map φ).comp (Poly.mvLift (R := R) (n := n)) =
      (Poly.mvLift (R := S) (n := n)).comp (MvPolynomial.map φ) :=
    MvPolynomial.ringHom_ext (fun r => by simp [Poly.mvLift_C])
      (fun i => by simp [Poly.mvLift_X])
  exact RingHom.congr_fun h q

/-- `finSuccEquiv` commutes with mapping the coefficients. -/
theorem finSuccEquiv_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (q : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.finSuccEquiv S n (MvPolynomial.map φ q) =
      (MvPolynomial.finSuccEquiv R n q).map (MvPolynomial.map φ) := by
  have h : (MvPolynomial.finSuccEquiv S n).toAlgHom.toRingHom.comp (MvPolynomial.map φ) =
      (mapRingHom (MvPolynomial.map φ)).comp
        (MvPolynomial.finSuccEquiv R n).toAlgHom.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [MvPolynomial.finSuccEquiv_apply])
      (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MvPolynomial.finSuccEquiv_X_zero]
        · simp [MvPolynomial.finSuccEquiv_X_succ])
  exact RingHom.congr_fun h q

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

/-- The derivation of height `n + 1` restricts to the one of height `n` when the lower generators
keep their derivatives. -/
theorem modelDer_liftModel (w : Fin n → Model k n) (θ' : Model k (n + 1)) (x : Model k n) :
    modelDer (Fin.cons θ' fun i => liftModel (w i)) (liftModel x) = liftModel (modelDer w x) := by
  set W : Fin (n + 1) → Model k (n + 1) := Fin.cons θ' fun i => liftModel (w i) with hW
  have poly : ∀ p : MvPolynomial (Fin n) k, modelDer W (liftModel (algebraMap _ (Model k n) p)) =
      liftModel (modelDer w (algebraMap _ (Model k n) p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [liftModel_algebraMap, Poly.mvLift_C, modelDer_C, modelDer_C, map_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p i hp =>
      have hX : modelDer W (liftModel
          (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i))) =
          liftModel (modelDer w
            (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i))) := by
        rw [liftModel_algebraMap, Poly.mvLift_X, modelDer_X, modelDer_X, hW, Fin.cons_succ]
      rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz, hp, hX, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  obtain ⟨p, q, _, rfl⟩ := exists_div (A := MvPolynomial (Fin n) k) x
  rw [map_div₀, der_div, der_div, map_div₀, map_sub, map_mul, map_mul, map_pow, poly, poly]

/-- The constants of height `n` stay constants at height `n + 1`. -/
theorem liftModel_algebraMap_const (a : k) :
    liftModel (algebraMap k (Model k n) a) = algebraMap k (Model k (n + 1)) a := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Model k n),
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Model k (n + 1)),
    liftModel_algebraMap, MvPolynomial.algebraMap_eq, Poly.mvLift_C, MvPolynomial.algebraMap_eq]

/-- The step in the model. When the lower generators keep their derivatives `w`, the derivation of
height `n + 1` is `stepDer` over the derivation of height `n`, with `θ′` the derivative of the
newest generator. -/
theorem modelDer_step (w : Fin n → Model k n) (θ' : Model k (n + 1)) :
    modelDer (Fin.cons θ' fun i => liftModel (w i)) = stepDer (modelDer w) θ' := by
  set W : Fin (n + 1) → Model k (n + 1) := Fin.cons θ' fun i => liftModel (w i) with hW
  refine extendFrac_unique _ _ (modelDer W) fun P => ?_
  induction P using Polynomial.induction_on with
  | C a =>
    rw [algebraMap_step, stepEmbed_C, modelDer_liftModel, polyStepDer_apply, coeffDer_C,
      derivative_C, map_zero, zero_mul, add_zero, algebraMap_step, stepEmbed_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial m a hm =>
    have e : C a * X ^ (m + 1) = C a * X ^ m * X := by ring
    have hX : modelDer W (algebraMap (Model k n)[X] (Model k (n + 1)) X) =
        polyStepDer (modelDer w) θ' X := by
      rw [algebraMap_step, stepEmbed_X, modelDer_X, hW, Fin.cons_zero, polyStepDer_apply,
        coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]
    rw [e, map_mul, Derivation.leibniz, polyStepDer_isLeibniz, hm, hX, smul_eq_mul, smul_eq_mul]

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

theorem modelMap_liftModel (y : Model ℤ (nc + n)) :
    modelMap (nc := nc) k (n := n + 1) (liftModel y) =
      liftModel (modelMap (nc := nc) k (n := n) y) := by
  have h : (modelMap (nc := nc) k (n := n + 1)).comp (liftModel (n := nc + n)) =
      (liftModel (R := k) (n := n)).comp (modelMap (nc := nc) k (n := n)) :=
    IsFractionRing.ringHom_ext (A := MvPolynomial (Fin (nc + n)) ℤ) fun q => by
      have h1 : modelMap (nc := nc) k (n := n + 1)
          (liftModel (algebraMap _ (Model ℤ (nc + n)) q)) =
            algebraMap _ (Model k (n + 1)) (mvVal (nc := nc) k (n := n + 1) (Poly.mvLift q)) := by
        rw [liftModel_algebraMap (n := nc + n)]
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
  have h : (K.polyEmbed q).toModel = algebraMap _ (Model ℤ (nc + n)) q := by
    rw [← K.equiv_apply, K.polyEmbed, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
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
    IsFractionRing.ringHom_ext (A := MvPolynomial (Fin nc) ℤ) fun q => by
      change K.val k (n := 0) (K.polyEmbed q) =
        algebraMap k (Model k 0) (algebraMap (K nc) k (K.polyEmbed q))
      rw [K.val_polyEmbed k (n := 0) q]
      exact RingHom.congr_fun hp q
  have := RingHom.congr_fun h (K.equiv x)
  rwa [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this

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

end SympyProofs.Calculus.RischExpLog
