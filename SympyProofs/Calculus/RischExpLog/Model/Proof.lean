module

public import SympyProofs.Calculus.RischExpLog.Der.Proof
public import SympyProofs.Calculus.RischExpLog.Step.Proof
public import SympyProofs.Calculus.RischExpLog.Model.Der
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Localization.Integral
public import SympyProofs.Calculus.RischExpLog.Tower.Program

/-! The model of a tower over a field `k` of constants.

* `Model k n` is the field of rational functions in `n` variables over `k`, and `modelDer w` is
  its derivation that vanishes on `k` and sends generator `i` to `w i`, in `Model/Der.lean`.
* `K.val` maps a tower into the model. It is injective and commutes with `der`.
* The step in the model: `Model k (n + 1)` is the field of fractions of `(Model k n)[X]`, with
  `X` the newest generator, and its derivation is `stepDer`, the derivation of `F(θ)` that
  extends the one of `F` by `θ′`. `stepVal` reads `K.stepHom` in the model.
* Constants and Liouville forms, for the theorems of later stages.
* The derivation of a tower in the model, `Tower.derivation`, one generator at a time by
  `stepDer`, and its admissibility. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory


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

variable [IsFractionRing F[X] L]

/-- The derivation of `F(θ)`, a field of fractions `L` of `F[X]`, that extends `D` and sends `θ`
to `θ'`. -/
noncomputable def stepDer (D : Derivation ℤ F F) (θ' : L) : Derivation ℤ L L :=
  extendFrac (polyStepDer D θ')

theorem stepDer_algebraMap (D : Derivation ℤ F F) (θ' : L) (p : F[X]) :
    stepDer D θ' (algebraMap F[X] L p) =
      algebraMap F[X] L (coeffDer D p) + algebraMap F[X] L (derivative p) * θ' :=
  extendFrac_algebraMap _ p

/-- `stepDer D θ'` extends `D`. -/
theorem stepDer_C (D : Derivation ℤ F F) (θ' : L) (a : F) :
    stepDer D θ' (algebraMap F[X] L (C a)) = algebraMap F[X] L (C (D a)) := by
  rw [stepDer_algebraMap, coeffDer_C, derivative_C, map_zero, zero_mul, add_zero]

/-- `stepDer D θ'` sends `θ` to `θ'`. -/
theorem stepDer_X (D : Derivation ℤ F F) (θ' : L) : stepDer D θ' (algebraMap F[X] L X) = θ' := by
  rw [stepDer_algebraMap, coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]

/-- **`stepDer` is unique.** A derivation of `L` that extends `D` and sends `θ` to `θ'` is
`stepDer D θ'`: it agrees with it on `F[X]`, by induction. -/
theorem stepDer_unique {D : Derivation ℤ F F} {θ' : L} {D' : Derivation ℤ L L}
    (hC : ∀ a : F, D' (algebraMap F[X] L (C a)) = algebraMap F[X] L (C (D a)))
    (hX : D' (algebraMap F[X] L X) = θ') : D' = stepDer D θ' := by
  refine extendFrac_unique _ D' fun p => ?_
  induction p using Polynomial.induction_on with
  | C a => rw [hC, polyStepDer_apply, coeffDer_C, derivative_C, map_zero, zero_mul, add_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial m a hm =>
    have hθ : polyStepDer D θ' X = θ' := by
      rw [polyStepDer_apply, coeffDer_X, derivative_X, map_zero, map_one, one_mul, zero_add]
    rw [show C a * X ^ (m + 1) = C a * X ^ m * X by ring, map_mul, Derivation.leibniz D',
      leibniz_algebraMap (polyStepDer D θ'), hm, hX, hθ, smul_eq_mul, smul_eq_mul]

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

section TowerDer

open Polynomial

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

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
    refine stepDer_unique (fun z => ?_) ?_
    · rw [algebraMap_step_C, algebraMap_step_C, h.log_below]
    · rw [h.log_der]
  | _, .exp t u => by
    rw [Tower.derivation, ← Tower.derivation_unique h t]
    refine stepDer_unique (fun z => ?_) ?_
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

end SympyProofs.Calculus.RischExpLog
