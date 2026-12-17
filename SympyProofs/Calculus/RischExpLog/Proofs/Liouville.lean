module

public import SympyProofs.Calculus.RischExpLog.Proofs.Level
public import Mathlib.FieldTheory.Differential.Liouville

/-! Liouville's theorem for logarithms and exponentials, and its converse. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! Liouville's theorem: an element with an antiderivative in an elementary extension has a
Liouville form. Elementary extensions, `IsElementary`, are defined in `Proofs/Model`.

* **The logarithm and exponential steps.** Let `K = F(θ)` with `θ` transcendental and no new
  constants. `K` is a field of fractions of `F[X]`, with `X ↦ θ`, and its derivation is `stepDer`,
  being determined by its values on `F[θ]`. An element `a ∈ F` with a Liouville form in `K` has
  one in `F`, by the coefficient problems of `Proofs/Normal`: some `a − c w` has one over `F` for a
  constant `c`, where `w = b′ / b` at `log b`, a logarithmic derivative, and `w = u′` at `exp u`,
  with `c u′ = (c u)′`.
* **Elementary extensions.** A tower of steps, each algebraic, a logarithm or an exponential,
  and each adding no constants. Algebraic steps are Liouville by Mathlib
  (`isLiouville_of_finiteDimensional`), and Liouville extensions compose (`IsLiouville.trans`).
  So an element with an antiderivative in an elementary extension has a Liouville form over the
  field.
* **The converse**, at the end of this file: a Liouville form gives an elementary integral,
  so `HasElementaryIntegral` is `HasLiouvilleForm` (`hasElementaryIntegral_iff`). -/

section LiouvilleLawsPart

open Polynomial

section Steps

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F}

/-- **The logarithm step.** For `θ′ = b′ / b` with no new constants, an element `a` of `F` with a
Liouville form in `F(θ)` has one in `F`: some `a − c b′ / b` has one, for a constant `c`. -/
theorem hasLiouvilleForm_of_log {b : F}
    (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C (D b / b))))) {a : F}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C (D b / b)))) (algebraMap F[X] L (C a))) :
    HasLiouvilleForm D a := by
  obtain ⟨-, h0⟩ := prim_coeff hc h (n := 0) (by rw [natDegree_C])
  obtain ⟨c, hcD, hLF⟩ := h0 rfl
  rw [coeff_C_zero] at hLF
  have h' := hLF.add (HasLiouvilleForm.log (u := b) hcD)
  rwa [sub_add_cancel] at h'

/-- **The exponential step.** For `θ′ = u′ θ` with no new constants, an element `a` of `F` with a
Liouville form in `F(θ)` has one in `F`: some `a − c u′` has one, for a constant `c`, and
`c u′ = (c u)′`. -/
theorem hasLiouvilleForm_of_exp {u : F}
    (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C (D u) * X)))) {a : F}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C (D u) * X))) (algebraMap F[X] L (C a))) :
    HasLiouvilleForm D a := by
  have h' : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C (D u) * X)))
      (algebraMap F[X] L (C a) / algebraMap F[X] L X ^ 0) := by
    rwa [pow_zero, div_one]
  obtain ⟨-, c, hcD, hLF⟩ := hexp_coeff hc h'
  rw [coeff_C_zero] at hLF
  have h'' := hLF.add (HasLiouvilleForm.der (c * u))
  rwa [Derivation.leibniz, hcD, smul_zero, add_zero, smul_eq_mul, sub_add_cancel] at h''

end Steps

section Transfer

open Differential IntermediateField

variable {F K : Type} [Field F] [Field K] [Differential F] [Differential K] [Algebra F K]
  [DifferentialAlgebra F K]

/-- A transcendental step `K = F(θ)`, with `θ′` a polynomial `t` in `θ`, is Liouville when the
step theorem holds in every field of fractions of `F[X]`: `K` is one, with `X ↦ θ`, and its
derivation is `stepDer` with `θ ↦ t(θ)`. -/
theorem isLiouville_of_transcendental [CharZero F] [ContainConstants F K] {θ : K}
    (hθ : Transcendental F θ) (hgen : F⟮θ⟯ = ⊤) {t : F[X]} (ht : θ′ = aeval θ t)
    (hstep : ∀ {L : Type} [Field L] [Algebra F[X] L] [IsFractionRing F[X] L],
      NoNewConstants F (stepDer (Differential.deriv : Derivation ℤ F F) (algebraMap F[X] L t)) →
        ∀ a : F, HasLiouvilleForm (stepDer (Differential.deriv : Derivation ℤ F F)
          (algebraMap F[X] L t)) (algebraMap F[X] L (C a)) →
            HasLiouvilleForm (Differential.deriv : Derivation ℤ F F) a) :
    IsLiouville F K := by
  let _ : Algebra F[X] K := (Polynomial.aeval θ).toRingHom.toAlgebra
  have halg : ∀ p : F[X], algebraMap F[X] K p = aeval θ p := fun p => rfl
  have : IsFractionRing F[X] K := by
    have hinj : Function.Injective (algebraMap F[X] K) := transcendental_iff_injective.mp hθ
    have : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    refine IsFractionRing.of_field F[X] K fun z => ?_
    have hz : z ∈ F⟮θ⟯ := by
      rw [hgen]
      trivial
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff F z).mp hz
    exact ⟨r, s, hrs⟩
  have hD : (Differential.deriv : Derivation ℤ K K) =
      stepDer (Differential.deriv : Derivation ℤ F F) (algebraMap F[X] K t) := by
    refine stepDer_unique ⟨fun a => ?_, ?_⟩
    · rw [halg, halg, aeval_C, aeval_C, deriv_algebraMap]
    · rw [halg, halg, aeval_X, ht]
  have hc : NoNewConstants F
      (stepDer (Differential.deriv : Derivation ℤ F F) (algebraMap F[X] K t)) := by
    intro x hx
    rw [← hD] at hx
    obtain ⟨c, rfl⟩ := mem_range_of_deriv_eq_zero F hx
    exact ⟨c, by rw [halg, aeval_C]⟩
  refine ⟨fun a ι _ c hc0 u v h => ?_⟩
  have hLF : HasLiouvilleForm
      (stepDer (Differential.deriv : Derivation ℤ F F) (algebraMap F[X] K t))
      (algebraMap F[X] K (C a)) := by
    refine ⟨ι, inferInstance, fun x => algebraMap F K (c x), fun x => ?_, u, v, ?_⟩
    · rw [← hD]
      change (algebraMap F K (c x))′ = 0
      rw [deriv_algebraMap, hc0 x, map_zero]
    · rw [← hD, halg, aeval_C]
      exact h
  obtain ⟨ι₀, _, c₀, hc₀, u₀, v₀, h₀⟩ := hstep hc a hLF
  exact ⟨ι₀, inferInstance, c₀, hc₀, u₀, v₀, h₀⟩

/-- **Liouville's theorem for a logarithm.** `F(θ)` with `θ` transcendental, `θ′ = b′ / b` and no
new constants is a Liouville extension of `F`. -/
theorem isLiouville_of_log [CharZero F] [ContainConstants F K] {θ : K}
    (hθ : Transcendental F θ) (hgen : F⟮θ⟯ = ⊤) {b : F}
    (hlog : θ′ = algebraMap F K (Differential.logDeriv b)) : IsLiouville F K :=
  isLiouville_of_transcendental hθ hgen (t := C (Differential.logDeriv b))
    (by rw [hlog, aeval_C]) fun hc a h => hasLiouvilleForm_of_log hc h

/-- **Liouville's theorem for an exponential.** `F(θ)` with `θ` transcendental, `θ′ = u′ θ` and
no new constants is a Liouville extension of `F`. -/
theorem isLiouville_of_exp [CharZero F] [ContainConstants F K] {θ : K}
    (hθ : Transcendental F θ) (hgen : F⟮θ⟯ = ⊤) {u : F}
    (hexp : θ′ = algebraMap F K u′ * θ) : IsLiouville F K :=
  isLiouville_of_transcendental hθ hgen (t := C u′ * X)
    (by rw [hexp, map_mul, aeval_C, aeval_X]) fun hc a h => hasLiouvilleForm_of_exp hc h

end Transfer

section Elementary

open Differential IntermediateField

/-- **Liouville's theorem for one step.** An elementary step is a Liouville extension: an
algebraic one by Mathlib, and a transcendental logarithm or exponential by the step theorems. -/
theorem IsElementaryStep.isLiouville {F K : Type} [Field F] [Field K] [Differential F]
    [Differential K] [Algebra F K] [DifferentialAlgebra F K] [CharZero F]
    (h : IsElementaryStep F K) : IsLiouville F K := by
  have := h.constants
  rcases h.gen with hfin | ⟨θ, hgen, hθ⟩
  · exact isLiouville_of_finiteDimensional
  · by_cases ht : Transcendental F θ
    · rcases hθ with ⟨a, ha⟩ | ⟨u, hu⟩
      · exact isLiouville_of_log ht hgen ha
      · exact isLiouville_of_exp ht hgen hu
    · have hint : IsIntegral F θ := (not_not.mp ht).isIntegral
      have : FiniteDimensional F F⟮θ⟯ := adjoin.finiteDimensional hint
      have : FiniteDimensional F (⊤ : IntermediateField F K) :=
        (equivOfEq hgen).toLinearEquiv.finiteDimensional
      have : FiniteDimensional F K := topEquiv.toLinearEquiv.finiteDimensional
      exact isLiouville_of_finiteDimensional

variable {F : Type} [Field F] [Differential F]

/-- The derivation of an elementary extension extends the one of `F`. -/
theorem IsElementary.differentialAlgebra {E : Type} [Field E] [Differential E] [Algebra F E]
    (h : IsElementary F E) : DifferentialAlgebra F E := by
  induction h with
  | refl => infer_instance
  | @step K E _ _ _ _ _ _ _ _ _ _ _ ih =>
    have := ih
    constructor
    intro a
    rw [IsScalarTower.algebraMap_apply F K E, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply F K E]

/-- An elementary extension adds no constants. -/
theorem IsElementary.containConstants {E : Type} [Field E] [Differential E] [Algebra F E]
    (h : IsElementary F E) : ContainConstants F E := by
  induction h with
  | refl => infer_instance
  | @step K E _ _ _ _ _ _ _ _ _ hK hE ih =>
    have := ih
    have := hE.constants
    have := hK.differentialAlgebra
    constructor
    intro x hx
    obtain ⟨y, rfl⟩ := mem_range_of_deriv_eq_zero K hx
    have hy : y′ = 0 := (algebraMap K E).injective (by rw [← deriv_algebraMap, hx, map_zero])
    obtain ⟨z, rfl⟩ := mem_range_of_deriv_eq_zero F hy
    exact ⟨z, IsScalarTower.algebraMap_apply F K E z⟩

/-- **Liouville's theorem**, as a property of the extension: an elementary extension of a field of
characteristic `0` is a Liouville extension. -/
theorem IsElementary.isLiouville [CharZero F] {E : Type} [Field E] [Differential E] [Algebra F E]
    (h : IsElementary F E) : IsLiouville F E := by
  induction h with
  | refl => exact IsLiouville.rfl F
  | @step K E _ _ _ _ _ _ _ _ _ hK hE ih =>
    have := hK.differentialAlgebra
    have := hK.containConstants
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    exact IsLiouville.trans F K ih hE.isLiouville

/-- **Liouville's theorem.** An element of a differential field of characteristic `0` with an
antiderivative in an elementary extension has a Liouville form over the field. -/
theorem IsElementary.hasLiouvilleForm [CharZero F] {E : Type} [Field E] [Differential E]
    [Algebra F E] (h : IsElementary F E) {a : F} {y : E} (hy : y′ = algebraMap F E a) :
    HasLiouvilleForm (Differential.deriv : Derivation ℤ F F) a := by
  obtain ⟨ι₀, _, c₀, hc₀, u₀, v₀, h₀⟩ := h.isLiouville.isLiouville a Empty Empty.elim
    (fun x => x.elim) Empty.elim y (by simp [hy])
  exact ⟨ι₀, inferInstance, c₀, hc₀, u₀, v₀, h₀⟩

end Elementary

end LiouvilleLawsPart

/-! The converse of Liouville's theorem: a Liouville form gives an elementary integral.

`f = Σⱼ cⱼ uⱼ′/uⱼ + v′` has the antiderivative `v + Σⱼ cⱼ log uⱼ`. The logarithms are adjoined one
at a time over the field `E` reached so far. When `uⱼ′/uⱼ` is already a derivative `b′` in `E`,
`cⱼ uⱼ′/uⱼ = (cⱼ b)′` joins `v`. Otherwise `θ` with `θ′ = uⱼ′/uⱼ` is adjoined in `FracPoly E`, the
rational functions over `E` with the derivation `stepDer`: a logarithm that adds no constants
(`noNewConstants_prim`), so an elementary step. With Liouville's theorem, `f` has an elementary
integral exactly when it has a Liouville form (`hasElementaryIntegral_iff`). -/

section AdjoinLogPart

open Differential Polynomial IntermediateField

section FracPoly

variable (E : Type) [Field E]

/-- The rational functions in one variable over `E`: `FractionRing E[X]` as a definition, so that
its `ℤ`-algebra is the field's and a derivation can be taken on it. -/
def FracPoly : Type := FractionRing E[X]

noncomputable instance : Field (FracPoly E) := inferInstanceAs (Field (FractionRing E[X]))

noncomputable instance : Algebra E[X] (FracPoly E) :=
  inferInstanceAs (Algebra E[X] (FractionRing E[X]))

instance : IsFractionRing E[X] (FracPoly E) :=
  inferInstanceAs (IsFractionRing E[X] (FractionRing E[X]))

noncomputable instance : Algebra E (FracPoly E) := inferInstanceAs (Algebra E (FractionRing E[X]))

instance : IsScalarTower E E[X] (FracPoly E) :=
  inferInstanceAs (IsScalarTower E E[X] (FractionRing E[X]))

end FracPoly

section Step

variable {E L : Type} [Field E] [Field L] [Algebra E[X] L] [IsFractionRing E[X] L] [Algebra E L]
  [IsScalarTower E E[X] L]

omit [IsFractionRing E[X] L] in
theorem algebraMap_eq_C (c : E) : algebraMap E L c = algebraMap E[X] L (C c) := by
  rw [IsScalarTower.algebraMap_apply E E[X] L, Polynomial.algebraMap_eq]

/-- `L` is generated over `E` by the image `θ` of `X`. -/
theorem adjoin_gen_eq_top : E⟮algebraMap E[X] L X⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := E[X]) z
  have h : ∀ r : E[X], algebraMap E[X] L r = aeval (algebraMap E[X] L X) r := fun r => by
    have hφ : IsScalarTower.toAlgHom E E[X] L = aeval (algebraMap E[X] L X) :=
      Polynomial.algHom_ext (by simp)
    simpa using congrArg (fun φ : E[X] →ₐ[E] L => φ r) hφ
  rw [mem_adjoin_simple_iff]
  exact ⟨p, q, by rw [h p, h q]⟩

variable [Differential E] [Differential L]

/-- With the derivation `stepDer`, `L` is a differential algebra over `E`. -/
theorem differentialAlgebra_of_stepDer {a : E}
    (hL : (Differential.deriv : Derivation ℤ L L) =
      stepDer (Differential.deriv : Derivation ℤ E E) (algebraMap E[X] L (C a))) :
    DifferentialAlgebra E L :=
  ⟨fun b => by
    show (Differential.deriv : Derivation ℤ L L) _ = _
    rw [hL, algebraMap_eq_C, algebraMap_eq_C, stepDer_C]⟩

/-- **A new logarithm is an elementary step.** Adjoining `θ` with `θ′ = u′/u`, when `u′/u` is not
a derivative in `E`, adds no constants. -/
theorem isElementaryStep_log [CharZero E] {u : E} (ha : ∀ y : E, y′ ≠ Differential.logDeriv u)
    (hL : (Differential.deriv : Derivation ℤ L L) =
      stepDer (Differential.deriv : Derivation ℤ E E)
        (algebraMap E[X] L (C (Differential.logDeriv u)))) :
    IsElementaryStep E L where
  constants := ⟨fun {x} hx => by
    obtain ⟨c, rfl⟩ := noNewConstants_prim (L := L) ha x (by rw [← hL]; exact hx)
    exact ⟨c, algebraMap_eq_C c⟩⟩
  gen := Or.inr ⟨algebraMap E[X] L X, adjoin_gen_eq_top, Or.inl ⟨u, by
    show (Differential.deriv : Derivation ℤ L L) _ = _
    rw [hL, stepDer_X, algebraMap_eq_C]⟩⟩

end Step

section Integral

variable {F : Type} [Field F] [Differential F] [CharZero F]

/-- Adjoining the logarithms of a Liouville form one at a time, over an elementary extension `E`
in which `f = Σ cⱼ uⱼ′/uⱼ + y₀′`, gives an elementary extension with an antiderivative of `f`. -/
theorem exists_elementary_of_logs (f : F) : ∀ (s : List (F × F)) (E : Type) [Field E]
    [Differential E] [Algebra F E], IsElementary F E → (∀ p ∈ s, p.1′ = 0) → ∀ y₀ : E,
    algebraMap F E f =
      (s.map fun p => algebraMap F E p.1 * Differential.logDeriv (algebraMap F E p.2)).sum + y₀′ →
    ∃ (E' : Type) (_ : Field E') (_ : Differential E') (_ : Algebra F E'),
      IsElementary F E' ∧ ∃ y : E', y′ = algebraMap F E' f := by
  intro s
  induction s with
  | nil =>
    intro E _ _ _ hE _ y₀ h
    exact ⟨E, inferInstance, inferInstance, inferInstance, hE, y₀, by simpa using h.symm⟩
  | cons p s ih =>
    intro E _ _ _ hE hc y₀ h
    have := hE.differentialAlgebra
    have hc0 : (algebraMap F E p.1)′ = 0 := by
      rw [deriv_algebraMap, hc p List.mem_cons_self, map_zero]
    have hcs : ∀ q ∈ s, q.1′ = 0 := fun q hq => hc q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.sum_cons] at h
    by_cases hb : ∃ b : E, b′ = Differential.logDeriv (algebraMap F E p.2)
    · obtain ⟨b, hb⟩ := hb
      refine ih E hE hcs (y₀ + algebraMap F E p.1 * b) ?_
      rw [h, map_add, Derivation.leibniz, hc0, hb, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      ring
    · simp only [not_exists] at hb
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
      let _ : Differential (FracPoly E) := ⟨stepDer (Differential.deriv : Derivation ℤ E E)
        (algebraMap E[X] (FracPoly E) (C (Differential.logDeriv (algebraMap F E p.2))))⟩
      have hstep : IsElementaryStep E (FracPoly E) := isElementaryStep_log hb rfl
      have : DifferentialAlgebra E (FracPoly E) := differentialAlgebra_of_stepDer rfl
      let _ : Algebra F (FracPoly E) :=
        ((algebraMap E (FracPoly E)).comp (algebraMap F E)).toAlgebra
      have : IsScalarTower F E (FracPoly E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hθ : (algebraMap E[X] (FracPoly E) X)′ =
          algebraMap E (FracPoly E) (Differential.logDeriv (algebraMap F E p.2)) := by
        rw [algebraMap_eq_C]
        exact stepDer_X _ _
      refine ih (FracPoly E) (hE.step hstep) hcs
        (algebraMap E (FracPoly E) y₀ + algebraMap F (FracPoly E) p.1 * algebraMap E[X] _ X) ?_
      rw [IsScalarTower.algebraMap_apply F E (FracPoly E) f, h]
      simp only [IsScalarTower.algebraMap_apply F E (FracPoly E), logDeriv_algebraMap, map_add,
        map_mul, map_list_sum, List.map_map, Function.comp_def, Derivation.leibniz, hθ,
        deriv_algebraMap, hc0, map_zero, smul_eq_mul]
      ring

/-- **The converse of Liouville's theorem.** A Liouville form `f = Σⱼ cⱼ uⱼ′/uⱼ + v′` gives the
elementary integral `v + Σⱼ cⱼ log uⱼ`. -/
theorem HasLiouvilleForm.hasElementaryIntegral {F : Type} [Field F] [CharZero F]
    {D : Derivation ℤ F F} {f : F} (h : HasLiouvilleForm D f) : HasElementaryIntegral D f := by
  let _ : Differential F := ⟨D⟩
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := h
  refine exists_elementary_of_logs _ ((Finset.univ : Finset ι).toList.map fun j => (c j, u j)) F
    IsElementary.refl (fun p hp => ?_) v ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    exact hc j
  · simp only [List.map_map, Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply,
      Finset.sum_map_toList]
    rfl

/-- **Elementary integrals are Liouville forms.** `f` has an antiderivative in an elementary
extension exactly when it has a Liouville form: by Liouville's theorem one way, by adjoining the
logarithms the other. -/
theorem hasElementaryIntegral_iff {F : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}
    {f : F} : HasElementaryIntegral D f ↔ HasLiouvilleForm D f := by
  refine ⟨fun h => ?_, HasLiouvilleForm.hasElementaryIntegral⟩
  let _ : Differential F := ⟨D⟩
  obtain ⟨E, _, _, _, hE, y, hy⟩ := h
  exact hE.hasLiouvilleForm hy

end Integral

end AdjoinLogPart

end SympyProofs.Calculus.RischExpLog
