module

public import SympyProofs.Calculus.RischExpLog.Level.Proof
public import Mathlib.FieldTheory.Differential.Liouville

/-! Liouville's theorem, and no elementary antiderivative after `nonelementary`.

* **The logarithm and exponential steps.** Let `K = F(θ)` with `θ` transcendental and no new
  constants. `K` is a field of fractions of `F[X]`, with `X ↦ θ`, and its derivation is `stepDer`,
  being determined by its values on `F[θ]`. An element `a ∈ F` with a Liouville form in `K` has
  one in `F`, by the coefficient problems of `Reduced/`: some `a − c w` has one over `F` for a
  constant `c`, where `w = b′ / b` at `log b`, a logarithmic derivative, and `w = u′` at `exp u`,
  with `c u′ = (c u)′`.
* **Elementary extensions.** A tower of steps, each algebraic, a logarithm or an exponential,
  and each adding no constants. Algebraic steps are Liouville by Mathlib
  (`isLiouville_of_finiteDimensional`), and Liouville extensions compose (`IsLiouville.trans`).
  So an element with an antiderivative in an elementary extension has a Liouville form over the
  field.
* **After `nonelementary`.** In an admissible tower the integrand has no Liouville form in the
  model, so no antiderivative in any elementary extension of it. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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
    refine extendFrac_unique _ _ _ fun p => ?_
    simp only [polyStepDer_apply, halg]
    rw [← ht, deriv_aeval_eq]
    rfl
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

/-- An elementary extension `E / F`: a finite tower of elementary steps. -/
inductive IsElementary (F : Type) [Field F] [Differential F] :
    (E : Type) → [Field E] → [Differential E] → [Algebra F E] → Prop
  /-- `F` itself. -/
  | refl : IsElementary F F
  /-- One more elementary step `E / K` over an elementary extension `K / F`. -/
  | step {K E : Type} [Field K] [Differential K] [Algebra F K] [Field E] [Differential E]
      [Algebra K E] [DifferentialAlgebra K E] [Algebra F E] [IsScalarTower F K E] :
      IsElementary F K → IsElementaryStep K E → IsElementary F E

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

section Tower

open Differential

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] [IsAlgClosed k] [CharZero R]
  [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

/-- **No elementary antiderivative.** In an admissible tower over an algebraically closed `k`,
after `nonelementary` the integrand has no antiderivative in any elementary extension of the
model: it would have a Liouville form in the model, by Liouville's theorem. -/
theorem Tower.no_elementary_antiderivative (t : Tower R nc n) (hk : Admissible k t.der)
    {f : K R (nc + n)} (h : t.integrate f = .nonelementary) [Differential (Model k n)]
    (hD : (Differential.deriv : Derivation ℤ (Model k n) (Model k n)) =
      modelDer fun i => K.val k (t.der i))
    {E : Type} [Field E] [Differential E] [Algebra (Model k n) E]
    (hE : IsElementary (Model k n) E) (y : E) : y′ ≠ algebraMap (Model k n) E (K.val k f) := by
  intro hy
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hLF := hE.hasLiouvilleForm hy
  rw [hD] at hLF
  exact Tower.integrate_complete k t hk h hLF

end Tower

end SympyProofs.Calculus.RischExpLog
