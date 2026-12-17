module

public import SympyProofs.Calculus.RischExpLog.Liouville.Proof

/-! The converse of Liouville's theorem: a Liouville form gives an elementary integral.

`f = Σⱼ cⱼ uⱼ′/uⱼ + v′` has the antiderivative `v + Σⱼ cⱼ log uⱼ`. The logarithms are adjoined one
at a time over the field `E` reached so far. When `uⱼ′/uⱼ` is already a derivative `b′` in `E`,
`cⱼ uⱼ′/uⱼ = (cⱼ b)′` joins `v`. Otherwise `θ` with `θ′ = uⱼ′/uⱼ` is adjoined in `FracPoly E`, the
rational functions over `E` with the derivation `stepDer`: a logarithm that adds no constants
(`noNewConstants_prim`), so an elementary step. With Liouville's theorem, `f` has an elementary
integral exactly when it has a Liouville form (`hasElementaryIntegral_iff`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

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

end SympyProofs.Calculus.RischExpLog
