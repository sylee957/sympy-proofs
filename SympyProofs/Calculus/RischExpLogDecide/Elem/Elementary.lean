module

public import SympyProofs.Calculus.RischExpLogDecide.Elem.Proof
public import SympyProofs.Calculus.RischExpLog.Model.Forms
public import SympyProofs.Calculus.RischExpLog.Liouville.AdjoinLog
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import SympyProofs.Calculus.RischExpLogDecide.Constants.Alpha

/-! Terms to fields: the values of a term generate an elementary extension.

Let `E` be a differential field over `F` that adds no constants, and `ρ` a valuation valid for
`G` in `E`, with the constants and `x` from `F`. Adjoining the values of the exponentials,
logarithms and roots of `G` to `F`, innermost first, gives a tower of intermediate fields of
`E`, each closed under the derivation, and each step an `IsElementaryStep` of the core:

* an exponential `θ′ = u′ θ` or a logarithm `θ′ = a′ / a` of an element of the field below,
  generating the step;
* a root, algebraic over the field below, whose derivative `−(Σᵢ gᵢ′ rⁱ) / (Σᵢ i gᵢ rⁱ⁻¹)` lies
  in the step.

So `Elem.isElementary`: the value of `G` lies in an elementary extension of `F`, in the core's
sense `IsElementary`. With `Elem.valid_deriv`, a term whose symbolic derivative has the value
`f` gives `HasElementaryIntegral` for `f` (`HasElementaryTermIntegral.hasElementaryIntegral`).

Conversely, logarithms can be adjoined: an elementary extension has a logarithm of each element
of a list (`exists_logs`), each new one adjoined as in the core's converse of Liouville's
theorem. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Differential IntermediateField Polynomial

section Closed

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Differential E]

/-- The derivation of `E` on an intermediate field that it maps into itself. -/
@[reducible]
def differentialOfClosed (M : IntermediateField K E) (h : ∀ x ∈ M, x′ ∈ M) : Differential M where
  deriv :=
    { toFun := fun x => ⟨(x : E)′, h x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ (x : E) y)
      map_smul' := fun n x => Subtype.ext (by simp)
      map_one_eq_zero' := Subtype.ext (by simp)
      leibniz' := fun a b => Subtype.ext (by simp [Derivation.leibniz]) }

/-- The intermediate field `K⟮t⟯` is closed under the derivation when `t′` lies in it. -/
theorem deriv_mem_adjoin [Differential K] [DifferentialAlgebra K E] {t : E}
    (ht : t′ ∈ K⟮t⟯) {x : E} (hx : x ∈ K⟮t⟯) : x′ ∈ K⟮t⟯ := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
  | algebraMap c => rw [deriv_algebraMap]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end Closed

variable {F E : Type} [Field F] [Field E] [Differential F] [Differential E] [Algebra F E]

/-- An elementary extension `K` of `F` inside `E`, in the core's sense `IsElementary`, with the
derivation of `E`. -/
structure ElemSub (F E : Type) [Field F] [Field E] [Differential F] [Differential E]
    [Algebra F E] where
  /-- The field. -/
  K : Type
  /-- Its field structure. -/
  [field : Field K]
  /-- Its derivation. -/
  [differential : Differential K]
  /-- `K` over `F`. -/
  [algebraF : Algebra F K]
  /-- `E` over `K`. -/
  [algebraE : Algebra K E]
  /-- The derivation of `E` extends that of `K`. -/
  [differentialAlgebra : DifferentialAlgebra K E]
  /-- `F ⊆ K ⊆ E`. -/
  [scalarTower : IsScalarTower F K E]
  /-- `K` is an elementary extension of `F`. -/
  isElementary : RischExpLog.IsElementary F K

attribute [instance] ElemSub.field ElemSub.differential ElemSub.algebraF ElemSub.algebraE
  ElemSub.differentialAlgebra ElemSub.scalarTower

namespace ElemSub

/-- The image of the field in `E`. -/
def range (T : ElemSub F E) : Subfield E := (algebraMap T.K E).fieldRange

/-- `F` itself. -/
def base (F E : Type) [Field F] [Field E] [Differential F] [Differential E] [Algebra F E]
    [DifferentialAlgebra F E] : ElemSub F E :=
  ⟨F, .refl⟩

theorem algebraMap_mem (T : ElemSub F E) (c : F) : algebraMap F E c ∈ T.range :=
  ⟨algebraMap F T.K c, (IsScalarTower.algebraMap_apply F T.K E c).symm⟩

/-- **One elementary step.** If `E` adds no constants to `F`, and `t` is algebraic over `T.K`,
or a logarithm or an exponential of an element of `T.K`, with `t′ ∈ T.K⟮t⟯`, then `T.K⟮t⟯` is
an elementary extension of `F` that contains `T.K` and `t`. -/
theorem step [ContainConstants F E] (T : ElemSub F E) {t : E} (hD : t′ ∈ T.K⟮t⟯)
    (ht : IsIntegral T.K t ∨ (∃ a : T.K, t′ = algebraMap T.K E (logDeriv a)) ∨
      ∃ u : T.K, t′ = algebraMap T.K E u′ * t) :
    ∃ T' : ElemSub F E, T.range ≤ T'.range ∧ t ∈ T'.range := by
  let _ : Differential T.K⟮t⟯ := differentialOfClosed _ fun x hx => deriv_mem_adjoin hD hx
  have hKM : DifferentialAlgebra T.K T.K⟮t⟯ :=
    ⟨fun a => Subtype.ext (deriv_algebraMap (A := T.K) (B := E) a)⟩
  have : DifferentialAlgebra T.K⟮t⟯ E := ⟨fun _ => rfl⟩
  have : IsScalarTower F T.K⟮t⟯ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hconst : ContainConstants T.K T.K⟮t⟯ := ⟨fun {x} hx => by
    have hx' : (x : E)′ = 0 := congrArg Subtype.val hx
    obtain ⟨c, hc⟩ := mem_range_of_deriv_eq_zero F hx'
    exact ⟨algebraMap F T.K c, Subtype.ext (by
      rw [IntermediateField.coe_algebraMap_apply, ← IsScalarTower.algebraMap_apply, hc])⟩⟩
  have hgen : T.K⟮AdjoinSimple.gen T.K t⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)
  have hstep : RischExpLog.IsElementaryStep T.K T.K⟮t⟯ := by
    refine ⟨hconst, ?_⟩
    rcases ht with ht | ⟨a, ha⟩ | ⟨u, hu⟩
    · exact Or.inl (adjoin.finiteDimensional ht)
    · exact Or.inr ⟨AdjoinSimple.gen T.K t, hgen, Or.inl ⟨a, Subtype.ext ha⟩⟩
    · exact Or.inr ⟨AdjoinSimple.gen T.K t, hgen, Or.inr ⟨u, Subtype.ext hu⟩⟩
  refine ⟨⟨T.K⟮t⟯, T.isElementary.step hstep⟩, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap T.K T.K⟮t⟯ a, rfl⟩
  · exact ⟨AdjoinSimple.gen T.K t, rfl⟩

end ElemSub

namespace Elem

variable {k : Type} [Field k] (ι₀ : k →+* F) (xF : F) {ρ : Elem k → E}

/-- Values of finitely many terms in one elementary extension, one after the other. -/
theorem exists_elemSub_fin {n : ℕ} (g : Fin n → E)
    (h : ∀ i (T : ElemSub F E), ∃ T' : ElemSub F E, T.range ≤ T'.range ∧ g i ∈ T'.range)
    (T : ElemSub F E) : ∃ T' : ElemSub F E, T.range ≤ T'.range ∧ ∀ i, g i ∈ T'.range := by
  induction n generalizing T with
  | zero => exact ⟨T, le_rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨T₁, h1, hg1⟩ := ih (fun i => g i.castSucc) (fun i => h i.castSucc) T
    obtain ⟨T₂, h2, hg2⟩ := h (Fin.last n) T₁
    refine ⟨T₂, h1.trans h2, fun i => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact h2 (hg1 j)
    · exact hg2

variable [ContainConstants F E]

/-- **Terms to fields.** The value of a term under a valid valuation lies in an elementary
extension of every elementary extension `T` inside `E`, which contains `T`. -/
theorem exists_elemSub : ∀ (G : Elem k), G.Valid ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ →
    ∀ T : ElemSub F E, ∃ T' : ElemSub F E, T.range ≤ T'.range ∧
      G.eval ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ ∈ T'.range
  | x, _, T => ⟨T, le_rfl, T.algebraMap_mem xF⟩
  | const c, _, T => ⟨T, le_rfl, T.algebraMap_mem (ι₀ c)⟩
  | add G H, hG, T => by
    obtain ⟨T₁, h1, hg⟩ := exists_elemSub G hG.1 T
    obtain ⟨T₂, h2, hh⟩ := exists_elemSub H hG.2 T₁
    exact ⟨T₂, h1.trans h2, add_mem (h2 hg) hh⟩
  | mul G H, hG, T => by
    obtain ⟨T₁, h1, hg⟩ := exists_elemSub G hG.1 T
    obtain ⟨T₂, h2, hh⟩ := exists_elemSub H hG.2 T₁
    exact ⟨T₂, h1.trans h2, mul_mem (h2 hg) hh⟩
  | neg G, hG, T => by
    obtain ⟨T₁, h1, hg⟩ := exists_elemSub G hG T
    exact ⟨T₁, h1, neg_mem hg⟩
  | inv G, hG, T => by
    obtain ⟨T₁, h1, hg⟩ := exists_elemSub G hG.1 T
    exact ⟨T₁, h1, inv_mem hg⟩
  | exp G, hG, T => by
    obtain ⟨T₁, h1, ⟨u, hu⟩⟩ := exists_elemSub G hG.1 T
    have hθ : (ρ (exp G))′ = algebraMap T₁.K E u′ * ρ (exp G) := by
      rw [hG.2.2, ← hu, deriv_algebraMap]
    obtain ⟨T₂, h2, hθ2⟩ := T₁.step (t := ρ (exp G))
      (by
        rw [hθ]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _))
      (Or.inr (Or.inr ⟨u, hθ⟩))
    exact ⟨T₂, h1.trans h2, hθ2⟩
  | log G, hG, T => by
    obtain ⟨T₁, h1, ⟨a, ha⟩⟩ := exists_elemSub G hG.1 T
    have hθ : (ρ (log G))′ = algebraMap T₁.K E (logDeriv a) := by
      rw [hG.2.2, ← ha, deriv_algebraMap, Differential.logDeriv, map_div₀]
    obtain ⟨T₂, h2, hθ2⟩ := T₁.step (t := ρ (log G))
      (by rw [hθ]; exact IntermediateField.algebraMap_mem _ _) (Or.inr (Or.inl ⟨a, hθ⟩))
    exact ⟨T₂, h1.trans h2, hθ2⟩
  | root d G, hG, T => by
    set ι := (algebraMap F E).comp ι₀
    set ξ := algebraMap F E xF
    set r := ρ (root d G)
    obtain ⟨T₁, h1, hg⟩ := exists_elemSub_fin (fun i => (G i).eval ι ξ ρ)
      (fun i => exists_elemSub (G i) (hG.1 i)) T
    choose c hc using hg
    have hP : ∑ i : Fin (d + 1), algebraMap T₁.K E (c i) * r ^ (i : ℕ) = 0 := by
      simp only [hc]; exact hG.2.1
    have hB :
        ∑ i : Fin (d + 1), ((i : ℕ) : E) * algebraMap T₁.K E (c i) * r ^ ((i : ℕ) - 1) ≠ 0 := by
      simp only [hc]; exact hG.2.2
    -- `r` is a root of `p = Σᵢ cᵢ Xⁱ`, which is not `0`
    set p : T₁.K[X] := ∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)
    have hcoeff : ∀ j : Fin (d + 1), p.coeff j = c j := by
      intro j
      simp [p, Fin.val_inj]
    have hp : p ≠ 0 := fun hp0 => hB (Finset.sum_eq_zero fun j _ => by
      rw [show c j = 0 by rw [← hcoeff j, hp0, coeff_zero], map_zero, mul_zero, zero_mul])
    have hroot : aeval r p = 0 := by
      simp only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X]
      exact hP
    have hint : IsIntegral T₁.K r := (isAlgebraic_iff_isIntegral).1 ⟨p, hp, hroot⟩
    -- `r′ = −(Σᵢ cᵢ′ rⁱ) / (Σᵢ i cᵢ rⁱ⁻¹)` lies in `T₁.K⟮r⟯`
    have h0 := deriv_sum_mul_pow (fun i => algebraMap T₁.K E (c i)) r
    rw [hP, map_zero] at h0
    have hr' : r′ = -(∑ i : Fin (d + 1), (algebraMap T₁.K E (c i))′ * r ^ (i : ℕ)) *
        (∑ i : Fin (d + 1), ((i : ℕ) : E) * algebraMap T₁.K E (c i) * r ^ ((i : ℕ) - 1))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hB]
      linear_combination -h0
    have hrm : r ∈ T₁.K⟮r⟯ := mem_adjoin_simple_self _ _
    have hD : r′ ∈ T₁.K⟮r⟯ := by
      rw [hr']
      refine mul_mem (neg_mem (sum_mem fun i _ => ?_)) (inv_mem (sum_mem fun i _ => ?_))
      · rw [deriv_algebraMap]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hrm _)
      · exact mul_mem (mul_mem (IntermediateField.natCast_mem _ _)
          (IntermediateField.algebraMap_mem _ _)) (pow_mem hrm _)
    obtain ⟨T₂, h2, hr2⟩ := T₁.step hD (Or.inl hint)
    exact ⟨T₂, h1.trans h2, hr2⟩

/-- **Terms to fields.** If `E` adds no constants to `F`, the value of a term under a valid
valuation lies in an elementary extension of `F` inside `E`. -/
theorem isElementary [DifferentialAlgebra F E] {G : Elem k}
    (hG : G.Valid ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ) :
    ∃ T : ElemSub F E, G.eval ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ ∈ T.range :=
  (exists_elemSub ι₀ xF G hG (ElemSub.base F E)).imp fun _ h => h.2

end Elem

section Logs

open SympyProofs.Calculus.RischExpLog

variable (F) in
/-- **Logarithms adjoined.** Over a differential field `F` of characteristic `0`, an elementary
extension `E` has a logarithm `y`, with `y′ = u′ / u`, of each element `u` of a list. A
logarithm that is not already a derivative is adjoined as a new transcendental. -/
theorem exists_logs [CharZero F] : ∀ us : List F,
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra F E), IsElementary F E ∧
      ∀ u ∈ us, ∃ y : E, y′ = logDeriv (algebraMap F E u)
  | [] => ⟨F, inferInstance, inferInstance, inferInstance, .refl, by simp⟩
  | u :: us => by
    obtain ⟨E, _, _, _, hE, hy⟩ := exists_logs us
    have := hE.differentialAlgebra
    by_cases hb : ∃ b : E, b′ = logDeriv (algebraMap F E u)
    · refine ⟨E, inferInstance, inferInstance, inferInstance, hE, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hb
      · exact hy v hv
    · simp only [not_exists] at hb
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
      let _ : Differential (FracPoly E) := ⟨stepDer (Differential.deriv : Derivation ℤ E E)
        (algebraMap E[X] (FracPoly E) (C (logDeriv (algebraMap F E u))))⟩
      have hstep : IsElementaryStep E (FracPoly E) := isElementaryStep_log hb rfl
      have : DifferentialAlgebra E (FracPoly E) := differentialAlgebra_of_stepDer rfl
      let _ : Algebra F (FracPoly E) :=
        ((algebraMap E (FracPoly E)).comp (algebraMap F E)).toAlgebra
      have : IsScalarTower F E (FracPoly E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hθ : (algebraMap E[X] (FracPoly E) X)′ =
          algebraMap E (FracPoly E) (logDeriv (algebraMap F E u)) := by
        rw [algebraMap_eq_C]
        exact stepDer_X _ _
      refine ⟨FracPoly E, inferInstance, inferInstance, inferInstance, hE.step hstep,
        fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · refine ⟨algebraMap E[X] (FracPoly E) X, ?_⟩
        rw [hθ, IsScalarTower.algebraMap_apply F E (FracPoly E)]
        simp only [logDeriv_algebraMap]
      · obtain ⟨y, hy⟩ := hy v hv
        refine ⟨algebraMap E (FracPoly E) y, ?_⟩
        rw [deriv_algebraMap, hy, IsScalarTower.algebraMap_apply F E (FracPoly E) v]
        simp only [logDeriv_algebraMap]

end Logs

variable {k : Type} [Field k]

/-- **An elementary integral as a term**: in a differential field `E` over `F` that adds no
constants, a term `G` and a valuation `ρ` valid for it, with the constants `ι₀` and `x` from
`F`, under which the symbolic derivative of `G` has the value `f`. -/
def HasElementaryTermIntegral (ι₀ : k →+* F) (xF f : F) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra F E)
    (_ : DifferentialAlgebra F E) (_ : ContainConstants F E) (G : Elem k) (ρ : Elem k → E),
    G.Valid ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ ∧
      G.deriv.eval ((algebraMap F E).comp ι₀) (algebraMap F E xF) ρ = algebraMap F E f

/-- **Terms to fields.** When the constants `ι₀` have derivative `0` and `x′ = 1`, an
elementary integral as a term is an elementary integral in the core's sense. -/
theorem HasElementaryTermIntegral.hasElementaryIntegral {ι₀ : k →+* F} {xF f : F}
    (hι : ∀ c, (ι₀ c)′ = 0) (hx : xF′ = 1) (h : HasElementaryTermIntegral ι₀ xF f) :
    RischExpLog.HasElementaryIntegral (Differential.deriv : Derivation ℤ F F) f := by
  obtain ⟨E, _, _, _, _, _, G, ρ, hG, hf⟩ := h
  have hι' : ∀ c, ((algebraMap F E).comp ι₀ c)′ = 0 := fun c => by
    rw [RingHom.comp_apply, deriv_algebraMap, hι, map_zero]
  have hξ : (algebraMap F E xF)′ = 1 := by rw [deriv_algebraMap, hx, map_one]
  have hd := (Elem.valid_deriv hι' hξ G hG).2
  obtain ⟨T, y, hy⟩ := Elem.isElementary ι₀ xF hG
  refine ⟨T.K, inferInstance, inferInstance, inferInstance, T.isElementary, y, ?_⟩
  apply (algebraMap T.K E).injective
  rw [← deriv_algebraMap, ← IsScalarTower.algebraMap_apply, hy, ← hd, hf]

end SympyProofs.Calculus.RischExpLogDecide
