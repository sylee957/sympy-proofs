module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Independence from Schanuel's conjecture.

* `SchanuelConjecture` is the statement of OpenAI's `schanuel`, with Mathlib's transcendence
  degree.
* `algField S` is the field of the complex numbers that are algebraic over `ℚ(S)`.
* `algebraicIndependent_of_schanuel`: `n` complex numbers `γ` are algebraically independent over
  `ℚ` when there are `n` linearly independent numbers `z` with every `z` and `e^z` algebraic over
  `ℚ(γ)`. Schanuel gives `ℚ(z, e^z)` transcendence degree at least `n`, and the numbers algebraic
  over `ℚ(γ)` then have `γ` as a transcendence basis. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open IntermediateField

/-- **Schanuel's conjecture.** For complex numbers `z₁, …, zₙ` linearly independent over `ℚ`,
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`. This is the
statement of OpenAI's `OAI.NumberTheory.Transcendence.schanuel`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- The complex numbers that are algebraic over `ℚ(S)`. -/
noncomputable def algField (S : Set ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (adjoin ℚ S) ℂ).restrictScalars ℚ

theorem mem_algField {S : Set ℂ} {x : ℂ} : x ∈ algField S ↔ IsAlgebraic (adjoin ℚ S) x := by
  rw [algField, mem_restrictScalars, mem_algebraicClosure_iff]

theorem adjoin_le_algField (S : Set ℂ) : adjoin ℚ S ≤ algField S := fun x hx =>
  mem_algField.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin ℚ S))

theorem subset_algField (S : Set ℂ) : S ⊆ algField S := fun _ hx =>
  adjoin_le_algField S (subset_adjoin ℚ S hx)

theorem isAlgebraic_mem_algField {S : Set ℂ} {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ algField S :=
  mem_algField.2 (hx.tower_top _)

/-- A number algebraic over a field in `algField S` is in it. -/
theorem mem_algField_of_isAlgebraic {S : Set ℂ} {L : IntermediateField ℚ ℂ} (hL : L ≤ algField S)
    {x : ℂ} (hx : IsAlgebraic L x) : x ∈ algField S := by
  have h : IsAlgebraic (algField S) x :=
    hx.ringHom_of_comp_eq (inclusion hL).toRingHom (RingHom.id ℂ) (inclusion hL).injective rfl
  have h2 : IsAlgebraic (algebraicClosure (adjoin ℚ S) ℂ) x := h
  exact mem_algField.2 (h2.restrictScalars (adjoin ℚ S))

theorem algField_mono {S T : Set ℂ} (h : S ⊆ T) : algField S ≤ algField T := fun _ hx =>
  mem_algField_of_isAlgebraic ((adjoin.mono ℚ _ _ h).trans (adjoin_le_algField T))
    (mem_algField.1 hx)

/-- **Independence by Schanuel's conjecture.** Numbers `γ` are algebraically independent over `ℚ`
when as many linearly independent numbers `z` have every `z` and `e^z` algebraic over `ℚ(γ)`. -/
theorem algebraicIndependent_of_schanuel (hS : SchanuelConjecture) {n : ℕ} (γ z : Fin n → ℂ)
    (hli : LinearIndependent ℚ z) (hz : ∀ i, z i ∈ algField (Set.range γ))
    (hw : ∀ i, Complex.exp (z i) ∈ algField (Set.range γ)) : AlgebraicIndependent ℚ γ := by
  set A := algField (Set.range γ)
  let y : Fin n → A := fun i => ⟨γ i, subset_algField _ ⟨i, rfl⟩⟩
  have hle : adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ A := by
    rw [adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hz i
    · exact hw i
  have hmap : (Algebra.adjoin ℚ (Set.range y)).map A.val = Algebra.adjoin ℚ (Set.range γ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) A := ⟨fun a => by
    have ha := isAlgebraic_adjoin_iff.1 (mem_algField.1 a.2)
    rw [← hmap] at ha
    let e := (Algebra.adjoin ℚ (Set.range y)).equivMapOfInjective A.val Subtype.val_injective
    exact IsAlgebraic.of_ringHom_of_comp_eq e.toRingHom A.val.toRingHom ha e.surjective
      Subtype.val_injective (RingHom.ext fun _ => rfl)⟩
  have hc : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ A := by
    rw [Cardinal.mk_fin]
    exact (hS n z hli).trans (trdeg_le_of_injective (inclusion hle) (inclusion hle).injective)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y hc).1.map'
    (f := A.val) Subtype.val_injective

end SympyProofs.Calculus.RischExpLogDecide
