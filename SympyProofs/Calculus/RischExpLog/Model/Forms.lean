module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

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

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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

end SympyProofs.Calculus.RischExpLog
