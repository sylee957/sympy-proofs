module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Complete
public import SympyProofs.Calculus.RischExpLogDecide.Driver.Values
public import SympyProofs.Calculus.RischExpLogDecide.Germs.Denotes
public import SympyProofs.Calculus.RischExpLogDecide.Germs.Tower
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Schanuel

/-! Completeness for functions.

**`decide_complete_functions`.** With Schanuel's conjecture, after `nonelementary`, no term that
`ρ` denotes on an open nonempty `J ⊆ I₀` has an antiderivative of `e` as its value there. The
atoms are algebraically independent at their values (`atoms_independent`). Take `y ∈ J`. The
atoms embed `K` in `ℂ` (`K.evalAt`), so the model of the last tower over `ℂ` maps into `𝓜 y`
(`Built.Steps.exists_germMap`), which is then a differential field over the model with no new
constants. The germs of `ρ` are valid for the term (`Denotes.valid`), and its symbolic derivative
has the germ of `e`, the image of `[e]` (`interp_val`). That is an elementary integral of `[e]`
as a term, which `decide_complete` excludes. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology Differential

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- **Completeness for functions.** With Schanuel's conjecture, after `nonelementary`, no term
that `ρ` denotes, pointwise and with any branches, on an open nonempty `J ⊆ I₀` has an
antiderivative of `e` there as its value. -/
theorem decide_complete_functions (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ}
    {c : Final pα} (h : decide e x₀ = .nonelementary pα c) {J : Set ℝ} (hJ : J ⊆ c.interval e)
    (hJo : IsOpen J) (hJne : J.Nonempty) (G : Elem ℂ) (ρ : Elem ℂ → ℝ → ℂ)
    (hD : G.Denotes J ρ) : ¬ ∀ t ∈ J, HasDerivAt (G.fval ρ) (e.val t) t := by
  intro hG
  obtain ⟨y, hy⟩ := hJne
  have hJy : ∀ᶠ s in 𝓝[≠] y, s ∈ J := nhdsWithin_le_nhds (hJo.mem_nhds hy)
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS (.inr h)
  have hind := atoms_independent hS hreg hpass
  have hA : AtomsOK pα c.A := pass_atoms hreg hpass
  obtain ⟨hb, -, hgens⟩ := build_steps hbuild
  let _ : Algebra (K c.A.length) ℂ := (K.evalAt hind).toAlgebra
  have hatom : ∀ (j : ℕ) (hj : j < c.A.length) (s : ℝ),
      c.A[j].val s = algebraMap (K c.A.length) ℂ (K.gen ⟨j, hj⟩) := by
    intro j hj s
    rw [RingHom.algebraMap_toAlgebra, K.evalAt_gen]
    exact Expr.val_eq_of_hasX _ (hA.const _ (List.getElem_mem hj)).1 s 0
  have hgreg : ∀ s ∈ J, ∀ g ∈ c.b.gens, g.Regular s := fun s hs g hg =>
    (hgens g hg).2 s (decide_val hS (.inr h) s (hJ hs)).1
  obtain ⟨φ, hφ⟩ := hb.exists_germMap hA.alpha hatom hJo hy (build_admissible_check hbuild) hgreg
  let _ : Differential (c.model ℂ) := ⟨c.b.tower.derivation ℂ⟩
  let _ : Algebra (c.model ℂ) (Mero y) := φ.toAlgebra
  have : DifferentialAlgebra (c.model ℂ) (Mero y) := ⟨fun z => (hφ.deriv z).symm⟩
  have : ContainConstants (c.model ℂ) (Mero y) := ⟨fun {z} hz => by
    obtain ⟨a, rfl⟩ := Mero.exists_const_of_deriv_eq_zero hz
    exact ⟨algebraMap ℂ _ a, hφ.const a⟩⟩
  have hι : (algebraMap (c.model ℂ) (Mero y)).comp (algebraMap ℂ (c.model ℂ)) = Mero.const y :=
    RingHom.ext hφ.const
  have hval : ∀ {z : K (c.A.length + (c.b.n + 1))} {f : ℝ → ℂ},
      (∀ s ∈ J, HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.A) s) z (f s)) →
      Mero.val y (algebraMap (c.model ℂ) (Mero y) (K.val ℂ z)) = f := fun hz =>
    hb.germMap_val hatom hφ (hJy.mono hz)
  have hξ : algebraMap (c.model ℂ) (Mero y) (c.b.xVal ℂ) = Mero.x y := by
    apply Mero.val_injective
    refine (hval (f := fun s => (s : ℂ)) fun s _ =>
      (hasValue_gen (pointOf_alpha hb.length (hA.alpha s)) _).congr ?_).trans rfl
    simp only [pointOf, Fin.val_ofNat, ← hb.length]
    rw [Nat.mod_eq_of_lt (by omega), getD_vars_x]
    rfl
  apply decide_complete h ℂ
  refine ⟨Mero y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, G,
    Elem.germs y ρ, ?_, ?_⟩
  · rw [hι, hξ]
    exact Elem.Denotes.valid hJo hy G hD
  · rw [hι, hξ]
    apply Mero.val_injective
    rw [(Elem.Denotes.valid_deriv hJo hy G hD).2,
      hval fun s hs => interp_val hS (.inr h) s (hJ hs), Germ.coe_eq]
    filter_upwards [hJy] with s hs
    exact (hG s hs).deriv

end SympyProofs.Calculus.RischExpLogDecide
