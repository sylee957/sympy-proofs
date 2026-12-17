module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Terms
public import SympyProofs.Calculus.RischExpLogDecide.Elem.Elementary

/-! Soundness with terms: after `elementary`, the answer is a term whose symbolic derivative has
the value of the integrand.

* **The terms.** The integrand of the last attempt is a term (`Final.term`), with its atoms as
  constants of `k`, and so are the variables of the model of its tower, the generators and `x`
  (`Final.varTerm`). The answer `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` is a term in them
  (`Final.answer`), with each element of the model a quotient of polynomials and the roots `β`
  as constants of `k`.
* **The valuation.** An exponential or a logarithm whose argument has the value of the argument
  of a generator has the value of that generator, and the other logarithms of the answer have
  logarithms adjoined (`exists_logs`). The generators of one kind have distinct arguments, by the
  admissibility of the tower, so the valuation is a function of the term.
* **`decide_sound`.** In that differential field over the model, which adds no constants, both
  terms are valid, the integrand's term has the value `[e]` of the integrand in the model, and
  the symbolic derivative of the answer has the same value. So the integrand has an elementary
  integral as a term (`decide_sound_integral`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Differential

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

namespace Final

variable (c : Final pα) (k : Type) [Field k] [Algebra (K c.A.length) k]

/-- The model of the last tower over `k`. -/
abbrev model : Type := Model k (c.b.n + 1)

/-- The integrand of the last attempt as a term, with its atoms as constants of `k`. -/
noncomputable def term : Elem k := c.e.toElemAt (Built.atomOf k c.A)

/-- The variables of the model of the last tower as terms: the generators, newest first, and
`x`. -/
noncomputable def varTerm (i : Fin (c.b.n + 1)) : Elem k :=
  ((c.b.gens ++ [Expr.x]).getD i (.rat 0)).toElemAt (Built.atomOf k c.A)

/-- **The answer as a term**: `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` in the variables of the model,
with the roots `β` as constants of `k`. -/
noncomputable def answer (G : Elementary (c.A.length + (c.b.n + 1))) : Elem k :=
  answerTerm (c.varTerm k) (G.toModel k)

end Final

/-- **Soundness.** After `elementary`, over every algebraically closed `k` that contains the
constants, there are a differential field `E` over the model of the last tower that adds no
constants and a valuation in it, valid for the integrand's term and for the answer, under which
the integrand's term has the value `[e]` of the integrand in the model and the symbolic
derivative of the answer has the same value. -/
theorem decide_sound {e : Expr} {x₀ : ℚ} {c : Final pα}
    {G : Elementary (c.A.length + (c.b.n + 1))} (h : decide e x₀ = .elementary pα c G)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : Algebra (c.model k) E)
      (_ : DifferentialAlgebra (c.model k) E) (_ : ContainConstants (c.model k) E)
      (ρ : Elem k → E),
      let ι := (algebraMap (c.model k) E).comp (algebraMap k (c.model k))
      let ξ := algebraMap (c.model k) E (c.b.xVal k)
      (c.term k).Valid ι ξ ρ ∧ (c.term k).eval ι ξ ρ = algebraMap (c.model k) E (K.val k c.f) ∧
      (c.answer k G).Valid ι ξ ρ ∧ (c.answer k G).deriv.eval ι ξ ρ = (c.term k).eval ι ξ ρ
    := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  obtain ⟨-, hpass, hbuild⟩ := decide_built (.inl ⟨G, h⟩)
  have hA : AtomsConst c.A := pass_atomsConst hpass
  obtain ⟨hb, hf, -⟩ := build_steps hbuild
  have hk : ConstantsAre k (c.b.tower.derivation k) := build_admissible k hbuild
  have hint := decide_sound_tower h k
  have : CharZero (Model k (c.b.n + 1)) :=
    charZero_of_injective_ringHom (K.val_injective (nc := c.A.length) (n := c.b.n + 1) k)
  obtain ⟨E, _, _, _, hE, hlogs⟩ := exists_logs (Model k (c.b.n + 1))
    ((G.toModel k).logs.flatMap fun RS => RS.1.roots.toList.map fun β => RS.2.eval β)
  have := hE.differentialAlgebra
  have := hE.containConstants
  have hφ : ∀ y, (algebraMap (Model k (c.b.n + 1)) E y)′ =
      algebraMap (Model k (c.b.n + 1)) E (c.b.tower.derivation k y) := fun y =>
    deriv_algebraMap y
  classical
  let lg : E → E := fun y => if h : ∃ ℓ : E, ℓ′ = logDeriv y then h.choose else 0
  have hγ := hb.genVals_spec hA hk _ hφ
  have hvar : ∀ i, (c.varTerm k i).Valid ((algebraMap _ E).comp (algebraMap k _))
        (algebraMap _ E (c.b.xVal k)) (c.b.valuation k (algebraMap _ E) lg) ∧
      c.b.valuation k (algebraMap _ E) lg (c.varTerm k i) =
        algebraMap _ E (algebraMap (MvPolynomial (Fin (c.b.n + 1)) k) _ (MvPolynomial.X i)) :=
    fun i => by
      obtain ⟨h1, h2⟩ := hb.toElemAt_spec hA hk _ hφ lg _ (hb.evalIn_var hA i)
      refine ⟨h1, h2.trans ?_⟩
      rw [K.val_gen_lt (nc := c.A.length) k i i.isLt]
  have hD0 : ∀ a, c.b.tower.derivation k (algebraMap k (Model k (c.b.n + 1)) a) = 0 :=
    c.b.derivation_algebraMap
  have hξ : (algebraMap (Model k (c.b.n + 1)) E (c.b.xVal k))′ = 1 := by
    rw [hφ, hb.derivation_xVal, map_one]
  have hlg : ∀ R S, (R, S) ∈ (G.toModel k).logs → ∀ β ∈ R.roots,
      (lg (algebraMap _ E (S.eval β)))′ =
        (algebraMap _ E (S.eval β))′ / algebraMap (Model k (c.b.n + 1)) E (S.eval β) := by
    intro R S hRS β hβ
    have hex := hlogs (S.eval β) (List.mem_flatMap.2
      ⟨(R, S), hRS, List.mem_map.2 ⟨β, Multiset.mem_toList.2 hβ, rfl⟩⟩)
    change (if h : ∃ ℓ : E, ℓ′ = logDeriv (algebraMap _ E (S.eval β)) then h.choose else 0)′ = _
    rw [dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨hterm, hterme⟩ := hb.toElemAt_spec hA hk _ hφ lg c.e hf
  obtain ⟨hans, hanse⟩ :=
    answerTerm_spec hγ (c.b.tower.derivation k) hk hD0 _ hφ hξ hvar hint hlg
  have hval : (c.term k).eval ((algebraMap _ E).comp (algebraMap k _))
      (algebraMap _ E (c.b.xVal k)) (c.b.valuation k (algebraMap _ E) lg) =
        algebraMap _ E (K.val k c.f) :=
    (Elem.eval_valOf _).trans hterme
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c.b.valuation k (algebraMap _ E) lg, hterm, hval, hans, hanse.trans hval.symm⟩

/-- **The integrand has an elementary integral as a term**, after `elementary`, over every
algebraically closed `k` that contains the constants: the answer. -/
theorem decide_sound_integral {e : Expr} {x₀ : ℚ} {c : Final pα}
    {G : Elementary (c.A.length + (c.b.n + 1))} (h : decide e x₀ = .elementary pα c G)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  obtain ⟨E, _, _, _, _, _, ρ, -, hval, hans, hd⟩ := decide_sound h k
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c.answer k G, ρ, hans, hd.trans hval⟩

end SympyProofs.Calculus.RischExpLogDecide
