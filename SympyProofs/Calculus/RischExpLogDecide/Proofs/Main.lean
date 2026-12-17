module

public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Attempts
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Answers
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Terms
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Elementary
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Denotes
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.GermMap
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Independence

/-! The main theorems about `decide`.

**Values.** `I₀` (`Final.interval`) is the connected component of `x₀` among the points where the
integrand of the attempts, the input with `I` and `π` paired, and the right sides of the rules are
regular. It is open, and with Schanuel's conjecture it contains `x₀`, as the driver decides the
right sides regular there, with the oracle `realNear`, which is right (`realNear_ok`). The rules
hold on `I₀`, so the integrand of the last attempt is regular on `I₀` and has the values of the
input (`decide_val`), and so does the integrand in the last tower (`interp_val`).

**`decide_sound_val`.** On an open preconnected `J ⊆ I₀` where the answer is regular at the points
of the variables of the last tower, the generators are regular, so the derivation of the tower is
the derivative of values, and the check of the answer gives the integrand: the value of the answer
has the value of the input as its derivative on `J`.

**`decide_sound`.** After `elementary`, the answer is a term whose symbolic derivative has the
value of the integrand `[e]` in the model of the last tower.

* The integrand of the last attempt is a term (`Final.term`), with its atoms as constants of `k`,
  and so are the generators and `x` (`Final.varTerm`). The answer
  `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` is a term in them (`Final.answer`), with the roots `β` as
  constants of `k`.
* An exponential or a logarithm whose argument has the value of the argument of a generator has the
  value of that generator, and the other logarithms of the answer have logarithms adjoined
  (`exists_logs`). The generators of one kind have distinct arguments, as the tower is admissible,
  so the valuation is a function of the term. Under it both terms are valid, and the check in the
  tower gives the equation.

**`decide_complete`.** After `nonelementary`, `[e]` has no elementary integral as a term, over every
algebraically closed `k` that contains the constants: a term integral would be an integral in the
core's sense (`HasElementaryTermIntegral.hasElementaryIntegral`), which the core's completeness in
the tower excludes (`decide_complete_tower`). `decide_iff` puts this together with soundness.

**`decide_complete_functions`.** With Schanuel's conjecture, after `nonelementary`, no term that
`ρ` denotes on an open nonempty `J ⊆ I₀` has an antiderivative of `e` as its value there. The
atoms are algebraically independent at their values (`pass_indepAt`). Take `y ∈ J`. The
atoms embed `K` in `ℂ` (`K.evalAt`), so the model of the last tower over `ℂ` maps into `𝓜 y`
(`Built.Steps.exists_germMap`), which is then a differential field over the model with no new
constants. The germs of `ρ` are valid for the term (`Denotes.valid`), and its symbolic derivative
has the germ of `e`, the image of `[e]` (`interp_val`). That is an elementary integral of `[e]`
as a term, which `decide_complete` excludes. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

/-- With Schanuel's conjecture, the attempts at the precisions `ps` end in a last attempt that
keeps the values of `e`. -/
theorem attemptsFrom_keeps (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} :
    ∀ {reason : String} {ps : List ℕ} {c : Final},
    (attemptsFrom e x₀ reason ps).2 = .final c → c.Keeps e
  | _, [], _, h => by simp [attemptsFrom] at h
  | _, p :: ps, c, h => by
    unfold attemptsFrom at h
    split at h
    · simp at h
    · simp at h
    · exact attemptsFrom_keeps hS h
    · rename_i r hc
      split at h
      · exact attemptsFrom_keeps hS h
      · rename_i ls' r' _ hr
        have h2 : r' = .final c := h
        subst h2
        have hreal := realNear_ok hS x₀ p realDepth
        have he := (Expr.certify_spec hS (BoxConsts.make_valid p) hreal e hc).1
        obtain ⟨hx, -⟩ := attemptsAt_final hS hreal he hr
        obtain ⟨rs', hcr, hx₀, hkeep⟩ := attemptsAt_keeps hS hreal he hr
        rw [List.nil_append] at hcr
        unfold Final.Keeps Final.Regular
        rw [hx, hcr]
        exact ⟨⟨he, hx₀⟩, hkeep⟩

/-- With Schanuel's conjecture, after `elementary` or `nonelementary`, the last attempt keeps the
values of the integrand of the attempts, the input with `I` and `π` paired. -/
theorem decide_keeps (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
    c.Keeps e.pairIPi := by
  have ha : (attempts e x₀).2 = .final c := by
    rcases h with ⟨G, h⟩ | h
    · exact (decide_elementary h).1
    · exact (decide_nonelementary h).1
  exact attemptsFrom_keeps hS ha

/-- With Schanuel's conjecture, `x₀` is in `I₀`. -/
theorem decide_mem_interval (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
    (c.x₀ : ℝ) ∈ c.interval e :=
  Final.mem_interval (decide_keeps hS h).1

/-- **The integrand on `I₀`.** With Schanuel's conjecture, after `elementary` or
`nonelementary`, the integrand of the last attempt is regular on `I₀` and has the values of `e`
there. -/
theorem decide_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
    ∀ y ∈ c.interval e, c.e.Regular y ∧ c.e.val y = e.val y := by
  have hk := decide_keeps hS h
  intro y hy
  have := hk.2 (c.interval e) (c.isOpen_interval e) (c.isPreconnected_interval e)
    (Final.mem_interval hk.1) (fun s hs => Final.regular_of_mem_interval hs) y hy
  exact ⟨this.1, by rw [this.2, Expr.val_pairIPi]⟩

/-- **The values** (`interp_val`). With Schanuel's conjecture, after `elementary` or
`nonelementary`, the integrand in the last tower has the value of `e` at every `y ∈ I₀`, with the
variables of the tower at their values at `y`: the generators, `x` and the atoms. -/
theorem interp_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c) :
    ∀ y ∈ c.interval e, HasValue (pointOf c.vars y) c.f (e.val y) := by
  intro y hy
  obtain ⟨hr, hv⟩ := decide_val hS h y hy
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS h
  have hC : c.C.Valid := pass_valid hreg hpass
  obtain ⟨hb, hev, -⟩ := build_steps hbuild
  rw [← hv]
  exact evalIn_hasValue hC hb.length c.e hev hr

/-- **Soundness for values.** With Schanuel's conjecture, after `elementary` with the answer
`G`, take an open preconnected `J ⊆ I₀` where `G` is regular at the points of the variables of
the last tower. On `J`, the value of `G` has the value of the input `e` as its derivative. In the
value of `G`, `log` is the principal logarithm, and each `Σ_{Rⱼ(α) = 0}` is over the roots in
`ℂ` of `Rⱼ` at the point, which are the same on `J`. -/
theorem decide_sound_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final}
    {G : Elementary c.C.Γ (c.b.n + 1)} (h : decide e x₀ = .elementary c G)
    {J : Set ℝ} (hJ : J ⊆ c.interval e) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hG : ∀ s ∈ J, AnswerRegularAt (fun s => pointOf c.vars s) G s) :
    ∀ t ∈ J, HasDerivAt (fun s => answerValue (pointOf c.vars s) G) (e.val t) t := by
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS (.inl ⟨G, h⟩)
  have hC : c.C.Valid := pass_valid hreg hpass
  obtain ⟨hb, -, hgens⟩ := build_steps hbuild
  have hgreg : ∀ s ∈ J, ∀ g ∈ c.b.gens, g.Regular s := fun s hs g hg =>
    (hgens g hg).2 s (decide_val hS (.inl ⟨G, h⟩) s (hJ hs)).1
  intro t ht
  obtain ⟨-, hd⟩ := answerValue_hasDerivAt c.b.tower.der hJo hJc
    (fun s hs _ _ hx => hb.hasDerivAt_valueAt hC (hgreg s hs) hx) hG
    (Tower.integrate_check _ (decide_elementary h).2) ht
  have hv : HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.C.names) t) c.f (e.val t) :=
    interp_val hS (.inl ⟨G, h⟩) t (hJ ht)
  rwa [hv.valueAt_eq] at hd

open SympyProofs.Calculus.RischExpLog Differential

namespace Final

variable (c : Final) (k : Type) [Field k] [Algebra (K c.C.Γ 0) k]

/-- The model of the last tower over `k`. -/
abbrev model : Type := Model k (c.b.n + 1)

/-- The integrand of the last attempt as a term, with its atoms as constants of `k`. -/
noncomputable def term : Elem k := c.e.toElemAt (Built.atomOf k c.C)

/-- The variables of the model of the last tower as terms: the generators, newest first, and
`x`. -/
noncomputable def varTerm (i : Fin (c.b.n + 1)) : Elem k :=
  ((c.b.gens ++ [Expr.x]).getD i (.rat 0)).toElemAt (Built.atomOf k c.C)

/-- **The answer as a term**: `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` in the variables of the model,
with the roots `β` as constants of `k`. -/
noncomputable def answer (G : Elementary c.C.Γ (c.b.n + 1)) : Elem k :=
  answerTerm (c.varTerm k) (G.toModel k)

end Final

/-- **Soundness.** After `elementary`, over every algebraically closed `k` that contains the
constants, there are a differential field `E` over the model of the last tower that adds no
constants and a valuation in it, valid for the integrand's term and for the answer, under which
the integrand's term has the value `[e]` of the integrand in the model and the symbolic
derivative of the answer has the same value. -/
theorem decide_sound {e : Expr} {x₀ : ℚ} {c : Final}
    {G : Elementary c.C.Γ (c.b.n + 1)} (h : decide e x₀ = .elementary c G)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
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
  have hC : c.C.IsConst := pass_isConst hpass
  obtain ⟨hb, hf, -⟩ := build_steps hbuild
  have hk : ConstantsAre k (c.b.tower.derivation k) := build_admissible k hbuild
  have hint := decide_sound_tower h k
  have : CharZero (Model k (c.b.n + 1)) :=
    charZero_of_injective_ringHom (K.val_injective (Γ := c.C.Γ) (n := c.b.n + 1) k)
  obtain ⟨E, _, _, _, hE, hlogs⟩ := exists_logs (Model k (c.b.n + 1))
    ((G.toModel k).logs.flatMap fun RS => RS.1.roots.toList.map fun β => RS.2.eval β)
  have := hE.differentialAlgebra
  have := hE.containConstants
  have hφ : ∀ y, (algebraMap (Model k (c.b.n + 1)) E y)′ =
      algebraMap (Model k (c.b.n + 1)) E (c.b.tower.derivation k y) := fun y =>
    deriv_algebraMap y
  classical
  let lg : E → E := fun y => if h : ∃ ℓ : E, ℓ′ = logDeriv y then h.choose else 0
  have hγ := hb.genVals_spec hC hk _ hφ
  have hvar : ∀ i, (c.varTerm k i).Valid ((algebraMap _ E).comp (algebraMap k _))
        (algebraMap _ E (c.b.xVal k)) (c.b.valuation k (algebraMap _ E) lg) ∧
      c.b.valuation k (algebraMap _ E) lg (c.varTerm k i) =
        algebraMap _ E (algebraMap (MvPolynomial (Fin (c.b.n + 1)) k) _ (MvPolynomial.X i)) :=
    fun i => by
      obtain ⟨h1, h2⟩ := hb.toElemAt_spec hC hk _ hφ lg (hb.evalIn_var i)
      refine ⟨h1, h2.trans ?_⟩
      rw [K.val_gen_lt (Γ := c.C.Γ) k i i.isLt]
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
  obtain ⟨hterm, hterme⟩ := hb.toElemAt_spec hC hk _ hφ lg hf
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
theorem decide_sound_integral {e : Expr} {x₀ : ℚ} {c : Final}
    {G : Elementary c.C.Γ (c.b.n + 1)} (h : decide e x₀ = .elementary c G)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  obtain ⟨E, _, _, _, _, _, ρ, -, hval, hans, hd⟩ := decide_sound h k
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c.answer k G, ρ, hans, hd.trans hval⟩

open SympyProofs.Calculus.RischExpLog Differential

/-- **Completeness.** After `nonelementary`, over every algebraically closed `k` that contains
the constants, the integrand `[e]` in the model of the last tower has no elementary integral as a
term: no term has a symbolic derivative with the value `[e]` in a differential field over the
model that adds no constants. -/
theorem decide_complete {e : Expr} {x₀ : ℚ} {c : Final}
    (h : decide e x₀ = .nonelementary c)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    ¬ HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  intro hT
  obtain ⟨hb, -, -⟩ := build_steps (decide_built (.inr h)).2.2
  exact decide_complete_tower h k
    (hT.hasElementaryIntegral c.b.derivation_algebraMap hb.derivation_xVal)

/-- **The decision.** When `decide` answers `elementary` or `nonelementary`, over every
algebraically closed `k` that contains the constants, it answers `elementary` exactly when the
integrand `[e]` in the model of the last tower has an elementary integral as a term. -/
theorem decide_iff {e : Expr} {x₀ : ℚ} {c : Final}
    (h : (∃ G, decide e x₀ = .elementary c G) ∨ decide e x₀ = .nonelementary c)
    (k : Type) [Field k] [Algebra (K c.C.Γ 0) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    (∃ G, decide e x₀ = .elementary c G) ↔
      HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  refine ⟨fun ⟨G, hG⟩ => decide_sound_integral hG k, fun hT => ?_⟩
  rcases h with hG | hn
  · exact hG
  · exact absurd hT (decide_complete hn k)

open SympyProofs.Calculus.RischExpLog Filter Topology Differential

/-- **Completeness for functions.** With Schanuel's conjecture, after `nonelementary`, no term
that `ρ` denotes, pointwise and with any branches, on an open nonempty `J ⊆ I₀` has an
antiderivative of `e` there as its value. -/
theorem decide_complete_functions (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ}
    {c : Final} (h : decide e x₀ = .nonelementary c) {J : Set ℝ} (hJ : J ⊆ c.interval e)
    (hJo : IsOpen J) (hJne : J.Nonempty) (G : Elem ℂ) (ρ : Elem ℂ → ℝ → ℂ)
    (hD : G.Denotes J ρ) : ¬ ∀ t ∈ J, HasDerivAt (G.fval ρ) (e.val t) t := by
  intro hG
  obtain ⟨y, hy⟩ := hJne
  have hJy : ∀ᶠ s in 𝓝[≠] y, s ∈ J := nhdsWithin_le_nhds (hJo.mem_nhds hy)
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS (.inr h)
  have hind := pass_indepAt hS hreg hpass
  have hC : c.C.Valid := pass_valid hreg hpass
  obtain ⟨hb, -, hgens⟩ := build_steps hbuild
  let _ : Algebra (K c.C.Γ 0) ℂ := (K.evalAt hind).toAlgebra
  have hconst : ∀ (i : Fin (c.C.Γ.vars 0)) (s : ℝ),
      c.C.point s i = algebraMap (K c.C.Γ 0) ℂ (K.gen i) := fun i s => by
    rw [RingHom.algebraMap_toAlgebra, K.evalAt_gen, hC.point_eq s 0]
  have hgreg : ∀ s ∈ J, ∀ g ∈ c.b.gens, g.Regular s := fun s hs g hg =>
    (hgens g hg).2 s (decide_val hS (.inr h) s (hJ hs)).1
  obtain ⟨φ, hφ⟩ := hb.exists_germMap hC hconst hJo hy (build_admissible_check hbuild) hgreg
  let _ : Differential (c.model ℂ) := ⟨c.b.tower.derivation ℂ⟩
  let _ : Algebra (c.model ℂ) (Mero y) := φ.toAlgebra
  have : DifferentialAlgebra (c.model ℂ) (Mero y) := ⟨fun z => (hφ.deriv z).symm⟩
  have : ContainConstants (c.model ℂ) (Mero y) := ⟨fun {z} hz => by
    obtain ⟨a, rfl⟩ := Mero.exists_const_of_deriv_eq_zero hz
    exact ⟨algebraMap ℂ _ a, hφ.const a⟩⟩
  have hι : (algebraMap (c.model ℂ) (Mero y)).comp (algebraMap ℂ (c.model ℂ)) = Mero.const y :=
    RingHom.ext hφ.const
  have hval : ∀ {z : K c.C.Γ (c.b.n + 1)} {f : ℝ → ℂ},
      (∀ s ∈ J, HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.C.names) s) z (f s)) →
      Mero.val y (algebraMap (c.model ℂ) (Mero y) (K.val ℂ z)) = f := fun hz =>
    hb.germMap_val hconst hφ (hJy.mono hz)
  have hξ : algebraMap (c.model ℂ) (Mero y) (c.b.xVal ℂ) = Mero.x y := by
    apply Mero.val_injective
    refine (hval (f := fun s => (s : ℂ)) fun s _ =>
      (hasValue_gen (pointOf_alpha hC hb.length s) _).congr ?_).trans rfl
    simp only [pointOf, Fin.val_ofNat, ← hb.length]
    rw [Nat.mod_eq_of_lt (by unfold Consts.vars; omega), getD_vars_x]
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
