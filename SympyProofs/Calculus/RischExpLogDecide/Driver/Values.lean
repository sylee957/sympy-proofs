module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Real
public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Answers

/-! The values of the last attempt of `decide`. `I₀` (`Final.interval`) is the connected
component of `x₀` among the points where the integrand of the attempts, the input with `I` and
`π` paired, and the right sides of the rules are regular. It is open, and with Schanuel's
conjecture it contains `x₀`, as the driver decides the right sides regular there, with the
oracle `realNear`, which is right (`realNear_ok`). The rules hold on `I₀`, so the integrand of
the last attempt is regular on `I₀` and has the values of the input (`decide_val`), and so does
the integrand in the last tower (`interp_val`).

**Soundness for values** (`decide_sound_val`). On an open preconnected `J ⊆ I₀` where the answer
is regular at the points of the variables of the last tower, the generators are regular, so the
derivation of the tower is the derivative of values, and the check of the answer gives the
integrand: the value of the answer has the value of the input as its derivative on `J`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- With Schanuel's conjecture, the attempts at the precisions `ps` end in a last attempt that
keeps the values of `e`. -/
theorem attemptsFrom_keeps (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} :
    ∀ {reason : String} {ps : List ℕ} {c : Final pα},
    (attemptsFrom e x₀ reason ps).2 = .final pα c → c.Keeps e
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
        have h2 : r' = .final pα c := h
        subst h2
        have hreal := realNear_ok hS x₀ p realDepth
        have he := (Expr.certify_spec hS (Consts.make_valid p) hreal e hc).1
        obtain ⟨hx, -⟩ := attemptsAt_final hS hreal he hr
        obtain ⟨rs', hcr, hx₀, hkeep⟩ := attemptsAt_keeps hS hreal he hr
        rw [List.nil_append] at hcr
        unfold Final.Keeps Final.Regular
        rw [hx, hcr]
        exact ⟨⟨he, hx₀⟩, hkeep⟩

/-- With Schanuel's conjecture, after `elementary` or `nonelementary`, the last attempt keeps the
values of the integrand of the attempts, the input with `I` and `π` paired. -/
theorem decide_keeps (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    c.Keeps e.pairIPi := by
  have ha : (attempts e x₀).2 = .final pα c := by
    rcases h with ⟨G, h⟩ | h
    · exact (decide_elementary h).1
    · exact (decide_nonelementary h).1
  exact attemptsFrom_keeps hS ha

/-- With Schanuel's conjecture, `x₀` is in `I₀`. -/
theorem decide_mem_interval (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    (c.x₀ : ℝ) ∈ c.interval e :=
  Final.mem_interval (decide_keeps hS h).1

/-- **The integrand on `I₀`.** With Schanuel's conjecture, after `elementary` or
`nonelementary`, the integrand of the last attempt is regular on `I₀` and has the values of `e`
there. -/
theorem decide_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    ∀ y ∈ c.interval e, c.e.Regular y ∧ c.e.val y = e.val y := by
  have hk := decide_keeps hS h
  intro y hy
  have := hk.2 (c.interval e) (c.isOpen_interval e) (c.isPreconnected_interval e)
    (Final.mem_interval hk.1) (fun s hs => Final.regular_of_mem_interval hs) y hy
  exact ⟨this.1, by rw [this.2, Expr.val_pairIPi]⟩

/-- **The values** (`interp_val`). With Schanuel's conjecture, after `elementary` or
`nonelementary`, the integrand in the last tower has the value of `e` at every `y ∈ I₀`, with the
variables of the tower at their values at `y`: the generators, `x` and the atoms. -/
theorem interp_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    ∀ y ∈ c.interval e, HasValue (pointOf c.vars y) c.f (e.val y) := by
  intro y hy
  obtain ⟨hr, hv⟩ := decide_val hS h y hy
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS h
  have hA : AtomsOK pα c.A := pass_atoms hreg hpass
  obtain ⟨hb, hev, -⟩ := build_steps hbuild
  rw [← hv]
  exact evalIn_hasValue c.A hb.length (hA.alpha y) c.e hev hr

/-- **Soundness for values.** With Schanuel's conjecture, after `elementary` with the answer
`G`, take an open preconnected `J ⊆ I₀` where `G` is regular at the points of the variables of
the last tower. On `J`, the value of `G` has the value of the input `e` as its derivative. In the
value of `G`, `log` is the principal logarithm, and each `Σ_{Rⱼ(α) = 0}` is over the roots in
`ℂ` of `Rⱼ` at the point, which are the same on `J`. -/
theorem decide_sound_val (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    {G : Elementary (c.A.length + (c.b.n + 1))} (h : decide e x₀ = .elementary pα c G)
    {J : Set ℝ} (hJ : J ⊆ c.interval e) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hG : ∀ s ∈ J, AnswerRegularAt (fun s => pointOf c.vars s) G s) :
    ∀ t ∈ J, HasDerivAt (fun s => answerValue (pointOf c.vars s) G) (e.val t) t := by
  obtain ⟨⟨hreg, hpass, hbuild⟩, -⟩ := decide_valid hS (.inl ⟨G, h⟩)
  have hA : AtomsOK pα c.A := pass_atoms hreg hpass
  obtain ⟨hb, -, hgens⟩ := build_steps hbuild
  have hgreg : ∀ s ∈ J, ∀ g ∈ c.b.gens, g.Regular s := fun s hs g hg =>
    (hgens g hg).2 s (decide_val hS (.inl ⟨G, h⟩) s (hJ hs)).1
  intro t ht
  obtain ⟨-, hd⟩ := answerValue_hasDerivAt c.b.tower.der hJo hJc
    (fun s hs _ _ hx => hb.hasDerivAt_valueAt hA (hgreg s hs) hx) hG
    (Tower.integrate_check _ (decide_elementary h).2) ht
  have hv : HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.A) t) c.f (e.val t) :=
    interp_val hS (.inl ⟨G, h⟩) t (hJ ht)
  rwa [hv.valueAt_eq] at hd

end SympyProofs.Calculus.RischExpLogDecide
