module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Rules

/-! The attempts keep values. `I₀` (`Final.interval`) is the connected component of `x₀` among the
points where the integrand of the attempts, the input with `I` and `π` paired, and the right
sides of the rules are regular; it is open. With Schanuel's conjecture and an oracle that is right
at `x₀`, the rules of the attempts are regular at `x₀` and hold near it, so on an open
preconnected set of regular points around `x₀` the integrand of the last attempt is regular and
has the values of the integrand of the attempts (`attemptsAt_keeps`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- The points where `e` and the right sides of the rules `rs` are regular are open. -/
theorem isOpen_setOf_rules (e : Expr) (rs : List (Expr × Expr)) :
    IsOpen {s | e.Regular s ∧ ∀ l ∈ rs, l.2.Regular s} := by
  have : ∀ ls : List (Expr × Expr), IsOpen {s | ∀ l ∈ ls, l.2.Regular s} := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.mem_cons, forall_eq_or_imp]
      exact (Expr.isOpen_setOf_regular l.2).inter ih
  exact (Expr.isOpen_setOf_regular e).inter (this rs)

namespace Final

/-- The regular points of the last attempt `c` for an integrand `e`: `e` and the right sides of
the rules are regular. -/
def Regular (c : Final pα) (e : Expr) (s : ℝ) : Prop := e.Regular s ∧ ∀ l ∈ c.rules, l.2.Regular s

/-- The last attempt keeps the values of `e`: `x₀` is a regular point, and on an open
preconnected `U ∋ x₀` of regular points, the integrand of the last attempt is regular and has
the values of `e`. -/
def Keeps (c : Final pα) (e : Expr) : Prop :=
  c.Regular e c.x₀ ∧ ∀ U : Set ℝ, IsOpen U → IsPreconnected U → (c.x₀ : ℝ) ∈ U →
    (∀ s ∈ U, c.Regular e s) → ∀ s ∈ U, c.e.Regular s ∧ c.e.val s = e.val s

/-- `I₀` of the last attempt for the input `e`: the connected component of `x₀` among the
regular points for the integrand of the attempts, `e` with `I` and `π` paired. -/
noncomputable def interval (c : Final pα) (e : Expr) : Set ℝ :=
  connectedComponentIn {s | c.Regular e.pairIPi s} c.x₀

theorem isOpen_setOf_regular (c : Final pα) (e : Expr) : IsOpen {s | c.Regular e s} :=
  isOpen_setOf_rules e c.rules

theorem isOpen_interval (c : Final pα) (e : Expr) : IsOpen (c.interval e) :=
  (c.isOpen_setOf_regular _).connectedComponentIn

theorem isPreconnected_interval (c : Final pα) (e : Expr) : IsPreconnected (c.interval e) :=
  isPreconnected_connectedComponentIn

theorem mem_interval {c : Final pα} {e : Expr} (h : c.Regular e.pairIPi c.x₀) :
    (c.x₀ : ℝ) ∈ c.interval e :=
  mem_connectedComponentIn h

theorem regular_of_mem_interval {c : Final pα} {e : Expr} {s : ℝ} (hs : s ∈ c.interval e) :
    c.Regular e.pairIPi s :=
  connectedComponentIn_subset _ _ hs

end Final

/-- **The attempts keep values.** With Schanuel's conjecture and an oracle that is right at `x₀`,
the attempts at `x₀` from `e`,
regular at `x₀`, after the rules `rs` end in a last attempt whose rules are `rs` followed by rules
regular at `x₀`. On an open preconnected `U ∋ x₀` where `e` and these are regular, the integrand
of the last attempt is regular and has the values of `e`. -/
theorem attemptsAt_keeps (hS : SchanuelConjecture) {real : Expr → Option Bool} {x₀ : ℚ}
    {p : ℕ} (hreal : RealOK real x₀) :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final pα},
    e.Regular x₀ → attemptsAt real x₀ p fuel rs e = (ls, .final pα c) →
    ∃ rs', c.rules = rs ++ rs' ∧ (∀ l ∈ rs', l.2.Regular x₀) ∧
      ∀ U : Set ℝ, IsOpen U → IsPreconnected U → (x₀ : ℝ) ∈ U →
        (∀ s ∈ U, e.Regular s ∧ ∀ l ∈ rs', l.2.Regular s) →
        ∀ s ∈ U, c.e.Regular s ∧ c.e.val s = e.val s
  | 0, _, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, hr, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    rename_i e' C hc
    obtain ⟨hval, hreg', hpass⟩ := constants_spec hc hr
    split at h
    · simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
      obtain ⟨-, rfl, h⟩ := h
      cases h
      exact ⟨[], by simp, by simp, fun U _ _ _ hU s hs => ⟨hreg' s (hU s hs).1, hval s⟩⟩
    · simp at h
    rename_i ls' hb
    split_ifs at h with hls hre
    · simp at h
    · simp at h
    have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final pα c :=
      congrArg Prod.snd h
    have h2 : attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
        ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final pα c) :=
      Prod.ext rfl h3
    obtain ⟨rs'', hcr, hx₀'', hkeep⟩ :=
      attemptsAt_keeps hS hreal (Expr.regularAt_spec hS hreal (by simpa using hre)) h2
    have hls' : ∀ l ∈ ls', l.2.Regular x₀ := fun l hl =>
      Expr.regularAt_spec hS hreal (by simp at hls; exact hls l.1 l.2 hl)
    refine ⟨ls' ++ rs'', by rw [hcr, List.append_assoc], fun l hl => ?_, ?_⟩
    · rcases List.mem_append.1 hl with hl | hl
      · exact hls' l hl
      · exact hx₀'' l hl
    intro U hUo hUc hx₀ hU
    have := C.alpha
    have := C.fits
    have hA : AtomsOK C.pα C.A := pass_atoms (hreg' x₀ hr) hpass
    have hrules : ∀ l ∈ ls', ∀ s ∈ U, l.1.val s = l.2.val s :=
      build_rules_hold hA hb hUo hUc hx₀ fun s hs =>
        ⟨hreg' s (hU s hs).1, fun l hl => (hU s hs).2 l (List.mem_append_left _ hl)⟩
    have hkeep' := hkeep U hUo hUc hx₀ fun s hs =>
      ⟨Expr.regular_rewrite_on hUo (fun l hl s hs =>
          ⟨hrules l hl s hs, (hU s hs).2 l (List.mem_append_left _ hl)⟩) hs
          (hreg' s (hU s hs).1),
        fun l hl => (hU s hs).2 l (List.mem_append_right _ hl)⟩
    intro s hs
    refine ⟨(hkeep' s hs).1, ?_⟩
    rw [(hkeep' s hs).2, Expr.val_rewrite_on hrules e' hs, hval s]

end SympyProofs.Calculus.RischExpLogDecide
