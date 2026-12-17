module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Program
public import SympyProofs.Calculus.RischExpLogDecide.Point.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Tower.Proof

/-! The last attempt of `decide` is at the given point, its atoms pass their checks, and its
tower is built from its integrand (`decide_built`). So the tower is admissible, and in it
`decide` is sound and complete over every algebraically closed `k` that contains the constants
(`decide_sound_tower`, `decide_complete_tower`). After `not regular` with an argument that is `0`
at the point, the input is not regular there (`decide_notRegular_zero`). None of these uses a
conjecture; the attempts are generic in the oracle that decides realness near the point. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- The last attempt is valid: the integrand after the constants pass is regular at the point,
its atoms pass their checks, and the tower is built from it. -/
def Final.Valid (c : Final pα) : Prop :=
  c.e.Regular c.x₀ ∧ pass c.e = .field ⟨c.A, pα⟩ ∧ build c.A c.x₀ c.e = .ok ⟨c.b, c.f⟩

/-- The last attempt is built: it is at the point, its atoms pass their checks, and the tower
is built from its integrand. -/
def Final.Built (c : Final pα) (x₀ : ℚ) : Prop :=
  c.x₀ = x₀ ∧ pass c.e = .field ⟨c.A, pα⟩ ∧ build c.A c.x₀ c.e = .ok ⟨c.b, c.f⟩

/-- A run of the constants pass ends with a pass that gives its atoms. -/
theorem constants_atoms : ∀ {fuel : ℕ} {e e' : Expr} {C : ConstField},
    constants fuel e = .ok (e', C) → pass e' = .field C
  | 0, _, _, _, h => by simp [constants] at h
  | fuel + 1, e, e', C, h => by
    unfold constants at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      assumption
    · exact constants_atoms h
    · cases h

/-- The attempts at `x₀` end in a last attempt built at `x₀`. -/
theorem attemptsAt_built {real : Expr → Option Bool} {x₀ : ℚ} {p : ℕ} :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final pα},
    attemptsAt real x₀ p fuel rs e = (ls, .final pα c) → c.Built x₀
  | 0, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    · rename_i e' C hc
      split at h
      · rename_i b f hb
        simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
        obtain ⟨-, rfl, h⟩ := h
        cases h
        exact ⟨rfl, constants_atoms hc, hb⟩
      · simp at h
      · rename_i ls' _
        split_ifs at h
        · simp at h
        · simp at h
        have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final pα c :=
          congrArg Prod.snd h
        exact attemptsAt_built (Prod.ext rfl h3 :
          attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
            ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final pα c))

/-- With Schanuel's conjecture and an oracle that is right at `x₀`, the attempts at `x₀` from an
integrand regular at `x₀` end in a valid last attempt at `x₀`. -/
theorem attemptsAt_final (hS : SchanuelConjecture) {real : Expr → Option Bool} {x₀ : ℚ}
    {p : ℕ} (hreal : RealOK real x₀) :
    ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr} {ls : List String} {c : Final pα},
    e.Regular x₀ → attemptsAt real x₀ p fuel rs e = (ls, .final pα c) → c.x₀ = x₀ ∧ c.Valid
  | 0, _, _, _, _, _, h => by simp [attemptsAt] at h
  | fuel + 1, rs, e, ls, c, hr, h => by
    unfold attemptsAt at h
    split at h
    · simp at h
    · rename_i e' C hc
      obtain ⟨-, hreg', hpass⟩ := constants_spec hc hr
      split at h
      · rename_i b f hb
        simp only [Prod.mk.injEq, AttemptEnd.final.injEq] at h
        obtain ⟨-, rfl, h⟩ := h
        cases h
        exact ⟨rfl, hreg' x₀ hr, hpass, hb⟩
      · simp at h
      · rename_i ls' _
        split_ifs at h with h1 h2
        · simp at h
        · simp at h
        have h3 : (attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).2 = .final pα c :=
          congrArg Prod.snd h
        exact attemptsAt_final hS hreal (Expr.regularAt_spec hS hreal (by simpa using h2))
          (Prod.ext rfl h3 : attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e') =
            ((attemptsAt real x₀ p fuel (rs ++ ls') (Expr.rewrite ls' e')).1, .final pα c))

/-- The attempts at a precision do not end in `not regular`. -/
theorem attemptsAt_ne_notRegular {real : Expr → Option Bool} {x₀ : ℚ} {p : ℕ} {a : Expr}
    {b : Bool} : ∀ {fuel : ℕ} {rs : List (Expr × Expr)} {e : Expr},
    (attemptsAt real x₀ p fuel rs e).2 ≠ .notRegular a b
  | 0, _, _ => by simp [attemptsAt]
  | fuel + 1, rs, e => by
    unfold attemptsAt
    split
    · simp
    · split
      · simp
      · simp
      · split_ifs
        · simp
        · simp
        · exact attemptsAt_ne_notRegular

/-- The attempts at the precisions `ps` end in a last attempt built at `x₀`. -/
theorem attemptsFrom_built {e : Expr} {x₀ : ℚ} :
    ∀ {reason : String} {ps : List ℕ} {c : Final pα},
    (attemptsFrom e x₀ reason ps).2 = .final pα c → c.Built x₀
  | _, [], _, h => by simp [attemptsFrom] at h
  | _, p :: ps, c, h => by
    unfold attemptsFrom at h
    split at h
    · simp at h
    · simp at h
    · exact attemptsFrom_built h
    · split at h
      · exact attemptsFrom_built h
      · rename_i ls' r' _ hr
        have h2 : r' = .final pα c := h
        subst h2
        exact attemptsAt_built hr

/-- After `not regular` with an argument that is `0`, the attempts at the precisions `ps` are
from an integrand that is not regular at `x₀`. -/
theorem attemptsFrom_notRegular_zero {e : Expr} {x₀ : ℚ} {a : Expr} :
    ∀ {reason : String} {ps : List ℕ},
    (attemptsFrom e x₀ reason ps).2 = .notRegular a false → ¬ e.Regular x₀
  | _, [], h => by simp [attemptsFrom] at h
  | _, p :: ps, h => by
    unfold attemptsFrom at h
    split at h
    · rename_i a' hc
      exact Expr.certify_zero e hc
    · simp at h
    · exact attemptsFrom_notRegular_zero h
    · split at h
      · exact attemptsFrom_notRegular_zero h
      · rename_i ls' r _ hr
        have h2 : r = .notRegular a false := h
        subst h2
        exact absurd (congrArg Prod.snd hr) attemptsAt_ne_notRegular

/-- The attempts end in a last attempt built at the point. -/
theorem attempts_built {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (attempts e x₀).2 = .final pα c) : c.Built x₀ :=
  attemptsFrom_built h

/-- After `elementary`, the last attempt and the core's integration in its tower. -/
theorem decide_elementary {e : Expr} {x₀ : ℚ} {c : Final pα}
    {G : Elementary (c.A.length + (c.b.n + 1))} (h : decide e x₀ = .elementary pα c G) :
    (attempts e x₀).2 = .final pα c ∧ c.b.tower.integrate c.f = .elementary G := by
  unfold decide at h
  split at h
  · rename_i c' hc
    split at h
    · rename_i G' hG
      simp only [Decision.elementary.injEq] at h
      obtain ⟨rfl, h, h'⟩ := h
      cases h
      cases h'
      exact ⟨hc, hG⟩
    · simp at h
  · simp at h
  · simp at h
  · simp at h

/-- After `nonelementary`, the last attempt and the core's integration in its tower. -/
theorem decide_nonelementary {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : decide e x₀ = .nonelementary pα c) :
    (attempts e x₀).2 = .final pα c ∧ c.b.tower.integrate c.f = .nonelementary := by
  unfold decide at h
  split at h
  · rename_i c' hc
    split at h
    · simp at h
    · rename_i hG
      simp only [Decision.nonelementary.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      exact ⟨hc, hG⟩
  · simp at h
  · simp at h
  · simp at h

/-- After `not regular`, the attempts end in `not regular` with the same argument. -/
theorem decide_notRegular_attempts {e a : Expr} {x₀ : ℚ} {b : Bool}
    (h : decide e x₀ = .notRegular a b) : (attempts e x₀).2 = .notRegular a b := by
  unfold decide at h
  split at h
  · split at h <;> simp at h
  · rename_i a' b' ha
    simp only [Decision.notRegular.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  · simp at h
  · simp at h

/-- **The last attempt is built**, after `elementary` or `nonelementary`, at the given
point. -/
theorem decide_built {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    c.Built x₀ := by
  rcases h with ⟨G, h⟩ | h
  · exact attempts_built (decide_elementary h).1
  · exact attempts_built (decide_nonelementary h).1

/-- **Not regular at a zero.** After `not regular` with an argument that is `0` at the point, the
input is not regular there: a divisor, base of a negative power or argument of a logarithm is
`0` there. -/
theorem decide_notRegular_zero {e a : Expr} {x₀ : ℚ} (h : decide e x₀ = .notRegular a false) :
    ¬ e.Regular x₀ := fun he =>
  attemptsFrom_notRegular_zero (decide_notRegular_attempts h) (Expr.regular_pairIPi he)

/-- **Soundness in the tower.** After `elementary`, the answer integrates the integrand in the
last tower, over every algebraically closed `k` that contains the constants. -/
theorem decide_sound_tower {e : Expr} {x₀ : ℚ} {c : Final pα}
    {G : Elementary (c.A.length + (c.b.n + 1))} (h : decide e x₀ = .elementary pα c G)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    (G.toModel k).Integrates (c.b.tower.derivation k) (K.val k c.f) :=
  build_sound k (decide_built (.inl ⟨G, h⟩)).2.2 (decide_elementary h).2

/-- **Completeness in the tower.** After `nonelementary`, the integrand has no antiderivative in
an elementary extension of the last tower, over every algebraically closed `k` that contains the
constants. -/
theorem decide_complete_tower {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : decide e x₀ = .nonelementary pα c)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    ¬ HasElementaryIntegral (c.b.tower.derivation k) (K.val k c.f) :=
  build_complete k (decide_built (.inr h)).2.2 (decide_nonelementary h).2

end SympyProofs.Calculus.RischExpLogDecide
