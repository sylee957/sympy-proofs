module

public import SympyProofs.Calculus.RischExpLogDecide.Tower.Program
public import SympyProofs.Calculus.RischExpLog.Proofs.Main
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SympyProofs.Calculus.RischExpLog.Programs.Fraction

/-! The towers that `build` makes are admissible, since each step is added only after its check
from the level below. So over every algebraically closed `k` that contains the constants, the
core's integration of the integrand in the tower is sound and complete (`build_sound`,
`build_complete`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Build

variable {m : ℕ}

/-- The check of `stepTower`: the check of `t` and of the step, with its monomial. -/
theorem stepTower_admissible {k : ℕ} (t : Tower m (k + 1)) (isExp : Bool)
    (a : K (m + (k + 1))) : (stepTower t isExp a).admissible =
      (t.admissible && stepAdmissible t.level (stepMonomial t.der isExp a)) := by
  cases isExp
  · simp only [stepTower, stepMonomial, Bool.false_eq_true, ↓reduceIte, Tower.admissible_log]
  · simp only [stepTower, stepMonomial, ↓reduceIte, Tower.admissible_exp]

/-- A step that passes its check keeps the tower admissible. -/
theorem Built.push_admissible [AlphaFits pα m] (b : Built m) (a : K (m + (b.n + 1))) (g : Expr)
    {b' : Built m}
    (hb : b.tower.admissible = true) (h : b.push a g = some b') :
    b'.tower.admissible = true := by
  unfold Built.push at h
  dsimp only at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    subst h
    simp only [Tower.derArray_fn] at hs
    simp [stepTower_admissible, hb, hs]
  · simp at h

/-- A step that `extend` adds keeps the tower admissible. -/
theorem Built.extend_admissible (A : List Expr) [AlphaFits pα A.length] (x₀ : ℚ)
    (b : Built A.length) (g : Expr)
    {b' : Built A.length} (hb : b.tower.admissible = true) (h : b.extend A x₀ g = .ok b') :
    b'.tower.admissible = true := by
  unfold Built.extend at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hp
        simp only [Except.ok.injEq] at h
        subst h
        exact b.push_admissible _ g hb hp
      · split at h <;> simp at h

/-- Steps that `extend` adds, one generator at a time, keep the tower admissible. -/
theorem Built.foldlM_extend_admissible (A : List Expr) [AlphaFits pα A.length] (x₀ : ℚ) :
    ∀ (gs : List Expr) (b : Built A.length) {b' : Built A.length}, b.tower.admissible = true →
      gs.foldlM (fun b g => b.extend A x₀ g) b = .ok b' → b'.tower.admissible = true
  | [], b, b', hb, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hb
  | g :: gs, b, b', hb, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hx : b.extend A x₀ g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      exact Built.foldlM_extend_admissible A x₀ gs b₁ (b.extend_admissible A x₀ g hb hx) h

/-- The tower of `x` passes its check. -/
theorem tower_x_admissible [AlphaFits pα m] : (Tower.x : Tower m 1).admissible = true :=
  (Tower.admissible_iff (AlgebraicClosure (K m)) Tower.x).mpr
    (Tower.admissible_x (AlgebraicClosure (K m)))

/-- **Every tower built is admissible:** it passes the core's check. -/
theorem build_admissible_check {A : List Expr} [AlphaFits pα A.length] {x₀ : ℚ} {e : Expr}
    {b : Built A.length}    {f : K (A.length + (b.n + 1))} (h : build A x₀ e = .ok ⟨b, f⟩) :
    b.tower.admissible = true := by
  unfold build at h
  split at h
  · simp at h
  · rename_i b₀ hb₀
    split at h
    · simp at h
    · simp only [Except.ok.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Built.foldlM_extend_admissible A x₀ _ _ tower_x_admissible hb₀

end Build

section Integrate

variable {A : List Expr} [AlphaFits pα A.length] (k : Type) [Field k] [Algebra (K A.length) k]
  [IsAlgClosed k]

/-- **Every tower built is admissible** over every algebraically closed `k` that contains the
constants: its constants are exactly `k`. -/
theorem build_admissible {x₀ : ℚ} {e : Expr} {b : Built A.length}
    {f : K (A.length + (b.n + 1))} (h : build A x₀ e = .ok ⟨b, f⟩) : Admissible k b.tower :=
  (Tower.admissible_iff k b.tower).mp (build_admissible_check h)

/-- **Soundness in the tower.** After `elementary`, the answer integrates the integrand in the
tower that `build` makes, over every algebraically closed `k` that contains the constants. -/
theorem build_sound {x₀ : ℚ} {e : Expr} {b : Built A.length} {f : K (A.length + (b.n + 1))}
    (h : build A x₀ e = .ok ⟨b, f⟩) {a : Elementary (A.length + (b.n + 1))}
    (hi : b.tower.integrate f = .elementary a) :
    (a.toModel k).Integrates (b.tower.derivation k) (K.val k f) :=
  Tower.integrate_sound k b.tower (build_admissible k h) hi

/-- **Completeness in the tower.** After `nonelementary`, the integrand has no antiderivative
in an elementary extension of the tower that `build` makes, over every algebraically closed `k`
that contains the constants. -/
theorem build_complete {x₀ : ℚ} {e : Expr} {b : Built A.length} {f : K (A.length + (b.n + 1))}
    (h : build A x₀ e = .ok ⟨b, f⟩) (hi : b.tower.integrate f = .nonelementary) :
    ¬ HasElementaryIntegral (b.tower.derivation k) (K.val k f) :=
  Tower.integrate_complete k b.tower (build_admissible k h) hi

end Integrate

end SympyProofs.Calculus.RischExpLogDecide
