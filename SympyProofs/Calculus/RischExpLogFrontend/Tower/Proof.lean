module

public import SympyProofs.Calculus.RischExpLogFrontend.Tower.Program
public import SympyProofs.Calculus.RischExpLog.Main
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Alpha

/-! The towers that the frontend builds are admissible, since each step is added only after its
check. So over the algebraic closure of the constants an elementary answer is a Liouville form of
the integrand, and after `nonelementary` it has no antiderivative in an elementary extension. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Build

variable {nc : ℕ}

/-- The check of `stepTower`: the check of `t` and of the step, with its monomial. -/
theorem stepTower_admissible {m : ℕ} (t : Tower nc (m + 1)) (isExp : Bool)
    (a : K (nc + (m + 1))) : (stepTower t isExp a).admissible =
      (t.admissible && stepAdmissible t.level.below (stepMonomial t.der isExp a)) := by
  cases isExp
  · simp only [stepTower, stepMonomial, Bool.false_eq_true, ↓reduceIte, Tower.admissible_log]
  · simp only [stepTower, stepMonomial, ↓reduceIte, Tower.admissible_exp]

/-- A step that passes its check keeps the tower admissible. -/
theorem Built.push_admissible (b : Built nc) (a : K (nc + (b.n + 1))) (g : GenArg)
    {b' : Built nc} (hb : b.tower.admissible = true) (h : b.push a g = some b') :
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

/-- A step that the frontend adds keeps the tower admissible. -/
theorem Built.extend_admissible (atom : ℕ → K nc) (cExpr : K nc → Option Expr)
    (b : Built nc) (g : GenArg) {b' : Built nc}
    (hb : b.tower.admissible = true) (h : b.extend atom cExpr g = .ok b') :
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
      · simp at h

/-- Steps that the frontend adds, one generator at a time, keep the tower admissible. -/
theorem Built.foldlM_extend_admissible (atom : ℕ → K nc) (cExpr : K nc → Option Expr) :
    ∀ (gs : List GenArg) (b : Built nc) {b' : Built nc}, b.tower.admissible = true →
      gs.foldlM (fun b g => b.extend atom cExpr g) b = .ok b' → b'.tower.admissible = true
  | [], b, b', hb, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hb
  | g :: gs, b, b', hb, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hx : b.extend atom cExpr g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      exact Built.foldlM_extend_admissible atom cExpr gs b₁
        (b.extend_admissible atom cExpr g hb hx) h

/-- A tower that the frontend builds from the tower of `x`, which is admissible, is
admissible. -/
theorem buildIn_admissible_of (atom : ℕ → K nc) (cExpr : K nc → Option Expr)
    (raw : List ((Bool × Expr) × Expr)) (e : Expr)
    (hx : (Tower.x : Tower nc 1).admissible = true) {b : Built nc} {f : K (nc + (b.n + 1))}
    (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩) : b.tower.admissible = true := by
  unfold buildIn at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i b₀ hb₀
      split at h
      · simp at h
      · simp only [Except.ok.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact Built.foldlM_extend_admissible atom cExpr _ _ hx hb₀

end Build

section Integrator

variable {nc : ℕ} [AlphaFits pα nc]

/-- The tower of `x` passes its check. -/
theorem tower_x_admissible : (Tower.x : Tower nc 1).admissible = true :=
  (Tower.admissible_iff (AlgebraicClosure (K nc)) Tower.x).mpr
    (Tower.admissible_x (AlgebraicClosure (K nc)))

/-- The towers that the frontend builds are admissible over the algebraic closure of the
constants. -/
theorem buildIn_admissible (atom : ℕ → K nc) (cExpr : K nc → Option Expr)
    (raw : List ((Bool × Expr) × Expr)) (e : Expr)
    {b : Built nc} {f : K (nc + (b.n + 1))} (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩) :
    Admissible (AlgebraicClosure (K nc)) b.tower :=
  (Tower.admissible_iff _ b.tower).mp (buildIn_admissible_of atom cExpr raw e tower_x_admissible h)

/-- **Soundness.** In the tower that the frontend builds, an elementary answer is a
Liouville form of the integrand over the algebraic closure of the constants. -/
theorem buildIn_sound (atom : ℕ → K nc) (cExpr : K nc → Option Expr)
    (raw : List ((Bool × Expr) × Expr)) (e : Expr)
    {b : Built nc} {f : K (nc + (b.n + 1))} (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    {a : Elementary (nc + (b.n + 1))} (hi : b.tower.integrate f = .elementary a) :
    HasLiouvilleForm (b.tower.derivation (AlgebraicClosure (K nc)))
      (K.val (AlgebraicClosure (K nc)) f) :=
  (Tower.integrate_sound _ b.tower (buildIn_admissible atom cExpr raw e h) hi).hasLiouvilleForm

/-- **Completeness.** In the tower that the frontend builds, after `nonelementary` the integrand
has no antiderivative in an elementary extension of its model over the algebraic closure of the
constants. -/
theorem buildIn_complete (atom : ℕ → K nc) (cExpr : K nc → Option Expr)
    (raw : List ((Bool × Expr) × Expr)) (e : Expr)
    {b : Built nc} {f : K (nc + (b.n + 1))} (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (hi : b.tower.integrate f = .nonelementary) :
    ¬ HasElementaryIntegral (b.tower.derivation (AlgebraicClosure (K nc)))
      (K.val (AlgebraicClosure (K nc)) f) :=
  Tower.integrate_complete _ b.tower (buildIn_admissible atom cExpr raw e h) hi

end Integrator

end SympyProofs.Calculus.RischExpLogFrontend
