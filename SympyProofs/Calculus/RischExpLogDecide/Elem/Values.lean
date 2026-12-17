module

public import SympyProofs.Calculus.RischExpLogDecide.Elem.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Expr.Proof

/-! Principal values of elementary terms with complex constants, at a real `t`, as for
expressions: `Complex.exp` and the principal `Complex.log`. A term with a root has no principal
value and is never regular.

* `Elem.hasDerivAt_val`: at a regular point, the derivative of the value of `G` is the value of
  `G.deriv`. This is where the symbolic derivative meets the derivative of functions.
* `Expr.toElem` with `I` and `π` keeps values and regular points, so the symbolic derivative of
  an expression has the value `Expr.dval` at a regular point. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

namespace Elem

/-- The principal value at a real `t`; `0` for a root. -/
noncomputable def val : Elem ℂ → ℝ → ℂ
  | x, t => t
  | const c, _ => c
  | add G H, t => G.val t + H.val t
  | mul G H, t => G.val t * H.val t
  | neg G, t => -G.val t
  | inv G, t => (G.val t)⁻¹
  | exp G, t => Complex.exp (G.val t)
  | log G, t => Complex.log (G.val t)
  | root _ _, _ => 0

/-- A regular point: the term has no root, each inverse is of a nonzero value, and each
logarithm is regular in the sense of `LogRegularAt`. -/
def Regular : Elem ℂ → ℝ → Prop
  | x, _ => True
  | const _, _ => True
  | add G H, t => G.Regular t ∧ H.Regular t
  | mul G H, t => G.Regular t ∧ H.Regular t
  | neg G, t => G.Regular t
  | inv G, t => G.Regular t ∧ G.val t ≠ 0
  | exp G, t => G.Regular t
  | log G, t => G.Regular t ∧ LogRegularAt G.val t
  | root _ _, _ => False

theorem val_npow (G : Elem ℂ) (t : ℝ) : ∀ n, (G.npow n).val t = G.val t ^ n
  | 0 => by simp [npow, val]
  | n + 1 => by rw [npow, val, val_npow G t n, pow_succ]

theorem regular_npow {G : Elem ℂ} {t : ℝ} (hG : G.Regular t) : ∀ n, (G.npow n).Regular t
  | 0 => trivial
  | n + 1 => ⟨regular_npow hG n, hG⟩

/-- **The derivative of a value** at a regular point is the value of the symbolic derivative. -/
theorem hasDerivAt_val : ∀ (G : Elem ℂ) {t : ℝ}, G.Regular t → HasDerivAt G.val (G.deriv.val t) t
  | x, t, _ => by simpa [val, Elem.deriv] using (hasDerivAt_id t).ofReal_comp
  | const _, t, _ => hasDerivAt_const t _
  | add G H, _, h => (hasDerivAt_val G h.1).add (hasDerivAt_val H h.2)
  | mul G H, _, h => (hasDerivAt_val G h.1).mul (hasDerivAt_val H h.2)
  | neg G, _, h => (hasDerivAt_val G h).neg
  | inv G, t, h => by
    refine ((hasDerivAt_val G h.1).inv h.2).congr_deriv ?_
    simp only [Elem.deriv, val]
    ring
  | exp G, t, h => by
    refine ((hasDerivAt_val G h).cexp).congr_deriv ?_
    simp only [Elem.deriv, val]
    ring
  | log G, t, h => by
    refine (h.2.hasDerivAt (hasDerivAt_val G h.1)).congr_deriv ?_
    simp only [Elem.deriv, val]
    ring
  | root _ _, _, h => h.elim

end Elem

namespace Expr

/-- `toElem` with `I` and `π` keeps values. -/
theorem val_toElem : ∀ (e : Expr) (t : ℝ), (e.toElem Complex.I Real.pi).val t = e.val t
  | .x, _ => rfl
  | .rat _, _ => rfl
  | .I, _ => rfl
  | .pi, _ => rfl
  | .add a b, t => by simp only [toElem, Elem.val, val, val_toElem a t, val_toElem b t]
  | .mul a b, t => by simp only [toElem, Elem.val, val, val_toElem a t, val_toElem b t]
  | .neg a, t => by simp only [toElem, Elem.val, val, val_toElem a t]
  | .inv a, t => by simp only [toElem, Elem.val, val, val_toElem a t]
  | .pow a n, t => by
    simp only [toElem, val]
    split_ifs with hn
    · rw [Elem.val_npow, val_toElem a t, ← zpow_natCast, Int.natAbs_of_nonneg hn]
    · rw [Elem.val, Elem.val_npow, val_toElem a t, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
  | .exp a, t => by simp only [toElem, Elem.val, val, val_toElem a t]
  | .log a, t => by simp only [toElem, Elem.val, val, val_toElem a t]

/-- The value of `toElem` is the value, as a function. -/
theorem val_toElem_eq (e : Expr) : (e.toElem Complex.I Real.pi).val = e.val :=
  funext (val_toElem e)

/-- `toElem` with `I` and `π` keeps regular points. -/
theorem regular_toElem : ∀ (e : Expr) {t : ℝ}, e.Regular t →
    (e.toElem Complex.I Real.pi).Regular t
  | .x, _, _ => trivial
  | .rat _, _, _ => trivial
  | .I, _, _ => trivial
  | .pi, _, _ => trivial
  | .add a b, _, h => ⟨regular_toElem a h.1, regular_toElem b h.2⟩
  | .mul a b, _, h => ⟨regular_toElem a h.1, regular_toElem b h.2⟩
  | .neg a, _, h => regular_toElem a h
  | .inv a, t, h => ⟨regular_toElem a h.1, by rw [val_toElem]; exact h.2⟩
  | .pow a n, t, h => by
    simp only [toElem]
    split_ifs with hn
    · exact Elem.regular_npow (regular_toElem a h.1) _
    · refine ⟨Elem.regular_npow (regular_toElem a h.1) _, ?_⟩
      rw [Elem.val_npow, val_toElem]
      exact pow_ne_zero _ (h.2 (by omega))
  | .exp a, _, h => regular_toElem a h
  | .log a, _, h => ⟨regular_toElem a h.1, by rw [val_toElem_eq]; exact h.2⟩

/-- At a regular point, the symbolic derivative of an expression has the value `dval`. -/
theorem val_deriv_toElem {e : Expr} {t : ℝ} (h : e.Regular t) :
    (e.toElem Complex.I Real.pi).deriv.val t = e.dval t := by
  have h1 := Elem.hasDerivAt_val _ (regular_toElem e h)
  rw [val_toElem_eq] at h1
  exact h1.unique (hasDerivAt_val e h)

end Expr

end SympyProofs.Calculus.RischExpLogDecide
