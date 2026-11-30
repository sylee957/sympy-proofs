module

public import SympyProofs.Calculus.RischExpLog.Level.Program
public import SympyProofs.Calculus.RischExpLog.Monomial.Tower
import all SympyProofs.Calculus.RischExpLog.Level.Program

/-! The derivatives `Tower.der t` of the generators of a tower `t`. Its body is `@[no_expose]`:
other components see `Tower.der` only through this file, which sees the body with `import all`.
Its two equations are `der_x` and `der_step`.

By its property, generator by generator: `x′ = 1`; a logarithm `θ = log a` has `θ′ = a′ / a`
and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′` in the field below; and the
generators below keep their derivatives (`DerSpec`, `der_spec`). These are the only derivatives
that do (`der_unique`), by induction on the tower. The derivation of each level extends the one
below (`der_extends`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {nc : ℕ}

/-- The derivatives of the generators of `x`: `x′ = 1` over the constants. -/
theorem Tower.der_x : (Tower.x : Tower nc 1).der = (Monomial.prim (1 : K nc)).tower Fin.elim0 := by
  rw [Tower.der]

/-- The derivatives of the generators of `t.step g`: `θ′` from `g`, over those of `t`. -/
theorem Tower.der_step {ng : ℕ} (t : Tower nc (ng + 1)) (g : Gen (K (nc + (ng + 1)))) :
    (t.step g).der = (g.monomial t.der).tower t.der := by
  rw [Tower.der]

/-- **Derivatives of the generators of a tower**, generator by generator: `x′ = 1`, a logarithm
`θ = log a` has `θ′ = a′ / a` and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′`
in the field below, and the generators below keep their derivatives. -/
structure Tower.DerSpec (D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)) : Prop where
  /-- `x′ = 1`. -/
  der_x : D .x 0 = 1
  /-- `(log a)′ = a′ / a`. -/
  der_log {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    D (t.step (.log a)) 0 = K.lift (K.der (D t) a / a)
  /-- `(exp u)′ = u′ exp u`. -/
  der_exp {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    D (t.step (.exp u)) 0 = K.lift (K.der (D t) u) * K.gen 0
  /-- The generators below keep their derivatives. -/
  der_below {ng : ℕ} (t : Tower nc (ng + 1)) (g : Gen (K (nc + (ng + 1)))) (i : Fin (ng + 1)) :
    D (t.step g) i.succ = K.lift (D t i)

/-- **What `Tower.der` is.** `Tower.der` meets the specification of the derivatives of the
generators of a tower. -/
theorem Tower.der_spec : Tower.DerSpec (nc := nc) Tower.der where
  der_x := by
    rw [Tower.der_x, Monomial.tower_zero, Monomial.deriv, K.evalGen_spec.map_C]
    exact K.lift_spec.map_one
  der_log t a := by
    rw [Tower.der_step, Monomial.tower_zero, Gen.monomial, Monomial.deriv, K.evalGen_spec.map_C]
  der_exp t u := by
    rw [Tower.der_step, Monomial.tower_zero, Gen.monomial, Monomial.deriv, K.evalGen_monomial,
      pow_one]
  der_below t g i := by
    rw [Tower.der_step, Monomial.tower_succ]

/-- **`Tower.der` is unique.** Derivatives that meet the specification are `Tower.der`: by
induction on the tower, the newest generator by `der_x`, `der_log` or `der_exp`, and those below
by `der_below`. -/
theorem Tower.der_unique {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)}
    (h : Tower.DerSpec D) : ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der
  | _, .x => by
    funext i
    rw [Subsingleton.elim i 0, h.der_x, Tower.der_spec.der_x]
  | _, .step t g => by
    funext i
    induction i using Fin.cases with
    | zero =>
      cases g with
      | log a => rw [h.der_log, Tower.der_spec.der_log, Tower.der_unique h t]
      | exp u => rw [h.der_exp, Tower.der_spec.der_exp, Tower.der_unique h t]
    | succ i => rw [h.der_below, Tower.der_spec.der_below, Tower.der_unique h t]

/-- `Tower.der` is characterized by the specification. -/
theorem Tower.derSpec_iff {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)} :
    Tower.DerSpec D ↔ ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der := by
  refine ⟨Tower.der_unique, fun h => ⟨?_, fun t a => ?_, fun t u => ?_, fun t g i => ?_⟩⟩ <;>
    simp only [h]
  exacts [Tower.der_spec.der_x, Tower.der_spec.der_log t a, Tower.der_spec.der_exp t u,
    Tower.der_spec.der_below t g i]

/-- The derivation of each level extends the one below. -/
theorem Tower.der_extends {ng : ℕ} (t : Tower nc (ng + 1)) (g : Gen (K (nc + (ng + 1))))
    (y : K (nc + (ng + 1))) : K.der (t.step g).der (K.lift y) = K.lift (K.der t.der y) := by
  rw [Tower.der_step]
  exact K.der_tower_lift _ _ y

end SympyProofs.Calculus.RischExpLog
