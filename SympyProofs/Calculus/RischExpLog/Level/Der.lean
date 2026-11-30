module

public import SympyProofs.Calculus.RischExpLog.Level.Program
public import SympyProofs.Calculus.RischExpLog.Monomial.Tower
import all SympyProofs.Calculus.RischExpLog.Level.Program

/-! The derivatives `Tower.der t` of the generators of a tower `t`. Its body is `@[no_expose]`:
other components see `Tower.der` only through this file, which sees the body with `import all`.
Its two equations are `der_x` and `der_step`.

By their property: at each
level they meet `Monomial.TowerSpec` over the derivatives of the level below, with `x′ = 1` over
the constants at the base and, at a step, the derivative that the generator gives: `a′ / a` for
`log a` and `u′ θ` for `exp u`, with `a′` and `u′` taken in the level below (`DerSpec`,
`der_spec`). They are the only ones (`der_unique`): by induction on the tower, `tower_unique` at
each level. -/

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

/-- **Derivatives of the generators of a tower**: at each level, `θ′` for its generator and a
derivation that extends the one below; `x′ = 1` over the constants. -/
structure Tower.DerSpec (D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)) : Prop where
  /-- `x′ = 1`, over the constants. -/
  der_x : Monomial.TowerSpec (nc := nc) (n := 0) Fin.elim0 (.prim 1) (D .x)
  /-- Each generator has its derivative, over the derivatives below. -/
  der_step {ng : ℕ} (t : Tower nc (ng + 1)) (g : Gen (K (nc + (ng + 1)))) :
    Monomial.TowerSpec (D t) (g.monomial (D t)) (D (t.step g))

/-- **What `Tower.der` is.** `Tower.der` meets the specification of the derivatives of the
generators of a tower. -/
theorem Tower.der_spec : Tower.DerSpec (nc := nc) Tower.der :=
  ⟨Monomial.tower_spec _ _, fun _ _ => Monomial.tower_spec _ _⟩

/-- **`Tower.der` is unique.** Derivatives that meet the specification are `Tower.der`: by
induction on the tower, each level is `tower` over the level below, by `tower_unique`. -/
theorem Tower.der_unique {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)}
    (h : Tower.DerSpec D) : ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der
  | _, .x => Monomial.tower_unique _ _ h.der_x
  | _, .step t g => by
    rw [Monomial.tower_unique _ _ (h.der_step t g), Tower.der_unique h t, Tower.der]

/-- `Tower.der` is characterized by the specification. -/
theorem Tower.derSpec_iff {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)} :
    Tower.DerSpec D ↔ ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der := by
  refine ⟨Tower.der_unique, fun h => ⟨?_, fun t g => ?_⟩⟩
  · simp only [h]
    exact Tower.der_spec.der_x
  · simp only [h]
    exact Tower.der_spec.der_step t g

end SympyProofs.Calculus.RischExpLog
