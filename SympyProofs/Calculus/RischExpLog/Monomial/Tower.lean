module

public import SympyProofs.Calculus.RischExpLog.Field.Lift
public import SympyProofs.Calculus.RischExpLog.Monomial.Proof
import all SympyProofs.Calculus.RischExpLog.Monomial.Program

/-! The derivatives of the generators of `F(θ)`, `Monomial.tower`, for the newest generator `m` over
the derivatives `v` of the generators of `F`: the proofs of the component `Monomial/` about
`tower`, apart from those about `polyD` in `Monomial/Proof.lean`. Its body is `@[no_expose]`:
other components see `tower` only through this file, which sees the body with `import all`.

* **Its values**: `θ′` for the newest generator (`tower_zero`), and the lift of its derivative
  for each lower one (`tower_succ`).
* **In the model**, the derivation of the tower is the step derivation with `θ′ = m.deriv`
  (`modelDer_tower`), so it restricts to the one of `F` (`K.der_tower_lift`).
* **By its property**, `tower` gives `θ′` for `θ`, and its derivation extends the one of `F`
  (`TowerSpec`, `tower_spec`). It is the only one (`tower_unique`): the derivative of each lower
  generator is its lift, by the derivation at its lift. -/

@[expose] public section

open HexPolyTheory (toPolynomial)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex Polynomial

section Values

variable {ng n : ℕ} (v : Fin ng → K n) (m : Monomial (K n))

/-- The newest generator has the derivative `θ′`. -/
theorem Monomial.tower_zero : m.tower v 0 = K.evalGen m.deriv := by
  rw [Monomial.tower, Fin.cons_zero]

/-- Each lower generator has the lift of its derivative. -/
theorem Monomial.tower_succ (i : Fin ng) : m.tower v i.succ = K.lift (v i) := by
  rw [Monomial.tower, Fin.cons_succ]

end Values

variable {nc n : ℕ} [AlphaFits pα nc] (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

/-- The derivation of the tower in the model is the step derivation with `θ′ = m.deriv`. -/
theorem modelDer_tower (k : Type) [Field k] [Algebra (K nc) k] :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) =
      stepDer (modelDer fun i => K.val k (v i))
        (algebraMap (Model k n)[X] (Model k (n + 1))
          ((toPolynomial m.deriv).map (K.val k))) := by
  rw [Monomial.tower, modelDer_val_step, K.val_evalGen]

/-- The derivation of the tower restricts to the one of the field below. -/
theorem modelDer_tower_liftModel (k : Type) [Field k] [Algebra (K nc) k] (z : Model k n) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (liftModel z) =
      liftModel (modelDer (fun i => K.val k (v i)) z) := by
  rw [modelDer_tower, ← stepEmbed_C, ← algebraMap_step, stepDer_C, algebraMap_step, stepEmbed_C]

theorem K.der_tower_lift (x : K (nc + n)) :
    K.der (m.tower v) (K.lift x) = K.lift (K.der v x) := by
  apply K.val_injective (K nc) (n := n + 1)
  rw [K.val_der, K.val_lift, modelDer_tower_liftModel, K.val_lift, K.val_der]

/-- **Derivatives of the generators of `F(θ)`**, for the newest generator `m` over the derivatives
`v` of the generators of `F`: `θ′` for `θ`, and a derivation that extends the one of `F`. -/
structure Monomial.TowerSpec (w : Fin (n + 1) → K (nc + (n + 1))) : Prop where
  /-- The newest generator has the derivative `θ′`. -/
  der_newest : w 0 = K.evalGen m.deriv
  /-- The derivation extends the one of `F`. -/
  der_lift (x : K (nc + n)) : K.der w (K.lift x) = K.lift (K.der v x)

/-- **What `tower` is.** `tower` meets the specification of the derivatives of `F(θ)`. -/
theorem Monomial.tower_spec : Monomial.TowerSpec v m (m.tower v) :=
  ⟨rfl, K.der_tower_lift v m⟩

/-- **`tower` is unique.** Derivatives of the generators of `F(θ)` that meet the specification are
`tower`: the derivative of each lower generator is its lift, by the derivation at its lift. -/
theorem Monomial.tower_unique {w : Fin (n + 1) → K (nc + (n + 1))}
    (h : Monomial.TowerSpec v m w) : w = m.tower v := by
  funext i
  induction i using Fin.cases with
  | zero => exact h.der_newest
  | succ i =>
    have hi := h.der_lift (K.gen ⟨i, by omega⟩)
    rw [K.lift_gen, K.der_gen, K.der_gen,
      K.varDer_of_lt w _ (by simp) (isAlphaVar_of_lt _ (by simp)),
      K.varDer_of_lt v _ (by simp) (isAlphaVar_of_lt _ (by simp))] at hi
    exact hi

/-- `tower` is characterized by the specification. -/
theorem Monomial.towerSpec_iff {w : Fin (n + 1) → K (nc + (n + 1))} :
    Monomial.TowerSpec v m w ↔ w = m.tower v :=
  ⟨Monomial.tower_unique v m, fun h => h ▸ Monomial.tower_spec v m⟩

end SympyProofs.Calculus.RischExpLog
