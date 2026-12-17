module

public import SympyProofs.Calculus.RischExpLog.Tower.Program
public import SympyProofs.Calculus.RischExpLog.Monomial.Tower
import all SympyProofs.Calculus.RischExpLog.Tower.Program

/-! The derivatives `Tower.der t` of the generators of a tower `t`. Its body is `@[no_expose]`:
other components see `Tower.der` only through this file, which sees the body with `import all`.
Its equations are `der_x`, `der_log` and `der_exp`, and `derArray` holds the same derivatives
(`derArray_getD`, `derArray_fn`).

By its property, generator by generator: `x′ = 1`; a logarithm `θ = log a` has `θ′ = a′ / a`
and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′` in the field below; and the
generators below keep their derivatives (`DerSpec`, `der_spec`). These are the only derivatives
that do (`der_unique`), by induction on the tower. The derivation of each level extends the one
below (`der_log_lift`, `der_exp_lift`). In the model, `Tower.derivation` gives generator `i` the
derivative `t.der i` (`derivation_eq_modelDer`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

variable {nc : ℕ}

theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (i : Fin m) (d : α) :
    (Array.ofFn f).getD i d = f i := by
  simp [Array.getD]

/-- `derArray` holds the derivatives of the generators. -/
theorem Tower.derArray_getD : ∀ {n : ℕ} (t : Tower nc n) (i : Fin n),
    t.derArray.getD i 0 = t.der i
  | _, .x, i => by
    rw [Tower.derArray, getD_ofFn]
    rfl
  | _, .log t a, i | _, .exp t a, i => by
    have h : (fun i : Fin _ => t.derArray.getD i 0) = t.der := funext (Tower.derArray_getD t)
    simp only [Tower.derArray]
    rw [h, getD_ofFn]
    rfl

theorem Tower.derArray_fn {n : ℕ} (t : Tower nc n) :
    (fun i : Fin n => t.derArray.getD i 0) = t.der :=
  funext (Tower.derArray_getD t)

/-- The derivatives of the generators of `x`: `x′ = 1` over the constants. -/
theorem Tower.der_x : (Tower.x : Tower nc 1).der = (Monomial.prim (1 : K nc)).tower Fin.elim0 := by
  rw [Tower.der]

/-- The derivatives of the generators of `t.log a`: `θ′ = a′ / a`, over those of `t`. -/
theorem Tower.der_log {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    (t.log a).der = (Monomial.prim (K.der t.der a / a)).tower t.der := by
  rw [Tower.der]

/-- The derivatives of the generators of `t.exp u`: `θ′ = u′ θ`, over those of `t`. -/
theorem Tower.der_exp {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    (t.exp u).der = (Monomial.hexp (K.der t.der u)).tower t.der := by
  rw [Tower.der]

/-- **Derivatives of the generators of a tower**, generator by generator: `x′ = 1`, a logarithm
`θ = log a` has `θ′ = a′ / a` and an exponential `θ = exp u` has `θ′ = u′ θ`, with `a′` and `u′`
in the field below, and the generators below keep their derivatives. -/
structure Tower.DerSpec (D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)) : Prop where
  /-- `x′ = 1`. -/
  x_der : D .x 0 = 1
  /-- `(log a)′ = a′ / a`. -/
  log_der {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) :
    D (t.log a) 0 = K.lift (K.der (D t) a / a)
  /-- `(exp u)′ = u′ exp u`. -/
  exp_der {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) :
    D (t.exp u) 0 = K.lift (K.der (D t) u) * K.gen 0
  /-- Below a logarithm, the generators keep their derivatives. -/
  log_below {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) (i : Fin (ng + 1)) :
    D (t.log a) i.succ = K.lift (D t i)
  /-- Below an exponential, the generators keep their derivatives. -/
  exp_below {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) (i : Fin (ng + 1)) :
    D (t.exp u) i.succ = K.lift (D t i)

/-- **What `Tower.der` is.** `Tower.der` meets the specification of the derivatives of the
generators of a tower. -/
theorem Tower.der_spec : Tower.DerSpec (nc := nc) Tower.der where
  x_der := by
    rw [Tower.der_x, Monomial.tower_zero, Monomial.deriv, K.evalGen_spec.map_C]
    exact K.lift_spec.map_one
  log_der t a := by
    rw [Tower.der_log, Monomial.tower_zero, Monomial.deriv, K.evalGen_spec.map_C]
  exp_der t u := by
    rw [Tower.der_exp, Monomial.tower_zero, Monomial.deriv, K.evalGen_monomial, pow_one]
  log_below t a i := by
    rw [Tower.der_log, Monomial.tower_succ]
  exp_below t u i := by
    rw [Tower.der_exp, Monomial.tower_succ]

/-- **`Tower.der` is unique.** Derivatives that meet the specification are `Tower.der`: by
induction on the tower, the newest generator by `x_der`, `log_der` or `exp_der`, and those below
by `log_below` or `exp_below`. -/
theorem Tower.der_unique {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)}
    (h : Tower.DerSpec D) : ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der
  | _, .x => by
    funext i
    rw [Subsingleton.elim i 0, h.x_der, Tower.der_spec.x_der]
  | _, .log t a => by
    funext i
    induction i using Fin.cases with
    | zero => rw [h.log_der, Tower.der_spec.log_der, Tower.der_unique h t]
    | succ i => rw [h.log_below, Tower.der_spec.log_below, Tower.der_unique h t]
  | _, .exp t u => by
    funext i
    induction i using Fin.cases with
    | zero => rw [h.exp_der, Tower.der_spec.exp_der, Tower.der_unique h t]
    | succ i => rw [h.exp_below, Tower.der_spec.exp_below, Tower.der_unique h t]

/-- `Tower.der` is characterized by the specification. -/
theorem Tower.derSpec_iff {D : ∀ {ng : ℕ}, Tower nc ng → Fin ng → K (nc + ng)} :
    Tower.DerSpec D ↔ ∀ {ng : ℕ} (t : Tower nc ng), D t = t.der := by
  refine ⟨Tower.der_unique, fun h => ⟨?_, fun t a => ?_, fun t u => ?_, fun t a i => ?_,
    fun t u i => ?_⟩⟩ <;> simp only [h]
  exacts [Tower.der_spec.x_der, Tower.der_spec.log_der t a, Tower.der_spec.exp_der t u,
    Tower.der_spec.log_below t a i, Tower.der_spec.exp_below t u i]

variable [AlphaFits pα nc]

/-- The derivation of `t.log a` extends the one of `t`. -/
theorem Tower.der_log_lift {ng : ℕ} (t : Tower nc (ng + 1)) (a y : K (nc + (ng + 1))) :
    K.der (t.log a).der (K.lift y) = K.lift (K.der t.der y) := by
  rw [Tower.der_log]
  exact K.der_tower_lift _ _ y

/-- The derivation of `t.exp u` extends the one of `t`. -/
theorem Tower.der_exp_lift {ng : ℕ} (t : Tower nc (ng + 1)) (u y : K (nc + (ng + 1))) :
    K.der (t.exp u).der (K.lift y) = K.lift (K.der t.der y) := by
  rw [Tower.der_exp]
  exact K.der_tower_lift _ _ y

open Hex Polynomial in
/-- **The derivation of a tower in the model is the one of its generators**: through `K.val`,
`Tower.derivation` gives generator `i` the derivative `t.der i`. The programs and their proofs
work with `modelDer`. -/
theorem Tower.derivation_eq_modelDer (k : Type) [Field k] [Algebra (K nc) k] :
    ∀ {ng : ℕ} (t : Tower nc ng), t.derivation k = modelDer fun i => K.val k (t.der i)
  | _, .x => by
    rw [Tower.derivation, Tower.der_x, modelDer_tower]
    congr 1
    · ext x
      rw [modelDer_height_zero]
      rfl
    · change (1 : Model k 1) = algebraMap _ _ (polyVal k (DensePoly.C 1))
      rw [polyVal_C, map_one, C_1, map_one]
  | _, .log t a => by
    rw [Tower.derivation, Tower.der_log, modelDer_tower, ← Tower.derivation_eq_modelDer k t]
    congr 1
    change _ = algebraMap _ _ (polyVal k (DensePoly.C _))
    rw [polyVal_C, algebraMap_step_C, map_div₀ (K.val k), K.val_der,
      ← Tower.derivation_eq_modelDer k t]
  | _, .exp t u => by
    rw [Tower.derivation, Tower.der_exp, modelDer_tower, ← Tower.derivation_eq_modelDer k t]
    congr 1
    change _ = algebraMap _ _ (polyVal k (DensePoly.monomial 1 _))
    rw [polyVal_monomial, ← C_mul_X_eq_monomial, map_mul, algebraMap_step_C, K.val_der,
      ← Tower.derivation_eq_modelDer k t]

/-- Admissibility in terms of the derivatives of the generators. -/
theorem Tower.admissible_iff_modelDer (k : Type) [Field k] [Algebra (K nc) k] {ng : ℕ}
    (t : Tower nc ng) :
    Admissible k t ↔ ConstantsAre k (modelDer fun i => K.val k (t.der i)) := by
  rw [Admissible, Tower.derivation_eq_modelDer]

end SympyProofs.Calculus.RischExpLog
