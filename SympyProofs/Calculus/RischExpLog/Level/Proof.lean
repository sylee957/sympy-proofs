module

public import SympyProofs.Calculus.RischExpLog.Level.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Proof
public import SympyProofs.Calculus.RischExpLog.Admissible.Proof
public import SympyProofs.Calculus.RischExpLog.ParamRde.Proof
public import SympyProofs.Calculus.RischExpLog.Primitive.Proof
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Proof
public import SympyProofs.Calculus.RischExpLog.Tower.Proof

/-! The induction on the height: every level of an admissible tower meets its specification.

* **The base.** The constants meet the specification of the level below, with limited
  integration and the Risch equation from `solve`.
* **One step.** When the level below meets its specification and the step adds no constants,
  integration, `solve` and `logRelations` at the step meet theirs, by the theorems of each step.
  At `log a` the argument is nonzero, since `log 0` would add the constant `θ` with `θ′ = 0`.
* **The tower.** Soundness of integration needs nothing of the levels below: an answer has passed
  the check of its derivative. Completeness, `solve` and the check of admissibility follow from
  the specifications, by induction on the tower. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Derivatives

variable {nc n : ℕ}

theorem Tower.level_log (t : Tower nc (n + 1)) (a : K (nc + (n + 1))) :
    (t.log a).level = Level.step t.level.below t.der (.prim (K.der t.der a / a)) (some a) := by
  simp only [Tower.level, Tower.derArray_fn]

theorem Tower.level_exp (t : Tower nc (n + 1)) (u : K (nc + (n + 1))) :
    (t.exp u).level = Level.step t.level.below t.der (.hexp (K.der t.der u)) none := by
  simp only [Tower.level, Tower.derArray_fn]

theorem Tower.admissible_log (t : Tower nc (n + 1)) (a : K (nc + (n + 1))) :
    (t.log a).admissible =
      (t.admissible && stepAdmissible t.level.below (.prim (K.der t.der a / a))) := by
  simp only [Tower.admissible, Tower.derArray_fn]

theorem Tower.admissible_exp (t : Tower nc (n + 1)) (u : K (nc + (n + 1))) :
    (t.exp u).admissible =
      (t.admissible && stepAdmissible t.level.below (.hexp (K.der t.der u))) := by
  simp only [Tower.admissible, Tower.derArray_fn]

end Derivatives

section Spec

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

open Hex

/-- The specification of a level, in the model over `k` with the derivation of `v`: its oracles
meet the specification of the level below. -/
def Level.Spec (v : Fin n → K (nc + n)) (L : Level nc (nc + n)) : Prop := L.below.Spec k v

/-- The level of the constants meets its specification. -/
theorem Level.base_spec (w : Fin 0 → K nc) : (Level.base : Level nc nc).Spec k w :=
  Below.ofSolve_spec k w (constantsAre_height_zero k _) (fun f gs => solveBase_exact k w f gs)
    (fun h => (Below.base_spec k w).integrate_sound h)
    (fun h => (Below.base_spec k w).integrate_complete h)
    (fun h => (Below.base_spec k w).logRelations_sound h)
    (fun hp h => (Below.base_spec k w).logRelations_unique hp h)
    (fun hp hls h hu => (Below.base_spec k w).logRelations_complete hp hls h hu)

theorem Level.step_solve (B : Below nc (nc + n))
    (v : Fin n → K (nc + n))
    (m : Monomial (K (nc + n))) (arg : Option (K (nc + n))) :
    (Level.step B v m arg).solve = solveStep B v m := rfl

theorem Level.step_logRelations (B : Below nc (nc + n))
    (v : Fin n → K (nc + n))
    (m : Monomial (K (nc + n))) (arg : Option (K (nc + n))) :
    (Level.step B v m arg).logRelations = logRelationsStep B v m arg := by
  simp only [Level.step]

/-- An elementary answer at a step has passed the check of its derivative. -/
theorem Level.step_integrate_sound {B : Below nc (nc + n)}
    {v : Fin n → K (nc + n)} {m : Monomial (K (nc + n))} {arg : Option (K (nc + n))}
        {f : K (nc + (n + 1))}
    {e : Elementary (nc + (n + 1))} (h : (Level.step B v m arg).integrate f = .elementary e) :
    e.deriv (K.der (m.tower v)) = some f := by
  cases m with
  | prim w₀ => exact integratePrim_sound h
  | hexp w₀ => exact integrateHexp_sound h

/-- **One step.** When the level below meets its specification and the step is admissible, the
level after the step meets its specification: for `θ` primitive over the constants or a
logarithm, and for `θ = exp u`. -/
theorem Level.step_spec [IsAlgClosed k]
    {B : Below nc (nc + n)} {v : Fin n → K (nc + n)}
        (hB : B.Spec k v)
    {m : Monomial (K (nc + n))} {arg : Option (K (nc + n))}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hgen : LogGen k v B m arg)
    (hprim : ∀ w₀, m = .prim w₀ → n = 0 ∨ ∃ a : K (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a)
    (hexp : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀) :
    (Level.step B v m arg).Spec k (m.tower v) := by
  unfold Level.Spec Level.below
  rw [Level.step_solve, Level.step_logRelations]
  refine Below.ofSolve_spec k (m.tower v) hk (fun f gs => solveStep_exact k v m hB hk hexp f gs)
    (fun h => Level.step_integrate_sound h) ?_ (fun h => logRelationsStep_sound k v m hB h)
    (fun hp h => logRelationsStep_unique k v m hB hk hgen hp h)
    (fun hp hls h hu => logRelationsStep_complete k v m hB hk hgen hp hls h hu)
  intro g h
  cases m with
  | prim w₀ => exact integratePrim_nonelementary k hB hk (hprim w₀ rfl) h
  | hexp w₀ => exact integrateHexp_nonelementary k hB hk (hexp w₀ rfl) h

/-- An admissible logarithm has a nonzero argument: `log 0` has `θ′ = 0`, a new constant. -/
theorem log_arg_ne_zero {v : Fin n → K (nc + n)} {a : K (nc + n)}
    (hk : ConstantsAre k (modelDer fun i =>
      K.val k ((Monomial.prim (K.der v a / a)).tower v i))) : a ≠ 0 := by
  rintro rfl
  have hc := noNewConstants_of_admissible v (.prim (K.der v 0 / 0)) k hk
  have e : polyVal k (Monomial.prim (K.der v 0 / 0)).deriv = C (K.val k (K.der v 0 / 0)) :=
    polyVal_C k _
  change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
  rw [e] at hc
  apply prim_not_der hc 0
  rw [map_zero, div_zero, map_zero]

variable [IsAlgClosed k]

/-- **The induction.** Every level of an admissible tower meets its specification: the level
below does, and an admissible step adds no constants. At `log a` the argument is nonzero. -/
theorem Tower.level_spec : ∀ {n : ℕ} (t : Tower nc n), Admissible k t → t.level.Spec k t.der
  | _, .x, hk => by
    rw [Tower.admissible_iff_modelDer] at hk
    rw [Tower.der_x] at hk ⊢
    exact Level.step_spec k (Level.base_spec k Fin.elim0) hk
      (fun p ls => Below.base_logExact k Fin.elim0 p ls) (fun _ _ => Or.inl rfl)
      (fun _ h => by cases h)
  | _, .log t a, hk => by
    rw [Tower.admissible_iff_modelDer] at hk
    rw [Tower.der_log] at hk
    have hL := Tower.level_spec t ((Tower.admissible_iff_modelDer k t).mpr
      (constantsAre_of_admissible t.der (.prim (K.der t.der a / a)) k hk))
    have ha : a ≠ 0 := log_arg_ne_zero k hk
    rw [Tower.level_log, Tower.der_log]
    refine Level.step_spec k hL hk ⟨ha, by rw [div_mul_cancel₀ _ ha]⟩ (fun w₀ hw₀ => ?_)
      (fun w₀ hw₀ => by cases hw₀)
    simp only [Monomial.prim.injEq] at hw₀
    exact Or.inr ⟨a, ha, by rw [← hw₀, div_mul_cancel₀ _ ha]⟩
  | _, .exp t u, hk => by
    rw [Tower.admissible_iff_modelDer] at hk
    rw [Tower.der_exp] at hk
    have hL := Tower.level_spec t ((Tower.admissible_iff_modelDer k t).mpr
      (constantsAre_of_admissible t.der (.hexp (K.der t.der u)) k hk))
    rw [Tower.level_exp, Tower.der_exp]
    exact Level.step_spec k hL hk ⟨u, rfl⟩ (fun w₀ hw₀ => by cases hw₀)
      (fun w₀ hw₀ => ⟨u, Monomial.hexp.inj hw₀⟩)

end Spec

section Tower

variable {nc n : ℕ}

/-- An elementary answer in a tower has passed the check of its derivative, whatever the tower. -/
theorem Tower.integrate_check :
    ∀ {n : ℕ} (t : Tower nc n) {f : K (nc + n)} {e : Elementary (nc + n)},
      t.integrate f = .elementary e → e.deriv (K.der t.der) = some f
  | _, .x, _, _, h => by
    simp only [Tower.integrate, Tower.level, Level.x] at h
    rw [Tower.der_x]
    exact Level.step_integrate_sound h
  | _, .log _ _, _, _, h => by
    simp only [Tower.integrate, Tower.level_log] at h
    rw [Tower.der_log]
    exact Level.step_integrate_sound h
  | _, .exp _ _, _, _, h => by
    simp only [Tower.integrate, Tower.level_exp] at h
    rw [Tower.der_exp]
    exact Level.step_integrate_sound h

variable (k : Type) [Field k] [Algebra (K nc) k] [IsAlgClosed k]

/-- **`integrate_sound`.** In an admissible tower over an algebraically closed `k`, an elementary
answer `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is an antiderivative: with `α` over the roots of each
`Rⱼ`, all in `k`, its derivative is the integrand, and no `Sⱼ(α)` vanishes. -/
theorem Tower.integrate_sound (t : Tower nc n) (hk : Admissible k t)
    {f : K (nc + n)} {e : Elementary (nc + n)} (h : t.integrate f = .elementary e) :
    K.val k f = t.derivation k (K.val k e.rational) +
        (e.logs.map fun l => logSumAt k t.der l.1 l.2).sum ∧
      ∀ l ∈ e.logs, ∀ β ∈ (zVal k l.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k l.2).eval β ≠ 0 := by
  rw [Tower.derivation_eq_modelDer]
  exact Elementary.deriv_spec k t.der ((Tower.admissible_iff_modelDer k t).mp hk)
    (Tower.integrate_check t h)

/-- In an admissible tower over an algebraically closed `k`, an elementary answer is a Liouville
form of the integrand. -/
theorem Tower.integrate_hasLiouvilleForm (t : Tower nc n) (hk : Admissible k t)
    {f : K (nc + n)}
    {e : Elementary (nc + n)} (h : t.integrate f = .elementary e) :
    HasLiouvilleForm (t.derivation k) (K.val k f) := by
  rw [Tower.derivation_eq_modelDer]
  exact Elementary.hasLiouvilleForm k t.der ((Tower.admissible_iff_modelDer k t).mp hk)
    (Tower.integrate_check t h)

/-- **`integrate_complete`.** In an admissible tower over an algebraically closed `k`,
`nonelementary` means that the integrand has no Liouville form in the model. -/
theorem Tower.integrate_complete (t : Tower nc n) (hk : Admissible k t) {f : K (nc + n)}
    (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (t.derivation k) (K.val k f) := by
  rw [Tower.derivation_eq_modelDer]
  exact (Tower.level_spec k t hk).integrate_complete h

/-- **`solve_spec`.** In an admissible tower over an algebraically closed `k`, `solve` describes
exactly the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
theorem Tower.solve_spec (t : Tower nc n) (hk : Admissible k t) (f : K (nc + n))
    (gs : List (K (nc + n))) : (t.solve f gs).Exact k t.der f gs :=
  (Tower.level_spec k t hk).solve_exact f gs

/-- One step of the check, for the monomial `m` of the newest generator over `t`: when the check
of `t` is exact, so is the check of the step. -/
theorem admissible_and_iff {t : Tower nc (n + 1)} (m : Monomial (K (nc + (n + 1))))
    (hm : ∀ w₀, m = .hexp w₀ → ∃ u, K.der t.der u = w₀)
    (ht : t.admissible = true ↔ Admissible k t) :
    (t.admissible && stepAdmissible t.level.below m) = true ↔
      ConstantsAre k (modelDer fun i => K.val k (n := n + 1 + 1) (m.tower t.der i)) := by
  have hstep : ∀ hk1 : Admissible k t, stepAdmissible t.level.below m = true ↔
      ConstantsAre k (modelDer fun i => K.val k (n := n + 1 + 1) (m.tower t.der i)) :=
    fun hk1 => stepAdmissible_iff k t.der m (Tower.level_spec k t hk1)
      ((Tower.admissible_iff_modelDer k t).mp hk1) hm
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact (hstep (ht.mp h1)).mp h2
  · intro hk
    have hk1 := (Tower.admissible_iff_modelDer k t).mpr (constantsAre_of_admissible t.der m k hk)
    exact ⟨ht.mpr hk1, (hstep hk1).mpr hk⟩

/-- **The check of a tower.** A tower is admissible over an algebraically closed `k`, its
constants exactly `k`, exactly when no step adds constants by its check from the level below. -/
theorem Tower.admissible_iff : ∀ {n : ℕ} (t : Tower nc n), t.admissible = true
    ↔ Admissible k t
  | _, .x => by
    rw [Tower.admissible_iff_modelDer]
    rw [Tower.der_x]
    exact stepAdmissible_iff k Fin.elim0 (.prim 1) (Level.base_spec k Fin.elim0)
      (constantsAre_height_zero k _) (fun _ h => by cases h)
  | _, .log t a => by
    rw [Tower.admissible_iff_modelDer]
    rw [Tower.admissible_log, Tower.der_log]
    exact admissible_and_iff k _ (fun _ h => by cases h) (Tower.admissible_iff t)
  | _, .exp t u => by
    rw [Tower.admissible_iff_modelDer]
    rw [Tower.admissible_exp, Tower.der_exp]
    exact admissible_and_iff k _ (fun _ h => ⟨u, Monomial.hexp.inj h⟩) (Tower.admissible_iff t)

/-- `x` over the constants is admissible: `y′ = 1` has no solution at the constants. -/
theorem Tower.admissible_x : Admissible k (Tower.x : Tower nc 1) := by
  refine (Tower.admissible_iff k Tower.x).mp ?_
  change stepAdmissible (Level.base : Level nc nc).below (.prim 1) = true
  simp only [stepAdmissible, Option.isNone_iff_eq_none]
  cases hr : (Level.base : Level nc nc).below.risch 0 1 with
  | none => rfl
  | some y =>
    exfalso
    have h := (Level.base_spec k Fin.elim0).risch_sound hr
    rw [K.der_height_zero, zero_mul, zero_add] at h
    exact zero_ne_one h

end Tower

end SympyProofs.Calculus.RischExpLog
