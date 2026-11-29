module

public import SympyProofs.Calculus.RischExpLog.Level.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Proof
public import SympyProofs.Calculus.RischExpLog.Admissible.Proof
public import SympyProofs.Calculus.RischExpLog.ParamRde.Proof
public import SympyProofs.Calculus.RischExpLog.Primitive.Proof
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Proof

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

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (i : Fin m) (d : α) :
    (Array.ofFn f).getD i d = f i := by
  simp [Array.getD]

/-- `derArray` holds the derivatives of the generators. -/
theorem Tower.derArray_getD : ∀ {n : ℕ} (t : Tower R nc n) (i : Fin n),
    t.derArray.getD i 0 = t.der i
  | _, .x, i => by
    rw [Tower.derArray, getD_ofFn]
    rfl
  | _, .step t g, i => by
    have h : (fun i : Fin _ => t.derArray.getD i 0) = t.der := funext (Tower.derArray_getD t)
    simp only [Tower.derArray]
    rw [h, getD_ofFn]
    rfl

theorem Tower.derArray_fn (t : Tower R nc n) : (fun i : Fin n => t.derArray.getD i 0) = t.der :=
  funext (Tower.derArray_getD t)

theorem stepLevel_eq [RationalRelations (K R nc)] (t : Tower R nc (n + 1))
    (g : Gen (K R (nc + (n + 1))))
    (L : Level R nc (nc + (n + 1))) :
    stepLevel t g L = Level.step L.below t.der (g.monomial t.der) g.arg := by
  simp only [stepLevel, Tower.derArray_fn]

theorem Tower.admissible_step [RationalRelations (K R nc)] (t : Tower R nc (n + 1))
    (g : Gen (K R (nc + (n + 1)))) : (Tower.step t g).admissible =
      (t.admissible && stepAdmissible t.level.below (g.monomial t.der)) := by
  simp only [Tower.admissible, Tower.derArray_fn]

end Derivatives

section Spec

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

/-- The specification of a level, in the model over `k` with the derivation of `v`: its oracles
meet the specification of the level below. -/
def Level.Spec (v : Fin n → K R (nc + n)) (L : Level R nc (nc + n)) : Prop := L.below.Spec k v

/-- The level of the constants meets its specification. -/
theorem Level.base_spec [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (w : Fin 0 → K R nc) : (Level.base : Level R nc nc).Spec k w :=
  Below.ofSolve_spec k w (constantsAre_height_zero k _) (fun f gs => solveBase_exact k w f gs)
    (fun h => (Below.base_spec k w).integrate_sound h)
    (fun h => (Below.base_spec k w).integrate_complete h)
    (fun h => (Below.base_spec k w).logRelations_sound h)
    (fun hp h => (Below.base_spec k w).logRelations_unique hp h)
    (fun hp hls h hu => (Below.base_spec k w).logRelations_complete hp hls h hu)

omit [Field k] [Algebra (K R nc) k] in
theorem Level.step_solve [RationalRelations (K R nc)] (B : Below R nc (nc + n))
    (v : Fin n → K R (nc + n))
    (m : Monomial (K R (nc + n))) (arg : Option (K R (nc + n))) :
    (Level.step B v m arg).solve = solveStep B v m := rfl

omit [Field k] [Algebra (K R nc) k] in
theorem Level.step_logRelations [RationalRelations (K R nc)] (B : Below R nc (nc + n))
    (v : Fin n → K R (nc + n))
    (m : Monomial (K R (nc + n))) (arg : Option (K R (nc + n))) :
    (Level.step B v m arg).logRelations = logRelationsStep B v m arg := by
  simp only [Level.step]

/-- An elementary answer at a step has passed the check of its derivative. -/
theorem Level.step_integrate_sound [RationalRelations (K R nc)] {B : Below R nc (nc + n)}
    {v : Fin n → K R (nc + n)} {m : Monomial (K R (nc + n))} {arg : Option (K R (nc + n))}
        {f : K R (nc + (n + 1))}
    {e : Elementary R (nc + (n + 1))} (h : (Level.step B v m arg).integrate f = .elementary e) :
    e.deriv (K.der (m.tower v)) = some f := by
  cases m with
  | prim w₀ => exact integratePrim_sound h
  | hexp w₀ => exact integrateHexp_sound h

/-- **One step.** When the level below meets its specification and the step is admissible, the
level after the step meets its specification: for `θ` primitive over the constants or a
logarithm, and for `θ = exp u`. -/
theorem Level.step_spec [IsAlgClosed k] [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} {v : Fin n → K R (nc + n)}
        (hB : B.Spec k v)
    {m : Monomial (K R (nc + n))} {arg : Option (K R (nc + n))}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hgen : LogGen k v B m arg)
    (hprim : ∀ w₀, m = .prim w₀ → n = 0 ∨ ∃ a : K R (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a)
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
theorem log_arg_ne_zero {v : Fin n → K R (nc + n)} {a : K R (nc + n)}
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

theorem Gen.hexp_of_monomial (v : Fin n → K R (nc + n)) (g : Gen (K R (nc + n))) :
    ∀ w₀, g.monomial v = .hexp w₀ → ∃ u, K.der v u = w₀ := by
  intro w₀ h
  cases g with
  | log a => cases h
  | exp u =>
    simp only [Gen.monomial, Monomial.hexp.injEq] at h
    exact ⟨u, h⟩

variable [IsAlgClosed k] [CharZero R] [RationalRelations (K R nc)]
  [LawfulRationalRelations (K R nc)]

/-- **`stepLevel_spec`.** If a level meets its specification, so does the level after one
admissible step. -/
theorem stepLevel_spec {t : Tower R nc (n + 1)} {g : Gen (K R (nc + (n + 1)))}
    {L : Level R nc (nc + (n + 1))}
    (hL : L.Spec k t.der)
    (hk : ConstantsAre k (modelDer fun i => K.val k ((Tower.step t g).der i))) :
    (stepLevel t g L).Spec k (Tower.step t g).der := by
  rw [stepLevel_eq]
  cases g with
  | log a =>
    have ha : a ≠ 0 := log_arg_ne_zero k hk
    refine Level.step_spec k hL hk ⟨ha, by rw [div_mul_cancel₀ _ ha]⟩ (fun w₀ hw₀ => ?_)
      (fun w₀ hw₀ => by cases hw₀)
    simp only [Gen.monomial, Monomial.prim.injEq] at hw₀
    exact Or.inr ⟨a, ha, by rw [← hw₀, div_mul_cancel₀ _ ha]⟩
  | exp u =>
    exact Level.step_spec k hL hk ⟨u, rfl⟩ (fun w₀ hw₀ => by cases hw₀)
      (Gen.hexp_of_monomial t.der (.exp u))

/-- **The induction.** Every level of an admissible tower meets its specification. -/
theorem Tower.level_spec : ∀ {n : ℕ} (t : Tower R nc n), Admissible k t.der → t.level.Spec k t.der
  | _, .x, hk => Level.step_spec k (Level.base_spec k Fin.elim0) hk
      (fun p ls => Below.base_logExact k Fin.elim0 p ls) (fun _ _ => Or.inl rfl)
      (fun _ h => by cases h)
  | _, .step t g, hk => stepLevel_spec k
      (Tower.level_spec t (constantsAre_of_admissible t.der (g.monomial t.der) k hk)) hk

end Spec

section Tower

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- An elementary answer in a tower has passed the check of its derivative, whatever the tower. -/
theorem Tower.integrate_check [RationalRelations (K R nc)] :
    ∀ {n : ℕ} (t : Tower R nc n) {f : K R (nc + n)} {e : Elementary R (nc + n)},
      t.integrate f = .elementary e → e.deriv (K.der t.der) = some f
  | _, .x, _, _, h => Level.step_integrate_sound h
  | _, .step _ _, _, _, h => by
    simp only [Tower.integrate, Tower.level, stepLevel_eq] at h
    exact Level.step_integrate_sound h

variable (k : Type) [Field k] [Algebra (K R nc) k] [IsAlgClosed k] [CharZero R]
  [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

omit [CharZero R] [LawfulRationalRelations (K R nc)] in
/-- **`integrate_sound`.** In an admissible tower over an algebraically closed `k`, an elementary
answer `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is an antiderivative: with `α` over the roots of each
`Rⱼ`, all in `k`, its derivative is the integrand, and no `Sⱼ(α)` vanishes. -/
theorem Tower.integrate_sound (t : Tower R nc n) (hk : Admissible k t.der)
    {f : K R (nc + n)} {e : Elementary R (nc + n)} (h : t.integrate f = .elementary e) :
    K.val k f = modelDer (fun i => K.val k (t.der i)) (K.val k e.rational) +
        (e.logs.map fun l => logSumAt k t.der l.1 l.2).sum ∧
      ∀ l ∈ e.logs, ∀ β ∈ (zVal k l.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k l.2).eval β ≠ 0 :=
  Elementary.deriv_spec k t.der hk (Tower.integrate_check t h)

omit [CharZero R] [LawfulRationalRelations (K R nc)] in
/-- In an admissible tower over an algebraically closed `k`, an elementary answer is a Liouville
form of the integrand. -/
theorem Tower.integrate_hasLiouvilleForm (t : Tower R nc n) (hk : Admissible k t.der)
    {f : K R (nc + n)}
    {e : Elementary R (nc + n)} (h : t.integrate f = .elementary e) :
    HasLiouvilleForm (modelDer fun i => K.val k (t.der i)) (K.val k f) :=
  Elementary.hasLiouvilleForm k t.der hk (Tower.integrate_check t h)

/-- **`integrate_complete`.** In an admissible tower over an algebraically closed `k`,
`nonelementary` means that the integrand has no Liouville form in the model. -/
theorem Tower.integrate_complete (t : Tower R nc n) (hk : Admissible k t.der) {f : K R (nc + n)}
    (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (t.der i)) (K.val k f) :=
  (Tower.level_spec k t hk).integrate_complete h

/-- **`solve_spec`.** In an admissible tower over an algebraically closed `k`, `solve` describes
exactly the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
theorem Tower.solve_spec (t : Tower R nc n) (hk : Admissible k t.der) (f : K R (nc + n))
    (gs : List (K R (nc + n))) : (t.solve f gs).Exact k t.der f gs :=
  (Tower.level_spec k t hk).solve_exact f gs

/-- **The check of a tower.** A tower is admissible over an algebraically closed `k`, its
constants exactly `k`, exactly when no step adds constants by its check from the level below. -/
theorem Tower.admissible_iff : ∀ {n : ℕ} (t : Tower R nc n), t.admissible = true
    ↔ Admissible k t.der
  | _, .x => stepAdmissible_iff k Fin.elim0 (.prim 1) (Level.base_spec k Fin.elim0)
      (constantsAre_height_zero k _) (fun _ h => by cases h)
  | _, .step t g => by
    have hstep : ∀ hk1 : Admissible k t.der,
        stepAdmissible t.level.below (g.monomial t.der) = true ↔
          Admissible k (Tower.step t g).der := fun hk1 =>
      stepAdmissible_iff k t.der (g.monomial t.der) (Tower.level_spec k t hk1) hk1
        (Gen.hexp_of_monomial t.der g)
    simp only [Tower.admissible_step, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact (hstep ((Tower.admissible_iff t).mp h1)).mp h2
    · intro hk
      have hk1 := constantsAre_of_admissible t.der (g.monomial t.der) k hk
      exact ⟨(Tower.admissible_iff t).mpr hk1, (hstep hk1).mpr hk⟩

/-- `x` over the constants is admissible: `y′ = 1` has no solution at the constants. -/
theorem Tower.admissible_x : Admissible k (Tower.x : Tower R nc 1).der := by
  refine (Tower.admissible_iff k Tower.x).mp ?_
  change stepAdmissible (Level.base : Level R nc nc).below (.prim 1) = true
  simp only [stepAdmissible, Option.isNone_iff_eq_none]
  cases hr : (Level.base : Level R nc nc).below.risch 0 1 with
  | none => rfl
  | some y =>
    exfalso
    have h := (Level.base_spec k Fin.elim0).risch_sound hr
    rw [K.der_height_zero, zero_mul, zero_add] at h
    exact zero_ne_one h

end Tower

end SympyProofs.Calculus.RischExpLog
