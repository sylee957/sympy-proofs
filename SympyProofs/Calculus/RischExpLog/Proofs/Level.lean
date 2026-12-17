module

public import SympyProofs.Calculus.RischExpLog.Programs.Level
public import SympyProofs.Calculus.RischExpLog.Proofs.Denominator
public import SympyProofs.Calculus.RischExpLog.Proofs.Integrate
public import SympyProofs.Calculus.RischExpLog.Proofs.LogRecursion
public import SympyProofs.Calculus.RischExpLog.Proofs.Model
public import SympyProofs.Calculus.RischExpLog.Proofs.Risch

/-! The check of a step decides whether it adds constants, and every level of an admissible tower
meets its specification. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! The check of a step is equivalent to no new constants, when the constants below are `k`.

* **Primitive `θ′ = w`.** When `w` is not a derivative, a polynomial `p` of degree `N ≥ 1` has
  `D p ≠ 0`: its top coefficient would be a constant `c`, and the next coefficient would give
  `D p_{N−1} + N c w = 0`. So every nonconstant irreducible is normal, a constant has no pole, and
  it is a polynomial `p` with `D p = 0`, that is an element of `F`. Conversely `θ − y` is a new
  constant when `D y = w`.
* **Hyperexponential `θ′ = w θ`.** When only `λ = 0` makes `λ w` a logarithmic derivative, a
  monic `P` of degree `N ≥ 1` with `P(0) ≠ 0` dividing `D P` would have `D P = N w P`, so
  `D p₀ = N w p₀` for its coefficient `p₀`. So such a `P` is normal, and a constant is a Laurent
  polynomial `Σᵢ cᵢ θⁱ` with `D cᵢ + i w cᵢ = 0`, so only `c₀` is nonzero. Conversely `θ^λ / z` is a
  new constant when `D z = λ w z`.
* **The check.** The specification of the level below reads both conditions off the Risch
  equation `y′ = w` and off `logRelations ⟨0, [w], [], [[]]⟩`, a well-formed problem since
  `w = u′` at `exp u`. -/

section AdmissiblePart

open Polynomial

section Abstract

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

/-- For a primitive `θ′ = w` with `w` not a derivative, a polynomial with `D p = 0` is constant:
its top coefficient is a constant `c`, and the next one gives `D p_{N−1} + N c w = 0`. -/
theorem prim_natDegree_eq_zero (hw : ∀ y : F, D y ≠ w) {p : F[X]}
    (h : polyDelta D (C w) p = 0) : p.natDegree = 0 := by
  by_contra hne
  set N := p.natDegree with hNdef
  have hN : 0 < N := Nat.pos_of_ne_zero hne
  have hp0 : p ≠ 0 := fun h0 => hne (by rw [hNdef, h0, natDegree_zero])
  have hpN : p.coeff N ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hcoeff : ∀ i, D (p.coeff i) + p.coeff (i + 1) * (i + 1) * w = 0 := fun i => by
    rw [← coeff_polyDelta_prim, h, coeff_zero]
  have cN := hcoeff N
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self N), zero_mul, zero_mul, add_zero] at cN
  have cN1 := hcoeff (N - 1)
  rw [Nat.sub_add_cancel hN] at cN1
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hMc : ((N - 1 : ℕ) : F) + 1 = N := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]
  rw [hMc] at cN1
  have hDM : D ((N : F) * p.coeff N) = 0 := by
    rw [Derivation.leibniz, cN, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
  apply hw (-(p.coeff (N - 1)) / ((N : F) * p.coeff N))
  rw [Derivation.leibniz_div_const _ _ _ hDM, map_neg, smul_eq_mul]
  field_simp
  linear_combination -cN1

/-- For a primitive `θ′ = w` with `w` not a derivative, every nonconstant polynomial is normal. -/
theorem prim_normal_of_not_der (hw : ∀ y : F, D y ≠ w) {P : F[X]} (hP : 0 < P.natDegree) :
    ¬ P ∣ polyDelta D (C w) P := by
  intro h
  obtain ⟨Q, hQm, hQd, -, hQ⟩ := dvd_delta_monic D (C w) (ne_zero_of_natDegree_gt hP) h
  have h0 := eq_zero_of_dvd_of_degree_lt hQ (degree_polyDelta_prim_lt D w hQm)
  have := prim_natDegree_eq_zero hw h0
  omega

/-- For a primitive `θ′ = w` with `w` not a derivative below, `F(θ)` has no new constants. -/
theorem noNewConstants_prim (hw : ∀ y : F, D y ≠ w) :
    NoNewConstants F (stepDer D (algebraMap F[X] L (C w))) := by
  intro x hx
  have hD := stepDer_algebraMap_delta (L := L) D (C w)
  obtain ⟨p, rfl⟩ := exists_eq_algebraMap (L := L) fun P hP =>
    integralAt_of_mul_der hD hP (prim_normal_of_not_der hw
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)))
      (by rw [hx, mul_zero]; exact IntegralAt.zero hP.prime)
  rw [hD] at hx
  have hp := prim_natDegree_eq_zero hw
    (IsFractionRing.injective F[X] L (hx.trans (map_zero _).symm))
  exact ⟨p.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hp]⟩

/-- For `θ′ = w θ` with only `λ = 0` making `λ w` a logarithmic derivative, every nonconstant `P`
with `P(0) ≠ 0` is normal. -/
theorem hexp_normal_of_unique (hu : ∀ j : ℤ, IsLogDeriv D ((j : F) * w) → j = 0) {P : F[X]}
    (hP : 0 < P.natDegree) (h0 : P.coeff 0 ≠ 0) : ¬ P ∣ polyDelta D (C w * X) P := by
  intro h
  obtain ⟨Q, hQm, hQd, hQ0, hQ⟩ := dvd_delta_monic D (C w * X) (ne_zero_of_natDegree_gt hP) h
  rw [← hQd] at hP
  replace h0 : Q.coeff 0 ≠ 0 := fun e => h0 (hQ0.mp e)
  have hdvd : Q ∣ polyDelta D (C w * X) Q - C (Q.natDegree * w) * Q :=
    dvd_sub hQ (dvd_mul_left _ _)
  have heq := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd
    (degree_polyDelta_hexp_sub_lt D w hQm))
  have hcoeff : D (Q.coeff 0) = Q.natDegree * w * Q.coeff 0 := by
    have := congrArg (fun p => p.coeff 0) heq
    simp only [coeff_polyDelta_hexp, coeff_C_mul] at this
    simpa using this
  have hj := hu Q.natDegree ⟨Q.coeff 0, h0, by rw [hcoeff]; push_cast; ring⟩
  omega

/-- For `θ′ = w θ` with only `λ = 0` making `λ w` a logarithmic derivative below, `F(θ)` has no
new constants: a constant is a Laurent polynomial `Σᵢ cᵢ θⁱ` with `D cᵢ + i w cᵢ = 0`. -/
theorem noNewConstants_hexp (hu : ∀ j : ℤ, IsLogDeriv D ((j : F) * w) → j = 0) :
    NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))) := by
  intro x hx
  have hD := stepDer_algebraMap_delta (L := L) D (C w * X)
  obtain ⟨s, e, rfl⟩ := exists_eq_div_X_pow (L := L) fun P hP hX =>
    integralAt_of_mul_der hD hP (hexp_normal_of_unique hu
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP))
      fun h0 => hX (X_dvd_iff.mpr h0)) (by rw [hx, mul_zero]; exact IntegralAt.zero hP.prime)
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hDs : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ e) =
      algebraMap F[X] L (polyDelta D (C w * X) s - C (e * w) * s) /
        algebraMap F[X] L X ^ e := by
    rw [der_div, ← map_pow, hD, hD, polyDelta_hexp_X_pow]
    simp only [map_sub, map_mul, map_pow]
    field_simp
  rw [hDs, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hX)] at hx
  have hs := IsFractionRing.injective F[X] L (hx.trans (map_zero _).symm)
  have hcoeff : ∀ i, D (s.coeff i) = (((e : ℤ) - i : ℤ) : F) * w * s.coeff i := fun i => by
    have := congrArg (·.coeff i) hs
    simp only [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul, coeff_zero] at this
    push_cast
    linear_combination this
  have hse : ∀ i, i ≠ e → s.coeff i = 0 := by
    intro i hi
    by_contra hne
    have := hu ((e : ℤ) - i) ⟨s.coeff i, hne, hcoeff i⟩
    omega
  refine ⟨s.coeff e, ?_⟩
  have hs' : s = C (s.coeff e) * X ^ e := by
    ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact hse i h
  conv_lhs => rw [hs']
  rw [map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hX)]

end Abstract

section Model

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex

/-- With the constants `k` below, the step has the constants `k` exactly when it adds none. -/
theorem constantsAre_tower_iff (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i))) :
    ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) ↔
      NoNewConstants (Model k n) (stepDer (modelDer fun i => K.val k (v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k m.deriv))) := by
  constructor
  · exact noNewConstants_of_admissible v m k
  · intro hc x hx
    rw [modelDer_tower v m k] at hx
    obtain ⟨a, rfl⟩ := hc x hx
    rw [stepDer_C] at hx
    have ha : modelDer (fun i => K.val k (v i)) a = 0 :=
      C_injective (IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
        (by rw [hx, C_0, map_zero]))
    obtain ⟨c, rfl⟩ := hk0 a ha
    exact ⟨c, algebraMap_const k c⟩

end Model

section Check

variable
  {nc : ℕ} {n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex

/-- **The check of a step.** When the constants below are `k` and the level below meets its
specification, the step adds no constants exactly when `stepAdmissible` passes: for a primitive
`θ′ = w`, exactly when `w` is not a derivative below, and for `θ = exp u`, exactly when only
`λ = 0` makes `λ u′` a logarithmic derivative below. -/
theorem stepAdmissible_iff {B : Level nc (nc + n)} (hB : B.Spec k v)
    (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀) :
    stepAdmissible B m = true ↔ ConstantsAre k (modelDer fun i => K.val k (n := n + 1)
        (m.tower v i)) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  rw [constantsAre_tower_iff k v m hk0]
  cases m with
  | prim w₀ =>
    have e : polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) := polyVal_C k w₀
    rw [e]
    simp only [stepAdmissible, Option.isNone_iff_eq_none]
    constructor
    · intro hr
      exact noNewConstants_prim fun y hy =>
        hB.risch_complete hr y (by rw [map_zero, zero_mul, add_zero, hy])
    · intro hc
      cases hr : B.risch 0 w₀ with
      | none => rfl
      | some y =>
        exfalso
        have h := hB.risch_sound hr
        rw [zero_mul, add_zero] at h
        exact prim_not_der hc (K.val k y) (by rw [← K.val_der, h])
  | hexp w₀ =>
    obtain ⟨u, hu⟩ := hw w₀ rfl
    have hwf := LogProblem.wellFormed_single v (0 : K (nc + n)) (w := w₀) ⟨u, hu⟩
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    rw [e]
    have hval : ∀ j : ℤ, (⟨0, [w₀], [], [[]]⟩ : LogProblem nc (nc + n)).value k [j] =
        (j : Model k n) * K.val k w₀ := fun j => by
      simp [LogProblem.value]
    simp only [stepAdmissible, beq_iff_eq]
    constructor
    · intro h
      refine noNewConstants_hexp fun j hj => ?_
      have := hB.logRelations_unique hwf h [j] rfl (by rw [hval]; exact hj)
      simpa using this
    · intro hc
      refine hB.logRelations_complete hwf rfl (by rw [hval]; simpa using isLogDeriv_zero _)
        fun ms hms h => ?_
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hms
      rw [hval] at h
      have hj := hexp_isLogDeriv_unique hc (x := 0) (μ₁ := j) (μ₂ := 0)
        (by rwa [zero_add]) (by simpa using isLogDeriv_zero _)
      rw [hj]

end Check

end AdmissiblePart

/-! The induction on the height: every level of an admissible tower meets its specification.

* **The base.** The constants meet the specification of the level below, with limited
  integration and the Risch equation from `solve`.
* **One step.** When the level below meets its specification and the step adds no constants,
  integration, `solve` and `logRelations` at the step meet theirs, by the theorems of each step.
  At `log a` the argument is nonzero, since `log 0` would add the constant `θ` with `θ′ = 0`.
* **The tower.** An answer of integration has passed the check of its derivative, whatever the
  tower (`Tower.integrate_check`). Completeness, `solve` and the check of admissibility follow
  from the specifications, by induction on the tower. The theorems of the integrator, stated
  from these, are in `Proofs/Main`. -/

section LevelPart

open Polynomial

section Derivatives

variable {nc n : ℕ}

theorem Tower.level_log (t : Tower nc (n + 1)) (a : K (nc + (n + 1))) :
    (t.log a).level = Level.step t.level t.der (.prim (K.der t.der a / a)) (some a) := by
  simp only [Tower.level, Tower.derArray_fn]

theorem Tower.level_exp (t : Tower nc (n + 1)) (u : K (nc + (n + 1))) :
    (t.exp u).level = Level.step t.level t.der (.hexp (K.der t.der u)) none := by
  simp only [Tower.level, Tower.derArray_fn]

theorem Tower.admissible_log (t : Tower nc (n + 1)) (a : K (nc + (n + 1))) :
    (t.log a).admissible =
      (t.admissible && stepAdmissible t.level (.prim (K.der t.der a / a))) := by
  simp only [Tower.admissible, Tower.derArray_fn]

theorem Tower.admissible_exp (t : Tower nc (n + 1)) (u : K (nc + (n + 1))) :
    (t.exp u).admissible =
      (t.admissible && stepAdmissible t.level (.hexp (K.der t.der u))) := by
  simp only [Tower.admissible, Tower.derArray_fn]

end Derivatives

section Spec

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

open Hex

theorem Level.step_solve (B : Level nc (nc + n))
    (v : Fin n → K (nc + n))
    (m : Monomial (K (nc + n))) (arg : Option (K (nc + n))) :
    (Level.step B v m arg).solve = solveStep B v m := rfl

theorem Level.step_logRelations (B : Level nc (nc + n))
    (v : Fin n → K (nc + n))
    (m : Monomial (K (nc + n))) (arg : Option (K (nc + n))) :
    (Level.step B v m arg).logRelations = logRelationsStep B v m arg := by
  simp only [Level.step]

variable [AlphaFits pα nc]

/-- **One step.** When the level below meets its specification and the step is admissible, the
level after the step meets its specification: for `θ` primitive over the constants or a
logarithm, and for `θ = exp u`. -/
theorem Level.step_spec [IsAlgClosed k]
    {B : Level nc (nc + n)} {v : Fin n → K (nc + n)}
        (hB : B.Spec k v)
    {m : Monomial (K (nc + n))} {arg : Option (K (nc + n))}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hgen : LogGen k v B m arg)
    (hm : StepGen v m) : (Level.step B v m arg).Spec k (m.tower v) where
  constants := hk
  integrate_sound h := integrateStep_sound h
  integrate_complete h := integrateStep_nonelementary k hB hk hm h
  solve_exact f gs := by
    rw [Level.step_solve]
    exact solveStep_exact k v m hB hk (fun w₀ hw₀ => by subst hw₀; exact hm) f gs
  logRelations_sound h := by
    rw [Level.step_logRelations] at h
    exact logRelationsStep_sound k v m hB h
  logRelations_unique hp h := by
    rw [Level.step_logRelations] at h
    exact logRelationsStep_unique k v m hB hk hgen hp h
  logRelations_complete hp hls h hu := by
    rw [Level.step_logRelations]
    exact logRelationsStep_complete k v m hB hk hgen hp hls h hu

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
      (fun p ls => Level.base_logExact k Fin.elim0 p ls) (Or.inl rfl)
  | _, .log t a, hk => by
    rw [Tower.admissible_iff_modelDer] at hk
    rw [Tower.der_log] at hk
    have hL := Tower.level_spec t ((Tower.admissible_iff_modelDer k t).mpr
      (constantsAre_of_admissible t.der (.prim (K.der t.der a / a)) k hk))
    have ha : a ≠ 0 := log_arg_ne_zero k hk
    rw [Tower.level_log, Tower.der_log]
    have hda : K.der t.der a = K.der t.der a / a * a := (div_mul_cancel₀ _ ha).symm
    exact Level.step_spec k hL hk ⟨ha, hda⟩ (Or.inr ⟨a, ha, hda⟩)
  | _, .exp t u, hk => by
    rw [Tower.admissible_iff_modelDer] at hk
    rw [Tower.der_exp] at hk
    have hL := Tower.level_spec t ((Tower.admissible_iff_modelDer k t).mpr
      (constantsAre_of_admissible t.der (.hexp (K.der t.der u)) k hk))
    rw [Tower.level_exp, Tower.der_exp]
    exact Level.step_spec k hL hk ⟨u, rfl⟩ ⟨u, rfl⟩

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
    exact integrateStep_sound h
  | _, .log _ _, _, _, h => by
    simp only [Tower.integrate, Tower.level_log] at h
    rw [Tower.der_log]
    exact integrateStep_sound h
  | _, .exp _ _, _, _, h => by
    simp only [Tower.integrate, Tower.level_exp] at h
    rw [Tower.der_exp]
    exact integrateStep_sound h

variable (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc] [IsAlgClosed k]

/-- One step of the check, for the monomial `m` of the newest generator over `t`: when the check
of `t` is exact, so is the check of the step. -/
theorem admissible_and_iff {t : Tower nc (n + 1)} (m : Monomial (K (nc + (n + 1))))
    (hm : ∀ w₀, m = .hexp w₀ → ∃ u, K.der t.der u = w₀)
    (ht : t.admissible = true ↔ Admissible k t) :
    (t.admissible && stepAdmissible t.level m) = true ↔
      ConstantsAre k (modelDer fun i => K.val k (n := n + 1 + 1) (m.tower t.der i)) := by
  have hstep : ∀ hk1 : Admissible k t, stepAdmissible t.level m = true ↔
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
  change stepAdmissible (Level.base : Level nc nc) (.prim 1) = true
  simp only [stepAdmissible, Option.isNone_iff_eq_none]
  cases hr : (Level.base : Level nc nc).risch 0 1 with
  | none => rfl
  | some y =>
    exfalso
    have h := (Level.base_spec k Fin.elim0).risch_sound hr
    rw [K.der_height_zero, zero_mul, zero_add] at h
    exact zero_ne_one h

end Tower

end LevelPart

end SympyProofs.Calculus.RischExpLog
