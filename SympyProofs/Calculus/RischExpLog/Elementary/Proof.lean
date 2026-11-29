module

public import SympyProofs.Calculus.RischExpLog.Elementary.Program
public import SympyProofs.Calculus.RischExpLog.LogPart.Proof
public import SympyProofs.Calculus.RischExpLog.Euclid.Proof
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.LogRelations.Proof

/-! The check of an elementary integral is sound. In the model over an algebraically closed `k`,
when the constants of the model of `K R (nc + n)` are `k`, `Elementary.deriv` gives

  `D v + Σⱼ Σ_{Rⱼ(α) = 0} α Sⱼ(α)′ / Sⱼ(α)`,

with every residue `α` in `k` and every `Sⱼ(α)` nonzero. An answer that passes the check is
therefore a Liouville form of the integrand.

For completeness the check must pass on the answers a step assembles. `Below.Spec` is the
specification of the level below. The log terms of the logarithmic part pass the check with the
same computation as `logDeriv`, and those from below pass it once lifted, with the lifted value:
both sides are the sum over the roots, by `logDerivAt_spec`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))

/-- `Σ_{P(β) = 0} β S(β)′ / S(β)` in the model of height `n`, for `P` and `S` over
`K R (nc + n)`. -/
noncomputable def logSumAt (P S : DensePoly (K R (nc + n))) : Model k n :=
  ((zVal k P).roots.map fun β =>
    β * modelDer (fun i => K.val k (v i)) ((zVal k S).eval β) / (zVal k S).eval β).sum

omit [Algebra (K R nc) k] in
/-- What the checks of `logDerivAt` give. -/
theorem logDerivAt_eq_some {P S : DensePoly (K R (nc + n))} {x : K R (nc + n)}
    (h : logDerivAt (K.der v) P S = some x) :
    1 < P.size ∧ P.leadingCoeff = 1 ∧ (∀ j, K.der v (P.coeff j) = 0) ∧
      ∃ Sinv : DensePoly (K R (nc + n)), (S * Sinv) % P = 1 ∧
        x = ((DensePoly.monomial 1 1 * DensePoly.ofCoeffs (S.toArray.map (K.der v)) * Sinv *
          P.derivative) % P).coeff (P.size - 2) := by
  unfold logDerivAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      not_or, not_le, not_not, Bool.not_eq_false] at hchk
    obtain ⟨⟨hsize, hlc⟩, hall⟩ := hchk
    have hc : ∀ j, K.der v (P.coeff j) = 0 := fun j => by
      simpa using coeff_of_all hall (by simp [K.der_zero]) j
    dsimp only at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · rename_i hinv
        simp only [Option.some.injEq] at h
        exact ⟨hsize, hlc, hc, _, by simpa using hinv, h.symm⟩

variable [IsAlgClosed k]

/-- The check of one log term: the derivative of `Σ_{P(β) = 0} β log S(β)`, with each residue in
`k` and each `S(β)` nonzero. -/
theorem logDerivAt_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {P S : DensePoly (K R (nc + n))} {x : K R (nc + n)} (h : logDerivAt (K.der v) P S = some x) :
    K.val k x = logSumAt k v P S ∧ ∀ β ∈ (zVal k P).roots,
      β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k S).eval β ≠ 0 := by
  obtain ⟨hsize, hlc, hc, Sinv, hinv, rfl⟩ := logDerivAt_eq_some v h
  obtain ⟨hsplit, hmon, hroots⟩ := roots_of_const k v hk hlc hc
  change (zVal k P).Splits at hsplit
  change (zVal k P).Monic at hmon
  change ∀ α ∈ (zVal k P).roots, α ∈ Set.range (algebraMap k (Model k n)) at hroots
  have hPm : (Bridge.toPolynomial P).Monic := by
    rw [Monic, Bridge.leadingCoeff_toPolynomial, hlc]
  have hone : ∀ β ∈ (zVal k P).roots, (zVal k S).eval β * (zVal k Sinv).eval β = 1 := by
    intro β hβ
    have hroot : (zVal k P).eval β = 0 := (mem_roots hmon.ne_zero).mp hβ
    have hmod : Bridge.toPolynomial (S * Sinv) % Bridge.toPolynomial P = 1 := by
      rw [← Bridge.toPolynomial_mod, hinv, Bridge.toPolynomial_one]
    have hdm := EuclideanDomain.mod_add_div (Bridge.toPolynomial (S * Sinv))
      (Bridge.toPolynomial P)
    rw [hmod] at hdm
    have h2 := congrArg (fun q => (q.map (K.val k)).eval β) hdm
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, eval_add, eval_one,
      eval_mul] at h2
    change 1 + (zVal k P).eval _ * _ = (zVal k (S * Sinv)).eval _ at h2
    rw [hroot, zero_mul, add_zero, zVal_mul, eval_mul] at h2
    exact h2.symm
  refine ⟨?_, fun β hβ => ⟨hroots β hβ, fun h0 => by simpa [h0] using hone β hβ⟩⟩
  have hsz : (zVal k P).natDegree - 1 = P.size - 2 := by
    rw [zVal, natDegree_map, natDegree_toPolynomial_eq (by omega)]
    omega
  rw [← Bridge.coeff_toPolynomial, ← coeff_map, ← zVal, zVal_mod k hPm, zVal_mul, zVal_mul,
    zVal_mul, zVal_monomial_one, zVal_derCoeffs, zVal_derivative, ← hsz,
    ← sum_roots_eval_eq_coeff hsplit hmon, logSumAt]
  congr 1
  refine Multiset.map_congr rfl fun β hβ => ?_
  obtain ⟨a, rfl⟩ := hroots β hβ
  have hconst : modelDer (fun i => K.val k (v i)) (algebraMap k (Model k n) a) = 0 :=
    modelDer_const _ a
  have hS := hone _ hβ
  simp only [eval_mul, eval_X]
  rw [← der_eval_of_der_eq_zero _ _ hconst, eq_inv_of_mul_eq_one_right hS]
  ring

/-- The check of a list of log terms. -/
theorem logsDeriv_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i))) :
    ∀ (ts : List (DensePoly (K R (nc + n)) × DensePoly (K R (nc + n)))) (x : K R (nc + n)),
      logsDeriv (K.der v) ts = some x →
        K.val k x = (ts.map fun t => logSumAt k v t.1 t.2).sum ∧
        ∀ t ∈ ts, ∀ β ∈ (zVal k t.1).roots,
          β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k t.2).eval β ≠ 0 := by
  intro ts
  induction ts with
  | nil =>
    intro x h
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simp
  | cons t ts ih =>
    intro x h
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h
    split at h
    · rename_i x₁ y₁ h₁ h₂
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hv₁, hr₁⟩ := logDerivAt_spec k v hk h₁
      obtain ⟨hv₂, hr₂⟩ := ih _ h₂
      refine ⟨by rw [map_add, hv₁, hv₂, List.map_cons, List.sum_cons], fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hr₁
      · exact hr₂ t ht
    · exact absurd h (by simp)

/-- The check of an elementary integral: `D v + Σⱼ Σ_{Rⱼ(β) = 0} β Sⱼ(β)′ / Sⱼ(β)` in the model,
with every residue in `k` and every `Sⱼ(β)` nonzero. -/
theorem Elementary.deriv_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {e : Elementary R (nc + n)} {x : K R (nc + n)} (h : e.deriv (K.der v) = some x) :
    K.val k x = modelDer (fun i => K.val k (v i)) (K.val k e.rational) +
        (e.logs.map fun t => logSumAt k v t.1 t.2).sum ∧
      ∀ t ∈ e.logs, ∀ β ∈ (zVal k t.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k t.2).eval β ≠ 0 := by
  unfold Elementary.deriv at h
  split at h
  · rename_i y hy
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hv, hr⟩ := logsDeriv_spec k v hk _ _ hy
    exact ⟨by rw [map_add, K.val_der, hv], hr⟩
  · exact absurd h (by simp)

/-- An answer that passes the check is a Liouville form of the integrand. -/
theorem Elementary.hasLiouvilleForm (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {e : Elementary R (nc + n)} {f : K R (nc + n)} (h : e.deriv (K.der v) = some f) :
    HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k f) := by
  obtain ⟨hv, hr⟩ := Elementary.deriv_spec k v hk h
  rw [hv]
  refine (HasLiouvilleForm.der _).add (HasLiouvilleForm.list_sum _ fun x hx => ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  refine HasLiouvilleForm.multiset_sum _ fun y hy => ?_
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨⟨a, rfl⟩, -⟩ := hr t ht _ hβ
  rw [mul_div_assoc]
  exact HasLiouvilleForm.log (modelDer_const _ a)

section Spec

/-- `x` is a logarithmic derivative for `D`: `D z = x z` with `z ≠ 0`. -/
def IsLogDeriv {F : Type} [Field F] (D : Derivation ℤ F F) (x : F) : Prop :=
  ∃ z : F, z ≠ 0 ∧ D z = x * z

omit [Algebra (K R nc) k] in
theorem isLogDeriv_zero {F : Type} [Field F] (D : Derivation ℤ F F) : IsLogDeriv D (0 : F) :=
  ⟨1, one_ne_zero, by rw [Derivation.map_one_eq_zero, zero_mul]⟩

/-- `b + Σⱼ λⱼ wⱼ` in the model. -/
noncomputable def LogProblem.value (p : LogProblem R nc (nc + n)) (ls : List ℤ) : Model k n :=
  K.val k p.b + listDot (ls.map fun l : ℤ => (l : Model k n)) (p.ws.map (K.val k))

omit [IsAlgClosed k] in
/-- The value in the model is the value of `b + Σⱼ λⱼ wⱼ`. -/
theorem LogProblem.value_eq (p : LogProblem R nc (nc + n)) (ls : List ℤ) :
    p.value k ls = K.val k (p.b + intDot ls p.ws) := by
  rw [LogProblem.value, map_add, intDot, map_list_sum, List.map_zipWith]
  congr 1
  simp only [map_mul, map_intCast]
  rw [listDot, List.zipWith_map]

/-- The specification of the level below, in the model over `k` with the derivation of `v`. Each
answer of an oracle is correct, and an oracle fails only when the model has no solution. -/
structure Below.Spec (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
    (B : Below R nc (nc + n)) : Prop where
  /-- Limited integration answers `a = D b + c w` with `c` a constant. -/
  limitedIntegrate_sound {a w b c : K R (nc + n)} : B.limitedIntegrate a w = some (b, c) →
    a = K.der v b + c * w ∧ K.der v c = 0
  /-- Limited integration fails only when `a = D b + c w` has no solution in the model. -/
  limitedIntegrate_complete {a w : K R (nc + n)} : B.limitedIntegrate a w = none →
    ∀ b c : Model k n, modelDer (fun i => K.val k (v i)) c = 0 →
      K.val k a ≠ modelDer (fun i => K.val k (v i)) b + c * K.val k w
  /-- The Risch equation answers `D y + f y = g`. -/
  risch_sound {f g y : K R (nc + n)} : B.risch f g = some y → K.der v y + f * y = g
  /-- The Risch equation fails only when it has no solution in the model. -/
  risch_complete {f g : K R (nc + n)} : B.risch f g = none →
    ∀ y : Model k n, modelDer (fun i => K.val k (v i)) y + K.val k f * y ≠ K.val k g
  /-- An elementary answer passes the check. -/
  integrate_sound {g : K R (nc + n)} {e : Elementary R (nc + n)} : B.integrate g = .elementary e →
    e.deriv (K.der v) = some g
  /-- Integration answers `nonelementary` only when there is no Liouville form in the model. -/
  integrate_complete {g : K R (nc + n)} : B.integrate g = .nonelementary →
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k g)
  /-- `solve` describes exactly the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
  solve_exact (f : K R (nc + n)) (gs : List (K R (nc + n))) : (B.solve f gs).Exact k v f gs
  /-- An answer of `logRelations` makes `b + Σⱼ λⱼ wⱼ` a logarithmic derivative in the model. -/
  logRelations_sound {p : LogProblem R nc (nc + n)} {ls : List ℤ} : B.logRelations p = some ls →
    ls.length = p.ws.length ∧ IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls)
  /-- For a well-formed problem, an answer of `logRelations` is the only solution. -/
  logRelations_unique {p : LogProblem R nc (nc + n)} {ls : List ℤ} (hp : p.WellFormed v) :
    B.logRelations p = some ls → ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls
  /-- When a well-formed problem has exactly one solution in the model, `logRelations` finds
  it. -/
  logRelations_complete {p : LogProblem R nc (nc + n)} {ls : List ℤ} (hp : p.WellFormed v)
    (hls : ls.length = p.ws.length)
    (h : IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls))
    (huniq : ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls) :
    B.logRelations p = some ls

/-- The derivation of height `0` is `0`. -/
theorem K.der_height_zero (v : Fin 0 → K R nc) (x : K R nc) : K.der v x = 0 := by
  apply K.val_injective (K R nc) (n := 0)
  rw [K.val_der, modelDer_height_zero, map_zero]

/-- The empty answer has derivative `0`. -/
theorem Elementary.deriv_zero (v : Fin n → K R (nc + n)) :
    (⟨0, []⟩ : Elementary R (nc + n)).deriv (K.der v) = some 0 := by
  simp [Elementary.deriv, logsDeriv, K.der_zero]

omit [IsAlgClosed k] in
/-- At the constants only `0` is a logarithmic derivative. -/
theorem isLogDeriv_height_zero (w : Fin 0 → Model k 0) (x : Model k 0) :
    IsLogDeriv (modelDer w) x ↔ x = 0 := by
  constructor
  · rintro ⟨z, hz, hDz⟩
    rw [modelDer_height_zero] at hDz
    exact (mul_eq_zero.mp hDz.symm).resolve_right hz
  · rintro rfl
    exact isLogDeriv_zero _

omit [IsAlgClosed k] in
/-- At the constants, `b + Σⱼ λⱼ wⱼ` is a logarithmic derivative exactly when it vanishes. -/
theorem isLogDeriv_value_height_zero (v : Fin 0 → K R nc) (p : LogProblem R nc nc) (ls : List ℤ) :
    IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls) ↔ p.b + intDot ls p.ws = 0 := by
  rw [isLogDeriv_height_zero, LogProblem.value_eq, map_eq_zero_iff _ (K.val_injective k)]

omit [IsAlgClosed k] in
/-- The level of the constants meets its specification. -/
theorem Below.base_spec [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (v : Fin 0 → K R nc) : (Below.base : Below R nc nc).Spec k v where
  limitedIntegrate_sound {a w b c} h := by
    simp only [Below.base] at h
    split_ifs at h with hw ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [beq_iff_eq] at ha
      simp [ha, K.der_zero]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [beq_iff_eq] at hw
      refine ⟨?_, K.der_height_zero v _⟩
      rw [K.der_zero, zero_add, div_mul_cancel₀ _ hw]
  limitedIntegrate_complete {a w} h b c _ := by
    simp only [Below.base] at h
    split_ifs at h with hw ha
    simp only [beq_iff_eq] at hw ha
    rw [hw, map_zero, mul_zero, modelDer_height_zero, zero_add]
    exact (_root_.map_ne_zero _).mpr ha
  risch_sound {f g y} h := by
    simp only [Below.base] at h
    split_ifs at h with hf hg
    · simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hf hg
      simp [hf, hg, K.der_zero]
    · simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hf
      rw [K.der_height_zero, zero_add, mul_div_cancel₀ _ hf]
  risch_complete {f g} h y := by
    simp only [Below.base] at h
    split_ifs at h with hf hg
    simp only [beq_iff_eq] at hf hg
    rw [hf, map_zero, zero_mul, modelDer_height_zero, add_zero]
    exact fun h0 => hg (K.val_injective k (h0.symm.trans (map_zero _).symm))
  integrate_sound {g e} h := by
    simp only [Below.base] at h
    split_ifs at h with hg
    · simp only [Result.elementary.injEq] at h
      subst h
      simp only [beq_iff_eq] at hg
      rw [hg]
      exact Elementary.deriv_zero v
  integrate_complete {g} h hL := by
    simp only [Below.base] at h
    split_ifs at h with hg
    simp only [beq_iff_eq] at hg
    exact hg (K.val_injective k ((hL.eq_zero (modelDer_height_zero _)).trans (map_zero _).symm))
  solve_exact f gs := solveBase_exact k v f gs
  logRelations_sound {p ls} h := by
    obtain ⟨hlen, hsol, -⟩ := (logRelationsBase_iff p ls).mp h
    exact ⟨hlen, (isLogDeriv_value_height_zero k v p ls).mpr hsol⟩
  logRelations_unique {p ls} _ h ms hms hlog :=
    ((logRelationsBase_iff p ls).mp h).2.2 ms hms
      ((isLogDeriv_value_height_zero k v p ms).mp hlog)
  logRelations_complete {p ls} _ hls h huniq :=
    (logRelationsBase_iff p ls).mpr ⟨hls, (isLogDeriv_value_height_zero k v p ls).mp h,
      fun ms hms hsol => huniq ms hms ((isLogDeriv_value_height_zero k v p ms).mpr hsol)⟩

omit [IsAlgClosed k] in
/-- The level below built from `solve` and `integrate` meets its specification when they meet
theirs and the constants of the model are `k`: limited integration and the Risch equation follow
from `solve`. -/
theorem Below.ofSolve_spec (v : Fin n → K R (nc + n))
    (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
        {integrate : K R (nc + n) → Result R (nc + n)}
    {logRelations : LogProblem R nc (nc + n) → Option (List ℤ)}
    (hs : ∀ f gs, (solve f gs).Exact k v f gs)
    (hsound : ∀ {g e}, integrate g = .elementary e → e.deriv (K.der v) = some g)
    (hcomplete : ∀ {g}, integrate g = .nonelementary →
      ¬ HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k g))
    (hlsound : ∀ {p ls}, logRelations p = some ls →
      ls.length = p.ws.length ∧ IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls))
    (hlunique : ∀ {p : LogProblem R nc (nc + n)} {ls : List ℤ}, p.WellFormed v → logRelations p
        = some ls →
      ∀ ms : List ℤ, ms.length = p.ws.length →
        IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls)
    (hlcomplete : ∀ {p : LogProblem R nc (nc + n)} {ls : List ℤ}, p.WellFormed v →
      ls.length = p.ws.length → IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls) →
      (∀ ms : List ℤ, ms.length = p.ws.length →
        IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls) →
      logRelations p = some ls) :
    (Below.ofSolve solve integrate logRelations).Spec k v where
  limitedIntegrate_sound h := limitedIntegrateOf_sound k (hs _ _) h
  limitedIntegrate_complete h := limitedIntegrateOf_complete k hk0 (hs _ _) h
  risch_sound h := rischOf_sound k (hs _ _) h
  risch_complete h := rischOf_complete k (hs _ _) h
  integrate_sound h := hsound h
  integrate_complete h := hcomplete h
  solve_exact := hs
  logRelations_sound h := hlsound h
  logRelations_unique hp h := hlunique hp h
  logRelations_complete hp hls h huniq := hlcomplete hp hls h huniq

end Spec

section Lift

variable (m : Monomial (K R (nc + n)))

omit [IsAlgClosed k] in
/-- The derivation of the tower restricts to the one of the field below. -/
theorem modelDer_tower_liftModel (z : Model k n) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (liftModel z) =
      liftModel (modelDer (fun i => K.val k (v i)) z) := by
  rw [modelDer_tower, ← stepEmbed_C, ← algebraMap_step, stepDer_C, algebraMap_step, stepEmbed_C]

omit [Algebra (K R nc) k] in
theorem K.der_tower_lift (x : K R (nc + n)) :
    K.der (m.tower v) (K.lift x) = K.lift (K.der v x) := by
  apply K.val_injective (K R nc) (n := n + 1)
  rw [K.val_der, K.val_lift, modelDer_tower_liftModel, K.val_lift, K.val_der]

omit [Algebra (K R nc) k] in
theorem coeff_liftZ (P : DensePoly (K R (nc + n))) (j : ℕ) : (liftZ P).coeff j = K.lift
    (P.coeff j) :=
  coeff_ofCoeffs_map K.lift (map_zero K.liftHom) P j

omit [Algebra (K R nc) k] in
theorem size_liftZ (P : DensePoly (K R (nc + n))) : (liftZ P).size = P.size := by
  by_cases hP : Bridge.toPolynomial P = 0
  · have h0 : Bridge.toPolynomial (liftZ P) = 0 := by
      rw [toPolynomial_liftZ, hP, Polynomial.map_zero]
    rw [(DensePoly.size_eq_zero_iff _).mpr (toPolynomial_ne_zero.not_left.mp (not_not.mpr h0)),
      (DensePoly.size_eq_zero_iff _).mpr (toPolynomial_ne_zero.not_left.mp (not_not.mpr hP))]
  · have hPz : Bridge.toPolynomial (liftZ P) ≠ 0 := by
      rw [toPolynomial_liftZ]
      exact Polynomial.map_ne_zero hP
    rw [size_eq_natDegree_add_one hPz, size_eq_natDegree_add_one hP, toPolynomial_liftZ,
      natDegree_map]

omit [Algebra (K R nc) k] in
theorem leadingCoeff_liftZ (P : DensePoly (K R (nc + n))) :
    (liftZ P).leadingCoeff = K.lift P.leadingCoeff := by
  rw [← Bridge.leadingCoeff_toPolynomial, toPolynomial_liftZ, leadingCoeff_map,
    Bridge.leadingCoeff_toPolynomial, K.liftHom_apply]

omit [Algebra (K R nc) k] in
/-- The sum of the derivatives of two lists of log terms. -/
theorem logsDeriv_append (D : K R (nc + n) → K R (nc + n)) {l₁ l₂ : List
    (DensePoly (K R (nc + n)) × DensePoly (K R (nc + n)))}
    {x y : K R (nc + n)} (h₁ : logsDeriv D l₁ = some x) (h₂ : logsDeriv D l₂ = some y) :
    logsDeriv D (l₁ ++ l₂) = some (x + y) := by
  induction l₁ generalizing x with
  | nil =>
    simp only [logsDeriv, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | cons t l₁ ih =>
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h₁
    split at h₁
    · rename_i x₁ y₁ hx₁ hy₁
      simp only [Option.some.injEq] at h₁
      subst h₁
      simp only [List.cons_append, logsDeriv, hx₁, ih hy₁, add_assoc]
    · exact absurd h₁ (by simp)

omit [Algebra (K R nc) k] in
/-- `S` is coprime to `P` when it is invertible modulo `P`. -/
theorem isCoprime_of_mod_eq_one {S Sinv P : DensePoly (K R (nc + n))} (h : (S * Sinv) % P = 1) :
    IsCoprime (Bridge.toPolynomial S) (Bridge.toPolynomial P) := by
  have hm := EuclideanDomain.mod_add_div (Bridge.toPolynomial (S * Sinv)) (Bridge.toPolynomial P)
  generalize Bridge.toPolynomial (S * Sinv) / Bridge.toPolynomial P = t at hm
  rw [← Bridge.toPolynomial_mod, h, Bridge.toPolynomial_one, Bridge.toPolynomial_mul] at hm
  exact ⟨Bridge.toPolynomial Sinv, -t, by linear_combination -hm⟩

omit [Algebra (K R nc) k] in
/-- `logDerivAt` succeeds for a monic `P` with constant coefficients and an `S` coprime to it. -/
theorem logDerivAt_isSome (D : K R (nc + n) → K R (nc + n)) {P S : DensePoly (K R (nc + n))}
    (hsize : 1 < P.size)
    (hlc : P.leadingCoeff = 1) (hc : ∀ j, D (P.coeff j) = 0)
    (hcop : IsCoprime (Bridge.toPolynomial S) (Bridge.toPolynomial P)) :
    ∃ x, logDerivAt D P S = some x := by
  obtain ⟨hsz, hinv⟩ := xgcd_inv hcop hsize
  have hall : P.toArray.all (fun c => D c == 0) = true :=
    all_of_coeff fun j => by rw [hc j]; exact beq_self_eq_true 0
  unfold logDerivAt
  simp only [not_le.mpr hsize, hlc, hall, hsz, hinv, bne_self_eq_false, Bool.not_true,
    Bool.or_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The sum over the roots of lifted log terms is the lifted sum. -/
theorem logSumAt_lift (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {P S : DensePoly (K R (nc + n))} (hlc : P.leadingCoeff = 1)
        (hc : ∀ j, K.der v (P.coeff j) = 0) :
    logSumAt k (n := n + 1) (m.tower v) (liftZ P) (liftZ S) = liftModel (logSumAt k v P S) := by
  obtain ⟨hsplit, -, -⟩ := roots_of_const k v hk0 hlc hc
  unfold logSumAt
  rw [zVal_liftZ k P, hsplit.roots_map_of_injective liftModel.injective, Multiset.map_map,
    map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply]
  rw [zVal_liftZ k S, eval_map, eval₂_at_apply, modelDer_tower_liftModel, map_div₀, map_mul]
  rfl

/-- A log term from below passes the check once lifted, with the lifted value. -/
theorem logDerivAt_lift (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {P S : DensePoly (K R (nc + n))} {x : K R (nc + n)} (h : logDerivAt (K.der v) P S = some x) :
    logDerivAt (K.der (m.tower v)) (liftZ P) (liftZ S) = some (K.lift x) := by
  have hk0 := constantsAre_of_admissible v m k hk
  obtain ⟨hsize, hlc, hc, Sinv, hinv, -⟩ := logDerivAt_eq_some v h
  have hcop : IsCoprime (Bridge.toPolynomial (liftZ S)) (Bridge.toPolynomial (liftZ P)) := by
    rw [toPolynomial_liftZ, toPolynomial_liftZ]
    exact (Polynomial.isCoprime_map _).mpr (isCoprime_of_mod_eq_one hinv)
  obtain ⟨y, hy⟩ := logDerivAt_isSome (K.der (m.tower v)) (by rw [size_liftZ]; exact hsize)
    (by rw [leadingCoeff_liftZ, hlc, ← K.liftHom_apply, map_one])
    (fun j => by rw [coeff_liftZ, K.der_tower_lift, hc, ← K.liftHom_apply, map_zero]) hcop
  rw [hy]
  congr 1
  apply K.val_injective k (n := n + 1)
  rw [(logDerivAt_spec k _ hk hy).1, K.val_lift, (logDerivAt_spec k v hk0 h).1,
    logSumAt_lift k v m hk0 hlc hc]

/-- Log terms from below pass the check once lifted, with the lifted value. -/
theorem logsDeriv_lift (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i))) :
    ∀ (ts : List (DensePoly (K R (nc + n)) × DensePoly (K R (nc + n)))) (x : K R (nc + n)),
      logsDeriv (K.der v) ts = some x →
        logsDeriv (K.der (m.tower v)) (ts.map fun t => (liftZ t.1, liftZ t.2)) =
          some (K.lift x) := by
  intro ts
  induction ts with
  | nil =>
    intro x h
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simp [logsDeriv, ← K.liftHom_apply]
  | cons t ts ih =>
    intro x h
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h
    split at h
    · rename_i x₁ y₁ hx₁ hy₁
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, logsDeriv, logDerivAt_lift k v m hk hx₁, ih y₁ hy₁,
        ← K.liftHom_apply, map_add]
    · exact absurd h (by simp)

end Lift

section Assemble

variable (m : Monomial (K R (nc + n)))

omit [Algebra (K R nc) k] in
/-- A log term of the logarithmic part passes the check with the computation of `logDeriv`. -/
theorem logDerivAt_liftZ {P : DensePoly (K R (nc + n))} {S : DensePoly (K R (nc + (n + 1)))}
    (hsize : 1 < P.size) (hlc : P.leadingCoeff = 1) (hc : ∀ j, K.der v (P.coeff j) = 0) :
    logDerivAt (K.der (m.tower v)) (liftZ P) S = logDeriv v m P S := by
  have hall : (liftZ P).toArray.all (fun c => K.der (m.tower v) c == 0) = true :=
    all_of_coeff fun j => by
      rw [coeff_liftZ, K.der_tower_lift, hc, ← K.liftHom_apply, map_zero]
      exact beq_self_eq_true 0
  have hlc' : (liftZ P).leadingCoeff = 1 := by
    rw [leadingCoeff_liftZ, hlc, ← K.liftHom_apply, map_one]
  unfold logDerivAt logDeriv
  simp only [size_liftZ, not_le.mpr hsize, hlc', hall, bne_self_eq_false, Bool.not_true,
    Bool.or_false, decide_false, Bool.false_eq_true, ↓reduceIte]

omit [Algebra (K R nc) k] in
/-- The log terms of `logTerms` pass the check, with sum `L`. -/
theorem logTerms_logsDeriv :
    ∀ (ps : List (DensePoly (K R (nc + n)) × DensePoly (DensePoly (K R (nc + n)))))
      (ts : List (DensePoly (K R (nc + n)) × DensePoly (K R (nc + (n + 1)))))
          (L : K R (nc + (n + 1))),
      logTerms v m ps = some (ts, L) →
        logsDeriv (K.der (m.tower v)) (ts.map fun t => (liftZ t.1, t.2)) = some L := by
  intro ps
  induction ps with
  | nil =>
    intro ts L h
    simp only [logTerms, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons pg ps ih =>
    obtain ⟨P, G⟩ := pg
    intro ts L h
    unfold logTerms at h
    split at h
    · exact absurd h (by simp)
    · rename_i ts₀ L₀ hrec
      have hL₀ := ih _ _ hrec
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hL₀
      · rename_i hsize
        split at h
        · exact absurd h (by simp)
        · rename_i hchk
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, not_not,
            Bool.not_eq_false] at hchk
          obtain ⟨hlc, hall⟩ := hchk
          have hc : ∀ j, K.der v ((DensePoly.scale P.leadingCoeff⁻¹ P).coeff j) = 0 := by
            intro j
            have := coeff_of_all hall (by simp [K.der_zero]) j
            simpa using this
          split at h
          · exact absurd h (by simp)
          · rename_i Li hLi
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [List.map_cons, logsDeriv,
              logDerivAt_liftZ v m (by omega) hlc hc, hLi, hL₀, add_comm]

omit [Algebra (K R nc) k] in
/-- The log terms of the logarithmic part pass the check, with sum its derivative. -/
theorem logPart_logsDeriv {a d : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)}
    (h : logPart v m a d = .found lp) :
    logsDeriv (K.der (m.tower v)) (lp.terms.map fun t => (liftZ t.1, t.2)) = some lp.deriv := by
  unfold logPart at h
  split at h
  · simp only [LogOutcome.found.injEq] at h
    subst h
    rfl
  · dsimp only at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · rename_i ts L hterms
          split at h
          · simp only [LogOutcome.found.injEq] at h
            subst h
            exact logTerms_logsDeriv v m _ _ _ hterms
          · exact absurd h (by simp)

/-- The answer a step assembles passes the check: `r` and the logarithmic part at the step, and
an answer `e₀` from below that passes its own check. -/
theorem Elementary.deriv_assemble (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {a d : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)} (hlp : logPart v m a d = .found lp)
    {e₀ : Elementary R (nc + n)} {g₀ : K R (nc + n)} (he₀ : e₀.deriv (K.der v) = some g₀)
        (r : K R (nc + (n + 1))) :
    (⟨r + K.lift e₀.rational, lp.terms.map (fun t => (liftZ t.1, t.2)) ++ e₀.lift.logs⟩ :
      Elementary R (nc + (n + 1))).deriv (K.der (m.tower v)) =
      some (K.der (m.tower v) r + lp.deriv + K.lift g₀) := by
  unfold Elementary.deriv at he₀
  split at he₀
  · rename_i y₀ hy₀
    simp only [Option.some.injEq] at he₀
    subst he₀
    have h1 := logPart_logsDeriv v m hlp
    have h2 := logsDeriv_lift k v m hk e₀.logs y₀ hy₀
    unfold Elementary.deriv
    simp only [Elementary.lift]
    rw [logsDeriv_append _ h1 h2]
    simp only [Option.some.injEq]
    rw [K.der_add, K.der_tower_lift, ← K.liftHom_apply, ← K.liftHom_apply, ← K.liftHom_apply,
      map_add]
    ring
  · exact absurd he₀ (by simp)

/-- The derivative of the logarithmic part is a Liouville form. -/
theorem logPart_hasLiouvilleForm (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {a d : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)} (hlp : logPart v m a d = .found lp) :
    HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k lp.deriv) := by
  obtain ⟨-, hv, hr⟩ := logPart_spec k v m (constantsAre_of_admissible v m k hk) hlp
  rw [hv]
  refine HasLiouvilleForm.list_sum _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  refine HasLiouvilleForm.multiset_sum _ fun y hy => ?_
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨⟨a, rfl⟩, -⟩ := hr t ht α hα
  rw [mul_div_assoc, liftModel_algebraMap_const]
  exact HasLiouvilleForm.log (modelDer_const _ a)

end Assemble

end SympyProofs.Calculus.RischExpLog
