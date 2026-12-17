module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Proofs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.LogPart

/-! Integration at one step is sound and complete, for a primitive and for a hyperexponential
generator, from the specification `Level.Spec` of the level below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! The level below. `Level.Spec` is the specification of a level in the model over `k`, with the
derivation of `v`: each answer is correct, and a solver fails only when the model has no solution.
The level of the constants meets it. -/

section LevelPart

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial toPolynomial)

open Hex Polynomial

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))


/-- `x` is a logarithmic derivative for `D`: `D z = x z` with `z ≠ 0`. -/
def IsLogDeriv {F : Type} [Field F] (D : Derivation ℤ F F) (x : F) : Prop :=
  ∃ z : F, z ≠ 0 ∧ D z = x * z

theorem isLogDeriv_zero {F : Type} [Field F] (D : Derivation ℤ F F) : IsLogDeriv D (0 : F) :=
  ⟨1, one_ne_zero, by rw [Derivation.map_one_eq_zero, zero_mul]⟩

/-- The empty answer has derivative `0`. -/
theorem Elementary.deriv_zero (v : Fin n → K (nc + n)) :
    (⟨0, []⟩ : Elementary (nc + n)).deriv (K.der v) = some 0 := by
  simp [Elementary.deriv, logsDeriv, K.der_zero]

variable [AlphaFits pα nc]

/-- `b + Σⱼ λⱼ wⱼ` in the model. -/
noncomputable def LogProblem.value (p : LogProblem nc (nc + n)) (ls : List ℤ) : Model k n :=
  K.val k p.b + listDot (ls.map fun l : ℤ => (l : Model k n)) (p.ws.map (K.val k))

/-- The value in the model is the value of `b + Σⱼ λⱼ wⱼ`. -/
theorem LogProblem.value_eq (p : LogProblem nc (nc + n)) (ls : List ℤ) :
    p.value k ls = K.val k (p.b + intDot ls p.ws) := by
  rw [LogProblem.value, map_add, intDot, map_list_sum, List.map_zipWith]
  congr 1
  simp only [map_mul, map_intCast]
  rw [listDot, List.zipWith_map]

/-- The specification of a level, in the model over `k` with the derivation of `v`: the constants
are `k`, each answer is correct, and a solver fails only when the model has no solution. -/
structure Level.Spec (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))
    (B : Level nc (nc + n)) : Prop where
  /-- The constants of the model are `k`. -/
  constants : ConstantsAre k (modelDer fun i => K.val k (v i))
  /-- An elementary answer passes the check. -/
  integrate_sound {g : K (nc + n)} {e : Elementary (nc + n)} : B.integrate g = .elementary e →
    e.deriv (K.der v) = some g
  /-- Integration answers `nonelementary` only when there is no Liouville form in the model. -/
  integrate_complete {g : K (nc + n)} : B.integrate g = .nonelementary →
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k g)
  /-- `solve` describes exactly the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
  solve_exact (f : K (nc + n)) (gs : List (K (nc + n))) : (B.solve f gs).Exact k v f gs
  /-- An answer of `logRelations` makes `b + Σⱼ λⱼ wⱼ` a logarithmic derivative in the model. -/
  logRelations_sound {p : LogProblem nc (nc + n)} {ls : List ℤ} : B.logRelations p = some ls →
    ls.length = p.ws.length ∧ IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls)
  /-- For a well-formed problem, an answer of `logRelations` is the only solution. -/
  logRelations_unique {p : LogProblem nc (nc + n)} {ls : List ℤ} (hp : p.WellFormed v) :
    B.logRelations p = some ls → ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls
  /-- When a well-formed problem has exactly one solution in the model, `logRelations` finds
  it. -/
  logRelations_complete {p : LogProblem nc (nc + n)} {ls : List ℤ} (hp : p.WellFormed v)
    (hls : ls.length = p.ws.length)
    (h : IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls))
    (huniq : ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls) :
    B.logRelations p = some ls

section Derived

variable {k v} {B : Level nc (nc + n)} (hB : B.Spec k v)
include hB

/-- Limited integration answers `a = D b + c w` with `c` a constant. -/
theorem Level.Spec.limitedIntegrate_sound {a w b c : K (nc + n)}
    (h : B.limitedIntegrate a w = some (b, c)) : a = K.der v b + c * w ∧ K.der v c = 0 :=
  limitedIntegrateOf_sound k (hB.solve_exact _ _) h

/-- Limited integration fails only when `a = D b + c w` has no solution in the model. -/
theorem Level.Spec.limitedIntegrate_complete {a w : K (nc + n)}
    (h : B.limitedIntegrate a w = none) (b c : Model k n)
    (hc : modelDer (fun i => K.val k (v i)) c = 0) :
    K.val k a ≠ modelDer (fun i => K.val k (v i)) b + c * K.val k w :=
  limitedIntegrateOf_complete k hB.constants (hB.solve_exact _ _) h b c hc

/-- The Risch equation answers `D y + f y = g`. -/
theorem Level.Spec.risch_sound {f g y : K (nc + n)} (h : B.risch f g = some y) :
    K.der v y + f * y = g :=
  rischOf_sound k (hB.solve_exact _ _) h

/-- The Risch equation fails only when it has no solution in the model. -/
theorem Level.Spec.risch_complete {f g : K (nc + n)} (h : B.risch f g = none) (y : Model k n) :
    modelDer (fun i => K.val k (v i)) y + K.val k f * y ≠ K.val k g :=
  rischOf_complete k (hB.solve_exact _ _) h y

end Derived

/-- The derivation of height `0` is `0`. -/
theorem K.der_height_zero (v : Fin 0 → K nc) (x : K nc) : K.der v x = 0 := by
  apply K.val_injective (K nc) (n := 0)
  rw [K.val_der, modelDer_height_zero, map_zero]

/-- At the constants only `0` is a logarithmic derivative. -/
theorem isLogDeriv_height_zero (w : Fin 0 → Model k 0) (x : Model k 0) :
    IsLogDeriv (modelDer w) x ↔ x = 0 := by
  constructor
  · rintro ⟨z, hz, hDz⟩
    rw [modelDer_height_zero] at hDz
    exact (mul_eq_zero.mp hDz.symm).resolve_right hz
  · rintro rfl
    exact isLogDeriv_zero _

/-- At the constants, `b + Σⱼ λⱼ wⱼ` is a logarithmic derivative exactly when it vanishes. -/
theorem isLogDeriv_value_height_zero (v : Fin 0 → K nc) (p : LogProblem nc nc) (ls : List ℤ) :
    IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls) ↔ p.b + intDot ls p.ws = 0 := by
  rw [isLogDeriv_height_zero, LogProblem.value_eq, map_eq_zero_iff _ (K.val_injective k)]

/-- The constants of height `0` are `k`: `Model k 0` is `k`. -/
theorem constantsAre_height_zero (w : Fin 0 → Model k 0) : ConstantsAre k (modelDer w) := by
  intro x _
  obtain ⟨p, q, -, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) x
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [map_div₀, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
    MvPolynomial.algebraMap_eq, ← MvPolynomial.eq_C_of_isEmpty,
    ← MvPolynomial.eq_C_of_isEmpty]

/-- The level of the constants meets its specification. -/
theorem Level.base_spec (v : Fin 0 → K nc) : (Level.base : Level nc nc).Spec k v where
  constants := constantsAre_height_zero k _
  integrate_sound {g e} h := by
    simp only [Level.base] at h
    split_ifs at h with hg
    · simp only [Result.elementary.injEq] at h
      subst h
      simp only [beq_iff_eq] at hg
      rw [hg]
      exact Elementary.deriv_zero v
  integrate_complete {g} h hL := by
    simp only [Level.base] at h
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

end LevelPart

/-! Integration at one step is sound: an elementary answer has passed the check of its
derivative. Nothing is assumed of the level below.

It is complete when the level below meets its specification and `θ` is `x` over the constants, a
logarithm or an exponential (`StepGen`), in an admissible tower over an algebraically closed `k`.
When the integrand has a Liouville form, so does the part `p + s / θᵏ` that Hermite reduction and
the logarithmic part leave.

* **Primitive.** By the Liouville forms of `Normal`, the top coefficient of `p` is `D b + c w₀`
  with `c` a constant, so limited integration below succeeds. The constant left is `c w₀` plus a
  Liouville form below: over the constants it is `c w₀` itself, and for a logarithm `c w₀` is a
  logarithmic derivative.
* **Hyperexponential.** Each Risch equation `y′ + i w₀ y = pᵢ` with `i ≠ 0` has a solution, and
  `p₀` is `c w₀` plus a Liouville form below, where `c w₀ = (c u)′` is a derivative. -/

section StepPart

open HexPolyTheory (coeff_toPolynomial natDegree_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_derivative toPolynomial_monomial toPolynomial_mul toPolynomial_sub)

open Hex Polynomial

variable {nc n : ℕ}

/-- An elementary answer has passed the check of its derivative. -/
theorem integrateStep_sound {B : Level nc (nc + n)} {v : Fin n → K (nc + n)}
    {m : Monomial (K (nc + n))} {f : K (nc + (n + 1))} {e : Elementary (nc + (n + 1))}
    (h : integrateStep B v m f = .elementary e) : e.deriv (K.der (m.tower v)) = some f := by
  unfold integrateStep at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  dsimp only at h
  split at h
  · rename_i hchk
    obtain rfl := Result.elementary.inj h
    exact beq_iff_eq.mp hchk
  · exact absurd h (by simp)

/-- The generators of a tower, by the derivation below: `x` over the constants or `log a` for a
primitive one, and `exp u` for a hyperexponential one. -/
def StepGen (v : Fin n → K (nc + n)) : Monomial (K (nc + n)) → Prop
  | .prim w₀ => n = 0 ∨ ∃ a : K (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a
  | .hexp w₀ => ∃ u : K (nc + n), K.der v u = w₀

/-- The coefficients of `polyD` for a primitive `θ`. -/
theorem coeff_polyD_prim (v : Fin n → K (nc + n)) (w₀ : K (nc + n))
    (q : DensePoly (K (nc + n))) (i : ℕ) :
    (polyD v (.prim w₀) q).coeff i =
      K.der v (q.coeff i) + q.coeff (i + 1) * ((i + 1 : ℕ) : K (nc + n)) * w₀ := by
  rw [← coeff_toPolynomial, polyD, toPolynomial_add, toPolynomial_mul,
    toPolynomial_derivative, Monomial.deriv, toPolynomial_C, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_derivative,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero v), coeff_toPolynomial,
    coeff_toPolynomial]
  push_cast
  ring

/-- A polynomial of size at most `1` is a constant. -/
theorem evalGen_of_size_le_one {p : DensePoly (K (nc + n))} (h : p.size ≤ 1) :
    K.evalGen p = K.lift (p.coeff 0) := by
  rw [K.evalGen_eq_sum]
  rcases Nat.lt_or_ge p.size 1 with h0 | h1
  · have hs : p.size = 0 := by omega
    rw [hs, Finset.sum_range_zero, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    exact (map_zero K.liftHom).symm
  · have hs : p.size = 1 := by omega
    rw [hs, Finset.sum_range_one, pow_zero, mul_one]

/-- A generator other than `α` is not `0`. -/
theorem K.gen_ne_zero {N : ℕ} (i : Fin N) (hi : isAlphaVar pα i = false) :
    (K.gen i : K N) ≠ 0 := by
  rw [K.gen, Ne, K.ofPoly_eq_zero, Poly.val_eq_zero, Poly.X, HexMvPolyTheory.toMvPolynomial_X,
    repEval_X_of_not i hi]
  exact MvPolynomial.X_ne_zero i

variable [AlphaFits pα nc]

/-- The derivative of a power of a hyperexponential `θ`: `(θⁱ)′ = i w₀ θⁱ`. -/
theorem der_hexp_zpow (v : Fin n → K (nc + n)) (w₀ : K (nc + n)) (i : ℤ) :
    K.der ((Monomial.hexp w₀).tower v) (K.gen 0 ^ i) =
      (i : K (nc + (n + 1))) * K.lift w₀ * K.gen 0 ^ i := by
  have hθ : K.der ((Monomial.hexp w₀).tower v) (K.gen 0) = K.lift w₀ * K.gen 0 := by
    rw [K.der_gen_zero, Monomial.tower_zero, Monomial.deriv, K.evalGen_monomial, pow_one]
  rw [← K.derivation_apply, Derivation.leibniz_zpow, K.derivation_apply, hθ, zsmul_eq_mul,
    smul_eq_mul, zpow_sub_one₀ (K.gen_ne_zero 0 (isAlphaVar_of_lt _ (by simp)))]
  field_simp [K.gen_ne_zero (N := nc + (n + 1)) 0 (isAlphaVar_of_lt _ (by simp))]

/-- A list sum over `List.range` is the sum over `Finset.range`. -/
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- The Laurent terms `(i, pᵢ)` are the Laurent polynomial `p + s / θᵏ` without its constant
term. -/
theorem laurentTerms_sum (p s : DensePoly (K (nc + n))) (e : ℕ) (hs : s.size ≤ e) :
    ((laurentTerms p s e).map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum =
      K.evalGen p - K.lift (p.coeff 0) + K.join s (DensePoly.monomial e 1) := by
  have hfilter : ∀ l : List (ℤ × K (nc + n)),
      ((l.filter (·.2 != 0)).map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum =
        (l.map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      by_cases ht : t.2 = 0
      · rw [List.filter_cons_of_neg (by simp [ht]), ih, List.map_cons, List.sum_cons, ht,
          ← K.liftHom_apply, map_zero, zero_mul, zero_add]
      · rw [List.filter_cons_of_pos (by simp [ht]), List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons, ih]
  have h0 : (K.gen 0 : K (nc + (n + 1))) ≠ 0 := K.gen_ne_zero 0 (isAlphaVar_of_lt _ (by simp))
  unfold laurentTerms
  rw [hfilter, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · -- the positive powers
    rw [K.evalGen_eq_sum]
    rcases Nat.eq_zero_or_pos p.size with hp | hp
    · rw [hp, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
      change _ = _ - K.lift 0
      simp [← K.liftHom_apply]
    · obtain ⟨N, hN⟩ : ∃ N, p.size = N + 1 := ⟨p.size - 1, by omega⟩
      rw [hN, List.range_succ_eq_map, List.filter_cons_of_neg (by simp),
        List.filter_eq_self.mpr (fun i hi => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
          simp),
        List.map_map, list_sum_range, Finset.sum_range_succ']
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_zero, mul_one]
      rw [add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_natCast]
  · -- the negative powers
    rw [list_sum_range]
    simp only [Function.comp_apply, zpow_sub₀ h0, zpow_natCast, K.join, K.evalGen_monomial,
      ← K.liftHom_apply, map_one, one_mul, ← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    rw [K.evalGen_eq_sum]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hs) fun j _ hj => ?_).symm
    rw [Finset.mem_range, not_lt] at hj
    rw [DensePoly.coeff_eq_zero_of_size_le s hj]
    change K.liftHom 0 * _ = 0
    rw [map_zero, zero_mul]

variable (k : Type) [Field k] [Algebra (K nc) k] {B : Level nc (nc + n)}
    {v : Fin n → K (nc + n)}

section Primitive

variable {w₀ : K (nc + n)}

/-- The polynomial part for a primitive `θ` is integrated when it has a Liouville form: with `q'`
integrated in `θ` and `g₀` integrated below by `e₀`, `p + D q = D q' + g₀`. -/
theorem primPoly_spec (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (hw : n = 0 ∨ ∃ a : K (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a) :
    ∀ (j : ℕ) (p q : DensePoly (K (nc + n))), p.size ≤ j + 1 →
      HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
        (K.val k (n := n + 1) (K.evalGen p)) →
      ∃ (q' : DensePoly (K (nc + n))) (e₀ : Elementary (nc + n)) (g₀ : K (nc + n)),
        primPoly B v w₀ j p q = some (q', e₀) ∧ e₀.deriv (K.der v) = some g₀ ∧
        K.evalGen p + K.der ((Monomial.prim w₀).tower v) (K.evalGen q) =
          K.der ((Monomial.prim w₀).tower v) (K.evalGen q') + K.lift g₀ := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hc := noNewConstants_of_admissible v (.prim w₀) k hk
  have ht : (toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
    rw [Monomial.deriv, toPolynomial_C, Polynomial.map_C]
  rw [ht] at hc
  have hform : ∀ p : DensePoly (K (nc + n)),
      HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
        (K.val k (n := n + 1) (K.evalGen p)) →
      HasLiouvilleForm (stepDer (modelDer fun i => K.val k (v i))
          (algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k w₀))))
        (algebraMap (Model k n)[X] (Model k (n + 1)) ((toPolynomial p).map (K.val k))) := by
    intro p h
    rwa [modelDer_tower, ht, K.val_evalGen] at h
  have hθ : K.der ((Monomial.prim w₀).tower v) (K.gen 0) = K.lift w₀ := by
    rw [K.der_gen_zero, Monomial.tower_zero, Monomial.deriv, K.evalGen_C]
  have hdeg : ∀ (p : DensePoly (K (nc + n))) (j : ℕ), p.size ≤ j + 1 →
      ((toPolynomial p).map (K.val k)).natDegree ≤ j := fun p j hp => by
    rw [natDegree_map, natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    omega
  intro j
  induction j with
  | zero =>
    intro p q hp hLF
    have hp0 : K.evalGen p = K.lift (p.coeff 0) := evalGen_of_size_le_one hp
    obtain ⟨-, h0⟩ := prim_coeff hc (hform p hLF) (hdeg p 0 hp)
    obtain ⟨c, hcD, hcLF⟩ := h0 rfl
    rw [coeff_map, coeff_toPolynomial] at hcLF
    cases hli : B.limitedIntegrate (p.coeff 0) w₀ with
    | some bc =>
      obtain ⟨b, c'⟩ := bc
      obtain ⟨hab, hc'⟩ := hB.limitedIntegrate_sound hli
      refine ⟨q + DensePoly.C b + DensePoly.monomial 1 c', ⟨0, []⟩, 0, ?_,
        Elementary.deriv_zero v, ?_⟩
      · simp only [primPoly, hli]
      · rw [K.evalGen_add, K.evalGen_add, K.evalGen_C, K.evalGen_monomial, pow_one, K.der_add,
          K.der_add, K.der_mul, K.der_tower_lift, K.der_tower_lift, hθ, hc', hp0, hab]
        simp only [← K.liftHom_apply, map_add, map_mul, map_zero]
        ring
    | none =>
      have hLFp : HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k (p.coeff 0)) := by
        rcases hw with rfl | ⟨a, ha, hda⟩
        · exfalso
          have h1 := hcLF.eq_zero (modelDer_height_zero _)
          refine hB.limitedIntegrate_complete hli 0 c hcD ?_
          rw [map_zero, zero_add]
          exact sub_eq_zero.mp h1
        · have hva : K.val k a ≠ 0 := (_root_.map_ne_zero _).mpr ha
          have hca : c * K.val k w₀ =
              c * (modelDer (fun i => K.val k (v i)) (K.val k a) / K.val k a) := by
            rw [← K.val_der, hda, map_mul, mul_div_cancel_right₀ _ hva]
          have h2 := hcLF.add (hca ▸ HasLiouvilleForm.log hcD)
          rwa [sub_add_cancel] at h2
      cases hint : B.integrate (p.coeff 0) with
      | elementary e =>
        refine ⟨q, e, p.coeff 0, ?_, hB.integrate_sound hint, ?_⟩
        · simp only [primPoly, hli, hint]
        · rw [hp0]
          exact add_comm _ _
      | nonelementary => exact absurd hLFp (hB.integrate_complete hint)
  | succ j ih =>
    intro p q hp hLF
    obtain ⟨h1, -⟩ := prim_coeff hc (hform p hLF) (hdeg p (j + 1) hp)
    obtain ⟨b, c, hcD, hbc⟩ := h1 (by omega)
    rw [coeff_map, coeff_toPolynomial] at hbc
    cases hli : B.limitedIntegrate (p.coeff (j + 1)) w₀ with
    | none => exact absurd hbc (hB.limitedIntegrate_complete hli b c hcD)
    | some bc =>
      obtain ⟨b', c'⟩ := bc
      obtain ⟨hab, hc'⟩ := hB.limitedIntegrate_sound hli
      have hn0 : ((j + 2 : ℕ) : K (nc + n)) ≠ 0 := K.natCast_ne_zero (by omega)
      have hdiv : K.der v (c' / ((j + 2 : ℕ) : K (nc + n))) = 0 := by
        rw [← K.derivation_apply, Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _),
          K.derivation_apply, hc', smul_zero]
      set q₀ := DensePoly.monomial (j + 2) (c' / ((j + 2 : ℕ) : K (nc + n))) +
        DensePoly.monomial (j + 1) b' with hq₀
      have hq₀c : ∀ i, q₀.coeff i = (if j + 2 = i then c' / ((j + 2 : ℕ) : K (nc + n)) else 0) +
          if j + 1 = i then b' else 0 := fun i => by
        rw [hq₀, ← coeff_toPolynomial, toPolynomial_add,
          toPolynomial_monomial, toPolynomial_monomial, Polynomial.coeff_add,
          coeff_monomial_apply, coeff_monomial_apply]
      have hp' : (p - polyD v (.prim w₀) q₀).size ≤ j + 1 := by
        refine size_le_of_coeff_eq_zero fun i hi => ?_
        change _ = (0 : K (nc + n))
        rw [← coeff_toPolynomial, toPolynomial_sub, Polynomial.coeff_sub,
          coeff_toPolynomial, coeff_toPolynomial, coeff_polyD_prim, hq₀c, hq₀c]
        rcases Nat.lt_or_ge i (j + 2) with hlt | hge
        · have hi' : i = j + 1 := by omega
          subst hi'
          simp only [show ¬ (j + 2 = j + 1) from by omega, ite_true, ite_false, zero_add,
            add_zero, show j + 1 + 1 = j + 2 from rfl, show ¬ (j + 1 = j + 2) from by omega]
          rw [div_mul_cancel₀ _ hn0, hab]
          ring
        · rw [DensePoly.coeff_eq_zero_of_size_le p (by omega)]
          rcases Nat.lt_or_ge i (j + 3) with hlt' | hge'
          · have hi' : i = j + 2 := by omega
            subst hi'
            simp only [ite_true, show ¬ (j + 1 = j + 2) from by omega, ite_false, add_zero,
              show ¬ (j + 2 = j + 2 + 1) from by omega, show ¬ (j + 1 = j + 2 + 1) from by omega,
              zero_mul, hdiv]
            exact sub_zero _
          · simp only [show ¬ (j + 2 = i) from by omega, show ¬ (j + 1 = i) from by omega,
              show ¬ (j + 2 = i + 1) from by omega, show ¬ (j + 1 = i + 1) from by omega,
              ite_false, add_zero, zero_mul, K.der_zero]
            exact sub_zero _
      have hLF' : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1)
          ((Monomial.prim w₀).tower v i))
          (K.val k (n := n + 1) (K.evalGen (p - polyD v (.prim w₀) q₀))) := by
        rw [K.evalGen_sub, ← K.der_evalGen, map_sub, K.val_der]
        exact hLF.sub (HasLiouvilleForm.der _)
      obtain ⟨q', e₀, g₀, hrec, he₀, hid⟩ := ih _ (q + q₀) hp' hLF'
      refine ⟨q', e₀, g₀, ?_, he₀, ?_⟩
      · simp only [primPoly, hli]
        exact hrec
      · have e1 : K.evalGen (p - polyD v (.prim w₀) q₀) =
            K.evalGen p - K.der ((Monomial.prim w₀).tower v) (K.evalGen q₀) := by
          rw [K.evalGen_sub, K.der_evalGen]
        have e2 : K.der ((Monomial.prim w₀).tower v) (K.evalGen (q + q₀)) =
            K.der ((Monomial.prim w₀).tower v) (K.evalGen q) +
              K.der ((Monomial.prim w₀).tower v) (K.evalGen q₀) := by
          rw [K.evalGen_add, K.der_add]
        rw [e1, e2] at hid
        linear_combination hid

end Primitive

section Hyperexponential

variable {w₀ : K (nc + n)}

/-- The Laurent part is integrated term by term when each Risch equation has a solution. -/
theorem laurentIntegrate_spec (hB : B.Spec k v) :
    ∀ ts : List (ℤ × K (nc + n)),
      (∀ t ∈ ts, ∃ y : Model k n, modelDer (fun i => K.val k (v i)) y +
        K.val k ((t.1 : K (nc + n)) * w₀) * y = K.val k t.2) →
      ∃ Y, laurentIntegrate B w₀ ts = some Y ∧
        K.der ((Monomial.hexp w₀).tower v) Y =
          (ts.map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum := by
  intro ts
  induction ts with
  | nil => intro _; exact ⟨0, rfl, by simp [K.der_zero]⟩
  | cons t ts ih =>
    intro h
    obtain ⟨Y₀, hY₀, hdY₀⟩ := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    obtain ⟨y₀, hy₀⟩ := h t List.mem_cons_self
    obtain ⟨i, a⟩ := t
    cases hr : B.risch ((i : K (nc + n)) * w₀) a with
    | none => exact absurd hy₀ (hB.risch_complete hr y₀)
    | some y =>
      have hy := hB.risch_sound hr
      refine ⟨K.lift y * K.gen 0 ^ i + Y₀, ?_, ?_⟩
      · simp only [laurentIntegrate, hr, hY₀]
      · rw [K.der_add, K.der_mul, K.der_tower_lift, der_hexp_zpow, hdY₀, List.map_cons,
          List.sum_cons, ← hy]
        simp only [← K.liftHom_apply, map_add, map_mul, map_intCast]
        ring

/-- The Laurent polynomial `p + s / θᵏ` is integrated when it has a Liouville form. -/
theorem laurent_spec (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hw : ∃ u : K (nc + n), K.der v u = w₀) {p s : DensePoly (K (nc + n))} {e : ℕ}
    (hsp : s.size ≤ e)
    (hLF : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i))
      (K.val k (n := n + 1) (K.evalGen p + K.join s (DensePoly.monomial e 1)))) :
    ∃ Y e₀, laurentIntegrate B w₀ (laurentTerms p s e) = some Y ∧
      B.integrate (p.coeff 0) = .elementary e₀ ∧
      K.evalGen p + K.join s (DensePoly.monomial e 1) =
        K.der ((Monomial.hexp w₀).tower v) Y + K.lift (p.coeff 0) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  -- in the model, the Laurent polynomial is `s / θᵏ`
  have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
  have ht : (toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
      C (K.val k w₀) * X := by
    rw [Monomial.deriv, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
  rw [ht] at hc
  have hmono : (toPolynomial (DensePoly.monomial e (1 : K (nc + n)))).map (K.val k) =
      X ^ e := by
    rw [toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul,
      Polynomial.map_pow, Polynomial.map_X]
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hval : K.val k (n := n + 1) (K.evalGen p + K.join s (DensePoly.monomial e 1)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
          ((toPolynomial p).map (K.val k) * X ^ e +
            (toPolynomial s).map (K.val k)) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ e := by
    rw [map_add, K.join, map_div₀, K.val_evalGen, K.val_evalGen, K.val_evalGen, hmono, map_add,
      map_mul, map_pow]
    field_simp
  rw [hval, modelDer_tower, ht] at hLF
  obtain ⟨hcoef, c, hcD, hcLF⟩ := hexp_coeff hc hLF
  have hsF : ∀ i, ((toPolynomial p).map (K.val k) * X ^ e +
      (toPolynomial s).map (K.val k)).coeff i =
        (if e ≤ i then K.val k (p.coeff (i - e)) else 0) +
          K.val k (s.coeff i) := fun i => by
    rw [Polynomial.coeff_add, coeff_mul_X_pow', coeff_map, coeff_map, coeff_toPolynomial,
      coeff_toPolynomial]
  have hsp0 : ∀ i, e ≤ i → K.val k (s.coeff i) = 0 := fun i hi => by
    rw [DensePoly.coeff_eq_zero_of_size_le _ (by omega)]
    exact map_zero _
  -- the Risch equations of the Laurent terms have solutions
  have hterms : ∀ t ∈ laurentTerms p s e, ∃ y : Model k n,
      modelDer (fun i => K.val k (v i)) y + K.val k ((t.1 : K (nc + n)) * w₀) * y =
        K.val k t.2 := by
    intro t ht
    unfold laurentTerms at ht
    obtain ⟨ht, -⟩ := List.mem_filter.mp ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      obtain ⟨-, hi0⟩ := List.mem_filter.mp hi
      have hi0 : i ≠ 0 := by simpa using hi0
      obtain ⟨y, hy⟩ := hcoef (i + e) (by omega)
      refine ⟨y, ?_⟩
      rw [hsF, ite_eq_left (by omega : e ≤ i + e), Nat.add_sub_cancel,
        hsp0 _ (by omega), add_zero] at hy
      rw [map_mul, map_intCast]
      convert hy using 3
      push_cast
      ring
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hj
      obtain ⟨y, hy⟩ := hcoef j (by omega)
      refine ⟨y, ?_⟩
      rw [hsF, ite_eq_right (by omega : ¬ e ≤ j), zero_add] at hy
      rw [map_mul, map_intCast]
      exact hy
  obtain ⟨Y, hY, hdY⟩ := laurentIntegrate_spec k hB _ hterms
  -- the constant term has a Liouville form below
  have hLF0 : HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k (p.coeff 0)) := by
    obtain ⟨u, hu⟩ := hw
    have e1 : ((toPolynomial p).map (K.val k) * X ^ e +
        (toPolynomial s).map (K.val k)).coeff e = K.val k (p.coeff 0) := by
      rw [hsF, ite_eq_left le_rfl, Nat.sub_self, hsp0 _ le_rfl, add_zero]
    have e2 : c * K.val k w₀ = modelDer (fun i => K.val k (v i)) (c * K.val k u) := by
      rw [Derivation.leibniz, hcD, smul_zero, add_zero, smul_eq_mul, ← K.val_der, hu]
    have h2 := hcLF.add (HasLiouvilleForm.der (D := modelDer fun i => K.val k (v i))
      (c * K.val k u))
    rwa [← e2, sub_add_cancel, e1] at h2
  cases hint : B.integrate (p.coeff 0) with
  | nonelementary => exact absurd hLF0 (hB.integrate_complete hint)
  | elementary e₀ =>
    refine ⟨Y, e₀, hY, rfl, ?_⟩
    rw [hdY, laurentTerms_sum p s e hsp]
    ring

end Hyperexponential

variable {m : Monomial (K (nc + n))}

/-- The part `p + s / θᵏ` is integrated when it has a Liouville form: it is `D y + g₀`, with `g₀`
integrated below by `e₀`. -/
theorem integratePoly_spec (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hm : StepGen v m) {p s : DensePoly (K (nc + n))} {e : ℕ} (hs : s.size ≤ e)
    (he : ∀ w₀, m = .prim w₀ → e = 0)
    (hLF : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (K.val k (n := n + 1) (K.evalGen p + K.join s (DensePoly.monomial e 1)))) :
    ∃ y e₀ g₀, integratePoly B v m p s e = some (y, e₀) ∧ e₀.deriv (K.der v) = some g₀ ∧
      K.evalGen p + K.join s (DensePoly.monomial e 1) = K.der (m.tower v) y + K.lift g₀ := by
  cases m with
  | prim w₀ =>
    obtain rfl : s = 0 := (DensePoly.size_eq_zero_iff _).mp (by have := he w₀ rfl; omega)
    have h0 : K.join (0 : DensePoly (K (nc + n))) (DensePoly.monomial e 1) = 0 := by
      rw [K.join, K.evalGen_zero, zero_div]
    rw [h0, add_zero] at hLF ⊢
    obtain ⟨q, e₀, g₀, hpp, he₀, hid⟩ := primPoly_spec k hB hk hm (p.size - 1) p 0 (by omega) hLF
    rw [K.evalGen_zero, K.der_zero, add_zero] at hid
    exact ⟨_, _, g₀, by rw [integratePoly, hpp]; rfl, he₀, hid⟩
  | hexp w₀ =>
    obtain ⟨Y, e₀, hY, hint, hid⟩ := laurent_spec k hB hk hm hs hLF
    exact ⟨_, _, _, by simp only [integratePoly, hY, hint], hB.integrate_sound hint, hid⟩

variable [IsAlgClosed k]

/-- The answer a step assembles passes the check: `y` and the logarithmic part at the step, and
an answer `e₀` from below that passes its own check. -/
theorem Elementary.deriv_assemble
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {ts : List (DensePoly (K (nc + (n + 1))) × DensePoly (K (nc + (n + 1))))}
    {L : K (nc + (n + 1))} (hL : logsDeriv (K.der (m.tower v)) ts = some L)
    {e₀ : Elementary (nc + n)} {g₀ : K (nc + n)} (he₀ : e₀.deriv (K.der v) = some g₀)
    (y : K (nc + (n + 1))) :
    (⟨y + K.lift e₀.rational, ts ++ e₀.lift.logs⟩ : Elementary (nc + (n + 1))).deriv
      (K.der (m.tower v)) = some (K.der (m.tower v) y + L + K.lift g₀) := by
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp he₀
  have h2 := logsDeriv_lift k v m hk e₀.logs y₀ hy₀
  unfold Elementary.deriv
  simp only [Elementary.lift]
  rw [logsDeriv_append _ hL h2, Option.map_some, K.der_add, K.der_tower_lift, ← K.liftHom_apply,
    ← K.liftHom_apply, ← K.liftHom_apply, map_add]
  congr 1
  ring

/-- **Integration at a step is complete**: in an admissible tower over an algebraically closed
`k`, with the level below meeting its specification, an integrand with a Liouville form has an
elementary answer. -/
theorem integrateStep_complete (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hm : StepGen v m) {f : K (nc + (n + 1))}
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k f)) :
    ∃ e, integrateStep B v m f = .elementary e := by
  obtain ⟨hr, hh⟩ := hermiteReduce_isSome_of_admissible v m k hk f
  obtain ⟨lp, hlp⟩ := logPart_found k v m hk (nc' := nc) hh hf
  obtain ⟨hfeq, -, -, -, -⟩ := hermiteReduce_spec v m hh
  obtain ⟨hjoin, hL⟩ := logPart_spec v m hlp
  set p := hr.poly + lp.poly with hp
  set r := K.evalGen p + K.join hr.special (DensePoly.monomial hr.k 1) with hrdef
  have hfr : f = K.der (m.tower v) hr.g + r + lp.deriv := by
    rw [hfeq, hjoin, hrdef, hp, K.evalGen_add]
    ring
  have hLF : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (K.val k r) := by
    have e : r = f - K.der (m.tower v) hr.g - lp.deriv := by
      rw [hfr]
      ring
    rw [e, map_sub, map_sub, K.val_der]
    refine (hf.sub (HasLiouvilleForm.der _)).sub ?_
    exact Elementary.hasLiouvilleForm k _ hk (e := ⟨0, lp.terms⟩)
      (by rw [Elementary.deriv, hL, Option.map_some, K.der_zero, zero_add])
  obtain ⟨y, e₀, g₀, hy, he₀, hid⟩ := integratePoly_spec k hB hk hm
    (hermiteReduce_special_size v m hh)
    (fun w₀ hw₀ => by subst hw₀; exact hermiteReduce_k_prim v hh) hLF
  have hcheck := Elementary.deriv_assemble k hk hL he₀ (hr.g + y)
  have hfinal : K.der (m.tower v) (hr.g + y) + lp.deriv + K.lift g₀ = f := by
    rw [hfr, hrdef, hid, K.der_add]
    ring
  rw [hfinal] at hcheck
  refine ⟨⟨hr.g + y + K.lift e₀.rational, lp.terms ++ e₀.lift.logs⟩, ?_⟩
  simp only [integrateStep, hh, hlp, ← hp, hy, hcheck, beq_self_eq_true, ↓reduceIte]

/-- At a step, `nonelementary` means that the integrand has no Liouville form. -/
theorem integrateStep_nonelementary (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hm : StepGen v m) {f : K (nc + (n + 1))} (h : integrateStep B v m f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k f) :=
  fun hf => by
    obtain ⟨e, he⟩ := integrateStep_complete k hB hk hm hf
    rw [he] at h
    exact absurd h (by simp)

end StepPart

end SympyProofs.Calculus.RischExpLog
