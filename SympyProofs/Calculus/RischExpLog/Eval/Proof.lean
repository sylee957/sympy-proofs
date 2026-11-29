module

public import SympyProofs.Calculus.RischExpLog.Eval.Program

/-! The value at a point of the newest variable is a ring homomorphism on the elements that have
one, and a representative gives the value from `split`.

* **Regular elements.** For a field `F`, an injective `ε : F[X] →+* L` and `t ∈ F`, the `x` with
  `x ε(D) = ε(N)` for polynomials `N` and `D` with `D(t) ≠ 0` form a subring of `L`, on which
  `N(t) / D(t)` is a ring homomorphism (`localSub`, `localHom`): two such pairs have
  `N₁ D₂ = N₂ D₁`.
* **One step of a tower.** `ε` is the evaluation `genEval` at the newest variable, injective
  through `stepHom`. A value from `split` is the value of `localHom` (`K.splitValue_spec`).
* **On representatives.** For `x = P / Q` and `(N, D) = split x`, `P D = N Q`, so the coprime `D`
  divides `Q`. When `Q(t) ≠ 0`, also `D(t) ≠ 0` and `P(t) / Q(t) = N(t) / D(t)`. When `Q(t) = 0`
  and `P(t) ≠ 0`, `D(t) ≠ 0` would give `P(t) D(t) = 0`. So `Frac.valueNewest` is the value from
  `split` (`Frac.valueNewest_eq`), and lifts to `K.valueNewest`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

section Local

variable {F L : Type} [Field F] [CommRing L] (ε : F[X] →+* L) (t : F)

/-- The elements `x` of `L` with `x ε(D) = ε(N)` for polynomials `N` and `D` with `D(t) ≠ 0`. -/
def localSub : Subring L where
  carrier := {x | ∃ N D : F[X], D.eval t ≠ 0 ∧ x * ε D = ε N}
  mul_mem' := by
    rintro x y ⟨N₁, D₁, h₁, e₁⟩ ⟨N₂, D₂, h₂, e₂⟩
    refine ⟨N₁ * N₂, D₁ * D₂, by rw [eval_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, ← e₁, ← e₂]
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨N₁, D₁, h₁, e₁⟩ ⟨N₂, D₂, h₂, e₂⟩
    refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, by rw [eval_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨N, D, h, e⟩
    exact ⟨-N, D, h, by rw [map_neg, ← e, neg_mul]⟩

variable {ε t}

theorem mem_localSub {x : L} :
    x ∈ localSub ε t ↔ ∃ N D : F[X], D.eval t ≠ 0 ∧ x * ε D = ε N := Iff.rfl

theorem exists_pair_of_mem {x : L} (hx : x ∈ localSub ε t) :
    ∃ p : F[X] × F[X], p.2.eval t ≠ 0 ∧ x * ε p.2 = ε p.1 :=
  let ⟨N, D, h, e⟩ := hx
  ⟨(N, D), h, e⟩

/-- The value `N(t) / D(t)` of an element of `localSub`, for a chosen `N` and `D`. -/
noncomputable def localValue (x : localSub ε t) : F :=
  (exists_pair_of_mem x.2).choose.1.eval t / (exists_pair_of_mem x.2).choose.2.eval t

/-- The value does not depend on `N` and `D`. -/
theorem localValue_eq (hε : Function.Injective ε) (x : localSub ε t) {N D : F[X]}
    (hD : D.eval t ≠ 0) (e : x.1 * ε D = ε N) : localValue x = N.eval t / D.eval t := by
  obtain ⟨hD₀, e₀⟩ := (exists_pair_of_mem x.2).choose_spec
  unfold localValue
  generalize (exists_pair_of_mem x.2).choose = p at hD₀ e₀ ⊢
  have h : p.1 * D = N * p.2 := by
    apply hε
    rw [map_mul, map_mul, ← e₀, ← e]
    ring
  rw [div_eq_div_iff hD₀ hD, ← eval_mul, ← eval_mul, h]

/-- The value as a ring homomorphism. -/
noncomputable def localHom (hε : Function.Injective ε) : localSub ε t →+* F where
  toFun := localValue
  map_one' := by
    rw [localValue_eq hε 1 (N := 1) (D := 1) (by simp) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨N₁, D₁, h₁, e₁⟩ := mem_localSub.mp x.2
    obtain ⟨N₂, D₂, h₂, e₂⟩ := mem_localSub.mp y.2
    rw [localValue_eq hε x h₁ e₁, localValue_eq hε y h₂ e₂,
      localValue_eq hε (x * y) (N := N₁ * N₂) (D := D₁ * D₂)
        (by rw [eval_mul]; exact mul_ne_zero h₁ h₂)
        (by rw [Subring.coe_mul, map_mul, map_mul, ← e₁, ← e₂]; ring),
      eval_mul, eval_mul, mul_div_mul_comm]
  map_zero' := by
    rw [localValue_eq hε 0 (N := 0) (D := 1) (by simp) (by simp)]
    simp
  map_add' x y := by
    obtain ⟨N₁, D₁, h₁, e₁⟩ := mem_localSub.mp x.2
    obtain ⟨N₂, D₂, h₂, e₂⟩ := mem_localSub.mp y.2
    rw [localValue_eq hε x h₁ e₁, localValue_eq hε y h₂ e₂,
      localValue_eq hε (x + y) (N := N₁ * D₂ + N₂ * D₁) (D := D₁ * D₂)
        (by rw [eval_mul]; exact mul_ne_zero h₁ h₂)
        (by rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]; ring),
      div_add_div _ _ h₁ h₂, eval_add, eval_mul, eval_mul, eval_mul]
    ring

theorem localHom_eq (hε : Function.Injective ε) (x : localSub ε t) {N D : F[X]}
    (hD : D.eval t ≠ 0) (e : x.1 * ε D = ε N) : localHom hε x = N.eval t / D.eval t :=
  localValue_eq hε x hD e

end Local

section Step

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {k : ℕ}

/-- A polynomial over `K R k` at the newest variable of `K R (k + 1)`. -/
noncomputable def genEval (k : ℕ) : (K R k)[X] →+* K R (k + 1) :=
  eval₂RingHom K.liftHom (K.gen 0)

theorem stepHom_genEval (p : (K R k)[X]) :
    K.stepHom (genEval k p) = algebraMap (K R k)[X] (RatFunc (K R k)) p := by
  rw [genEval, coe_eval₂RingHom, hom_eval₂, K.stepHom_gen_zero]
  conv_rhs => rw [← eval₂_C_X (p := p), hom_eval₂]
  congr 1
  ext x
  simp only [RingHom.comp_apply, K.liftHom_apply, K.stepHom_lift]
  rfl

theorem genEval_injective (k : ℕ) : Function.Injective (genEval (R := R) k) := fun p q h => by
  have h' := congrArg K.stepHom h
  rw [stepHom_genEval, stepHom_genEval] at h'
  exact IsFractionRing.injective (K R k)[X] (RatFunc (K R k)) h'

theorem evalGen_eq_genEval (P : DensePoly (K R k)) :
    K.evalGen P = genEval k (Bridge.toPolynomial P) :=
  K.stepHom_injective (by rw [K.stepHom_evalGen, stepHom_genEval])

theorem ofPoly_eq_genEval (p : Poly (k + 1) R) :
    K.ofPoly p = genEval k (Bridge.toPolynomial (K.polyView p)) :=
  K.stepHom_injective (by rw [K.stepHom_ofPoly, K.ratEmbed_toMvPolynomial, stepHom_genEval])

/-- `x ε(D) = ε(N)` for the parts `(N, D)` of `split x`. -/
theorem mul_genEval_split (x : K R (k + 1)) :
    x * genEval k (Bridge.toPolynomial (K.split x).2) =
      genEval k (Bridge.toPolynomial (K.split x).1) := by
  have hne : K.evalGen (K.split x).2 ≠ 0 := by
    rw [evalGen_eq_genEval]
    exact (map_ne_zero_iff _ (genEval_injective k)).mpr (K.split_snd_monic x).ne_zero
  rw [← evalGen_eq_genEval, ← evalGen_eq_genEval]
  calc x * K.evalGen (K.split x).2 =
        K.join (K.split x).1 (K.split x).2 * K.evalGen (K.split x).2 := by rw [K.join_split]
    _ = K.evalGen (K.split x).1 := by rw [K.join, div_mul_cancel₀ _ hne]

theorem K.splitValue_eq (t : ℕ) (x : K R (k + 1)) :
    K.splitValue t x =
      if (Bridge.toPolynomial (K.split x).2).eval (t : K R k) = 0 then none
      else some ((Bridge.toPolynomial (K.split x).1).eval (t : K R k) /
        (Bridge.toPolynomial (K.split x).2).eval (t : K R k)) := by
  simp only [K.splitValue, Bridge.eval_toPolynomial, DensePoly.eval_eq_evalImpl, beq_iff_eq]

theorem K.splitValue_zero (t : ℕ) : K.splitValue t (0 : K R (k + 1)) = some 0 := by
  rw [K.splitValue_eq, (K.toPolynomial_split 0).1, (K.toPolynomial_split 0).2, map_zero,
    RatFunc.num_zero, RatFunc.denom_zero, eval_one, eval_zero, zero_div]
  simp

/-- A value from `split` is the value of an element of `localSub`. -/
theorem K.splitValue_spec {t : ℕ} {x : K R (k + 1)} {y : K R k}
    (h : K.splitValue t x = some y) :
    ∃ hx : x ∈ localSub (genEval k) (t : K R k), localHom (genEval_injective k) ⟨x, hx⟩ = y := by
  rw [K.splitValue_eq] at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  exact ⟨⟨_, _, h0, mul_genEval_split x⟩, localHom_eq _ _ h0 (mul_genEval_split x)⟩

theorem ofPoly_C_natCast (t : ℕ) : K.ofPoly (Poly.C (t : R) : Poly k R) = (t : K R k) := by
  apply K.toModel_injective
  rw [K.toModel_ofPoly, K.toModel_natCast]
  simp [Poly.toModel, Poly.C]

/-- `ofPoly` of a value over `Poly k R` is the value of the image over `K R k`. -/
theorem ofPoly_evalImpl (P : DensePoly (Poly k R)) (t : ℕ) :
    K.ofPoly (P.evalImpl (Poly.C (t : R))) =
      ((Bridge.toPolynomial P).map K.ofPolyHom).eval (t : K R k) := by
  rw [← ofPoly_C_natCast, eval_map, ← K.ofPolyHom_apply (Poly.C _), eval₂_at_apply,
    K.ofPolyHom_apply, Bridge.eval_toPolynomial, DensePoly.eval_eq_evalImpl]

/-- On a representative, `Frac.valueNewest` is the value from `split`. -/
theorem Frac.valueNewest_eq (t : ℕ) (a : Frac (k + 1) R) :
    Frac.valueNewest t a = K.splitValue t (K.mk a) := by
  by_cases hden : a.den = 0
  · have hx : K.mk a = 0 := by rw [K.mk_eq_div, hden, K.ofPoly_zero, div_zero]
    rw [hx, K.splitValue_zero]
    simp [Frac.valueNewest, hden]
  set P := Bridge.toPolynomial (K.polyView a.num)
  set Q := Bridge.toPolynomial (K.polyView a.den)
  set N := Bridge.toPolynomial (K.split (K.mk a)).1
  set D := Bridge.toPolynomial (K.split (K.mk a)).2
  have hxQ : K.mk a * genEval k Q = genEval k P := by
    rw [← ofPoly_eq_genEval, ← ofPoly_eq_genEval, K.mk_eq_div,
      div_mul_cancel₀ _ (K.ofPoly_eq_zero.not.mpr hden)]
  have hcross : P * D = N * Q := genEval_injective k (by
    rw [map_mul, map_mul, ← hxQ, ← mul_genEval_split (K.mk a)]
    ring)
  have hDQ : D ∣ Q := (K.split_isCoprime (K.mk a)).symm.dvd_of_dvd_mul_right
    ⟨P, by rw [mul_comm Q N, ← hcross, mul_comm]⟩
  have hq : K.ofPoly ((Poly.toUni a.den).evalImpl (Poly.C (t : R))) = Q.eval (t : K R k) := by
    rw [ofPoly_evalImpl, ← K.toPolynomial_polyView]
  have hp : K.ofPoly ((Poly.toUni a.num).evalImpl (Poly.C (t : R))) = P.eval (t : K R k) := by
    rw [ofPoly_evalImpl, ← K.toPolynomial_polyView]
  have ht := congrArg (eval (t : K R k)) hcross
  rw [eval_mul, eval_mul] at ht
  have hsv := K.splitValue_eq t (K.mk a)
  by_cases hq0 : (Poly.toUni a.den).evalImpl (Poly.C (t : R)) = 0
  · have hQt : Q.eval (t : K R k) = 0 := by rw [← hq, hq0, K.ofPoly_zero]
    by_cases hp0 : (Poly.toUni a.num).evalImpl (Poly.C (t : R)) = 0
    · simp [Frac.valueNewest, hden, hq0, hp0]
    · have hPt : P.eval (t : K R k) ≠ 0 := by rw [← hp]; exact K.ofPoly_eq_zero.not.mpr hp0
      have hDt : D.eval (t : K R k) = 0 := by
        by_contra hDt
        rw [hQt, mul_zero] at ht
        exact hPt ((mul_eq_zero.mp ht).resolve_right hDt)
      rw [hsv]
      simp [Frac.valueNewest, hden, hq0, hp0, D, hDt]
  · have hQt : Q.eval (t : K R k) ≠ 0 := by rw [← hq]; exact K.ofPoly_eq_zero.not.mpr hq0
    have hDt : D.eval (t : K R k) ≠ 0 := by
      obtain ⟨E, hE⟩ := hDQ
      intro h0
      exact hQt (by rw [hE, eval_mul, h0, zero_mul])
    rw [hsv]
    simp only [Frac.valueNewest, hden, hq0, beq_iff_eq, bne_iff_ne, ne_eq, not_false_eq_true,
      ↓reduceIte]
    split_ifs with h0
    · exact absurd h0 hDt
    · rw [K.mk_eq_div]
      congr 1
      change _ / _ = N.eval (t : K R k) / D.eval (t : K R k)
      rw [hp, hq, div_eq_div_iff hQt hDt, ht]

/-- `x` at `t` in the newest variable, read on a representative by `Frac.valueNewest`, which is
the value from `split`. -/
def K.valueNewest (t : ℕ) : K R (k + 1) → Option (K R k) :=
  Quotient.lift (Frac.valueNewest t) fun a b h => by
    rw [Frac.valueNewest_eq, Frac.valueNewest_eq]
    exact congrArg _ (Quotient.sound h)

theorem K.valueNewest_eq (t : ℕ) (x : K R (k + 1)) : K.valueNewest t x = K.splitValue t x := by
  induction x using K.ind with
  | h a => exact Frac.valueNewest_eq t a

end Step

end SympyProofs.Calculus.RischExpLog
