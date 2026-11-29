module

public import SympyProofs.Calculus.RischExpLog.Special.Program
public import SympyProofs.Calculus.RischExpLog.Denominator.Proof
public import SympyProofs.Calculus.RischExpLog.Bound.Proof

/-! The special denominator and the polynomial right side are correct, in the model.

* A combination with constant coefficients of proper fractions is a proper fraction over the
  product of the denominators. When it is also a polynomial over a power of `θ`, and the
  denominators are prime to `θ`, it is `0`. So the normal fractional parts of the right sides
  cancel whenever `a z′ + b z` is a polynomial over a power of `θ`.
* For `θ = exp u`, `(p / θᵗ)′ = (p′ − t u′ p) / θᵗ`, and `D y − t u′ y ≠ 0` for `t ≥ 1`. In
  `a z′ + b z = Σⱼ cⱼ Gⱼ`, multiplied by a power of `θ`, a pole of `z` of order `t` above the bound
  leaves `θ` dividing the lowest term `bₙ(0) p(0)` when `k_b ≥ 1`, or dividing
  `a(0) (p(0)′ − t u′ p(0)) + bₙ(0) p(0)` when `k_b = 0`. The first is impossible, and the second
  makes `−bₙ(0) / a(0) + t u′` a logarithmic derivative, so `t` is the integer from
  `logRelations`.
* With `r = θˢ z`, `A r′ + B r = θ^{s + k_b} (a z′ + b z)`, and `θ^{s + k_b}` times a Laurent part
  is the polynomial `Hⱼ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Fraction

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- A combination with constant coefficients of proper fractions is a proper fraction over the
product of the denominators. -/
theorem listDot_proper (cs : List F) (ps : List (F[X] × F[X]))
    (hps : ∀ p ∈ ps, p.2 ≠ 0 ∧ p.1.degree < p.2.degree) :
    ∃ R : F[X], R.degree < (ps.map Prod.snd).prod.degree ∧
      listDot (cs.map fun c => algebraMap F[X] L (C c))
        (ps.map fun p => algebraMap F[X] L p.1 / algebraMap F[X] L p.2) =
        algebraMap F[X] L R / algebraMap F[X] L (ps.map Prod.snd).prod := by
  induction ps generalizing cs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨hp0, hpdeg⟩ := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.2 ≠ 0 ∧ q.1.degree < q.2.degree :=
      fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hE0 : (ps.map Prod.snd).prod ≠ 0 := List.prod_ne_zero fun h0 => by
      obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0
      exact (hps' q hq).1 hq0
    have hEL := algebraMap_ne_zero (A := F[X]) (F := L) hE0
    have hpL := algebraMap_ne_zero (A := F[X]) (F := L) hp0
    have hEbot : (ps.map Prod.snd).prod.degree ≠ ⊥ := degree_ne_bot.mpr hE0
    cases cs with
    | nil =>
      refine ⟨0, ?_, by simp⟩
      rw [degree_zero, bot_lt_iff_ne_bot, List.map_cons, List.prod_cons, degree_ne_bot]
      exact mul_ne_zero hp0 hE0
    | cons c cs =>
      obtain ⟨R, hR, hRe⟩ := ih cs hps'
      refine ⟨C c * p.1 * (ps.map Prod.snd).prod + R * p.2, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, degree_mul]
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · by_cases hc : c = 0
          · rw [hc, C_0, zero_mul, zero_mul, degree_zero, bot_lt_iff_ne_bot]
            exact (WithBot.add_ne_bot.mpr ⟨degree_ne_bot.mpr hp0, hEbot⟩)
          · rw [degree_mul, degree_C_mul hc]
            exact WithBot.add_lt_add_right hEbot hpdeg
        · rw [degree_mul, add_comm]
          exact WithBot.add_lt_add_left (degree_ne_bot.mpr hp0) hR
      · rw [List.map_cons, List.map_cons, listDot_cons, hRe, List.map_cons, List.prod_cons,
          map_add, map_mul, map_mul, map_mul, map_mul]
        field_simp

/-- A proper fraction that is a polynomial over a power of `θ` is `0`, when its denominator is
prime to `θ` or the power is `θ⁰`. -/
theorem eq_zero_of_proper {R E P : F[X]} (hE : E ≠ 0) (hdeg : R.degree < E.degree) {T : ℕ}
    (hX : T = 0 ∨ ¬ X ∣ E)
    (h : algebraMap F[X] L R / algebraMap F[X] L E * algebraMap F[X] L X ^ T =
      algebraMap F[X] L P) : R = 0 := by
  have hEL := algebraMap_ne_zero (A := F[X]) (F := L) hE
  have h' : R * X ^ T = P * E := IsFractionRing.injective F[X] L (by
    rw [map_mul, map_mul, map_pow, ← h]
    field_simp)
  have hdvd : E ∣ R * X ^ T := ⟨P, by rw [h', mul_comm]⟩
  have hER : E ∣ R := by
    rcases hX with rfl | hX
    · simpa using hdvd
    · exact (((irreducible_X.coprime_iff_not_dvd).mpr hX).symm.pow_right).dvd_of_dvd_mul_right
        hdvd
  exact eq_zero_of_dvd_of_degree_lt hER hdeg

/-- `p / θᵀ` with `p` prime to `θ`, or a polynomial. -/
theorem laurent_reduce (p : F[X]) (T : ℕ) :
    ∃ (p' : F[X]) (t : ℕ), algebraMap F[X] L p / algebraMap F[X] L X ^ T =
      algebraMap F[X] L p' / algebraMap F[X] L X ^ t ∧ (t = 0 ∨ p'.coeff 0 ≠ 0) := by
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  by_cases hp : p = 0
  · exact ⟨0, 0, by simp [hp], Or.inl rfl⟩
  obtain ⟨i, p₀, hp₀, rfl⟩ := WfDvdMonoid.max_power_factor hp irreducible_X
  by_cases hiT : T ≤ i
  · refine ⟨X ^ (i - T) * p₀, 0, ?_, Or.inl rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = T + j := ⟨i - T, by omega⟩
    rw [Nat.add_sub_cancel_left, map_mul, map_mul, map_pow, map_pow, pow_add, pow_zero, div_one]
    field_simp
  · refine ⟨p₀, T - i, ?_, Or.inr fun h => hp₀ (X_dvd_iff.mpr h)⟩
    obtain ⟨j, rfl⟩ : ∃ j, T = i + j := ⟨T - i, by omega⟩
    rw [Nat.add_sub_cancel_left, map_mul, map_pow, pow_add]
    field_simp

end Fraction

section Hexp

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

/-- `(p / θᵗ)′ = (p′ − t w p) / θᵗ` for `θ′ = w θ`. -/
theorem stepDer_div_X_pow (p : F[X]) (t : ℕ) :
    stepDer D (algebraMap F[X] L (C w * X)) (algebraMap F[X] L p / algebraMap F[X] L X ^ t) =
      algebraMap F[X] L (polyDelta D (C w * X) p - (t : F[X]) * C w * p) /
        algebraMap F[X] L X ^ t := by
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  rw [der_div, stepDer_algebraMap_delta, Derivation.leibniz_pow, stepDer_X]
  rcases t with _ | t
  · simp
  · rw [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, map_sub, map_mul, map_mul, map_mul,
      map_natCast]
    field_simp
    ring

variable [CharZero F]

omit [CharZero F] in
/-- For `θ = exp u` with no new constants, `D y − t w y ≠ 0` for `y ≠ 0` and `t ≥ 1`: `y θ⁻ᵗ` is
not a constant. -/
theorem hexp_der_sub_ne [CharZero F]
    (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X)))) {y : F} (hy : y ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) : D y - t * w * y ≠ 0 := by
  intro h
  apply hexp_der_ne hc (inv_ne_zero hy) ht
  have hinv := der_div D 1 y
  rw [Derivation.map_one_eq_zero, zero_mul, zero_sub, one_mul, one_div] at hinv
  rw [hinv]
  field_simp
  linear_combination -h

/-- The special bound at `θ = exp u`. Let `z = p / θᵗ` with `t ≥ 1` and `p(0) ≠ 0` solve
`a z′ + (bₙ / θ^{k_b}) z = G / θᴷ`, multiplied by `θ^{t + k_b + K}`, with `a(0) ≠ 0`, `k_b = 0`
or `bₙ(0) ≠ 0`, and `θ^μ ∣ G`. Then `t + k_b + μ ≤ K`, or `k_b = 0`, `bₙ(0) ≠ 0` and
`−bₙ(0) / a(0) + t w` is a logarithmic derivative. -/
theorem special_bound (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {a bn p G : F[X]} {kb K μ t : ℕ} (ha : a.coeff 0 ≠ 0) (hb : kb = 0 ∨ bn.coeff 0 ≠ 0)
    (hp : p.coeff 0 ≠ 0) (ht : 1 ≤ t) (hG : X ^ μ ∣ G)
    (h : X ^ (kb + K) * (a * (polyDelta D (C w * X) p - (t : F[X]) * C w * p)) +
      X ^ K * (bn * p) = X ^ (t + kb) * G) :
    t + kb + μ ≤ K ∨ (kb = 0 ∧ bn.coeff 0 ≠ 0 ∧
      IsLogDeriv D (-(bn.coeff 0 / a.coeff 0) + t * w)) := by
  by_contra hcon
  rw [not_or, not_le] at hcon
  obtain ⟨hlt, hnot⟩ := hcon
  have hdvd : X ^ (K + 1) ∣ X ^ (t + kb) * G :=
    (pow_dvd_pow X (by omega : K + 1 ≤ t + kb + μ)).trans (by
      rw [pow_add]
      exact mul_dvd_mul_left _ hG)
  rw [← h] at hdvd
  rcases Nat.eq_zero_or_pos kb with hkb | hkb
  · subst hkb
    rw [zero_add, ← mul_add, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
      X_dvd_iff] at hdvd
    rw [coeff_add, mul_coeff_zero, mul_coeff_zero, coeff_sub, coeff_polyDelta_hexp,
      mul_coeff_zero, mul_coeff_zero, coeff_C_zero] at hdvd
    simp only [Nat.cast_zero, zero_mul, add_zero, Polynomial.natCast_coeff_zero] at hdvd
    refine hnot ⟨rfl, fun hb0 => ?_, p.coeff 0, hp, ?_⟩
    · rw [hb0, zero_mul, add_zero] at hdvd
      rcases mul_eq_zero.mp hdvd with h0 | h0
      · exact ha h0
      · exact hexp_der_sub_ne hc hp ht h0
    · field_simp
      linear_combination hdvd
  · rcases hb with hb | hb
    · omega
    · have h1 : X ^ (K + 1) ∣ X ^ (kb + K) *
          (a * (polyDelta D (C w * X) p - (t : F[X]) * C w * p)) :=
        dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
      have h2 : X ^ (K + 1) ∣ X ^ K * (bn * p) := (dvd_add_right h1).mp hdvd
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h2
      rcases prime_X.dvd_or_dvd h2 with h3 | h3
      · exact hb (X_dvd_iff.mp h3)
      · exact hp (X_dvd_iff.mp h3)

end Hexp

section Parts

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

theorem polyVal_monomial_one (j : ℕ) : polyVal k (DensePoly.monomial j (1 : K R (nc + n)))
    = X ^ j := by
  rw [polyVal_monomial, map_one, ← C_mul_X_pow_eq_monomial, C_1, one_mul]

theorem val_join (N D : DensePoly (K R (nc + n))) :
    K.val k (n := n + 1) (K.join N D) = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k N) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k D) := by
  rw [K.join, map_div₀, K.val_evalGen_polyVal, K.val_evalGen_polyVal]

theorem val_join_monomial (N : DensePoly (K R (nc + n))) (j : ℕ) :
    K.val k (n := n + 1) (K.join N (DensePoly.monomial j 1)) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k N) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ j := by
  rw [val_join, polyVal_monomial_one, map_pow]

/-- Dividing out `θʲ` when it divides. -/
theorem polyVal_divTheta {P : DensePoly (K R (nc + n))} {j : ℕ} (h : X ^ j ∣ polyVal k P) :
    polyVal k (divTheta j P) * X ^ j = polyVal k P := by
  have hlow : ∀ i < j, P.coeff i = 0 := fun i hi => by
    have := (X_pow_dvd_iff.mp h) i hi
    rwa [coeff_polyVal, map_eq_zero_iff _ (K.val_injective k)] at this
  conv_rhs => rw [← divTheta_mul_monomial hlow]
  rw [polyVal_mul, polyVal_monomial_one]

/-- `Q / θᵏ` has at most a pole of order `poleOrder Q k`. -/
theorem X_pow_dvd_of_poleOrder (Q : DensePoly (K R (nc + n))) (j : ℕ) :
    X ^ (j - poleOrder Q j) ∣ polyVal k Q := by
  unfold poleOrder
  split_ifs with h0
  · have hQ : Q = 0 := (DensePoly.size_eq_zero_iff Q).mp (by simpa using h0)
    rw [hQ, polyVal_zero]
    exact dvd_zero _
  · have hQ : Q ≠ 0 := fun hQ => h0 (by simp [hQ])
    refine (pow_dvd_pow X (by omega : j - (j - ordTheta Q) ≤ ordTheta Q)).trans ?_
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_polyVal, (ordTheta_spec hQ).2 d hd, map_zero]

theorem poleOrder_le (Q : DensePoly (K R (nc + n))) (j : ℕ) : poleOrder Q j ≤ j := by
  unfold poleOrder
  split_ifs <;> omega

theorem le_maxPole {parts : List (DensePoly (K R (nc + n)) × ℕ × K R (nc + (n + 1)))} {p}
    (hp : p ∈ parts) : poleOrder p.1 p.2.1 ≤ maxPole parts :=
  le_foldr_max (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- The Laurent part and the proper fraction of `G`: `G = Q / θᵏ + F`, with `F` a proper
fraction with a normal denominator. -/
theorem laurentPart_spec (m : Monomial (K R (nc + n))) (G : K R (nc + (n + 1))) :
    K.val k G = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (laurentPart m G).1) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (laurentPart m G).2.1 +
      K.val k (n := n + 1) (laurentPart m G).2.2 ∧
    ∃ num den : DensePoly (K R (nc + n)), den ≠ 0 ∧ NormalFor m den ∧
      (Bridge.toPolynomial num).degree < (Bridge.toPolynomial den).degree ∧
      (laurentPart m G).2.2 = K.join num den := by
  obtain ⟨c, hc, hcden⟩ := canonicalRep_isSome m (K.split G).1 (split_snd_ne_zero G)
  have hlp : laurentPart m G =
      (c.poly * DensePoly.monomial c.k 1 + c.special, c.k, K.join c.num c.den) := by
    unfold laurentPart
    rw [hc]
  rw [hlp]
  obtain ⟨hspec, -⟩ := canonicalRep_spec m hc
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  refine ⟨?_, c.num, c.den, ?_, ?_, canonicalRep_num_degree m hc, rfl⟩
  · conv_lhs => rw [← K.join_split G]
    rw [hspec, map_add, map_add, K.val_evalGen_polyVal, val_join_monomial, polyVal_add,
      polyVal_mul, polyVal_monomial_one, map_add, map_mul, map_pow]
    field_simp
  · rw [hcden]
    exact normalPart_ne_zero m (split_snd_ne_zero G)
  · rw [hcden]
    exact (normalPart_spec m (split_snd_ne_zero G)).2

omit [Field k] [Algebra (K R nc) k] in
theorem laurentPart_k_prim {w₀ : K R (nc + n)} (G : K R (nc + (n + 1))) :
    (laurentPart (.prim w₀) G).2.1 = 0 := by
  obtain ⟨c, hc, -⟩ := canonicalRep_isSome (.prim w₀) (K.split G).1 (split_snd_ne_zero G)
  unfold laurentPart
  rw [hc]
  exact canonicalRep_k_prim hc

omit [Field k] [Algebra (K R nc) k] in
/-- For a primitive `θ` the right sides have no special part. -/
theorem maxPole_prim {w₀ : K R (nc + n)} :
    ∀ Gs : List (K R (nc + (n + 1))), maxPole (Gs.map (laurentPart (.prim w₀))) = 0
  | [] => rfl
  | G :: Gs => by
    have ih := maxPole_prim (w₀ := w₀) Gs
    have h0 : poleOrder (laurentPart (.prim w₀) G).1 (laurentPart (.prim w₀) G).2.1 = 0 := by
      rw [laurentPart_k_prim]
      exact Nat.eq_zero_of_le_zero (poleOrder_le _ _)
    unfold maxPole at ih ⊢
    rw [List.map_cons, List.map_cons, List.foldr_cons, ih, h0]
    rfl

theorem polyVal_divTheta_zero (j : ℕ) : polyVal k (divTheta j (0 : DensePoly (K R (nc + n))))
    = 0 := by
  ext i
  rw [coeff_polyVal, coeff_divTheta, DensePoly.coeff_zero, map_zero, coeff_zero]

/-- `b = bNum / θ^bExp` is `bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`. -/
theorem reduceLaurent_spec (bNum : DensePoly (K R (nc + n))) (bExp : ℕ) :
    K.val k (n := n + 1) (K.join bNum (DensePoly.monomial bExp 1)) =
        K.val k (n := n + 1) (K.join (reduceLaurent bNum bExp).1
          (DensePoly.monomial (reduceLaurent bNum bExp).2 1)) ∧
      ((reduceLaurent bNum bExp).2 = 0 ∨ (reduceLaurent bNum bExp).1.coeff 0 ≠ 0) := by
  unfold reduceLaurent
  dsimp only
  split_ifs with h0
  · have hb : bNum = 0 := (DensePoly.size_eq_zero_iff bNum).mp (by simpa using h0)
    subst hb
    refine ⟨?_, Or.inl (Nat.sub_self _)⟩
    rw [val_join_monomial, val_join_monomial, polyVal_zero, polyVal_divTheta_zero, map_zero,
      zero_div, zero_div]
  · have hb : bNum ≠ 0 := fun hb => h0 (by simp [hb])
    have hlow : ∀ i < min (ordTheta bNum) bExp, bNum.coeff i = 0 :=
      fun i hi => (ordTheta_spec hb).2 i (by omega)
    have hmul := divTheta_mul_monomial hlow
    have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
    refine ⟨?_, ?_⟩
    · rw [val_join_monomial, val_join_monomial]
      conv_lhs => rw [← hmul]
      rw [polyVal_mul, polyVal_monomial_one, map_mul, map_pow,
        show algebraMap (Model k n)[X] (Model k (n + 1)) X ^ bExp =
          algebraMap (Model k n)[X] (Model k (n + 1)) X ^ min (ordTheta bNum) bExp *
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (bExp - min (ordTheta bNum) bExp) by
          rw [← pow_add, Nat.add_sub_cancel' (min_le_right _ _)]]
      field_simp
    · by_cases hk : bExp - min (ordTheta bNum) bExp = 0
      · exact Or.inl hk
      · right
        have ht : min (ordTheta bNum) bExp = ordTheta bNum := by omega
        rw [coeff_divTheta, add_zero, ht]
        exact (ordTheta_spec hb).1

end Parts

section Iff

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- `(θˢ)′ = s (θ′ / θ) θˢ`, for `θ = exp u` or `s = 0`. -/
theorem tower_der_X_pow (s : ℕ) (hs : s = 0 ∨ ∃ w₀, m = .hexp w₀) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) X ^ s) =
      (s : Model k (n + 1)) * algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k m.logDer)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ s := by
  rcases hs with rfl | ⟨w₀, rfl⟩
  · simp
  · rw [Derivation.leibniz_pow, modelDer_tower_algebraMap, polyDelta_apply, coeffDer_X,
      derivative_X, zero_add, one_mul, Monomial.deriv, polyVal_monomial, ← C_mul_X_pow_eq_monomial,
      pow_one, Monomial.logDer, map_mul]
    rcases s with _ | s
    · simp
    · rw [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
      ring

/-- The right side split into Laurent parts and proper fractions. -/
theorem listDot_laurentPart (Gs : List (K R (nc + (n + 1)))) (cs : List k) :
    listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k)) =
      listDot (cs.map (algebraMap k (Model k (n + 1))))
          (Gs.map fun G => algebraMap (Model k n)[X] (Model k (n + 1))
            (polyVal k (laurentPart m G).1) /
              algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (laurentPart m G).2.1) +
        listDot (cs.map (algebraMap k (Model k (n + 1))))
          ((Gs.map (laurentPart m)).map fun p => K.val k p.2.2) := by
  rw [List.map_map, ← listDot_map_add]
  congr 1
  exact List.map_congr_left fun G _ => (laurentPart_spec k m G).1

theorem specialExp_ge (B : Below R nc (nc + n)) (a bn : DensePoly (K R (nc + n))) (kb e : ℕ) :
    e - kb ≤ specialExp B m a bn kb e := by
  cases m with
  | prim w₀ => exact le_rfl
  | hexp w₀ =>
    unfold specialExp
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

/-- `θ^{s + k_b}` times a Laurent part is the polynomial `Hⱼ`. -/
theorem val_H {Q : DensePoly (K R (nc + n))} {j s kb : ℕ} (hs : poleOrder Q j ≤ s + kb) :
    K.val k (n := n + 1) (K.evalGen (divTheta j (DensePoly.monomial (s + kb) 1 * Q))) =
      algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (s + kb) *
        (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q) /
          algebraMap (Model k n)[X] (Model k (n + 1)) X ^ j) := by
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hdvd : X ^ j ∣ polyVal k (DensePoly.monomial (s + kb) 1 * Q) := by
    rw [polyVal_mul, polyVal_monomial_one]
    refine (pow_dvd_pow X (by omega : j ≤ (s + kb) + (j - poleOrder Q j))).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (X_pow_dvd_of_poleOrder k Q j)
  have h := polyVal_divTheta k hdvd
  rw [polyVal_mul, polyVal_monomial_one] at h
  rw [K.val_evalGen_polyVal]
  have e : algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (divTheta j
      (DensePoly.monomial (s + kb) 1 * Q))) * algebraMap (Model k n)[X] (Model k (n + 1)) X ^ j =
      algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (s + kb) *
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q) := by
    rw [← map_pow, ← map_mul, h, map_mul, map_pow]
  field_simp
  exact e

omit [Field k] [Algebra (K R nc) k] in
theorem specialReduce_rows_eq (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n)))
    (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) :
    (specialReduce B m a bNum bExp Gs).rows =
      constRows (nc := nc) (nc + (n + 1)) ((Gs.map (laurentPart m)).map (·.2.2)) := by
  simp only [specialReduce]
  rfl

omit [Field k] [Algebra (K R nc) k] in
theorem specialReduce_s_eq (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n))) (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) :
    (specialReduce B m a bNum bExp Gs).s = specialExp B m a (reduceLaurent bNum bExp).1
      (reduceLaurent bNum bExp).2 (maxPole (Gs.map (laurentPart m))) := by
  simp only [specialReduce]

omit [Field k] [Algebra (K R nc) k] in
/-- For a primitive `θ` there is no special denominator. -/
theorem specialReduce_s_prim (B : Below R nc (nc + n)) {w₀ : K R (nc + n)}
    (a bNum : DensePoly (K R (nc + n)))
    (bExp : ℕ) (Gs : List (K R (nc + (n + 1)))) : (specialReduce B (.prim w₀) a bNum bExp Gs).s
        = 0 := by
  rw [specialReduce_s_eq, maxPole_prim]
  simp only [specialExp, Nat.zero_sub]

/-- Given the rows, the reduction is exact: for `r = θˢ z`, `a z′ + b z = Σⱼ cⱼ Gⱼ` holds exactly
when `A r′ + B r = Σⱼ cⱼ Hⱼ`. -/
theorem specialReduce_iff (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n))) (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) (z : Model k (n + 1)) (cs : List k)
        (hcs : cs.length = Gs.length)
    (hrows : ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows,
      listDot (row.map (algebraMap (K R nc) k)) cs = 0) :
    K.val k (n := n + 1) (K.evalGen a) * modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) z +
        K.val k (n := n + 1) (K.join bNum (DensePoly.monomial bExp 1)) * z =
        listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k)) ↔
      K.val k (n := n + 1) (K.evalGen (specialReduce B m a bNum bExp Gs).A) *
          modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
            (algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (specialReduce B m a bNum bExp Gs).s *
              z) +
        K.val k (n := n + 1) (K.evalGen (specialReduce B m a bNum bExp Gs).B) *
          (algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (specialReduce B m a bNum bExp Gs).s *
            z) =
        listDot (cs.map (algebraMap k (Model k (n + 1))))
          ((specialReduce B m a bNum bExp Gs).Hs.map fun H => K.val k (n := n + 1)
              (K.evalGen H)) := by
  set D := modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) with hDdef
  set θ := algebraMap (Model k n)[X] (Model k (n + 1)) X with hθ
  have hθ0 : θ ≠ 0 := algebraMap_ne_zero X_ne_zero
  obtain ⟨hbval, -⟩ := reduceLaurent_spec k bNum bExp
  -- the proper fractions cancel
  have hF : listDot (cs.map (algebraMap k (Model k (n + 1))))
      ((Gs.map (laurentPart m)).map fun p => K.val k p.2.2) = 0 := by
    have h := (constRows_spec k (n + 1) ((Gs.map (laurentPart m)).map (·.2.2)) cs
      (by simp [hcs])).mpr (specialReduce_rows_eq m B a bNum bExp Gs ▸ hrows)
    rw [List.map_map] at h
    exact h
  rw [listDot_laurentPart k m Gs cs, hF, add_zero]
  simp only [specialReduce]
  set bk := reduceLaurent bNum bExp with hbk
  set parts := Gs.map (laurentPart m) with hparts
  set s := specialExp B m a bk.1 bk.2 (maxPole parts) with hsdef
  have hs : s = 0 ∨ ∃ w₀, m = .hexp w₀ := by
    cases m with
    | prim w₀ =>
      left
      rw [hsdef, hparts, maxPole_prim]
      simp only [specialExp, Nat.zero_sub]
    | hexp w₀ => exact Or.inr ⟨w₀, rfl⟩
  have hpole : ∀ p ∈ parts, poleOrder p.1 p.2.1 ≤ s + bk.2 := fun p hp =>
    (le_maxPole hp).trans (by have := specialExp_ge m B a bk.1 bk.2 (maxPole parts); omega)
  have hRHS : listDot (cs.map (algebraMap k (Model k (n + 1))))
      ((parts.map fun p => divTheta p.2.1 (DensePoly.monomial (s + bk.2) 1 * p.1)).map
        fun H => K.val k (n := n + 1) (K.evalGen H)) =
      θ ^ (s + bk.2) * listDot (cs.map (algebraMap k (Model k (n + 1))))
        (Gs.map fun G => algebraMap (Model k n)[X] (Model k (n + 1))
          (polyVal k (laurentPart m G).1) / θ ^ (laurentPart m G).2.1) := by
    rw [List.map_map, hparts, List.map_map, ← listDot_map_mul]
    congr 1
    exact List.map_congr_left fun G hG =>
      val_H k (hpole _ (List.mem_map.mpr ⟨G, hG, rfl⟩))
  have hvA : K.val k (n := n + 1) (K.evalGen (DensePoly.monomial bk.2 1 * a)) =
      θ ^ bk.2 * K.val k (n := n + 1) (K.evalGen a) := by
    rw [K.evalGen_mul, map_mul, K.val_evalGen_polyVal k (DensePoly.monomial _ _),
      polyVal_monomial_one, map_pow]
  have hvB : K.val k (n := n + 1) (K.evalGen (bk.1 - DensePoly.scale ((s : K R (nc + n)) * m.logDer)
      (DensePoly.monomial bk.2 1 * a))) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k bk.1) -
        (s : Model k (n + 1)) * algebraMap (Model k n)[X] (Model k (n + 1))
          (C (K.val k m.logDer)) * (θ ^ bk.2 * K.val k (n := n + 1) (K.evalGen a)) := by
    rw [K.evalGen_sub, map_sub, ← hvA, K.val_evalGen_polyVal k bk.1,
      K.val_evalGen_polyVal k (DensePoly.scale _ _),
      K.val_evalGen_polyVal k (DensePoly.monomial bk.2 1 * a), polyVal_scale, map_mul, map_mul,
      map_natCast, C_mul, map_mul, C_eq_natCast, map_natCast]
  have hDz : D (θ ^ s * z) = (s : Model k (n + 1)) *
      algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k m.logDer)) * θ ^ s * z +
        θ ^ s * D z := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, tower_der_X_pow k v m s hs]
    ring
  rw [hRHS, hvA, hvB, hDz, hbval, val_join_monomial]
  have hθk : θ ^ (s + bk.2) ≠ 0 := pow_ne_zero _ hθ0
  have key : θ ^ bk.2 * K.val k (n := n + 1) (K.evalGen a) * ((s : Model k (n + 1)) *
      algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k m.logDer)) * θ ^ s * z +
        θ ^ s * D z) + (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k bk.1) -
      (s : Model k (n + 1)) * algebraMap (Model k n)[X] (Model k (n + 1))
        (C (K.val k m.logDer)) * (θ ^ bk.2 * K.val k (n := n + 1) (K.evalGen a))) * (θ ^ s * z) =
      θ ^ (s + bk.2) * (K.val k (n := n + 1) (K.evalGen a) * D z +
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k bk.1) / θ ^ bk.2 * z) := by
    rw [pow_add]
    field_simp
    ring
  rw [key]
  exact ⟨fun e => by rw [e], fun e => mul_left_cancel₀ hθk e⟩

omit [Field k] [Algebra (K R nc) k] in
theorem foldr_max_eq_zero {l : List ℕ} (h : ∀ a ∈ l, a = 0) : l.foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

/-- A combination with constant coefficients of `pⱼ / θ^{kⱼ}`, with every `kⱼ ≤ K`, times `θᴷ` is
a polynomial, divisible by `θ^μ` when every `pⱼ θ^{K − kⱼ}` is. -/
theorem listDot_laurent (cs : List k) (ps : List ((Model k n)[X] × ℕ)) {K μ : ℕ}
    (hK : ∀ p ∈ ps, p.2 ≤ K) (hμ : ∀ p ∈ ps, X ^ μ ∣ p.1 * X ^ (K - p.2)) :
    ∃ G : (Model k n)[X], X ^ μ ∣ G ∧
      listDot (cs.map (algebraMap k (Model k (n + 1))))
          (ps.map fun p => algebraMap (Model k n)[X] (Model k (n + 1)) p.1 /
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ p.2) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ K =
        algebraMap (Model k n)[X] (Model k (n + 1)) G := by
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  induction ps generalizing cs with
  | nil => exact ⟨0, dvd_zero _, by simp⟩
  | cons p ps ih =>
    cases cs with
    | nil => exact ⟨0, dvd_zero _, by simp⟩
    | cons c cs =>
      obtain ⟨G, hG, hGe⟩ := ih cs (fun q hq => hK q (List.mem_cons_of_mem _ hq))
        (fun q hq => hμ q (List.mem_cons_of_mem _ hq))
      refine ⟨C (algebraMap k (Model k n) c) * (p.1 * X ^ (K - p.2)) + G,
        dvd_add (dvd_mul_of_dvd_right (hμ p List.mem_cons_self) _) hG, ?_⟩
      rw [List.map_cons, List.map_cons, listDot_cons, add_mul, hGe, map_add, map_mul, map_mul,
        map_pow, algebraMap_const]
      obtain ⟨j, hj⟩ : ∃ j, K = p.2 + j := ⟨K - p.2, by have := hK p List.mem_cons_self; omega⟩
      rw [hj, Nat.add_sub_cancel_left, pow_add]
      field_simp

/-- When `Σⱼ cⱼ Gⱼ` is a polynomial over a power of `θ`, and a polynomial for a primitive `θ`, the
proper fractions cancel: the rows hold. -/
theorem specialReduce_rows (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n))) (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) {cs : List k} (hcs : cs.length = Gs.length)
    {P : (Model k n)[X]} {T : ℕ} (hT : T = 0 ∨ ∃ w₀, m = .hexp w₀)
    (hG : listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T =
      algebraMap (Model k n)[X] (Model k (n + 1)) P) :
    ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows,
      listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
  have hθ0 : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  rw [specialReduce_rows_eq]
  refine (constRows_spec k (n + 1) _ cs (by simp [hcs])).mp ?_
  choose num den hnd using fun G => (laurentPart_spec k m G).2
  set Kmax := ((Gs.map (laurentPart m)).map (·.2.1)).foldr max 0 with hKmax
  obtain ⟨PL, -, hPL⟩ := listDot_laurent k cs
    (Gs.map fun G => (polyVal k (laurentPart m G).1, (laurentPart m G).2.1)) (K := Kmax) (μ := 0)
    (fun p hp => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
      exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨G, hG, rfl⟩, rfl⟩))
    (fun p _ => by simp)
  have hsplit := listDot_laurentPart k m Gs cs
  set ps := Gs.map fun G : K R (nc + n + 1) => (polyVal k (num G), polyVal k (den G)) with hps
  have hcs' : cs.map (algebraMap k (Model k (n + 1))) =
      (cs.map (algebraMap k (Model k n))).map fun c =>
        algebraMap (Model k n)[X] (Model k (n + 1)) (C c) := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => algebraMap_const k c
  obtain ⟨Rr, hRdeg, hRe⟩ := listDot_proper (L := Model k (n + 1))
    (cs.map (algebraMap k (Model k n))) ps (fun p hp => by
      obtain ⟨G, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hd0, -, hdeg, -⟩ := hnd G
      refine ⟨polyVal_ne_zero k hd0, ?_⟩
      rw [polyVal, polyVal, degree_map, degree_map]
      exact hdeg)
  rw [← hcs', hps] at hRe
  rw [hps] at hRdeg
  simp only [List.map_map, Function.comp_def] at hRe hPL hsplit hRdeg ⊢
  have hFval : ∀ G, K.val k (n := n + 1) (laurentPart m G).2.2 =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (num G)) /
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (den G)) := fun G => by
    rw [(hnd G).2.2.2, val_join]
  simp only [hFval] at hsplit ⊢
  set E := (Gs.map fun x : K R (nc + n + 1) => polyVal k (den x)).prod with hE
  have hE0 : E ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨G, -, hG0⟩ := List.mem_map.mp h0
    exact polyVal_ne_zero k (hnd G).1 hG0
  rw [hRe]
  have hlaur : algebraMap (Model k n)[X] (Model k (n + 1)) Rr /
      algebraMap (Model k n)[X] (Model k (n + 1)) E *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (T + Kmax) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (P * X ^ Kmax - X ^ T * PL) := by
    rw [← hRe, map_sub, map_mul, map_mul, map_pow, map_pow, ← hG, ← hPL, hsplit, pow_add]
    ring
  have hR0 : Rr = 0 := by
    refine eq_zero_of_proper hE0 hRdeg ?_ hlaur
    cases m with
    | prim w₀ =>
      left
      have hT0 : T = 0 := hT.resolve_right fun ⟨w, hw⟩ => by cases hw
      have hK0 : Kmax = 0 := foldr_max_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨G, -, rfl⟩ := List.mem_map.mp hp
        exact laurentPart_k_prim G
      omega
    | hexp w₀ =>
      right
      intro hdvd
      obtain ⟨p, hp, hXp⟩ := (prime_X.dvd_prod_iff).mp hdvd
      obtain ⟨G, -, rfl⟩ := List.mem_map.mp hp
      have hn := (hnd G).2.1
      change (den G).coeff 0 ≠ 0 at hn
      rw [X_dvd_iff, coeff_polyVal, map_eq_zero_iff _ (K.val_injective k)] at hXp
      exact hn hXp
  rw [hR0, map_zero, zero_div]

end Iff


section Bound

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} {k : Type} [Field k] [Algebra (K R nc) k] {v : Fin n → K R (nc + n)}

open Hex

/-- The integer from `logRelations` for the special denominator: if `α + N w` is a logarithmic
derivative in the model and at most one integer does this, `specialDegree` finds it. -/
theorem specialDegree_eq {B : Below R nc (nc + n)} (hB : B.Spec k v) {α w : K R (nc + n)}
    (hw : ∃ u, K.der v u = w)
    (huniq : ∀ μ₁ μ₂ : ℤ,
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₁ : Model k n) * K.val k w) →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₂ : Model k n) * K.val k w) →
      μ₁ = μ₂)
    {N : ℕ} (h : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k α + (N : Model k n) * K.val k w)) :
    specialDegree B α w = N := by
  have e : ∀ μ : ℤ, K.val k α + (μ : Model k n) * K.val k (-w) =
      K.val k α + ((-μ : ℤ) : Model k n) * K.val k w := fun μ => by
    rw [map_neg]
    push_cast
    ring
  unfold specialDegree
  refine logDegree_eq hB ?_ (fun μ₁ μ₂ h₁ h₂ => ?_) ?_
  · obtain ⟨u, hu⟩ := hw
    exact ⟨-u, by rw [← K.derivation_apply, map_neg, K.derivation_apply, hu]⟩
  · rw [e] at h₁ h₂
    have := huniq _ _ h₁ h₂
    omega
  · rw [e]
    simpa using h

theorem foldr_max_le {l : List ℕ} {M : ℕ} (h : ∀ a ∈ l, a ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Every solution is within the special denominator. For `θ = exp u` in an admissible tower,
when the level below meets its specification, a solution `z = p / θᵀ` of `a z′ + b z = Σⱼ cⱼ Gⱼ`
with `a(0) ≠ 0` has `θˢ z` a polynomial. -/
theorem specialReduce_hexp [CharZero R] {B : Below R nc (nc + n)} (hB : B.Spec k v)
    {w₀ : K R (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hu : ∃ u, K.der v u = w₀) {a : DensePoly (K R (nc + n))} (ha : a.coeff 0 ≠ 0)
    (bNum : DensePoly (K R (nc + n))) (bExp : ℕ) (Gs : List (K R (nc + (n + 1))))
        {z : Model k (n + 1)}
    {cs : List k} (hcs : cs.length = Gs.length) {p₀ : (Model k n)[X]} {T₀ : ℕ}
    (hz : z = algebraMap (Model k n)[X] (Model k (n + 1)) p₀ /
      algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T₀)
    (h : K.val k (n := n + 1) (K.evalGen a) * modelDer (fun i => K.val k (n := n + 1)
        ((Monomial.hexp w₀).tower v i)) z +
        K.val k (n := n + 1) (K.join bNum (DensePoly.monomial bExp 1)) * z =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k))) :
    ∃ r : (Model k n)[X], algebraMap (Model k n)[X] (Model k (n + 1)) X ^
        (specialReduce B (.hexp w₀) a bNum bExp Gs).s * z =
      algebraMap (Model k n)[X] (Model k (n + 1)) r := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hθ0 : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have ht : (Bridge.toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
      C (K.val k w₀) * X := by
    rw [Monomial.deriv, Bridge.toPolynomial_monomial, Polynomial.map_monomial,
      ← C_mul_X_pow_eq_monomial, pow_one]
  have hDL : modelDer (fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)) =
      stepDer (modelDer fun i => K.val k (v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k w₀) * X)) := by
    rw [modelDer_tower v (.hexp w₀) k, ht]
  have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
  rw [ht] at hc
  rw [hDL] at h
  set s := (specialReduce B (.hexp w₀) a bNum bExp Gs).s with hsdef
  obtain ⟨p, t, hzpt, hpt⟩ := laurent_reduce (L := Model k (n + 1)) p₀ T₀
  rw [hz, hzpt] at h ⊢
  by_cases ht0 : t = 0
  · subst ht0
    exact ⟨X ^ s * p, by rw [pow_zero, div_one, map_mul, map_pow]⟩
  have hp0 : p.coeff 0 ≠ 0 := hpt.resolve_left ht0
  have htpos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
  rw [stepDer_div_X_pow] at h
  -- the right side is a polynomial over a power of `θ`, so the rows hold
  have hGl : listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k)) *
      algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (t + bExp) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (X ^ bExp * (polyVal k a *
        (polyDelta (modelDer fun i => K.val k (v i)) (C (K.val k w₀) * X) p -
          (t : (Model k n)[X]) * C (K.val k w₀) * p)) + polyVal k bNum * p) := by
    rw [← h, K.val_evalGen_polyVal, val_join_monomial, map_add, map_mul, map_mul, map_mul, map_pow,
      pow_add]
    field_simp
  have hrows := specialReduce_rows k (.hexp w₀) B a bNum bExp Gs hcs (Or.inr ⟨w₀, rfl⟩) hGl
  have hF : listDot (cs.map (algebraMap k (Model k (n + 1))))
      ((Gs.map (laurentPart (.hexp w₀))).map fun p => K.val k p.2.2) = 0 := by
    have h' := (constRows_spec k (n + 1) ((Gs.map (laurentPart (.hexp w₀))).map (·.2.2)) cs
      (by simp [hcs])).mpr (specialReduce_rows_eq (.hexp w₀) B a bNum bExp Gs ▸ hrows)
    rw [List.map_map] at h'
    exact h'
  rw [listDot_laurentPart k (.hexp w₀) Gs cs, hF, add_zero] at h
  -- the Laurent parts over `θ^K`, divisible by `θ^{K − e}`
  set Km := ((Gs.map (laurentPart (.hexp w₀))).map (·.2.1)).foldr max 0 with hKm
  set e := maxPole (Gs.map (laurentPart (.hexp w₀))) with he
  have hpk : ∀ q ∈ Gs.map (laurentPart (.hexp w₀)), q.2.1 ≤ Km :=
    fun q hq => le_foldr_max (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have heK : e ≤ Km :=
    foldr_max_le fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact (poleOrder_le _ _).trans (hpk q hq)
  obtain ⟨G₀, hG₀dvd, hG₀⟩ := listDot_laurent k cs
    (Gs.map fun G => (polyVal k (laurentPart (.hexp w₀) G).1, (laurentPart (.hexp w₀) G).2.1))
    (K := Km) (μ := Km - e)
    (fun q hq => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hq
      exact hpk _ (List.mem_map.mpr ⟨G, hG, rfl⟩))
    (fun q hq => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hq
      have hmem : laurentPart (.hexp w₀) G ∈ Gs.map (laurentPart (.hexp w₀)) :=
        List.mem_map.mpr ⟨G, hG, rfl⟩
      have h1 := X_pow_dvd_of_poleOrder k (laurentPart (.hexp w₀) G).1
        (laurentPart (.hexp w₀) G).2.1
      have h2 := le_maxPole hmem
      have h3 := poleOrder_le (laurentPart (.hexp w₀) G).1 (laurentPart (.hexp w₀) G).2.1
      have h4 := hpk _ hmem
      refine (pow_dvd_pow X (show Km - e ≤ ((laurentPart (.hexp w₀) G).2.1 -
        poleOrder (laurentPart (.hexp w₀) G).1 (laurentPart (.hexp w₀) G).2.1) +
          (Km - (laurentPart (.hexp w₀) G).2.1) by omega)).trans ?_
      rw [pow_add]
      exact mul_dvd_mul h1 dvd_rfl)
  simp only [List.map_map, Function.comp_def] at hG₀
  -- `b = bₙ / θ^{k_b}` reduced
  obtain ⟨hbval, hbred⟩ := reduceLaurent_spec k bNum bExp
  rw [hbval, val_join_monomial, K.val_evalGen_polyVal] at h
  -- the polynomial identity
  have hid : X ^ ((reduceLaurent bNum bExp).2 + Km) *
      (polyVal k a * (polyDelta (modelDer fun i => K.val k (v i)) (C (K.val k w₀) * X) p -
        (t : (Model k n)[X]) * C (K.val k w₀) * p)) +
      X ^ Km * (polyVal k (reduceLaurent bNum bExp).1 * p) =
      X ^ (t + (reduceLaurent bNum bExp).2) * G₀ := by
    apply IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ← hG₀,
      ← h, pow_add, pow_add]
    field_simp
  have ha' : (polyVal k a).coeff 0 ≠ 0 := by
    rwa [coeff_polyVal, ne_eq, map_eq_zero_iff _ (K.val_injective k)]
  have hb' : (reduceLaurent bNum bExp).2 = 0 ∨
      (polyVal k (reduceLaurent bNum bExp).1).coeff 0 ≠ 0 := by
    rcases hbred with h0 | h0
    · exact Or.inl h0
    · right
      rwa [coeff_polyVal, ne_eq, map_eq_zero_iff _ (K.val_injective k)]
  have hts : t ≤ s := by
    rw [hsdef, specialReduce_s_eq, ← he]
    rcases special_bound hc ha' hb' hp0 htpos hG₀dvd hid with hle | ⟨hkb0, hbn0, hlog⟩
    · have := specialExp_ge (.hexp w₀) B a (reduceLaurent bNum bExp).1 (reduceLaurent bNum bExp).2
        e
      omega
    · have hbn0' : (reduceLaurent bNum bExp).1.coeff 0 ≠ 0 := by
        rwa [coeff_polyVal, ne_eq, map_eq_zero_iff _ (K.val_injective k)] at hbn0
      have hdeg : specialDegree B (-((reduceLaurent bNum bExp).1.coeff 0 / a.coeff 0)) w₀ = t := by
        refine specialDegree_eq hB hu (fun μ₁ μ₂ h₁ h₂ => hexp_isLogDeriv_unique hc h₁ h₂) ?_
        rw [map_neg, map_div₀, ← coeff_polyVal, ← coeff_polyVal]
        exact hlog
      simp only [specialExp]
      split_ifs with hcond
      · exact le_max_of_le_right hdeg.ge
      · exact absurd (by simp [hkb0, hbn0']) hcond
  refine ⟨X ^ (s - t) * p, ?_⟩
  have hsplit : algebraMap (Model k n)[X] (Model k (n + 1)) X ^ s =
      algebraMap (Model k n)[X] (Model k (n + 1)) X ^ t *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (s - t) := by
    rw [← pow_add, Nat.add_sub_cancel' hts]
  rw [hsplit, map_mul, map_pow]
  field_simp

/-- Every solution of `y′ + f y = Σⱼ cⱼ gⱼ` is within the denominator `θˢ h q`, for `θ = exp u` in
an admissible tower when the level below meets its specification: `θˢ h q y` is a polynomial,
for `h q` from weak normalization and the normal denominator and `θˢ` the special
denominator. -/
theorem solution_special_hexp [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} (hB : B.Spec k v)
        {w₀ : K R (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hu : ∃ u, K.der v u = w₀) (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1))))
    {y : Model k (n + 1)} {cs : List k} (hcs : cs.length = gs.length)
    (hy : modelDer (fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)) y
        + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∃ r : (Model k n)[X], algebraMap (Model k n)[X] (Model k (n + 1)) X ^
        (specialReduce B (.hexp w₀) (normalReduce (nc := nc) v (.hexp w₀) f gs).a
          (normalReduce (nc := nc) v (.hexp w₀) f gs).bNum (normalReduce (nc := nc) v (.hexp w₀)
              f gs).bExp
          (normalReduce (nc := nc) v (.hexp w₀) f gs).Gs).s *
        (K.val k (n := n + 1) (K.evalGen ((normalReduce (nc := nc) v (.hexp w₀) f gs).h *
          (normalReduce (nc := nc) v (.hexp w₀) f gs).q)) * y) =
      algebraMap (Model k n)[X] (Model k (n + 1)) r := by
  obtain ⟨p₀, T₀, hz⟩ := normalReduce_hexp k v hk f gs hy
  exact specialReduce_hexp hB hk hu (normalReduce_a_coeff_zero v f gs) _ _ _
    (by rw [normalReduce_Gs_length]; exact hcs) hz
    ((normalReduce_iff k v (.hexp w₀) f gs y cs).mp hy)

end Bound

end SympyProofs.Calculus.RischExpLog
