module

public import SympyProofs.Calculus.RischExpLog.Normal.Proof

/-! Liouville forms of reduced elements at a step `F(θ)` that adds no constants, with `θ` primitive,
`θ′ = w`, or hyperexponential, `θ′ = w θ`.

* A proper fraction is `N / E` with `E` monic and `deg N < deg E`, away from `θ` when also
  `E(0) ≠ 0`. A polynomial that is a proper fraction is `0`, and so is a polynomial over a power of
  `θ` that is a proper fraction away from `θ`.
* `D u / u` is `D λ / λ` up to a proper fraction, with `λ ∈ F`, for a primitive `θ`, and
  `D λ / λ + e w` up to a proper fraction away from `θ`, with `e ∈ ℤ`, for a hyperexponential one.
* For a primitive `θ`, a polynomial `p` with a Liouville form is `D q + g` with `q` a polynomial and
  `g ∈ F` with a Liouville form over `F`. Then `deg q ≤ n + 1` for `n ≥ deg p`, since `w` is not a
  derivative in `F`: the coefficient of `θⁿ`, `n ≥ 1`, is `D b + c w` with `c` a constant, and
  for `p ∈ F`, some `p − c w` has a Liouville form over `F`.
* For a hyperexponential `θ`, a Laurent polynomial `s / θᵏ` with a Liouville form is
  `D (q / θᵏ') + g + b w` with `b` a constant. The coefficient of `θⁱ`, `i ≠ 0`, is `D y + i w y`
  for some `y ∈ F`, and some `s₀ − c w` has a Liouville form over `F`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Proper

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L]

/-- `x` is a proper fraction `N / E` with `E` monic, `S E` and `deg N < deg E`. -/
def IsProperWith (S : F[X] → Prop) (x : L) : Prop :=
  ∃ N E : F[X], E.Monic ∧ S E ∧ N.degree < E.degree ∧
    x = algebraMap F[X] L N / algebraMap F[X] L E

variable {S : F[X] → Prop}

theorem IsProperWith.zero (h1 : S 1) : IsProperWith S (0 : L) :=
  ⟨0, 1, monic_one, h1, by rw [degree_zero, degree_one]; exact WithBot.bot_lt_coe 0, by simp⟩

theorem IsProperWith.neg {x : L} (hx : IsProperWith S x) : IsProperWith S (-x) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  exact ⟨-N, E, hE, hSE, by rwa [degree_neg], by rw [map_neg, neg_div]⟩

theorem IsProperWith.const_mul (a : F) {x : L} (hx : IsProperWith S x) :
    IsProperWith S (algebraMap F[X] L (C a) * x) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  refine ⟨C a * N, E, hE, hSE, ?_, by rw [map_mul, mul_div_assoc]⟩
  by_cases ha : a = 0
  · rw [ha, C_0, zero_mul, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hE.ne_zero)
  · rwa [degree_C_mul ha]

/-- `p E = N` with `deg N < deg E` forces `p = 0`. -/
theorem eq_zero_of_mul_eq {p N E : F[X]} (hN : N.degree < E.degree) (h : p * E = N) : p = 0 := by
  by_contra hp
  rw [← h, degree_mul] at hN
  exact absurd (lt_of_le_of_lt (le_add_of_nonneg_left (zero_le_degree_iff.mpr hp)) hN)
    (lt_irrefl _)

variable [IsFractionRing F[X] L]

theorem IsProperWith.add (hS : ∀ a b, S a → S b → S (a * b)) {x y : L}
    (hx : IsProperWith S x) (hy : IsProperWith S y) : IsProperWith S (x + y) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  obtain ⟨N', E', hE', hSE', hN', rfl⟩ := hy
  refine ⟨N * E' + E * N', E * E', hE.mul hE', hS _ _ hSE hSE', ?_, ?_⟩
  · rw [degree_mul]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hE'.ne_zero) hN
    · rw [degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hE.ne_zero) hN'
  · rw [div_add_div _ _ (algebraMap_ne_zero hE.ne_zero) (algebraMap_ne_zero hE'.ne_zero),
      map_add, map_mul, map_mul, map_mul]

theorem IsProperWith.sub (hS : ∀ a b, S a → S b → S (a * b)) {x y : L}
    (hx : IsProperWith S x) (hy : IsProperWith S y) : IsProperWith S (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hS hy.neg

theorem IsProperWith.sum (h1 : S 1) (hS : ∀ a b, S a → S b → S (a * b)) {ι : Type}
    (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, IsProperWith S (f i)) :
    IsProperWith S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsProperWith.zero (L := L) h1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hS
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial that is a proper fraction is `0`. -/
theorem eq_zero_of_isProperWith {p : F[X]} (h : IsProperWith S (algebraMap F[X] L p)) :
    p = 0 := by
  obtain ⟨N, E, hE, -, hN, h⟩ := h
  rw [eq_div_iff (algebraMap_ne_zero hE.ne_zero), ← map_mul] at h
  exact eq_zero_of_mul_eq hN (IsFractionRing.injective F[X] L h)

/-- A polynomial over a power of `X` that is a proper fraction away from `X` is `0`. -/
theorem eq_zero_of_isProperWith_div_X_pow {p : F[X]} {k : ℕ}
    (h : IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L p / algebraMap F[X] L X ^ k)) : p = 0 := by
  obtain ⟨N, E, hE, hE0, hN, h⟩ := h
  have hX : algebraMap F[X] L X ^ k ≠ 0 := pow_ne_zero _ (algebraMap_ne_zero X_ne_zero)
  rw [div_eq_div_iff hX (algebraMap_ne_zero hE.ne_zero), ← map_pow, ← map_mul, ← map_mul] at h
  have h' := IsFractionRing.injective F[X] L h
  have hcop : IsCoprime (X ^ k) E :=
    IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).mpr fun hd => hE0 (X_dvd_iff.mp hd))
  obtain ⟨p', rfl⟩ : X ^ k ∣ p := hcop.dvd_of_dvd_mul_right ⟨N, by rw [h', mul_comm]⟩
  have h'' : p' * E = N := by
    refine mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := F))) ?_
    rw [← mul_assoc, h', mul_comm]
  rw [eq_zero_of_mul_eq hN h'', mul_zero]

end Proper

section LogDer

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

theorem polyDelta_X (D : Derivation ℤ F F) (t : F[X]) : polyDelta D t X = t := by
  rw [polyDelta_apply, coeffDer_X, derivative_X, one_mul, zero_add]

theorem polyDelta_hexp_X_pow (D : Derivation ℤ F F) (w : F) (m : ℕ) :
    polyDelta D (C w * X) (X ^ m) = C (m * w) * X ^ m := by
  rw [polyDelta_apply, coeffDer_X_pow, derivative_X_pow, zero_add, C_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

omit [IsFractionRing F[X] L] in
theorem algebraMap_C_div (a b : F) :
    algebraMap F[X] L (C (a / b)) = algebraMap F[X] L (C a) / algebraMap F[X] L (C b) :=
  map_div₀ ((algebraMap F[X] L).comp C) a b

/-- For a primitive `θ`, `D` lowers the degree of a monic polynomial. -/
theorem degree_polyDelta_prim_lt (D : Derivation ℤ F F) (w : F) {A : F[X]} (hA : A.Monic) :
    (polyDelta D (C w) A).degree < A.degree := by
  rcases Nat.eq_zero_or_pos A.natDegree with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hA h0, Derivation.map_one_eq_zero, degree_zero,
      degree_one]
    exact WithBot.bot_lt_coe 0
  · apply degree_lt_degree
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt h0 one_pos)
    rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < N + 1),
      zero_mul, zero_mul, add_zero]
    rcases Nat.lt_or_ge A.natDegree N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
    · rw [show N = A.natDegree by omega, ← leadingCoeff, hA.leadingCoeff,
        Derivation.map_one_eq_zero]

/-- For a hyperexponential `θ`, `D A − (deg A) w A` has degree below `deg A` for a monic `A`. -/
theorem degree_polyDelta_hexp_sub_lt (D : Derivation ℤ F F) (w : F) {A : F[X]}
    (hA : A.Monic) :
    (polyDelta D (C w * X) A - C (A.natDegree * w) * A).degree < A.degree := by
  rcases Nat.eq_zero_or_pos A.natDegree with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hA h0, Derivation.map_one_eq_zero, natDegree_one,
      Nat.cast_zero, zero_mul, C_0, zero_mul, sub_zero, degree_zero, degree_one]
    exact WithBot.bot_lt_coe 0
  · apply degree_lt_degree
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt h0 one_pos)
    rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul]
    rcases Nat.lt_or_ge A.natDegree N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · rw [show N = A.natDegree by omega, ← leadingCoeff, hA.leadingCoeff,
        Derivation.map_one_eq_zero]
      ring

/-- A nonzero polynomial is `C c · A` with `A` monic. -/
theorem exists_C_mul_monic {a : F[X]} (ha : a ≠ 0) : ∃ c A, c ≠ 0 ∧ A.Monic ∧ a = C c * A := by
  have hc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  exact ⟨a.leadingCoeff, C a.leadingCoeff⁻¹ * a, hc,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
    by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]⟩

/-- A nonzero polynomial is `Xᵐ · C c · A` with `A` monic and `A(0) ≠ 0`. -/
theorem exists_X_pow_C_mul_monic {a : F[X]} (ha : a ≠ 0) :
    ∃ m c A, c ≠ 0 ∧ A.Monic ∧ A.coeff 0 ≠ 0 ∧ a = X ^ m * (C c * A) := by
  obtain ⟨m, a₀, ha₀, rfl⟩ := WfDvdMonoid.max_power_factor ha irreducible_X
  obtain ⟨c, A, hc, hAm, rfl⟩ := exists_C_mul_monic (right_ne_zero_of_mul ha)
  exact ⟨m, c, A, hc, hAm, fun h0 => ha₀ (dvd_mul_of_dvd_right (X_dvd_iff.mpr h0) _), rfl⟩

/-- For a primitive `θ`, the logarithmic derivative of a nonzero polynomial is `D λ / λ` up to a
proper fraction. -/
theorem exists_logDer_poly_prim {a : F[X]} (ha : a ≠ 0) :
    ∃ l : F, l ≠ 0 ∧ IsProperWith (fun _ : F[X] => True)
      (algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D l / l))) := by
  obtain ⟨c, A, hc, hAm, rfl⟩ := exists_C_mul_monic ha
  refine ⟨c, hc, ?_⟩
  have hA0 : algebraMap F[X] L A ≠ 0 := algebraMap_ne_zero hAm.ne_zero
  have hC0 : algebraMap F[X] L (C c) ≠ 0 := algebraMap_ne_zero (C_ne_zero.mpr hc)
  have e : algebraMap F[X] L (polyDelta D (C w) (C c * A)) / algebraMap F[X] L (C c * A) -
      algebraMap F[X] L (C (D c / c)) =
      algebraMap F[X] L (polyDelta D (C w) A) / algebraMap F[X] L A := by
    rw [Derivation.leibniz, polyDelta_C, smul_eq_mul, smul_eq_mul, algebraMap_C_div]
    simp only [map_add, map_mul]
    field_simp
    ring
  rw [e]
  exact ⟨_, A, hAm, trivial, degree_polyDelta_prim_lt D w hAm, rfl⟩

/-- For a primitive `θ`, `D u / u` is `D λ / λ` up to a proper fraction. -/
theorem exists_logDer_prim (u : L) :
    ∃ l : F, l ≠ 0 ∧ IsProperWith (fun _ : F[X] => True)
      (stepDer D (algebraMap F[X] L (C w)) u / u - algebraMap F[X] L (C (D l / l))) := by
  by_cases hu : u = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hu, div_zero, Derivation.map_one_eq_zero, zero_div, C_0, map_zero, sub_zero]
    exact IsProperWith.zero trivial
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) u
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨la, hla, hpa⟩ := exists_logDer_poly_prim (L := L) (D := D) (w := w) ha
  obtain ⟨lb, hlb, hpb⟩ := exists_logDer_poly_prim (L := L) (D := D) (w := w) hb
  refine ⟨la / lb, div_ne_zero hla hlb, ?_⟩
  rw [logDer_div _ (algebraMap_ne_zero ha) (algebraMap_ne_zero hb), stepDer_algebraMap_delta,
    stepDer_algebraMap_delta, logDer_div D hla hlb, C_sub, map_sub]
  have e : algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
      algebraMap F[X] L (polyDelta D (C w) b) / algebraMap F[X] L b -
      (algebraMap F[X] L (C (D la / la)) - algebraMap F[X] L (C (D lb / lb))) =
      (algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D la / la))) -
      (algebraMap F[X] L (polyDelta D (C w) b) / algebraMap F[X] L b -
        algebraMap F[X] L (C (D lb / lb))) := by ring
  rw [e]
  exact hpa.sub (fun _ _ _ _ => trivial) hpb

/-- For a hyperexponential `θ`, the logarithmic derivative of a nonzero polynomial is
`D λ / λ + e w` up to a proper fraction away from `θ`. -/
theorem exists_logDer_poly_hexp {a : F[X]} (ha : a ≠ 0) :
    ∃ (l : F) (e : ℕ), l ≠ 0 ∧ IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D l / l + e * w))) := by
  obtain ⟨m, c, A, hc, hAm, hA0', rfl⟩ := exists_X_pow_C_mul_monic ha
  refine ⟨c, m + A.natDegree, hc, ?_⟩
  have hA0 : algebraMap F[X] L A ≠ 0 := algebraMap_ne_zero hAm.ne_zero
  have hC0 : algebraMap F[X] L (C c) ≠ 0 := algebraMap_ne_zero (C_ne_zero.mpr hc)
  have hX0 : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have e : algebraMap F[X] L (polyDelta D (C w * X) (X ^ m * (C c * A))) /
        algebraMap F[X] L (X ^ m * (C c * A)) -
      algebraMap F[X] L (C (D c / c + ((m + A.natDegree : ℕ) : F) * w)) =
      algebraMap F[X] L (polyDelta D (C w * X) A - C (A.natDegree * w) * A) /
        algebraMap F[X] L A := by
    rw [Derivation.leibniz, Derivation.leibniz, polyDelta_C, polyDelta_hexp_X_pow]
    simp only [smul_eq_mul, map_natCast, Nat.cast_add, map_add, map_mul, map_sub, map_pow,
      algebraMap_C_div]
    field_simp
    ring
  rw [e]
  exact ⟨_, A, hAm, hA0', degree_polyDelta_hexp_sub_lt D w hAm, rfl⟩

/-- For a hyperexponential `θ`, `D u / u` is `D λ / λ + e w` up to a proper fraction away from
`θ`. -/
theorem exists_logDer_hexp (u : L) :
    ∃ (l : F) (e : ℤ), l ≠ 0 ∧ IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (stepDer D (algebraMap F[X] L (C w * X)) u / u -
        algebraMap F[X] L (C (D l / l + e * w))) := by
  have hS : ∀ a b : F[X], a.coeff 0 ≠ 0 → b.coeff 0 ≠ 0 → (a * b).coeff 0 ≠ 0 :=
    fun a b ha hb => by rw [mul_coeff_zero]; exact mul_ne_zero ha hb
  by_cases hu : u = 0
  · refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [hu, div_zero, Derivation.map_one_eq_zero, zero_div, Int.cast_zero, zero_mul, add_zero,
      C_0, map_zero, sub_zero]
    exact IsProperWith.zero (by simp)
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) u
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨la, ea, hla, hpa⟩ := exists_logDer_poly_hexp (L := L) (D := D) (w := w) ha
  obtain ⟨lb, eb, hlb, hpb⟩ := exists_logDer_poly_hexp (L := L) (D := D) (w := w) hb
  refine ⟨la / lb, (ea : ℤ) - eb, div_ne_zero hla hlb, ?_⟩
  rw [logDer_div _ (algebraMap_ne_zero ha) (algebraMap_ne_zero hb), stepDer_algebraMap_delta,
    stepDer_algebraMap_delta, logDer_div D hla hlb]
  have e : algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
      algebraMap F[X] L (polyDelta D (C w * X) b) / algebraMap F[X] L b -
      algebraMap F[X] L (C (D la / la - D lb / lb + (((ea : ℤ) - eb : ℤ) : F) * w)) =
      (algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D la / la + ea * w))) -
      (algebraMap F[X] L (polyDelta D (C w * X) b) / algebraMap F[X] L b -
        algebraMap F[X] L (C (D lb / lb + eb * w))) := by
    simp only [map_add, map_sub, map_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [e]
  exact hpa.sub hS hpb

end LogDer

section Structure

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

omit [CharZero F] in
/-- The constants of `L` in a Liouville form come from constants of `F`. -/
theorem exists_const {t : F[X]} (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t)))
    {ι : Type} (c : ι → L) (hcD : ∀ j, stepDer D (algebraMap F[X] L t) (c j) = 0) :
    ∃ a : ι → F, (∀ j, D (a j) = 0) ∧ ∀ j, c j = algebraMap F[X] L (C (a j)) := by
  choose a ha using fun j => hc (c j) (hcD j)
  refine ⟨a, fun j => ?_, ha⟩
  have h0 := hcD j
  rw [ha j, stepDer_C] at h0
  exact C_eq_zero.mp (IsFractionRing.injective F[X] L (h0.trans (map_zero _).symm))

/-- For a primitive `θ` with no new constants, a polynomial with a Liouville form is `D q + g` with
`q` a polynomial and `g ∈ F` with a Liouville form over `F`. -/
theorem prim_reduced (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) {p : F[X]}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w))) (algebraMap F[X] L p)) :
    ∃ (q : F[X]) (g : F), HasLiouvilleForm D g ∧ p = polyDelta D (C w) q + C g := by
  obtain ⟨ι, _, c, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D (C w)
  obtain ⟨a, haD, ha⟩ := exists_const hc c hcD
  obtain ⟨q, rfl⟩ : ∃ q : F[X], v = algebraMap F[X] L q := by
    refine exists_eq_algebraMap fun P hP => ?_
    have hdeg : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)
    exact (liouville_at hD hP (prim_normal hc hdeg)
      ((integralAt_algebraMap hP.prime P).mul hP.prime (integralAt_algebraMap hP.prime p)) c hcD
      (fun j => by rw [ha j]; exact integralAt_algebraMap hP.prime _) u _ hpv).1
  choose l hl hprop using fun j => exists_logDer_prim (D := D) (w := w) (u j)
  refine ⟨q, ∑ j, a j * (D (l j) / l j),
    ⟨ι, inferInstance, a, haD, l, 0, by rw [map_zero, add_zero]⟩, ?_⟩
  have hg : algebraMap F[X] L (C (∑ j, a j * (D (l j) / l j))) =
      ∑ j, algebraMap F[X] L (C (a j)) * algebraMap F[X] L (C (D (l j) / l j)) := by
    simp only [map_sum, map_mul]
  have key : algebraMap F[X] L (p - polyDelta D (C w) q - C (∑ j, a j * (D (l j) / l j))) =
      ∑ j, algebraMap F[X] L (C (a j)) * (stepDer D (algebraMap F[X] L (C w)) (u j) / u j -
        algebraMap F[X] L (C (D (l j) / l j))) := by
    rw [map_sub, map_sub, hpv, ← hD, hg]
    simp only [ha, mul_sub, Finset.sum_sub_distrib]
    ring
  have hprop' : IsProperWith (fun _ : F[X] => True)
      (algebraMap F[X] L (p - polyDelta D (C w) q - C (∑ j, a j * (D (l j) / l j)))) := by
    rw [key]
    exact IsProperWith.sum trivial (fun _ _ _ _ => trivial) _ fun j _ => (hprop j).const_mul _
  linear_combination eq_zero_of_isProperWith hprop'

/-- For a hyperexponential `θ` with no new constants, a Laurent polynomial `s / θᵏ` with a
Liouville form is `D (q / θᵏ') + g + b w`, with `b` a constant and `g ∈ F` with a Liouville form
over `F`, cleared of denominators. -/
theorem hexp_reduced (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {s : F[X]} {k : ℕ}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w * X)))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :
    ∃ (q : F[X]) (k' : ℕ) (g b : F), D b = 0 ∧ HasLiouvilleForm D g ∧
      s * X ^ k' = (polyDelta D (C w * X) q - C (k' * w) * q) * X ^ k +
        C (g + b * w) * X ^ (k + k') := by
  obtain ⟨ι, _, c, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D (C w * X)
  obtain ⟨a, haD, ha⟩ := exists_const hc c hcD
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  obtain ⟨q, k', rfl⟩ : ∃ (q : F[X]) (k' : ℕ),
      v = algebraMap F[X] L q / algebraMap F[X] L X ^ k' := by
    refine exists_eq_div_X_pow fun P hP hXP => ?_
    have hdeg : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)
    have h0 : P.coeff 0 ≠ 0 := fun h0 => hXP (X_dvd_iff.mpr h0)
    have hPX : ¬ P ∣ X ^ k := fun hd =>
      hXP (hP.dvd_symm irreducible_X (hP.prime.dvd_of_dvd_pow hd))
    have hint : IntegralAt P
        (algebraMap F[X] L P * (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :=
      ⟨P * s, X ^ k, hPX, by rw [map_mul, map_pow, mul_div_assoc]⟩
    exact (liouville_at hD hP (hexp_normal hc hdeg h0) hint c hcD
      (fun j => by rw [ha j]; exact integralAt_algebraMap hP.prime _) u _ hpv).1
  choose l e hl hprop using fun j => exists_logDer_hexp (D := D) (w := w) (u j)
  set g := ∑ j, a j * (D (l j) / l j) with hgdef
  set b := ∑ j, a j * (e j : F) with hbdef
  have hb : D b = 0 := by
    rw [hbdef, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Derivation.leibniz, haD, Derivation.map_intCast, smul_zero, smul_zero, add_zero]
  refine ⟨q, k', g, b, hb, ⟨ι, inferInstance, a, haD, l, 0, by rw [map_zero, add_zero]⟩, ?_⟩
  set R := polyDelta D (C w * X) q - C (k' * w) * q with hRdef
  have hDv : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L q / algebraMap F[X] L X ^ k') =
      algebraMap F[X] L R / algebraMap F[X] L X ^ k' := by
    rw [der_div, hD, ← map_pow, hD, polyDelta_hexp_X_pow, hRdef]
    simp only [map_sub, map_mul, map_pow]
    field_simp
  have hgb : g + b * w = ∑ j, a j * (D (l j) / l j + e j * w) := by
    rw [hgdef, hbdef, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set N := s * X ^ k' - R * X ^ k - C (g + b * w) * X ^ (k + k') with hNdef
  have key : algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k') =
      ∑ j, algebraMap F[X] L (C (a j)) * (stepDer D (algebraMap F[X] L (C w * X)) (u j) / u j -
        algebraMap F[X] L (C (D (l j) / l j + e j * w))) := by
    have e1 : algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k') =
        algebraMap F[X] L s / algebraMap F[X] L X ^ k -
          algebraMap F[X] L R / algebraMap F[X] L X ^ k' - algebraMap F[X] L (C (g + b * w)) := by
      rw [hNdef]
      simp only [map_sub, map_mul, map_pow]
      field_simp
      ring
    rw [e1, hpv, hDv, hgb]
    simp only [map_sum, map_mul, ha, mul_sub, Finset.sum_sub_distrib]
    ring
  have hS : ∀ a b : F[X], a.coeff 0 ≠ 0 → b.coeff 0 ≠ 0 → (a * b).coeff 0 ≠ 0 :=
    fun a b ha hb => by rw [mul_coeff_zero]; exact mul_ne_zero ha hb
  have hprop' : IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k')) := by
    rw [key]
    exact IsProperWith.sum (by simp) hS _ fun j _ => (hprop j).const_mul _
  linear_combination eq_zero_of_isProperWith_div_X_pow hprop'

omit [CharZero F] in
/-- For a primitive `θ` with no new constants, `w` is not a derivative in `F`. -/
theorem prim_not_der (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) (y : F) :
    D y ≠ w := by
  intro hy
  obtain ⟨a, ha⟩ := hc (algebraMap F[X] L (X - C y)) (by
    rw [stepDer_algebraMap_delta, map_sub, polyDelta_X, polyDelta_C, hy, sub_self, map_zero])
  have := congrArg natDegree (IsFractionRing.injective F[X] L ha)
  rw [natDegree_X_sub_C, natDegree_C] at this
  exact one_ne_zero this

/-- For a primitive `θ` with no new constants, the coefficient problems of a polynomial `p` with a
Liouville form, for `n ≥ deg p`: the coefficient of `θⁿ`, `n ≥ 1`, is `D b + c w` with `c` a
constant, and for `n = 0`, some `p₀ − c w` has a Liouville form over `F`. -/
theorem prim_coeff (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) {p : F[X]}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w))) (algebraMap F[X] L p))
    {n : ℕ} (hn : p.natDegree ≤ n) :
    (1 ≤ n → ∃ b c : F, D c = 0 ∧ p.coeff n = D b + c * w) ∧
      (n = 0 → ∃ c : F, D c = 0 ∧ HasLiouvilleForm D (p.coeff 0 - c * w)) := by
  obtain ⟨q, g, hg, hpq⟩ := prim_reduced hc h
  have hcoeff : ∀ i, p.coeff i =
      D (q.coeff i) + q.coeff (i + 1) * (i + 1) * w + if i = 0 then g else 0 := fun i => by
    rw [hpq, coeff_add, coeff_polyDelta_prim, coeff_C]
  have hq : q.natDegree ≤ n + 1 := by
    by_contra hlt
    rw [not_le] at hlt
    set M := q.natDegree with hMdef
    have hM : q.coeff M ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hlt)
    have cM := hcoeff M
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < M),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < M + 1), ite_eq_right (by omega)]
      at cM
    have cM1 := hcoeff (M - 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < M - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ M), ite_eq_right (by omega)] at cM1
    have hMc : ((M - 1 : ℕ) : F) + 1 = M := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hM0 : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply prim_not_der hc (-(q.coeff (M - 1)) / ((M : F) * q.coeff M))
    have hDM : D ((M : F) * q.coeff M) = 0 := by
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
      linear_combination -(M : F) * cM
    rw [hMc] at cM1
    rw [Derivation.leibniz_div_const _ _ _ hDM, map_neg, smul_eq_mul]
    field_simp
    linear_combination cM1
  constructor
  · intro hn1
    refine ⟨q.coeff n, q.coeff (n + 1) * (n + 1), ?_, ?_⟩
    · have c1 := hcoeff (n + 1)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 1 + 1),
        ite_eq_right (by omega)] at c1
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← Nat.cast_add_one,
        Derivation.map_natCast]
      push_cast at c1 ⊢
      linear_combination -((n : F) + 1) * c1
    · rw [hcoeff n, ite_eq_right (by omega)]
      ring
  · rintro rfl
    refine ⟨q.coeff 1, ?_, ?_⟩
    · have c1 := hcoeff 1
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < 1 + 1),
        ite_eq_right (by omega)] at c1
      linear_combination -c1
    · have h0 : p.coeff 0 - q.coeff 1 * w = D (q.coeff 0) + g := by
        rw [hcoeff 0, ite_eq_left rfl]
        ring
      rw [h0]
      exact (HasLiouvilleForm.der _).add hg

/-- For a hyperexponential `θ` with no new constants, the coefficient problems of a Laurent
polynomial `s / θᵏ` with a Liouville form: the coefficient of `θⁿ⁻ᵏ`, `n ≠ k`, is
`D y + (n − k) w y` for some `y ∈ F`, and some `sₖ − c w` has a Liouville form over `F`, with `c` a
constant. -/
theorem hexp_coeff (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {s : F[X]} {k : ℕ}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w * X)))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :
    (∀ n, n ≠ k → ∃ y : F, D y + (((n : ℤ) - k : ℤ) : F) * w * y = s.coeff n) ∧
      ∃ c : F, D c = 0 ∧ HasLiouvilleForm D (s.coeff k - c * w) := by
  obtain ⟨q, k', g, b, hb, hg, hid⟩ := hexp_reduced hc h
  have hcoeff : ∀ n, s.coeff n =
      (if k ≤ n + k' then (polyDelta D (C w * X) q - C (k' * w) * q).coeff (n + k' - k)
        else 0) + if n = k then g + b * w else 0 := by
    intro n
    have := congrArg (fun r => r.coeff (n + k')) hid
    rw [coeff_mul_X_pow, coeff_add, coeff_C_mul_X_pow, coeff_mul_X_pow'] at this
    rw [this]
    congr 1
    by_cases hnk : n = k
    · rw [ite_eq_left (by omega), ite_eq_left hnk]
    · rw [ite_eq_right (by omega), ite_eq_right hnk]
  refine ⟨fun n hn => ?_, b, hb, ?_⟩
  · rw [hcoeff n, ite_eq_right hn, add_zero]
    split_ifs with hle
    · refine ⟨q.coeff (n + k' - k), ?_⟩
      rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul]
      have hcast : ((n + k' - k : ℕ) : F) = (n : F) + k' - k := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hcast]
      push_cast
      ring
    · exact ⟨0, by simp⟩
  · rw [hcoeff k, ite_eq_left (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left, coeff_sub,
      coeff_polyDelta_hexp, coeff_C_mul]
    have e : D (q.coeff k') + k' * w * q.coeff k' - k' * w * q.coeff k' + (g + b * w) - b * w =
        D (q.coeff k') + g := by ring
    rw [e]
    exact (HasLiouvilleForm.der _).add hg

end Structure

section Residue

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- The residue criterion at a normal irreducible `P` dividing a squarefree `d`: when `a / d + r`
has a Liouville form and `r` is integral at `P`, the residue at `P` is a constant `c`, that is
`P ∣ a − c D d`. -/
theorem residue_const (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t))) {P d a : F[X]}
    (hP : Irreducible P) (hn : ¬ P ∣ polyDelta D t P) (hd : Squarefree d) (hPd : P ∣ d)
    {r : L} (hr : IntegralAt P r)
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L t))
      (algebraMap F[X] L a / algebraMap F[X] L d + r)) :
    ∃ c : F, D c = 0 ∧ P ∣ a - C c * polyDelta D t d := by
  obtain ⟨ι, _, cs, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D t
  obtain ⟨as, -, has⟩ := exists_const hc cs hcD
  obtain ⟨e, rfl⟩ := hPd
  have he : ¬ P ∣ e := fun ⟨e', he'⟩ => hP.not_isUnit (hd P ⟨e', by rw [he', mul_assoc]⟩)
  have hP0 : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have he0 : algebraMap F[X] L e ≠ 0 := algebraMap_ne_zero_of_not_dvd he
  have hf : IntegralAt P (algebraMap F[X] L P * (algebraMap F[X] L a /
      algebraMap F[X] L (P * e) + r)) := by
    have e1 : algebraMap F[X] L P * (algebraMap F[X] L a / algebraMap F[X] L (P * e) + r) =
        algebraMap F[X] L a / algebraMap F[X] L e + algebraMap F[X] L P * r := by
      rw [map_mul]
      field_simp
    rw [e1]
    have h1 : IntegralAt P (algebraMap F[X] L a / algebraMap F[X] L e) := ⟨a, e, he, rfl⟩
    exact h1.add hP.prime ((integralAt_algebraMap hP.prime P).mul hP.prime hr)
  obtain ⟨-, c₀, hc₀, -, hvan⟩ := liouville_at hD hP hn hf cs hcD
    (fun j => by rw [has j]; exact integralAt_algebraMap hP.prime _) u v hpv
  obtain ⟨c, rfl⟩ := hc c₀ hc₀
  have hcD' : D c = 0 := by
    have h0 := hc₀
    rw [stepDer_C] at h0
    exact C_eq_zero.mp (IsFractionRing.injective F[X] L (h0.trans (map_zero _).symm))
  refine ⟨c, hcD', (vanishesAt_algebraMap_iff (L := L) hP.prime).mp ?_⟩
  -- `(P f − c D P) · e` vanishes at `P`, and it is `a − c D (P e)` up to a multiple of `P`
  have hmul := hvan.mul hP.prime (integralAt_algebraMap hP.prime e)
  have e2 : (algebraMap F[X] L P * (algebraMap F[X] L a / algebraMap F[X] L (P * e) + r) -
      algebraMap F[X] L (C c) * stepDer D (algebraMap F[X] L t) (algebraMap F[X] L P)) *
        algebraMap F[X] L e =
      algebraMap F[X] L (a - C c * polyDelta D t (P * e)) +
        algebraMap F[X] L P * (r * algebraMap F[X] L e +
          algebraMap F[X] L (C c * polyDelta D t e)) := by
    rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [map_sub, map_mul, map_add]
    field_simp
    ring
  rw [e2] at hmul
  have hrest : VanishesAt P (algebraMap F[X] L P * (r * algebraMap F[X] L e +
      algebraMap F[X] L (C c * polyDelta D t e))) :=
    vanishesAt_mul_self ((hr.mul hP.prime (integralAt_algebraMap hP.prime e)).add hP.prime
      (integralAt_algebraMap hP.prime _))
  simpa using hmul.sub hP.prime hrest

end Residue

end SympyProofs.Calculus.RischExpLog
