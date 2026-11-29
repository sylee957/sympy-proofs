module

public import SympyProofs.Calculus.RischExpLog.Bound.Program
public import SympyProofs.Calculus.RischExpLog.PolyRde.Proof
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import SympyProofs.Calculus.RischExpLog.Reduced.Proof

/-! Every polynomial solution of `a q′ + b q = Σⱼ cⱼ Gⱼ` in the model has degree at most
`degreeBound`, in an admissible tower when the level below meets its specification.

* For `n = deg q ≥ 1`, the coefficient of `a q′ + b q` in degree `A + n` is
  `lc a · (q′)ₙ + b_A qₙ`, and the one in degree `A + n − 1` comes from `qₙ` and `qₙ₋₁`. One of
  them is nonzero, so `n` is bounded by `c`, unless an equation below holds.
* For a primitive `θ`, `θ′ = w` is not a derivative, so `D qₙ₋₁ + n w qₙ ≠ 0` for a constant
  `qₙ`. The equation below is `γ = D z + n w`, with `z = qₙ₋₁ / qₙ`, and limited integration finds
  the constant `n`, since `w` is not a derivative.
* For `θ = exp u`, `y θⁿ` is not a constant, so `D y + n w y ≠ 0`. The equation below makes
  `α − n w` a logarithmic derivative, and the integer is unique. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

section Coeff

variable {F : Type} [Field F]

/-- The coefficient of a product one below the top. -/
theorem coeff_mul_pred {p q : F[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hn : 1 ≤ n) :
    (p * q).coeff (m + (n - 1)) =
      p.coeff m * q.coeff (n - 1) + if m = 0 then 0 else p.coeff (m - 1) * q.coeff n := by
  rw [coeff_mul]
  have hz : ∀ x ∈ Finset.antidiagonal (m + (n - 1)), x.1 ≠ m → x.1 + 1 ≠ m →
      p.coeff x.1 * q.coeff x.2 = 0 := by
    intro x hx h1 h2
    rw [Finset.mem_antidiagonal] at hx
    by_cases hlt : m < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
  split_ifs with hm
  · subst hm
    rw [Finset.sum_eq_single (0, n - 1), add_zero]
    · intro x hx hne
      refine hz x hx (fun h0 => hne ?_) (by omega)
      rw [Finset.mem_antidiagonal] at hx
      exact Prod.ext h0 (by simp only at hx ⊢; omega)
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
  · rw [Finset.sum_eq_add (m, n - 1) (m - 1, n)]
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      refine hz x (Finset.mem_antidiagonal.mpr hx) (fun h0 => hne.1 ?_) (fun h0 => hne.2 ?_)
      · exact Prod.ext h0 (by simp only at hx ⊢; omega)
      · exact Prod.ext (by simp only; omega) (by simp only at hx ⊢; omega)
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by simp only; omega)) h

/-- `B > A`: the coefficient in degree `B + deg q` is `lc B · lc q`. -/
theorem natDegree_le_of_lt {A Bp q P : F[X]} (hP : P.natDegree ≤ q.natDegree)
    (hB : A.natDegree < Bp.natDegree) :
    q.natDegree ≤ (A * P + Bp * q).natDegree - Bp.natDegree := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hBp : Bp ≠ 0 := by
    rintro rfl
    simp at hB
  have h1 : (A * P).coeff (Bp.natDegree + q.natDegree) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl hP) (by omega))
  have h2 : (Bp * q).coeff (Bp.natDegree + q.natDegree) = Bp.leadingCoeff * q.leadingCoeff :=
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl
  have hne : (A * P + Bp * q).coeff (Bp.natDegree + q.natDegree) ≠ 0 := by
    rw [coeff_add, h1, h2, zero_add]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hBp) (leadingCoeff_ne_zero.mpr hq)
  have := le_natDegree_of_ne_zero hne
  omega

end Coeff

section Prim

variable {F : Type} [Field F] [CharZero F] {D : Derivation ℤ F F} {w : F}

/-- For a constant `qₙ ≠ 0` and `n ≥ 1`, `D qₙ₋₁ + qₙ n w ≠ 0`, since `w` is not a derivative. -/
theorem prim_second_ne (hnd : ∀ y : F, D y ≠ w) {q : F[X]} (hn : 1 ≤ q.natDegree)
    (hD : D q.leadingCoeff = 0) :
    D (q.coeff (q.natDegree - 1)) + q.leadingCoeff * q.natDegree * w ≠ 0 := by
  intro h
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hn0 : (q.natDegree : F) ≠ 0 := by exact_mod_cast (by omega : q.natDegree ≠ 0)
  have hc : D (q.leadingCoeff * q.natDegree) = 0 := by
    rw [Derivation.leibniz, Derivation.map_natCast, hD, smul_zero, smul_zero, add_zero]
  apply hnd (-(q.coeff (q.natDegree - 1)) / (q.leadingCoeff * q.natDegree))
  rw [der_div, hc, mul_zero, sub_zero, map_neg,
    show D (q.coeff (q.natDegree - 1)) = -(q.leadingCoeff * q.natDegree * w) by
      linear_combination h]
  field_simp

omit [CharZero F] in
theorem coeff_polyDelta_prim_top (q : F[X]) :
    (polyDelta D (C w) q).coeff q.natDegree = D q.leadingCoeff := by
  rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
    zero_mul, add_zero]
  rfl

omit [CharZero F] in
theorem coeff_polyDelta_prim_pred {q : F[X]} (hn : 1 ≤ q.natDegree) :
    (polyDelta D (C w) q).coeff (q.natDegree - 1) =
      D (q.coeff (q.natDegree - 1)) + q.leadingCoeff * q.natDegree * w := by
  rw [coeff_polyDelta_prim, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  rfl

omit [CharZero F] in
theorem ite_zero_mul' (c : Prop) [Decidable c] (a x : F) :
    (if c then 0 else a * x) = (if c then 0 else a) * x := by
  rw [ite_mul, zero_mul]

/-- Primitive `θ`, `B < A − 1` or `b = 0`. -/
theorem prim_natDegree_le_lt (hnd : ∀ y : F, D y ≠ w) {A Bp q : F[X]} (hA : A ≠ 0)
    (hB : Bp = 0 ∨ Bp.natDegree + 1 < A.natDegree) :
    q.natDegree ≤ (A * polyDelta D (C w) q + Bp * q).natDegree + 1 - A.natDegree := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hn
  · omega
  have hBq : ∀ j, A.natDegree + q.natDegree - 1 ≤ j → (Bp * q).coeff j = 0 := by
    intro j hj
    rcases hB with rfl | hB
    · rw [zero_mul, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl le_rfl) (by omega))
  have hδ := natDegree_polyDelta_prim_le D w q
  have hlA := leadingCoeff_ne_zero.mpr hA
  by_cases hD : D q.leadingCoeff = 0
  · have hne : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + (q.natDegree - 1)) ≠ 0 := by
      rw [coeff_add, coeff_mul_pred le_rfl hδ hn, coeff_polyDelta_prim_pred hn,
        coeff_polyDelta_prim_top, hD, hBq _ (by omega)]
      simp only [mul_zero, ite_self, add_zero]
      exact mul_ne_zero hlA (prim_second_ne hnd hn hD)
    have := le_natDegree_of_ne_zero hne
    omega
  · have hne : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + q.natDegree) ≠ 0 := by
      rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl hδ, coeff_polyDelta_prim_top,
        hBq _ (by omega), add_zero]
      exact mul_ne_zero hlA hD
    have := le_natDegree_of_ne_zero hne
    omega

omit [CharZero F] in
/-- Primitive `θ`, `B = A − 1`: the bound, or `α = D z + n w` for `α = −lc B / lc A`. -/
theorem prim_natDegree_le_pred {A Bp q : F[X]} (hA : A ≠ 0)
    (hB : Bp.natDegree + 1 = A.natDegree) :
    q.natDegree ≤ (A * polyDelta D (C w) q + Bp * q).natDegree + 1 - A.natDegree ∨
      ∃ z : F, -(Bp.leadingCoeff / A.leadingCoeff) = D z + q.natDegree * w := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hn
  · exact Or.inl (by omega)
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hδ := natDegree_polyDelta_prim_le D w q
  have hlA := leadingCoeff_ne_zero.mpr hA
  have hBq1 : (Bp * q).coeff (A.natDegree + q.natDegree) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl le_rfl) (by omega))
  have hBq2 : (Bp * q).coeff (A.natDegree + (q.natDegree - 1)) =
      Bp.leadingCoeff * q.leadingCoeff := by
    rw [show A.natDegree + (q.natDegree - 1) = Bp.natDegree + q.natDegree by omega]
    exact coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl
  by_cases hD : D q.leadingCoeff = 0
  · have hE2 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + (q.natDegree - 1)) =
        A.leadingCoeff * (D (q.coeff (q.natDegree - 1)) + q.leadingCoeff * q.natDegree * w) +
          Bp.leadingCoeff * q.leadingCoeff := by
      rw [coeff_add, coeff_mul_pred le_rfl hδ hn, coeff_polyDelta_prim_pred hn,
        coeff_polyDelta_prim_top, hD, hBq2]
      simp only [mul_zero, ite_self, add_zero]
      rfl
    by_cases h2 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + (q.natDegree - 1)) = 0
    · right
      rw [hE2] at h2
      have hDs : D (q.coeff (q.natDegree - 1)) = -(q.leadingCoeff * q.natDegree * w) -
          Bp.leadingCoeff * q.leadingCoeff / A.leadingCoeff := by
        field_simp
        linear_combination h2
      refine ⟨q.coeff (q.natDegree - 1) / q.leadingCoeff, ?_⟩
      rw [der_div, hD, mul_zero, sub_zero, hDs]
      field_simp
      ring
    · left
      have := le_natDegree_of_ne_zero h2
      omega
  · left
    have hne : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + q.natDegree) ≠ 0 := by
      rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl hδ, coeff_polyDelta_prim_top, hBq1,
        add_zero]
      exact mul_ne_zero hlA hD
    have := le_natDegree_of_ne_zero hne
    omega

omit [CharZero F] in
/-- Primitive `θ`, `B = A`: the bound, or `β = D z + n w` for
`β = (a_{A−1} lc B / lc A − b_{A−1}) / lc A`. -/
theorem prim_natDegree_le_eq {A Bp q : F[X]} (hA : A ≠ 0) (hB : Bp.natDegree = A.natDegree) :
    q.natDegree ≤ (A * polyDelta D (C w) q + Bp * q).natDegree + 1 - A.natDegree ∨
      ∃ z : F, ((if A.natDegree = 0 then 0 else A.coeff (A.natDegree - 1)) * Bp.leadingCoeff /
          A.leadingCoeff - (if A.natDegree = 0 then 0 else Bp.coeff (A.natDegree - 1))) /
          A.leadingCoeff = D z + q.natDegree * w := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hn
  · exact Or.inl (by omega)
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hδ := natDegree_polyDelta_prim_le D w q
  have hlA := leadingCoeff_ne_zero.mpr hA
  have hlB : Bp.leadingCoeff = Bp.coeff A.natDegree := by rw [leadingCoeff, hB]
  have hE1 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + q.natDegree) =
      A.leadingCoeff * D q.leadingCoeff + Bp.leadingCoeff * q.leadingCoeff := by
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl hδ, coeff_polyDelta_prim_top,
      coeff_mul_add_eq_of_natDegree_le hB.le le_rfl, hlB]
    rfl
  by_cases h1 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + q.natDegree) = 0
  · rw [hE1] at h1
    have hDl : D q.leadingCoeff = -(Bp.leadingCoeff / A.leadingCoeff) * q.leadingCoeff := by
      field_simp
      linear_combination h1
    obtain ⟨ap, hap⟩ : ∃ ap, (if A.natDegree = 0 then 0 else A.coeff (A.natDegree - 1)) = ap :=
      ⟨_, rfl⟩
    obtain ⟨bp, hbp⟩ : ∃ bp, (if A.natDegree = 0 then 0 else Bp.coeff (A.natDegree - 1)) = bp :=
      ⟨_, rfl⟩
    have hE2 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + (q.natDegree - 1)) =
        A.leadingCoeff * (D (q.coeff (q.natDegree - 1)) + q.leadingCoeff * q.natDegree * w) +
          ap * D q.leadingCoeff + (Bp.leadingCoeff * q.coeff (q.natDegree - 1) +
            bp * q.leadingCoeff) := by
      rw [coeff_add, coeff_mul_pred le_rfl hδ hn, coeff_polyDelta_prim_pred hn,
        coeff_polyDelta_prim_top, coeff_mul_pred hB.le le_rfl hn, ite_zero_mul', ite_zero_mul',
        hap, hbp, ← hlB]
      rfl
    by_cases h2 : (A * polyDelta D (C w) q + Bp * q).coeff (A.natDegree + (q.natDegree - 1)) = 0
    · right
      rw [hE2] at h2
      have hDs : D (q.coeff (q.natDegree - 1)) = (-(A.leadingCoeff * q.leadingCoeff *
          q.natDegree * w) - ap * D q.leadingCoeff - Bp.leadingCoeff * q.coeff (q.natDegree - 1) -
          bp * q.leadingCoeff) / A.leadingCoeff := by
        field_simp
        linear_combination h2
      refine ⟨q.coeff (q.natDegree - 1) / q.leadingCoeff, ?_⟩
      rw [hap, hbp, der_div, hDs, hDl]
      field_simp
      ring
    · left
      have := le_natDegree_of_ne_zero h2
      omega
  · left
    have := le_natDegree_of_ne_zero h1
    omega

end Prim

section Hexp

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

omit [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L] in
theorem polyDelta_hexp_C_mul_X_pow (y : F) (n : ℕ) :
    polyDelta D (C w * X) (C y * X ^ n) = C (D y + n * w * y) * X ^ n := by
  rw [Derivation.leibniz, polyDelta_hexp_X_pow, polyDelta_C, smul_eq_mul, smul_eq_mul]
  simp only [C_add, C_mul]
  ring

omit [CharZero F] in
/-- For `θ = exp u` with no new constants, `y θⁿ` is not a constant: `D y + n w y ≠ 0`. -/
theorem hexp_der_ne (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X)))) {y : F}
    (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) : D y + n * w * y ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := hc (algebraMap F[X] L (C y * X ^ n)) (by
    rw [stepDer_algebraMap_delta, polyDelta_hexp_C_mul_X_pow, h, C_0, zero_mul, map_zero])
  have := congrArg natDegree (IsFractionRing.injective F[X] L ha)
  rw [natDegree_C_mul_X_pow n y hy, natDegree_C] at this
  omega

omit [CharZero F] in
/-- For `θ = exp u` with no new constants, at most one integer `μ` makes `x + μ w` a logarithmic
derivative. -/
theorem hexp_isLogDeriv_unique (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {x : F} {μ₁ μ₂ : ℤ} (h₁ : IsLogDeriv D (x + μ₁ * w)) (h₂ : IsLogDeriv D (x + μ₂ * w)) :
    μ₁ = μ₂ := by
  obtain ⟨z₁, hz₁, hD₁⟩ := h₁
  obtain ⟨z₂, hz₂, hD₂⟩ := h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = μ₂ - μ₁ := ⟨(μ₂ - μ₁).toNat, by omega⟩
    apply hexp_der_ne hc (div_ne_zero hz₁ hz₂) (n := e) (by omega)
    have hcast : (e : F) = (μ₂ : F) - μ₁ := by rw [← Int.cast_natCast, he, Int.cast_sub]
    rw [der_div, hD₁, hD₂, hcast]
    field_simp
    ring
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = μ₁ - μ₂ := ⟨(μ₁ - μ₂).toNat, by omega⟩
    apply hexp_der_ne hc (div_ne_zero hz₂ hz₁) (n := e) (by omega)
    have hcast : (e : F) = (μ₁ : F) - μ₂ := by rw [← Int.cast_natCast, he, Int.cast_sub]
    rw [der_div, hD₁, hD₂, hcast]
    field_simp
    ring

omit [CharZero F] in
/-- `θ = exp u`, `B < A` or `b = 0`. -/
theorem hexp_natDegree_le_lt (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {A Bp q : F[X]} (hA : A ≠ 0) (hB : Bp = 0 ∨ Bp.natDegree < A.natDegree) :
    q.natDegree ≤ (A * polyDelta D (C w * X) q + Bp * q).natDegree - A.natDegree := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hn
  · omega
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hBq : (Bp * q).coeff (A.natDegree + q.natDegree) = 0 := by
    rcases hB with rfl | hB
    · rw [zero_mul, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le_of_le le_rfl le_rfl) (by omega))
  have hne : (A * polyDelta D (C w * X) q + Bp * q).coeff (A.natDegree + q.natDegree) ≠ 0 := by
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_polyDelta_hexp_le D w q),
      coeff_polyDelta_hexp, hBq, add_zero]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA) (hexp_der_ne hc hq0 hn)
  have := le_natDegree_of_ne_zero hne
  omega

omit [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L] in
/-- `θ = exp u`, `B = A`: the bound, or `α − n w` is a logarithmic derivative, for
`α = −lc B / lc A`. -/
theorem hexp_natDegree_le_eq {A Bp q : F[X]} (hA : A ≠ 0) (hB : Bp.natDegree = A.natDegree) :
    q.natDegree ≤ (A * polyDelta D (C w * X) q + Bp * q).natDegree - A.natDegree ∨
      IsLogDeriv D (-(Bp.leadingCoeff / A.leadingCoeff) + ((-(q.natDegree : ℤ) : ℤ) : F) * w) := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hn
  · exact Or.inl (by omega)
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hlA := leadingCoeff_ne_zero.mpr hA
  have hlB : Bp.leadingCoeff = Bp.coeff A.natDegree := by rw [leadingCoeff, hB]
  have hE1 : (A * polyDelta D (C w * X) q + Bp * q).coeff (A.natDegree + q.natDegree) =
      A.leadingCoeff * (D q.leadingCoeff + q.natDegree * w * q.leadingCoeff) +
        Bp.leadingCoeff * q.leadingCoeff := by
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_polyDelta_hexp_le D w q),
      coeff_polyDelta_hexp, coeff_mul_add_eq_of_natDegree_le hB.le le_rfl, hlB]
    rfl
  by_cases h1 : (A * polyDelta D (C w * X) q + Bp * q).coeff (A.natDegree + q.natDegree) = 0
  · right
    rw [hE1] at h1
    refine ⟨q.leadingCoeff, hq0, ?_⟩
    push_cast
    field_simp
    linear_combination h1
  · left
    have := le_natDegree_of_ne_zero h1
    omega

end Hexp

section Spec

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))

omit [Algebra (K R nc) k] in
theorem K.ofBase_natCast (N : ℕ) :
    ∀ n, K.ofBase (nc + n) ((N : ℕ) : K R nc) = (N : K R (nc + n))
  | 0 => K.ofBase_self _
  | n + 1 => by
    rw [K.ofBase_succ, K.ofBase_natCast N n]
    exact map_natCast K.liftHom N

omit [Algebra (K R nc) k] in
/-- A natural number of `K R (nc + n)` is found by `natOfConst`. -/
theorem natOfConst_natCast [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] (N : ℕ) : natOfConst (nc := nc) ((N : ℕ) : K R (nc + n))
        = some N := by
  rw [natOfConst, ← K.ofBase_natCast N n, constValue_ofBase, Option.bind_some, natValue_natCast]

theorem leadingCoeff_polyVal (p : DensePoly (K R (nc + n))) :
    (polyVal k p).leadingCoeff = K.val k p.leadingCoeff := by
  rw [polyVal, leadingCoeff_map_of_injective (K.val_injective k), Bridge.leadingCoeff_toPolynomial]

/-- The coefficient below the top of `q`, read at the degree of `p`, when the sizes agree. -/
theorem prevCoeff_val {p q : DensePoly (K R (nc + n))} (hpq : q.size = p.size) :
    (if (polyVal k p).natDegree = 0 then 0 else (polyVal k q).coeff ((polyVal k p).natDegree - 1)) =
      K.val k (prevCoeff q) := by
  rw [natDegree_polyVal, prevCoeff]
  split_ifs with h1 h2 h2
  · rw [map_zero]
  · omega
  · omega
  · rw [coeff_polyVal, hpq]
    congr 2

variable {k v}

/-- The integer from limited integration: if `γ = D z + N w` in the model and `w` is not a
derivative there, limited integration below finds the constant `N`. -/
theorem limitedDegree_eq [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} (hB : B.Spec k v)
        {γ w : K R (nc + n)}
    (hnd : ∀ y : Model k n, modelDer (fun i => K.val k (v i)) y ≠ K.val k w) {N : ℕ}
    {z : Model k n} (hz : K.val k γ = modelDer (fun i => K.val k (v i)) z + N * K.val k w) :
    limitedDegree B γ w = N := by
  unfold limitedDegree
  cases hl : B.limitedIntegrate γ w with
  | none =>
    exact absurd hz (hB.limitedIntegrate_complete hl z N (Derivation.map_natCast _ N))
  | some p =>
    obtain ⟨z₀, c₀⟩ := p
    obtain ⟨hγ, hc₀⟩ := hB.limitedIntegrate_sound hl
    have hγ' : K.val k γ = modelDer (fun i => K.val k (v i)) (K.val k z₀) +
        K.val k c₀ * K.val k w := by
      rw [hγ, map_add, K.val_der, map_mul]
    have hDc : modelDer (fun i => K.val k (v i)) (K.val k c₀) = 0 := by
      rw [← K.val_der, hc₀, map_zero]
    have hcN : K.val k c₀ = N := by
      by_contra hne
      have hne' : (N : Model k n) - K.val k c₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hdiff : modelDer (fun i => K.val k (v i)) (K.val k z₀ - z) =
          ((N : Model k n) - K.val k c₀) * K.val k w := by
        rw [map_sub]
        linear_combination hz - hγ'
      apply hnd ((K.val k z₀ - z) / ((N : Model k n) - K.val k c₀))
      rw [der_div, hdiff, map_sub, Derivation.map_natCast, hDc, sub_zero, mul_zero, sub_zero]
      field_simp
    have hc : c₀ = (N : K R (nc + n)) := K.val_injective k (by rw [hcN, map_natCast])
    simp only [hc, natOfConst_natCast, Option.getD_some]

/-- The integer from `logRelations`: if `α − N w` is a logarithmic derivative in the model and at
most one integer does this, `logRelations` below finds it. -/
theorem logDegree_eq {B : Below R nc (nc + n)} (hB : B.Spec k v) {α w : K R (nc + n)}
    (hw : ∃ u, K.der v u = w)
    (huniq : ∀ μ₁ μ₂ : ℤ,
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₁ : Model k n) * K.val k w) →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₂ : Model k n) * K.val k w) →
      μ₁ = μ₂)
    {N : ℕ} (h : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k α + ((-(N : ℤ) : ℤ) : Model k n) * K.val k w)) :
    logDegree B α w = N := by
  have hval : ∀ μ : ℤ, (⟨α, [w], [], [[]]⟩ : LogProblem R nc (nc + n)).value k [μ] =
      K.val k α + (μ : Model k n) * K.val k w := fun μ => by
    simp [LogProblem.value]
  have hsome : B.logRelations ⟨α, [w], [], [[]]⟩ = some [-(N : ℤ)] := by
    refine hB.logRelations_complete (LogProblem.wellFormed_single v α hw) rfl
      (by rw [hval]; exact h) ?_
    intro ms hms hlog
    obtain ⟨μ, rfl⟩ := List.length_eq_one_iff.mp hms
    rw [hval] at hlog
    rw [huniq μ _ hlog h]
  simp [logDegree, hsome]

/-- Every polynomial solution of `a q′ + b q = Σⱼ cⱼ Gⱼ` in the model has degree at most
`degreeBound`: in an admissible tower, when the level below meets its specification, for `a ≠ 0`,
and with `θ = exp u` in the hyperexponential case. -/
theorem degreeBound_spec [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} (hB : B.Spec k v)
        (m : Monomial (K R (nc + n)))
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀)
    {a : DensePoly (K R (nc + n))} (ha : Bridge.toPolynomial a ≠ 0) (b : DensePoly (K R (nc + n)))
    (Gs : List (DensePoly (K R (nc + n)))) {q : (Model k n)[X]} {cs : List k}
    (h : modelLA k v m a b q =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))) :
    q.natDegree ≤ degreeBound B m a b Gs := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hA : polyVal k a ≠ 0 := Polynomial.map_ne_zero ha
  have hsa : a.size ≠ 0 := fun h0 =>
    ha (by rw [(DensePoly.size_eq_zero_iff a).mp h0, Bridge.toPolynomial_zero])
  have hdA := natDegree_polyVal k a
  have hdB := natDegree_polyVal k b
  have hlA := leadingCoeff_polyVal k a
  have hlB := leadingCoeff_polyVal k b
  have hc : (modelLA k v m a b q).natDegree ≤ maxSize Gs - 1 := by
    rw [h]
    refine natDegree_listDot_le k cs fun p hp => ?_
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
    rw [natDegree_polyVal]
    have := le_foldr_max (List.mem_map_of_mem (f := fun P : DensePoly (K R (nc + n)) => P.size) hG)
    unfold maxSize
    omega
  have hb0 : (b.size == 0) = true → polyVal k b = 0 := fun h0 => by
    rw [(DensePoly.size_eq_zero_iff b).mp (beq_iff_eq.mp h0), polyVal_zero]
  have hbs : ¬ (b.size == 0) = true → b.size ≠ 0 := fun h0 h1 => h0 (beq_iff_eq.mpr h1)
  unfold degreeBound
  cases m with
  | prim w₀ =>
    have ht : (Bridge.toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
      rw [Monomial.deriv, Bridge.toPolynomial_C, Polynomial.map_C]
    have hnc := noNewConstants_of_admissible v (.prim w₀) k hk
    rw [ht] at hnc
    have hnd : ∀ y, modelDer (fun i => K.val k (v i)) y ≠ K.val k w₀ := prim_not_der hnc
    have hE : modelLA k v (.prim w₀) a b q = polyVal k a *
        polyDelta (modelDer fun i => K.val k (v i)) (C (K.val k w₀)) q + polyVal k b * q := by
      rw [modelLA, show polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) from ht]
    rw [hE] at hc
    dsimp only
    split_ifs with hb h1 h2 h3
    · have := prim_natDegree_le_lt hnd hA (Bp := polyVal k b) (q := q) (Or.inl (hb0 hb))
      omega
    · have := natDegree_le_of_lt (A := polyVal k a) (Bp := polyVal k b)
        (natDegree_polyDelta_prim_le (modelDer fun i => K.val k (v i)) (K.val k w₀) q)
        (by omega)
      omega
    · have := prim_natDegree_le_lt hnd hA (Bp := polyVal k b) (q := q) (Or.inr (by omega))
      omega
    · rcases prim_natDegree_le_pred (D := modelDer fun i => K.val k (v i)) (w := K.val k w₀)
          (q := q) hA (Bp := polyVal k b) (by omega) with hle | ⟨z, hz⟩
      · exact le_max_of_le_left (by omega)
      · rw [hlA, hlB] at hz
        exact le_max_of_le_right (limitedDegree_eq hB hnd (z := z)
          (by rw [map_neg, map_div₀]; exact hz)).ge
    · have hsize : b.size = a.size := by
        have := hbs hb
        omega
      rcases prim_natDegree_le_eq (D := modelDer fun i => K.val k (v i)) (w := K.val k w₀)
          (q := q) hA (Bp := polyVal k b) (by omega) with hle | ⟨z, hz⟩
      · exact le_max_of_le_left (by omega)
      · rw [prevCoeff_val k (p := a) (q := a) rfl, prevCoeff_val k (p := a) (q := b) hsize, hlA,
          hlB] at hz
        exact le_max_of_le_right (limitedDegree_eq hB hnd (z := z)
          (by rw [map_div₀, map_sub, map_div₀, map_mul]; exact hz)).ge
  | hexp w₀ =>
    have ht : (Bridge.toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
        C (K.val k w₀) * X := by
      rw [Monomial.deriv, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
    have hnc := noNewConstants_of_admissible v (.hexp w₀) k hk
    rw [ht] at hnc
    have hE : modelLA k v (.hexp w₀) a b q = polyVal k a *
        polyDelta (modelDer fun i => K.val k (v i)) (C (K.val k w₀) * X) q + polyVal k b * q := by
      rw [modelLA, show polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X from ht]
    rw [hE] at hc
    obtain ⟨u, hu⟩ := hw w₀ rfl
    dsimp only
    split_ifs with hb h1 h2
    · have := hexp_natDegree_le_lt hnc hA (Bp := polyVal k b) (q := q) (Or.inl (hb0 hb))
      omega
    · have := natDegree_le_of_lt (A := polyVal k a) (Bp := polyVal k b)
        (natDegree_polyDelta_hexp_le (modelDer fun i => K.val k (v i)) (K.val k w₀) q)
        (by omega)
      omega
    · have := hexp_natDegree_le_lt hnc hA (Bp := polyVal k b) (q := q) (Or.inr (by omega))
      omega
    · have := hbs hb
      rcases hexp_natDegree_le_eq (D := modelDer fun i => K.val k (v i)) (w := K.val k w₀)
          (q := q) hA (Bp := polyVal k b) (by omega) with hle | hlog
      · exact le_max_of_le_left (by omega)
      · rw [hlA, hlB] at hlog
        exact le_max_of_le_right (logDegree_eq hB ⟨u, hu⟩
          (fun μ₁ μ₂ h₁ h₂ => hexp_isLogDeriv_unique hnc h₁ h₂)
          (by rw [map_neg, map_div₀]; exact hlog)).ge

end Spec

end SympyProofs.Calculus.RischExpLog
