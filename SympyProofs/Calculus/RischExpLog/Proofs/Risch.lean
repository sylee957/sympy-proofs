module

public import SympyProofs.Calculus.RischExpLog.Programs.Risch
public import SympyProofs.Calculus.RischExpLog.Proofs.Constants
public import SympyProofs.Calculus.RischExpLog.Proofs.Denominator
public import SympyProofs.Calculus.RischExpLog.Proofs.Normal
public import SympyProofs.Calculus.RischExpLog.Proofs.PolyRisch

/-! The degree bound and the special denominator hold, and `solveStep` is exact. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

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

section BoundPart

open HexPolyTheory (leadingCoeff_toPolynomial toPolynomial toPolynomial_C toPolynomial_monomial
  toPolynomial_zero)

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

variable {F : Type} [Field F] {D : Derivation ℤ F F} {w : F}

theorem coeff_polyDelta_prim_top (q : F[X]) :
    (polyDelta D (C w) q).coeff q.natDegree = D q.leadingCoeff := by
  rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
    zero_mul, add_zero]
  rfl

theorem coeff_polyDelta_prim_pred {q : F[X]} (hn : 1 ≤ q.natDegree) :
    (polyDelta D (C w) q).coeff (q.natDegree - 1) =
      D (q.coeff (q.natDegree - 1)) + q.leadingCoeff * q.natDegree * w := by
  rw [coeff_polyDelta_prim, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  rfl

theorem ite_zero_mul' (c : Prop) [Decidable c] (a x : F) :
    (if c then 0 else a * x) = (if c then 0 else a) * x := by
  rw [ite_mul, zero_mul]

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

variable [CharZero F]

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

end Prim

section Hexp

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

theorem polyDelta_hexp_C_mul_X_pow (y : F) (n : ℕ) :
    polyDelta D (C w * X) (C y * X ^ n) = C (D y + n * w * y) * X ^ n := by
  rw [Derivation.leibniz, polyDelta_hexp_X_pow, polyDelta_C, smul_eq_mul, smul_eq_mul]
  simp only [C_add, C_mul]
  ring

/-- For `θ = exp u` with no new constants, `y θⁿ` is not a constant: `D y + n w y ≠ 0`. -/
theorem hexp_der_ne (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X)))) {y : F}
    (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) : D y + n * w * y ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := hc (algebraMap F[X] L (C y * X ^ n)) (by
    rw [stepDer_algebraMap_delta, polyDelta_hexp_C_mul_X_pow, h, C_0, zero_mul, map_zero])
  have := congrArg natDegree (IsFractionRing.injective F[X] L ha)
  rw [natDegree_C_mul_X_pow n y hy, natDegree_C] at this
  omega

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

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))

theorem K.ofBase_natCast (N : ℕ) :
    ∀ n, K.ofBase (nc + n) ((N : ℕ) : K nc) = (N : K (nc + n))
  | 0 => K.ofBase_self _
  | n + 1 => by
    rw [K.ofBase_succ, K.ofBase_natCast N n]
    exact map_natCast K.liftHom N

variable [AlphaFits pα nc]

/-- A natural number of `K (nc + n)` is found by `natOfConst`. -/
theorem natOfConst_natCast (N : ℕ) : natOfConst (nc := nc) ((N : ℕ) : K (nc + n))
        = some N := by
  rw [natOfConst, ← K.ofBase_natCast N n, constValue_ofBase, Option.bind_some, natValue_natCast]

theorem leadingCoeff_polyVal (p : DensePoly (K (nc + n))) :
    (polyVal k p).leadingCoeff = K.val k p.leadingCoeff := by
  rw [polyVal, leadingCoeff_map_of_injective (K.val_injective k), leadingCoeff_toPolynomial]

/-- The coefficient below the top of `q`, read at the degree of `p`, when the sizes agree. -/
theorem prevCoeff_val {p q : DensePoly (K (nc + n))} (hpq : q.size = p.size) :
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
theorem limitedDegree_eq {B : Level nc (nc + n)} (hB : B.Spec k v)
        {γ w : K (nc + n)}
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
    have hc : c₀ = (N : K (nc + n)) := K.val_injective k (by rw [hcN, map_natCast])
    simp only [hc, natOfConst_natCast, Option.getD_some]

/-- The integer from `logRelations`: if `α − N w` is a logarithmic derivative in the model and at
most one integer does this, `logRelations` below finds it. -/
theorem logDegree_eq {B : Level nc (nc + n)} (hB : B.Spec k v) {α w : K (nc + n)}
    (hw : ∃ u, K.der v u = w)
    (huniq : ∀ μ₁ μ₂ : ℤ,
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₁ : Model k n) * K.val k w) →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₂ : Model k n) * K.val k w) →
      μ₁ = μ₂)
    {N : ℕ} (h : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k α + ((-(N : ℤ) : ℤ) : Model k n) * K.val k w)) :
    logDegree B α w = N := by
  have hval : ∀ μ : ℤ, (⟨α, [w], [], [[]]⟩ : LogProblem nc (nc + n)).value k [μ] =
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
theorem degreeBound_spec {B : Level nc (nc + n)} (hB : B.Spec k v)
        (m : Monomial (K (nc + n)))
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀)
    {a : DensePoly (K (nc + n))} (ha : toPolynomial a ≠ 0) (b : DensePoly (K (nc + n)))
    (Gs : List (DensePoly (K (nc + n)))) {q : (Model k n)[X]} {cs : List k}
    (h : modelLA k v m a b q =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))) :
    q.natDegree ≤ degreeBound B m a b Gs := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hA : polyVal k a ≠ 0 := Polynomial.map_ne_zero ha
  have hsa : a.size ≠ 0 := fun h0 =>
    ha (by rw [(DensePoly.size_eq_zero_iff a).mp h0, toPolynomial_zero])
  have hdA := natDegree_polyVal k a
  have hdB := natDegree_polyVal k b
  have hlA := leadingCoeff_polyVal k a
  have hlB := leadingCoeff_polyVal k b
  have hc : (modelLA k v m a b q).natDegree ≤ maxSize Gs - 1 := by
    rw [h]
    refine natDegree_listDot_le k cs fun p hp => ?_
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
    rw [natDegree_polyVal]
    have := le_foldr_max (List.mem_map_of_mem (f := fun P : DensePoly (K (nc + n)) => P.size) hG)
    unfold maxSize
    omega
  have hb0 : (b.size == 0) = true → polyVal k b = 0 := fun h0 => by
    rw [(DensePoly.size_eq_zero_iff b).mp (beq_iff_eq.mp h0), polyVal_zero]
  have hbs : ¬ (b.size == 0) = true → b.size ≠ 0 := fun h0 h1 => h0 (beq_iff_eq.mpr h1)
  unfold degreeBound
  cases m with
  | prim w₀ =>
    have ht : (toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
      rw [Monomial.deriv, toPolynomial_C, Polynomial.map_C]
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
    have ht : (toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
        C (K.val k w₀) * X := by
      rw [Monomial.deriv, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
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

end BoundPart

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

section SpecialPart

open HexPolyTheory (toPolynomial toPolynomial_monomial)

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

variable [CharZero F]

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

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

open Hex

theorem poleOrder_le (Q : DensePoly (K (nc + n))) (j : ℕ) : poleOrder Q j ≤ j := by
  unfold poleOrder
  split_ifs <;> omega

theorem le_maxPole {parts : List (DensePoly (K (nc + n)) × ℕ × K (nc + (n + 1)))} {p}
    (hp : p ∈ parts) : poleOrder p.1 p.2.1 ≤ maxPole parts :=
  le_foldr_max (List.mem_map.mpr ⟨p, hp, rfl⟩)

variable [AlphaFits pα nc]

theorem polyVal_monomial_one (j : ℕ) : polyVal k (DensePoly.monomial j (1 : K (nc + n)))
    = X ^ j := by
  rw [polyVal_monomial, map_one, ← C_mul_X_pow_eq_monomial, C_1, one_mul]

theorem val_join (N D : DensePoly (K (nc + n))) :
    K.val k (n := n + 1) (K.join N D) = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k N) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k D) := by
  rw [K.join, map_div₀, K.val_evalGen_polyVal, K.val_evalGen_polyVal]

theorem val_join_monomial (N : DensePoly (K (nc + n))) (j : ℕ) :
    K.val k (n := n + 1) (K.join N (DensePoly.monomial j 1)) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k N) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ j := by
  rw [val_join, polyVal_monomial_one, map_pow]

/-- Dividing out `θʲ` when it divides. -/
theorem polyVal_divTheta {P : DensePoly (K (nc + n))} {j : ℕ} (h : X ^ j ∣ polyVal k P) :
    polyVal k (divTheta j P) * X ^ j = polyVal k P := by
  have hlow : ∀ i < j, P.coeff i = 0 := fun i hi => by
    have := (X_pow_dvd_iff.mp h) i hi
    rwa [coeff_polyVal, map_eq_zero_iff _ (K.val_injective k)] at this
  conv_rhs => rw [← divTheta_mul_monomial hlow]
  rw [polyVal_mul, polyVal_monomial_one]

/-- `Q / θᵏ` has at most a pole of order `poleOrder Q k`. -/
theorem X_pow_dvd_of_poleOrder (Q : DensePoly (K (nc + n))) (j : ℕ) :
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

/-- The Laurent part and the proper fraction of `G`: `G = Q / θᵏ + F`, with `F` a proper
fraction with a normal denominator. -/
theorem laurentPart_spec (m : Monomial (K (nc + n))) (G : K (nc + (n + 1))) :
    K.val k G = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (laurentPart m G).1) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (laurentPart m G).2.1 +
      K.val k (n := n + 1) (laurentPart m G).2.2 ∧
    ∃ num den : DensePoly (K (nc + n)), den ≠ 0 ∧ NormalFor m den ∧
      (toPolynomial num).degree < (toPolynomial den).degree ∧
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

theorem laurentPart_k_prim {w₀ : K (nc + n)} (G : K (nc + (n + 1))) :
    (laurentPart (.prim w₀) G).2.1 = 0 := by
  obtain ⟨c, hc, -⟩ := canonicalRep_isSome (.prim w₀) (K.split G).1 (split_snd_ne_zero G)
  unfold laurentPart
  rw [hc]
  exact canonicalRep_k_prim hc

/-- For a primitive `θ` the right sides have no special part. -/
theorem maxPole_prim {w₀ : K (nc + n)} :
    ∀ Gs : List (K (nc + (n + 1))), maxPole (Gs.map (laurentPart (.prim w₀))) = 0
  | [] => rfl
  | G :: Gs => by
    have ih := maxPole_prim (w₀ := w₀) Gs
    have h0 : poleOrder (laurentPart (.prim w₀) G).1 (laurentPart (.prim w₀) G).2.1 = 0 := by
      rw [laurentPart_k_prim]
      exact Nat.eq_zero_of_le_zero (poleOrder_le _ _)
    unfold maxPole at ih ⊢
    rw [List.map_cons, List.map_cons, List.foldr_cons, ih, h0]
    rfl

theorem polyVal_divTheta_zero (j : ℕ) : polyVal k (divTheta j (0 : DensePoly (K (nc + n))))
    = 0 := by
  ext i
  rw [coeff_polyVal, coeff_divTheta, DensePoly.coeff_zero, map_zero, coeff_zero]

/-- `b = bNum / θ^bExp` is `bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`. -/
theorem reduceLaurent_spec (bNum : DensePoly (K (nc + n))) (bExp : ℕ) :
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

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))
      (m : Monomial (K (nc + n)))

open Hex

theorem specialExp_ge (B : Level nc (nc + n)) (a bn : DensePoly (K (nc + n))) (kb e : ℕ) :
    e - kb ≤ specialExp B m a bn kb e := by
  cases m with
  | prim w₀ => exact le_rfl
  | hexp w₀ =>
    unfold specialExp
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem specialReduce_rows_eq (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n)))
    (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) :
    (specialReduce B m a bNum bExp Gs).rows =
      constRows (nc := nc) (nc + (n + 1)) ((Gs.map (laurentPart m)).map (·.2.2)) := by
  simp only [specialReduce]
  rfl

theorem specialReduce_s_eq (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n))) (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) :
    (specialReduce B m a bNum bExp Gs).s = specialExp B m a (reduceLaurent bNum bExp).1
      (reduceLaurent bNum bExp).2 (maxPole (Gs.map (laurentPart m))) := by
  simp only [specialReduce]

variable [AlphaFits pα nc]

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
theorem listDot_laurentPart (Gs : List (K (nc + (n + 1)))) (cs : List k) :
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

/-- `θ^{s + k_b}` times a Laurent part is the polynomial `Hⱼ`. -/
theorem val_H {Q : DensePoly (K (nc + n))} {j s kb : ℕ} (hs : poleOrder Q j ≤ s + kb) :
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

/-- For a primitive `θ` there is no special denominator. -/
theorem specialReduce_s_prim (B : Level nc (nc + n)) {w₀ : K (nc + n)}
    (a bNum : DensePoly (K (nc + n)))
    (bExp : ℕ) (Gs : List (K (nc + (n + 1)))) : (specialReduce B (.prim w₀) a bNum bExp Gs).s
        = 0 := by
  rw [specialReduce_s_eq, maxPole_prim]
  simp only [specialExp, Nat.zero_sub]

/-- Given the rows, the reduction is exact: for `r = θˢ z`, `a z′ + b z = Σⱼ cⱼ Gⱼ` holds exactly
when `A r′ + B r = Σⱼ cⱼ Hⱼ`. -/
theorem specialReduce_iff (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n))) (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) (z : Model k (n + 1)) (cs : List k)
        (hcs : cs.length = Gs.length)
    (hrows : ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows,
      listDot (row.map (algebraMap (K nc) k)) cs = 0) :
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
  have hvB : K.val k (n := n + 1) (K.evalGen (bk.1 - DensePoly.scale ((s : K (nc + n)) * m.logDer)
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
theorem specialReduce_rows (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n))) (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) {cs : List k} (hcs : cs.length = Gs.length)
    {P : (Model k n)[X]} {T : ℕ} (hT : T = 0 ∨ ∃ w₀, m = .hexp w₀)
    (hG : listDot (cs.map (algebraMap k (Model k (n + 1)))) (Gs.map (K.val k)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T =
      algebraMap (Model k n)[X] (Model k (n + 1)) P) :
    ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows,
      listDot (row.map (algebraMap (K nc) k)) cs = 0 := by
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
  set ps := Gs.map fun G : K (nc + n + 1) => (polyVal k (num G), polyVal k (den G)) with hps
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
  set E := (Gs.map fun x : K (nc + n + 1) => polyVal k (den x)).prod with hE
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

variable {nc n : ℕ} {k : Type} [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  {v : Fin n → K (nc + n)}

open Hex

/-- The integer from `logRelations` for the special denominator: if `α + N w` is a logarithmic
derivative in the model and at most one integer does this, `logDegree` at `−w` finds it. -/
theorem specialDegree_eq {B : Level nc (nc + n)} (hB : B.Spec k v) {α w : K (nc + n)}
    (hw : ∃ u, K.der v u = w)
    (huniq : ∀ μ₁ μ₂ : ℤ,
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₁ : Model k n) * K.val k w) →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (K.val k α + (μ₂ : Model k n) * K.val k w) →
      μ₁ = μ₂)
    {N : ℕ} (h : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k α + (N : Model k n) * K.val k w)) :
    logDegree B α (-w) = N := by
  have e : ∀ μ : ℤ, K.val k α + (μ : Model k n) * K.val k (-w) =
      K.val k α + ((-μ : ℤ) : Model k n) * K.val k w := fun μ => by
    rw [map_neg]
    push_cast
    ring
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
theorem specialReduce_hexp {B : Level nc (nc + n)} (hB : B.Spec k v)
    {w₀ : K (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hu : ∃ u, K.der v u = w₀) {a : DensePoly (K (nc + n))} (ha : a.coeff 0 ≠ 0)
    (bNum : DensePoly (K (nc + n))) (bExp : ℕ) (Gs : List (K (nc + (n + 1))))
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
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hθ0 : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have ht : (toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
      C (K.val k w₀) * X := by
    rw [Monomial.deriv, toPolynomial_monomial, Polynomial.map_monomial,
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
      have hdeg : logDegree B (-((reduceLaurent bNum bExp).1.coeff 0 / a.coeff 0)) (-w₀) = t := by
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
theorem solution_special_hexp {B : Level nc (nc + n)} (hB : B.Spec k v)
        {w₀ : K (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hu : ∃ u, K.der v u = w₀) (f : K (nc + (n + 1))) (gs : List (K (nc + (n + 1))))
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

end SpecialPart

/-! `solve` at a step is exact: in an admissible tower, when the level below meets its
specification, `solveStep` describes exactly the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model.

* A solution `y` gives `z = h q y`, a polynomial over a power of `θ` with `a z′ + b z = Σⱼ cⱼ Gⱼ`,
  and then `a z′ + b z` is a polynomial over a power of `θ` too, so the rows for the proper
  fractions hold. `r = θˢ z` is a polynomial with `A r′ + B r = Σⱼ cⱼ Hⱼ`, of degree at most `N`,
  so SPDE writes it `Σₗ dₗ rₗ` with the rows at `(c, d)`, and the coefficients above `N` vanish.
* Conversely the rows give a polynomial `r = Σₗ dₗ rₗ` of degree at most `N` with
  `A r′ + B r = Σⱼ cⱼ Hⱼ`, and each reduction is an equivalence. -/

section ParamRdePart

open HexPolyTheory (toPolynomial toPolynomial_monomial toPolynomial_mul)

open Polynomial

section Parts

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))
      (m : Monomial (K (nc + n)))

open Hex

theorem normalReduce_bExp_prim {w₀ : K (nc + n)}
    (f : K (nc + (n + 1)))
    (gs : List (K (nc + (n + 1)))) : (normalReduce (nc := nc) v (.prim w₀) f gs).bExp = 0 := rfl

theorem specialReduce_A_ne_zero (B : Level nc (nc + n)) {a : DensePoly (K (nc + n))}
    (ha : a ≠ 0)
    (bNum : DensePoly (K (nc + n))) (bExp : ℕ) (Gs : List (K (nc + (n + 1)))) :
    toPolynomial (specialReduce B m a bNum bExp Gs).A ≠ 0 := by
  simp only [specialReduce]
  rw [toPolynomial_mul, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
    one_mul]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (toPolynomial_ne_zero.mpr ha)

theorem specialReduce_Hs_length (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n)))
    (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) : (specialReduce B m a bNum bExp Gs).Hs.length
        = Gs.length := by
  simp [specialReduce]

theorem specialReduce_rows_length (B : Level nc (nc + n)) (a bNum : DensePoly (K (nc + n)))
    (bExp : ℕ)
    (Gs : List (K (nc + (n + 1)))) :
    ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows, row.length = Gs.length := by
  rw [specialReduce_rows_eq]
  intro row hrow
  rw [constRows_length (n + 1) _ row hrow]
  simp

variable [AlphaFits pα nc]

/-- `A r′ + B r` for `r ∈ F[θ]` is `modelLA` in the model. -/
theorem val_modelLA (A B : DensePoly (K (nc + n))) (ρ : (Model k n)[X]) :
    K.val k (n := n + 1) (K.evalGen A) * modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) ρ) +
      K.val k (n := n + 1) (K.evalGen B) * algebraMap (Model k n)[X] (Model k (n + 1)) ρ =
      algebraMap (Model k n)[X] (Model k (n + 1)) (modelLA k v m A B ρ) := by
  rw [modelLA, map_add, map_mul, map_mul, modelDer_tower_algebraMap, K.val_evalGen_polyVal,
    K.val_evalGen_polyVal]

/-- A combination with constant coefficients of polynomials in `θ`, in the model. -/
theorem listDot_algebraMap_polyVal (cs : List k) (Hs : List (DensePoly (K (nc + n)))) :
    listDot (cs.map (algebraMap k (Model k (n + 1)))) (Hs.map fun H => K.val k (n := n + 1)
        (K.evalGen H)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Hs.map (polyVal k))) := by
  rw [← listDot_map, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => (algebraMap_const k c).trans rfl
  · exact List.map_congr_left fun H _ => K.val_evalGen_polyVal k H

/-- The basis `rₗ / den` in the model. -/
theorem listDot_join (ds : List k) (rs : List (DensePoly (K (nc + n))))
    (den : DensePoly (K (nc + n))) :
    listDot (ds.map (algebraMap k (Model k (n + 1)))) ((rs.map (K.join · den)).map (K.val k)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
          (listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (rs.map (polyVal k))) /
        K.val k (n := n + 1) (K.evalGen den) := by
  rw [← listDot_algebraMap_polyVal, ← listDot_div', List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => by
    rw [Function.comp_apply, K.join, map_div₀]

/-- For `z = p / θᵀ`, `(a z′ + b z) θ^{2T + k}` is a polynomial, for `b = bₙ / θᵏ`. -/
theorem lhs_laurent (a bNum : DensePoly (K (nc + n))) (bExp : ℕ) (p : (Model k n)[X]) (T : ℕ) :
    ∃ P : (Model k n)[X],
      (K.val k (n := n + 1) (K.evalGen a) * modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
          (algebraMap (Model k n)[X] (Model k (n + 1)) p /
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T) +
        K.val k (n := n + 1) (K.join bNum (DensePoly.monomial bExp 1)) *
          (algebraMap (Model k n)[X] (Model k (n + 1)) p /
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (2 * T + bExp) =
      algebraMap (Model k n)[X] (Model k (n + 1)) P := by
  set δ := polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) with hδ
  refine ⟨polyVal k a * (δ p * X ^ T - p * δ (X ^ T)) * X ^ bExp + polyVal k bNum * p * X ^ T, ?_⟩
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  rw [← map_pow (algebraMap (Model k n)[X] (Model k (n + 1))) X T, der_div,
    modelDer_tower_algebraMap, modelDer_tower_algebraMap, K.val_evalGen_polyVal,
    val_join_monomial]
  simp only [map_add, map_mul, map_sub, map_pow]
  field_simp
  ring

theorem normalReduce_a_ne_zero (f : K (nc + (n + 1)))
    (gs : List (K (nc + (n + 1)))) : (normalReduce (nc := nc) v m f gs).a ≠ 0 := by
  simp only [normalReduce]
  refine toPolynomial_ne_zero.mp ?_
  rw [toPolynomial_mul]
  exact mul_ne_zero (toPolynomial_ne_zero.mpr (normalPart_ne_zero m (split_snd_ne_zero _)))
    (toPolynomial_ne_zero.mpr (normalDen_ne_zero m _ _))

end Parts


section Exact

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (v : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex

/-- The rows for the proper fractions hold at every solution. -/
theorem special_rows_of_solution (B : Level nc (nc + n))
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (f : K (nc + (n + 1))) (gs : List (K (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hcs : cs.length = gs.length)
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∀ row ∈ (specialReduce B m (normalReduce (nc := nc) v m f gs).a
        (normalReduce (nc := nc) v m f gs).bNum
      (normalReduce (nc := nc) v m f gs).bExp (normalReduce (nc := nc) v m f gs).Gs).rows,
      listDot (row.map (algebraMap (K nc) k)) cs = 0 := by
  have hz' := (normalReduce_iff k v m f gs y cs).mp hy
  have hcsG : cs.length = (normalReduce (nc := nc) v m f gs).Gs.length := by
    rw [normalReduce_Gs_length]
    exact hcs
  cases m with
  | prim w₀ =>
    obtain ⟨p, hp⟩ := normalReduce_prim k v hk f gs hy
    obtain ⟨P, hP⟩ := lhs_laurent k v (.prim w₀) (normalReduce (nc := nc) v (.prim w₀) f gs).a
      (normalReduce (nc := nc) v (.prim w₀) f gs).bNum (normalReduce (nc := nc) v (.prim w₀)
          f gs).bExp p 0
    rw [pow_zero, div_one, ← hp, hz'] at hP
    exact specialReduce_rows k (.prim w₀) B _ _ _ _ hcsG
      (Or.inl (by rw [normalReduce_bExp_prim])) hP
  | hexp w₀ =>
    obtain ⟨p, T, hp⟩ := normalReduce_hexp k v hk f gs hy
    obtain ⟨P, hP⟩ := lhs_laurent k v (.hexp w₀) (normalReduce (nc := nc) v (.hexp w₀) f gs).a
      (normalReduce (nc := nc) v (.hexp w₀) f gs).bNum (normalReduce (nc := nc) v (.hexp w₀)
          f gs).bExp p T
    rw [← hp, hz'] at hP
    exact specialReduce_rows k (.hexp w₀) B _ _ _ _ hcsG (Or.inr ⟨w₀, rfl⟩) hP

/-- Every solution is within the denominator `θˢ h q`: `θˢ h q y` is a polynomial. -/
theorem special_poly_of_solution {B : Level nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀)
    (f : K (nc + (n + 1))) (gs : List (K (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hcs : cs.length = gs.length)
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∃ ρ : (Model k n)[X], algebraMap (Model k n)[X] (Model k (n + 1)) X ^
        (specialReduce B m (normalReduce (nc := nc) v m f gs).a
            (normalReduce (nc := nc) v m f gs).bNum
          (normalReduce (nc := nc) v m f gs).bExp (normalReduce (nc := nc) v m f gs).Gs).s *
        (K.val k (n := n + 1) (K.evalGen
            ((normalReduce (nc := nc) v m f gs).h * (normalReduce (nc := nc) v m f gs).q)) * y) =
      algebraMap (Model k n)[X] (Model k (n + 1)) ρ := by
  cases m with
  | prim w₀ =>
    obtain ⟨p, hp⟩ := normalReduce_prim k v hk f gs hy
    exact ⟨p, by rw [specialReduce_s_prim, pow_zero, one_mul, hp]⟩
  | hexp w₀ => exact solution_special_hexp hB hk (hw w₀ rfl) f gs hcs hy

/-- `solve` at a step is exact: in an admissible tower, when the level below meets its
specification and `u` is a derivative for `θ = exp u`, `solveStep` describes exactly the
solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
theorem solveStep_exact {B : Level nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀) (f : K (nc + (n + 1)))
    (gs : List (K (nc + (n + 1)))) : (solveStep B v m f gs).Exact k (m.tower v) f gs := by
  intro y cs hcs
  simp only [solveStep]
  set nr := normalReduce (nc := nc) v m f gs with hnr
  set sr := specialReduce B m nr.a nr.bNum nr.bExp nr.Gs with hsr
  set N := degreeBound B m sr.A sr.B sr.Hs with hN
  set ps := polyRdeA B.solve v m sr.A sr.B sr.Hs N with hps
  set θ := algebraMap (Model k n)[X] (Model k (n + 1)) X with hθ
  have hθ0 : θ ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hcsG : cs.length = nr.Gs.length := by
    rw [hnr, normalReduce_Gs_length]
    exact hcs
  have hcsH : cs.length = sr.Hs.length := by
    rw [hsr, specialReduce_Hs_length]
    exact hcsG
  have hA0 : toPolynomial sr.A ≠ 0 :=
    specialReduce_A_ne_zero m B (normalReduce_a_ne_zero v m f gs) _ _ _
  have hex := polyRdeA_exact k v m hB.solve_exact hA0 sr.B sr.Hs N
  have hhq : K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) ≠ 0 :=
    val_evalGen_ne_zero k (toPolynomial_ne_zero.mp (by
      rw [toPolynomial_mul]
      exact mul_ne_zero (toPolynomial_ne_zero.mpr (normalDen_ne_zero m _ _))
        (toPolynomial_ne_zero.mpr (weakNormalizer_ne_zero v m f))))
  have hdenv : K.val k (n := n + 1) (K.evalGen (DensePoly.monomial sr.s 1 * (nr.h * nr.q))) =
      θ ^ sr.s * K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) := by
    rw [K.evalGen_mul, map_mul, K.val_evalGen_polyVal k (DensePoly.monomial _ _),
      polyVal_monomial_one, map_pow]
  have htop : ∀ (ds : List k) (row : List (K nc)),
      listDot ((List.replicate gs.length 0 ++ row).map (algebraMap (K nc) k)) (cs ++ ds) =
        listDot (row.map (algebraMap (K nc) k)) ds := by
    intro ds row
    rw [List.map_append, listDot_append (by simp [hcs]), List.map_replicate, map_zero,
      listDot_of_forall_zero (fun a ha => List.eq_of_mem_replicate ha), zero_add]
  have hrows₁_len : ∀ row ∈ sr.rows, (row.map (algebraMap (K nc) k)).length ≤ cs.length :=
    fun row hrow => by
      rw [List.length_map, specialReduce_rows_length m B _ _ _ _ row hrow, hcsG]
  constructor
  · intro hy
    have hz := (normalReduce_iff k v m f gs y cs).mp hy
    have hrows₁ := special_rows_of_solution k v m B hk f gs hcs hy
    obtain ⟨ρ, hρ⟩ := special_poly_of_solution k v m hB hk hw f gs hcs hy
    simp only [← hnr] at hz hrows₁ hρ
    simp only [← hsr, ← hθ] at hrows₁ hρ
    have hr := (specialReduce_iff k v m B nr.a nr.bNum nr.bExp nr.Gs
      (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) cs hcsG hrows₁).mp hz
    rw [hρ, val_modelLA, listDot_algebraMap_polyVal] at hr
    have hpoly := IsFractionRing.injective (Model k n)[X] (Model k (n + 1)) hr
    have hdeg : ρ.natDegree ≤ N := degreeBound_spec hB m hk hw hA0 sr.B sr.Hs hpoly
    obtain ⟨ds, hds, hρds, hrows₂⟩ := (hex ρ cs hcsH hdeg).mp hpoly
    refine ⟨ds, by rw [List.length_map]; exact hds, ?_, ?_⟩
    · rw [listDot_join, ← hρds, ← hρ, hdenv]
      field_simp
    · intro row hrow
      rcases List.mem_append.mp hrow with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rw [listDot_append_right (hrows₁_len row h1)]
          exact hrows₁ row h1
        · exact hrows₂ row h2
      · obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp h3
        rw [htop]
        refine (topRows_spec k ps.basis N ds hds).mp (fun j hj => ?_) row' hrow'
        rw [← hρds]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
  · rintro ⟨ds, hds, hyds, hrows⟩
    rw [List.length_map] at hds
    set ρ := listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (ps.basis.map (polyVal k))
      with hρ
    have hdeg : ρ.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      refine (topRows_spec k ps.basis N ds hds).mpr fun row hrow => ?_
      have := hrows _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))
      rwa [htop] at this
    have hpoly := (hex ρ cs hcsH hdeg).mpr ⟨ds, hds, rfl, fun row hrow =>
      hrows row (List.mem_append_left _ (List.mem_append_right _ hrow))⟩
    have hrows₁ : ∀ row ∈ sr.rows, listDot (row.map (algebraMap (K nc) k)) cs = 0 :=
      fun row hrow => by
        have := hrows row (List.mem_append_left _ (List.mem_append_left _ hrow))
        rwa [listDot_append_right (hrows₁_len row hrow)] at this
    have hρy : θ ^ sr.s * (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) =
        algebraMap (Model k n)[X] (Model k (n + 1)) ρ := by
      rw [hyds, listDot_join, ← hρ, hdenv]
      field_simp
    have hr : K.val k (n := n + 1) (K.evalGen sr.A) * modelDer
        (fun i => K.val k (n := n + 1) (m.tower v i))
          (θ ^ sr.s * (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y)) +
        K.val k (n := n + 1) (K.evalGen sr.B) * (θ ^ sr.s *
            (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y)) =
        listDot (cs.map (algebraMap k (Model k (n + 1))))
          (sr.Hs.map fun H => K.val k (n := n + 1) (K.evalGen H)) := by
      rw [hρy, val_modelLA, listDot_algebraMap_polyVal, hpoly]
    have hz := (specialReduce_iff k v m B nr.a nr.bNum nr.bExp nr.Gs
      (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) cs hcsG hrows₁).mpr hr
    exact (normalReduce_iff k v m f gs y cs).mpr hz

end Exact

end ParamRdePart

end SympyProofs.Calculus.RischExpLog
