import SympyProofs.PIDStability.Cast

/-!
# The closed loop

The characteristic polynomial of the loop, and its values on the imaginary axis after it is
multiplied by a polynomial `c` that makes `N c` even.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial RouthHurwitz

/-- The characteristic polynomial of the unity-feedback loop with plant `N/D` and controller
`kp + ki/s + kd s`. -/
noncomputable def closedLoop (N D : ℝ[X]) (kp ki kd : ℝ) : ℝ[X] :=
  X * D + (C ki + C kp * X + C kd * X ^ 2) * N

/-- A plant with a zero at the origin cancels the integrator, so no gains are good. -/
theorem not_stable_of_eval_zero {N D : ZPoly} {kp ki kd : ℝ} (h : N.coeff 0 = 0) :
    ¬HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  intro hs
  have h0 : (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).eval 0 = 0 := by
    simp [closedLoop, ← coeff_zero_eq_eval_zero, h]
  have := hs 0 (by
    rw [eval_map, show (0 : ℂ) = Complex.ofRealHom 0 by simp, eval₂_at_apply, h0])
  simp at this

/-! ### On the imaginary axis -/

section
variable {N D M : ZPoly} {kp : ℚ}

/-- The imaginary part, cleared of the denominator of `kp`. -/
abbrev imagPart (T M : ZPoly) (kp : ℚ) : ZPoly :=
  DensePoly.scale (kp.den : ℤ) (axisIm T) + DensePoly.scale kp.num (axisRe M)

private theorem kp_cast (kp : ℚ) : (kp.den : ℝ) * (kp : ℝ) = kp.num := by
  have h : (kp.den : ℝ) ≠ 0 := by exact_mod_cast kp.den_ne_zero
  rw [Rat.cast_def]
  field_simp

private theorem cast_closedLoop (c : ZPoly) (ki kd : ℝ) :
    closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd * toPolyℝ c =
      toPolyℝ (DensePoly.shift 1 (D * c)) +
        (C ki + C (kp : ℝ) * X + C kd * X ^ 2) * toPolyℝ (N * c) := by
  rw [toPolyℝ_shift, toPolyℝ_mul, toPolyℝ_mul, closedLoop]
  ring

theorem closedLoop_onAxis (c : ZPoly) (hM : toPolyℝ (axisIm (N * c)) = 0) (ki kd : ℝ) :
    OnAxis (C (kp.den : ℝ) * (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd * toPolyℝ c))
      (C (kp.den : ℝ) * (toPolyℝ (axisRe (DensePoly.shift 1 (D * c))) +
        (C ki - C kd * X) * toPolyℝ (axisRe (N * c))))
      (toPolyℝ (imagPart (DensePoly.shift 1 (D * c)) (N * c) kp)) := by
  intro ω
  have hT := onAxis (DensePoly.shift 1 (D * c)) ω
  have hN := onAxis (N * c) ω
  rw [hM] at hN
  have hk : ((kp.den : ℝ) : ℂ) * ((kp : ℝ) : ℂ) = ((kp.num : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (kp_cast kp)
  rw [cast_closedLoop, toPolyℝ_add, toPolyℝ_scale, toPolyℝ_scale]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, hT, hN, eval_zero,
    Complex.ofRealHom_eq_coe]
  push_cast at hk ⊢
  have hI := Complex.I_sq
  linear_combination (Complex.I * ω * ((toPolyℝ (axisRe (N * c))).eval (ω ^ 2) : ℝ)) * hk +
    (kp.den * kd * ω ^ 2 * ((toPolyℝ (axisRe (N * c))).eval (ω ^ 2) : ℝ) : ℂ) * hI

private theorem coeff_odd {M : ZPoly} (hM : toPolyℝ (axisIm M) = 0) (k : ℕ) :
    (M.coeff (2 * k + 1) : ℝ) = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.coeff k) hM
  simp only [coeff_toPolyℝ, coeff_axisIm, coeff_zero] at h
  have hz : alternate k * M.coeff (2 * k + 1) = 0 := by exact_mod_cast h
  have ha : alternate k ≠ 0 := by unfold alternate; split_ifs <;> norm_num
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left ha

private theorem coeff_quadratic_mul (ki kp kd : ℝ) (p : ℝ[X]) (k : ℕ) :
    ((C ki + C kp * X + C kd * X ^ 2) * p).coeff (k + 2) =
      ki * p.coeff (k + 2) + kp * p.coeff (k + 1) + kd * p.coeff k := by
  rw [show (C ki + C kp * X + C kd * X ^ 2) * p = C ki * p + C kp * (p * X) + C kd * (p * X ^ 2) by
    ring, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow,
    show k + 2 = (k + 1) + 1 by ring, coeff_mul_X]

theorem closedLoop_coeff_even (c : ZPoly) (hM : toPolyℝ (axisIm (N * c)) = 0) (ki kd : ℝ)
    (h : ℕ) :
    (toPolyℝ (axisRe (DensePoly.shift 1 (D * c))) +
        (C ki - C kd * X) * toPolyℝ (axisRe (N * c))).coeff (h + 1) =
      alternate (h + 1) *
        (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd * toPolyℝ c).coeff (2 * (h + 1)) := by
  rw [cast_closedLoop, coeff_add, coeff_add, show 2 * (h + 1) = 2 * h + 2 by ring,
    coeff_quadratic_mul, sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
  simp only [coeff_toPolyℝ, coeff_axisRe, coeff_odd hM h]
  rw [show 2 * (h + 1) = 2 * h + 2 by ring]
  have ha : (alternate h : ℤ) = -alternate (h + 1) := by
    rw [alternate_eq, alternate_eq, pow_succ]; ring
  rw [ha]
  push_cast
  ring

theorem closedLoop_coeff_odd (c : ZPoly) (hM : toPolyℝ (axisIm (N * c)) = 0) (ki kd : ℝ)
    (h : ℕ) :
    (toPolyℝ (imagPart (DensePoly.shift 1 (D * c)) (N * c) kp)).coeff (h + 1) =
      alternate (h + 1) * (kp.den *
        (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd * toPolyℝ c).coeff (2 * (h + 1) + 1)) := by
  rw [cast_closedLoop, coeff_add, show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by ring,
    coeff_quadratic_mul, toPolyℝ_add, toPolyℝ_scale, toPolyℝ_scale, coeff_add, coeff_C_mul,
    coeff_C_mul]
  have h1 := coeff_odd hM (h + 1)
  rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 2 by ring] at h1
  simp only [coeff_toPolyℝ, coeff_axisRe, coeff_axisIm, coeff_odd hM h, h1]
  rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 2 by ring, show 2 * (h + 1) = 2 * h + 1 + 1 by ring,
    ← kp_cast]
  push_cast
  ring

theorem natDegree_closedLoop_le (ki kd : ℝ) :
    (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree ≤ order N D := by
  have hq : (C ki + C (kp : ℝ) * X + C kd * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X, natDegree_cast]
    omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_cast]
    omega

end

end PIDStability
