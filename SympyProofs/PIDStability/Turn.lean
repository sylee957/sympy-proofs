import SympyProofs.RouthHurwitz.Roots.Reflection

/-!
# The argument of a polynomial along the imaginary axis

For a finite multiset of complex numbers off the imaginary axis, `turn s ω` is a continuous argument
of `∏ (iω - z)`, up to the sign of a constant. It is a sum of arctangents, so its limit at infinity
is a quarter turn for each element in the left half-plane minus a quarter turn for each in the
right.
-/

namespace PIDStability
open Filter Topology

/-- A continuous argument of `∏ (iω - z)`, up to a half-turn. -/
noncomputable def turn (s : Multiset ℂ) (ω : ℝ) : ℝ :=
  (s.map fun z => Real.arctan ((ω - z.im) / -z.re)).sum

@[simp] theorem turn_zero (ω : ℝ) : turn 0 ω = 0 := by simp [turn]

@[simp] theorem turn_cons (z : ℂ) (s : Multiset ℂ) (ω : ℝ) :
    turn (z ::ₘ s) ω = Real.arctan ((ω - z.im) / -z.re) + turn s ω := by simp [turn]

theorem continuous_turn (s : Multiset ℂ) : Continuous (turn s) := by
  induction s using Multiset.induction_on with
  | empty => simpa [funext turn_zero] using continuous_const
  | cons z s ih =>
    rw [funext (turn_cons z s)]
    exact (Real.continuous_arctan.comp (by fun_prop)).add ih

theorem turn_conj (s : Multiset ℂ) (ω : ℝ) :
    turn (s.map (starRingEnd ℂ)) ω = -turn s (-ω) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, turn_cons, turn_cons, ih, neg_add, ← Real.arctan_neg]
    congr 2
    simp only [Complex.conj_im, Complex.conj_re]
    ring

/-- One factor in polar form. -/
theorem factor_polar (z : ℂ) (hz : z.re ≠ 0) (ω : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧
    Complex.I * ω - z = ((-z.re * ρ : ℝ) : ℂ) *
      Complex.exp ((Real.arctan ((ω - z.im) / -z.re) : ℝ) * Complex.I) := by
  set t := (ω - z.im) / -z.re with ht
  have hp : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨Real.sqrt (1 + t ^ 2), hp, ?_⟩
  have hm : -z.re * t = ω - z.im := by rw [ht]; field_simp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
    Real.sin_arctan]
  apply Complex.ext
  · simp
    field_simp
  · simp
    field_simp
    linarith

theorem prod_polar (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) (ω : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧
    (s.map fun z => Complex.I * ω - z).prod =
      (((s.map fun z => -z.re).prod * ρ : ℝ) : ℂ) * Complex.exp ((turn s ω : ℝ) * Complex.I) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons z s ih =>
    obtain ⟨ρ, hρ, h⟩ := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    obtain ⟨σ, hσ, h'⟩ := factor_polar z (hs z (Multiset.mem_cons_self z s)) ω
    refine ⟨σ * ρ, mul_pos hσ hρ, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, h, h', turn_cons, Multiset.map_cons,
      Multiset.prod_cons, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring

open Classical in
theorem sign_prod (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) : ∃ ρ : ℝ, 0 < ρ ∧
    (s.map fun z => -z.re).prod = (-1) ^ (s.filter fun z => 0 < z.re).card * ρ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons z s ih =>
    obtain ⟨ρ, hρ, h⟩ := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.map_cons, Multiset.prod_cons, h]
    by_cases hz : 0 < z.re
    · refine ⟨z.re * ρ, mul_pos hz hρ, ?_⟩
      rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.re) _ hz, Multiset.card_cons]
      ring
    · have hn : z.re < 0 := lt_of_le_of_ne (not_lt.mp hz) (hs z (Multiset.mem_cons_self z s))
      refine ⟨-z.re * ρ, mul_pos (neg_pos.mpr hn) hρ, ?_⟩
      rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.re) _ hz]
      ring

open Classical in
theorem tendsto_turn (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) :
    Tendsto (turn s) atTop
      (𝓝 (Real.pi / 2 * (s.card - 2 * (s.filter fun z => 0 < z.re).card : ℤ))) := by
  induction s using Multiset.induction_on with
  | empty => simp [funext turn_zero]
  | cons z s ih =>
    have h := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    rw [funext (turn_cons z s)]
    have hl : Tendsto (fun ω : ℝ => ω - z.im) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    by_cases hz : 0 < z.re
    · have h' : Tendsto (fun ω : ℝ => Real.arctan ((ω - z.im) / -z.re))
        atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (hl.atTop_div_const_of_neg (neg_neg_of_pos hz))
      convert h'.add h using 2
      rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.re) _ hz]
      push_cast [Multiset.card_cons]
      ring
    · have hn : z.re < 0 := lt_of_le_of_ne (not_lt.mp hz) (hs z (Multiset.mem_cons_self z s))
      have h' : Tendsto (fun ω : ℝ => Real.arctan ((ω - z.im) / -z.re)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (hl.atTop_div_const (neg_pos.mpr hn))
      convert h'.add h using 2
      rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.re) _ hz]
      push_cast [Multiset.card_cons]
      ring

/-- On an interval where its sine does not vanish, a continuous function stays in one half-turn. -/
theorem exists_halfTurn {θ : ℝ → ℝ} (hθ : Continuous θ) {s : Set ℝ} (hs : IsPreconnected s)
    {m : ℝ} (hm : m ∈ s) (h0 : ∀ x ∈ s, Real.sin (θ x) ≠ 0) :
    ∃ n : ℤ, ∀ x ∈ s, n * Real.pi < θ x ∧ θ x < (n + 1) * Real.pi := by
  have hp := Real.pi_pos
  have avoid (k : ℤ) (x : ℝ) (hx : x ∈ s) : θ x ≠ k * Real.pi := fun h =>
    h0 x hx (by rw [h, Real.sin_int_mul_pi])
  have himg : IsPreconnected (θ '' s) := hs.image _ hθ.continuousOn
  refine ⟨⌊θ m / Real.pi⌋, fun x hx => ?_⟩
  have h1 : (⌊θ m / Real.pi⌋ : ℝ) * Real.pi ≤ θ m := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h2 : θ m < (⌊θ m / Real.pi⌋ + 1 : ℝ) * Real.pi :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  constructor
  · by_contra h
    obtain ⟨y, hy, he⟩ := himg.ordConnected.out ⟨x, hx, rfl⟩ ⟨m, hm, rfl⟩ ⟨not_lt.mp h, h1⟩
    exact avoid _ y hy he
  · by_contra h
    obtain ⟨y, hy, he⟩ := himg.ordConnected.out ⟨m, hm, rfl⟩ ⟨x, hx, rfl⟩ ⟨h2.le, not_lt.mp h⟩
    exact avoid (⌊θ m / Real.pi⌋ + 1) y hy (by rw [he]; push_cast; ring)

/-- A quarter-turn position inside a closed half-turn is determined by its cosine. -/
theorem eq_of_mem_halfTurn {n : ℤ} {x : ℝ} (h1 : n * Real.pi ≤ x) (h2 : x ≤ (n + 1) * Real.pi)
    (hx : Real.sin x = 0 ∨ Real.cos x = 0) :
    x = n * Real.pi + Real.pi / 2 * (1 - (-1) ^ n * Real.cos x) := by
  have hp := Real.pi_pos
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow]; norm_num
  obtain ⟨y, rfl⟩ : ∃ y, x = y + n * Real.pi := ⟨x - n * Real.pi, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ Real.pi := by linarith
  rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi] at hx
  rw [Real.cos_add_int_mul_pi, ← mul_assoc, hsq, one_mul]
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rcases hx with hx | hx
  · rcases hy0.eq_or_lt with h | h
    · subst h; simp
    · rcases hy1.eq_or_lt with h' | h'
      · subst h'; simp; ring
      · exact absurd ((mul_eq_zero.mp hx).resolve_left hne) (Real.sin_pos_of_pos_of_lt_pi h h').ne'
  · have hc := (mul_eq_zero.mp hx).resolve_left hne
    have : y = Real.pi / 2 := Real.injOn_cos ⟨hy0, hy1⟩ ⟨by linarith, by linarith⟩
      (by rw [hc, Real.cos_pi_div_two])
    rw [hc, this]; ring

theorem sign_sin_halfTurn {n : ℤ} {x : ℝ} (h1 : n * Real.pi < x) (h2 : x < (n + 1) * Real.pi) :
    ((SignType.sign (Real.sin x) : ℤ) : ℝ) = (-1) ^ n := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + n * Real.pi := ⟨x - n * Real.pi, by ring⟩
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, one_mul, sign_pos hs]; simp
  · rw [h.neg_one_zpow, neg_one_mul, sign_neg (neg_neg_of_pos hs)]; simp

end PIDStability
