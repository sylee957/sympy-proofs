module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.BigFloat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The bounds of the operations on `BigFloat`: each `…Down` is below the exact value. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

namespace BigFloat

/-- The real number `man · 2^exp`. -/
noncomputable def val (a : BigFloat) : ℝ := a.man * (2 : ℝ) ^ a.exp

variable {a b : BigFloat}

theorem val_ofInt (n : ℤ) : (ofInt n).val = n := by simp [val, ofInt]

theorem val_twoPow (k : ℤ) : (twoPow k).val = (2 : ℝ) ^ k := by simp [val, twoPow]

theorem val_neg (a : BigFloat) : a.neg.val = -a.val := by simp [val, neg]

theorem val_shift (a : BigFloat) (k : ℤ) : (a.shift k).val = a.val * (2 : ℝ) ^ k := by
  simp [val, shift, zpow_add₀, mul_assoc]

theorem two_zpow_pos (k : ℤ) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k

theorem val_eq_zero (h : a.man = 0) : a.val = 0 := by simp [val, h]

theorem val_pos_iff : 0 < a.val ↔ 0 < a.man := by
  rw [val, mul_pos_iff_of_pos_right (two_zpow_pos _)]
  exact Int.cast_pos

theorem val_nonneg_iff : 0 ≤ a.val ↔ 0 ≤ a.man := by
  rw [val, mul_nonneg_iff_of_pos_right (two_zpow_pos _)]
  exact Int.cast_nonneg_iff

theorem val_neg_iff : a.val < 0 ↔ a.man < 0 := by
  rw [← not_le, val_nonneg_iff, not_le]

theorem val_nonpos_iff : a.val ≤ 0 ↔ a.man ≤ 0 := by
  rw [← not_lt, val_pos_iff, not_lt]

theorem natAbs_lt (a : BigFloat) : a.man.natAbs < 2 ^ a.size := by
  unfold size
  split_ifs with h
  · simp [h]
  · exact Nat.lt_log2_self

/-- `|a| < 2^top`. -/
theorem abs_val_lt (a : BigFloat) : |a.val| < (2 : ℝ) ^ a.top := by
  have h : (|(a.man : ℝ)|) < (2 : ℝ) ^ a.size := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_lt a
  rw [val, top, add_comm a.exp, zpow_add₀ two_ne_zero, zpow_natCast, abs_mul,
    abs_of_pos (two_zpow_pos a.exp)]
  exact mul_lt_mul_of_pos_right h (two_zpow_pos _)

/-- `2^(top − 1) ≤ |a|` unless `a = 0`. -/
theorem le_abs_val (h : a.man ≠ 0) : (2 : ℝ) ^ (a.top - 1) ≤ |a.val| := by
  have h1 : (2 : ℝ) ^ a.man.natAbs.log2 ≤ |(a.man : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.log2_self_le (Int.natAbs_ne_zero.2 h)
  have e : a.top - 1 = a.man.natAbs.log2 + a.exp := by simp [top, size, h]; ring
  rw [e, zpow_add₀ two_ne_zero, zpow_natCast, val, abs_mul, abs_of_pos (two_zpow_pos a.exp)]
  exact mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le

theorem floorAt_le (E : ℤ) (a : BigFloat) : (floorAt E a : ℝ) * (2 : ℝ) ^ E ≤ a.val := by
  unfold floorAt
  dsimp only
  split_ifs with h1 h2 h3
  · have e : (2 : ℝ) ^ a.exp = 2 ^ (a.exp - E).toNat * (2 : ℝ) ^ E := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      omega
    rw [val, e]
    push_cast
    rw [mul_assoc]
  · have h := (abs_lt.1 (abs_val_lt a)).1
    have h' : (2 : ℝ) ^ a.top ≤ (2 : ℝ) ^ E :=
      zpow_le_zpow_right₀ one_le_two (by unfold top; omega)
    push_cast
    linarith
  · have := val_nonneg_iff.2 (not_lt.1 h3)
    simpa using this
  · have e : (2 : ℝ) ^ E = 2 ^ (E - a.exp).toNat * (2 : ℝ) ^ a.exp := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      omega
    rw [val, e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
    rw [Int.shiftRight_eq_div_pow]
    exact_mod_cast Int.ediv_mul_le a.man (by positivity)

theorem roundDown_le (p : ℕ) (a : BigFloat) : (roundDown p a).val ≤ a.val := by
  unfold roundDown
  dsimp only
  split_ifs
  · exact le_rfl
  · exact floorAt_le _ a

theorem addDown_le (p : ℕ) (a b : BigFloat) : (addDown p a b).val ≤ a.val + b.val := by
  unfold addDown
  dsimp only
  split_ifs with h1 h2
  · rw [val_eq_zero h1, zero_add]
  · rw [val_eq_zero h2, add_zero]
  · set E := max (max a.top b.top - p) (min a.exp b.exp)
    have := add_le_add (floorAt_le E a) (floorAt_le E b)
    rw [val]
    push_cast
    linarith

theorem mulDown_le (p : ℕ) (a b : BigFloat) : (mulDown p a b).val ≤ a.val * b.val := by
  refine (roundDown_le p _).trans (le_of_eq ?_)
  simp only [val]
  rw [zpow_add₀ two_ne_zero]
  push_cast
  ring

theorem divNatDown_le (p : ℕ) (a : BigFloat) {d : ℕ} (hd : 0 < d) :
    (divNatDown p a d).val ≤ a.val / d := by
  refine (roundDown_le p _).trans ?_
  set s := p + d.log2 + 1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ((a.man * 2 ^ s / (d : ℤ) : ℤ) : ℝ) * d ≤ a.man * 2 ^ s := by
    exact_mod_cast Int.ediv_mul_le (a.man * 2 ^ s) (by omega : (d : ℤ) ≠ 0)
  rw [le_div_iff₀ hd']
  simp only [val]
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem invDown_le (p : ℕ) (c : ℤ) (h : 0 < a.man) : (invDown p c a).val ≤ c * a.val⁻¹ := by
  refine (roundDown_le p _).trans ?_
  set s := p + a.size
  have h1 : ((c * 2 ^ s / a.man : ℤ) : ℝ) * a.man ≤ c * 2 ^ s := by
    exact_mod_cast Int.ediv_mul_le (c * 2 ^ s) h.ne'
  rw [← div_eq_mul_inv, le_div_iff₀ (val_pos_iff.2 h)]
  simp only [val]
  rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
  have h2 := two_zpow_pos a.exp
  calc _ = ((c * 2 ^ s / a.man : ℤ) : ℝ) * a.man / 2 ^ s := by field_simp
    _ ≤ c := (div_le_iff₀ (by positivity)).2 h1

/-- `a < (⌊a⌋ + 1)`. -/
theorem lt_floorAt (a : BigFloat) : a.val < (a.floorAt 0 : ℝ) + 1 := by
  unfold floorAt
  dsimp only
  split_ifs with h1 h2 h3
  · have e : (2 : ℝ) ^ a.exp = 2 ^ (a.exp - 0).toNat := by
      rw [← zpow_natCast]
      congr 1
      omega
    rw [val, e]
    push_cast
    linarith
  · have := val_neg_iff.2 h3
    push_cast
    linarith
  · have h := (abs_lt.1 (abs_val_lt a)).2
    have h' : (2 : ℝ) ^ a.top ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ one_le_two (by unfold top; omega)
    rw [zpow_zero] at h'
    push_cast
    linarith
  · have e : (2 : ℝ) ^ a.exp = (2 ^ (0 - a.exp).toNat)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    rw [val, e, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), Int.shiftRight_eq_div_pow]
    exact_mod_cast Int.lt_ediv_add_one_mul_self a.man (by positivity)

theorem subDown_le (a b : BigFloat) : (a.subDown b).val ≤ a.val - b.val := by
  have h := addDown_le (max a.size b.size + 2) a b.neg
  rw [val_neg] at h
  exact h.trans_eq (sub_eq_add_neg _ _).symm

/-- The test `le` implies `a ≤ b`. -/
theorem le_of_le (h : le a b = true) : a.val ≤ b.val := by
  have h1 := val_nonneg_iff.2 (of_decide_eq_true h)
  linarith [subDown_le b a]

end BigFloat

end SympyProofs.Calculus.RischExpLogDecide
