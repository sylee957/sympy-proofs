module

public import SympyProofs.Calculus.RischExpLogDecide.Interval.Program
import all SympyProofs.Calculus.RischExpLogDecide.Interval.Program
public import SympyProofs.Calculus.RischExpLogDecide.BigFloat.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Expr.Proof
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Each interval and box contains the values it encloses: `Expr.box_mem` says that the box of
an expression at a rational point contains its value there. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Finset

namespace Ival

/-- `x` is at least the endpoint, if there is one. -/
def Low (o : Option BigFloat) (x : ℝ) : Prop := ∀ l, o = some l → l.val ≤ x

/-- `x` is at most the endpoint, if there is one. -/
def High (o : Option BigFloat) (x : ℝ) : Prop := ∀ h, o = some h → x ≤ h.val

/-- `x` is in the interval. -/
def Mem (I : Ival) (x : ℝ) : Prop := Low I.lo x ∧ High I.hi x

variable {I J : Ival} {x y v : ℝ} {a b : Option BigFloat} {p : ℕ}

theorem low_none : Low none x := fun _ h => by cases h

theorem high_none : High none x := fun _ h => by cases h

theorem low_some {l : BigFloat} (h : l.val ≤ x) : Low (some l) x := fun _ e => by
  cases e; exact h

theorem high_some {l : BigFloat} (h : x ≤ l.val) : High (some l) x := fun _ e => by
  cases e; exact h

theorem Low.mono (h : Low a x) (hxy : x ≤ y) : Low a y := fun l e => (h l e).trans hxy

theorem High.mono (h : High a x) (hxy : y ≤ x) : High a y := fun l e => hxy.trans (h l e)

theorem High.neg (h : High a x) : Low (a.map .neg) (-x) := fun _ e => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [BigFloat.val_neg]
  exact neg_le_neg (h u hu)

theorem Low.neg (h : Low a x) : High (a.map .neg) (-x) := fun _ e => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [BigFloat.val_neg]
  exact neg_le_neg (h u hu)

theorem mem_point (q : BigFloat) : (point q).Mem q.val := ⟨low_some le_rfl, high_some le_rfl⟩

theorem mem_ofInt (n : ℤ) : (ofInt n).Mem n := by
  have h := mem_point (.ofInt n)
  rwa [BigFloat.val_ofInt] at h

theorem mem_ofInt_of_eq {n : ℤ} (h : x = n) : (ofInt n).Mem x := h ▸ mem_ofInt n

theorem mem_whole : whole.Mem x := ⟨low_none, high_none⟩

theorem mem_ball {k : ℤ} (h : |x| ≤ (2 : ℝ) ^ k) : (ball k).Mem x := by
  rw [abs_le] at h
  exact ⟨low_some (by rw [BigFloat.val_neg, BigFloat.val_twoPow]; exact h.1),
    high_some (by rw [BigFloat.val_twoPow]; exact h.2)⟩

theorem Mem.neg (hx : I.Mem x) : I.neg.Mem (-x) := ⟨hx.2.neg, hx.1.neg⟩

theorem mem_ofLow (h1 : Low a x) (h2 : Low b (-x)) : (ofLow a b).Mem x :=
  ⟨h1, by have := h2.neg; rwa [neg_neg] at this⟩

theorem pos_spec (h : I.pos = true) (hx : I.Mem x) : 0 < x := by
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
  exact (BigFloat.val_pos_iff.2 (of_decide_eq_true h)).trans_le (hx.1 l hl)

theorem negative_spec (h : I.negative = true) (hx : I.Mem x) : x < 0 := by
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
  exact (hx.2 l hl).trans_lt (BigFloat.val_neg_iff.2 (of_decide_eq_true h))

theorem nonneg_spec (h : I.nonneg = true) (hx : I.Mem x) : 0 ≤ x := by
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
  exact (BigFloat.val_nonneg_iff.2 (of_decide_eq_true h)).trans (hx.1 l hl)

theorem nonpos_spec (h : I.nonpos = true) (hx : I.Mem x) : x ≤ 0 := by
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
  exact (hx.2 l hl).trans (BigFloat.val_nonpos_iff.2 (of_decide_eq_true h))

theorem isZero_spec (h : I.isZero = true) (hx : I.Mem x) : x = 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact le_antisymm (nonpos_spec h2 hx) (nonneg_spec h1 hx)

/-- An interval that is not at least `0` has no positive lower endpoint. -/
theorem low_zero (h : ¬I.nonneg = true) : Low I.lo 0 := fun l hl => by
  by_contra hc
  refine h ((Option.any_eq_true _ _).2 ⟨l, hl, decide_eq_true ?_⟩)
  exact BigFloat.val_nonneg_iff.1 (not_le.1 hc).le

/-- An interval that is not at most `0` has no negative upper endpoint. -/
theorem high_zero (h : ¬I.nonpos = true) : High I.hi 0 := fun l hl => by
  by_contra hc
  refine h ((Option.any_eq_true _ _).2 ⟨l, hl, decide_eq_true ?_⟩)
  exact BigFloat.val_nonpos_iff.1 (not_le.1 hc).le

theorem low_add (h1 : Low a x) (h2 : Low b y) : Low (addLow p a b) (x + y) := fun l e => by
  obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (BigFloat.addDown_le p u w).trans (add_le_add (h1 u hu) (h2 w hw))

theorem Mem.add (hx : I.Mem x) (hy : J.Mem y) : (I.add p J).Mem (x + y) :=
  mem_ofLow (low_add hx.1 hy.1) (by rw [neg_add]; exact low_add hx.neg.1 hy.neg.1)

theorem Mem.sub (hx : I.Mem x) (hy : J.Mem y) : (I.sub p J).Mem (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem low_corner (hu : High a x) (hu0 : High a 0) (hl : Low b y) (hl0 : Low b 0)
    (h : 0 ≤ x ∨ y ≤ 0) : Low (corner p a b) (x * y) := fun c e => by
  match a, b, e with
  | some u, some l, e =>
    cases e
    have h1 := hu u rfl
    have h2 := hu0 u rfl
    have h3 := hl l rfl
    have h4 := hl0 l rfl
    refine (BigFloat.mulDown_le p u l).trans ?_
    rcases h with h | h <;> nlinarith
  | some u, none, e =>
    simp only [corner] at e
    split_ifs at e with h0
    cases e
    have h1 := hu _ rfl
    rw [BigFloat.val_eq_zero h0] at h1 ⊢
    rcases h with h | h
    · rw [le_antisymm h1 h, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos h1 h
  | none, some l, e =>
    simp only [corner] at e
    split_ifs at e with h0
    cases e
    have h1 := hl _ rfl
    rw [BigFloat.val_eq_zero h0] at h1 ⊢
    rcases h with h | h
    · exact mul_nonneg h h1
    · rw [le_antisymm h h1, mul_zero]
  | none, none, e => cases e

theorem low_mul (hx : I.Mem x) (hy : J.Mem y) : Low (mulLow p I J) (x * y) := by
  unfold mulLow
  split_ifs with h1 h2 h3 h4
  · obtain ⟨hI, hJ⟩ := (Bool.and_eq_true _ _).mp h1
    intro c e
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    have h3 : 0 ≤ u.val := nonneg_spec hI ⟨fun _ e => by rw [hu] at e; cases e; exact le_rfl,
      fun h e => (hx.1 u hu).trans (hx.2 h e)⟩
    exact (BigFloat.mulDown_le p u l).trans ((mul_le_mul_of_nonneg_left (hy.1 l hl) h3).trans
      (mul_le_mul_of_nonneg_right (hx.1 u hu) (nonneg_spec hJ hy)))
  · obtain ⟨hI, hJ⟩ := (Bool.and_eq_true _ _).mp h2
    intro c e
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    have h3 : u.val ≤ 0 := nonpos_spec hI ⟨fun h e => (hx.1 h e).trans (hx.2 u hu),
      fun _ e => by rw [hu] at e; cases e; exact le_rfl⟩
    exact (BigFloat.mulDown_le p u l).trans ((mul_le_mul_of_nonpos_left (hy.2 l hl) h3).trans
      (mul_le_mul_of_nonpos_right (hx.2 u hu) (nonpos_spec hJ hy)))
  · rw [Bool.and_eq_true, not_and] at h1 h2
    rcases (Bool.or_eq_true _ _).mp h3 with h | h
    · have h0 := nonneg_spec h hx
      exact low_corner hx.2 (hx.2.mono h0) hy.1 (low_zero (h1 h)) (.inl h0)
    · have h0 := nonpos_spec h hy
      exact low_corner hx.2 (high_zero fun h' => h2 h' h) hy.1 (hy.1.mono h0) (.inr h0)
  · rw [Bool.and_eq_true, not_and] at h1 h2
    rw [mul_comm]
    rcases (Bool.or_eq_true _ _).mp h4 with h | h
    · have h0 := nonneg_spec h hy
      exact low_corner hy.2 (hy.2.mono h0) hx.1 (low_zero fun h' => h1 h' h) (.inl h0)
    · have h0 := nonpos_spec h hx
      exact low_corner hy.2 (high_zero (h2 h)) hx.1 (hx.1.mono h0) (.inr h0)
  · rw [Bool.or_eq_true, not_or] at h3 h4
    have hx0 := high_zero h4.2
    have hx1 := low_zero h3.1
    have hy0 := high_zero h3.2
    have hy1 := low_zero h4.1
    rcases le_total 0 x with h | h
    · have := low_add (p := p) (low_corner (p := p) hx.2 hx0 hy.1 hy1 (.inl h))
        (low_corner (p := p) hy0 hy0 hx1 hx1 (.inl le_rfl))
      rwa [mul_zero, add_zero] at this
    · have := low_add (p := p) (low_corner (p := p) hx0 hx0 hy1 hy1 (.inl le_rfl))
        (low_corner (p := p) hy.2 hy0 hx.1 hx1 (.inr h))
      rwa [mul_zero, zero_add, mul_comm] at this

theorem Mem.mul (hx : I.Mem x) (hy : J.Mem y) : (I.mul p J).Mem (x * y) :=
  mem_ofLow (low_mul hx hy) (by rw [← mul_neg]; exact low_mul hx hy.neg)

theorem Mem.sq (hx : I.Mem x) : (I.sq p).Mem (x * x) := by
  unfold Ival.sq
  dsimp only
  split_ifs
  · exact hx.mul hx
  · exact ⟨low_some (by rw [BigFloat.val_ofInt, Int.cast_zero]; exact mul_self_nonneg x),
      (hx.mul hx).2⟩

theorem Mem.shift (hx : I.Mem x) (k : ℤ) : (I.shift k).Mem (x * (2 : ℝ) ^ k) := by
  have h2 := (BigFloat.two_zpow_pos k).le
  constructor <;> intro _ e <;> obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e <;>
    rw [BigFloat.val_shift]
  · exact mul_le_mul_of_nonneg_right (hx.1 u hu) h2
  · exact mul_le_mul_of_nonneg_right (hx.2 u hu) h2

theorem low_divNat (hx : Low a x) {d : ℕ} (hd : 0 < d) :
    Low (a.map (·.divNatDown p d)) (x / d) := fun _ e => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (BigFloat.divNatDown_le p u hd).trans (by gcongr; exact hx u hu)

theorem Mem.divNat (hx : I.Mem x) {d : ℕ} (hd : 0 < d) : (I.divNat p d).Mem (x / d) :=
  mem_ofLow (low_divNat hx.1 hd) (by rw [← neg_div]; exact low_divNat hx.neg.1 hd)

theorem mem_ofRat (q : ℚ) : (ofRat p q).Mem q := by
  have h := (mem_ofInt q.num).divNat (p := p) q.den_pos
  rwa [← Rat.cast_def] at h

theorem Mem.invPos (hx : I.Mem x) (h : I.pos = true) : (I.invPos p).Mem x⁻¹ := by
  have h0 := pos_spec h hx
  refine mem_ofLow (low_some ?_) fun _ e => ?_
  · cases hh : I.hi with
    | none => simpa [BigFloat.val_ofInt] using h0.le
    | some u =>
      have h1 := hx.2 u hh
      have := BigFloat.invDown_le p 1 (BigFloat.val_pos_iff.1 (h0.trans_le h1))
      rw [Int.cast_one, one_mul] at this
      exact this.trans (inv_anti₀ h0 h1)
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨l', hl', hp⟩ := (Option.any_eq_true _ _).1 h
    obtain rfl : l' = l := Option.some.inj (hl'.symm.trans hl)
    have hp := of_decide_eq_true hp
    have := BigFloat.invDown_le p (-1) hp
    have h2 := inv_anti₀ (BigFloat.val_pos_iff.2 hp) (hx.1 l' hl)
    push_cast at this
    linarith

theorem Mem.inv (hx : I.Mem x) : (I.inv p).Mem x⁻¹ := by
  unfold Ival.inv
  split_ifs with h1 h2
  · exact hx.invPos h1
  · have h : I.neg.pos = true := by
      obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h2
      refine (Option.any_eq_true _ _).2 ⟨l.neg, by simp [Ival.neg, hl], decide_eq_true ?_⟩
      have := of_decide_eq_true h
      simp only [BigFloat.neg]
      omega
    have := (hx.neg.invPos (p := p) h).neg
    rwa [inv_neg, neg_neg] at this
  · exact mem_whole

theorem Mem.div (hx : I.Mem x) (hy : J.Mem y) : (I.div p J).Mem (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

theorem mem_series {d : ℕ → ℕ} (hd : ∀ m, 0 < d m) (hy : I.Mem y) :
    ∀ n, (series p I d n).1.Mem (y ^ n) ∧ (series p I d n).2.Mem (∑ m ∈ range n, y ^ m / d m)
  | 0 => ⟨mem_ofInt_of_eq (by simp), mem_ofInt_of_eq (by simp)⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mem_series hd hy n
    rw [pow_succ, sum_range_succ]
    exact ⟨h1.mul hy, h2.add (h1.divNat (hd n))⟩

/-- A number of size at most `2 |t|` is `t u` with `|u| ≤ 2`. -/
theorem exists_eq_mul {t e : ℝ} (h : |e| ≤ 2 * |t|) : ∃ u, |u| ≤ 2 ∧ e = t * u := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, by simp, by simpa using h⟩
  · refine ⟨e / t, ?_, by field_simp⟩
    rwa [abs_div, div_le_iff₀ (abs_pos.2 ht)]

/-- The product of `x` with a series and its remainder. -/
theorem mem_mul_seriesSum {d : ℕ → ℕ} (hd : ∀ m, 0 < d m) (hx : J.Mem x) (hy : I.Mem y) (n : ℕ)
    (h : |v - x * ∑ m ∈ range n, y ^ m / d m| ≤ 2 * |x * y ^ n|) :
    (J.mul p (seriesSum p I d n)).Mem v := by
  obtain ⟨u, hu, e⟩ := exists_eq_mul h
  obtain ⟨h1, h2⟩ := mem_series (p := p) hd hy n
  have hb := mem_ball (k := 1) (by simpa using hu)
  have := hx.mul (p := p) (h2.add (p := p) (h1.mul (p := p) hb))
  have e : v = x * (∑ m ∈ range n, y ^ m / d m + y ^ n * u) := by linarith
  rw [e]
  exact this

theorem mem_log1m (hx : I.Mem x) (h : |x| ≤ 1 / 2) : (log1m p I).Mem (Real.log (1 - x)) := by
  have hb := Real.abs_log_sub_add_sum_range_le (by linarith : |x| < 1) (p + 2)
  have hsum : ∑ i ∈ range (p + 2), x ^ (i + 1) / (i + 1) =
      x * ∑ m ∈ range (p + 2), x ^ m / ((m + 1 : ℕ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hsum] at hb
  have := (mem_mul_seriesSum (p := p) (d := (· + 1)) (v := -Real.log (1 - x))
    (fun m => Nat.succ_pos m) hx hx (p + 2) ?_).neg
  · rwa [neg_neg] at this
  · rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, add_comm (Real.log _)]
    rw [add_comm] at hb
    rw [add_comm]
    refine hb.trans ?_
    rw [← pow_succ', abs_pow, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg x) (p + 2 + 1)]

theorem val_half : (BigFloat.twoPow (-1)).val = 1 / 2 := by
  rw [BigFloat.val_twoPow, zpow_neg_one, one_div]

theorem mem_ln2 (p : ℕ) : (ln2 p).Mem (Real.log 2) := by
  have h := mem_point (.twoPow (-1))
  rw [val_half] at h
  have h := (mem_log1m (p := p) h (by norm_num [abs_of_pos])).neg
  rwa [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at h

/-- The remainder of the series of `arctan`. -/
theorem abs_arctan_sub_sum_le {y : ℝ} (hy : |y| < 1) (n : ℕ) :
    |Real.arctan y - ∑ m ∈ range n, (-1) ^ m * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)| ≤
      |y| ^ (2 * n + 1) / (1 - y ^ 2) := by
  have hs := Real.hasSum_arctan (x := y) (by simpa using hy)
  have ht := (hasSum_nat_add_iff' n).2 hs
  have hy2 : y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one y).2 hy
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg y) hy2).mul_left (|y| ^ (2 * n + 1))
  have hle := ht.norm_le_of_bounded hg fun m => by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ ((2 * (m + n) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    calc |y| ^ (2 * (m + n) + 1) / ((2 * (m + n) + 1 : ℕ) : ℝ)
        ≤ |y| ^ (2 * (m + n) + 1) := div_le_self (by positivity) h1
      _ = |y| ^ (2 * n + 1) * (y ^ 2) ^ m := by rw [← sq_abs]; ring
  rwa [Real.norm_eq_abs, ← div_eq_mul_inv] at hle

theorem mem_arctanSmall (hy : I.Mem y) (h : |y| ≤ 1 / 2) :
    (arctanSmall p I).Mem (Real.arctan y) := by
  have hb := abs_arctan_sub_sum_le (by linarith : |y| < 1) (p / 2 + 2)
  refine mem_mul_seriesSum (d := (2 * · + 1)) (fun m => Nat.succ_pos _) hy hy.sq.neg _ ?_
  have hsum : y * ∑ m ∈ range (p / 2 + 2), (-(y * y)) ^ m / ((2 * m + 1 : ℕ) : ℝ) =
      ∑ m ∈ range (p / 2 + 2), (-1) ^ m * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [neg_pow, ← pow_two, ← pow_mul]
    ring
  rw [hsum]
  refine hb.trans ?_
  have hy2 : y ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have e : |y * (-(y * y)) ^ (p / 2 + 2)| = |y| ^ (2 * (p / 2 + 2) + 1) := by
    rw [abs_mul, abs_pow, abs_neg, ← pow_two, abs_pow, ← pow_mul, pow_succ']
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg y) (2 * (p / 2 + 2) + 1)]

theorem mem_pi (p : ℕ) : (pi p).Mem Real.pi := by
  have h5 := mem_arctanSmall (p := p) ((mem_ofInt 1).divNat (p := p) (d := 5) (by omega))
    (by norm_num [abs_of_pos])
  have h239 := mem_arctanSmall (p := p) ((mem_ofInt 1).divNat (p := p) (d := 239) (by omega))
    (by norm_num [abs_of_pos])
  have h := (h5.shift 4).sub (p := p) (h239.shift 2)
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have e : Real.pi = Real.arctan ((1 : ℤ) / (5 : ℕ)) * (2 : ℝ) ^ (4 : ℤ) -
      Real.arctan ((1 : ℤ) / (239 : ℕ)) * (2 : ℝ) ^ (2 : ℤ) := by
    push_cast
    rw [one_div, one_div]
    norm_num
    linarith
  rw [e]
  exact h

theorem abs_lt_of_top {q : BigFloat} {k : ℤ} (h : q.top ≤ k) : |q.val| < (2 : ℝ) ^ k :=
  (BigFloat.abs_val_lt q).trans_le (zpow_le_zpow_right₀ one_le_two h)

theorem le_of_top {q : BigFloat} {k : ℤ} (hq : 0 < q.man) (h : k ≤ q.top - 1) :
    (2 : ℝ) ^ k ≤ q.val := by
  have := (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) h).trans (BigFloat.le_abs_val hq.ne')
  rwa [abs_of_pos (BigFloat.val_pos_iff.2 hq)] at this

theorem mem_arctanPos (hpi : I.Mem Real.pi) {q : BigFloat} (hq : 0 < q.man) :
    (arctanPos I p q).Mem (Real.arctan q.val) := by
  have hq0 := BigFloat.val_pos_iff.2 hq
  unfold arctanPos
  split_ifs with h1 h2
  · refine mem_arctanSmall (mem_point q) ((abs_lt_of_top h1).le.trans ?_)
    norm_num
  · have hq2 := le_of_top (k := 1) hq (by omega)
    rw [zpow_one] at hq2
    have hs := mem_arctanSmall (p := p) ((mem_point q).inv (p := p)) (by
      rw [abs_of_pos (inv_pos.2 hq0), one_div]
      exact inv_anti₀ two_pos hq2)
    rw [Real.arctan_inv_of_pos hq0] at hs
    have h := (hpi.shift (-1)).sub (p := p) hs
    convert h using 1
    rw [zpow_neg_one]
    ring
  · have hq1 : (0 : ℝ) < q.val + 1 := by linarith
    have hlo := le_of_top (k := -1) hq (by omega)
    have hhi := abs_lt_of_top (q := q) (k := 1) (by omega)
    rw [abs_of_pos hq0, zpow_one] at hhi
    rw [zpow_neg_one] at hlo
    have hy : 1 * ((q.val - 1) / (q.val + 1)) < 1 := by
      rw [one_mul, div_lt_one hq1]; linarith
    have e := Real.arctan_add hy
    rw [Real.arctan_one] at e
    have e2 : (1 + (q.val - 1) / (q.val + 1)) / (1 - 1 * ((q.val - 1) / (q.val + 1))) =
        q.val := by
      field_simp; ring
    rw [e2] at e
    have h1' := mem_ofInt 1
    rw [Int.cast_one] at h1'
    have hs := mem_arctanSmall (p := p)
      (((mem_point q).sub (p := p) h1').div (p := p) ((mem_point q).add (p := p) h1')) (by
        rw [abs_div, abs_of_pos hq1, div_le_iff₀ hq1, abs_le]
        constructor <;> linarith)
    have h := (hpi.shift (-2)).add (p := p) hs
    rw [← e]
    convert h using 1
    norm_num
    ring

theorem mem_arctanAt (hpi : I.Mem Real.pi) (q : BigFloat) :
    (arctanAt I p q).Mem (Real.arctan q.val) := by
  unfold arctanAt
  split_ifs with h0 h1
  · exact mem_ofInt_of_eq (by simp [BigFloat.val_eq_zero h0])
  · have h := (mem_arctanPos (p := p) hpi (q := q.neg) (by simp only [BigFloat.neg]; omega)).neg
    rwa [BigFloat.val_neg, Real.arctan_neg, neg_neg] at h
  · exact mem_arctanPos hpi (by omega)

theorem Mem.arctan (hx : J.Mem x) (hpi : I.Mem Real.pi) : (arctan I p J).Mem (Real.arctan x) := by
  have hpi2 := hpi.shift (-1)
  rw [zpow_neg_one, ← div_eq_mul_inv] at hpi2
  unfold Ival.arctan
  constructor
  · cases h : J.lo with
    | none => exact hpi2.neg.1.mono (Real.neg_pi_div_two_lt_arctan x).le
    | some l => exact (mem_arctanAt hpi l).1.mono (Real.arctan_strictMono.monotone (hx.1 l h))
  · cases h : J.hi with
    | none => exact hpi2.2.mono (Real.arctan_lt_pi_div_two x).le
    | some u => exact (mem_arctanAt hpi u).2.mono (Real.arctan_strictMono.monotone (hx.2 u h))

theorem mem_logAt (hln2 : I.Mem (Real.log 2)) {q : BigFloat} (hq : 0 < q.man) :
    (logAt I p q).Mem (Real.log q.val) := by
  unfold logAt
  split_ifs with hp
  · have hs : q.size = q.size - 1 + 1 := by
      have : q.size ≠ 0 := by unfold BigFloat.size; split_ifs <;> omega
      omega
    have e : q.val = (2 : ℝ) ^ (q.top - 1) := by
      have ht : q.top - 1 = (q.size - 1 : ℕ) + q.exp := by unfold BigFloat.top; omega
      rw [ht, zpow_add₀ two_ne_zero, zpow_natCast, BigFloat.val, hp]
      push_cast
      rfl
    rw [e, Real.log_zpow, mul_comm]
    exact hln2.mul (mem_ofInt _)
  have hq0 := BigFloat.val_pos_iff.2 hq
  have h2 := BigFloat.two_zpow_pos q.top
  have hlo := le_of_top hq le_rfl
  have hhi := abs_lt_of_top (le_refl q.top)
  rw [abs_of_pos hq0] at hhi
  rw [zpow_sub_one₀ two_ne_zero] at hlo
  have e : (⟨2 ^ q.size - q.man, -q.size⟩ : BigFloat).val = 1 - q.val / (2 : ℝ) ^ q.top := by
    simp only [BigFloat.val, BigFloat.top]
    rw [zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast]
    have := BigFloat.two_zpow_pos q.exp
    push_cast
    field_simp
  have hx := mem_point ⟨2 ^ q.size - q.man, -q.size⟩
  rw [e] at hx
  have hq1 : q.val / (2 : ℝ) ^ q.top < 1 := (div_lt_one h2).2 hhi
  have hq2 : 1 / 2 ≤ q.val / (2 : ℝ) ^ q.top := (le_div_iff₀ h2).2 (by linarith)
  have hl := mem_log1m (p := p) hx (by rw [abs_le]; constructor <;> linarith)
  rw [sub_sub_cancel, Real.log_div hq0.ne' h2.ne', Real.log_zpow] at hl
  have h := (hln2.mul (p := p) (mem_ofInt q.top)).add (p := p) hl
  rwa [mul_comm, add_sub_cancel] at h

theorem Mem.log (hx : J.Mem x) (hln2 : I.Mem (Real.log 2)) :
    (Ival.log I p J).Mem (Real.log x) := by
  unfold Ival.log
  split_ifs with h
  · have h0 := pos_spec h hx
    constructor <;> intro l e <;> obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    · obtain ⟨l', hl', hp⟩ := (Option.any_eq_true _ _).1 h
      obtain rfl : l' = u := Option.some.inj (hl'.symm.trans hu)
      have hp := of_decide_eq_true hp
      exact ((mem_logAt hln2 hp).1 l e).trans
        (Real.log_le_log (BigFloat.val_pos_iff.2 hp) (hx.1 l' hu))
    · have h1 := hx.2 u hu
      exact (Real.log_le_log h0 h1).trans
        ((mem_logAt hln2 (BigFloat.val_pos_iff.1 (h0.trans_le h1))).2 l e)
  · exact mem_whole

end Ival

/-- The constants contain `π` and `log 2`. -/
def BoxConsts.Valid (c : BoxConsts) : Prop := c.pi.Mem Real.pi ∧ c.ln2.Mem (Real.log 2)

theorem BoxConsts.make_valid (p : ℕ) : (BoxConsts.make p).Valid := ⟨Ival.mem_pi p, Ival.mem_ln2 p⟩

namespace Box

/-- `z` is in the box. -/
def Mem (B : Box) (z : ℂ) : Prop := B.re.Mem z.re ∧ B.im.Mem z.im

variable {A B : Box} {z w : ℂ} {I : Ival} {r : ℝ} {p : ℕ}

theorem mem_ofReal (h : I.Mem r) : (ofReal I).Mem r :=
  ⟨by rwa [Complex.ofReal_re], Ival.mem_ofInt_of_eq (by simp)⟩

theorem mem_one : one.Mem 1 :=
  ⟨Ival.mem_ofInt_of_eq (by simp), Ival.mem_ofInt_of_eq (by simp)⟩

theorem mem_zero : (ofReal (.ofInt 0)).Mem 0 :=
  ⟨Ival.mem_ofInt_of_eq (by simp), Ival.mem_ofInt_of_eq (by simp)⟩

theorem mem_ball {k : ℤ} (h : ‖z‖ ≤ (2 : ℝ) ^ k) : (ball k).Mem z :=
  ⟨Ival.mem_ball ((Complex.abs_re_le_norm z).trans h),
    Ival.mem_ball ((Complex.abs_im_le_norm z).trans h)⟩

theorem Mem.add (hz : A.Mem z) (hw : B.Mem w) : (A.add p B).Mem (z + w) :=
  ⟨by rw [Complex.add_re]; exact hz.1.add hw.1, by rw [Complex.add_im]; exact hz.2.add hw.2⟩

theorem Mem.neg (hz : A.Mem z) : A.neg.Mem (-z) :=
  ⟨by rw [Complex.neg_re]; exact hz.1.neg, by rw [Complex.neg_im]; exact hz.2.neg⟩

theorem Mem.mul (hz : A.Mem z) (hw : B.Mem w) : (A.mul p B).Mem (z * w) :=
  ⟨by rw [Complex.mul_re]; exact (hz.1.mul hw.1).sub (hz.2.mul hw.2),
    by rw [Complex.mul_im]; exact (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

theorem Mem.scale (hr : I.Mem r) (hz : A.Mem z) : (scale p I A).Mem (r * z) :=
  ⟨by rw [Complex.re_ofReal_mul]; exact hr.mul hz.1,
    by rw [Complex.im_ofReal_mul]; exact hr.mul hz.2⟩

theorem Mem.sq (hz : A.Mem z) : (A.sq p).Mem (z * z) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]
    exact hz.1.sq.sub hz.2.sq
  · rw [Complex.mul_im, mul_comm z.im, ← two_mul, mul_comm (2 : ℝ), ← zpow_one (2 : ℝ)]
    exact (hz.1.mul hz.2).shift 1

theorem Mem.normSq (hz : A.Mem z) : (A.normSq p).Mem (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact hz.1.sq.add hz.2.sq

theorem Mem.inv (hz : A.Mem z) : (A.inv p).Mem z⁻¹ := by
  unfold Box.inv
  split_ifs with h
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [Ival.isZero_spec h hz.2])
    have := mem_ofReal (hz.1.inv (p := p))
    rwa [Complex.ofReal_inv, ← e] at this
  · have e : z⁻¹ = ((Complex.normSq z)⁻¹ : ℝ) * (starRingEnd ℂ) z := by
      rw [Complex.inv_def, mul_comm]
    rw [e]
    exact Mem.scale hz.normSq.inv ⟨by rw [Complex.conj_re]; exact hz.1,
      by rw [Complex.conj_im]; exact hz.2.neg⟩

theorem Mem.npow (hz : A.Mem z) (n : ℕ) : (A.npow p n).Mem (z ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold Box.npow
    split_ifs with h0 h1
    · rw [h0, pow_zero]
      exact mem_one
    · have := (ih (n / 2) (by omega)).sq (p := p)
      rwa [← pow_add, show n / 2 + n / 2 = n by omega] at this
    · have := ((ih (n / 2) (by omega)).sq (p := p)).mul (p := p) hz
      rwa [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega] at this

theorem Mem.zpow (hz : A.Mem z) (k : ℤ) : (A.zpow p k).Mem (z ^ k) := by
  unfold Box.zpow
  split_ifs with hk
  · have e : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hk).symm
    rw [e, zpow_natCast]
    exact hz.npow _
  · have e : k = -(k.natAbs : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact (hz.npow _).inv

theorem Mem.square (p : ℕ) : ∀ (j : ℕ) {A : Box} {u : ℂ}, A.Mem (Complex.exp u) →
    (square p j A).Mem (Complex.exp ((2 : ℂ) ^ j * u))
  | 0, _, _, h => by rw [pow_zero, one_mul]; exact h
  | j + 1, A, u, h => by
    have h2 := h.sq (p := p)
    rw [← Complex.exp_add, ← two_mul] at h2
    have := Mem.square p j h2
    rwa [← mul_assoc, ← pow_succ] at this

theorem mem_expSeries (hz : A.Mem z) :
    ∀ n, (expSeries p A n).1.Mem (z ^ n / n.factorial) ∧
      (expSeries p A n).2.Mem (∑ m ∈ range n, z ^ m / m.factorial)
  | 0 => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, range_zero, sum_empty]
    exact ⟨mem_one, mem_zero⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mem_expSeries hz n
    rw [sum_range_succ]
    refine ⟨?_, h2.add h1⟩
    have h := h1.mul (p := p) hz
    have e : z ^ (n + 1) / ((n + 1).factorial : ℂ) =
        z ^ n / n.factorial * z / ((n + 1 : ℕ) : ℝ) := by
      have : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [e]
    exact ⟨by rw [Complex.div_ofReal_re]; exact h.1.divNat n.succ_pos,
      by rw [Complex.div_ofReal_im]; exact h.2.divNat n.succ_pos⟩

/-- A number of norm at most `2ᵏ ‖t‖` is `t u` with `‖u‖ ≤ 2ᵏ`. -/
theorem exists_eq_mul {t e : ℂ} {k : ℤ} (h : ‖e‖ ≤ (2 : ℝ) ^ k * ‖t‖) :
    ∃ u, ‖u‖ ≤ (2 : ℝ) ^ k ∧ e = t * u := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, by simpa using (BigFloat.two_zpow_pos k).le, by simpa using h⟩
  · refine ⟨e / t, ?_, by field_simp⟩
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 ht)]

theorem mem_expSmall (hz : A.Mem z) (h : ‖z‖ ≤ 1) : (expSmall p A).Mem (Complex.exp z) := by
  set n := p / 5 + 10 with hn
  obtain ⟨h1, h2⟩ := mem_expSeries (p := p) hz n
  have hb : ‖Complex.exp z - ∑ m ∈ range n, z ^ m / m.factorial‖ ≤
      (2 : ℝ) ^ (1 : ℤ) * ‖z ^ n / n.factorial‖ := by
    refine (Complex.exp_bound h (by omega)).trans ?_
    rw [norm_div, norm_pow, Complex.norm_natCast, zpow_one]
    have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹ ≤ 2 / n.factorial := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hf]
      push_cast
      nlinarith
    calc _ ≤ ‖z‖ ^ n * (2 / n.factorial) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  obtain ⟨u, hu, e⟩ := exists_eq_mul hb
  have := h2.add (p := p) (h1.mul (p := p) (mem_ball hu))
  rwa [← e, add_sub_cancel] at this

end Box

namespace Ival

variable {I J : Ival} {x : ℝ} {p : ℕ}

/-- The power of `2` below `exp r`. -/
theorem twoPow_le_exp {l : BigFloat} {r : ℝ} (h : l.val ≤ r) :
    (2 : ℝ) ^ min ((l.shift 1).floorAt 0) 0 ≤ Real.exp r := by
  set k := min ((l.shift 1).floorAt 0) 0
  have hf := BigFloat.floorAt_le 0 (l.shift 1)
  rw [zpow_zero, mul_one, BigFloat.val_shift, zpow_one] at hf
  have h1 : (k : ℝ) ≤ (l.shift 1).floorAt 0 := by exact_mod_cast min_le_left _ _
  have h0 : (k : ℝ) ≤ 0 := by exact_mod_cast min_le_right ((l.shift 1).floorAt 0) 0
  rw [← Real.exp_log (BigFloat.two_zpow_pos k), Real.log_zpow]
  refine Real.exp_le_exp.2 ?_
  nlinarith [Real.one_sub_inv_le_log_of_pos two_pos]

theorem exp_le_twoPow {h : BigFloat} {r : ℝ} (hr : r ≤ h.val) :
    Real.exp r ≤ (2 : ℝ) ^ (-min ((h.neg.shift 1).floorAt 0) 0) := by
  have := twoPow_le_exp (l := h.neg) (r := -r) (by rw [BigFloat.val_neg]; linarith)
  rw [Real.exp_neg] at this
  rw [zpow_neg]
  exact (le_inv_comm₀ (BigFloat.two_zpow_pos _) (Real.exp_pos r)).1 this

theorem mem_expReduced (hx : I.Mem x) : (expReduced p I).Mem (Real.exp x) := by
  unfold expReduced
  dsimp only
  split
  · next l h hl hh =>
    have h1 := hx.1 l hl
    have h2 := hx.2 h hh
    split_ifs with ht
    · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp ht
      have h3 := BigFloat.le_of_le h3
      have h4 := BigFloat.le_of_le h4
      rw [BigFloat.val_ofInt] at h3 h4
      push_cast at h3 h4
      have := (Box.mem_expSmall (p := p) (Box.mem_ofReal hx) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith)).1
      rwa [Complex.exp_ofReal_re] at this
    · exact ⟨low_some (by rw [BigFloat.val_twoPow]; exact twoPow_le_exp h1),
        high_some (by rw [BigFloat.val_twoPow]; exact exp_le_twoPow h2)⟩
  · exact ⟨low_some (by simpa [BigFloat.val_ofInt] using (Real.exp_pos x).le), high_none⟩

theorem mem_expAt (hln2 : I.Mem (Real.log 2)) (a : BigFloat) :
    (expAt I p a).Mem (Real.exp a.val) := by
  unfold expAt
  split_ifs with h0 h1 h2
  · exact mem_ofInt_of_eq (by simp [BigFloat.val_eq_zero h0])
  · have h := le_of_top h2 (k := expMax) (by omega)
    refine ⟨low_some ?_, high_none⟩
    rw [BigFloat.val_twoPow]
    linarith [Real.add_one_le_exp a.val]
  · have ht : (expMax : ℤ) ≤ a.top - 1 := by omega
    have h := (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) ht).trans (BigFloat.le_abs_val h0)
    rw [abs_of_neg (BigFloat.val_neg_iff.2 (by omega))] at h
    refine ⟨low_some (by simpa [BigFloat.val_ofInt] using (Real.exp_pos a.val).le),
      high_some ?_⟩
    rw [BigFloat.val_twoPow, zpow_neg]
    refine (le_inv_comm₀ (BigFloat.two_zpow_pos _) (Real.exp_pos _)).1 ?_
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-a.val)]
  · dsimp only
    set k := ((((point a).div p I).lo).map (·.floorAt 0)).getD 0
    have h := (mem_expReduced (p := p)
      ((mem_point a).sub (p := p) (hln2.mul (p := p) (mem_ofInt k)))).shift k
    convert h using 1
    rw [← Real.exp_log (BigFloat.two_zpow_pos k), ← Real.exp_add, Real.log_zpow]
    congr 1
    ring

theorem Mem.exp (hx : J.Mem x) (hln2 : I.Mem (Real.log 2)) :
    (Ival.exp I p J).Mem (Real.exp x) := by
  unfold Ival.exp
  split
  · next l h hl hh =>
    have h1 := (mem_expAt (p := p) hln2 l).1.mono (Real.exp_le_exp.2 (hx.1 l hl))
    have h2 := (mem_expAt (p := p) hln2 h).2.mono (Real.exp_le_exp.2 (hx.2 h hh))
    dsimp only
    split_ifs with e
    · exact ⟨h1, e ▸ h2⟩
    · exact ⟨h1, h2⟩
  · constructor
    · cases h : J.lo with
      | none => exact low_some (by simpa [BigFloat.val_ofInt] using (Real.exp_pos x).le)
      | some l => exact (mem_expAt hln2 l).1.mono (Real.exp_le_exp.2 (hx.1 l h))
    · intro u e
      obtain ⟨h, hh, e⟩ := Option.bind_eq_some_iff.1 e
      exact (mem_expAt hln2 h).2.mono (Real.exp_le_exp.2 (hx.2 h hh)) u e

end Ival

namespace Box

variable {A B : Box} {z w : ℂ} {I : Ival} {y : ℝ} {c : BoxConsts} {p : ℕ}

theorem mem_cisAt (m : BigFloat) : (cisAt p m).Mem (Complex.exp (Complex.I * m.val)) := by
  unfold cisAt
  dsimp only
  set k := m.top.toNat
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hb : |m.val| ≤ (2 : ℝ) ^ k := by
    have := Ival.abs_lt_of_top (q := m) (k := k) (by omega)
    rw [zpow_natCast] at this
    exact this.le
  have hv : (⟨.ofInt 0, .point (m.shift (-k))⟩ : Box).Mem (Complex.I * (m.val / 2 ^ k : ℝ)) := by
    refine ⟨Ival.mem_ofInt_of_eq (by rw [Complex.I_mul_re, Complex.ofReal_im]; simp), ?_⟩
    have := Ival.mem_point (m.shift (-k))
    rw [BigFloat.val_shift, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at this
    rwa [Complex.I_mul_im, Complex.ofReal_re]
  have hs := mem_expSmall (p := p + k + 4) hv (by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos h2]
    exact (div_le_one h2).2 hb)
  have := Mem.square (p + k + 4) k hs
  convert this using 2
  push_cast
  field_simp

theorem mem_cis (hy : I.Mem y) : (cis p I).Mem (Complex.exp (Complex.I * y)) := by
  have h1 : (ball 0).Mem (Complex.exp (Complex.I * y)) :=
    mem_ball (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, zpow_zero])
  unfold cis
  split_ifs with h0
  · rw [Ival.isZero_spec h0 hy]
    simpa using mem_one
  · split
    · next m _ =>
      dsimp only
      split_ifs
      · have hD := hy.sub (p := p) (Ival.mem_point m)
        have hn := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y - m.val)
        obtain ⟨u, hu, e⟩ := exists_eq_mul (t := ((y - m.val : ℝ) : ℂ)) (k := 0)
          (e := Complex.exp (Complex.I * (y - m.val : ℝ)) - 1) (by
          rw [zpow_zero, one_mul, Complex.norm_real]; exact hn)
        have := (mem_cisAt (p := p) m).mul (p := p)
          (mem_one.add (p := p) (Mem.scale (p := p) hD (mem_ball hu)))
        rw [← e, add_sub_cancel, ← Complex.exp_add] at this
        convert this using 2
        push_cast
        ring
      · exact h1
    · exact h1

theorem Mem.exp (hc : c.Valid) (hz : A.Mem z) : (A.exp c p).Mem (Complex.exp z) := by
  have := Mem.scale (p := p) (hz.1.exp (p := p) hc.2) (mem_cis (p := p) hz.2)
  rw [Complex.ofReal_exp, ← Complex.exp_add, mul_comm, Complex.re_add_im] at this
  exact this

/-- The principal argument of a number with positive real part. -/
theorem arg_eq_arctan_of_re_pos (h : 0 < z.re) : Complex.arg z = Real.arctan (z.im / z.re) := by
  have habs := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [abs_lt] at habs
  rw [← Complex.tan_arg, Real.arctan_tan habs.1 habs.2]

/-- The principal argument of a number with positive imaginary part. -/
theorem arg_eq_of_im_pos (h : 0 < z.im) :
    Complex.arg z = Real.pi / 2 - Real.arctan (z.re / z.im) := by
  have h0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 h.le
  have h1 : Complex.arg z ≠ 0 := fun h' => by
    have := (Complex.arg_eq_zero_iff.1 h').2; linarith
  have h2 : Complex.arg z < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr h.ne')
  have h3 : -(Real.pi / 2) < Real.pi / 2 - Complex.arg z := by linarith
  have h4 : Real.pi / 2 - Complex.arg z < Real.pi / 2 := by
    have := lt_of_le_of_ne h0 (Ne.symm h1); linarith
  have e : Real.tan (Real.pi / 2 - Complex.arg z) = z.re / z.im := by
    rw [Real.tan_pi_div_two_sub, Complex.tan_arg, inv_div]
  rw [← e, Real.arctan_tan h3 h4]
  ring

/-- The principal argument of a number with negative imaginary part. -/
theorem arg_eq_of_im_neg (h : z.im < 0) :
    Complex.arg z = -(Real.pi / 2) - Real.arctan (z.re / z.im) := by
  have hc : 0 < ((starRingEnd ℂ) z).im := by simp; linarith
  have e := arg_eq_of_im_pos hc
  have hpi : Complex.arg z ≠ Real.pi := fun h' => by
    have := Complex.arg_lt_pi_iff.2 (Or.inr h.ne); linarith
  simp only [Complex.arg_conj, hpi, ite_false, Complex.conj_re, Complex.conj_im, div_neg,
    Real.arctan_neg] at e
  linarith

theorem Mem.arg (hc : c.Valid) (hz : A.Mem z) : (A.arg c p).Mem (Complex.arg z) := by
  have hpi2 := hc.1.shift (-1)
  rw [zpow_neg_one, ← div_eq_mul_inv] at hpi2
  unfold Box.arg
  split_ifs with h1 h2 h3 h4
  · rw [arg_eq_arctan_of_re_pos (Ival.pos_spec h1 hz.1)]
    exact (hz.2.div hz.1).arctan hc.1
  · rw [arg_eq_of_im_pos (Ival.pos_spec h2 hz.2)]
    exact hpi2.sub ((hz.1.div hz.2).arctan hc.1)
  · rw [arg_eq_of_im_neg (Ival.negative_spec h3 hz.2)]
    exact hpi2.neg.sub ((hz.1.div hz.2).arctan hc.1)
  · obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h4
    have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [Ival.isZero_spec h4 hz.2])
    rw [this, Complex.arg_ofReal_of_neg (Ival.negative_spec h5 hz.1)]
    exact hc.1
  · exact ⟨hc.1.neg.1.mono (Complex.neg_pi_lt_arg z).le, hc.1.2.mono (Complex.arg_le_pi z)⟩

theorem Mem.log (hc : c.Valid) (hz : A.Mem z) : (A.log c p).Mem (Complex.log z) := by
  refine ⟨?_, by rw [Complex.log_im]; exact hz.arg hc⟩
  rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg z),
    div_eq_mul_inv, ← zpow_neg_one]
  exact (hz.normSq.log hc.2).shift (-1)

/-- A box that passes `nonzero` contains only nonzero numbers. -/
theorem ne_zero_of_nonzero (hz : A.Mem z) (h : A.nonzero = true) : z ≠ 0 := by
  rintro rfl
  simp only [nonzero, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact (Ival.pos_spec h hz.1).ne' rfl
  · exact (Ival.negative_spec h hz.1).ne rfl
  · exact (Ival.pos_spec h hz.2).ne' rfl
  · exact (Ival.negative_spec h hz.2).ne rfl

/-- A box that passes `slit` contains only numbers of the slit plane. -/
theorem mem_slitPlane (hz : A.Mem z) (h : A.slit = true) : z ∈ Complex.slitPlane := by
  simp only [slit, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl (Ival.pos_spec h hz.1)
  · exact .inr (Ival.pos_spec h hz.2).ne'
  · exact .inr (Ival.negative_spec h hz.2).ne

end Box

namespace Expr

/-- The box of an expression at the rational point `t` contains its value there. -/
theorem boxWith_mem {c : BoxConsts} (hc : c.Valid) (t : ℚ) (p : ℕ) :
    ∀ e : Expr, (e.boxWith c t p).Mem (e.val t)
  | .x => Box.mem_ofReal (Ival.mem_ofRat t)
  | .rat q => by
    have := Box.mem_ofReal (Ival.mem_ofRat (p := p) q)
    rwa [Complex.ofReal_ratCast] at this
  | .I => ⟨Ival.mem_ofInt_of_eq (by simp [val]), Ival.mem_ofInt_of_eq (by simp [val])⟩
  | .pi => Box.mem_ofReal hc.1
  | .add a b => (boxWith_mem hc t p a).add (boxWith_mem hc t p b)
  | .mul a b => (boxWith_mem hc t p a).mul (boxWith_mem hc t p b)
  | .neg a => (boxWith_mem hc t p a).neg
  | .inv a => (boxWith_mem hc t p a).inv
  | .pow a k => (boxWith_mem hc t p a).zpow k
  | .exp a => (boxWith_mem hc t p a).exp hc
  | .log a => (boxWith_mem hc t p a).log hc

/-- The box of an expression at the rational point `t` contains its value there. -/
theorem box_mem (e : Expr) (t : ℚ) (p : ℕ) : (e.box t p).Mem (e.val t) := by
  unfold box
  exact boxWith_mem (BoxConsts.make_valid p) t p e

/-- A box of a constant expression, at any point, contains its value at every point. -/
theorem box_mem_of_hasX {e : Expr} (he : e.hasX = false) (t : ℚ) (p : ℕ) (s : ℝ) :
    (e.box t p).Mem (e.val s) :=
  val_eq_of_hasX e he t s ▸ box_mem e t p

/-- The refined box contains the value and passes the test. -/
theorem refine_mem {e : Expr} {t : ℚ} {good : Box → Bool} :
    ∀ {p fuel : ℕ} {B : Box}, e.refine t good p fuel = some B → B.Mem (e.val t) ∧ good B
  | _, 0, _, h => by simp [refine] at h
  | p, fuel + 1, B, h => by
    unfold refine at h
    dsimp only at h
    split_ifs at h with hg
    · cases h; exact ⟨box_mem e t p, hg⟩
    · exact refine_mem h

/-- **The branch integer.** If the value of `e` at `t` is an integer, `branch` reads it. -/
theorem branch_spec {e : Expr} {t : ℚ} {k : ℤ} (h : e.branch t = some k) (n : ℤ)
    (hn : e.val t = n) : n = k := by
  unfold branch at h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hmem, hgood⟩ := refine_mem hB
  rw [hn] at hmem
  obtain ⟨l', hl', hgood⟩ := (Option.any_eq_true _ _).1 hgood
  obtain rfl : l' = l := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨u, hu, hgood⟩ := (Option.any_eq_true _ _).1 hgood
  have h1 : l'.val ≤ n := by simpa using hmem.1.1 l' hl
  have h2 : (n : ℝ) ≤ u.val := by simpa using hmem.1.2 u hu
  have h3 := (abs_lt.1 (Ival.abs_lt_of_top (of_decide_eq_true hgood))).1
  have h4 := BigFloat.subDown_le l' u
  have h5 := BigFloat.lt_floorAt l'.neg
  have h6 := BigFloat.floorAt_le 0 l'.neg
  rw [BigFloat.val_neg] at h5 h6
  rw [zpow_zero] at h3 h6
  have h7 : (n : ℝ) < (-l'.neg.floorAt 0 + 1 : ℤ) := by push_cast; linarith
  have h8 : ((-l'.neg.floorAt 0 - 1 : ℤ) : ℝ) < n := by push_cast; linarith
  have h7 := Int.cast_lt.1 h7
  have h8 := Int.cast_lt.1 h8
  omega

end Expr

end SympyProofs.Calculus.RischExpLogDecide
