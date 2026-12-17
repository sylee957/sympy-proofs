module

public import SympyProofs.Calculus.RischExpLogFrontend.Atoms.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Expr.Proof

/-! The constants pass keeps values. Pairing `I` and `π` keeps the value at every point.
`simpConst` keeps it at every point once the integrand is regular at one, since it rewrites only
constants, whose regularity does not depend on the point; a factor `(exp b)ᵏ` leaves a logarithm
only for a real `b`, so that `log (exp b) = b`. With each atom at the value of its expression,
`withAtoms` keeps the values of the integrand and its regular points, and each generator it
records has the values of its argument as parsed. No independence of the atoms is used. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open Filter Topology
namespace Expr
variable (ρ : Values)

@[simp] theorem val_ofRat (q : ℚ) (t : ℝ) : (Expr.ofRat q).val ρ t = q := by
  have hq : (q : ℂ) = (q.num : ℂ) / q.den := by
    rw [Rat.cast_def]
  unfold Expr.ofRat
  by_cases hneg : q < 0
  · have hn : q.num < 0 := Rat.num_neg.mpr hneg
    have habs : ((q.num.natAbs : ℕ) : ℂ) = -(q.num : ℂ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hn, Int.cast_neg]
    by_cases hd : q.den = 1
    · simp [hneg, hd, val, habs, hq]
    · simp [hneg, hd, val, habs, hq, div_eq_mul_inv]
  · have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp hneg)
    have habs : ((q.num.natAbs : ℕ) : ℂ) = (q.num : ℂ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hn]
    by_cases hd : q.den = 1
    · simp [hneg, hd, val, habs, hq]
    · simp [hneg, hd, val, habs, hq, div_eq_mul_inv]

/-- `finishIPi e a b` is `e · Iᵃ · πᵇ`. -/
theorem val_finishIPi (e : Expr) (a b : ℤ) (t : ℝ) :
    (finishIPi e a b).val ρ t = e.val ρ t * Complex.I ^ a * (Real.pi : ℂ) ^ b := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsplit : Complex.I ^ (a - b) = Complex.I ^ ((a - b) % 4) := by
    obtain ⟨k, hk⟩ : ∃ k, a - b = (a - b) % 4 + 4 * k := ⟨(a - b) / 4, by omega⟩
    conv_lhs => rw [hk]
    rw [zpow_add₀ hI, zpow_mul, show Complex.I ^ (4 : ℤ) = 1 by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_pow_four], one_zpow,
      mul_one]
  have hgoal : e.val ρ t * Complex.I ^ a * (Real.pi : ℂ) ^ b
      = e.val ρ t * (Real.pi * Complex.I) ^ b * Complex.I ^ ((a - b) % 4) := by
    rw [← hsplit, mul_zpow]
    conv_lhs => rw [show a = (a - b) + b by ring, zpow_add₀ hI]
    ring
  unfold finishIPi
  generalize hB : (if b == 0 then e else Expr.mul e (.pow (.log (.neg (.num 1))) b)) = base
  have hbase : base.val ρ t = e.val ρ t * (Real.pi * Complex.I) ^ b := by
    subst hB
    split_ifs with hb
    · simp at hb; subst hb; simp
    · simp [val, Complex.log_neg_one]
  have hr : (a - b) % 4 = 0 ∨ (a - b) % 4 = 1 ∨ (a - b) % 4 = 2 ∨ (a - b) % 4 = 3 := by omega
  have h2 : Complex.I ^ (2 : ℤ) = -1 := by rw [zpow_two, Complex.I_mul_I]
  have h3 : Complex.I ^ (3 : ℤ) = -Complex.I := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, zpow_add₀ hI, h2, zpow_one]; ring
  rw [hgoal, ← hbase]
  rcases hr with hr | hr | hr | hr <;> simp only [hr]
  · simp
  · simp [val]
  · rw [h2]; simp [val]
  · rw [h3]; simp [val]

/-- `collectIPi` takes the powers of `I` and `π` out of a product. -/
theorem val_collectIPi : ∀ (e : Expr) {e' : Expr} {a b : ℤ}, collectIPi e = (e', a, b) →
    ∀ t, e.val ρ t = e'.val ρ t * Complex.I ^ a * (Real.pi : ℂ) ^ b
  | .I, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [val]
  | .pi, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [val]
  | .x, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | .num _, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | .atom _, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | .free _, _, _, _, h, t => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | .mul u v, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    rcases hy : collectIPi v with ⟨ey, iy, py⟩
    simp only [collectIPi, hx, hy, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val]
    rw [val_collectIPi u hx t, val_collectIPi v hy t, zpow_add₀ Complex.I_ne_zero,
      zpow_add₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    ring
  | .pow u k, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    simp only [collectIPi, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val]
    rw [val_collectIPi u hx t, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm ix k,
      mul_comm px k]
  | .inv u, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    simp only [collectIPi, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val]
    rw [val_collectIPi u hx t, mul_inv, mul_inv, ← zpow_neg, ← zpow_neg]
  | .neg u, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    simp only [collectIPi, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val]
    rw [val_collectIPi u hx t]
    ring
  | .add u v, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    rcases hy : collectIPi v with ⟨ey, iy, py⟩
    simp only [collectIPi, hx, hy, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val, val_finishIPi, zpow_zero, mul_one]
    rw [val_collectIPi u hx t, val_collectIPi v hy t]
  | .exp u, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    simp only [collectIPi, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val, val_finishIPi, zpow_zero, mul_one]
    rw [val_collectIPi u hx t]
  | .log u, _, _, _, h, t => by
    rcases hx : collectIPi u with ⟨ex, ix, px⟩
    simp only [collectIPi, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [val, val_finishIPi, zpow_zero, mul_one]
    rw [val_collectIPi u hx t]

/-- Pairing `I` and `π` keeps the value at every point. -/
theorem val_pairIPi (e : Expr) (t : ℝ) : (pairIPi e).val ρ t = e.val ρ t := by
  rcases h : collectIPi e with ⟨e', a, b⟩
  simp only [pairIPi, h]
  rw [val_finishIPi, val_collectIPi ρ e h t]

/-- `finishIPi` keeps regular points. -/
theorem regular_finishIPi (e : Expr) (a b : ℤ) {t : ℝ} (he : e.Regular ρ t) :
    (finishIPi e a b).Regular ρ t := by
  have hL : (Expr.log (.neg (.num 1))).Regular ρ t :=
    ⟨trivial, Or.inr (Filter.Eventually.of_forall fun _ => by simp [val])⟩
  have hbase : (if b == 0 then e else Expr.mul e (.pow (.log (.neg (.num 1))) b)).Regular ρ t := by
    split_ifs
    · exact he
    · exact ⟨he, hL, fun _ => by simp [val, Complex.log_neg_one, Real.pi_ne_zero]⟩
  unfold finishIPi
  generalize (if b == 0 then e else Expr.mul e (.pow (.log (.neg (.num 1))) b)) = base at hbase
  split
  · exact hbase
  · exact ⟨hbase, trivial⟩
  · exact hbase
  · exact ⟨hbase, trivial⟩


/-- `collectIPi` keeps regular points. -/
theorem regular_collectIPi : ∀ (e : Expr) {e' : Expr} {a b : ℤ}, collectIPi e = (e', a, b) →
    ∀ {t : ℝ}, e.Regular ρ t → e'.Regular ρ t
  | .I, _, _, _, h, _, _ => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; trivial
  | .pi, _, _, _, h, _, _ => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; trivial
  | .x, _, _, _, h, _, he => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact he
  | .num _, _, _, _, h, _, he => by simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact he
  | .atom _, _, _, _, h, _, he => by
    simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact he
  | .free _, _, _, _, h, _, he => by
    simp [collectIPi] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact he
  | .mul u v, _, _, _, h, _, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    rcases hv : collectIPi v with ⟨ev, iv, pv⟩
    simp only [collectIPi, hu, hv, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨regular_collectIPi u hu he.1, regular_collectIPi v hv he.2⟩
  | .pow u k, _, _, _, h, t, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    simp only [collectIPi, hu, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨regular_collectIPi u hu he.1, fun hk heu => he.2 hk ?_⟩
    rw [val_collectIPi ρ u hu t, heu]; simp
  | .inv u, _, _, _, h, t, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    simp only [collectIPi, hu, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨regular_collectIPi u hu he.1, fun heu => he.2 ?_⟩
    rw [val_collectIPi ρ u hu t, heu]; simp
  | .neg u, _, _, _, h, _, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    simp only [collectIPi, hu, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact regular_collectIPi u hu he
  | .add u v, _, _, _, h, _, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    rcases hv : collectIPi v with ⟨ev, iv, pv⟩
    simp only [collectIPi, hu, hv, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨regular_finishIPi ρ _ _ _ (regular_collectIPi u hu he.1),
      regular_finishIPi ρ _ _ _ (regular_collectIPi v hv he.2)⟩
  | .exp u, _, _, _, h, _, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    simp only [collectIPi, hu, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact regular_finishIPi ρ _ _ _ (regular_collectIPi u hu he)
  | .log u, _, _, _, h, _, he => by
    rcases hu : collectIPi u with ⟨eu, iu, pu⟩
    simp only [collectIPi, hu, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨regular_finishIPi ρ _ _ _ (regular_collectIPi u hu he.1), ?_⟩
    have hf : (finishIPi eu iu pu).val ρ = u.val ρ :=
      funext fun s => by rw [val_finishIPi, val_collectIPi ρ u hu s]
    rw [hf]; exact he.2

/-- Pairing `I` and `π` keeps regular points. -/
theorem regular_pairIPi (e : Expr) {t : ℝ} (he : e.Regular ρ t) : (pairIPi e).Regular ρ t := by
  rcases h : collectIPi e with ⟨e', a, b⟩
  simp only [pairIPi, h]
  exact regular_finishIPi ρ _ _ _ (regular_collectIPi ρ e h he)

/-- The principal logarithm along a constant `c` is regular exactly when `c ≠ 0`. -/
theorem logRegularAt_const {c : ℂ} {s : ℝ} : LogRegularAt (fun _ => c) s ↔ c ≠ 0 := by
  constructor
  · rintro (h | h)
    · exact Complex.slitPlane_ne_zero h
    · intro hc
      have := h.self_of_nhds
      simp [hc] at this
  · intro hc
    by_cases hs : c ∈ Complex.slitPlane
    · exact Or.inl hs
    · right
      refine Filter.Eventually.of_forall fun _ => ?_
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine ⟨hs.2, lt_of_le_of_ne hs.1 fun h0 => hc (Complex.ext h0 hs.2)⟩

/-- A constant is regular at every point once it is at one. -/
theorem regular_of_hasX : ∀ (e : Expr), e.hasX = false → ∀ {s t : ℝ}, e.Regular ρ s →
    e.Regular ρ t
  | .x, h, _, _, _ => by simp [hasX] at h
  | .num _, _, _, _, _ => trivial
  | .atom _, _, _, _, _ => trivial
  | .free _, _, _, _, _ => trivial
  | .I, _, _, _, _ => trivial
  | .pi, _, _, _, _ => trivial
  | .add a b, h, s, t, he => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨regular_of_hasX a h.1 he.1, regular_of_hasX b h.2 he.2⟩
  | .mul a b, h, s, t, he => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨regular_of_hasX a h.1 he.1, regular_of_hasX b h.2 he.2⟩
  | .neg a, h, _, _, he => regular_of_hasX a h he
  | .inv a, h, s, t, he => ⟨regular_of_hasX a h he.1, by rw [val_eq_of_hasX ρ a h t s]; exact he.2⟩
  | .pow a _, h, s, t, he =>
    ⟨regular_of_hasX a h he.1, by rw [val_eq_of_hasX ρ a h t s]; exact he.2⟩
  | .exp a, h, _, _, he => regular_of_hasX a h he
  | .log a, h, s, t, he => by
    have hf : a.val ρ = fun _ => a.val ρ s := funext fun u => val_eq_of_hasX ρ a h u s
    refine ⟨regular_of_hasX a h he.1, ?_⟩
    have h2 := he.2
    rw [hf] at h2 ⊢
    exact logRegularAt_const.mpr (logRegularAt_const.mp h2)

/-- The principal logarithm of a constant is regular exactly when the constant is nonzero. -/
theorem logRegularAt_of_hasX {a : Expr} (h : a.hasX = false) {t : ℝ} :
    LogRegularAt (a.val ρ) t ↔ a.val ρ t ≠ 0 := by
  have hf : a.val ρ = fun _ => a.val ρ t := funext fun u => val_eq_of_hasX ρ a h u t
  rw [hf]
  exact logRegularAt_const

/-- A complex number with imaginary part `0` is real. -/
theorem eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])

/-- `realPos`: a real value, and a positive one. -/
theorem realPos_spec : ∀ (e : Expr) (t : ℝ),
    (e.realPos.1 = true → (e.val ρ t).im = 0) ∧
    (e.realPos.2 = true → (e.val ρ t).im = 0 ∧ 0 < (e.val ρ t).re)
  | .x, t => by simp [realPos, val]
  | .num n, t => by
    refine ⟨fun _ => by simp [val], fun h => ?_⟩
    simp only [realPos, bne_iff_ne, ne_eq] at h
    simp [val]; omega
  | .pi, t => by simp [realPos, val, Real.pi_pos]
  | .atom _, t => by simp [realPos]
  | .free _, t => by simp [realPos]
  | .I, t => by simp [realPos]
  | .add a b, t => by
    obtain ⟨ha1, ha2⟩ := realPos_spec a t
    obtain ⟨hb1, hb2⟩ := realPos_spec b t
    simp only [realPos, Bool.and_eq_true, val, Complex.add_im, Complex.add_re]
    refine ⟨fun h => by rw [ha1 h.1, hb1 h.2]; simp, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := ha2 h.1
    obtain ⟨h3, h4⟩ := hb2 h.2
    exact ⟨by rw [h1, h3]; simp, by linarith⟩
  | .mul a b, t => by
    obtain ⟨ha1, ha2⟩ := realPos_spec a t
    obtain ⟨hb1, hb2⟩ := realPos_spec b t
    simp only [realPos, Bool.and_eq_true, val, Complex.mul_im, Complex.mul_re]
    refine ⟨fun h => by rw [ha1 h.1, hb1 h.2]; simp, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := ha2 h.1
    obtain ⟨h3, h4⟩ := hb2 h.2
    exact ⟨by rw [h1, h3]; simp, by rw [h1, h3]; simpa using mul_pos h2 h4⟩
  | .neg a, t => by
    obtain ⟨ha1, -⟩ := realPos_spec a t
    simp only [realPos, val, Complex.neg_im]
    exact ⟨fun h => by rw [ha1 h]; simp, fun h => by simp at h⟩
  | .inv a, t => by
    obtain ⟨ha1, ha2⟩ := realPos_spec a t
    simp only [realPos, val, Complex.inv_im, Complex.inv_re]
    refine ⟨fun h => by rw [ha1 h]; simp, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := ha2 h
    refine ⟨by rw [h1]; simp, div_pos h2 ?_⟩
    rw [Complex.normSq_apply, h1]; nlinarith
  | .pow a k, t => by
    obtain ⟨ha1, ha2⟩ := realPos_spec a t
    simp only [realPos, val]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [eq_ofReal_re (ha1 h), ← Complex.ofReal_zpow, Complex.ofReal_im]
    · obtain ⟨h1, h2⟩ := ha2 h
      rw [eq_ofReal_re h1, ← Complex.ofReal_zpow]
      simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact zpow_pos h2 k
  | .exp a, t => by
    obtain ⟨ha1, -⟩ := realPos_spec a t
    simp only [realPos, val]
    have key : (a.realPos.1 = true) → Complex.exp (a.val ρ t) = (Real.exp (a.val ρ t).re : ℂ) :=
      fun h => by rw [eq_ofReal_re (ha1 h), ← Complex.ofReal_exp]; simp
    exact ⟨fun h => by rw [key h, Complex.ofReal_im],
      fun h => by rw [key h, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, Real.exp_pos _⟩⟩
  | .log a, t => by
    obtain ⟨-, ha2⟩ := realPos_spec a t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [realPos] at h
      obtain ⟨h1, h2⟩ := ha2 h
      simp only [val]
      rw [eq_ofReal_re h1, ← Complex.ofReal_log h2.le]
      simp
    · cases a with
      | num n =>
        have hn : 1 < n := by simpa [realPos] using h
        have hc : ((n : ℂ)) = ((n : ℝ) : ℂ) := by norm_cast
        simp only [val, hc, ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_im,
          Complex.ofReal_re, true_and]
        exact Real.log_pos (by exact_mod_cast hn)
      | _ => simp [realPos] at h


theorem val_foldl_add : ∀ (l : List Expr) (acc : Expr) (t : ℝ),
    (l.foldl .add acc).val ρ t = acc.val ρ t + (l.map (·.val ρ t)).sum
  | [], acc, t => by simp
  | u :: l, acc, t => by
    rw [List.foldl_cons, val_foldl_add l (.add acc u) t]; simp [val]; ring

theorem val_sumOf (l : List Expr) (t : ℝ) : (sumOf l).val ρ t = (l.map (·.val ρ t)).sum := by
  cases l with
  | nil => simp [sumOf, val]
  | cons u l => simp [sumOf, val_foldl_add]

theorem val_foldl_mul : ∀ (l : List Expr) (acc : Expr) (t : ℝ),
    (l.foldl .mul acc).val ρ t = acc.val ρ t * (l.map (·.val ρ t)).prod
  | [], acc, t => by simp
  | u :: l, acc, t => by
    rw [List.foldl_cons, val_foldl_mul l (.mul acc u) t]; simp [val]; ring

theorem val_prodOf (l : List Expr) (t : ℝ) : (prodOf l).val ρ t = (l.map (·.val ρ t)).prod := by
  cases l with
  | nil => simp [prodOf, val]
  | cons u l => simp [prodOf, val_foldl_mul]

theorem regular_foldl_add : ∀ (l : List Expr) (acc : Expr) {t : ℝ}, acc.Regular ρ t →
    (∀ u ∈ l, u.Regular ρ t) → (l.foldl .add acc).Regular ρ t
  | [], _, _, h, _ => h
  | u :: l, acc, _, h, hl =>
    regular_foldl_add l (.add acc u) ⟨h, hl u (by simp)⟩ fun w hw => hl w (by simp [hw])

theorem regular_sumOf (l : List Expr) {t : ℝ} (h : ∀ u ∈ l, u.Regular ρ t) :
    (sumOf l).Regular ρ t := by
  cases l with
  | nil => trivial
  | cons u l => exact regular_foldl_add ρ l u (h u (by simp)) fun w hw => h w (by simp [hw])

theorem regular_foldl_mul : ∀ (l : List Expr) (acc : Expr) {t : ℝ}, acc.Regular ρ t →
    (∀ u ∈ l, u.Regular ρ t) → (l.foldl .mul acc).Regular ρ t
  | [], _, _, h, _ => h
  | u :: l, acc, _, h, hl =>
    regular_foldl_mul l (.mul acc u) ⟨h, hl u (by simp)⟩ fun w hw => hl w (by simp [hw])

theorem regular_prodOf (l : List Expr) {t : ℝ} (h : ∀ u ∈ l, u.Regular ρ t) :
    (prodOf l).Regular ρ t := by
  cases l with
  | nil => trivial
  | cons u l => exact regular_foldl_mul ρ l u (h u (by simp)) fun w hw => h w (by simp [hw])

theorem hasX_foldl_add : ∀ (l : List Expr) (acc : Expr), acc.hasX = false →
    (∀ u ∈ l, u.hasX = false) → (l.foldl .add acc).hasX = false
  | [], _, h, _ => h
  | u :: l, acc, h, hl =>
    hasX_foldl_add l (.add acc u) (by simp [hasX, h, hl u (by simp)])
      fun w hw => hl w (by simp [hw])

theorem hasX_sumOf (l : List Expr) (h : ∀ u ∈ l, u.hasX = false) : (sumOf l).hasX = false := by
  cases l with
  | nil => rfl
  | cons u l => exact hasX_foldl_add l u (h u (by simp)) fun w hw => h w (by simp [hw])

theorem hasX_foldl_mul : ∀ (l : List Expr) (acc : Expr), acc.hasX = false →
    (∀ u ∈ l, u.hasX = false) → (l.foldl .mul acc).hasX = false
  | [], _, h, _ => h
  | u :: l, acc, h, hl =>
    hasX_foldl_mul l (.mul acc u) (by simp [hasX, h, hl u (by simp)])
      fun w hw => hl w (by simp [hw])

theorem hasX_prodOf (l : List Expr) (h : ∀ u ∈ l, u.hasX = false) : (prodOf l).hasX = false := by
  cases l with
  | nil => rfl
  | cons u l => exact hasX_foldl_mul l u (h u (by simp)) fun w hw => h w (by simp [hw])

/-- The summands of `e` add up to `e`, or to `−e` for a negative sign. -/
theorem sum_summands (t : ℝ) (s : Bool) (e : Expr) :
    ((summands s e).map (·.val ρ t)).sum = if s then e.val ρ t else -e.val ρ t := by
  induction e generalizing s
  case add a b iha ihb =>
    simp only [summands, List.map_append, List.sum_append, iha, ihb]
    cases s
    · simp [val]; ring
    · simp [val]
  case neg a iha =>
    simp only [summands, iha]
    cases s <;> simp [val]
  all_goals cases s <;> simp [summands, val]

theorem regular_summands {t : ℝ} (s : Bool) (e : Expr) (he : e.Regular ρ t) :
    ∀ u ∈ summands s e, u.Regular ρ t := by
  induction e generalizing s
  case add a b iha ihb =>
    intro u hu
    simp only [summands, List.mem_append] at hu
    rcases hu with hu | hu
    exacts [iha s he.1 u hu, ihb s he.2 u hu]
  case neg a iha => exact iha (!s) he
  all_goals intro u hu; cases s <;> simp [summands] at hu <;> subst hu <;> exact he

theorem hasX_summands (s : Bool) (e : Expr) (he : e.hasX = false) :
    ∀ u ∈ summands s e, u.hasX = false := by
  induction e generalizing s
  case add a b iha ihb =>
    simp only [hasX, Bool.or_eq_false_iff] at he
    intro u hu
    simp only [summands, List.mem_append] at hu
    rcases hu with hu | hu
    exacts [iha s he.1 u hu, ihb s he.2 u hu]
  case neg a iha => exact iha (!s) he
  all_goals intro u hu; cases s <;> simp [summands] at hu <;> subst hu <;> simp_all [hasX]

/-- The factors of `e` multiply to `eᵏ`. -/
theorem prod_factors (t : ℝ) (k : ℤ) (e : Expr) :
    ((factors k e).map fun p => p.1.val ρ t ^ p.2).prod = e.val ρ t ^ k := by
  induction e generalizing k
  case mul a b iha ihb =>
    simp only [factors, List.map_append, List.prod_append, iha, ihb, val, mul_zpow]
  case inv a iha => simp only [factors, iha, val, inv_zpow']
  case pow a j iha => simp only [factors, iha, val]; rw [mul_comm k j, zpow_mul]
  all_goals simp [factors]

theorem regular_factors {t : ℝ} (k : ℤ) (e : Expr) (he : e.Regular ρ t) :
    ∀ p ∈ factors k e, p.1.Regular ρ t := by
  induction e generalizing k
  case mul a b iha ihb =>
    intro p hp
    simp only [factors, List.mem_append] at hp
    rcases hp with hp | hp
    exacts [iha k he.1 p hp, ihb k he.2 p hp]
  case inv a iha => exact iha (-k) he.1
  case pow a j iha => exact iha (k * j) he.1
  all_goals intro p hp; simp [factors] at hp; subst hp; exact he

theorem hasX_factors (k : ℤ) (e : Expr) (he : e.hasX = false) :
    ∀ p ∈ factors k e, p.1.hasX = false := by
  induction e generalizing k
  case mul a b iha ihb =>
    simp only [hasX, Bool.or_eq_false_iff] at he
    intro p hp
    simp only [factors, List.mem_append] at hp
    rcases hp with hp | hp
    exacts [iha k he.1 p hp, ihb k he.2 p hp]
  case inv a iha => exact iha (-k) he
  case pow a j iha => exact iha (k * j) he
  all_goals intro p hp; simp [factors] at hp; subst hp; exact he

/-- The rational value of an expression is its value. -/
theorem val_ratValue (t : ℝ) : ∀ (e : Expr) {q : ℚ}, e.ratValue = some q → e.val ρ t = q
  | .num n, q, h => by simp [ratValue] at h; subst h; simp [val]
  | .add a b, q, h => by
    simp only [ratValue] at h
    cases ha : a.ratValue <;> cases hb : b.ratValue <;> simp [ha, hb] at h
    subst h; simp [val, val_ratValue t a ha, val_ratValue t b hb]
  | .mul a b, q, h => by
    simp only [ratValue] at h
    cases ha : a.ratValue <;> cases hb : b.ratValue <;> simp [ha, hb] at h
    subst h; simp [val, val_ratValue t a ha, val_ratValue t b hb]
  | .neg a, q, h => by
    simp only [ratValue] at h
    cases ha : a.ratValue <;> simp [ha] at h
    subst h; simp [val, val_ratValue t a ha]
  | .inv a, q, h => by
    simp only [ratValue] at h
    cases ha : a.ratValue <;> simp [ha] at h
    obtain ⟨-, rfl⟩ := h
    simp [val, val_ratValue t a ha]
  | .pow a k, q, h => by
    simp only [ratValue] at h
    cases ha : a.ratValue with
    | none => simp [ha] at h
    | some v =>
      simp [ha] at h
      obtain ⟨-, rfl⟩ := h
      simp only [val, val_ratValue t a ha, ratPow]
      split_ifs with hk
      · push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg hk]
      · push_cast
        rw [← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]
  | .x, _, h | .atom _, _, h | .free _, _, h | .I, _, h | .pi, _, h | .exp _, _, h
  | .log _, _, h => by simp [ratValue] at h

/-- `logMultiple u = (q, b)` makes `u = q log b`, with `log b` regular where `u` is. -/
theorem logMultiple_spec : ∀ (u : Expr) {q : ℚ} {b : Expr}, logMultiple u = some (q, b) →
    (∀ t, u.val ρ t = q * Complex.log (b.val ρ t)) ∧
      ∀ {t}, u.Regular ρ t → (Expr.log b).Regular ρ t
  | .log b', q, b, h => by
    simp [logMultiple] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun t => by simp [val], fun he => he⟩
  | .neg u', q, b, h => by
    simp only [logMultiple] at h
    cases hu : logMultiple u' with
    | none => simp [hu] at h
    | some p =>
      obtain ⟨r, b'⟩ := p
      simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := logMultiple_spec u' hu
      exact ⟨fun t => by simp [val, h1 t], fun he => h2 he⟩
  | .mul v u', q, b, h => by
    simp only [logMultiple] at h
    cases hv : v.ratValue with
    | some q0 =>
      simp only [hv] at h
      cases hu : logMultiple u' with
      | none => simp [hu] at h
      | some p =>
        obtain ⟨r, b'⟩ := p
        simp [hu] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := logMultiple_spec u' hu
        exact ⟨fun t => by simp [val, val_ratValue ρ t v hv, h1 t]; ring, fun he => h2 he.2⟩
    | none =>
      cases hu' : u'.ratValue with
      | none => simp [hv, hu'] at h
      | some q0 =>
        simp only [hv, hu'] at h
        cases hw : logMultiple v with
        | none => simp [hw] at h
        | some p =>
          obtain ⟨r, b'⟩ := p
          simp [hw] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := logMultiple_spec v hw
          exact ⟨fun t => by simp [val, val_ratValue ρ t u' hu', h1 t]; ring, fun he => h2 he.1⟩
  | .x, _, _, h | .num _, _, _, h | .atom _, _, _, h | .free _, _, _, h | .I, _, _, h
  | .pi, _, _, h | .add _ _, _, _, h | .inv _, _, _, h | .pow _ _, _, _, h
  | .exp _, _, _, h => by simp [logMultiple] at h

theorem hasX_logMultiple : ∀ (u : Expr) {q : ℚ} {b : Expr}, logMultiple u = some (q, b) →
    u.hasX = false → b.hasX = false
  | .log b', q, b, h, hu => by simp [logMultiple] at h; obtain ⟨rfl, rfl⟩ := h; exact hu
  | .neg u', q, b, h, hu => by
    simp only [logMultiple] at h
    cases hh : logMultiple u' with
    | none => simp [hh] at h
    | some p =>
      obtain ⟨r, b'⟩ := p
      simp [hh] at h; obtain ⟨rfl, rfl⟩ := h
      exact hasX_logMultiple u' hh hu
  | .mul v u', q, b, h, hu => by
    simp only [hasX, Bool.or_eq_false_iff] at hu
    simp only [logMultiple] at h
    cases hv : v.ratValue with
    | some q0 =>
      simp only [hv] at h
      cases hh : logMultiple u' with
      | none => simp [hh] at h
      | some p =>
        obtain ⟨r, b'⟩ := p
        simp [hh] at h; obtain ⟨rfl, rfl⟩ := h
        exact hasX_logMultiple u' hh hu.2
    | none =>
      cases hu' : u'.ratValue with
      | none => simp [hv, hu'] at h
      | some q0 =>
        simp only [hv, hu'] at h
        cases hw : logMultiple v with
        | none => simp [hw] at h
        | some p =>
          obtain ⟨r, b'⟩ := p
          simp [hw] at h; obtain ⟨rfl, rfl⟩ := h
          exact hasX_logMultiple v hw hu.1
  | .x, _, _, h, _ | .num _, _, _, h, _ | .atom _, _, _, h, _ | .free _, _, _, h, _
  | .I, _, _, h, _ | .pi, _, _, h, _ | .add _ _, _, _, h, _ | .inv _, _, _, h, _
  | .pow _ _, _, _, h, _ | .exp _, _, _, h, _ => by simp [logMultiple] at h


theorem regular_ofRat (q : ℚ) {t : ℝ} : (Expr.ofRat q).Regular ρ t := by
  unfold Expr.ofRat
  have hd : ((q.den : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  split_ifs <;> simp [Regular, val, hd]

theorem hasX_ofRat (q : ℚ) : (Expr.ofRat q).hasX = false := by
  unfold Expr.ofRat; split_ifs <;> rfl

/-- A summand `k log b` taken out of an exponential is `bᵏ`, regular at every point. -/
theorem logPower_spec {u w : Expr} (h : logPower u = some w) (hu : u.hasX = false) {t : ℝ}
    (hr : u.Regular ρ t) :
    w.hasX = false ∧ (∀ s, w.Regular ρ s) ∧ ∀ s, w.val ρ s = Complex.exp (u.val ρ s) := by
  unfold logPower at h
  cases hm : logMultiple u with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨q, b⟩ := p
    simp only [hm] at h
    split_ifs at h with hq
    cases h
    obtain ⟨h1, h2⟩ := logMultiple_spec ρ u hm
    have hbx : b.hasX = false := hasX_logMultiple u hm hu
    have hb : ∀ s, (Expr.log b).Regular ρ s := fun s =>
      regular_of_hasX ρ (.log b) (by simpa [hasX] using hbx) (h2 hr)
    have hb0 : ∀ s, b.val ρ s ≠ 0 := fun s => (logRegularAt_of_hasX ρ hbx).mp (hb s).2
    have hqn : (q : ℂ) = (q.num : ℂ) := by
      have : (q.num : ℚ) = q := Rat.intCast_num_of_den_eq_one (by simpa using hq)
      rw [← this]; simp
    refine ⟨by simpa [hasX] using hbx, fun s => ⟨(hb s).1, fun _ => hb0 s⟩, fun s => ?_⟩
    simp only [val]
    rw [h1 s, hqn, Complex.exp_int_mul, Complex.exp_log (hb0 s)]

theorem hasX_expOfSum {a : Expr} (hx : a.hasX = false) : (expOfSum a).hasX = false := by
  have hxs := hasX_summands true a hx
  have hks : ∀ w ∈ (summands true a).filterMap logPower, w.hasX = false := by
    intro w hw
    obtain ⟨u, hu, huw⟩ := List.mem_filterMap.mp hw
    unfold logPower at huw
    cases hm : logMultiple u with
    | none => simp [hm] at huw
    | some p =>
      obtain ⟨q, b⟩ := p
      simp only [hm] at huw
      split_ifs at huw
      cases huw
      simpa [hasX] using hasX_logMultiple u hm (hxs u hu)
  unfold expOfSum
  simp only
  split_ifs
  · simpa [hasX] using hx
  · exact hasX_prodOf _ hks
  · refine hasX_prodOf _ fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact hks w hw
    · simp only [List.mem_singleton] at hw
      subst hw
      simpa [hasX] using hasX_sumOf _ fun u hu => hxs u (List.mem_filter.mp hu).1

theorem exp_sum_split (s : ℝ) (f : Expr → Option Expr) : ∀ (l : List Expr),
    (∀ u ∈ l, ∀ w, f u = some w → w.val ρ s = Complex.exp (u.val ρ s)) →
    Complex.exp ((l.map (·.val ρ s)).sum) =
      ((l.filterMap f).map (·.val ρ s)).prod *
        Complex.exp (((l.filter fun u => (f u).isNone).map (·.val ρ s)).sum)
  | [], _ => by simp
  | u :: l, hf => by
    have ih := exp_sum_split s f l fun v hv w hw => hf v (by simp [hv]) w hw
    cases hu : f u with
    | none => simp [hu, Complex.exp_add, ih]; ring
    | some w =>
      simp [hu, Complex.exp_add, ih, hf u (by simp) w hu]
      ring

/-- `expOfSum` keeps the value of `exp a` for a constant `a` that is regular at one point, and is
regular at every point. -/
theorem expOfSum_spec {a : Expr} (hx : a.hasX = false) {t : ℝ} (ha : a.Regular ρ t) :
    (∀ s, (expOfSum a).Regular ρ s) ∧ ∀ s, (expOfSum a).val ρ s = Complex.exp (a.val ρ s) := by
  have hxs := hasX_summands true a hx
  have hreg : ∀ u ∈ summands true a, ∀ s, u.Regular ρ s := fun u hu s =>
    regular_of_hasX ρ u (hxs u hu) (regular_summands ρ true a ha u hu)
  have hw : ∀ u ∈ summands true a, ∀ w, logPower u = some w →
      w.hasX = false ∧ (∀ s, w.Regular ρ s) ∧ ∀ s, w.val ρ s = Complex.exp (u.val ρ s) :=
    fun u hu w h => logPower_spec ρ h (hxs u hu) (hreg u hu t)
  have hks : ∀ w ∈ (summands true a).filterMap logPower, ∀ s, w.Regular ρ s := by
    intro w hwm
    obtain ⟨u, hu, huw⟩ := List.mem_filterMap.mp hwm
    exact (hw u hu w huw).2.1
  have hval : ∀ s, Complex.exp (a.val ρ s) =
      (((summands true a).filterMap logPower).map (·.val ρ s)).prod *
        Complex.exp ((((summands true a).filter fun u => (logPower u).isNone).map
          (·.val ρ s)).sum) := by
    intro s
    rw [← exp_sum_split ρ s logPower (summands true a) fun u hu w h => (hw u hu w h).2.2 s,
      sum_summands]
    simp
  unfold expOfSum
  simp only
  split_ifs with hk hr
  · exact ⟨fun s => regular_of_hasX ρ a hx ha, fun s => rfl⟩
  · refine ⟨fun s => regular_prodOf ρ _ fun w hw' => hks w hw' s, fun s => ?_⟩
    rw [val_prodOf, hval s, List.isEmpty_iff.mp hr]
    simp
  · refine ⟨fun s => regular_prodOf ρ _ fun w hw' => ?_, fun s => ?_⟩
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact hks w hw' s
      · simp only [List.mem_singleton] at hw'
        subst hw'
        exact regular_sumOf ρ _ fun u hu => hreg u (List.mem_filter.mp hu).1 s
    · rw [val_prodOf, hval s, List.map_append, List.prod_append]
      simp [val, val_sumOf]


/-- A factor `(exp b)ᵏ` taken out of a logarithm is `exp(k b)` with `k b` real. -/
theorem expFactor_spec {p : Expr × ℤ} {w : Expr} (h : expFactor p = some w)
    (hp : p.1.hasX = false) {t : ℝ} (hr : p.1.Regular ρ t) :
    w.hasX = false ∧ (∀ s, w.Regular ρ s) ∧
      ∀ s, (w.val ρ s).im = 0 ∧ p.1.val ρ s ^ p.2 = Complex.exp (w.val ρ s) := by
  obtain ⟨u, k⟩ := p
  cases u
  case exp b =>
    simp only [expFactor] at h
    split_ifs at h with hb
    cases h
    have hbx : b.hasX = false := by simpa [hasX] using hp
    refine ⟨by simp [hasX, hasX_ofRat, hbx], fun s => ⟨regular_ofRat ρ k,
      regular_of_hasX ρ b hbx hr⟩, fun s => ⟨?_, ?_⟩⟩
    · simp [val, Complex.mul_im, (realPos_spec ρ b s).1 hb]
    · simp only [val, val_ofRat, Rat.cast_intCast]
      rw [Complex.exp_int_mul]
  all_goals simp [expFactor] at h

theorem hasX_logOfProd {a : Expr} (hx : a.hasX = false) : (logOfProd a).hasX = false := by
  have hxs := hasX_factors 1 a hx
  have hks : ∀ w ∈ (factors 1 a).filterMap expFactor, w.hasX = false := by
    intro w hw
    obtain ⟨p, hp, hpw⟩ := List.mem_filterMap.mp hw
    obtain ⟨u, k⟩ := p
    cases u
    case exp b =>
      simp only [expFactor] at hpw
      split_ifs at hpw
      cases hpw
      simpa [hasX, hasX_ofRat] using hxs _ hp
    all_goals simp [expFactor] at hpw
  unfold logOfProd
  simp only
  split_ifs
  · simpa [hasX] using hx
  · exact hasX_sumOf _ hks
  · refine hasX_sumOf _ fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact hks w hw
    · simp only [List.mem_singleton] at hw
      subst hw
      refine hasX_prodOf _ fun u hu => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      obtain ⟨u, k⟩ := p
      have := hxs _ (List.mem_filter.mp hp).1
      simp only at this ⊢
      split_ifs
      · exact this
      · simpa [hasX] using this

theorem prod_split (s : ℝ) (g : Expr × ℤ → Option Expr) : ∀ (l : List (Expr × ℤ)),
    (∀ p ∈ l, ∀ w, g p = some w → p.1.val ρ s ^ p.2 = Complex.exp (w.val ρ s)) →
    (l.map fun p => p.1.val ρ s ^ p.2).prod =
      Complex.exp (((l.filterMap g).map (·.val ρ s)).sum) *
        ((l.filter fun p => (g p).isNone).map fun p => p.1.val ρ s ^ p.2).prod
  | [], _ => by simp
  | p :: l, hg => by
    have ih := prod_split s g l fun q hq w hw => hg q (by simp [hq]) w hw
    cases hp : g p with
    | none => simp [hp, ih]; ring
    | some w => simp [hp, ih, hg p (by simp) w hp, Complex.exp_add]; ring

theorem im_sum_eq_zero : ∀ (l : List ℂ), (∀ z ∈ l, z.im = 0) → l.sum.im = 0
  | [], _ => by simp
  | z :: l, h => by simp [h z (by simp), im_sum_eq_zero l fun w hw => h w (by simp [hw])]

/-- `logOfProd` keeps the value of `log a` for a constant `a` at which the logarithm is regular,
and is regular at every point. -/
theorem logOfProd_spec {a : Expr} (hx : a.hasX = false) {t : ℝ} (ha : (Expr.log a).Regular ρ t) :
    (∀ s, (logOfProd a).Regular ρ s) ∧ ∀ s, (logOfProd a).val ρ s = Complex.log (a.val ρ s) := by
  have hxs := hasX_factors 1 a hx
  have hreg : ∀ p ∈ factors 1 a, ∀ s, p.1.Regular ρ s := fun p hp s =>
    regular_of_hasX ρ p.1 (hxs p hp) (regular_factors ρ 1 a ha.1 p hp)
  have hla : ∀ s, (Expr.log a).Regular ρ s := fun s =>
    regular_of_hasX ρ (.log a) (by simpa [hasX] using hx) ha
  have ha0 : ∀ s, a.val ρ s ≠ 0 := fun s => (logRegularAt_of_hasX ρ hx).mp (hla s).2
  have hw : ∀ p ∈ factors 1 a, ∀ w, expFactor p = some w → w.hasX = false ∧
      (∀ s, w.Regular ρ s) ∧
        ∀ s, (w.val ρ s).im = 0 ∧ p.1.val ρ s ^ p.2 = Complex.exp (w.val ρ s) :=
    fun p hp w h => expFactor_spec ρ h (hxs p hp) (hreg p hp t)
  have hsplit : ∀ s, a.val ρ s =
      Complex.exp ((((factors 1 a).filterMap expFactor).map (·.val ρ s)).sum) *
        (((factors 1 a).filter fun p => (expFactor p).isNone).map
          fun p => p.1.val ρ s ^ p.2).prod := by
    intro s
    rw [← prod_split ρ s expFactor (factors 1 a) fun p hp w h => ((hw p hp w h).2.2 s).2,
      prod_factors, zpow_one]
  have hB : ∀ s, ((((factors 1 a).filterMap expFactor).map fun u : Expr => u.val ρ s).sum).im = 0 :=
    fun s => im_sum_eq_zero _ fun z hz => by
      obtain ⟨w, hwk, rfl⟩ := List.mem_map.mp hz
      obtain ⟨p, hp, hpw⟩ := List.mem_filterMap.mp hwk
      exact ((hw p hp w hpw).2.2 s).1
  have hR0 : ∀ s, (((factors 1 a).filter fun p => (expFactor p).isNone).map
      fun p => p.1.val ρ s ^ p.2).prod ≠ 0 := fun s h0 => ha0 s (by rw [hsplit s, h0, mul_zero])
  have hks : ∀ w ∈ (factors 1 a).filterMap expFactor, ∀ s, w.Regular ρ s := by
    intro w hwk
    obtain ⟨p, hp, hpw⟩ := List.mem_filterMap.mp hwk
    exact (hw p hp w hpw).2.1
  -- the factors left in the logarithm
  set rest := (factors 1 a).filter fun p => (expFactor p).isNone with hrest
  have hmem : ∀ p ∈ rest, p ∈ factors 1 a := fun p hp => (List.mem_filter.mp hp).1
  have hrest' : ∀ s, ((rest.map fun p : Expr × ℤ => match p with
      | (t, k) => if k == 1 then t else Expr.pow t k).map (·.val ρ s)).prod =
      (rest.map fun p => p.1.val ρ s ^ p.2).prod := by
    intro s
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    obtain ⟨u, k⟩ := p
    simp only [Function.comp]
    split_ifs with h1
    · simp at h1; subst h1; simp
    · rfl
  have hnz : ∀ s, ∀ p ∈ rest, p.2 < 0 → p.1.val ρ s ≠ 0 := by
    intro s p hp hk h0
    apply hR0 s
    rw [List.prod_eq_zero_iff]
    exact List.mem_map.mpr ⟨p, hp, by rw [h0, zero_zpow _ hk.ne]⟩
  have hlog : ∀ s, (Expr.log (prodOf (rest.map fun p : Expr × ℤ => match p with
      | (t, k) => if k == 1 then t else Expr.pow t k))).Regular ρ s := by
    intro s
    have hpx : (prodOf (rest.map fun p : Expr × ℤ => match p with
        | (t, k) => if k == 1 then t else Expr.pow t k)).hasX = false := by
      refine hasX_prodOf _ fun u hu => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      obtain ⟨u, k⟩ := p
      have := hxs _ (hmem _ hp)
      simp only at this ⊢
      split_ifs
      · exact this
      · simpa [hasX] using this
    refine ⟨regular_prodOf ρ _ fun u hu => ?_, (logRegularAt_of_hasX ρ hpx).mpr ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      obtain ⟨u, k⟩ := p
      simp only
      split_ifs
      · exact hreg _ (hmem _ hp) s
      · exact ⟨hreg _ (hmem _ hp) s, fun hk => hnz s _ hp hk⟩
    · rw [val_prodOf, hrest' s]; exact hR0 s
  unfold logOfProd
  simp only
  rw [← hrest]
  split_ifs with hk hr
  · exact ⟨hla, fun s => rfl⟩
  · refine ⟨fun s => regular_sumOf ρ _ fun w hw' => hks w hw' s, fun s => ?_⟩
    rw [val_sumOf, hsplit s, List.isEmpty_iff.mp hr]
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [Complex.log_exp (by rw [hB s]; linarith [Real.pi_pos]) (by rw [hB s]; exact Real.pi_pos.le)]
  · refine ⟨fun s => regular_sumOf ρ _ fun w hw' => ?_, fun s => ?_⟩
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact hks w hw' s
      · simp only [List.mem_singleton] at hw'
        subst hw'
        exact hlog s
    · rw [val_sumOf, List.map_append, List.sum_append, hsplit s]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val,
        val_prodOf, hrest' s]
      have hBs := hB s
      generalize (((factors 1 a).filterMap expFactor).map fun u : Expr => u.val ρ s).sum = B
        at hBs ⊢
      rw [eq_ofReal_re hBs, ← Complex.ofReal_exp,
        Complex.log_ofReal_mul (Real.exp_pos _) (hR0 s), Real.log_exp]


/-- `simpConst` keeps whether an expression has `x`. -/
theorem hasX_simpConst : ∀ (e : Expr), (simpConst e).hasX = e.hasX
  | .add a b => by simp [simpConst, hasX, hasX_simpConst a, hasX_simpConst b]
  | .mul a b => by simp [simpConst, hasX, hasX_simpConst a, hasX_simpConst b]
  | .neg a => by simp [simpConst, hasX, hasX_simpConst a]
  | .inv a => by simp [simpConst, hasX, hasX_simpConst a]
  | .pow a _ => by simp [simpConst, hasX, hasX_simpConst a]
  | .exp a => by
    simp only [simpConst]
    split_ifs with h
    · simp [hasX, hasX_simpConst a]
    · rw [hasX_expOfSum (by simpa using h)]
      simp only [hasX]
      rw [← hasX_simpConst a]
      simpa using h
  | .log a => by
    simp only [simpConst]
    split_ifs with h
    · simp [hasX, hasX_simpConst a]
    · rw [hasX_logOfProd (by simpa using h)]
      simp only [hasX]
      rw [← hasX_simpConst a]
      simpa using h
  | .x | .num _ | .atom _ | .free _ | .I | .pi => rfl

/-- **`simpConst` keeps values**: at a regular point it gives a regular expression, with the
same value at every point. -/
theorem simpConst_spec : ∀ (e : Expr) {t : ℝ}, e.Regular ρ t →
    (simpConst e).Regular ρ t ∧ ∀ s, (simpConst e).val ρ s = e.val ρ s
  | .add a b, _, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he.1
    obtain ⟨h3, h4⟩ := simpConst_spec b he.2
    exact ⟨⟨h1, h3⟩, fun s => by simp [simpConst, val, h2 s, h4 s]⟩
  | .mul a b, _, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he.1
    obtain ⟨h3, h4⟩ := simpConst_spec b he.2
    exact ⟨⟨h1, h3⟩, fun s => by simp [simpConst, val, h2 s, h4 s]⟩
  | .neg a, _, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he
    exact ⟨h1, fun s => by simp [simpConst, val, h2 s]⟩
  | .inv a, t, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he.1
    exact ⟨⟨h1, by rw [h2 t]; exact he.2⟩, fun s => by simp [simpConst, val, h2 s]⟩
  | .pow a k, t, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he.1
    exact ⟨⟨h1, fun hk => by rw [h2 t]; exact he.2 hk⟩, fun s => by simp [simpConst, val, h2 s]⟩
  | .exp a, t, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he
    simp only [simpConst]
    split_ifs with hx
    · exact ⟨h1, fun s => by simp [val, h2 s]⟩
    · obtain ⟨h3, h4⟩ := expOfSum_spec ρ (by simpa using hx) h1
      exact ⟨h3 t, fun s => by rw [h4 s, h2 s]; rfl⟩
  | .log a, t, he => by
    obtain ⟨h1, h2⟩ := simpConst_spec a he.1
    have hf : (simpConst a).val ρ = a.val ρ := funext h2
    simp only [simpConst]
    split_ifs with hx
    · exact ⟨⟨h1, by rw [hf]; exact he.2⟩, fun s => by simp [val, h2 s]⟩
    · obtain ⟨h3, h4⟩ := logOfProd_spec ρ (by simpa using hx) ⟨h1, by rw [hf]; exact he.2⟩
      exact ⟨h3 t, fun s => by rw [h4 s, h2 s]; rfl⟩
  | .x, _, he | .num _, _, he | .atom _, _, he | .free _, _, he | .I, _, he | .pi, _, he =>
    ⟨he, fun _ => rfl⟩

end Expr

/-- A successful run of `x >>= f` is a run of `x` and then of `f`. -/
theorem run_bind_ok {α β : Type} {x : ConstM α} {f : α → ConstM β} {st st' : ConstState}
    {b : β} (h : (x >>= f).run st = .ok (b, st')) :
    ∃ a st₁, x.run st = .ok (a, st₁) ∧ (f a).run st₁ = .ok (b, st') := by
  rw [StateT.run_bind] at h
  cases hx : x.run st with
  | error e => rw [hx] at h; cases h
  | ok p => exact ⟨p.1, p.2, rfl, by rw [hx] at h; exact h⟩

/-- `intern a` returns an index of `a`, after the atoms of the state. -/
theorem intern_spec {a : Atom} {st st' : ConstState} {i : ℕ}
    (h : (intern a).run st = .ok (i, st')) :
    st.atoms.toList <+: st'.atoms.toList ∧ (∀ b ∈ st'.atoms, b ∈ st.atoms ∨ b = a) ∧
      st'.atoms[i]? = some a ∧ st'.dens = st.dens ∧ st'.raw = st.raw := by
  unfold intern at h
  obtain ⟨s, s1, hs, h⟩ := run_bind_ok h
  simp [StateT.run_get] at hs
  obtain ⟨rfl, rfl⟩ := hs
  cases hf : st.atoms.findIdx? (· == a) with
  | some j =>
    simp only [hf] at h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hj, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    refine ⟨List.prefix_refl _, fun b hb => Or.inl hb, ?_, rfl, rfl⟩
    rw [Array.getElem?_eq_getElem hj, beq_iff_eq.mp hp]
  | none =>
    simp only [hf] at h
    obtain ⟨u, s2, hset, h⟩ := run_bind_ok h
    simp [StateT.run_set] at hset
    obtain ⟨-, rfl⟩ := hset
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, fun b hb => ?_, by simp, rfl, rfl⟩
    simp only [Array.mem_push] at hb
    exact hb


/-- The values of the atoms `A`, each the value of its expression, with the free constants of
`ρ`. -/
noncomputable def Values.withAtoms (ρ : Values) (A : Array Atom) : Values where
  atom i := (A[i]?.map fun a => a.toExpr.val ρ 0).getD 0
  free := ρ.free

theorem Values.withAtoms_atom {ρ : Values} {A : Array Atom} {i : ℕ} {a : Atom}
    (h : A[i]? = some a) : (ρ.withAtoms A).atom i = a.toExpr.val ρ 0 := by
  simp [Values.withAtoms, h]

theorem getElem?_of_prefix {A B : Array Atom} (h : B.toList <+: A.toList) {i : ℕ} {a : Atom}
    (hb : B[i]? = some a) : A[i]? = some a := by
  rw [← Array.getElem?_toList] at hb ⊢
  obtain ⟨t, ht⟩ := h
  have hi : i < B.toList.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rw [← ht, List.getElem?_append_left hi, hb]

/-- A run of the constants pass for `L`, from `st` to `st'`: the atoms of `st` stay first, a new
`e^{1/L'}` has `L' = L`, and the new denominators are positive. -/
structure Step (L : ℕ) (st st' : ConstState) : Prop where
  atoms : st.atoms.toList <+: st'.atoms.toList
  ePow : ∀ L', Atom.ePow L' ∈ st'.atoms → Atom.ePow L' ∈ st.atoms ∨ L' = L
  dens : ∀ d ∈ st'.dens, d ∈ st.dens ∨ 0 < d

theorem Step.refl (L : ℕ) (st : ConstState) : Step L st st :=
  ⟨List.prefix_refl _, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem Step.trans {L : ℕ} {s₁ s₂ s₃ : ConstState} (h₁ : Step L s₁ s₂) (h₂ : Step L s₂ s₃) :
    Step L s₁ s₃ :=
  ⟨h₁.atoms.trans h₂.atoms,
    fun L' h => (h₂.ePow L' h).elim (fun h => h₁.ePow L' h) Or.inr,
    fun d h => (h₂.dens d h).elim (fun h => h₁.dens d h) Or.inr⟩

/-- Interning an atom that is not `e^{1/L'}` is a step. -/
theorem intern_step {L : ℕ} {a : Atom} (ha : ∀ L', a ≠ .ePow L' ∨ L' = L) {st st' : ConstState}
    {i : ℕ} (h : (intern a).run st = .ok (i, st')) : Step L st st' := by
  obtain ⟨h1, h2, -, h4, -⟩ := intern_spec h
  refine ⟨h1, fun L' hL' => ?_, fun d hd => Or.inl (h4 ▸ hd)⟩
  rcases h2 _ hL' with h | h
  · exact Or.inl h
  · exact (ha L').elim (fun hne => absurd h.symm hne) Or.inr

theorem divideOut_spec (d : ℕ) : ∀ (fuel n : ℕ),
    (divideOut d fuel n).2 * d ^ (divideOut d fuel n).1 = n
  | 0, n => by simp [divideOut]
  | fuel + 1, n => by
    unfold divideOut
    split_ifs with h
    · rcases hdo : divideOut d fuel (n / d) with ⟨k, m⟩
      have ih := divideOut_spec d fuel (n / d)
      rw [hdo] at ih
      simp only at ih ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      rw [pow_succ, ← mul_assoc, ih]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1)
    · simp

/-- The factors of `n ≥ 1` multiply to `n`, and are positive. -/
theorem factorNat_spec : ∀ (fuel d n : ℕ), 2 ≤ d → 1 ≤ n →
    ((factorNat fuel d n).map fun pk => (pk.1 : ℝ) ^ pk.2).prod = n ∧
      ∀ pk ∈ factorNat fuel d n, 0 < pk.1
  | 0, d, n, hd, hn => by
    unfold factorNat
    split_ifs with h
    · obtain rfl : n = 1 := by omega
      simp
    · simp; omega
  | fuel + 1, d, n, hd, hn => by
    unfold factorNat
    split_ifs with h1 h2 h3
    · obtain rfl : n = 1 := by omega
      simp
    · simp; omega
    · rcases hdo : divideOut d n n with ⟨k, m⟩
      have hspec := divideOut_spec d n n
      rw [hdo] at hspec
      simp only at hspec ⊢
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, zero_mul] at hspec; omega
        · exact h0
      obtain ⟨ih1, ih2⟩ := factorNat_spec fuel (d + 1) m (by omega) hm
      refine ⟨?_, fun pk hpk => ?_⟩
      · rw [List.map_cons, List.prod_cons, ih1, ← hspec]
        push_cast; ring
      · rcases List.mem_cons.mp hpk with rfl | hpk
        · simp; omega
        · exact ih2 pk hpk
    · exact factorNat_spec fuel (d + 1) n (by omega) hn

/-- `Σ k log p` over positive `p` is the logarithm of `Π pᵏ`. -/
theorem sum_log_factors : ∀ (fs : List (ℕ × ℕ)), (∀ pk ∈ fs, 0 < pk.1) →
    (fs.map fun pk => (pk.2 : ℂ) * Complex.log (pk.1 : ℂ)).sum =
      (Real.log ((fs.map fun pk => (pk.1 : ℝ) ^ pk.2).prod) : ℂ)
  | [], _ => by simp
  | pk :: fs, h => by
    have hp : (0 : ℝ) < pk.1 := by exact_mod_cast h pk (by simp)
    have hrest : (0 : ℝ) < (fs.map fun pk => (pk.1 : ℝ) ^ pk.2).prod :=
      List.prod_pos fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (by exact_mod_cast h q (by simp [hq])) _
    rw [List.map_cons, List.sum_cons, sum_log_factors fs fun q hq => h q (by simp [hq]),
      List.map_cons, List.prod_cons, Real.log_mul (pow_pos hp _).ne' hrest.ne', Real.log_pow]
    have : Complex.log (pk.1 : ℂ) = (Real.log pk.1 : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp.le]
    rw [this]
    push_cast
    ring


/-- `logFactors` adds `±Σ k log p` over the factors `(p, k)`. -/
theorem logFactors_spec (ρ : Values) {L : ℕ} (sign : Bool) : ∀ (fs : List (ℕ × ℕ)) (t : Expr)
    {st st' : ConstState} {u : Expr}, (logFactors sign fs t).run st = .ok (u, st') →
    Step L st st' ∧ st'.raw = st.raw ∧ (∀ ρ' s, t.Regular ρ' s → u.Regular ρ' s) ∧
    (t.hasX = false → u.hasX = false) ∧
    ∀ A : Array Atom, st'.atoms.toList <+: A.toList → ∀ s,
      u.val (ρ.withAtoms A) s = t.val (ρ.withAtoms A) s +
        (if sign then 1 else -1) * (fs.map fun pk => (pk.2 : ℂ) * Complex.log (pk.1 : ℂ)).sum
  | [], t, st, st', u, h => by
    simp [logFactors, StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Step.refl L _, rfl, fun _ _ h => h, id, fun A _ s => by simp⟩
  | (p, k) :: fs, t, st, st', u, h => by
    simp only [logFactors] at h
    obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
    obtain ⟨-, -, h3, -, h5⟩ := intern_spec hi
    obtain ⟨g1, g2, g3, g5, g4⟩ := logFactors_spec ρ sign fs _ h
    refine ⟨(intern_step (fun L' => Or.inl (by simp)) hi).trans g1, g2.trans h5,
      fun ρ' s ht => g3 ρ' s ?_, fun ht => g5 ?_, fun A hA s => ?_⟩
    · cases sign <;> exact ⟨ht, trivial, trivial⟩
    · cases sign <;> simp [Expr.hasX, ht]
    · rw [g4 A hA s]
      have hai : (ρ.withAtoms A).atom i = Complex.log (p : ℂ) := by
        rw [Values.withAtoms_atom (getElem?_of_prefix (g1.atoms.trans hA) h3)]
        simp [Atom.toExpr, Expr.val]
      cases sign <;> simp [Expr.val, hai] <;> ring


/-- `|q| = |num q| / den q` as real numbers. -/
theorem abs_ratCast_eq (q : ℚ) : |(q : ℝ)| = (q.num.natAbs : ℝ) / q.den := by
  rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs]
  congr 1
  exact abs_of_pos (by exact_mod_cast q.den_pos)

/-- `logRat q` is `log q`, with `iπ` for `q < 0`. -/
theorem logRat_spec (ρ : Values) {L : ℕ} {q : ℚ} {st st' : ConstState} {u : Expr}
    (h : (logRat q).run st = .ok (u, st')) :
    Step L st st' ∧ st'.raw = st.raw ∧ q ≠ 0 ∧ (∀ ρ' s, u.Regular ρ' s) ∧ u.hasX = false ∧
    ∀ A : Array Atom, st'.atoms.toList <+: A.toList → ∀ s,
      u.val (ρ.withAtoms A) s = Complex.log q := by
  unfold logRat at h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h
    cases h
  simp only [show (q == 0) = false from by simpa using hq, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨t1, s1, h1, h⟩ := run_bind_ok h
  obtain ⟨t2, s2, h2, h⟩ := run_bind_ok h
  obtain ⟨a1, a2, a3, a5, a4⟩ := logFactors_spec ρ (L := L) true _ _ h1
  obtain ⟨b1, b2, b3, b5, b4⟩ := logFactors_spec ρ (L := L) false _ _ h2
  have hx2 : t2.hasX = false := b5 (a5 rfl)
  have hN : 1 ≤ q.num.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hq)
  obtain ⟨pN, posN⟩ := factorNat_spec 100000 2 q.num.natAbs le_rfl hN
  obtain ⟨pD, posD⟩ := factorNat_spec 100000 2 q.den le_rfl q.den_pos
  have sN := sum_log_factors _ posN
  rw [pN] at sN
  have sD := sum_log_factors _ posD
  rw [pD] at sD
  have hlog : (Real.log q.num.natAbs : ℂ) - Real.log q.den = Real.log |(q : ℝ)| := by
    rw [← Complex.ofReal_sub, ← Real.log_div (by positivity) (by positivity), abs_ratCast_eq]
  have ht2 : ∀ A : Array Atom, s2.atoms.toList <+: A.toList → ∀ s,
      t2.val (ρ.withAtoms A) s = Real.log |(q : ℝ)| := by
    intro A hA s
    rw [b4 A hA s, a4 A (b1.atoms.trans hA) s, sN, sD, ← hlog]
    simp [Expr.val]
    ring
  have hreg : ∀ ρ' s, t2.Regular ρ' s := fun ρ' s => b3 ρ' s (a3 ρ' s trivial)
  by_cases hneg : q < 0
  · simp only [hneg, ↓reduceIte] at h
    obtain ⟨i, s3, hi, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hi1, -, hi3, -, hi5⟩ := intern_spec hi
    refine ⟨a1.trans (b1.trans (intern_step (fun L' => Or.inl (by simp)) hi)),
      by rw [hi5, b2, a2], hq, fun ρ' s => ⟨hreg ρ' s, trivial⟩, by simp [Expr.hasX, hx2],
      fun A hA s => ?_⟩
    simp only [Expr.val]
    rw [ht2 A (hi1.trans hA) s, Values.withAtoms_atom (getElem?_of_prefix hA hi3)]
    simp only [Atom.toExpr, Expr.val, Nat.cast_one]
    rw [Complex.log_neg_one, log_of_re_neg (z := (q : ℂ)) (by simp) (by simpa using hneg),
      abs_of_neg (by exact_mod_cast hneg)]
    simp
  · simp only [hneg, ↓reduceIte] at h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨a1.trans b1, by rw [b2, a2], hq, hreg, hx2, fun A hA s => ?_⟩
    rw [ht2 A hA s, abs_of_nonneg (by exact_mod_cast not_lt.mp hneg),
      Complex.ofReal_log (by exact_mod_cast not_lt.mp hneg)]
    simp


/-- Whether an expression has no atom, as the parser's do not. -/
def Expr.AtomFree : Expr → Prop
  | .atom _ => False
  | .add a b => a.AtomFree ∧ b.AtomFree
  | .mul a b => a.AtomFree ∧ b.AtomFree
  | .neg a => a.AtomFree
  | .inv a => a.AtomFree
  | .pow a _ => a.AtomFree
  | .exp a => a.AtomFree
  | .log a => a.AtomFree
  | _ => True

theorem ePart_rat {c : Expr} {q : ℚ} {k : ℤ}
    (h : (do return (← c.ratValue, (0 : ℤ)) : Option (ℚ × ℤ)) = some (q, k)) :
    c.ratValue = some q ∧ k = 0 := by
  cases hc : c.ratValue with
  | none => simp [hc] at h
  | some r => simp [hc] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- `ePart`: `c = q · (e^{1/L})ᵏ`, with the atoms `e^{1/L'}` of `A` at `L' = L`. -/
theorem ePart_spec (ρ : Values) {L : ℕ} {atoms A : Array Atom} (hA : atoms.toList <+: A.toList)
    (hE : ∀ L', Atom.ePow L' ∈ A → L' = L) :
    ∀ (c : Expr) {q : ℚ} {k : ℤ}, ePart atoms c = some (q, k) →
      ∀ s, c.val (ρ.withAtoms A) s = q * Complex.exp (1 / (L : ℂ)) ^ k := by
  have hatom : ∀ i L', atoms[i]? = some (.ePow L') →
      (ρ.withAtoms A).atom i = Complex.exp (1 / (L : ℂ)) := by
    intro i L' hi
    have hAi := getElem?_of_prefix hA hi
    rw [Values.withAtoms_atom hAi, hE L' (Array.mem_of_getElem? hAi)]
    simp [Atom.toExpr, Expr.val]
  have hgen : ∀ (c : Expr) {q : ℚ} {k : ℤ},
      (do return (← c.ratValue, (0 : ℤ)) : Option (ℚ × ℤ)) = some (q, k) →
      ∀ s, c.val (ρ.withAtoms A) s = q * Complex.exp (1 / (L : ℂ)) ^ k := by
    intro c q k h s
    obtain ⟨h1, rfl⟩ := ePart_rat h
    rw [Expr.val_ratValue _ s c h1]
    simp
  intro c
  induction c with
  | mul a b iha ihb =>
    intro q k h s
    simp only [ePart] at h
    cases ha : ePart atoms a with
    | none => simp [ha] at h
    | some pa =>
      cases hb : ePart atoms b with
      | none => simp [ha, hb] at h
      | some pb =>
        obtain ⟨qa, ka⟩ := pa
        obtain ⟨qb, kb⟩ := pb
        simp [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.val]
        rw [iha ha s, ihb hb s, zpow_add₀ (Complex.exp_ne_zero _)]
        push_cast
        ring
  | pow b k ihb =>
    intro q k' h s
    cases b with
    | atom i =>
      simp only [ePart] at h
      cases hi : atoms[i]? with
      | none => simp [hi] at h
      | some a =>
        cases a with
        | ePow L' =>
          simp [hi] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Expr.val]
          rw [hatom i L' hi]
          simp
        | _ => simp [hi] at h
    | _ => exact hgen _ (by simpa [ePart] using h) s
  | atom i =>
    intro q k h s
    simp only [ePart] at h
    cases hi : atoms[i]? with
    | none => simp [hi] at h
    | some a =>
      cases a with
      | ePow L' =>
        simp [hi] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Expr.val]
        rw [hatom i L' hi]
        simp
      | _ => simp [hi] at h
  | _ => intro q k h s; exact hgen _ (by simpa [ePart] using h) s


/-- A step that changes only the generators or adds a positive denominator. -/
theorem step_of_atoms {L : ℕ} {st st' : ConstState} (ha : st'.atoms = st.atoms)
    (hd : ∀ d ∈ st'.dens, d ∈ st.dens ∨ 0 < d) : Step L st st' :=
  ⟨by rw [ha], fun _ h => Or.inl (ha ▸ h), hd⟩

/-- The pass on a constant that becomes an atom `a` whose expression has the value of `e`. -/
theorem atom_result {L : ℕ} (ρ : Values) {e : Expr} {a : Atom} (ha : ∀ L', a ≠ .ePow L' ∨ L' = L)
    (hval : ∀ s, a.toExpr.val ρ 0 = e.val ρ s) (hx : e.hasX = false) {st st' : ConstState}
    {c : Expr} (h : (do let i ← intern a; pure (Expr.atom i) : ConstM Expr).run st = .ok (c, st')) :
    Step L st st' ∧ c.hasX = e.hasX ∧
    ∀ A : Array Atom, st'.atoms.toList <+: A.toList → (∀ L', Atom.ePow L' ∈ A → L' = L) →
      (∀ s, c.val (ρ.withAtoms A) s = e.val ρ s) ∧
      (∀ s, e.Regular ρ s → c.Regular (ρ.withAtoms A) s) ∧
      ∀ r ∈ st'.raw, r ∈ st.raw ∨ ∀ s, r.1.2.val (ρ.withAtoms A) s = r.2.val ρ s := by
  obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
  simp [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, -, hi3, -, hi5⟩ := intern_spec hi
  refine ⟨intern_step ha hi, by simp [Expr.hasX, hx], fun A hA _ => ⟨fun s => ?_,
    fun _ _ => trivial, fun r hr => Or.inl (hi5 ▸ hr)⟩⟩
  simp only [Expr.val]
  rw [Values.withAtoms_atom (getElem?_of_prefix hA hi3), hval s]

/-- `ratPow q k` is `q ^ k`. -/
theorem ratPow_eq (q : ℚ) (k : ℤ) : Expr.ratPow q k = q ^ k := by
  unfold Expr.ratPow
  split_ifs with hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · rw [← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]

/-- The real value of the atom `d c^{1/Q}`. -/
noncomputable def rootReal (c : ℚ) (Q : ℕ) : ℝ := c.den * Real.exp ((1 / Q : ℝ) * Real.log c)

theorem rootReal_pos (c : ℚ) (Q : ℕ) : 0 < rootReal c Q :=
  mul_pos (by exact_mod_cast c.den_pos) (Real.exp_pos _)

/-- `(d c^{1/Q})^Q = n d^{Q−1}`. -/
theorem rootReal_pow {c : ℚ} (hc : 0 < c) {Q : ℕ} (hQ : 0 < Q) :
    rootReal c Q ^ Q = rootA c Q := by
  unfold rootReal rootA
  have hd : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hn : ((c.num.natAbs : ℕ) : ℝ) = (c.num : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hc)]
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [mul_pow, ← Real.exp_nat_mul, show (Q : ℝ) * ((1 / Q) * Real.log c) = Real.log c by
    field_simp, Real.exp_log (by exact_mod_cast hc)]
  push_cast
  rw [hn, Rat.cast_def]
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **The check of a radical**: `β^q = r αᵏ` in `ℝ`, from their `N`-th powers in `ℚ`. -/
theorem radicalCheck_spec {c : ℚ} {Q : ℕ} {q β r : ℚ} {k : ℕ}
    (h : radicalCheck c Q q β r k = true) :
    0 < c ∧ 0 < Q ∧ 0 < β ∧ Real.exp (q * Real.log β) = r * rootReal c Q ^ k := by
  simp only [radicalCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, hQ⟩, hβ⟩, hr⟩, heq⟩ := h
  refine ⟨hc, hQ, hβ, ?_⟩
  have hN : Q * q.den ≠ 0 := Nat.mul_ne_zero hQ.ne' q.den_nz
  rw [← pow_left_inj₀ (Real.exp_pos _).le
    (mul_pos (by exact_mod_cast hr) (pow_pos (rootReal_pos c Q) k)).le hN]
  have hz : ∀ (n : ℤ) (x : ℝ), Real.exp (n * x) = Real.exp x ^ n := by
    intro n x
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simp [Real.exp_nat_mul]
    · rw [Int.cast_neg, neg_mul, Real.exp_neg, zpow_neg, Int.cast_natCast, Real.exp_nat_mul,
        zpow_natCast]
  have h1 : Real.exp (q * Real.log β) ^ (Q * q.den) = (β : ℝ) ^ ((Q : ℤ) * q.num) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (show (0 : ℝ) < β by exact_mod_cast hβ), ← hz,
      Real.log_exp]
    congr 1
    have : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    linear_combination (Q : ℝ) * Real.log β * this
  have h2 : ((r : ℝ) * rootReal c Q ^ k) ^ (Q * q.den) =
      (r : ℝ) ^ (Q * q.den) * (rootA c Q : ℝ) ^ (k * q.den) := by
    rw [mul_pow, ← pow_mul (rootReal c Q) k, show k * (Q * q.den) = Q * (k * q.den) by ring,
      pow_mul (rootReal c Q) Q, rootReal_pow hc hQ]
  rw [h1, h2]
  have := congrArg (fun x : ℚ => (x : ℝ)) heq
  simpa [ratPow_eq] using this

/-- `exp(q log β) = r αᵏ` in `ℂ`. -/
theorem exp_radical {c : ℚ} {Q : ℕ} {q β r : ℚ} {k : ℕ} (h : radicalCheck c Q q β r k = true) :
    Complex.exp (q * Complex.log β) = r * (rootReal c Q : ℂ) ^ k := by
  obtain ⟨-, -, hβ, he⟩ := radicalCheck_spec h
  have hl : Complex.log (β : ℂ) = (Real.log β : ℂ) := by
    rw [Complex.ofReal_log (by exact_mod_cast hβ.le)]; push_cast; rfl
  rw [hl, show (q : ℂ) * (Real.log β : ℂ) = ((q * Real.log β : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, he]
  push_cast; rfl

/-- A radical written by `radicalIn` passes its check. -/
theorem radicalIn_check {R : ℚ × ℕ} {q β r : ℚ} {k : ℕ} (h : radicalIn R q β = some (r, k)) :
    radicalCheck R.1 R.2 q β r k = true := by
  have key : ∀ p : ℚ × ℕ, (match p with
      | (r, k) => if radicalCheck R.1 R.2 q β r k = true then some (r, k) else none) =
        some (r, k) → radicalCheck R.1 R.2 q β r k = true := by
    rintro ⟨r', k'⟩ h
    dsimp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hc
  unfold radicalIn at h
  split at h
  exact key _ h

/-- The atom `d c^{1/Q}` has the real value `rootReal c Q` for `c > 0`. -/
theorem val_root (ρ : Values) {c : ℚ} (hc : 0 < c) (Q : ℕ) (s : ℝ) :
    (Atom.root c Q).toExpr.val ρ s = (rootReal c Q : ℂ) := by
  simp only [Atom.toExpr, Expr.val, Expr.val_ofRat, rootReal]
  rw [show (c : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by exact_mod_cast hc.le)]
  push_cast
  rfl

/-- `radicalOf a = (q, β)`: `a` has no `x`, `β > 0`, and `exp a` has the value
`exp(q log β)`. -/
theorem radicalOf_spec {a : Expr} {q β : ℚ} (h : radicalOf a = some (q, β)) :
    a.hasX = false ∧ 0 < β ∧
      ∀ (ρ : Values) (s : ℝ), (Expr.exp a).val ρ s = Complex.exp (q * Complex.log β) := by
  unfold radicalOf at h
  split_ifs at h with hx
  cases hm : logMultiple a with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨q', b⟩ := p
    simp only [hm] at h
    cases hb : b.ratValue with
    | none => simp [hb] at h
    | some β' =>
      simp only [hb] at h
      split_ifs at h with hβ
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simpa using hx, hβ, fun ρ s => ?_⟩
      simp only [Expr.val]
      rw [(Expr.logMultiple_spec ρ a hm).1 s, Expr.val_ratValue ρ s b hb]

/-- **A radical keeps its value**: `radical a q β`, for `radicalOf a = (q, β)`, has the value of
`exp a` at every point, with the atoms at their values, and is regular everywhere. Its new atom,
the root or `exp a`, has an expression without `x`, regular where `exp a` is. -/
theorem radical_spec (ρ : Values) {L : ℕ} {a : Expr} {q β : ℚ} (ha : radicalOf a = some (q, β))
    {st st' : ConstState} {c : Expr} (h : (radical a q β).run st = .ok (c, st')) :
    Step L st st' ∧ c.hasX = false ∧ st'.raw = st.raw ∧
    (∀ x ∈ st'.atoms, x ∈ st.atoms ∨ x.toExpr.hasX = false ∧
      ∀ (ρ' : Values) (s : ℝ), (Expr.exp a).Regular ρ' s → x.toExpr.Regular ρ' s) ∧
    ∀ A : Array Atom, st'.atoms.toList <+: A.toList →
      (∀ s, c.val (ρ.withAtoms A) s = (Expr.exp a).val ρ s) ∧
        ∀ s, c.Regular (ρ.withAtoms A) s := by
  obtain ⟨hx, -, hval⟩ := radicalOf_spec ha
  unfold radical at h
  obtain ⟨g, s1, hg, h⟩ := run_bind_ok h
  simp [StateT.run_get] at hg
  obtain ⟨rfl, rfl⟩ := hg
  cases hri : radicalIn st.root q β with
  | none =>
    simp only [hri] at h
    obtain ⟨i, s2, hi, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hi2, hi3, -, hi5⟩ := intern_spec hi
    refine ⟨intern_step (fun L' => Or.inl (by simp)) hi, rfl, hi5,
      fun x hx' => (hi2 x hx').imp id fun hxa => ?_, fun A hA => ⟨fun s => ?_, fun s => trivial⟩⟩
    · subst hxa
      exact ⟨by simpa [Atom.toExpr, Expr.hasX] using hx, fun ρ' s hr => by
        simpa [Atom.toExpr] using hr⟩
    · rw [hval ρ s]
      change (ρ.withAtoms A).atom i = _
      rw [Values.withAtoms_atom (getElem?_of_prefix hA hi3)]
      exact hval ρ 0
  | some rk =>
    obtain ⟨r, k⟩ := rk
    have hcheck := radicalIn_check hri
    simp only [hri] at h
    by_cases hk : k = 0
    · subst hk
      simp [StateT.run_pure] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Step.refl L _, Expr.hasX_ofRat r, rfl, fun x hx' => Or.inl hx', fun A hA =>
        ⟨fun s => ?_, fun s => Expr.regular_ofRat _ r⟩⟩
      rw [Expr.val_ofRat, hval ρ s, exp_radical hcheck, pow_zero, mul_one]
    · simp only [show (k == 0) = false from by simpa using hk, Bool.false_eq_true,
        ↓reduceIte] at h
      obtain ⟨i, s2, hi, h⟩ := run_bind_ok h
      simp [StateT.run_pure] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, hi2, hi3, -, hi5⟩ := intern_spec hi
      obtain ⟨hc, -, -, -⟩ := radicalCheck_spec hcheck
      refine ⟨intern_step (fun L' => Or.inl (by simp)) hi,
        by simp [Expr.hasX, Expr.hasX_ofRat], hi5,
        fun x hx' => (hi2 x hx').imp id fun hxa => ?_, fun A hA => ⟨fun s => ?_, fun s => ?_⟩⟩
      · subst hxa
        refine ⟨by simp [Atom.toExpr, Expr.hasX, Expr.hasX_ofRat], fun ρ' s _ => ?_⟩
        have hf : Expr.val ρ' (Expr.ofRat st.root.1) = fun _ => (st.root.1 : ℂ) :=
          funext fun t => Expr.val_ofRat ρ' _ t
        refine ⟨trivial, Expr.regular_ofRat _ _, Expr.regular_ofRat _ _, ?_⟩
        rw [hf]
        exact Expr.logRegularAt_const.mpr (by exact_mod_cast hc.ne')
      · rw [hval ρ s]
        simp only [Expr.val, Expr.val_ofRat]
        rw [Values.withAtoms_atom (getElem?_of_prefix hA hi3), val_root ρ hc,
          exp_radical hcheck, zpow_natCast]
      · exact ⟨Expr.regular_ofRat _ _, trivial, fun hk' => absurd hk' (by omega)⟩

/-- **The constants pass keeps values**: with its atoms at the values of their expressions, the
expression has the values of `e` and is regular where `e` is, and so are the generators it
records. -/
theorem constants_spec (ρ : Values) {L : ℕ} (hL : 0 < L) : ∀ (e : Expr) {st st' : ConstState}
    {c : Expr}, e.AtomFree → (constants L e).run st = .ok (c, st') →
    Step L st st' ∧ c.hasX = e.hasX ∧
    ∀ A : Array Atom, st'.atoms.toList <+: A.toList → (∀ L', Atom.ePow L' ∈ A → L' = L) →
      (∀ s, c.val (ρ.withAtoms A) s = e.val ρ s) ∧
      (∀ s, e.Regular ρ s → c.Regular (ρ.withAtoms A) s) ∧
      ∀ r ∈ st'.raw, r ∈ st.raw ∨ ∀ s, r.1.2.val (ρ.withAtoms A) s = r.2.val ρ s
  | .x, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Step.refl L _, rfl, fun A _ _ => ⟨fun s => rfl, fun s h => h, fun r hr => Or.inl hr⟩⟩
  | .num _, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Step.refl L _, rfl, fun A _ _ => ⟨fun s => rfl, fun s h => h, fun r hr => Or.inl hr⟩⟩
  | .atom _, _, _, _, he, _ => he.elim
  | .free k, st, st', c, _, h => by
    simp only [constants] at h
    exact atom_result ρ (fun L' => Or.inl (by simp)) (fun s => by simp [Atom.toExpr, Expr.val])
      rfl h
  | .I, st, st', c, _, h => by
    simp only [constants] at h
    exact atom_result ρ (fun L' => Or.inl (by simp)) (fun s => by simp [Atom.toExpr, Expr.val])
      rfl h
  | .pi, st, st', c, _, h => by
    simp only [constants] at h
    exact atom_result ρ (fun L' => Or.inl (by simp)) (fun s => by simp [Atom.toExpr, Expr.val])
      rfl h
  | .add a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he.1 h1
    obtain ⟨b1, b2, b3⟩ := constants_spec ρ hL b he.2 h2
    refine ⟨a1.trans b1, by simp [Expr.hasX, a2, b2], fun A hA hE => ?_⟩
    obtain ⟨va, ra, wa⟩ := a3 A (b1.atoms.trans hA) hE
    obtain ⟨vb, rb, wb⟩ := b3 A hA hE
    refine ⟨fun s => by simp [Expr.val, va s, vb s], fun s hs => ⟨ra s hs.1, rb s hs.2⟩,
      fun r hr => ?_⟩
    rcases wb r hr with h' | h'
    · exact wa r h'
    · exact Or.inr h'
  | .mul a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he.1 h1
    obtain ⟨b1, b2, b3⟩ := constants_spec ρ hL b he.2 h2
    refine ⟨a1.trans b1, by simp [Expr.hasX, a2, b2], fun A hA hE => ?_⟩
    obtain ⟨va, ra, wa⟩ := a3 A (b1.atoms.trans hA) hE
    obtain ⟨vb, rb, wb⟩ := b3 A hA hE
    refine ⟨fun s => by simp [Expr.val, va s, vb s], fun s hs => ⟨ra s hs.1, rb s hs.2⟩,
      fun r hr => ?_⟩
    rcases wb r hr with h' | h'
    · exact wa r h'
    · exact Or.inr h'
  | .neg a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he h1
    refine ⟨a1, by simp [Expr.hasX, a2], fun A hA hE => ?_⟩
    obtain ⟨va, ra, wa⟩ := a3 A hA hE
    exact ⟨fun s => by simp [Expr.val, va s], fun s hs => ra s hs, wa⟩
  | .inv a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he h1
    refine ⟨a1, by simp [Expr.hasX, a2], fun A hA hE => ?_⟩
    obtain ⟨va, ra, wa⟩ := a3 A hA hE
    exact ⟨fun s => by simp [Expr.val, va s], fun s hs => ⟨ra s hs.1, by rw [va s]; exact hs.2⟩,
      wa⟩
  | .pow a k, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he h1
    refine ⟨a1, by simp [Expr.hasX, a2], fun A hA hE => ?_⟩
    obtain ⟨va, ra, wa⟩ := a3 A hA hE
    exact ⟨fun s => by simp [Expr.val, va s],
      fun s hs => ⟨ra s hs.1, fun hk => by rw [va s]; exact hs.2 hk⟩, wa⟩
  | .exp a, st, st', c, he, h => by
    simp only [constants] at h
    cases hra : radicalOf a with
    | some p =>
      obtain ⟨q, β⟩ := p
      simp only [hra] at h
      obtain ⟨u, s1, hm, h⟩ := run_bind_ok h
      simp [StateT.run_modify] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨b1, b2, b3, -, b5⟩ := radical_spec ρ (L := L) hra h
      obtain ⟨hx, -, -⟩ := radicalOf_spec hra
      have hs : Step L st { st with rads := (q, β) :: st.rads } :=
        step_of_atoms rfl fun d hd => Or.inl hd
      refine ⟨hs.trans b1, by simp [Expr.hasX, b2, hx], fun A hA hE => ?_⟩
      obtain ⟨v, r⟩ := b5 A hA
      exact ⟨v, fun s _ => r s, fun x hx => Or.inl (by simpa [b3] using hx)⟩
    | none =>
      simp only [hra] at h
      obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
      obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he h1
      by_cases hx : ca.hasX = true
      · simp only [hx, ↓reduceIte] at h
        obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
        simp [StateT.run_modify, StateT.run_pure] at hm h
        obtain ⟨-, rfl⟩ := hm
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨a1.trans (step_of_atoms rfl fun d hd => Or.inl hd), by simp [Expr.hasX, a2],
          fun A hA hE => ?_⟩
        obtain ⟨va, ra, wa⟩ := a3 A hA hE
        refine ⟨fun s => by simp [Expr.val, va s], fun s hs => ra s hs, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inr fun s => va s
        · exact wa r hr
      · have hax : a.hasX = false := by rw [← a2]; simpa using hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have hexp : ∀ s, (Atom.expOf a).toExpr.val ρ 0 = (Expr.exp a).val ρ s := fun s => by
          simp only [Atom.toExpr, Expr.val]; rw [Expr.val_eq_of_hasX ρ a hax 0 s]
        cases hr : ca.ratValue with
        | some q =>
          simp only [hr] at h
          obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
          simp [StateT.run_modify] at hm
          obtain ⟨-, rfl⟩ := hm
          have hs2 : Step L s1 { s1 with dens := q.den :: s1.dens } :=
            step_of_atoms rfl fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd
              · exact Or.inr q.den_pos
              · exact Or.inl hd
          by_cases hd : (q * L).den = 1
          · simp only [hd, beq_self_eq_true, ↓reduceIte] at h
            obtain ⟨i, s3, hi, h⟩ := run_bind_ok h
            simp [StateT.run_pure] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨-, -, hi3, -, hi5⟩ := intern_spec hi
            refine ⟨a1.trans (hs2.trans (intern_step (fun L' => by
              by_cases hL' : L' = L
              · exact Or.inr hL'
              · exact Or.inl (by simpa [eq_comm] using hL')) hi)), by simp [Expr.hasX, hax],
              fun A hA hE => ?_⟩
            obtain ⟨va, -, wa⟩ := a3 A ((intern_spec hi).1.trans hA) hE
            have hatom : (ρ.withAtoms A).atom i = Complex.exp (1 / (L : ℂ)) := by
              rw [Values.withAtoms_atom (getElem?_of_prefix hA hi3)]
              simp [Atom.toExpr, Expr.val]
            refine ⟨fun s => ?_, fun s _ => ⟨trivial, fun _ => by
              simp only [Expr.val, hatom]; exact Complex.exp_ne_zero _⟩, fun r hr => ?_⟩
            · simp only [Expr.val, hatom]
              rw [← va s, Expr.val_ratValue _ s ca hr, ← Complex.exp_int_mul]
              congr 1
              have hqL : ((q * L).num : ℚ) = q * L := Rat.intCast_num_of_den_eq_one hd
              have hqL' : ((q * L).num : ℂ) = (q : ℂ) * L := by exact_mod_cast hqL
              have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
              rw [hqL']
              field_simp
            · rw [hi5] at hr
              exact wa r hr
          · simp only [show ((q * L).den == 1) = false from by simpa using hd, Bool.false_eq_true,
              ↓reduceIte] at h
            obtain ⟨b1, b2, b3⟩ := atom_result ρ (fun L' => Or.inl (by simp)) hexp (by simpa
              [Expr.hasX] using hax) h
            refine ⟨a1.trans (hs2.trans b1), b2, fun A hA hE => ?_⟩
            obtain ⟨vb, rb, wb⟩ := b3 A hA hE
            obtain ⟨-, -, wa⟩ := a3 A (b1.atoms.trans hA) hE
            exact ⟨vb, rb, fun r hr => (wb r hr).elim (fun h' => wa r h') Or.inr⟩
        | none =>
          simp only [hr] at h
          by_cases hc : (!(summands true a).isEmpty &&
              (summands true a).all fun t => (logMultiple t).isSome) = true
          · simp only [hc, ↓reduceIte] at h
            obtain ⟨_, _, ht, _⟩ := run_bind_ok h
            cases ht
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b1, b2, b3⟩ := atom_result ρ (fun L' => Or.inl (by simp)) hexp (by simpa
              [Expr.hasX] using hax) h
            refine ⟨a1.trans b1, b2, fun A hA hE => ?_⟩
            obtain ⟨vb, rb, wb⟩ := b3 A hA hE
            obtain ⟨-, -, wa⟩ := a3 A (b1.atoms.trans hA) hE
            exact ⟨vb, rb, fun r hr => (wb r hr).elim (fun h' => wa r h') Or.inr⟩
  | .log a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨a1, a2, a3⟩ := constants_spec ρ hL a he h1
    by_cases hx : ca.hasX = true
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
      simp [StateT.run_modify, StateT.run_pure] at hm h
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨a1.trans (step_of_atoms rfl fun d hd => Or.inl hd), by simp [Expr.hasX, a2],
        fun A hA hE => ?_⟩
      obtain ⟨va, ra, wa⟩ := a3 A hA hE
      have hf : ca.val (ρ.withAtoms A) = a.val ρ := funext va
      refine ⟨fun s => by simp [Expr.val, va s], fun s hs => ⟨ra s hs.1, by rw [hf]; exact hs.2⟩,
        fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr fun s => va s
      · exact wa r hr
    · have hax : a.hasX = false := by rw [← a2]; simpa using hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨g, s2, hg, h⟩ := run_bind_ok h
      simp [StateT.run_get] at hg
      obtain ⟨rfl, rfl⟩ := hg
      cases hep : ePart s1.atoms ca with
      | some p =>
        obtain ⟨q, k⟩ := p
        simp only [hep] at h
        obtain ⟨u, s3, hu, h⟩ := run_bind_ok h
        simp [StateT.run_pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨l1, l2, l3, l4, l5, l6⟩ := logRat_spec ρ (L := L) hu
        refine ⟨a1.trans l1, by simp [Expr.hasX, hax, l5, Expr.hasX_ofRat], fun A hA hE => ?_⟩
        obtain ⟨va, -, wa⟩ := a3 A (l1.atoms.trans hA) hE
        refine ⟨fun s => ?_, fun s _ => ⟨l4 _ s, Expr.regular_ofRat _ _⟩, fun r hr => ?_⟩
        · simp only [Expr.val, Expr.val_ofRat]
          rw [l6 A hA s, ← va s, ePart_spec ρ (l1.atoms.trans hA) hE ca hep s,
            ← Complex.exp_int_mul,
            show (k : ℂ) * (1 / (L : ℂ)) = ((k / L : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, mul_comm,
            Complex.log_ofReal_mul (Real.exp_pos _) (by exact_mod_cast l3), Real.log_exp]
          push_cast
          ring
        · rw [l2] at hr
          exact wa r hr
      | none =>
        simp only [hep] at h
        have hlog : ∀ s, (Atom.logOf a).toExpr.val ρ 0 = (Expr.log a).val ρ s := fun s => by
          simp only [Atom.toExpr, Expr.val]; rw [Expr.val_eq_of_hasX ρ a hax 0 s]
        obtain ⟨b1, b2, b3⟩ := atom_result ρ (fun L' => Or.inl (by simp)) hlog (by simpa
          [Expr.hasX] using hax) h
        refine ⟨a1.trans b1, b2, fun A hA hE => ?_⟩
        obtain ⟨vb, rb, wb⟩ := b3 A hA hE
        obtain ⟨-, -, wa⟩ := a3 A (b1.atoms.trans hA) hE
        exact ⟨vb, rb, fun r hr => (wb r hr).elim (fun h' => wa r h') Or.inr⟩


theorem foldl_lcm_pos : ∀ (l : List ℕ) (acc : ℕ), 0 < acc → (∀ d ∈ l, 0 < d) →
    0 < l.foldl Nat.lcm acc
  | [], _, h, _ => h
  | d :: l, acc, h, hl =>
    foldl_lcm_pos l (Nat.lcm acc d) (Nat.lcm_pos h (hl d (by simp))) fun x hx => hl x (by simp [hx])

/-- A successful `withAtoms`: its first pass, the root of the radicals it finds, and the second
pass, from the root. -/
theorem withAtoms_ok {e e' : Expr} {st : ConstState} (h : withAtoms e = .ok (e', st)) :
    ∃ c0 st0 R, (constants 1 e).run {} = .ok (c0, st0) ∧ rootOf st0.rads = .ok R ∧
      (constants (st0.dens.foldl Nat.lcm 1) e).run { root := R } = .ok (e', st) := by
  unfold withAtoms at h
  cases h0 : (constants 1 e).run {} with
  | error _ => rw [h0] at h; cases h
  | ok p =>
    obtain ⟨c0, st0⟩ := p
    rw [h0] at h
    cases hR : rootOf st0.rads with
    | error _ =>
      change (do let R ← rootOf st0.rads; (constants _ e).run { root := R }) = _ at h
      rw [hR] at h
      cases h
    | ok R =>
      change (do let R ← rootOf st0.rads; (constants _ e).run { root := R }) = _ at h
      rw [hR] at h
      exact ⟨c0, st0, R, rfl, hR, h⟩

/-- **The constants pass keeps values**: with each atom at the value of its expression, the
integrand with atoms has the values of the integrand at every point and is regular where it is,
and each generator it records has the values of its argument as parsed. -/
theorem withAtoms_spec (ρ : Values) {e e' : Expr} {st : ConstState} (he : e.AtomFree)
    (h : withAtoms e = .ok (e', st)) :
    (∀ s, e'.val (ρ.withAtoms st.atoms) s = e.val ρ s) ∧
    (∀ s, e.Regular ρ s → e'.Regular (ρ.withAtoms st.atoms) s) ∧
    ∀ r ∈ st.raw, ∀ s, r.1.2.val (ρ.withAtoms st.atoms) s = r.2.val ρ s := by
  obtain ⟨c0, st0, R, h0, -, h⟩ := withAtoms_ok h
  have hd := (constants_spec ρ one_pos e he h0).1.dens
  have hL : 0 < st0.dens.foldl Nat.lcm 1 :=
    foldl_lcm_pos _ _ one_pos fun d hd' => (hd d hd').resolve_left (by simp)
  obtain ⟨g1, -, g3⟩ := constants_spec ρ hL e he h
  obtain ⟨v, r, w⟩ := g3 st.atoms (List.prefix_refl _) fun L' hL' =>
    (g1.ePow L' hL').resolve_left (by simp)
  exact ⟨v, r, fun x hx s => ((w x hx).resolve_left (by simp)) s⟩

theorem Expr.IsSub.atomFree {a : Expr} : ∀ {e : Expr}, a.IsSub e → e.AtomFree → a.AtomFree
  | .add _ _, h, he | .mul _ _, h, he => h.elim (fun h => h ▸ he) fun h =>
      h.elim (fun h => h.atomFree he.1) fun h => h.atomFree he.2
  | .neg _, h, he | .inv _, h, he | .pow _ _, h, he | .exp _, h, he | .log _, h, he =>
    h.elim (fun h => h ▸ he) fun h => h.atomFree he
  | .x, h, he | .num _, h, he | .atom _, h, he | .I, h, he | .pi, h, he | .free _, h, he =>
    h ▸ he

theorem intern_gens {a : Atom} {f : ℕ → Expr} {st st' : ConstState} {c : Expr}
    (ha : a.toExpr.hasX = false)
    (h : (do let i ← intern a; pure (f i) : ConstM Expr).run st = .ok (c, st')) :
    st'.raw = st.raw ∧ ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ b.toExpr.hasX = false := by
  obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
  simp [StateT.run_pure] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨-, h2, -, -, h5⟩ := intern_spec hi
  exact ⟨h5, fun b hb => (h2 b hb).imp id fun (h : b = a) => by rw [h]; exact ha⟩

theorem logFactors_atoms (sign : Bool) : ∀ (fs : List (ℕ × ℕ)) (t : Expr) {st st' : ConstState}
    {u : Expr}, (logFactors sign fs t).run st = .ok (u, st') →
    ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ b.toExpr.hasX = false
  | [], t, st, st', u, h => by
    simp [logFactors, StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun b hb => Or.inl hb
  | (p, k) :: fs, t, st, st', u, h => by
    simp only [logFactors] at h
    obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
    intro b hb
    rcases logFactors_atoms sign fs _ h b hb with hb | hb
    · exact ((intern_spec hi).2.1 b hb).imp id fun (h : b = .logPrime p) => by
        rw [h]; simp [Atom.toExpr, Expr.hasX]
    · exact Or.inr hb

theorem logRat_atoms {q : ℚ} {st st' : ConstState} {u : Expr}
    (h : (logRat q).run st = .ok (u, st')) :
    ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ b.toExpr.hasX = false := by
  unfold logRat at h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h
    cases h
  simp only [show (q == 0) = false from by simpa using hq, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨t1, s1, h1, h⟩ := run_bind_ok h
  obtain ⟨t2, s2, h2, h⟩ := run_bind_ok h
  have h12 : ∀ b ∈ s2.atoms, b ∈ st.atoms ∨ b.toExpr.hasX = false := fun b hb =>
    (logFactors_atoms false _ _ h2 b hb).elim (logFactors_atoms true _ _ h1 b) Or.inr
  by_cases hneg : q < 0
  · simp only [hneg, ↓reduceIte] at h
    exact fun b hb => ((intern_gens (by simp [Atom.toExpr, Expr.hasX]) h).2 b hb).elim
      (h12 b) Or.inr
  · simp only [hneg, ↓reduceIte] at h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact h12

/-- The constants pass records generators that are subexpressions of its input, with their
arguments as parsed, and makes atoms whose expressions have no `x`. -/
theorem constants_gens {L : ℕ} (hL : 0 < L) : ∀ (e : Expr) {st st' : ConstState} {c : Expr},
    e.AtomFree → (constants L e).run st = .ok (c, st') →
    (∀ r ∈ st'.raw, r ∈ st.raw ∨ (Expr.ofGen (r.1.1, r.2)).IsSub e) ∧
      ∀ a ∈ st'.atoms, a ∈ st.atoms ∨ a.toExpr.hasX = false
  | .x, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun r hr => Or.inl hr, fun a ha => Or.inl ha⟩
  | .num _, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun r hr => Or.inl hr, fun a ha => Or.inl ha⟩
  | .atom _, _, _, _, he, _ => he.elim
  | .free _, st, st', c, _, h => by
    simp only [constants] at h
    obtain ⟨h1, h2⟩ := intern_gens (by simp [Atom.toExpr, Expr.hasX]) h
    exact ⟨fun r hr => Or.inl (h1 ▸ hr), h2⟩
  | .I, st, st', c, _, h => by
    simp only [constants] at h
    obtain ⟨h1, h2⟩ := intern_gens (by simp [Atom.toExpr, Expr.hasX]) h
    exact ⟨fun r hr => Or.inl (h1 ▸ hr), h2⟩
  | .pi, st, st', c, _, h => by
    simp only [constants] at h
    obtain ⟨h1, h2⟩ := intern_gens (by simp [Atom.toExpr, Expr.hasX]) h
    exact ⟨fun r hr => Or.inl (h1 ▸ hr), h2⟩
  | .add a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := constants_gens hL a he.1 h1
    obtain ⟨b1, b2⟩ := constants_gens hL b he.2 h2
    refine ⟨fun r hr => ?_, fun x hx => (b2 x hx).elim (a2 x) Or.inr⟩
    rcases b1 r hr with hr | hr
    · exact (a1 r hr).imp id fun h => Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr hr))
  | .mul a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := constants_gens hL a he.1 h1
    obtain ⟨b1, b2⟩ := constants_gens hL b he.2 h2
    refine ⟨fun r hr => ?_, fun x hx => (b2 x hx).elim (a2 x) Or.inr⟩
    rcases b1 r hr with hr | hr
    · exact (a1 r hr).imp id fun h => Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr hr))
  | .neg a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := constants_gens hL a he h1
    exact ⟨fun r hr => (a1 r hr).imp id Or.inr, a2⟩
  | .inv a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := constants_gens hL a he h1
    exact ⟨fun r hr => (a1 r hr).imp id Or.inr, a2⟩
  | .pow a _, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨a1, a2⟩ := constants_gens hL a he h1
    exact ⟨fun r hr => (a1 r hr).imp id Or.inr, a2⟩
  | .exp a, st, st', c, he, h => by
    simp only [constants] at h
    cases hra : radicalOf a with
    | some p =>
      obtain ⟨q, β⟩ := p
      simp only [hra] at h
      obtain ⟨u, s1, hm, h⟩ := run_bind_ok h
      simp [StateT.run_modify] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨-, -, b3, b4, -⟩ := radical_spec ⟨fun _ => 0, fun _ => 0⟩ (L := L) hra h
      exact ⟨fun r hr => Or.inl (by simpa [b3] using hr), fun x hx => (b4 x hx).imp id (·.1)⟩
    | none =>
      simp only [hra] at h
      obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
      obtain ⟨a1, a2⟩ := constants_gens hL a he h1
      by_cases hx : ca.hasX = true
      · simp only [hx, ↓reduceIte] at h
        obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
        simp [StateT.run_modify, StateT.run_pure] at hm h
        obtain ⟨-, rfl⟩ := hm
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun r hr => ?_, a2⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inr (Or.inl rfl)
        · exact (a1 r hr).imp id Or.inr
      · have hax : a.hasX = false := by
          rw [← (constants_spec ⟨fun _ => 0, fun _ => 0⟩ hL a he h1).2.1]; simpa using hx
        have hexp : (Atom.expOf a).toExpr.hasX = false := by
          simpa [Atom.toExpr, Expr.hasX] using hax
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have hs : st'.raw = s1.raw ∧ ∀ x ∈ st'.atoms, x ∈ s1.atoms ∨ x.toExpr.hasX = false := by
          cases hr : ca.ratValue with
          | some q =>
            simp only [hr] at h
            obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
            simp [StateT.run_modify] at hm
            obtain ⟨-, rfl⟩ := hm
            by_cases hd : (q * L).den = 1
            · simp only [hd, beq_self_eq_true, ↓reduceIte] at h
              exact intern_gens (a := .ePow L) (st := { s1 with dens := q.den :: s1.dens })
                (Expr.hasX_ofRat _) h
            · simp only [show ((q * L).den == 1) = false from by simpa using hd,
                Bool.false_eq_true, ↓reduceIte] at h
              exact intern_gens (st := { s1 with dens := q.den :: s1.dens }) hexp h
          | none =>
            simp only [hr] at h
            by_cases hc : (!(summands true a).isEmpty &&
                (summands true a).all fun t => (logMultiple t).isSome) = true
            · simp only [hc, ↓reduceIte] at h
              obtain ⟨_, _, ht, _⟩ := run_bind_ok h
              cases ht
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
              exact intern_gens hexp h
        refine ⟨fun r hr => (a1 r (hs.1 ▸ hr)).imp id Or.inr, fun x hx => ?_⟩
        exact (hs.2 x hx).elim (a2 x) Or.inr
  | .log a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨a1, a2⟩ := constants_gens hL a he h1
    by_cases hx : ca.hasX = true
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
      simp [StateT.run_modify, StateT.run_pure] at hm h
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun r hr => ?_, a2⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr (Or.inl rfl)
      · exact (a1 r hr).imp id Or.inr
    · have hax : a.hasX = false := by
        rw [← (constants_spec ⟨fun _ => 0, fun _ => 0⟩ hL a he h1).2.1]; simpa using hx
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨g, s2, hg, h⟩ := run_bind_ok h
      simp [StateT.run_get] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hs : st'.raw = s1.raw ∧ ∀ x ∈ st'.atoms, x ∈ s1.atoms ∨ x.toExpr.hasX = false := by
        cases hep : ePart s1.atoms ca with
        | some p =>
          obtain ⟨q, k⟩ := p
          simp only [hep] at h
          obtain ⟨u, s3, hu, h⟩ := run_bind_ok h
          simp [StateT.run_pure] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨(logRat_spec ⟨fun _ => 0, fun _ => 0⟩ (L := L) hu).2.1, logRat_atoms hu⟩
        | none =>
          simp only [hep] at h
          exact intern_gens (by simpa [Atom.toExpr, Expr.hasX] using hax) h
      refine ⟨fun r hr => (a1 r (hs.1 ▸ hr)).imp id Or.inr, fun x hx => ?_⟩
      exact (hs.2 x hx).elim (a2 x) Or.inr

/-- The generators that `withAtoms` records are subexpressions of the integrand, with their
arguments as parsed, and its atoms have expressions without `x`. -/
theorem withAtoms_gens {e e' : Expr} {st : ConstState} (he : e.AtomFree)
    (h : withAtoms e = .ok (e', st)) :
    (∀ r ∈ st.raw, (Expr.ofGen (r.1.1, r.2)).IsSub e) ∧ ∀ a ∈ st.atoms, a.toExpr.hasX = false := by
  obtain ⟨c0, st0, R, h0, -, h⟩ := withAtoms_ok h
  have hd := (constants_spec ⟨fun _ => 0, fun _ => 0⟩ one_pos e he h0).1.dens
  have hL : 0 < st0.dens.foldl Nat.lcm 1 :=
    foldl_lcm_pos _ _ one_pos fun d hd' => (hd d hd').resolve_left (by simp)
  obtain ⟨h1, h2⟩ := constants_gens hL e he h
  exact ⟨fun r hr => (h1 r hr).resolve_left (by simp),
    fun a ha => (h2 a ha).resolve_left (by simp)⟩

/-- The atoms that `logFactors` makes, `log p` for the positive `p` of the factors, have regular
expressions. -/
theorem logFactors_atoms_regular (sign : Bool) : ∀ (fs : List (ℕ × ℕ)) (t : Expr)
    {st st' : ConstState} {u : Expr}, (∀ pk ∈ fs, 0 < pk.1) →
    (logFactors sign fs t).run st = .ok (u, st') →
    ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ ∀ (ρ : Values) (s : ℝ), b.toExpr.Regular ρ s
  | [], t, st, st', u, _, h => by
    simp [logFactors, StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun b hb => Or.inl hb
  | (p, k) :: fs, t, st, st', u, hfs, h => by
    simp only [logFactors] at h
    obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
    intro b hb
    rcases logFactors_atoms_regular sign fs _ (fun pk hpk => hfs pk (List.mem_cons_of_mem _ hpk))
      h b hb with hb | hb
    · refine ((intern_spec hi).2.1 b hb).imp id fun (h : b = .logPrime p) ρ s => ?_
      have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (hfs (p, k) List.mem_cons_self).ne'
      rw [h]
      exact ⟨trivial, Expr.logRegularAt_const.mpr hp⟩
    · exact Or.inr hb

/-- The atoms that `logRat` makes, `log p` for the primes of `q` and `iπ`, have regular
expressions. -/
theorem logRat_atoms_regular {q : ℚ} {st st' : ConstState} {u : Expr}
    (h : (logRat q).run st = .ok (u, st')) :
    ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ ∀ (ρ : Values) (s : ℝ), b.toExpr.Regular ρ s := by
  unfold logRat at h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h
    cases h
  simp only [show (q == 0) = false from by simpa using hq, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨t1, s1, h1, h⟩ := run_bind_ok h
  obtain ⟨t2, s2, h2, h⟩ := run_bind_ok h
  have hnum : 1 ≤ q.num.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hq)
  have hden : 1 ≤ q.den := q.den_pos
  have h12 : ∀ b ∈ s2.atoms, b ∈ st.atoms ∨ ∀ (ρ : Values) (s : ℝ), b.toExpr.Regular ρ s :=
    fun b hb => (logFactors_atoms_regular false _ _
      (factorNat_spec 100000 2 _ le_rfl hden).2 h2 b hb).elim
      (logFactors_atoms_regular true _ _ (factorNat_spec 100000 2 _ le_rfl hnum).2 h1 b) Or.inr
  by_cases hneg : q < 0
  · simp only [hneg, ↓reduceIte] at h
    obtain ⟨i, s3, hi, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    intro b hb
    rcases (intern_spec hi).2.1 b hb with hb | hb
    · exact h12 b hb
    · subst hb
      exact Or.inr fun ρ s => ⟨trivial, Expr.logRegularAt_const.mpr (by simp [Expr.val])⟩
  · simp only [hneg, ↓reduceIte] at h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact h12

/-- A new atom, interned for `e`, whose expression is regular wherever `e` is. -/
theorem intern_atoms_regular {a : Atom} {f : ℕ → Expr} {e : Expr} {st st' : ConstState}
    {c : Expr} (ha : ∀ (ρ : Values) (s : ℝ), e.Regular ρ s → a.toExpr.Regular ρ s)
    (h : (do let i ← intern a; pure (f i) : ConstM Expr).run st = .ok (c, st')) :
    ∀ b ∈ st'.atoms, b ∈ st.atoms ∨ ∀ (ρ : Values) (s : ℝ), e.Regular ρ s →
      b.toExpr.Regular ρ s := by
  obtain ⟨i, s1, hi, h⟩ := run_bind_ok h
  simp [StateT.run_pure] at h
  obtain ⟨-, rfl⟩ := h
  exact fun b hb => ((intern_spec hi).2.1 b hb).imp id fun (h : b = a) => h ▸ ha

/-- **The atoms are regular** where the input of the constants pass is: each has an expression
regular wherever the expression it comes from is. -/
theorem constants_atoms_regular {L : ℕ} (hL : 0 < L) : ∀ (e : Expr) {st st' : ConstState}
    {c : Expr}, e.AtomFree → (constants L e).run st = .ok (c, st') →
    ∀ a ∈ st'.atoms, a ∈ st.atoms ∨ ∀ (ρ : Values) (s : ℝ), e.Regular ρ s →
      a.toExpr.Regular ρ s
  | .x, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun a ha => Or.inl ha
  | .num _, st, st', c, _, h => by
    simp [constants, StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun a ha => Or.inl ha
  | .atom _, _, _, _, he, _ => he.elim
  | .free _, st, st', c, _, h => by
    simp only [constants] at h
    exact intern_atoms_regular (fun _ _ _ => by simp [Atom.toExpr, Expr.Regular]) h
  | .I, st, st', c, _, h => by
    simp only [constants] at h
    exact intern_atoms_regular (fun _ _ _ => by simp [Atom.toExpr, Expr.Regular]) h
  | .pi, st, st', c, _, h => by
    simp only [constants] at h
    exact intern_atoms_regular (fun _ _ _ => by simp [Atom.toExpr, Expr.Regular]) h
  | .add a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    intro x hx
    rcases constants_atoms_regular hL b he.2 h2 x hx with hx | hx
    · exact (constants_atoms_regular hL a he.1 h1 x hx).imp id fun h ρ s hr => h ρ s hr.1
    · exact Or.inr fun ρ s hr => hx ρ s hr.2
  | .mul a b, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    obtain ⟨cb, s2, h2, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    intro x hx
    rcases constants_atoms_regular hL b he.2 h2 x hx with hx | hx
    · exact (constants_atoms_regular hL a he.1 h1 x hx).imp id fun h ρ s hr => h ρ s hr.1
    · exact Or.inr fun ρ s hr => hx ρ s hr.2
  | .neg a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun x hx => (constants_atoms_regular hL a he h1 x hx).imp id fun h ρ s hr => h ρ s hr
  | .inv a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun x hx => (constants_atoms_regular hL a he h1 x hx).imp id fun h ρ s hr => h ρ s hr.1
  | .pow a _, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    simp [StateT.run_pure] at h
    obtain ⟨-, rfl⟩ := h
    exact fun x hx => (constants_atoms_regular hL a he h1 x hx).imp id fun h ρ s hr => h ρ s hr.1
  | .exp a, st, st', c, he, h => by
    simp only [constants] at h
    cases hra : radicalOf a with
    | some p =>
      obtain ⟨q, β⟩ := p
      simp only [hra] at h
      obtain ⟨u, s1, hm, h⟩ := run_bind_ok h
      simp [StateT.run_modify] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨-, -, -, b4, -⟩ := radical_spec ⟨fun _ => 0, fun _ => 0⟩ (L := L) hra h
      exact fun x hx => (b4 x hx).imp id (·.2)
    | none =>
      simp only [hra] at h
      obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
      have ha := constants_atoms_regular hL a he h1
      have hs : ∀ x ∈ st'.atoms, x ∈ s1.atoms ∨ ∀ (ρ : Values) (s : ℝ), (Expr.exp a).Regular ρ s →
          x.toExpr.Regular ρ s := by
        by_cases hx : ca.hasX = true
        · simp only [hx, ↓reduceIte] at h
          obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
          simp [StateT.run_modify, StateT.run_pure] at hm h
          obtain ⟨-, rfl⟩ := hm
          obtain ⟨-, rfl⟩ := h
          exact fun x hx => Or.inl hx
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
          cases hr : ca.ratValue with
          | some q =>
            simp only [hr] at h
            obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
            simp [StateT.run_modify] at hm
            obtain ⟨-, rfl⟩ := hm
            by_cases hd : (q * L).den = 1
            · simp only [hd, beq_self_eq_true, ↓reduceIte] at h
              exact intern_atoms_regular (a := .ePow L) (st := { s1 with dens := q.den :: s1.dens })
                (fun ρ s _ => by simpa [Atom.toExpr, Expr.Regular] using Expr.regular_ofRat ρ _) h
            · simp only [show ((q * L).den == 1) = false from by simpa using hd,
                Bool.false_eq_true, ↓reduceIte] at h
              exact intern_atoms_regular (st := { s1 with dens := q.den :: s1.dens })
                (fun ρ s hr => by simpa [Atom.toExpr] using hr) h
          | none =>
            simp only [hr] at h
            by_cases hc : (!(summands true a).isEmpty &&
                (summands true a).all fun t => (logMultiple t).isSome) = true
            · simp only [hc, ↓reduceIte] at h
              obtain ⟨_, _, ht, _⟩ := run_bind_ok h
              cases ht
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
              exact intern_atoms_regular (fun ρ s hr => by simpa [Atom.toExpr] using hr) h
      intro x hx
      rcases hs x hx with hx | hx
      · exact (ha x hx).imp id fun h ρ s hr => h ρ s hr
      · exact Or.inr hx
  | .log a, st, st', c, he, h => by
    simp only [constants] at h
    obtain ⟨ca, s1, h1, h⟩ := run_bind_ok h
    have ha := constants_atoms_regular hL a he h1
    have hs : ∀ x ∈ st'.atoms, x ∈ s1.atoms ∨ ∀ (ρ : Values) (s : ℝ), (Expr.log a).Regular ρ s →
        x.toExpr.Regular ρ s := by
      by_cases hx : ca.hasX = true
      · simp only [hx, ↓reduceIte] at h
        obtain ⟨u, s2, hm, h⟩ := run_bind_ok h
        simp [StateT.run_modify, StateT.run_pure] at hm h
        obtain ⟨-, rfl⟩ := hm
        obtain ⟨-, rfl⟩ := h
        exact fun x hx => Or.inl hx
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨g, s2, hg, h⟩ := run_bind_ok h
        simp [StateT.run_get] at hg
        obtain ⟨rfl, rfl⟩ := hg
        cases hep : ePart s1.atoms ca with
        | some p =>
          obtain ⟨q, k⟩ := p
          simp only [hep] at h
          obtain ⟨u, s3, hu, h⟩ := run_bind_ok h
          simp [StateT.run_pure] at h
          obtain ⟨-, rfl⟩ := h
          exact fun x hx => (logRat_atoms_regular hu x hx).imp id fun h ρ s _ => h ρ s
        | none =>
          simp only [hep] at h
          exact intern_atoms_regular (fun ρ s hr => by simpa [Atom.toExpr] using hr) h
    intro x hx
    rcases hs x hx with hx | hx
    · exact (ha x hx).imp id fun h ρ s hr => h ρ s hr.1
    · exact Or.inr hx

/-- The atoms of `withAtoms` have expressions regular wherever the integrand is. -/
theorem withAtoms_atoms_regular {e e' : Expr} {st : ConstState} (he : e.AtomFree)
    (h : withAtoms e = .ok (e', st)) :
    ∀ a ∈ st.atoms, ∀ (ρ : Values) (s : ℝ), e.Regular ρ s → a.toExpr.Regular ρ s := by
  obtain ⟨c0, st0, R, h0, -, h⟩ := withAtoms_ok h
  have hd := (constants_spec ⟨fun _ => 0, fun _ => 0⟩ one_pos e he h0).1.dens
  have hL : 0 < st0.dens.foldl Nat.lcm 1 :=
    foldl_lcm_pos _ _ one_pos fun d hd' => (hd d hd').resolve_left (by simp)
  exact fun a ha => (constants_atoms_regular hL e he h a ha).resolve_left (by simp)

/-- The atoms `e^{1/L}` of `withAtoms` share one positive `L`. -/
theorem withAtoms_ePow {e e' : Expr} {st : ConstState} (he : e.AtomFree)
    (h : withAtoms e = .ok (e', st)) : ∃ L, 0 < L ∧ ∀ L', Atom.ePow L' ∈ st.atoms → L' = L := by
  obtain ⟨c0, st0, R, h0, -, h⟩ := withAtoms_ok h
  have hd := (constants_spec ⟨fun _ => 0, fun _ => 0⟩ one_pos e he h0).1.dens
  have hL : 0 < st0.dens.foldl Nat.lcm 1 :=
    foldl_lcm_pos _ _ one_pos fun d hd' => (hd d hd').resolve_left (by simp)
  exact ⟨_, hL, fun L' hL' =>
    ((constants_spec ⟨fun _ => 0, fun _ => 0⟩ hL e he h).1.ePow L' hL').resolve_left (by simp)⟩

end SympyProofs.Calculus.RischExpLogFrontend
