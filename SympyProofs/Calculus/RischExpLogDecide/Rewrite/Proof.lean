module

public import SympyProofs.Calculus.RischExpLogDecide.Rewrite.Program
public import SympyProofs.Calculus.RischExpLogDecide.Interval.Proof

/-! The values and regular points of rewritten expressions. A law `l = r` between constants holds
when its sides have equal values and `r` is regular (`LawHolds`); rewriting by such laws keeps
values and regular points. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology

/-- A function `ℝ → ℂ` with nonzero values where its principal logarithm is regular. -/
theorem LogRegularAt.ne_zero {f : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t) : f t ≠ 0 := by
  rcases h with h | h
  · exact Complex.slitPlane_ne_zero h
  · intro h0
    have := h.self_of_nhds.2
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this

/-- The principal logarithm of a constant function is regular everywhere if it is somewhere. -/
theorem LogRegularAt.of_const {f : ℝ → ℂ} {t s : ℝ} (hf : ∀ a b, f a = f b)
    (h : LogRegularAt f t) : LogRegularAt f s := by
  rcases h with h | h
  · exact Or.inl (hf s t ▸ h)
  · exact Or.inr (Eventually.of_forall fun u => hf u t ▸ h.self_of_nhds)

/-- The principal logarithm of a nonzero rational constant is regular. -/
theorem logRegularAt_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : LogRegularAt (fun _ => (q : ℂ)) s := by
  rcases lt_or_gt_of_ne hq with h | h
  · refine Or.inr (Eventually.of_forall fun _ => ⟨?_, ?_⟩)
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_im]
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_re]; exact_mod_cast h
  · refine Or.inl ?_
    rw [← Complex.ofReal_ratCast]
    exact Complex.ofReal_mem_slitPlane.2 (by exact_mod_cast h)

namespace Expr

/-- A constant is regular everywhere if it is somewhere. -/
theorem Regular.of_hasX : ∀ (e : Expr), e.hasX = false → ∀ {t s : ℝ}, e.Regular t → e.Regular s
  | .x, h, _, _, _ => by simp [hasX] at h
  | .rat _, _, _, _, _ => trivial
  | .I, _, _, _, _ => trivial
  | .pi, _, _, _, _ => trivial
  | .add a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .mul a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .neg a, h, _, _, hr => Regular.of_hasX a h hr
  | .inv a, h, t, s, hr => ⟨Regular.of_hasX a h hr.1, val_eq_of_hasX a h s t ▸ hr.2⟩
  | .pow a _, h, t, s, hr =>
    ⟨Regular.of_hasX a h hr.1, fun hk => val_eq_of_hasX a h s t ▸ hr.2 hk⟩
  | .exp a, h, _, _, hr => Regular.of_hasX a h hr
  | .log a, h, _, _, hr =>
    ⟨Regular.of_hasX a h hr.1, hr.2.of_const (val_eq_of_hasX a h)⟩

theorem regular_log_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : (Expr.log (.rat q)).Regular s :=
  ⟨trivial, logRegularAt_rat hq s⟩

theorem regular_logNegOne (s : ℝ) : logNegOne.Regular s := regular_log_rat (by norm_num) s

@[simp] theorem val_logNegOne (s : ℝ) : logNegOne.val s = Real.pi * Complex.I := by
  simp [logNegOne, val, Complex.log_neg_one]

theorem val_addE (a b : Expr) (s : ℝ) : (addE a b).val s = a.val s + b.val s := by
  unfold addE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_addE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (addE a b).Regular s := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem hasX_addE {a b : Expr} (ha : a.hasX = false) (hb : b.hasX = false) :
    (addE a b).hasX = false := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · simp [hasX, ha, hb]

theorem val_mulE (a b : Expr) (s : ℝ) : (mulE a b).val s = a.val s * b.val s := by
  unfold mulE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_mulE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (mulE a b).Regular s := by
  unfold mulE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem val_scaleE (q : ℚ) (a : Expr) (s : ℝ) : (scaleE q a).val s = q * a.val s := by
  unfold scaleE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · split
    · simp [val]
    · split_ifs with h
      · simp only [val, ← mul_assoc]
        rw [← Rat.cast_mul, h, Rat.cast_one, one_mul]
      · simp [val, mul_assoc]
    · rfl

theorem regular_scaleE {q : ℚ} {a : Expr} {s : ℝ} (ha : a.Regular s) : (scaleE q a).Regular s := by
  unfold scaleE
  split_ifs
  · trivial
  · exact ha
  · split
    · trivial
    · split_ifs
      · exact ha.2
      · exact ⟨trivial, ha.2⟩
    · exact ⟨trivial, ha⟩

theorem hasX_scaleE {q : ℚ} {a : Expr} (ha : a.hasX = false) : (scaleE q a).hasX = false := by
  unfold scaleE
  split_ifs
  · rfl
  · exact ha
  · split
    · rfl
    · split_ifs
      · simpa [hasX] using ha
      · simpa [hasX] using ha
    · simp [hasX, ha]

theorem val_powE (a : Expr) (k : ℤ) (s : ℝ) : (powE a k).val s = a.val s ^ k := by
  unfold powE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · rfl

theorem regular_powE {a : Expr} {k : ℤ} {s : ℝ} (ha : a.Regular s) (h0 : a.val s ≠ 0) :
    (powE a k).Regular s := by
  unfold powE
  split_ifs
  · trivial
  · exact ha
  · exact ⟨ha, fun _ => h0⟩

theorem val_sumE (es : List Expr) (s : ℝ) : (sumE es).val s = (es.map fun e => e.val s).sum := by
  induction es with
  | nil => simp [sumE, val]
  | cons e es ih =>
    simp only [sumE, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [val_addE, ih]

theorem regular_sumE {es : List Expr} {s : ℝ} (h : ∀ e ∈ es, e.Regular s) :
    (sumE es).Regular s := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact regular_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem hasX_sumE {es : List Expr} (h : ∀ e ∈ es, e.hasX = false) : (sumE es).hasX = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact hasX_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem val_prodPow (fs : List (Expr × ℤ)) (s : ℝ) :
    (prodPow fs).val s = (fs.map fun f => f.1.val s ^ f.2).prod := by
  induction fs with
  | nil => simp [prodPow, val]
  | cons f fs ih =>
    simp only [prodPow, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [val_mulE, val_powE, ih]

theorem regular_prodPow {fs : List (Expr × ℤ)} {s : ℝ}
    (h : ∀ f ∈ fs, f.1.Regular s ∧ f.1.val s ≠ 0) : (prodPow fs).Regular s := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    exact regular_mulE (regular_powE hf.1 hf.2)
      (ih fun f' hf' => h f' (List.mem_cons_of_mem f hf'))

/-- Replacing a constant by one of equal value keeps the value. -/
theorem val_subst {l r : Expr} (h : ∀ s, l.val s = r.val s) :
    ∀ (e : Expr) (s : ℝ), (subst l r e).val s = e.val s := by
  intro e s
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs with he <;> [rw [he, h]; rfl]
  | add a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | mul a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, ih]

/-- Replacing a constant by one of equal value that is regular keeps regular points. -/
theorem regular_subst {l r : Expr} (h : ∀ s, l.val s = r.val s) (hr : ∀ s, r.Regular s) :
    ∀ (e : Expr) {s : ℝ}, e.Regular s → (subst l r e).Regular s := by
  intro e s he
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs <;> [exact hr s; exact he]
  | add a b iha ihb =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨iha he.1, ihb he.2⟩
  | mul a b iha ihb =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ih he
  | inv a ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨ih he.1, by rw [val_subst h]; exact he.2⟩
  | pow a k ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨ih he.1, by rw [val_subst h]; exact he.2⟩
  | log a ih =>
    unfold subst; split_ifs
    · exact hr s
    · refine ⟨ih he.1, ?_⟩
      have hv : (subst l r a).val = a.val := funext (val_subst h a)
      rw [hv]
      exact he.2

/-- `I^{2j} = (−1)ʲ`, as a sign. -/
theorem I_zpow_even {d : ℤ} (h : d % 2 = 0) :
    Complex.I ^ d = (((if d / 2 % 2 = 0 then 1 else -1 : ℚ)) : ℂ) := by
  have hd : d = 2 * (d / 2) := by omega
  rw [hd, zpow_mul, zpow_two, Complex.I_mul_I, Int.mul_ediv_cancel_left _ two_ne_zero]
  split_ifs with h2
  · simpa using (Int.even_iff.2 h2).neg_one_zpow
  · simpa using (Int.odd_iff.2 (by omega)).neg_one_zpow

theorem val_pairOf (c : Expr × ℤ × ℤ) (s : ℝ) :
    (collectIPi.pairOf c).val s = c.1.val s * Complex.I ^ c.2.1 * (Real.pi : ℂ) ^ c.2.2 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsplit : Complex.I ^ c.2.1 = Complex.I ^ (c.2.1 - c.2.2) * Complex.I ^ c.2.2 := by
    rw [← zpow_add₀ hI, sub_add_cancel]
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    simp only [val_mulE, val_scaleE, val_powE, val_logNegOne, hsplit, I_zpow_even h1, mul_zpow]
    ring
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    simp only [val_mulE, val_powE, val, h2, zpow_zero, mul_one]
  rw [ite_eq_right h2]
  simp only [val_mulE, val_powE, val_logNegOne, val, hsplit, mul_zpow]
  ring

theorem regular_pairOf {c : Expr × ℤ × ℤ} {t : ℝ} (h : c.1.Regular t) :
    (collectIPi.pairOf c).Regular t := by
  have hl := regular_powE (k := c.2.2) (regular_logNegOne t)
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    exact regular_mulE (regular_scaleE h) hl
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    exact regular_mulE h (regular_powE trivial (by simp [val, Real.pi_ne_zero]))
  rw [ite_eq_right h2]
  exact regular_mulE (regular_mulE h (regular_powE trivial Complex.I_ne_zero)) hl

/-- `e = r · Iᵃ · πᵇ` for `(r, a, b) = collectIPi e`. -/
theorem val_collectIPi : ∀ (e : Expr) (s : ℝ),
    e.collectIPi.1.val s * Complex.I ^ e.collectIPi.2.1 * (Real.pi : ℂ) ^ e.collectIPi.2.2 =
      e.val s
  | .x, _ => by simp [collectIPi]
  | .rat _, _ => by simp [collectIPi]
  | .I, _ => by simp [collectIPi, val]
  | .pi, _ => by simp [collectIPi, val]
  | .mul a b, s => by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [collectIPi, val, val_mulE, ← val_collectIPi a s, ← val_collectIPi b s,
      zpow_add₀ hI, zpow_add₀ hpi]
    ring
  | .pow a k, s => by
    simp only [collectIPi]
    split_ifs with h1
    · simp [val, ← val_collectIPi a s, h1, zpow_mul, mul_zpow]
    · simp only [val, ← val_collectIPi a s, zpow_mul, mul_zpow]
  | .inv a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s, zpow_neg, mul_inv]
  | .neg a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s]
    ring
  | .add a b, s => by
    simp [collectIPi, val, val_pairOf, val_collectIPi a s, val_collectIPi b s]
  | .exp a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]
  | .log a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]

/-- `pairIPi` keeps the value. -/
theorem val_pairIPi (e : Expr) (s : ℝ) : e.pairIPi.val s = e.val s := by
  unfold pairIPi
  split_ifs
  · rw [val_pairOf, val_collectIPi]
  · rfl

/-- The rest of `collectIPi` is regular where `e` is. -/
theorem regular_collectIPi : ∀ (e : Expr) {t : ℝ}, e.Regular t → e.collectIPi.1.Regular t
  | .x, _, h => h
  | .rat _, _, h => h
  | .I, _, _ => trivial
  | .pi, _, _ => trivial
  | .mul a b, _, h => regular_mulE (regular_collectIPi a h.1) (regular_collectIPi b h.2)
  | .pow a k, t, h => by
    simp only [collectIPi]
    split_ifs
    · trivial
    · exact ⟨regular_collectIPi a h.1, fun hk hz => h.2 hk (by
        rw [← val_collectIPi a t]; simp [hz])⟩
  | .inv a, t, h => ⟨regular_collectIPi a h.1, fun hz => h.2 (by
      rw [← val_collectIPi a t]; simp [hz])⟩
  | .neg a, _, h => regular_collectIPi a h
  | .add a b, _, h =>
    ⟨regular_pairOf (regular_collectIPi a h.1), regular_pairOf (regular_collectIPi b h.2)⟩
  | .exp a, _, h => regular_pairOf (regular_collectIPi a h)
  | .log a, _, h => ⟨regular_pairOf (regular_collectIPi a h.1), h.2.congr
      (Filter.Eventually.of_forall fun s => by
        simp only [val_pairOf, val_collectIPi])⟩

/-- `pairIPi` keeps regular points. -/
theorem regular_pairIPi {e : Expr} {t : ℝ} (h : e.Regular t) : e.pairIPi.Regular t := by
  unfold pairIPi
  split_ifs
  · exact regular_pairOf (regular_collectIPi e h)
  · exact h

end Expr

/-- A law `l = r` between constants: at every point, the sides have equal values and `r` is
regular. -/
def LawHolds (l : Expr × Expr) : Prop := ∀ s, l.1.val s = l.2.val s ∧ l.2.Regular s

namespace Expr

theorem val_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (e : Expr) (s : ℝ) :
    (rewriteC ls e).val s = e.val s := by
  have key : ∀ {e : Expr} {l : Expr × Expr}, (ls.find? fun l => l.1 = e) = some l →
      l.2.val s = e.val s := fun {e l} h => by
    have h1 := List.find?_some h
    rw [← (hl l (List.mem_of_find?_eq_some h) s).1, of_decide_eq_true h1]
  induction e with
  | x | rat | I | pi =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs <;> rfl
  | add a b iha ihb | mul a b iha ihb =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · rfl
      · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · rfl
      · simp only [val, ih]

theorem regular_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) {e : Expr} {s : ℝ}
    (he : e.Regular s) : (rewriteC ls e).Regular s := by
  have key : ∀ {e : Expr} {l : Expr × Expr}, (ls.find? fun l => l.1 = e) = some l →
      l.2.Regular s := fun {e l} h => (hl l (List.mem_of_find?_eq_some h) s).2
  induction e with
  | x | rat | I | pi =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs <;> exact he
  | add a b iha ihb | mul a b iha ihb =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ih he
  | inv a ih | pow a k ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ⟨ih he.1, by rw [val_rewriteC hl]; exact he.2⟩
  | log a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · refine ⟨ih he.1, ?_⟩
        have hv : (rewriteC ls a).val = a.val := funext (val_rewriteC hl a)
        rw [hv]
        exact he.2

/-- An algebraic number by its form is a constant. -/
theorem hasX_of_isAlg (e : Expr) (h : e.isAlg = true) : e.hasX = false := by
  fun_induction Expr.isAlg e with
  | case1 | case2 => rfl
  | case3 a b iha ihb | case4 a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    simp [hasX, iha h.1, ihb h.2]
  | case5 a ih | case6 a ih | case7 a k ih => simpa [hasX] using ih h
  | case8 q a ih => simpa [hasX] using ih h
  | case9 => cases h

theorem isAlg_of_isKey {e : Expr} (h : e.isKey = true) : e.isAlg = true := by
  unfold isKey at h
  split at h
  · rfl
  · exact h
  · cases h

theorem val_rewrite {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (e : Expr) (s : ℝ) :
    (rewrite ls e).val s = e.val s := by
  induction ls generalizing e with
  | nil => rfl
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    rw [ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl')),
      val_subst (fun s => (hl l List.mem_cons_self s).1)]

theorem regular_rewrite {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) {e : Expr} {s : ℝ}
    (he : e.Regular s) : (rewrite ls e).Regular s := by
  induction ls generalizing e with
  | nil => exact he
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    exact ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl'))
      (regular_subst (fun s => (hl l List.mem_cons_self s).1)
        (fun s => (hl l List.mem_cons_self s).2) e he)

/-- The logarithm of a constant that is not `0` is regular. -/
theorem regular_log_const {a : Expr} (hx : a.hasX = false) (h0 : ∀ s, a.val s ≠ 0)
    (hr : ∀ s, a.Regular s) (s : ℝ) : (Expr.log a).Regular s := by
  refine ⟨hr s, ?_⟩
  by_cases h : a.val s ∈ Complex.slitPlane
  · exact Or.inl h
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine Or.inr (Filter.Eventually.of_forall fun t => ?_)
    rw [val_eq_of_hasX a hx t s]
    refine ⟨h.2, lt_of_le_of_ne h.1 fun hre => h0 s (Complex.ext hre h.2)⟩

end Expr

end SympyProofs.Calculus.RischExpLogDecide
