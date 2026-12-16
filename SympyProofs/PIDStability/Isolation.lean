import SympyProofs.PIDStability.Cast
import HexRealRootsTheory.Drivers
import HexRealRootsTheory.LiteralChain
import HexRealRootsTheory.MobiusCorrespond
import HexRealRootsTheory.SquareFreeCore

/-!
# Roots named by isolating intervals

On a nonzero squarefree polynomial, the intervals of `bisect` hold exactly the positive roots, in
increasing order, and their number is the number read from the Sturm chain. `gapSigns` gives the
sign of `r` between them.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

/-- The root of `c` in the interval `I`, if there is one. -/
noncomputable def rootIn (c : ZPoly) (I : DyadicInterval) : ℝ :=
  open Classical in
  if h : ∃ x, (toPolyℝ c).IsRoot x ∧ Literal.InInterval I x then h.choose else 0

/-- What an isolation of the positive roots means: every interval is to the right of zero and holds
one root, and every positive root is in some interval. -/
structure Isolates (c : ZPoly) (l : List DyadicInterval) : Prop where
  sorted : l.Pairwise fun I J => I.upper ≤ J.lower
  nonneg : ∀ I ∈ l, 0 ≤ I.lower
  unique : ∀ I ∈ l, ∃! x, (toPolyℝ c).IsRoot x ∧ Literal.InInterval I x
  complete : ∀ x, 0 < x → (toPolyℝ c).IsRoot x → ∃ I ∈ l, Literal.InInterval I x

/-- An interval with Sturm count zero holds no root. -/
theorem not_inInterval_of_sturmCount {c : ZPoly} (hdeg : 1 ≤ c.natDegree)
    (hc : ZPoly.SquareFreeRat c) {I : DyadicInterval} (h : ZPoly.sturmCount c I ≤ 0) {x : ℝ}
    (hx : (toPolyℝ c).IsRoot x) : ¬Literal.InInterval I x := by
  intro hI
  rw [sturmCount_eq_card_roots c hdeg hc] at h
  have h0 : toPolyℝ c ≠ 0 := by
    intro h0
    rw [← natDegree_cast c, h0, natDegree_zero] at hdeg
    omega
  have hcard := Multiset.card_eq_zero.mp (Nat.le_zero.mp (by exact_mod_cast h))
  exact Multiset.filter_eq_nil.mp hcard x ((mem_roots h0).mpr hx) hI

theorem bisect_spec {c : ZPoly} (hdeg : 1 ≤ c.natDegree) (hc : ZPoly.SquareFreeRat c) (n : ℕ)
    (I : DyadicInterval)
    (hw : Dyadic.toReal I.upper - Dyadic.toReal I.lower ≤ (2 : ℝ) ^ ((n : ℤ) - sepPrec c)) :
    let V := variationsAt (ZPoly.sturmChain c)
    let l := bisect (ZPoly.sturmChain c) n I (V I.lower) (V I.upper)
    l.length = V I.lower - V I.upper ∧ l.Pairwise (fun J K => J.upper ≤ K.lower) ∧
      (∀ J ∈ l, I.lower ≤ J.lower ∧ J.upper ≤ I.upper ∧ ZPoly.sturmCount c J = 1) ∧
      ∀ x, (toPolyℝ c).IsRoot x → Literal.InInterval I x → ∃ J ∈ l, Literal.InInterval J x := by
  intro V
  have hcount (J : DyadicInterval) : ZPoly.sturmCount c J = (V J.lower : ℤ) - V J.upper := by
    simp only [V, variationsAt_eq]
    rfl
  have empty {J : DyadicInterval} (h : V J.lower ≤ V J.upper) (x : ℝ)
      (hx : (toPolyℝ c).IsRoot x) : ¬Literal.InInterval J x :=
    not_inInterval_of_sturmCount hdeg hc (by rw [hcount]; omega) hx
  have single {J : DyadicInterval} (h : V J.lower = V J.upper + 1) :
      ZPoly.sturmCount c J = 1 := by rw [hcount]; omega
  induction n generalizing I with
  | zero =>
    have hle := sturmCount_le_one hdeg hc I (by simpa using hw)
    rw [hcount] at hle
    simp only [bisect]
    split_ifs with h
    · exact ⟨by simp; omega, by simp, by simp, fun x hx hI => absurd hI (empty h x hx)⟩
    · exact ⟨by simp; omega, by simp,
        by simpa using single (by omega), fun x _ hI => ⟨I, by simp, hI⟩⟩
  | succ n ih =>
    simp only [bisect]
    split_ifs with h h1
    · exact ⟨by simp; omega, by simp, by simp, fun x hx hI => absurd hI (empty h x hx)⟩
    · exact ⟨by simp; omega, by simp,
        by simpa using single h1, fun x _ hI => ⟨I, by simp, hI⟩⟩
    have hlm := lower_lt_midpoint I
    have hmu := midpoint_lt_upper I
    have hmid := toReal_midpoint I
    have hpow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - sepPrec c) = 2 * 2 ^ ((n : ℤ) - sepPrec c) := by
      rw [← zpow_one_add₀ two_ne_zero]
      congr 1
      push_cast
      ring
    rw [hpow] at hw
    obtain ⟨len₁, sort₁, mem₁, all₁⟩ := ih ⟨I.lower, I.midpoint, hlm⟩ (by dsimp only; linarith)
    obtain ⟨len₂, sort₂, mem₂, all₂⟩ := ih ⟨I.midpoint, I.upper, hmu⟩ (by dsimp only; linarith)
    have hV₁ : V I.midpoint ≤ V I.lower := by
      simpa only [V, variationsAt_eq] using sturmVarAt_le hdeg hc hlm
    have hV₂ : V I.upper ≤ V I.midpoint := by
      simpa only [V, variationsAt_eq] using sturmVarAt_le hdeg hc hmu
    refine ⟨?_, List.pairwise_append.mpr ⟨sort₁, sort₂, fun J hJ K hK => ?_⟩, fun J hJ => ?_,
      fun x hx hI => ?_⟩
    · rw [List.length_append, len₁, len₂]
      dsimp only
      omega
    · exact dle_trans (mem₁ J hJ).2.1 (mem₂ K hK).1
    · rcases List.mem_append.mp hJ with hJ | hJ
      · exact ⟨(mem₁ J hJ).1, dle_trans (mem₁ J hJ).2.1 (dle_of_lt hmu), (mem₁ J hJ).2.2⟩
      · exact ⟨dle_trans (dle_of_lt hlm) (mem₂ J hJ).1, (mem₂ J hJ).2⟩
    · rcases le_or_gt x (Dyadic.toReal I.midpoint) with hxm | hxm
      · obtain ⟨J, hJ, h⟩ := all₁ x hx ⟨hI.1, hxm⟩
        exact ⟨J, List.mem_append_left _ hJ, h⟩
      · obtain ⟨J, hJ, h⟩ := all₂ x hx ⟨hxm, hI.2⟩
        exact ⟨J, List.mem_append_right _ hJ, h⟩

private theorem sum_half_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - i) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih]
    ring

/-- Fujiwara's bound on the roots, for coefficients measured by powers of `K`. -/
theorem lt_of_isRoot {p : ℝ[X]} (hp : p ≠ 0) {K : ℝ} (hK : 0 < K)
    (h : ∀ i < p.natDegree, |p.coeff i| ≤ |p.leadingCoeff| * K ^ (p.natDegree - i)) {x : ℝ}
    (hx : p.IsRoot x) : x < 2 * K := by
  by_contra! hle
  have hx0 : 0 < x := by linarith
  set n := p.natDegree
  have hlead : 0 < |p.leadingCoeff| * x ^ n :=
    mul_pos (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_pos hx0 n)
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      |p.coeff i * x ^ i| ≤ |p.leadingCoeff| * x ^ n * (1 / 2) ^ (n - i) := by
    have hin := Finset.mem_range.mp hi
    calc |p.coeff i * x ^ i| = |p.coeff i| * x ^ i := by rw [abs_mul, abs_of_pos (pow_pos hx0 i)]
      _ ≤ |p.leadingCoeff| * (x / 2) ^ (n - i) * x ^ i := by
        have hKx : K ≤ x / 2 := by linarith
        refine mul_le_mul_of_nonneg_right ((h i hin).trans ?_) (pow_pos hx0 i).le
        gcongr
      _ = |p.leadingCoeff| * x ^ n * (1 / 2) ^ (n - i) := by
        rw [div_eq_mul_one_div, mul_pow, ← Nat.sub_add_cancel hin.le, pow_add,
          Nat.add_sub_cancel]
        ring
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum, sum_half_pow] at hsum
  rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ] at hx
  rw [eq_neg_of_add_eq_zero_left hx, abs_neg, abs_mul, abs_of_pos (pow_pos hx0 _)] at hsum
  have hhalf : (0 : ℝ) < (1 / 2) ^ n := by positivity
  exact absurd hsum (not_le.mpr (mul_lt_of_lt_one_right hlead (by linarith)))

theorem lt_of_isRoot_cast {c : ZPoly} (hc : toPolyℝ c ≠ 0) {x : ℝ} (hx : (toPolyℝ c).IsRoot x) :
    x < 2 ^ (boundExponent c + 1) := by
  rw [pow_succ']
  refine lt_of_isRoot hc (by positivity) (fun i hi => ?_) hx
  rw [natDegree_cast] at hi ⊢
  have hlead := leadingCoeff_toPolyℝ c
  have hl0 : c.leadingCoeff.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, Int.cast_zero, leadingCoeff_eq_zero] at hlead
    exact hc hlead
  rw [hlead, coeff_toPolyℝ, ← pow_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.abs_eq_natAbs]
  norm_cast
  by_cases ha : (c.coeff i).natAbs = 0
  · rw [ha]
    exact Nat.zero_le _
  have hk := Finset.le_sup (f := fun i =>
    let a := (c.coeff i).natAbs
    if a = 0 then 0 else (a.log2 + 1 - c.leadingCoeff.natAbs.log2) ⌈/⌉ (c.natDegree - i))
    (Finset.mem_range.mpr hi)
  change _ ≤ boundExponent c at hk
  simp only [ha, ite_false] at hk
  rw [ceilDiv_le_iff_le_mul (by omega)] at hk
  calc (c.coeff i).natAbs ≤ 2 ^ ((c.coeff i).natAbs.log2 + 1) := Nat.lt_log2_self.le
    _ ≤ 2 ^ (c.leadingCoeff.natAbs.log2 + boundExponent c * (c.natDegree - i)) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [mul_comm] at hk
      omega
    _ = 2 ^ c.leadingCoeff.natAbs.log2 * 2 ^ (boundExponent c * (c.natDegree - i)) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hl0)

/-- Bisection of the positive range isolates the positive roots, and their number is the difference
of the sign variations at its ends. -/
theorem bisect_sound {c : ZPoly} (h0 : c ≠ 0) (hc : ZPoly.SquareFreeRat c) :
    let V := variationsAt (ZPoly.sturmChain c)
    let I := positiveRange c
    let l := bisect (ZPoly.sturmChain c) (searchDepth c) I (V I.lower) (V I.upper)
    Isolates c l ∧ l.length = V I.lower - V I.upper := by
  intro V I l
  have h0' : toPolyℝ c ≠ 0 := fun h => h0 (toPolyℝ_eq_zero_iff.mp h)
  by_cases hdeg : 1 ≤ c.natDegree
  · have hI0 : Dyadic.toReal I.lower = 0 := by simp [I, positiveRange]
    have hI1 : Dyadic.toReal I.upper = 2 ^ (boundExponent c + 1) := by
      rw [show I.upper = twoPow ((boundExponent c + 1 : ℕ) : ℤ) from rfl, toReal_twoPow,
        zpow_natCast]
    obtain ⟨len, sort, mem, all⟩ := bisect_spec hdeg hc (searchDepth c) I (by
      rw [hI0, hI1, sub_zero, searchDepth, Nat.cast_add, add_sub_cancel_left, zpow_natCast])
    refine ⟨⟨sort, fun J hJ => (mem J hJ).1, fun J hJ => ?_, fun x hx hroot => ?_⟩, len⟩
    · exact Hex.RealRootIsolation.exists_unique_root hc ⟨J, (mem J hJ).2.2⟩
    · exact all x hroot ⟨by rwa [hI0], hI1 ▸ (lt_of_isRoot_cast h0' hroot).le⟩
  · -- a constant has an empty chain and no roots
    have hd : c.natDegree = 0 := by omega
    have hV (x : Dyadic) : V x = 0 := by
      have hchain : ZPoly.sturmChain c = #[] := by
        rw [DensePoly.natDegree_eq_degree?_getD] at hd
        unfold ZPoly.sturmChain
        rcases h : c.degree? with _ | _ | d
        · rfl
        · rfl
        · simp [h] at hd
      simp only [V, hchain]
      rfl
    have hl : l = [] := by
      simp only [l, hV]
      cases searchDepth c <;> simp [bisect]
    rw [hl, hV, hV]
    refine ⟨⟨by simp, by simp, by simp, fun x _ hx => ?_⟩, rfl⟩
    rw [← natDegree_cast] at hd
    rw [eq_C_of_natDegree_eq_zero hd, IsRoot, eval_C] at hx
    exact absurd (by rw [eq_C_of_natDegree_eq_zero hd, hx, C_0]) h0'

namespace Isolates
variable {c : ZPoly} {l : List DyadicInterval} (H : Isolates c l)
include H

/-- The polynomial and an interval name the root in the interval. -/
theorem named (I : DyadicInterval) (hI : I ∈ l) : RealRoot.Named ⟨c, I⟩ := H.unique I hI

theorem rootIn_spec {I : DyadicInterval} (hI : I ∈ l) :
    (toPolyℝ c).IsRoot (rootIn c I) ∧ Literal.InInterval I (rootIn c I) := by
  have h := (H.unique I hI).exists
  rw [rootIn, dite_eq_left h]
  exact h.choose_spec

theorem eq_rootIn {I : DyadicInterval} (hI : I ∈ l) {x : ℝ} (hx : (toPolyℝ c).IsRoot x)
    (hx' : Literal.InInterval I x) : x = rootIn c I :=
  (H.unique I hI).unique ⟨hx, hx'⟩ (H.rootIn_spec hI)

end Isolates

/-- `signAfter` is the sign of the polynomial on some interval that starts at the given point. -/
theorem sgn_signAfter (x : Dyadic) (n : ℕ) {r : ZPoly} (hn : (toPolyℝ r).natDegree ≤ n) :
    ∃ b, Dyadic.toReal x < b ∧
      ∀ t, Dyadic.toReal x < t → t < b → sgn ((toPolyℝ r).eval t) = signAfter x n r := by
  induction n generalizing r with
  | zero =>
    refine ⟨Dyadic.toReal x + 1, by linarith, fun t _ _ => ?_⟩
    rw [signAfter, signAt_toRat, eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hn), eval_C, eval_C]
  | succ n ih =>
    simp only [signAfter, signAt_toRat]
    split_ifs with h
    · have h0 : (toPolyℝ r).eval (Dyadic.toReal x) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [sgn_neg h'] at h
          omega
        · rw [sgn_pos h'] at h
          omega
      obtain ⟨b, hb, hsign⟩ := ih (r := DensePoly.derivative r) (by
        rw [toPolyℝ_derivative]
        exact (natDegree_derivative_le _).trans (by omega))
      refine ⟨b, hb, fun t hxt htb => ?_⟩
      -- the mean value theorem turns the sign of the derivative into the sign of `r`
      obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope (fun t => (toPolyℝ r).eval t) hxt
        (toPolyℝ r).continuous.continuousOn (toPolyℝ r).differentiable.differentiableOn
      have hpos : 0 < t - Dyadic.toReal x := by linarith
      rw [Polynomial.deriv, h0, sub_zero, eq_div_iff hpos.ne'] at hslope
      rw [← hslope, sgn_mul, sgn_pos hpos, mul_one, ← hsign s hs.1 (hs.2.trans htb),
        toPolyℝ_derivative]
    · have hne : (toPolyℝ r).eval (Dyadic.toReal x) ≠ 0 := fun h' => h (by rw [h']; simp [sgn])
      rcases lt_or_gt_of_ne hne with h' | h'
      · obtain ⟨b, hb, hlt⟩ := (nhdsGT_basis _).eventually_iff.mp
          (nhdsWithin_le_nhds ((toPolyℝ r).continuous.continuousAt.eventually_lt_const h'))
        exact ⟨b, hb, fun t h1 h2 => by rw [sgn_neg h', sgn_neg (hlt ⟨h1, h2⟩)]⟩
      · obtain ⟨b, hb, hlt⟩ := (nhdsGT_basis _).eventually_iff.mp
          (nhdsWithin_le_nhds ((toPolyℝ r).continuous.continuousAt.eventually_const_lt h'))
        exact ⟨b, hb, fun t h1 h2 => by rw [sgn_pos h', sgn_pos (hlt ⟨h1, h2⟩)]⟩

theorem abs_signAt_le (r : ZPoly) (x : ℚ) : |signAt r x| ≤ 1 := by
  rw [signAt]
  rcases Int.sign_trichotomy (scaledEval r x.num x.den) with h | h | h <;>
    simp [h]

theorem abs_signAfter_le (x : Dyadic) (n : ℕ) (r : ZPoly) : |signAfter x n r| ≤ 1 := by
  induction n generalizing r with
  | zero => exact abs_signAt_le _ _
  | succ n ih =>
    simp only [signAfter]
    split_ifs
    exacts [ih _, abs_signAt_le _ _]

theorem abs_gapSigns_le (r : ZPoly) (last : Dyadic) (l : List DyadicInterval) :
    ∀ e ∈ gapSigns r last l, |e| ≤ 1 := by
  induction l generalizing last with
  | nil => simpa [gapSigns] using abs_signAt_le _ _
  | cons I l ih =>
    simpa [gapSigns] using ⟨abs_signAfter_le _ _ _, ih _⟩

theorem gaps_gapSigns {c r : ZPoly} {l : List DyadicInterval}
    (hspec : ∀ I ∈ l, Literal.InInterval I (rootIn c I))
    (hsort : l.Pairwise fun I J => I.upper ≤ J.lower) (last : Dyadic)
    (hlast : ∀ I ∈ l, last ≤ I.lower) (a : ℝ) (ha : a ≤ Dyadic.toReal last) :
    Gaps (toPolyℝ r) a (l.map (rootIn c)) (gapSigns r last l) := by
  induction l generalizing last a with
  | nil =>
    refine ⟨Dyadic.toReal (last + Dyadic.ofInt 1), ?_, ?_⟩
    · rw [toReal_add, toReal_ofInt]
      push_cast
      linarith
    · rw [gapSigns, signAt_toRat]
  | cons I l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hI := hspec I (by simp)
    obtain ⟨b, hb, hsign⟩ := sgn_signAfter I.lower r.natDegree (natDegree_cast r).le
    obtain ⟨t, hlt, htb⟩ := exists_between (lt_min hb hI.1)
    refine ⟨t, (ha.trans (toReal_le_toReal (hlast I (by simp)))).trans_lt hlt,
      htb.trans_le (min_le_right _ _), gapSigns r I.upper l, ?_, ?_⟩
    · rw [gapSigns, hsign t hlt (htb.trans_le (min_le_left _ _))]
    · exact ih (fun J hJ => hspec J (by simp [hJ])) hs.2 I.upper hs.1 _ hI.2

theorem isRoot_squareFreeCore {r : ZPoly} (hr : toPolyℝ r ≠ 0) (x : ℝ) :
    (toPolyℝ (ZPoly.squareFreeCore r)).IsRoot x ↔ (toPolyℝ r).eval x = 0 := by
  have h := aevalIff_squareFreeCore (fun h => hr (toPolyℝ_eq_zero_iff.mpr h)) x
  rwa [aeval_eq_eval_toPolyℝ, aeval_eq_eval_toPolyℝ] at h

/-- `squareFreePart` gives a squarefree polynomial with the same roots, and its Sturm chain. -/
theorem squareFreePart_spec {r : ZPoly} (hr : toPolyℝ r ≠ 0) :
    let p := squareFreePart r
    p.1 ≠ 0 ∧ ZPoly.SquareFreeRat p.1 ∧ p.2 = ZPoly.sturmChain p.1 ∧
      ∀ x, (toPolyℝ p.1).IsRoot x ↔ (toPolyℝ r).eval x = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (toPolyℝ_eq_zero_iff.mpr h)
  simp only [squareFreePart]
  split_ifs with h
  · obtain ⟨e, he⟩ : ∃ e : ℤ, toPolyℝ r =
        C (e : ℝ) * toPolyℝ (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart r)) := by
      obtain ⟨e, he⟩ := exists_scale_primitivePart r
      exact ⟨e, by rw [← toPolyℝ_scale, ← he]⟩
    rw [he] at hr
    refine ⟨fun h0 => right_ne_zero_of_mul hr (toPolyℝ_eq_zero_iff.mpr h0),
      squareFreeRat_of_hasSquarefreeSturmChain _ h, rfl, fun x => ?_⟩
    have he0 : (e : ℝ) ≠ 0 := fun h0 => left_ne_zero_of_mul hr (by rw [h0, C_0])
    rw [he, eval_mul, eval_C, mul_eq_zero, or_iff_right he0, IsRoot]
  · exact ⟨ZPoly.squareFreeCore_ne_zero r hr0, ZPoly.squareFreeRat_squareFreeCore r hr0, rfl,
      isRoot_squareFreeCore hr⟩

/-- The intervals of an isolation of the squarefree part name the positive roots of `r`. -/
theorem positive_roots {r core : ZPoly}
    (hcore : ∀ x, (toPolyℝ core).IsRoot x ↔ (toPolyℝ r).eval x = 0) {l : List DyadicInterval}
    (H : Isolates core l) :
    let roots := l.map (rootIn core)
    (0 :: roots).Pairwise (· < ·) ∧ (∀ u ∈ roots, (toPolyℝ r).eval u = 0) ∧
      (∀ x, 0 < x → (toPolyℝ r).eval x = 0 → x ∈ roots) ∧
      Gaps (toPolyℝ r) 0 roots (gapSigns r 0 l) := by
  intro roots
  have hspec (I : DyadicInterval) (hI : I ∈ l) := H.rootIn_spec hI
  have hgt (I : DyadicInterval) (hI : I ∈ l) : 0 < rootIn core I := by
    have h0 : 0 ≤ Dyadic.toReal I.lower := by simpa using toReal_le_toReal (H.nonneg I hI)
    exact h0.trans_lt (hspec I hI).2.1
  refine ⟨List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hu
    exact hgt I hI
  · rw [List.pairwise_map]
    refine H.sorted.imp_of_mem fun hI hJ hIJ => ?_
    exact ((hspec _ hI).2.2.trans (toReal_le_toReal hIJ)).trans_lt (hspec _ hJ).2.1
  · intro u hu
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hu
    exact (hcore _).mp (hspec I hI).1
  · intro x hx hx0
    have hxr := (hcore x).mpr hx0
    obtain ⟨I, hI, hxI⟩ := H.complete x hx hxr
    exact List.mem_map.mpr ⟨I, hI, (H.eq_rootIn hI hxr hxI).symm⟩
  · exact gaps_gapSigns (fun I hI => (hspec I hI).2) H.sorted 0 H.nonneg 0 (by simp)

/-- Descartes' rule of signs bounds the number of isolated roots. -/
theorem Isolates.length_le_descartesVar {r core : ZPoly} (hr : toPolyℝ r ≠ 0)
    (hcore : ∀ x, (toPolyℝ core).IsRoot x ↔ (toPolyℝ r).eval x = 0) {l : List DyadicInterval}
    (H : Isolates core l) : l.length ≤ descartesVar r := by
  obtain ⟨hsort, hroot, -, -⟩ := positive_roots hcore H
  obtain ⟨hpos, hsort⟩ := List.pairwise_cons.mp hsort
  rw [descartesVar_eq_signVariations, ← List.length_map (rootIn core)]
  refine le_trans ?_ (roots_countP_pos_le_signVariations _)
  rw [Multiset.countP_eq_card_filter, ← Multiset.coe_card]
  refine Multiset.card_le_card ((Multiset.le_iff_subset ?_).mpr fun u hu => ?_)
  · exact Multiset.coe_nodup.mpr (hsort.imp ne_of_lt)
  · have hu := Multiset.mem_coe.mp hu
    exact Multiset.mem_filter.mpr ⟨(mem_roots hr).mpr (hroot u hu), hpos u hu⟩

end PIDStability
