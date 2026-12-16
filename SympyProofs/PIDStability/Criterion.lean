import SympyProofs.PIDStability.Index
import SympyProofs.RouthHurwitz.Table.Invariant

/-!
# Stability as signs at fixed points

The criterion behind the program, for an arbitrary real polynomial `δ` and a multiplier `c` without
roots on the imaginary axis. The points `us` are the positive roots of the imaginary part of `δ c`.
-/

namespace PIDStability
open Polynomial RouthHurwitz

/-- `p` as a complex polynomial. -/
noncomputable abbrev toComplex (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

theorem toComplex_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : toComplex p ≠ 0 :=
  (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp

theorem HurwitzStable.ne_zero {p : ℝ[X]} (h : HurwitzStable p) : p ≠ 0 := by
  rintro rfl
  simpa using h 0 (by simp)

theorem sgn_alternate_mul (k : ℕ) (x : ℝ) : sgn (alternate k * x) = alternate k * sgn x := by
  rw [sgn_mul]
  congr 1
  unfold alternate
  split_ifs
  · simp [sgn_pos one_pos]
  · simp [sgn_neg (show (-1 : ℝ) < 0 by norm_num)]

theorem rightCount_eq_zero_of_stable {p : ℝ[X]} (h : HurwitzStable p) :
    rightCount (toComplex p) = 0 := by
  classical
  simp only [rightCount, regionCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz
  exact not_lt.mpr (h z (isRoot_of_mem_roots hz)).le

theorem re_nonpos_of_rightCount {p : ℝ[X]} (h : rightCount (toComplex p) = 0) {z : ℂ}
    (hz : z ∈ (toComplex p).roots) : z.re ≤ 0 := by
  classical
  simp only [rightCount, regionCount, Multiset.card_eq_zero, Multiset.filter_eq_nil] at h
  exact not_lt.mp (h z hz)

section
variable {δ c L r : ℝ[X]} {b : ℝ} {n : ℕ}

/-- The product whose values on the imaginary axis are used. -/
theorem roots_product (hb : 0 < b) (hδ : δ ≠ 0) (hc : c ≠ 0) :
    (toComplex (C b * (δ * c))).roots = (toComplex δ).roots + (toComplex c).roots := by
  rw [toComplex, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
    roots_C_mul _ (by simpa using hb.ne'),
    roots_mul (mul_ne_zero (toComplex_ne_zero hδ) (toComplex_ne_zero hc))]

theorem rightCount_product (hb : 0 < b) (hδ : δ ≠ 0) (hc : c ≠ 0) :
    rightCount (toComplex (C b * (δ * c))) =
      rightCount (toComplex δ) + rightCount (toComplex c) := by
  classical
  simp only [rightCount, regionCount, roots_product hb hδ hc, Multiset.filter_add,
    Multiset.card_add]

theorem natDegree_product (hb : 0 < b) (hδ : δ ≠ 0) (hc : c ≠ 0) :
    (C b * (δ * c)).natDegree = δ.natDegree + c.natDegree := by
  rw [natDegree_C_mul hb.ne', natDegree_mul hδ hc]

theorem offAxis_product (hb : 0 < b) (hc : c ≠ 0) (hcax : ∀ z ∈ (toComplex c).roots, z.re ≠ 0)
    (h : HurwitzStable δ) : ∀ z ∈ (toComplex (C b * (δ * c))).roots, z.re ≠ 0 := by
  intro z hz
  rw [roots_product hb (HurwitzStable.ne_zero h) hc, Multiset.mem_add] at hz
  rcases hz with hz | hz
  · exact (h z (isRoot_of_mem_roots hz)).ne
  · exact hcax z hz

/-- With no imaginary part on the axis, the loop is never stable. -/
theorem not_stable_of_zero (hb : 0 < b) (hc : c ≠ 0) (hcax : ∀ z ∈ (toComplex c).roots, z.re ≠ 0)
    (haxis : OnAxis (C b * (δ * c)) (C b * L) 0) (hn : c.natDegree < n) :
    ¬(δ.natDegree = n ∧ HurwitzStable δ) := by
  classical
  rintro ⟨hd, hs⟩
  have hδ := HurwitzStable.ne_zero hs
  have h := rootBalance_eq_zero (mul_ne_zero (C_ne_zero.mpr hb.ne') (mul_ne_zero hδ hc))
    (offAxis_product hb hc hcax hs) haxis
  have hr : rightCount (toComplex c) ≤ c.natDegree := by
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ((card_roots' _).trans ?_)
    exact natDegree_map_le
  have h1 := natDegree_product hb hδ hc
  have h2 := rightCount_product hb hδ hc
  rw [rightCount_eq_zero_of_stable hs] at h2
  rw [h1, show rightCount ((C b * (δ * c)).map Complex.ofRealHom) = _ from h2, hd] at h
  omega

/-- Stability is a condition on the signs of the real part at fixed points. -/
theorem stable_iff_signs (hb : 0 < b) (hc : c ≠ 0)
    (hcax : ∀ z ∈ (toComplex c).roots, z.re ≠ 0)
    (haxis : OnAxis (C b * (δ * c)) (C b * L) r) (hn : δ.natDegree ≤ n)
    (heven : (n + c.natDegree) % 2 = 0 → L.coeff ((n + c.natDegree) / 2) =
      alternate ((n + c.natDegree) / 2) * (δ * c).coeff (n + c.natDegree))
    (hodd : (n + c.natDegree) % 2 = 1 → δ.natDegree = n)
    {us : List ℝ} {es : List ℤ} (hsort : (0 :: us).Pairwise (· < ·))
    (hroot : ∀ u ∈ us, r.eval u = 0) (hall : ∀ x, 0 < x → r.eval x = 0 → x ∈ us)
    (hg : Gaps r 0 us es) :
    (δ.natDegree = n ∧ HurwitzStable δ) ↔
      L.eval 0 ≠ 0 ∧ (∀ u ∈ us, L.eval u ≠ 0) ∧
      ((n + c.natDegree) % 2 = 0 → L.coeff ((n + c.natDegree) / 2) ≠ 0) ∧
      index es (sgn (L.eval 0) :: (us.map fun u => sgn (L.eval u)) ++
        [if (n + c.natDegree) % 2 = 0 then sgn (L.coeff ((n + c.natDegree) / 2)) else 0]) =
        n + c.natDegree - 2 * rightCount (toComplex c) := by
  have hscale (x : ℝ) : sgn ((C b * L).eval x) = sgn (L.eval x) := by
    rw [eval_mul, eval_C, sgn_mul, sgn_pos hb, one_mul]
  -- the last sign and the index formula, once the degree is the generic one
  have key (hδ : δ ≠ 0) (hd : δ.natDegree = n)
      (hax : ∀ z ∈ (toComplex (C b * (δ * c))).roots, z.re ≠ 0) :
      (n + c.natDegree - 2 * (rightCount (toComplex δ) + rightCount (toComplex c)) : ℤ) =
        index es (sgn (L.eval 0) :: (us.map fun u => sgn (L.eval u)) ++
          [if (n + c.natDegree) % 2 = 0 then sgn (L.coeff ((n + c.natDegree) / 2)) else 0]) := by
    have hf : C b * (δ * c) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hb.ne') (mul_ne_zero hδ hc)
    have hdeg := natDegree_product hb hδ hc
    rw [hd] at hdeg
    have hlast : lastSign (C b * (δ * c)) =
        if (n + c.natDegree) % 2 = 0 then sgn (L.coeff ((n + c.natDegree) / 2)) else 0 := by
      rw [lastSign, hdeg]
      split_ifs with he
      · rw [heven he, sgn_alternate_mul, leadingCoeff, hdeg, coeff_C_mul, sgn_mul, sgn_pos hb,
          one_mul]
      · rfl
    have h := rootBalance_eq_index hf hax haxis hsort hroot hall hg
    have h2 := rightCount_product hb hδ hc
    rw [hlast, hdeg, show rightCount ((C b * (δ * c)).map Complex.ofRealHom) = _ from h2] at h
    simp only [hscale] at h
    push_cast at h
    exact h
  constructor
  · rintro ⟨hd, hs⟩
    have hδ := HurwitzStable.ne_zero hs
    have hf : toComplex (C b * (δ * c)) ≠ 0 :=
      toComplex_ne_zero (mul_ne_zero (C_ne_zero.mpr hb.ne') (mul_ne_zero hδ hc))
    have hax := offAxis_product hb hc hcax hs
    have hne (u : ℝ) (hu : 0 ≤ u) (hr : √u * r.eval u = 0) : L.eval u ≠ 0 := by
      intro h0
      have h := haxis (√u)
      have hr' : ((√u : ℝ) : ℂ) * ((r.eval u : ℝ) : ℂ) = 0 := by exact_mod_cast hr
      rw [Real.sq_sqrt hu, eval_mul, h0, mul_zero, mul_assoc, hr'] at h
      exact hax _ ((mem_roots hf).mpr (by simpa using h)) (by simp)
    refine ⟨hne 0 le_rfl (by simp), fun u hu => ?_, fun he => ?_, ?_⟩
    · exact hne u ((List.pairwise_cons.mp hsort).1 u hu).le (by rw [hroot u hu, mul_zero])
    · rw [heven he, ← hd, ← natDegree_mul hδ hc]
      refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr (mul_ne_zero hδ hc))
      unfold alternate
      split_ifs <;> norm_num
    · rw [← key hδ hd hax, rightCount_eq_zero_of_stable hs]
      push_cast
      ring
  · rintro ⟨h0, hu, hlast, hi⟩
    have hf : C b * (δ * c) ≠ 0 := by
      intro hf
      have h := haxis 0
      rw [hf] at h
      simp [hb.ne', h0] at h
    have hδ : δ ≠ 0 := by rintro rfl; simp at hf
    have hd : δ.natDegree = n := by
      rcases Nat.mod_two_eq_zero_or_one (n + c.natDegree) with he | he
      · have h := hlast he
        rw [heven he] at h
        have h' := le_natDegree_of_ne_zero (right_ne_zero_of_mul h)
        rw [natDegree_mul hδ hc] at h'
        omega
      · exact hodd he
    have hax : ∀ z ∈ (toComplex (C b * (δ * c))).roots, z.re ≠ 0 := by
      intro z hz hre
      have hz' : z = Complex.I * (z.im : ℝ) := by apply Complex.ext <;> simp [hre]
      have h := (isRoot_of_mem_roots hz).eq_zero
      rw [hz', haxis] at h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [-Complex.ofReal_pow, hb.ne'] at h1 h2
      rcases h2 with h2 | h2
      · rw [h2] at h1
        exact h0 (by simpa using h1)
      · by_cases hi0 : z.im = 0
        · rw [hi0] at h1
          exact h0 (by simpa using h1)
        · exact hu _ (hall _ (by positivity) h2) h1
    have hk := key hδ hd hax
    rw [hi] at hk
    have hzero : rightCount (toComplex δ) = 0 := by omega
    refine ⟨hd, fun z hz => ?_⟩
    have hmem : z ∈ (toComplex δ).roots := (mem_roots (toComplex_ne_zero hδ)).mpr hz
    refine lt_of_le_of_ne (re_nonpos_of_rightCount hzero hmem) (hax z ?_)
    rw [roots_product hb hδ hc]
    exact Multiset.mem_add.mpr (Or.inl hmem)

end

end PIDStability
