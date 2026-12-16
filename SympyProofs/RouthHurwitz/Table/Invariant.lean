import SympyProofs.RouthHurwitz.Table.RootCount

/-! The loop invariant of a Routh table, for a current pair of mathematical rows. -/
namespace RouthHurwitz
open Polynomial
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- Every root lies in the open left half-plane. -/
def HurwitzStable (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.re < 0

def ComplexStable (p : ℂ[X]) : Prop := ∀ z, p.IsRoot z → z.re < 0

private theorem regionCount_zero_iff (p : ℂ[X]) (hp : p ≠ 0) (W : ℂ → Prop) :
    regionCount p W = 0 ↔ ∀ z, p.IsRoot z → ¬ W z := by
  classical
  simp only [regionCount, Multiset.card_eq_zero, Multiset.filter_eq_nil, mem_roots hp]

theorem complexStable_iff_counts (p : ℂ[X]) (hp : p ≠ 0) :
    ComplexStable p ↔ rightCount p = 0 ∧ axisCount p = 0 := by
  rw [rightCount, axisCount, regionCount_zero_iff p hp, regionCount_zero_iff p hp]
  constructor
  · intro h
    exact ⟨fun z hz => not_lt.mpr (h z hz).le, fun z hz => ne_of_lt (h z hz)⟩
  · rintro ⟨hr, ha⟩ z hz
    exact lt_of_le_of_ne (le_of_not_gt (hr z hz)) (ha z hz)

private theorem stable_of_count_le (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ComplexStable p) (hr : rightCount q ≤ rightCount p)
    (ha : ∀ z, z.re = 0 → q.rootMultiplicity z ≤ p.rootMultiplicity z) : ComplexStable q := by
  have hc : rightCount q = 0 := Nat.eq_zero_of_le_zero (by simpa [(complexStable_iff_counts p hp).mp h |>.1] using hr)
  have hh := (regionCount_zero_iff q hq (fun z => 0 < z.re)).mp hc
  intro z hz
  have hn : z.re ≤ 0 := le_of_not_gt (hh z hz)
  apply lt_of_le_of_ne hn
  intro he
  have hm := (rootMultiplicity_pos hq).mpr hz
  have hmp : 0 < p.rootMultiplicity z := hm.trans_le (ha z he)
  have hs := h z ((rootMultiplicity_pos hp).mp hmp)
  linarith

private theorem parity_not_stable (p : ℂ[X]) (σ : ℂ) (hσ : σ ≠ 0)
    (hp : axisReflect p = C σ * p) (hn : 0 < p.natDegree) : ¬ ComplexStable p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hn))
  have hroot : p.IsRoot (-conj z) := by
    have he : (axisReflect p).eval (-conj z) = 0 := by
      change ((p.map (starRingEnd ℂ)).comp (-X)).eval (-conj z) = 0
      rw [eval_comp]
      simp only [eval_neg, eval_X, neg_neg]
      change (p.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) z) = 0
      rw [eval_map_apply]
      change conj (p.eval z) = 0
      rw [hz, map_zero]
    rw [hp, eval_mul, eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left hσ
  intro h
  have h₁ := h z hz
  have h₂ := h (-conj z) hroot
  simp only [Complex.neg_re, Complex.conj_re] at h₂
  linarith

private theorem encoded_pair_ne_zero (d : ℕ) (u v : Row ℝ) (hu : u 0 ≠ 0) :
    (encodeRow (d + 1) u + encodeRow d v).map Complex.ofRealHom ≠ 0 := by
  intro h
  have hh := congrArg (fun p : ℂ[X] => p.coeff (d + 1)) h
  simp [coeff_map, coeff_encodeRow] at hh
  exact hu hh

private theorem axis_eq_mul_I (z : ℂ) (hz : z.re = 0) : z = z.im * Complex.I := by
  apply Complex.ext <;> simp [hz]

private theorem le_of_repair_multiplicity {a b : ℕ} (P : Prop) [Decidable P]
    (h : a = if P then b else b - 1) : a ≤ b := by
  rw [h]
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ _

private theorem encode_zero_of_empty (d w : ℕ) (r : Row ℝ) (hw : d / 2 < w)
    (hs : ∀ j, d < 2 * j → r j = 0) (hn : ¬ (nonzeroIndices w r).Nonempty) :
    encodeRow d r = 0 := by
  have hz (j : ℕ) : r j = 0 := by
    by_cases hj : j < w
    · by_contra hh
      exact hn ⟨j, by simp [nonzeroIndices, hj, hh]⟩
    · exact hs j (by omega)
  ext j
  simp [coeff_encodeRow, hz]

private theorem linear_rightCount (a b : ℝ) (ha : a ≠ 0) :
    rightCount ((C a * X + C b).map Complex.ofRealHom) =
      if a / b < 0 then 1 else 0 := by
  have he : ((C a * X + C b).map Complex.ofRealHom) =
      C (a : ℂ) * (X - C ((-b / a : ℝ) : ℂ)) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      mul_sub, ← C_mul]
    have hh : (a : ℂ) * ((-b / a : ℝ) : ℂ) = -(b : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ha]
    rw [hh, C_neg]
    change C (a : ℂ) * X + C (b : ℂ) = C (a : ℂ) * X - -C (b : ℂ)
    ring
  rw [he, rightCount_mul (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha))
    (X_sub_C_ne_zero _), rightCount_C, zero_add, rightCount_X_sub_C]
  have hsign : 0 < ((-b / a : ℝ) : ℂ).re ↔ a / b < 0 := by
    simp only [Complex.ofReal_re, neg_div, neg_pos, div_neg_iff]
    tauto
  simp only [hsign]

/-- The polynomial of degree `d` represented by a row of degree `d` and the row below it. -/
noncomputable def pairPolynomial (d : ℕ) (u r : Row ℝ) : ℂ[X] :=
  (encodeRow d u + encodeRow (d - 1) r).map Complex.ofRealHom

private theorem pairPolynomial_zero (u r : Row ℝ) (hr : r 0 = 0) :
    pairPolynomial 0 u r = C (u 0 : ℂ) := by
  simp [pairPolynomial, encodeRow, hr]

/-- Elimination moves one root out of the count exactly when the pivots have opposite signs,
and keeps the roots on the imaginary axis. -/
private theorem eliminate_pair (d : ℕ) (u v : Row ℝ) (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0)
    (hu : ∀ j, d + 1 < 2 * j → u j = 0) (hv : ∀ j, d < 2 * j → v j = 0) :
    pairPolynomial d v (nextRow u v) ≠ 0 ∧
    rightCount (pairPolynomial (d + 1) u v) =
      rightCount (pairPolynomial d v (nextRow u v)) + (if u 0 / v 0 < 0 then 1 else 0) ∧
    ∀ ω : ℝ, (pairPolynomial d v (nextRow u v)).rootMultiplicity (ω * Complex.I) =
      (pairPolynomial (d + 1) u v).rootMultiplicity (ω * Complex.I) := by
  cases d with
  | succ d =>
    exact ⟨encoded_pair_ne_zero d v _ hv0, nextRow_rightCount d u v hu0 hv0 hv,
      nextRow_axis_rootMultiplicity d u v hu0 hv0 hv⟩
  | zero =>
    have hn : nextRow u v 0 = 0 := nextRow_zero u v 0 (hu 1 (by omega)) (hv 1 (by omega))
    have hc : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
    rw [pairPolynomial_zero v _ hn]
    refine ⟨C_ne_zero.mpr hc, ?_, ?_⟩
    · rw [rightCount_C]
      exact (linear_rightCount (u 0) (v 0) hu0).trans (Nat.zero_add _).symm
    · intro ω
      rw [rootMultiplicity_eq_zero (by simpa using hc), rootMultiplicity_eq_zero]
      intro h
      have h := congrArg Complex.re h
      simp [pairPolynomial, encodeRow, eval_add, eval_mul, eval_C, eval_X, Complex.mul_re] at h
      exact hv0 h

/-- `u` has degree `d`, and `r` is the row below it before any repair. The pair accounts for the
roots of `p` that have not been counted yet. The axis invariant applies while no row was zero. -/
structure LoopInvariant (p : ℝ[X]) (d : ℕ) (u r : Row ℝ) (count : ℕ) (deg : Bool) : Prop where
  upper_nonzero : u 0 ≠ 0
  upper_support : ∀ j, d < 2*j → u j = 0
  raw_support : ∀ j, d < 2*j+1 → r j = 0
  counted : rightCount (p.map Complex.ofRealHom) = count + rightCount (pairPolynomial d u r)
  axis : deg = false → ∀ ω : ℝ,
    (pairPolynomial d u r).rootMultiplicity (ω * Complex.I) =
      (p.map Complex.ofRealHom).rootMultiplicity (ω * Complex.I)
  stable : HurwitzStable p → deg = false ∧ ComplexStable (pairPolynomial d u r)

theorem LoopInvariant.start (p : ℝ[X]) (hn : 0 < p.natDegree) :
    LoopInvariant p p.natDegree (initialRow p.natDegree (descendingCoefficients p) 0)
      (initialRow p.natDegree (descendingCoefficients p) 1) 0 false := by
  have he : pairPolynomial p.natDegree (initialRow p.natDegree (descendingCoefficients p) 0)
      (initialRow p.natDegree (descendingCoefficients p) 1) = p.map Complex.ofRealHom :=
    congrArg (Polynomial.map Complex.ofRealHom) (initial_polynomials p hn)
  refine ⟨?_, ?_, ?_, by rw [he, zero_add], fun _ _ => by rw [he], ?_⟩
  · simpa [initialRow, descendingCoefficients] using
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  · intro j hj
    simp [initialRow, show ¬ 2*j ≤ p.natDegree by omega]
  · intro j hj
    simp [initialRow, show ¬ 2*j+1 ≤ p.natDegree by omega]
  · rw [he]
    refine fun hs => ⟨rfl, fun z hz => hs z hz⟩

/-- One pass of the loop: repair the row below `u`, count the sign change, and eliminate. -/
theorem LoopInvariant.advance {p : ℝ[X]} {d w count : ℕ} {deg : Bool} {u r : Row ℝ}
    (h : LoopInvariant p (d+1) u r count deg) (hw : d/2 < w) :
    let v := repairRow (d+1) w u r
    LoopInvariant p d v (nextRow u v) (count + if u 0 / v 0 < 0 then 1 else 0)
      (deg || !decide (nonzeroIndices w r).Nonempty) := by
  intro v
  have hr : ∀ j, d < 2*j → r j = 0 := fun j hj => h.raw_support j (by omega)
  have hv0 : v 0 ≠ 0 :=
    repairRow_pivot_ne_zero_of_previous (d+1) w u r (by omega) h.upper_nonzero
  have hv : ∀ j, d < 2*j → v j = 0 := repairRow_support (d+1) w u r hr
  have hc : rightCount (pairPolynomial (d+1) u v) = rightCount (pairPolynomial (d+1) u r) :=
    repairRow_rightCount d w u r h.upper_nonzero hw hr
  have hm : ∀ ω : ℝ, (pairPolynomial (d+1) u v).rootMultiplicity (ω * Complex.I) =
      if (nonzeroIndices w r).Nonempty then
        (pairPolynomial (d+1) u r).rootMultiplicity (ω * Complex.I)
      else (pairPolynomial (d+1) u r).rootMultiplicity (ω * Complex.I) - 1 :=
    repairRow_axis_rootMultiplicity d w u r h.upper_nonzero hw hr
  obtain ⟨hne, hc', hm'⟩ := eliminate_pair d u v h.upper_nonzero hv0 h.upper_support hv
  have hq (s : Row ℝ) : pairPolynomial (d+1) u s ≠ 0 :=
    encoded_pair_ne_zero d u s h.upper_nonzero
  refine ⟨hv0, hv, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact nextRow_zero u v j (h.upper_support (j+1) (by omega)) (hv (j+1) (by omega))
  · have := h.counted
    omega
  · intro hg ω
    obtain ⟨hg, hn⟩ : deg = false ∧ (nonzeroIndices w r).Nonempty := by simpa using hg
    rw [hm', hm, ite_eq_left hn, h.axis hg]
  · intro hp
    obtain ⟨hg, hs⟩ := h.stable hp
    have hn : (nonzeroIndices w r).Nonempty := by
      by_contra hn
      have he : pairPolynomial (d+1) u r = (encodeRow (d+1) u).map Complex.ofRealHom := by
        simp only [pairPolynomial, Nat.add_sub_cancel, encode_zero_of_empty d w r hw hr hn, add_zero]
      have hd : ((encodeRow (d+1) u).map Complex.ofRealHom).natDegree = d+1 := by
        simpa using encodeRow_natDegree (d+1) u h.upper_nonzero
      exact parity_not_stable _ _ (pow_ne_zero _ (by norm_num)) (encodeRow_axisReflect _ _)
        (by omega) (he ▸ hs)
    refine ⟨by simp [hg, hn], ?_⟩
    have hs' : ComplexStable (pairPolynomial (d+1) u v) := by
      apply stable_of_count_le _ _ (hq r) (hq v) hs hc.le
      intro z hz
      rw [axis_eq_mul_I z hz]
      exact le_of_repair_multiplicity _ (hm z.im)
    apply stable_of_count_le _ _ (hq v) hne hs' (by omega)
    intro z hz
    rw [axis_eq_mul_I z hz]
    exact (hm' z.im).le

/-- If no row was zero, `p` has no roots on the imaginary axis. -/
theorem LoopInvariant.re_ne_zero {p : ℝ[X]} {u r : Row ℝ} {count : ℕ} {deg : Bool}
    (hp : p ≠ 0) (h : LoopInvariant p 0 u r count deg) (hg : deg = false) :
    ∀ z, (p.map Complex.ofRealHom).IsRoot z → z.re ≠ 0 := by
  have hpC := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp
  intro z hz hzre
  have hm := h.axis hg z.im
  rw [← axis_eq_mul_I z hzre, pairPolynomial_zero u r (h.raw_support 0 (by omega)),
    rootMultiplicity_eq_zero (by simpa using Complex.ofReal_ne_zero.mpr h.upper_nonzero)] at hm
  have := (rootMultiplicity_pos hpC).mpr hz
  omega

theorem LoopInvariant.finish {p : ℝ[X]} {u r : Row ℝ} {count : ℕ} {deg : Bool}
    (hp : p ≠ 0) (h : LoopInvariant p 0 u r count deg) :
    count = rightCount (p.map Complex.ofRealHom) ∧
      ((deg = false ∧ count = 0) ↔ HurwitzStable p) := by
  have he := pairPolynomial_zero u r (h.raw_support 0 (by omega))
  have hcount : count = rightCount (p.map Complex.ofRealHom) := by
    rw [h.counted, he, rightCount_C, add_zero]
  refine ⟨hcount, ?_⟩
  have hpC := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp
  constructor
  · rintro ⟨hg, hz⟩
    apply (complexStable_iff_counts _ hpC).mpr
    refine ⟨hcount ▸ hz, ?_⟩
    exact (regionCount_zero_iff _ hpC (fun z => z.re = 0)).mpr (h.re_ne_zero hp hg)
  · intro hs
    exact ⟨(h.stable hs).1, hcount.trans ((complexStable_iff_counts _ hpC).mp hs).1⟩

end RouthHurwitz
