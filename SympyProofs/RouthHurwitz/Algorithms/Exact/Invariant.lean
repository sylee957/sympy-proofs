import SympyProofs.RouthHurwitz.Algorithms.Exact.Loop
import SympyProofs.RouthHurwitz.Algorithms.Exact.Rows
import SympyProofs.RouthHurwitz.Minors.Determinants
import SympyProofs.RouthHurwitz.Table.Invariant
import SympyProofs.RouthHurwitz.Dense

/-! One pass of the loop keeps two facts: the rows are positive multiples of the rows of the real
Routh table, and they are Hurwitz minors times earlier pivots, so the next division is exact. -/
namespace RouthHurwitz.Exact.Proofs
open Hex Minors
variable {A : Type*} [CommRing A] [LinearOrder A] {f : A →+* ℝ}

theorem map_neg_iff (hf : StrictMono f) (a : A) : f a < 0 ↔ a < 0 := by
  simpa only [map_zero] using hf.lt_iff_lt (a := a) (b := 0)

theorem map_abs [IsStrictOrderedRing A] (hf : StrictMono f) (a : A) : f |a| = |f a| := by
  by_cases h : a < 0
  · rw [abs_of_neg h, map_neg, abs_of_neg ((map_neg_iff hf a).mpr h)]
  · rw [abs_of_nonneg (le_of_not_gt h),
      abs_of_nonneg (le_of_not_gt fun hh => h ((map_neg_iff hf a).mp hh))]

/-- The signed numerator of an entry of the next row. -/
def numerator (upper lower : DensePoly A) (j : ℕ) : A :=
  (if lower.coeff 0 < 0 then -1 else 1) *
    (lower.coeff 0 * upper.coeff (j+1) - upper.coeff 0 * lower.coeff (j+1))

/-- Since the last repair, two rows `u` and `l` have been eliminated `k` times without any
repair, and the current rows are the results times the stored divisors. -/
def Segment (f : A →+* ℝ) (upper lower : DensePoly A) (divisor nextDivisor : A) : Prop :=
  ∃ u l : ℕ → A, ∃ k : ℕ,
    Regular (fun j => f (u j)) (fun j => f (l j)) k ∧ 0 < f divisor ∧
    f nextDivisor = |weight (fun j => f (u j)) (fun j => f (l j)) k| ∧
    (∀ j, f (upper.coeff j) =
      f divisor * (pair (fun j => f (u j)) (fun j => f (l j)) k).1 j) ∧
    ∀ j, f (lower.coeff j) =
      f nextDivisor * (pair (fun j => f (u j)) (fun j => f (l j)) k).2 j

theorem Segment.start (f : A →+* ℝ) (upper lower : DensePoly A) : Segment f upper lower 1 1 :=
  ⟨upper.coeff, lower.coeff, 0, trivial, by simp, by simp [weight], by simp [pair],
    by simp [pair]⟩

private theorem bareiss_scaled (u l : ℕ → ℝ) (d e : ℝ) (hd : d ≠ 0) (hl : l 0 ≠ 0) (j : ℕ) :
    (if e*l 0 < 0 then (-1 : ℝ) else 1) *
      (e*l 0 * (d*u (j+1)) - d*u 0 * (e*l (j+1))) = d * (|e*l 0| * Minors.next u l j) := by
  unfold Minors.next
  split_ifs with h
  · rw [abs_of_neg h]
    field_simp
  · rw [abs_of_nonneg (le_of_not_gt h)]
    field_simp

/-- The division is exact, and the next pair of rows continues the segment. -/
theorem Segment.next [IsStrictOrderedRing A] (hf : StrictMono f) {upper lower : DensePoly A}
    {divisor nextDivisor : A} (h : Segment f upper lower divisor nextDivisor)
    (hl : lower.coeff 0 ≠ 0) :
    (∀ j, divisor ∣ numerator upper lower j) ∧
    ∀ raw : DensePoly A,
      (∀ j, f (raw.coeff j) = f (numerator upper lower j) / f divisor) →
      Segment f lower raw nextDivisor |lower.coeff 0| := by
  obtain ⟨u, l, k, hreg, hd, hw, hu, hv⟩ := h
  let U := fun j => f (u j)
  let L := fun j => f (l j)
  have hl' : f (lower.coeff 0) ≠ 0 := (map_ne_zero_iff f hf.injective).mpr hl
  have hp : (pair U L k).2 0 ≠ 0 := fun hz => hl' (by rw [hv 0]; exact mul_eq_zero_of_right _ hz)
  have hreg' : Regular U L (k+1) := (regular_step U L k).mpr ⟨hreg, hp⟩
  have he : 0 < f nextDivisor := hw ▸ abs_pos.mpr (weight_ne_zero U L k hreg)
  have habs : f |lower.coeff 0| = |weight U L (k+1)| := by
    rw [map_abs hf, hv 0, hw, weight_step, abs_mul, abs_mul, abs_abs]
  have hn (j : ℕ) : f (numerator upper lower j) =
      f divisor * (|weight U L (k+1)| * (pair U L (k+1)).2 j) := by
    have hs := bareiss_scaled (pair U L k).1 (pair U L k).2 (f divisor) (f nextDivisor)
      (ne_of_gt hd) hp j
    rw [← hv 0, ← map_abs hf, habs] at hs
    rw [pair_step, ← hs, ← hu, ← hu, ← hv]
    simp only [numerator, map_mul, map_sub, map_neg_iff hf, apply_ite f, map_neg, map_one]
  refine ⟨fun j => ?_, fun raw hraw => ?_⟩
  · obtain ⟨q, hq⟩ := mapped_abs_weighted_pair f U L (fun j => ⟨u j, rfl⟩) (fun j => ⟨l j, rfl⟩)
      (k+1) hreg' j
    refine ⟨q, hf.injective ?_⟩
    rw [hn, map_mul]
    exact congrArg _ hq
  · refine ⟨u, l, k+1, hreg', he, habs, ?_, fun j => ?_⟩
    · intro j
      rw [hv j]
      exact congrArg (fun r => f nextDivisor * r j) (congrArg Prod.fst (pair_step U L k)).symm
    · rw [hraw, hn, habs, mul_div_cancel_left₀ _ (ne_of_gt hd)]

/-- The entries of the next row are the real quotients. -/
theorem val_eliminate [Div A] [MulDivCancelClass A] (hf : StrictMono f) (d : ℕ)
    (upper lower : DensePoly A) (divisor : A) (hd : divisor ≠ 0)
    (hu : ∀ j, d + 1 < 2*j → upper.coeff j = 0) (hl : ∀ j, d < 2*j → lower.coeff j = 0)
    (hdvd : ∀ j, divisor ∣ numerator upper lower j) (j : ℕ) :
    f ((eliminate (d+1) upper lower divisor).coeff j) =
      f (numerator upper lower j) / f divisor :=
  map_row_div f hf.injective _ divisor (numerator upper lower) hd hdvd
    (fun j hj => by simp [numerator, hu (j+1) (by omega), hl (j+1) (by omega)]) j

/-- The loop invariant before a pass, where `upper` has degree `d`. -/
structure Inv (f : A →+* ℝ) (p : Polynomial ℝ) (d : ℕ) (s : Locals A) : Prop where
  table : ∃ u r : Row ℝ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    val f s.1 = (fun j => a * u j) ∧ val f s.2.1 = (fun j => b * r j) ∧
    LoopInvariant p d u r s.2.2.2.1 s.2.2.2.2.1
  segment : Segment f s.1 s.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2

private theorem scaled_next (u v : Row ℝ) (a c D : ℝ) (hc : c ≠ 0) (hD : D ≠ 0)
    (hv : v 0 ≠ 0) (j : ℕ) :
    (if c * v 0 < 0 then (-1 : ℝ) else 1) *
      (c * v 0 * (a * u (j+1)) - a * u 0 * (c * v (j+1))) / D =
      a * |c * v 0| / D * nextRow u v j := by
  unfold nextRow
  split_ifs with h
  · rw [abs_of_neg h]
    field_simp
  · rw [abs_of_nonneg (le_of_not_gt h)]
    field_simp

theorem Inv.start (f : A →+* ℝ) (p : DensePoly A) (hn : 0 < p.natDegree)
    (hd : ((HexPolyTheory.toPolynomial p).map f).natDegree = p.natDegree) :
    Inv f ((HexPolyTheory.toPolynomial p).map f) p.natDegree (start p) := by
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have h := LoopInvariant.start ((HexPolyTheory.toPolynomial p).map f) (by omega)
  rw [hd, show false = (Proofs.start p).2.2.2.2.1 by simp [Proofs.start, hp]] at h
  refine ⟨⟨_, _, 1, 1, one_pos, one_pos, ?_, ?_, h⟩, Segment.start f _ _⟩
  · funext j
    simp only [Proofs.start, val, coeff_row, initialRow, descendingCoefficients, hd, one_mul,
      Polynomial.coeff_map, HexPolyTheory.coeff_toPolynomial, Nat.add_zero, apply_ite f, map_zero]
  · funext j
    simp only [Proofs.start, val, coeff_row, initialRow, descendingCoefficients, hd, one_mul,
      Polynomial.coeff_map, HexPolyTheory.coeff_toPolynomial, apply_ite f, map_zero]
    congr 1
    · exact propext (by omega)
    · congr 2
      omega

variable [IsStrictOrderedRing A] [Div A] [MulDivCancelClass A]

private theorem Inv.pass (hf : StrictMono f) {p : Polynomial ℝ} {d : ℕ} {s : Locals A}
    (h : Inv f p (d+1) s) :
    (passDivisor s ≠ 0 ∧
      ∀ j, passDivisor s ∣ numerator s.1 (repair (d+1) s.1 s.2.1) j) ∧
    Inv f p d (step (d+1) s) := by
  obtain ⟨upper, raw, rows, count, deg, divisor, nextDivisor⟩ := s
  obtain ⟨⟨u, r, a, b, ha, hb, hu, hr, hm⟩, hs⟩ := h
  dsimp only at hu hr hm hs
  have hfz (x : A) : f x = 0 ↔ x = 0 := map_eq_zero_iff f hf.injective
  have hus (j : ℕ) (hj : d + 1 < 2*j) : upper.coeff j = 0 := (hfz _).mp <| by
    simpa [val, hm.upper_support j hj] using congrFun hu j
  have hrs (j : ℕ) (hj : d < 2*j) : raw.coeff j = 0 := (hfz _).mp <| by
    simpa [val, hm.raw_support j (by omega)] using congrFun hr j
  let w := d/2 + 1
  let v := repairRow (d+1) w u r
  let lower := repair (d+1) upper raw
  obtain ⟨c, hc, hcv⟩ := repairRow_scale (d+1) w a b ha hb u r
  have hlower : val f lower = fun j => c * v j := by
    rw [val_repair hf.injective d upper raw hrs, hu, hr]
    exact hcv
  have hm' := hm.advance (w := w) (by omega)
  change LoopInvariant p d v (nextRow u v) _ _ at hm'
  have hl (j : ℕ) : f (lower.coeff j) = c * v j := congrFun hlower j
  have hup (j : ℕ) : f (upper.coeff j) = a * u j := congrFun hu j
  have hl0 : lower.coeff 0 ≠ 0 := fun hz => by
    have := hl 0
    rw [hz, map_zero] at this
    exact mul_ne_zero (ne_of_gt hc) hm'.upper_nonzero this.symm
  have hls (j : ℕ) (hj : d < 2*j) : lower.coeff j = 0 := (hfz _).mp <| by
    rw [hl, hm'.upper_support j hj, mul_zero]
  let D := if raw.coeff 0 = 0 then 1 else divisor
  let E := if raw.coeff 0 = 0 then 1 else nextDivisor
  have hseg : Segment f upper lower D E := by
    by_cases h0 : raw.coeff 0 = 0
    · simpa only [D, E, ite_eq_left h0] using Segment.start f upper lower
    · have hz : raw ≠ 0 := fun hz => h0 (by rw [hz, DensePoly.coeff_zero])
      have he : lower = raw := by simp only [lower, repair, ite_eq_right hz, ite_eq_right h0]
      simpa only [D, E, ite_eq_right h0, he] using hs
  have hD : 0 < f D := by
    obtain ⟨_, _, _, _, hD, _⟩ := hseg
    exact hD
  have hD0 : D ≠ 0 := fun hz => by simp [hz] at hD
  obtain ⟨hdvd, hnext⟩ := hseg.next hf hl0
  have hel := val_eliminate hf d upper lower D hD0 hus hls hdvd
  refine ⟨⟨hD0, hdvd⟩, ⟨v, nextRow u v, c, a * |c * v 0| / f D, hc, ?_, hlower, ?_, ?_⟩,
    hnext _ hel⟩
  · exact div_pos (mul_pos ha (abs_pos.mpr (mul_ne_zero (ne_of_gt hc) hm'.upper_nonzero))) hD
  · funext j
    refine (hel j).trans ?_
    rw [← scaled_next u v a c (f D) (ne_of_gt hc) (ne_of_gt hD) hm'.upper_nonzero j]
    simp only [numerator, map_mul, map_sub, hl, hup, ← map_neg_iff hf (lower.coeff 0),
      apply_ite f, map_neg, map_one]
  · have hcross : upper.coeff 0 * lower.coeff 0 < 0 ↔ u 0 / v 0 < 0 := by
      rw [← map_neg_iff hf, map_mul, hl, hup]
      simp [mul_neg_iff, div_neg_iff, ha, hc, not_lt_of_gt ha, not_lt_of_gt hc]
    have hzero : decide (raw = 0) = !decide (nonzeroIndices w r).Nonempty := by
      have hn := nonempty_iff hf.injective (w := w) (r := raw) fun j hj => hrs j (by omega)
      rw [hr, nonempty_scale w b hb] at hn
      simp [hn]
    change LoopInvariant p d v (nextRow u v)
      (count + if upper.coeff 0 * lower.coeff 0 < 0 then 1 else 0) (deg || decide (raw = 0))
    rw [hzero, if_congr hcross rfl rfl]
    exact hm'

theorem Inv.loop (hf : StrictMono f) (p : DensePoly A)
    (hd : ((HexPolyTheory.toPolynomial p).map f).natDegree = p.natDegree) (k : ℕ)
    (hn : 0 < p.natDegree) (hk : k ≤ p.natDegree) :
    Inv f ((HexPolyTheory.toPolynomial p).map f) (p.natDegree - k) (Proofs.loop p k) := by
  induction k with
  | zero => exact Inv.start f p hn hd
  | succ k ih =>
    have h := ih (by omega)
    rw [show p.natDegree - k = p.natDegree - (k+1) + 1 by omega] at h
    rw [loop_succ, show p.natDegree - k = p.natDegree - (k+1) + 1 by omega]
    exact (h.pass hf).2

theorem Inv.divisor (hf : StrictMono f) {p : Polynomial ℝ} {d : ℕ} {s : Locals A}
    (h : Inv f p (d+1) s) : passDivisor s ≠ 0 ∧
      ∀ j, passDivisor s ∣ numerator s.1 (repair (d+1) s.1 s.2.1) j := (h.pass hf).1

end RouthHurwitz.Exact.Proofs
