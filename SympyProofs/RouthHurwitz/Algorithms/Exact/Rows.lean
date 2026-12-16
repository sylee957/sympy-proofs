import SympyProofs.RouthHurwitz.Algorithms.Exact.Basic
import SympyProofs.RouthHurwitz.Coefficients.Domain
import SympyProofs.RouthHurwitz.Table.Polynomial

/-! The real values of repaired and eliminated rows. -/
namespace RouthHurwitz.Exact.Proofs
open Hex

/-- The real values of a row, under a coefficient map. -/
def val {A : Type*} [CommRing A] [DecidableEq A] (f : A →+* ℝ) (u : DensePoly A) : Row ℝ :=
  fun j => f (u.coeff j)

section Repair
variable {A : Type*} [CommRing A] [DecidableEq A] {f : A →+* ℝ}

theorem nonempty_iff (hf : Function.Injective f) {w : ℕ} {r : DensePoly A}
    (hr : ∀ j, w ≤ j → r.coeff j = 0) : (nonzeroIndices w (val f r)).Nonempty ↔ r ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ rfl
    simp [nonzeroIndices, val] at hj
  · intro h
    by_contra hn
    apply h
    apply DensePoly.ext_coeff
    intro j
    rw [DensePoly.coeff_zero]
    by_cases hj : j < w
    · by_contra hh
      exact hn ⟨j, by simpa [nonzeroIndices, val, hj, map_eq_zero_iff f hf] using hh⟩
    · exact hr j (by omega)

private theorem findIdx_eq (hf : Function.Injective f) {w : ℕ} {r : DensePoly A}
    (hn : (nonzeroIndices w (val f r)).Nonempty) :
    ((List.range r.size).findIdx fun j => decide (r.coeff j ≠ 0)) = firstNonzero w (val f r) := by
  have h := firstNonzero_spec w (val f r) hn
  have h0 : r.coeff (firstNonzero w (val f r)) ≠ 0 := fun hz => h.2 (by simp [val, hz])
  have hs : firstNonzero w (val f r) < r.size := by
    by_contra hh
    exact h0 (DensePoly.coeff_eq_zero_of_size_le r (by omega))
  apply (List.findIdx_eq (by simpa using hs)).mpr
  refine ⟨by simpa using h0, fun j hj => ?_⟩
  have hz := before_firstNonzero w (val f r) hn j hj
  simpa [val, map_eq_zero_iff f hf] using hz

/-- The executable repair computes the mathematical one. -/
theorem val_repair (hf : Function.Injective f) (d : ℕ) (u r : DensePoly A)
    (hr : ∀ j, d < 2*j → r.coeff j = 0) :
    val f (repair (d+1) u r) = repairRow (d+1) (d/2+1) (val f u) (val f r) := by
  have hn := nonempty_iff hf (w := d/2+1) (r := r) fun j hj => hr j (by omega)
  funext j
  by_cases hz : r = 0
  · rw [repair, ite_eq_left hz, repairRow, ite_eq_right (fun h => hn.mp h hz)]
    simp only [val, coeff_row, Nat.add_sub_cancel, derivativeRow]
    split_ifs with hj
    · simp
    · simp [show d + 1 - 2*j = 0 by omega]
  · have hn' := hn.mpr hz
    rw [repair, ite_eq_right hz, repairRow, ite_eq_left hn']
    by_cases h0 : r.coeff 0 = 0
    · rw [ite_eq_left h0, ite_eq_left (show val f r 0 = 0 by simp [val, h0])]
      simp only [val, coeff_row, Nat.add_sub_cancel, shiftRow]
      rw [findIdx_eq hf hn']
      change f _ = if j + firstNonzero (d/2+1) (val f r) < d/2+1 then _ else _
      split_ifs with hj hk hk
      · simp
      · simp [hr (j + firstNonzero (d/2+1) (val f r)) (by omega)]
      · omega
      · simp [hr j (by omega)]
    · rw [ite_eq_right h0, ite_eq_right (by simpa [val, map_eq_zero_iff f hf] using h0)]

end Repair

section Scale

private theorem nonzeroIndices_scale (w : ℕ) (b : ℝ) (hb : b ≠ 0) (r : Row ℝ) :
    nonzeroIndices w (fun j => b * r j) = nonzeroIndices w r := by
  simp [nonzeroIndices, hb]

/-- Repairs commute with positive scaling of the two rows. -/
theorem repairRow_scale (d w : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (u r : Row ℝ) :
    ∃ c : ℝ, 0 < c ∧ repairRow d w (fun j => a * u j) (fun j => b * r j) =
      fun j => c * repairRow d w u r j := by
  simp only [repairRow, firstNonzero, nonzeroIndices_scale w b (ne_of_gt hb),
    mul_eq_zero, ne_of_gt hb, false_or]
  split_ifs
  · refine ⟨b, hb, funext fun j => ?_⟩
    simp only [shiftRow]
    split_ifs <;> ring
  · exact ⟨b, hb, rfl⟩
  · refine ⟨a, ha, funext fun j => ?_⟩
    simp only [derivativeRow]
    ring

theorem nonempty_scale (w : ℕ) (b : ℝ) (hb : 0 < b) (r : Row ℝ) :
    (nonzeroIndices w (fun j => b * r j)).Nonempty ↔ (nonzeroIndices w r).Nonempty := by
  rw [nonzeroIndices_scale w b (ne_of_gt hb)]

end Scale

end RouthHurwitz.Exact.Proofs
