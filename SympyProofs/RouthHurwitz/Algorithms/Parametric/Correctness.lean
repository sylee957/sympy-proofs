import SympyProofs.RouthHurwitz.Algorithms.Parametric.Invariant
import SympyProofs.RouthHurwitz.Dense
import SympyProofs.RouthHurwitz.Minors.Stability
import SympyProofs.RouthHurwitz.Table.Bounds
import Std.Tactic.Do
import Std.WP

/-! The inequalities of `Parametric.run` are exactly the condition for stability. -/
namespace RouthHurwitz.Parametric
open Hex HexPolyTheory Minors
variable {A : Type*} [CommRing A] [DecidableEq A]

namespace Proofs

/-- The first two rows of the table. -/
abbrev firstRow (p : DensePoly A) : DensePoly A :=
  row p.natDegree fun j => p.leadingCoeff * p.coeff (p.natDegree - 2*j)

abbrev secondRow (p : DensePoly A) : DensePoly A :=
  row (p.natDegree - 1) fun j => p.leadingCoeff * p.coeff (p.natDegree - 1 - 2*j)

/-- The leading minors of the first two rows are the Hurwitz minors. -/
private theorem minor_eq (p : DensePoly A) (hn : 0 < p.natDegree) (k : ℕ) :
    minor (firstRow p).coeff (secondRow p).coeff k =
      hurwitzMinor (Polynomial.C p.leadingCoeff * toPolynomial p) p.natDegree (k+1) := by
  unfold minor hurwitzMinor
  congr 2 <;> funext j
  · simp only [coeff_row, Polynomial.coeff_C_mul, coeff_toPolynomial]
  · simp only [coeff_row, Polynomial.coeff_C_mul, coeff_toPolynomial]
    congr 1
    · exact propext (by omega)
    · congr 2
      omega

variable [IsDomain A]

private theorem start (p : DensePoly A) (hn : 0 < p.natDegree) :
    Regular (algebraMap A (FractionRing A)) (firstRow p).coeff (secondRow p).coeff
      ((firstRow p).coeff 0) p.natDegree 0 (firstRow p) (secondRow p) [firstRow p] 1 1 :=
  Regular.start _ _ _ _ (fun j hj => by rw [coeff_row, ite_eq_right (by omega)])
    (fun j hj => by rw [coeff_row, ite_eq_right (by omega)])

/-- The variables `upper`, `lower`, `divisor` and `nextDivisor` after `k` passes without a zero
pivot. -/
def loop [Div A] (p : DensePoly A) : ℕ → DensePoly A × DensePoly A × A × A
  | 0 => (firstRow p, secondRow p, 1, 1)
  | k+1 =>
    let (upper, lower, divisor, nextDivisor) := loop p k
    (lower, eliminate (p.natDegree - k) upper lower divisor, nextDivisor, lower.coeff 0)

open scoped Std.WP in
private theorem run_column [Div A] [MulDivCancelClass A] (p : DensePoly A)
    (hn : 0 < p.natDegree) :
    (run p).positive = (firstRow p).coeff 0 ::
        (List.range p.natDegree).map (minor (firstRow p).coeff (secondRow p).coeff) ∨
      (0 ∈ (run p).positive ∧
        ∃ j < p.natDegree, minor (firstRow p).coeff (secondRow p).coeff j = 0) := by
  have hf := IsFractionRing.injective A (FractionRing A)
  generalize h : run p = result
  apply Std.WP.Id.of_run_eq_wp h
  vcgen invariants
  · fun pref suff ⟨upper, lower, rows, divisor, nextDivisor⟩ =>
      Regular (algebraMap A (FractionRing A)) (firstRow p).coeff (secondRow p).coeff
        ((firstRow p).coeff 0) p.natDegree pref.length upper lower rows divisor nextDivisor ∨
      (suff = [] ∧ 0 ∈ rows.map (·.coeff 0) ∧
        ∃ j < p.natDegree, minor (firstRow p).coeff (secondRow p).coeff j = 0)
  case vc1 => exact Or.inl (start p hn)
  case vc2 =>
    rcases ‹_ ∨ _› with h | ⟨_, h⟩
    · left
      simpa only [Result.positive, List.length_range] using h.column
    · exact Or.inr h
  case vc3 =>
    rename_i pref k suff hsplit upper lower rows divisor nextDivisor hi hz
    obtain ⟨hk, hlt⟩ := Table.Bounds.range_split hsplit
    rcases hi with h | ⟨h, _⟩
    · refine Or.inr ⟨rfl, ?_, k, hlt, ?_⟩
      · exact List.mem_map.mpr ⟨lower, List.mem_append_right _ (List.mem_singleton_self _), hz⟩
      · rw [hk, ← h.pivot hf, hz]
    · simp at h
  case vc4 =>
    rename_i pref k suff hsplit upper lower rows divisor nextDivisor hi hl
    obtain ⟨hk, hlt⟩ := Table.Bounds.range_split hsplit
    rcases hi with h | ⟨h, _⟩
    · left
      subst hk
      simpa using h.step hf hlt hl
    · simp at h

end Proofs

variable [Div A] [IsDomain A] [MulDivCancelClass A]

/-- The inequalities hold for the parameter values `f` exactly when the leading coefficient is
nonzero there and the polynomial is stable. -/
theorem run_correct (p : DensePoly A) (f : A →+* ℝ) :
    (run p).Holds f ↔ f p.leadingCoeff ≠ 0 ∧ HurwitzStable ((toPolynomial p).map f) := by
  have hfirst : (Proofs.firstRow p).coeff 0 = p.leadingCoeff * p.leadingCoeff := by
    simp [coeff_row, coeff_natDegree_eq]
  have hcolumn : (run p).Holds f ↔ 0 < f (p.leadingCoeff * p.leadingCoeff) ∧
      ∀ j < p.natDegree,
        0 < f (Proofs.minor (Proofs.firstRow p).coeff (Proofs.secondRow p).coeff j) := by
    by_cases hn : p.natDegree = 0
    · have he : (run p).positive = [p.leadingCoeff * p.leadingCoeff] := by
        rw [← hfirst]
        simp [run, hn, Result.positive, coeff_row]
      simp [Result.Holds, he, hn]
    · rcases Proofs.run_column p (by omega) with h | ⟨h, j, hj, hz⟩
      · simp [Result.Holds, h, hfirst]
      · constructor
        · intro hh
          simpa using hh 0 h
        · intro hh
          simpa [hz] using hh.2 j hj
  rw [hcolumn]
  by_cases hl : f p.leadingCoeff = 0
  · simp [hl]
  have hsquare : 0 < f (p.leadingCoeff * p.leadingCoeff) := by
    simpa only [map_mul] using mul_self_pos.mpr hl
  rw [and_iff_right hl, and_iff_right hsquare]
  let q := Polynomial.C p.leadingCoeff * toPolynomial p
  have hq : q.map f = Polynomial.C (f p.leadingCoeff) * (toPolynomial p).map f := by simp [q]
  have hqd : (q.map f).natDegree = p.natDegree := by
    rw [hq, Polynomial.natDegree_C_mul hl, Polynomial.natDegree_map_of_leadingCoeff_ne_zero f
      (by rwa [leadingCoeff_toPolynomial]), natDegree_toPolynomial]
  have hql : 0 < (q.map f).coeff p.natDegree := by
    simpa [q, coeff_toPolynomial, coeff_natDegree_eq] using hsquare
  have hscale : HurwitzStable (q.map f) ↔ HurwitzStable ((toPolynomial p).map f) := by
    simp [hq, HurwitzStable, hl]
  rw [← hscale, hurwitzStable_iff_minors _ p.natDegree hqd hql]
  simp_rw [hurwitzMinor_map]
  constructor
  · intro h k hk hkn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have := h j (by omega)
    rwa [Proofs.minor_eq p (by omega)] at this
  · intro h k hk
    rw [Proofs.minor_eq p (by omega)]
    exact h (k+1) (by omega) (by omega)

/-- As long as no pivot is zero, the divisor is nonzero and divides each numerator in the
coefficient ring. -/
theorem run_exact_division (p : DensePoly A) (k : ℕ) (hk : k < p.natDegree)
    (hl : ∀ i ≤ k, (Proofs.loop p i).2.1.coeff 0 ≠ 0) :
    let (upper, lower, divisor, _) := Proofs.loop p k
    divisor ≠ 0 ∧ ∀ j,
      divisor ∣ lower.coeff 0 * upper.coeff (j+1) - upper.coeff 0 * lower.coeff (j+1) := by
  have hf := IsFractionRing.injective A (FractionRing A)
  have h (i : ℕ) (hi : i ≤ k) : ∃ rows, Proofs.Regular (algebraMap A (FractionRing A))
      (Proofs.firstRow p).coeff (Proofs.secondRow p).coeff ((Proofs.firstRow p).coeff 0)
      p.natDegree i (Proofs.loop p i).1 (Proofs.loop p i).2.1 rows (Proofs.loop p i).2.2.1
      (Proofs.loop p i).2.2.2 := by
    induction i with
    | zero => exact ⟨_, Proofs.start p (by omega)⟩
    | succ i ih =>
      obtain ⟨rows, h⟩ := ih (by omega)
      exact ⟨_, h.step hf (by omega) (hl i (by omega))⟩
  obtain ⟨rows, h⟩ := h k le_rfl
  exact ⟨h.divisor_ne, h.divides hf (hl k le_rfl)⟩

end RouthHurwitz.Parametric
