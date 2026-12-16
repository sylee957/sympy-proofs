import SympyProofs.PIDStability.Criterion
import SympyProofs.RouthHurwitz.Exact.Correctness
import HexRealRootsTheory.ChainCorrespond

/-!
# Meaning of the polynomial operations

The integer polynomials of the program are read as real polynomials by `toPolyℝ`.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

theorem coeff_tabulate (n : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    (tabulate n f).coeff k = if k < n then f k else 0 := by
  rw [tabulate, DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?]
  by_cases h : k < n
  · simp [h]
  · simp [h]
    rfl

theorem coeff_eq_zero (p : ZPoly) {k : ℕ} (h : p.size ≤ k) : p.coeff k = 0 :=
  DensePoly.coeff_eq_zero_of_size_le p h

theorem coeff_axisRe (p : ZPoly) (k : ℕ) :
    (axisRe p).coeff k = alternate k * p.coeff (2 * k) := by
  rw [axisRe, coeff_tabulate]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero p (by omega), mul_zero]

theorem coeff_axisIm (p : ZPoly) (k : ℕ) :
    (axisIm p).coeff k = alternate k * p.coeff (2 * k + 1) := by
  rw [axisIm, coeff_tabulate]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero p (by omega), mul_zero]

theorem coeff_mirror (p : ZPoly) (k : ℕ) : (mirror p).coeff k = alternate k * p.coeff k := by
  rw [mirror, coeff_tabulate]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero p (by omega), mul_zero]

theorem isZero_iff (p : ZPoly) : p.isZero = true ↔ toPolyℝ p = 0 := by
  rw [DensePoly.isZero_eq_true_iff, toPolyℝ_eq_zero_iff]
  constructor
  · intro h
    apply DensePoly.ext_coeff
    intro n
    rw [coeff_eq_zero p (by omega), DensePoly.coeff_zero]
  · rintro rfl
    rfl

private theorem sum_split (g : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), g k =
      ∑ j ∈ Finset.range M, g (2 * j) + ∑ j ∈ Finset.range M, g (2 * j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem eval_cast (p : ZPoly) {M : ℕ} (hM : p.size < M) (z : ℂ) :
    (toComplex (toPolyℝ p)).eval z = ∑ k ∈ Finset.range M, (p.coeff k : ℂ) * z ^ k := by
  rw [eval_eq_sum_range' (n := M)]
  · simp
  · refine natDegree_map_le.trans_lt ?_
    rw [natDegree_toPolyℝ, DensePoly.natDegree_eq_size_sub_one]
    omega

theorem alternate_cast (k : ℕ) : ((alternate k : ℤ) : ℂ) = (-1) ^ k := by
  rw [alternate_eq]; push_cast; rfl

private theorem eval_ofReal (f : ℝ[X]) (x : ℝ) :
    ((f.eval x : ℝ) : ℂ) = (toComplex f).eval (x : ℂ) := by
  rw [toComplex, eval_map]
  exact (eval₂_at_apply Complex.ofRealHom x).symm

/-- `axisRe` and `axisIm` are the two parts on the imaginary axis. -/
theorem onAxis (p : ZPoly) : OnAxis (toPolyℝ p) (toPolyℝ (axisRe p)) (toPolyℝ (axisIm p)) := by
  intro ω
  have cast (q : ZPoly) (hq : q.size < p.size + 2) :
      (((toPolyℝ q).eval (ω ^ 2) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (p.size + 2), (q.coeff k : ℂ) * ((ω : ℂ) ^ 2) ^ k := by
    rw [← eval_cast q hq, ← Complex.ofReal_pow, eval_ofReal]
  have hsize (f : ℕ → ℤ) : (tabulate (p.size + 1) f).size < p.size + 2 := by
    have := DensePoly.size_ofCoeffs_le (Array.ofFn fun k : Fin (p.size + 1) => f k)
    rw [Array.size_ofFn] at this
    exact Nat.lt_succ_of_le this
  have hi (j : ℕ) : (Complex.I * ω) ^ (2 * j) = (-1) ^ j * ((ω : ℂ) ^ 2) ^ j := by
    rw [pow_mul, mul_pow, Complex.I_sq, mul_pow]
  rw [cast (axisRe p) (hsize _), cast (axisIm p) (hsize _), show (toPolyℝ p).map Complex.ofRealHom =
    toComplex (toPolyℝ p) from rfl, eval_cast p (M := 2 * (p.size + 2)) (by omega), sum_split,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_axisRe, hi]
    push_cast
    rw [alternate_cast]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_axisIm, pow_succ, hi]
    push_cast
    rw [alternate_cast]
    ring

/-- The Routh table counts the roots in the open right half-plane. -/
theorem rightRoots_eq (p : ZPoly) (hp : p ≠ 0) :
    rightRoots p = rightCount (toComplex (toPolyℝ p)) := by
  have hne : HexPolyZTheory.toPolynomial p ≠ 0 := fun h => hp (toPolyℝ_eq_zero_iff.mp (by
    rw [toPolyℝ, h, Polynomial.map_zero]))
  have hcoeff : (HexPolyZTheory.toPolynomial p).coeff = p.coeff :=
    funext fun n => HexPolyTheory.coeff_toPolynomial p n
  rw [rightRoots, ← hcoeff, ← HexPolyTheory.natDegree_toPolynomial p]
  exact RouthHurwitz.Exact.run_signChanges_correct RouthHurwitz.Exact.integers _ hne

theorem toPolyℝ_mirror (p : ZPoly) : toPolyℝ (mirror p) = (toPolyℝ p).comp (-X) := by
  ext n
  rw [coeff_toPolyℝ, coeff_mirror, show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff,
    coeff_toPolyℝ, alternate_eq]
  push_cast
  ring

theorem natDegree_cast (p : ZPoly) : (toPolyℝ p).natDegree = p.natDegree := natDegree_toPolyℝ p

end PIDStability
