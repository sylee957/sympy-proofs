import SympyProofs.PIDStability.Criterion
import SympyProofs.RouthHurwitz.Algorithms.Exact.Correctness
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

/-- The primitive part with positive leading coefficient differs from `p` by an integer factor. -/
theorem exists_scale_primitivePart (p : ZPoly) : ∃ e : ℤ,
    p = DensePoly.scale e (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart p)) := by
  have h := ZPoly.content_mul_primitivePart p
  rw [ZPoly.normalizePrimitiveSign]
  split_ifs
  · refine ⟨-ZPoly.content p, ?_⟩
    conv_lhs => rw [← h]
    apply DensePoly.ext_coeff
    intro n
    rw [DensePoly.coeff_scale _ _ _ (mul_zero _), DensePoly.coeff_scale _ _ _ (mul_zero _),
      DensePoly.coeff_scale _ _ _ (mul_zero _)]
    ring
  · exact ⟨_, h.symm⟩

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
    rightRoots p = rightCount (toComplex (toPolyℝ p)) :=
  RouthHurwitz.Exact.run_signChanges_correct p hp

theorem toPolyℝ_mirror (p : ZPoly) : toPolyℝ (mirror p) = (toPolyℝ p).comp (-X) := by
  ext n
  rw [coeff_toPolyℝ, coeff_mirror, show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff,
    coeff_toPolyℝ, alternate_eq]
  push_cast
  ring

theorem natDegree_cast (p : ZPoly) : (toPolyℝ p).natDegree = p.natDegree := natDegree_toPolyℝ p

/-- Horner's rule on integers, as a sum. -/
private theorem foldr_horner (a : ℤ) {d : ℕ} (hd : d ≠ 0) (l : List ℤ) :
    let s := l.foldr (fun c s => (s.1 * a + c * s.2, s.2 * d)) ((0 : ℤ), (1 : ℤ))
    (s.2 : ℝ) = d ^ l.length ∧
      (s.1 : ℝ) * d =
        d ^ l.length * ∑ i ∈ Finset.range l.length, (l.getD i 0 : ℝ) * (a / d) ^ i := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h2, h1⟩ := ih
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    simp only [List.foldr_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    push_cast
    rw [h2]
    refine ⟨(pow_succ _ _).symm, ?_⟩
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul]
    rw [add_mul, mul_right_comm, h1]
    field_simp

theorem scaledEval_eq (p : ZPoly) (a : ℤ) {d : ℕ} (hd : d ≠ 0) :
    (scaledEval p a d : ℝ) * d = d ^ p.size * (toPolyℝ p).eval (a / d : ℝ) := by
  have hlen : p.toArray.toList.length = p.size := DensePoly.length_toList p
  have h := (foldr_horner a hd p.toArray.toList).2
  rw [Array.foldr_toList, hlen] at h
  rw [scaledEval]
  split_ifs with h1
  · rw [h1, Nat.cast_one, one_pow, mul_one, one_mul, div_one, ← HexPolyTheory.eval_toPolynomial,
      toPolyℝ, ← eq_intCast (algebraMap ℤ ℝ), ← eq_intCast (algebraMap ℤ ℝ) a]
    exact (eval_map_algebraMap _ _ |>.trans (aeval_algebraMap_apply_eq_algebraMap_eval _ _)).symm
  rw [h, eval_eq_sum_range' (n := p.size + 1)
    (Nat.lt_succ_of_le ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => by
      rw [coeff_toPolyℝ, coeff_eq_zero p hk.le, Int.cast_zero])), Finset.sum_range_succ,
    coeff_toPolyℝ, coeff_eq_zero p le_rfl, Int.cast_zero, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_toPolyℝ, ← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

/-- `signAt` is the sign of the value. -/
theorem signAt_eq (p : ZPoly) (x : ℚ) : signAt p x = sgn ((toPolyℝ p).eval (x : ℝ)) := by
  have hd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have h := congrArg sgn (scaledEval_eq p x.num x.den_nz)
  rw [← Rat.cast_def, sgn_mul, sgn_mul, sgn_pos hd, sgn_pos (pow_pos hd _), mul_one, one_mul] at h
  rw [← h, signAt, sgn]
  rcases lt_trichotomy (scaledEval p x.num x.den) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, sign_neg (by exact_mod_cast h)]
    rfl
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h, sign_pos (by exact_mod_cast h)]
    rfl

theorem signAt_toRat (p : ZPoly) (x : Dyadic) :
    signAt p x.toRat = sgn ((toPolyℝ p).eval (Dyadic.toReal x)) := by
  rw [signAt_eq, toReal_eq_cast_toRat]

theorem sgn_evalDyadic (r : ZPoly) (x : Dyadic) :
    dyadicSign (r.evalDyadic x) = sgn ((toPolyℝ r).eval (Dyadic.toReal x)) := by
  have h := sign_dyadicSign (r.evalDyadic x)
  rw [toReal_evalDyadic] at h
  rw [sgn, ← h]
  cases r.evalDyadic x with
  | zero => simp [dyadicSign]
  | ofOdd n k hn =>
    simp only [dyadicSign]
    split_ifs <;> simp

/-- The sign changes are those that the theory of Sturm chains counts. -/
theorem variationsAt_eq (chain : Array ZPoly) (x : Dyadic) :
    variationsAt chain x = sturmVarAt chain x := by
  simp only [variationsAt, sturmVarAt, signAt_toRat, sgn_evalDyadic]

end PIDStability
