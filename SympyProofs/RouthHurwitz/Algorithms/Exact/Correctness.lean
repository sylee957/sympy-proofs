import SympyProofs.RouthHurwitz.Algorithms.Exact.Invariant
import SympyProofs.RouthHurwitz.Dense

/-! The sign changes of `Exact.run` count roots, `accepts` decides stability, and every division
is exact. Coefficients are read in `ℝ` through `algebraMap A ℝ`. -/
namespace RouthHurwitz.Exact
open Hex HexPolyTheory
variable {A : Type*} [CommRing A] [LinearOrder A] [Algebra A ℝ] [SMulPosStrictMono A ℝ]

private theorem natDegree_map (p : DensePoly A) :
    ((toPolynomial p).map (algebraMap A ℝ)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap_strictMono ℝ).injective,
    natDegree_toPolynomial]

private theorem map_ne_zero {p : DensePoly A} (hp : p ≠ 0) :
    (toPolynomial p).map (algebraMap A ℝ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (algebraMap_strictMono ℝ).injective).mpr (toPolynomial_ne_zero hp)

variable [IsStrictOrderedRing A] [Div A] [MulDivCancelClass A]

private theorem run_outcome (p : DensePoly A) (hp : p ≠ 0) :
    (run p).signChanges =
        (((toPolynomial p).map (algebraMap A ℝ)).map Complex.ofRealHom).rightCount ∧
      (((run p).degenerate = false ∧ (run p).signChanges = 0) ↔
        HurwitzStable ((toPolynomial p).map (algebraMap A ℝ))) := by
  rw [Proofs.run_eq]
  by_cases hn : p.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero ((natDegree_map p).trans hn)
    have hc := map_ne_zero hp
    rw [he] at hc ⊢
    have hc := Polynomial.C_ne_zero.mp hc
    generalize ((toPolynomial p).map (algebraMap A ℝ)).coeff 0 = c at hc
    simp [hn, Proofs.loop, Proofs.start, hp, HurwitzStable, hc]
  · have h := Proofs.Inv.loop (algebraMap_strictMono ℝ) p (natDegree_map p) p.natDegree
      (by omega) le_rfl
    rw [Nat.sub_self] at h
    obtain ⟨u, r, _, _, _, _, _, _, hm⟩ := h.table
    exact hm.finish (map_ne_zero hp)

/-- The sign changes count the roots in the open right half-plane, with multiplicity. -/
theorem run_signChanges_correct (p : DensePoly A) (hp : p ≠ 0) :
    (run p).signChanges =
      Polynomial.rightCount (((toPolynomial p).map (algebraMap A ℝ)).map Complex.ofRealHom) :=
  (run_outcome p hp).1

/-- If no row was zero before its repair, there are no roots on the imaginary axis. -/
theorem re_ne_zero_of_not_degenerate (p : DensePoly A) (hp : p ≠ 0)
    (h : (run p).degenerate = false) :
    ∀ z, (((toPolynomial p).map (algebraMap A ℝ)).map Complex.ofRealHom).IsRoot z → z.re ≠ 0 := by
  rw [Proofs.run_eq] at h
  by_cases hn : p.natDegree = 0
  · intro z hz
    have he := Polynomial.eq_C_of_natDegree_eq_zero ((natDegree_map p).trans hn)
    have hc := map_ne_zero hp
    rw [he] at hc hz
    rw [Polynomial.map_C, Polynomial.IsRoot, Polynomial.eval_C] at hz
    exact absurd (Complex.ofReal_eq_zero.mp hz) (Polynomial.C_ne_zero.mp hc)
  · have hinv := Proofs.Inv.loop (algebraMap_strictMono ℝ) p (natDegree_map p) p.natDegree
      (by omega) le_rfl
    rw [Nat.sub_self] at hinv
    obtain ⟨u, r, _, _, _, _, _, _, hm⟩ := hinv.table
    exact hm.re_ne_zero (map_ne_zero hp) h

/-- The test accepts exactly the stable polynomials. It rejects the zero polynomial. -/
theorem accepts_run_iff_hurwitzStable (p : DensePoly A) :
    accepts (run p) = true ↔ HurwitzStable ((toPolynomial p).map (algebraMap A ℝ)) := by
  by_cases hp : p = 0
  · subst p
    simp [Proofs.run_eq, Proofs.loop, Proofs.start, accepts, HurwitzStable]
    exact ⟨0, by simp⟩
  · simpa only [accepts, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, decide_eq_true_eq]
      using (run_outcome p hp).2

/-- In every pass, including those after a repair, the divisor is nonzero and divides each
numerator in the coefficient ring. -/
theorem run_exact_division (p : DensePoly A) (k : ℕ) (hk : k < p.natDegree) :
    let s := Proofs.loop p k
    Proofs.passDivisor s ≠ 0 ∧ ∀ j, Proofs.passDivisor s ∣
      Proofs.numerator s.1 (repair (p.natDegree - k) s.1 s.2.1) j := by
  have h := Proofs.Inv.loop (algebraMap_strictMono ℝ) p (natDegree_map p) k (by omega) hk.le
  rw [show p.natDegree - k = p.natDegree - (k+1) + 1 by omega] at h ⊢
  exact h.divisor (algebraMap_strictMono ℝ)

end RouthHurwitz.Exact
