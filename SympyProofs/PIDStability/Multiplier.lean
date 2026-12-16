import SympyProofs.PIDStability.Cast
import HexRealRootsTheory.SquareFreeCore

/-!
# The multiplier that makes the numerator even

With `N(0) ≠ 0`, the polynomial `multiplier N` has no roots on the imaginary axis, its product with
`N` is even, and its degree is at most that of `N`.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

private theorem comp_neg_neg {K : Type*} [Field K] (p : K[X]) : (p.comp (-X)).comp (-X) = p := by
  simp [comp_assoc]

/-- The factor of `p(-s)` left after removing what it shares with `p(s)`. -/
private theorem cofactor {K : Type*} [Field K] [DecidableEq K] {p c g : K[X]} {u : K}
    (h0 : p.coeff 0 ≠ 0) (hg : Associated g (EuclideanDomain.gcd p (p.comp (-X))))
    (hc : p.comp (-X) = C u * c * g) :
    IsCoprime (c.comp (-X)) c ∧ (p * c).comp (-X) = p * c ∧ c ≠ 0 ∧ c.natDegree ≤ p.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hq : p.comp (-X) ≠ 0 := fun h => hp (by rw [← comp_neg_neg p, h, zero_comp])
  obtain ⟨a, ha⟩ : g ∣ p := hg.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hg0 : g ≠ 0 := by rintro rfl; exact hp (by rw [ha, zero_mul])
  have hgc : g.coeff 0 ≠ 0 := by
    rw [ha, mul_coeff_zero] at h0
    exact left_ne_zero_of_mul h0
  -- the common factor is even
  have hdvd : g.comp (-X) ∣ g := by
    refine (EuclideanDomain.dvd_gcd ⟨(C u * c).comp (-X), ?_⟩ ⟨a.comp (-X), ?_⟩).trans hg.symm.dvd
    · rw [← mul_comp, mul_comm g, ← hc, comp_neg_neg]
    · rw [← mul_comp, ← ha]
  have heven : g.comp (-X) = g := by
    obtain ⟨e, he⟩ := hdvd
    have hs0 : g.comp (-X) ≠ 0 := fun h => hg0 (by rw [← comp_neg_neg g, h, zero_comp])
    have he0 : e ≠ 0 := by rintro rfl; exact hg0 (by rw [he, mul_zero])
    have hd := congrArg natDegree he
    rw [natDegree_mul hs0 he0, natDegree_comp, natDegree_neg, natDegree_X, mul_one] at hd
    rw [eq_C_of_natDegree_eq_zero (p := e) (by omega)] at he
    have h1 := congrArg (fun f : K[X] => f.coeff 0) he
    have h2 : (g.comp (-X)).coeff 0 = g.coeff 0 := by
      rw [coeff_zero_eq_eval_zero, eval_comp, coeff_zero_eq_eval_zero]
      simp
    simp only [mul_coeff_zero, h2, coeff_C_zero] at h1
    have h3 : e.coeff 0 = 1 := mul_left_cancel₀ hgc (by rw [← h1, mul_one])
    rw [h3, C_1, mul_one] at he
    exact he.symm
  have hp' : p = C u * c.comp (-X) * g := by
    conv_lhs => rw [← comp_neg_neg p, hc]
    simp [mul_comp, heven]
  have hu : u ≠ 0 := by rintro rfl; exact hp (by rw [hp']; simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : ∃ x y, g = p * x + p.comp (-X) * y := by
      obtain ⟨v, hv⟩ := hg.symm
      refine ⟨EuclideanDomain.gcdA p (p.comp (-X)) * v,
        EuclideanDomain.gcdB p (p.comp (-X)) * v, ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← EuclideanDomain.gcd_eq_gcd_ab, hv]
    obtain ⟨x, y, hxy⟩ := hid
    refine ⟨C u * x, C u * y, mul_right_cancel₀ hg0 ?_⟩
    rw [one_mul]
    conv_rhs => rw [hxy, hc, hp']
    ring
  · rw [mul_comp, hc]
    conv_rhs => rw [hp']
    ring
  · rintro rfl
    exact hq (by rw [hc]; simp)
  · have hdeg : (p.comp (-X)).natDegree = p.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    rw [← hdeg]
    refine natDegree_le_of_dvd ⟨C u * g, ?_⟩ hq
    rw [hc]
    ring

private theorem toPolyℚ_mirror (p : ZPoly) :
    HexPolyZTheory.toPolyℚ (mirror p) = (HexPolyZTheory.toPolyℚ p).comp (-X) := by
  ext n
  rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
  simp only [HexPolyZTheory.toPolyℚ, coeff_map, HexPolyTheory.coeff_toPolynomial, coeff_mirror,
    alternate_eq]
  simp [mul_comm]

/-- A real polynomial that has no common factor with its mirror image has no roots on the imaginary
axis, because `z` and `-z` are conjugate there. -/
private theorem re_ne_zero_of_isCoprime {c : ℝ[X]} (h : IsCoprime (c.comp (-X)) c) :
    ∀ z ∈ (toComplex c).roots, z.re ≠ 0 := by
  intro z hz hre
  have hroot : aeval z c = 0 := by
    have := isRoot_of_mem_roots hz
    rwa [IsRoot, toComplex, eval_map] at this
  have hneg : aeval (-z) c = 0 := by
    rw [show -z = (starRingEnd ℂ) z from Complex.ext (by simp [hre]) (by simp), aeval_conj, hroot,
      map_zero]
  obtain ⟨x, y, hxy⟩ := h
  have h := congrArg (aeval z) hxy
  simp [aeval_comp, hroot, hneg] at h

private theorem axisIm_eq_zero {p : ZPoly}
    (h : (HexPolyZTheory.toPolyℚ p).comp (-X) = HexPolyZTheory.toPolyℚ p) :
    toPolyℝ (axisIm p) = 0 := by
  ext k
  have h := congrArg (fun p : ℚ[X] => p.coeff (2 * k + 1)) h
  simp only [← toPolyℚ_mirror] at h
  simp only [HexPolyZTheory.toPolyℚ, coeff_map, HexPolyTheory.coeff_toPolynomial, coeff_mirror,
    alternate_eq, Int.coe_castRingHom, Int.cast_inj] at h
  rw [pow_succ, pow_mul] at h
  simp only [Int.reduceNeg, even_two, Even.neg_pow, one_pow, one_mul, neg_mul] at h
  rw [coeff_toPolyℝ, coeff_axisIm, show p.coeff (2 * k + 1) = 0 by omega]
  simp

private theorem rational_multiplier {N : ZPoly} (h0 : N.coeff 0 ≠ 0) :
    let n := HexPolyZTheory.toPolyℚ N
    let c := HexPolyZTheory.toPolyℚ (multiplier N)
    IsCoprime (c.comp (-X)) c ∧ (n * c).comp (-X) = n * c ∧ c ≠ 0 ∧
      c.natDegree ≤ n.natDegree := by
  have hassoc := HexPolyTheory.toPolynomial_gcd_associated (ZPoly.toRatPoly N)
    (ZPoly.toRatPoly (mirror N))
  rw [HexPolyZTheory.toPolynomial_toRatPoly, HexPolyZTheory.toPolynomial_toRatPoly,
    toPolyℚ_mirror] at hassoc
  have hdiv := DensePoly.div_mul_add_mod (ZPoly.toRatPoly (mirror N))
    (DensePoly.gcd (ZPoly.toRatPoly N) (ZPoly.toRatPoly (mirror N)))
  obtain ⟨u, hu⟩ := ZPoly.ratPolyPrimitivePart_rational_associate (ZPoly.toRatPoly (mirror N) /
    DensePoly.gcd (ZPoly.toRatPoly N) (ZPoly.toRatPoly (mirror N)))
  rw [DensePoly.mod_eq_zero_of_dvd _ _ (DensePoly.gcd_dvd_right _ _), hu] at hdiv
  have hc := congrArg HexPolyTheory.toPolynomial hdiv
  simp only [HexPolyTheory.toPolynomial_add, HexPolyTheory.toPolynomial_mul,
    HexPolyTheory.toPolynomial_zero, add_zero, HexPolyTheory.toPolynomial_scale,
    HexPolyZTheory.toPolynomial_toRatPoly, toPolyℚ_mirror] at hc
  exact cofactor (by simpa [HexPolyZTheory.toPolyℚ] using h0) hassoc hc.symm

theorem multiplier_spec {N : ZPoly} (h0 : N.coeff 0 ≠ 0) :
    toPolyℝ (multiplier N) ≠ 0 ∧ (∀ z ∈ (toComplex (toPolyℝ (multiplier N))).roots, z.re ≠ 0) ∧
      toPolyℝ (axisIm (N * multiplier N)) = 0 ∧ (multiplier N).natDegree ≤ N.natDegree := by
  obtain ⟨hcop, heven, hc0, hdeg⟩ := rational_multiplier h0
  have hnat (p : ZPoly) : (HexPolyZTheory.toPolyℚ p).natDegree = p.natDegree := by
    rw [← natDegree_cast, toPolyℝ_eq_map_toPolyℚ]
    exact (natDegree_map _).symm
  refine ⟨?_, re_ne_zero_of_isCoprime ?_, axisIm_eq_zero ?_, ?_⟩
  · rw [toPolyℝ_eq_map_toPolyℚ]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hc0
  · have h := hcop.map (mapRingHom (algebraMap ℚ ℝ))
    rw [coe_mapRingHom, map_comp, Polynomial.map_neg, map_X] at h
    rwa [toPolyℝ_eq_map_toPolyℚ]
  · have hmul : HexPolyZTheory.toPolyℚ (N * multiplier N) =
        HexPolyZTheory.toPolyℚ N * HexPolyZTheory.toPolyℚ (multiplier N) := by
      simp [HexPolyZTheory.toPolyℚ]
    rw [hmul, heven]
  · rwa [hnat, hnat] at hdeg

end PIDStability
