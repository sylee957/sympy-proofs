import SympyProofs.PIDStability.Cast
import SympyProofs.ComplexRouthHurwitz.Table.Counts
import HexRealRootsTheory.SquareFreeCore

/-!
# The multiplier that makes the numerator even

With `N(0) ≠ 0`, the polynomial of `multiplier N` has no roots on the imaginary axis, its product
with `N` is even, and its degree is at most that of `N`. The number is that of its roots in the open
right half-plane.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial RouthHurwitz.ComplexRouth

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

private theorem rational_reducedMirror {N : ZPoly} (h0 : N.coeff 0 ≠ 0) :
    let n := HexPolyZTheory.toPolyℚ N
    let c := HexPolyZTheory.toPolyℚ (reducedMirror N)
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

private theorem natDegree_toPolyℚ (p : ZPoly) :
    (HexPolyZTheory.toPolyℚ p).natDegree = p.natDegree := by
  rw [← natDegree_cast, toPolyℝ_eq_map_toPolyℚ]
  exact (natDegree_map _).symm

private theorem axisIm_mul_eq_zero {N c : ZPoly}
    (h : (HexPolyZTheory.toPolyℚ N * HexPolyZTheory.toPolyℚ c).comp (-X) =
      HexPolyZTheory.toPolyℚ N * HexPolyZTheory.toPolyℚ c) : toPolyℝ (axisIm (N * c)) = 0 := by
  have hmul : HexPolyZTheory.toPolyℚ (N * c) =
      HexPolyZTheory.toPolyℚ N * HexPolyZTheory.toPolyℚ c := by
    simp [HexPolyZTheory.toPolyℚ]
  exact axisIm_eq_zero (by rw [hmul, h])

/-- What the program needs of a multiplier `c` for the numerator `N`. -/
def Good (N c : ZPoly) : Prop :=
  toPolyℝ c ≠ 0 ∧ (∀ z ∈ (toComplex (toPolyℝ c)).roots, z.re ≠ 0) ∧
    toPolyℝ (axisIm (N * c)) = 0 ∧ c.natDegree ≤ N.natDegree

private theorem Good.with_rightRoots {N c : ZPoly} (h : Good N c) :
    Good N c ∧ rightRoots c = rightCount (toComplex (toPolyℝ c)) :=
  ⟨h, rightRoots_eq c fun h0 => h.1 (toPolyℝ_eq_zero_iff.mpr h0)⟩

private theorem good_reducedMirror {N : ZPoly} (h0 : N.coeff 0 ≠ 0) : Good N (reducedMirror N) := by
  obtain ⟨hcop, heven, hc0, hdeg⟩ := rational_reducedMirror h0
  refine ⟨?_, re_ne_zero_of_isCoprime ?_, axisIm_mul_eq_zero heven, ?_⟩
  · rw [toPolyℝ_eq_map_toPolyℚ]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hc0
  · have h := hcop.map (mapRingHom (algebraMap ℚ ℝ))
    rw [coe_mapRingHom, map_comp, Polynomial.map_neg, map_X] at h
    rwa [toPolyℝ_eq_map_toPolyℚ]
  · rwa [natDegree_toPolyℚ, natDegree_toPolyℚ] at hdeg

/-- Without roots on the imaginary axis, the whole mirror image is a multiplier. -/
private theorem good_mirror {N : ZPoly} (hN : toPolyℝ N ≠ 0)
    (h : ∀ z, (toComplex (toPolyℝ N)).IsRoot z → z.re ≠ 0) :
    Good N (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N))) := by
  obtain ⟨e, he⟩ := exists_scale_primitivePart (mirror N)
  set c := ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N))
  have hq : (HexPolyZTheory.toPolyℚ N).comp (-X) = C (e : ℚ) * HexPolyZTheory.toPolyℚ c := by
    rw [← toPolyℚ_mirror, he]
    simp [HexPolyZTheory.toPolyℚ, HexPolyTheory.toPolynomial_scale]
  have hr : (toPolyℝ N).comp (-X) = C (e : ℝ) * toPolyℝ c := by
    rw [← toPolyℝ_mirror, he, toPolyℝ_scale]
  have hr0 : (toPolyℝ N).comp (-X) ≠ 0 := fun h' => hN (by rw [← comp_neg_neg (toPolyℝ N), h',
    zero_comp])
  have he0 : (e : ℚ) ≠ 0 := by
    intro h'
    rw [hr, Int.cast_eq_zero.mp h'] at hr0
    simp at hr0
  refine ⟨?_, fun z hz hre => ?_, axisIm_mul_eq_zero ?_, ?_⟩
  · rw [hr] at hr0
    exact right_ne_zero_of_mul hr0
  · have hroot : aeval z (toPolyℝ c) = 0 := by
      have := isRoot_of_mem_roots hz
      rwa [IsRoot, toComplex, eval_map] at this
    refine h (-z) ?_ (by simp [hre])
    have hz := congrArg (aeval z) hr
    rw [aeval_comp, map_mul, hroot, mul_zero] at hz
    rw [IsRoot, toComplex, eval_map]
    change eval₂ (algebraMap ℝ ℂ) (-z) _ = 0
    simpa [aeval_def] using hz
  · have hn : HexPolyZTheory.toPolyℚ N = C (e : ℚ) * (HexPolyZTheory.toPolyℚ c).comp (-X) := by
      conv_lhs => rw [← comp_neg_neg (HexPolyZTheory.toPolyℚ N), hq]
      simp [mul_comp]
    rw [mul_comp, hq]
    conv_rhs => rw [hn]
    ring
  · have hd := congrArg natDegree hq
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_C_mul he0,
      natDegree_toPolyℚ, natDegree_toPolyℚ] at hd
    exact hd.ge

/-- Without roots on the imaginary axis, the right roots of the mirror image are the roots that are
not right roots. -/
private theorem rightCount_mirror {N : ZPoly} (hN : N ≠ 0)
    (h : ∀ z, (toComplex (toPolyℝ N)).IsRoot z → z.re ≠ 0) :
    rightCount (toComplex (toPolyℝ
        (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N))))) =
      N.natDegree - rightRoots N := by
  obtain ⟨e, he⟩ := exists_scale_primitivePart (mirror N)
  set c := ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N))
  have hN' : toPolyℝ N ≠ 0 := fun h => hN (toPolyℝ_eq_zero_iff.mp h)
  have hr : (toPolyℝ N).comp (-X) = C (e : ℝ) * toPolyℝ c := by
    rw [← toPolyℝ_mirror, he, toPolyℝ_scale]
  have he0 : (e : ℂ) ≠ 0 := by
    intro h'
    rw [Int.cast_eq_zero.mp h', Int.cast_zero, C_0, zero_mul] at hr
    exact hN' (by rw [← comp_neg_neg (toPolyℝ N), hr, zero_comp])
  have hmap : (toComplex (toPolyℝ N)).comp (-X) = C (e : ℂ) * toComplex (toPolyℝ c) := by
    have := congrArg toComplex hr
    simpa [toComplex, map_comp] using this
  have hleft : leftCount (toComplex (toPolyℝ N)) = rightCount (toComplex (toPolyℝ c)) := by
    rw [leftCount_eq_right_neg, hmap, (counts_C_mul _ _ he0).1]
  have haxis : axisCount (toComplex (toPolyℝ N)) = 0 := by
    rw [axisCount, regionCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun z hz => h z (isRoot_of_mem_roots hz)
  have hsum := counts_partition (toComplex (toPolyℝ N))
  have hdeg : (toComplex (toPolyℝ N)).natDegree = N.natDegree :=
    (natDegree_map _).trans (natDegree_cast N)
  rw [hleft, haxis, hdeg] at hsum
  rw [rightRoots_eq N hN]
  omega

theorem multiplier_spec {N : ZPoly} (h0 : N.coeff 0 ≠ 0) :
    Good N (multiplier N).1 ∧
      (multiplier N).2 = rightCount (toComplex (toPolyℝ (multiplier N).1)) := by
  by_cases h : (RouthHurwitz.Exact.run N).degenerate = true
  · have hm : multiplier N = (reducedMirror N, rightRoots (reducedMirror N)) := by
      rw [multiplier, ite_eq_left h]
    have hgood := good_reducedMirror h0
    generalize reducedMirror N = c at hm hgood
    rw [hm]
    exact hgood.with_rightRoots
  · have hm : multiplier N = (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N)),
        N.natDegree - rightRoots N) := by
      rw [multiplier, ite_eq_right h, rightRoots]
    have hN : N ≠ 0 := by
      rintro rfl
      exact h0 (DensePoly.coeff_zero 0)
    have hax := RouthHurwitz.Exact.re_ne_zero_of_not_degenerate N hN (by simpa using h)
    rw [hm]
    exact ⟨good_mirror (fun h => hN (toPolyℝ_eq_zero_iff.mp h)) hax,
      (rightCount_mirror hN hax).symm⟩

end PIDStability
