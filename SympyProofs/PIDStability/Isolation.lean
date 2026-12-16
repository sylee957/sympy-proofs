import SympyProofs.PIDStability.Cast
import HexRealRootsTheory.Drivers
import HexRealRootsTheory.LiteralChain
import HexRealRootsTheory.SquareFreeCore

/-!
# Roots named by isolating intervals

`isolate` always succeeds on a nonzero squarefree polynomial. Its intervals to the right of zero
hold exactly the positive roots of `r`, in increasing order, and `gapSigns` gives the sign of `r`
between them.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

/-- The root of `c` in the interval `I`, if there is one. -/
noncomputable def rootIn (c : ZPoly) (I : DyadicInterval) : ℝ :=
  open Classical in
  if h : ∃ x, (toPolyℝ c).IsRoot x ∧ Literal.InInterval I x then h.choose else 0

/-- What an isolation means: every interval holds one root, and every root is in some interval. -/
structure Isolates (c : ZPoly) (l : List DyadicInterval) : Prop where
  sorted : l.Pairwise fun I J => I.upper ≤ J.lower
  unique : ∀ I ∈ l, ∃! x, (toPolyℝ c).IsRoot x ∧ Literal.InInterval I x
  complete : ∀ x, (toPolyℝ c).IsRoot x → ∃ I ∈ l, Literal.InInterval I x

theorem isolate_sound {c : ZPoly} (h0 : c ≠ 0) (hc : ZPoly.SquareFreeRat c) :
    Isolates c (isolate c) := by
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (isolateSturm?_isSome c h0 hc)
  rw [isolate, hout]
  refine ⟨?_, fun I hI => ?_, fun x hx => ?_⟩
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using out.ordered ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij
  · obtain ⟨iso, -, rfl⟩ := List.mem_map.mp hI
    exact iso.exists_unique_root hc
  · obtain ⟨iso, ⟨hiso, hx'⟩, -⟩ := out.isolates h0 hc x hx
    exact ⟨_, List.mem_map.mpr ⟨iso, hiso, rfl⟩, hx'⟩

namespace Isolates
variable {c : ZPoly} {l : List DyadicInterval} (H : Isolates c l)
include H

theorem rootIn_spec {I : DyadicInterval} (hI : I ∈ l) :
    (toPolyℝ c).IsRoot (rootIn c I) ∧ Literal.InInterval I (rootIn c I) := by
  have h := (H.unique I hI).exists
  rw [rootIn, dite_eq_left h]
  exact h.choose_spec

theorem eq_rootIn {I : DyadicInterval} (hI : I ∈ l) {x : ℝ} (hx : (toPolyℝ c).IsRoot x)
    (hx' : Literal.InInterval I x) : x = rootIn c I :=
  (H.unique I hI).unique ⟨hx, hx'⟩ (H.rootIn_spec hI)

end Isolates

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

/-- `signAfter` is the sign of the polynomial on some interval that starts at the given point. -/
theorem sgn_signAfter (x : Dyadic) (n : ℕ) {r : ZPoly} (hn : (toPolyℝ r).natDegree ≤ n) :
    ∃ b, Dyadic.toReal x < b ∧
      ∀ t, Dyadic.toReal x < t → t < b → sgn ((toPolyℝ r).eval t) = signAfter x n r := by
  induction n generalizing r with
  | zero =>
    refine ⟨Dyadic.toReal x + 1, by linarith, fun t _ _ => ?_⟩
    rw [signAfter, sgn_evalDyadic, eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hn), eval_C, eval_C]
  | succ n ih =>
    rw [signAfter, sgn_evalDyadic]
    split_ifs with h
    · have h0 : (toPolyℝ r).eval (Dyadic.toReal x) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [sgn_neg h'] at h
          omega
        · rw [sgn_pos h'] at h
          omega
      obtain ⟨b, hb, hsign⟩ := ih (r := DensePoly.derivative r) (by
        rw [toPolyℝ_derivative]
        exact (natDegree_derivative_le _).trans (by omega))
      refine ⟨b, hb, fun t hxt htb => ?_⟩
      -- the mean value theorem turns the sign of the derivative into the sign of `r`
      obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope (fun t => (toPolyℝ r).eval t) hxt
        (toPolyℝ r).continuous.continuousOn (toPolyℝ r).differentiable.differentiableOn
      have hpos : 0 < t - Dyadic.toReal x := by linarith
      rw [Polynomial.deriv, h0, sub_zero, eq_div_iff hpos.ne'] at hslope
      rw [← hslope, sgn_mul, sgn_pos hpos, mul_one, ← hsign s hs.1 (hs.2.trans htb),
        toPolyℝ_derivative]
    · have hne : (toPolyℝ r).eval (Dyadic.toReal x) ≠ 0 := fun h' => h (by rw [h']; simp [sgn])
      rcases lt_or_gt_of_ne hne with h' | h'
      · obtain ⟨b, hb, hlt⟩ := (nhdsGT_basis _).eventually_iff.mp
          (nhdsWithin_le_nhds ((toPolyℝ r).continuous.continuousAt.eventually_lt_const h'))
        exact ⟨b, hb, fun t h1 h2 => by rw [sgn_neg h', sgn_neg (hlt ⟨h1, h2⟩)]⟩
      · obtain ⟨b, hb, hlt⟩ := (nhdsGT_basis _).eventually_iff.mp
          (nhdsWithin_le_nhds ((toPolyℝ r).continuous.continuousAt.eventually_const_lt h'))
        exact ⟨b, hb, fun t h1 h2 => by rw [sgn_pos h', sgn_pos (hlt ⟨h1, h2⟩)]⟩

theorem gaps_gapSigns {c r : ZPoly} {l : List DyadicInterval}
    (hspec : ∀ I ∈ l, Literal.InInterval I (rootIn c I))
    (hsort : l.Pairwise fun I J => I.upper ≤ J.lower) (last : Dyadic)
    (hlast : ∀ I ∈ l, last ≤ I.lower) (a : ℝ) (ha : a ≤ Dyadic.toReal last) :
    Gaps (toPolyℝ r) a (l.map (rootIn c)) (gapSigns r last l) := by
  induction l generalizing last a with
  | nil =>
    refine ⟨Dyadic.toReal (last + Dyadic.ofInt 1), ?_, ?_⟩
    · rw [toReal_add, toReal_ofInt]
      push_cast
      linarith
    · rw [gapSigns, sgn_evalDyadic]
  | cons I l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hI := hspec I (by simp)
    obtain ⟨b, hb, hsign⟩ := sgn_signAfter I.lower r.natDegree (natDegree_cast r).le
    obtain ⟨t, hlt, htb⟩ := exists_between (lt_min hb hI.1)
    refine ⟨t, (ha.trans (toReal_le_toReal (hlast I (by simp)))).trans_lt hlt,
      htb.trans_le (min_le_right _ _), gapSigns r I.upper l, ?_, ?_⟩
    · rw [gapSigns, hsign t hlt (htb.trans_le (min_le_left _ _))]
    · exact ih (fun J hJ => hspec J (by simp [hJ])) hs.2 I.upper hs.1 _ hI.2

theorem isRoot_squareFreeCore {r : ZPoly} (hr : toPolyℝ r ≠ 0) (x : ℝ) :
    (toPolyℝ (ZPoly.squareFreeCore r)).IsRoot x ↔ (toPolyℝ r).eval x = 0 := by
  have h := aevalIff_squareFreeCore (fun h => hr (toPolyℝ_eq_zero_iff.mpr h)) x
  rwa [aeval_eq_eval_toPolyℝ, aeval_eq_eval_toPolyℝ] at h

theorem isRoot_withZero (c : ZPoly) (x : ℝ) :
    (toPolyℝ (withZero c)).IsRoot x ↔ x = 0 ∨ (toPolyℝ c).IsRoot x := by
  rw [withZero]
  split_ifs with h
  · refine ⟨Or.inr, ?_⟩
    rintro (rfl | hx)
    · rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_toPolyℝ, h, Int.cast_zero]
    · exact hx
  · rw [toPolyℝ_shift, pow_one, IsRoot, eval_mul, eval_X, mul_eq_zero, IsRoot]

theorem withZero_squarefree {c : ZPoly} (h0 : c ≠ 0) (hc : ZPoly.SquareFreeRat c) :
    withZero c ≠ 0 ∧ ZPoly.SquareFreeRat (withZero c) := by
  rw [withZero]
  split_ifs with h
  · exact ⟨h0, hc⟩
  have hne : DensePoly.shift 1 c ≠ 0 := by
    rw [Ne, ← toPolyℝ_eq_zero_iff, toPolyℝ_shift, pow_one]
    exact mul_ne_zero X_ne_zero fun h' => h0 (toPolyℝ_eq_zero_iff.mp h')
  refine ⟨hne, (squareFreeRat_iff _ hne).mpr ?_⟩
  have hX : toPolyℚ (DensePoly.shift 1 c) = X * toPolyℚ c := by
    ext k
    rw [coeff_toPolyℚ, DensePoly.coeff_shift]
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_X_zero, zero_mul]
      exact Int.cast_zero
    | succ k => simp [coeff_X_mul]
  rw [hX, squarefree_mul_iff]
  refine ⟨irreducible_X.isRelPrime_iff_not_dvd.mpr fun hd => h ?_, irreducible_X.squarefree,
    (squareFreeRat_iff c h0).mp hc⟩
  simpa using X_dvd_iff.mp hd

/-- The intervals to the right of zero name the positive roots of `r`. -/
theorem positive_roots {r : ZPoly} (hr : toPolyℝ r ≠ 0) :
    let c := withZero (ZPoly.squareFreeCore r)
    let pos := (isolate c).filter fun I => 0 ≤ I.lower
    Isolates c (isolate c) ∧ (0 :: pos.map (rootIn c)).Pairwise (· < ·) ∧
      (∀ u ∈ pos.map (rootIn c), (toPolyℝ r).eval u = 0) ∧
      (∀ x, 0 < x → (toPolyℝ r).eval x = 0 → x ∈ pos.map (rootIn c)) ∧
      Gaps (toPolyℝ r) 0 (pos.map (rootIn c)) (gapSigns r 0 pos) := by
  intro c pos
  have hne : r ≠ 0 := fun h => hr (toPolyℝ_eq_zero_iff.mpr h)
  have hc := withZero_squarefree (ZPoly.squareFreeCore_ne_zero r hne)
    (ZPoly.squareFreeRat_squareFreeCore r hne)
  have H : Isolates c (isolate c) := isolate_sound hc.1 hc.2
  have hroot (x : ℝ) : (toPolyℝ c).IsRoot x ↔ x = 0 ∨ (toPolyℝ r).eval x = 0 := by
    rw [isRoot_withZero, isRoot_squareFreeCore hr]
  have hpos {I : DyadicInterval} : I ∈ pos ↔ I ∈ isolate c ∧ 0 ≤ I.lower := by simp [pos]
  have hlow {I : DyadicInterval} (h : 0 ≤ I.lower) : 0 ≤ Dyadic.toReal I.lower := by
    simpa using toReal_le_toReal h
  have hsorted : pos.Pairwise fun I J => I.upper ≤ J.lower := H.sorted.filter _
  have hspec (I : DyadicInterval) (hI : I ∈ pos) := H.rootIn_spec (hpos.mp hI).1
  have hgt (I : DyadicInterval) (hI : I ∈ pos) : 0 < rootIn c I :=
    (hlow (hpos.mp hI).2).trans_lt (hspec I hI).2.1
  refine ⟨H, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hu
    exact hgt I hI
  · rw [List.pairwise_map]
    refine hsorted.imp_of_mem fun hI hJ hIJ => ?_
    exact ((hspec _ hI).2.2.trans (toReal_le_toReal hIJ)).trans_lt (hspec _ hJ).2.1
  · intro u hu
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hu
    exact ((hroot _).mp (hspec I hI).1).resolve_left (hgt I hI).ne'
  · intro x hx hx0
    have hxr : (toPolyℝ c).IsRoot x := (hroot x).mpr (Or.inr hx0)
    have h0r : (toPolyℝ c).IsRoot 0 := (hroot 0).mpr (Or.inl rfl)
    obtain ⟨I, hI, hxI⟩ := H.complete x hxr
    refine List.mem_map.mpr ⟨I, hpos.mpr ⟨hI, ?_⟩, (H.eq_rootIn hI hxr hxI).symm⟩
    by_contra hneg
    have hlt : Dyadic.toReal I.lower < 0 := by
      simpa using toReal_lt_toReal (Dyadic.not_le.mp hneg)
    exact hx.ne' ((H.eq_rootIn hI hxr hxI).trans
      (H.eq_rootIn hI h0r ⟨hlt, hx.le.trans hxI.2⟩).symm)
  · exact gaps_gapSigns (fun I hI => (hspec I hI).2) hsorted 0
      (fun I hI => (hpos.mp hI).2) 0 (by simp)

end PIDStability
