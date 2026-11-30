module

public import SympyProofs.Calculus.RischExpLog.Step.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import SympyProofs.Calculus.RischExpLog.Bridge.Resultant
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import HexMvPolyTheory.Aeval
public import Mathlib.Tactic.Ring
import all SympyProofs.Calculus.RischExpLog.Step.Program

/-! One step of a tower. An element of `K (n + 1)` is a quotient of two polynomials in the
newest generator, variable `0`, over `K n`. `split` computes the coprime numerator and the
monic denominator, and `join` evaluates them back. Both are specified through the injective
`stepHom : K (n + 1) →+* RatFunc (K n)`: `split` gives `RatFunc.num` and `RatFunc.denom`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

variable {n : ℕ}

namespace K

/-- Polynomials in `n` variables into `K n`. -/
noncomputable def polyEmbed : MvPolynomial (Fin n) ℤ →+* K n :=
  (equiv (n := n)).symm.toRingHom.comp (algebraMap _ (Model ℤ n))

theorem polyEmbed_injective : Function.Injective (polyEmbed (n := n)) :=
  (equiv (n := n)).symm.injective.comp (IsFractionRing.injective _ _)

theorem polyEmbed_comp : (polyEmbed (n := n)).comp (HexMvPolyTheory.equiv).toRingHom =
    ofPolyHom := by
  ext p
  apply (equiv (n := n)).injective
  simp [polyEmbed, Poly.toModel]

/-- Polynomials in `n + 1` variables as rational functions in variable `0` over `K n`. -/
noncomputable def ratEmbed : MvPolynomial (Fin (n + 1)) ℤ →+* RatFunc (K n) :=
  (algebraMap (Polynomial (K n)) (RatFunc (K n))).comp
    ((Polynomial.mapRingHom polyEmbed).comp (MvPolynomial.finSuccEquiv ℤ n).toRingHom)

theorem ratEmbed_injective : Function.Injective (ratEmbed (n := n)) :=
  (IsFractionRing.injective _ _).comp
    ((Polynomial.map_injective _ polyEmbed_injective).comp
      (MvPolynomial.finSuccEquiv ℤ n).injective)

/-- The step view: `K (n + 1)` as rational functions in the newest generator over `K n`. -/
noncomputable def stepHom : K (n + 1) →+* RatFunc (K n) :=
  (IsFractionRing.lift ratEmbed_injective).comp toModelHom

theorem stepHom_injective : Function.Injective (stepHom (n := n)) := by
  intro x y h
  apply toModel_injective
  exact (IsFractionRing.lift (K := Model ℤ (n + 1))
    (ratEmbed_injective (n := n))).injective h

theorem toPolynomial_polyView (p : Poly (n + 1)) :
    Bridge.toPolynomial (polyView p) =
      Polynomial.map ofPolyHom (Bridge.toPolynomial (Poly.toUni p)) := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

theorem ratEmbed_toMvPolynomial (p : Poly (n + 1)) :
    ratEmbed (HexMvPolyTheory.toMvPolynomial p) =
      algebraMap _ _ (Bridge.toPolynomial (polyView p)) := by
  change algebraMap _ _ (Polynomial.map polyEmbed
    (MvPolynomial.finSuccEquiv ℤ n (HexMvPolyTheory.toMvPolynomial p))) = _
  congr 1
  rw [← BridgeMv.recursiveMap_toUnivariate (cmp' := lexArray), BridgeMv.recursiveMap,
    Polynomial.map_map, polyEmbed_comp, toPolynomial_polyView]
  rfl

theorem stepHom_mk (a : Frac (n + 1)) :
    stepHom (mk a) = algebraMap _ _ (Bridge.toPolynomial (polyView a.num)) /
      algebraMap _ _ (Bridge.toPolynomial (polyView a.den)) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_mk, Frac.toModel,
    Poly.toModel, map_div₀, IsFractionRing.lift_algebraMap, ratEmbed_toMvPolynomial]

theorem stepHom_ofPoly (p : Poly (n + 1)) :
    stepHom (ofPoly p) = ratEmbed (HexMvPolyTheory.toMvPolynomial p) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_ofPoly, Poly.toModel,
    IsFractionRing.lift_algebraMap]

theorem stepHom_gen_zero :
    stepHom (gen 0 : K (n + 1)) =
      algebraMap (Polynomial (K n)) (RatFunc (K n)) Polynomial.X := by
  rw [gen, stepHom_ofPoly]
  change algebraMap _ _ (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv ℤ n
    (HexMvPolyTheory.toMvPolynomial (Poly.X 0)))) = _
  simp [Poly.X, MvPolynomial.finSuccEquiv_X_zero]

/-- The constants `K n` as constant rational functions. -/
noncomputable def cst : K n →+* RatFunc (K n) :=
  (algebraMap (Polynomial (K n)) (RatFunc (K n))).comp Polynomial.C

theorem toPolynomial_polyView_lift (p : Poly n) :
    Bridge.toPolynomial (polyView (Poly.lift p)) = Polynomial.C (ofPoly p) := by
  rw [toPolynomial_polyView, Poly.lift, Poly.toUni, Poly.ofUni,
    MvPoly.toUnivariate_ofUnivariate, Bridge.toPolynomial_C, Polynomial.map_C]
  rfl

theorem stepHom_mk_lift (a : Frac n) :
    stepHom (mk ⟨Poly.lift a.num, Poly.lift a.den⟩) = cst (mk a) := by
  rw [stepHom_mk, toPolynomial_polyView_lift, toPolynomial_polyView_lift, mk_eq_div, map_div₀]
  rfl

theorem stepHom_lift (x : K n) : stepHom (lift x) = cst x := by
  induction x using ind with
  | h a => rw [lift_mk]; exact stepHom_mk_lift a

theorem stepHom_evalGen (P : DensePoly (K n)) :
    stepHom (evalGen P) = algebraMap _ _ (Bridge.toPolynomial P) := by
  have hsum : Bridge.toPolynomial P =
      ∑ i ∈ Finset.range P.size, Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
    ext i : 2
    rw [Bridge.coeff_toPolynomial, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rfl
    · exact DensePoly.coeff_eq_zero_of_size_le P (Nat.le_of_not_gt hi)
  rw [hsum, evalGen, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, stepHom_lift, stepHom_gen_zero, map_mul, map_pow]
  rfl

theorem stepHom_join (N D : DensePoly (K n)) :
    stepHom (join N D) = algebraMap _ (RatFunc (K n)) (Bridge.toPolynomial N) /
      algebraMap _ _ (Bridge.toPolynomial D) := by
  rw [join, map_div₀, stepHom_evalGen, stepHom_evalGen]

theorem canonical_spec (P Q : DensePoly (K n)) :
    Bridge.toPolynomial (canonical P Q).1 = (algebraMap _ (RatFunc (K n))
        (Bridge.toPolynomial P) / algebraMap _ _ (Bridge.toPolynomial Q)).num ∧
      Bridge.toPolynomial (canonical P Q).2 = (algebraMap _ (RatFunc (K n))
        (Bridge.toPolynomial P) / algebraMap _ _ (Bridge.toPolynomial Q)).denom := by
  unfold canonical
  split
  · rename_i hQ
    have hQ0 : Q = 0 := by simpa using hQ
    subst hQ0
    simp [Bridge.toPolynomial_C]
  · rename_i hQ
    have hQ0 : Q ≠ 0 := by simpa using hQ
    have hQ' : Bridge.toPolynomial Q ≠ 0 := fun h0 =>
      hQ0 (Bridge.toPolynomial_injective (by rw [h0, Bridge.toPolynomial_zero]))
    dsimp only
    set P' := Bridge.toPolynomial P
    set Q' := Bridge.toPolynomial Q
    have hG : gcd P' Q' ≠ 0 := fun h0 => hQ' ((gcd_eq_zero_iff P' Q').mp h0).2
    have hassoc : Associated (Bridge.toPolynomial (DensePoly.gcd P Q)) (gcd P' Q') :=
      (Bridge.toPolynomial_gcd_associated P Q).trans
        (associated_of_dvd_dvd
          (dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
          (EuclideanDomain.dvd_gcd (gcd_dvd_left _ _) (gcd_dvd_right _ _)))
    obtain ⟨u, hu⟩ := hassoc
    have hg0 : DensePoly.gcd P Q ≠ 0 := fun h0 => hG (by rw [← hu, h0, Bridge.toPolynomial_zero,
      zero_mul])
    have hdvdP : Bridge.toPolynomial (DensePoly.gcd P Q) ∣ P' :=
      (Associated.dvd_iff_dvd_left ⟨u, hu⟩).mpr (gcd_dvd_left _ _)
    have hdvdQ : Bridge.toPolynomial (DensePoly.gcd P Q) ∣ Q' :=
      (Associated.dvd_iff_dvd_left ⟨u, hu⟩).mpr (gcd_dvd_right _ _)
    have hg' : Bridge.toPolynomial (DensePoly.gcd P Q) ≠ 0 := fun h0 => hG (by rw [← hu, h0,
      zero_mul])
    have key : ∀ A : Polynomial (K n), gcd P' Q' ∣ A →
        A / Bridge.toPolynomial (DensePoly.gcd P Q) = A / gcd P' Q' * ↑u := by
      intro A hA
      symm
      apply EuclideanDomain.eq_div_of_mul_eq_left hg'
      rw [mul_assoc, ← mul_comm (Bridge.toPolynomial (DensePoly.gcd P Q)), hu,
        mul_comm, EuclideanDomain.mul_div_cancel' hG hA]
    rw [Bridge.toPolynomial_scale, Bridge.toPolynomial_scale,
      Bridge.toPolynomial_div_of_dvd hg0 hdvdP, Bridge.toPolynomial_div_of_dvd hg0 hdvdQ,
      ← Bridge.leadingCoeff_toPolynomial,
      Bridge.toPolynomial_div_of_dvd hg0 hdvdQ, key P' (gcd_dvd_left _ _),
      key Q' (gcd_dvd_right _ _), RatFunc.num_div, RatFunc.denom_div _ hQ']
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hcu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_inv,
      Polynomial.C_mul]
    have hc0 : c ≠ 0 := hc.ne_zero
    have hcancel : ∀ (a : K n) (A : Polynomial (K n)),
        Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c) = Polynomial.C a * A := by
      intro a A
      calc Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c)
          = Polynomial.C a * A * (Polynomial.C c⁻¹ * Polynomial.C c) := by ring
        _ = Polynomial.C a * A := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, mul_one]
    exact ⟨by convert hcancel _ _, by convert hcancel _ _⟩

/-- `atPoint` as a ring homomorphism. -/
noncomputable def atPointHom : Poly n →+* K 0 :=
  (ofPolyHom.comp (algebraMap ℤ (Poly 0))).comp
    (HexMvPolyTheory.eval₂Hom (RingHom.id ℤ) point)

theorem atPointHom_apply (c : Poly n) : atPointHom c = atPoint c := by
  simp only [atPointHom, RingHom.comp_apply, HexMvPolyTheory.eval₂Hom_apply,
    HexMvPolyTheory.algebraMap_apply, ofPolyHom_apply, atPoint, Poly.C]
  rfl

theorem atPointHom_ne_zero {c : Poly n} (h : MvPoly.eval point c ≠ 0) : atPointHom c ≠ 0 := by
  rw [atPointHom_apply, atPoint, Ne, ofPoly_eq_zero]
  intro h0
  apply h
  simpa [Poly.C, MvPoly.coeff_C] using congrArg (fun p : Poly 0 => p.coeff Mono.zero) h0

/-- `modAt` as a ring homomorphism. -/
noncomputable def modAtHom : Poly n →+* ZMod64 modPrime :=
  (Int.castRingHom (ZMod64 modPrime)).comp (HexMvPolyTheory.eval₂Hom (RingHom.id ℤ) point)

theorem modAtHom_apply (c : Poly n) : modAtHom c = modAt c := by
  simp only [modAtHom, RingHom.comp_apply, HexMvPolyTheory.eval₂Hom_apply, eq_intCast, modAt]
  rfl

/-- What `coprimeAt` shows: the two parts are coprime over `K n`, and the second is not `0`. -/
theorem coprimeAt_spec {p q : Poly (n + 1)} (h : coprimeAt p q = true) :
    IsCoprime (Bridge.toPolynomial (polyView p)) (Bridge.toPolynomial (polyView q)) ∧
      polyView q ≠ 0 := by
  have hinj : Function.Injective (ofPolyHom (n := n)) := ofPoly_injective
  have hne : ∀ c : Poly (n + 1), (Poly.toUni c).size ≠ 0 → polyView c ≠ 0 := by
    intro c hc h0
    have h1 := toPolynomial_polyView c
    rw [h0, Bridge.toPolynomial_zero] at h1
    have h2 : Bridge.toPolynomial (Poly.toUni c) ≠ 0 := fun h3 => hc (by
      rw [Bridge.toPolynomial_injective (h3.trans Bridge.toPolynomial_zero.symm),
        DensePoly.size_zero])
    exact (Polynomial.map_ne_zero_iff hinj).mpr h2 h1.symm
  have hunit : ∀ c : Poly (n + 1), (Poly.toUni c).size = 1 →
      IsUnit (Bridge.toPolynomial (polyView c)) := by
    intro c hc
    have h0 : Bridge.toPolynomial (polyView c) ≠ 0 := fun h0 =>
      hne c (by omega) (Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm))
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree h0,
      toPolynomial_polyView, Polynomial.natDegree_map_eq_of_injective hinj,
      Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one, hc]
    rfl
  have hcop : ∀ {x y : Polynomial (K n)}, IsUnit y → IsCoprime x y := by
    rintro x y ⟨u, rfl⟩
    exact ⟨0, ↑u⁻¹, by simp⟩
  simp only [coprimeAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with (hQ | ⟨hP, hQ⟩) | ⟨⟨hp, hq⟩, hr⟩
  · exact ⟨hcop (hunit q hQ), hne q (by omega)⟩
  · exact ⟨(hcop (hunit p hP)).symm, hne q hQ⟩
  have hlc : ∀ c : Poly (n + 1), MvPoly.eval point (Poly.toUni c).leadingCoeff ≠ 0 →
      atPointHom (Bridge.toPolynomial (Poly.toUni c)).leadingCoeff ≠ 0 := fun c hc => by
    rw [Bridge.leadingCoeff_toPolynomial]; exact atPointHom_ne_zero hc
  have hmap : ∀ c : Poly (n + 1), Bridge.toPolynomial
      (DensePoly.ofCoeffs ((Poly.toUni c).toArray.map atPoint)) =
        (Bridge.toPolynomial (Poly.toUni c)).map atPointHom := by
    intro c
    rw [← Bridge.toPolynomial_ofCoeffs_map,
      show (⇑atPointHom : Poly n → K 0) = atPoint from funext atPointHom_apply]
  have hA : (Bridge.toPolynomial (Poly.toUni p)).resultant (Bridge.toPolynomial (Poly.toUni q))
      (Bridge.toPolynomial (Poly.toUni p)).natDegree
      (Bridge.toPolynomial (Poly.toUni q)).natDegree ≠ 0 := by
    rcases hr with hmod | hr
    · simp only [modCoprime, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmod
      obtain ⟨⟨hsP, hsQ⟩, hres⟩ := hmod
      rw [show (modAt : Poly n → ZMod64 modPrime) = ⇑modAtHom from
        (funext modAtHom_apply).symm] at hsP hsQ hres
      exact resultant_ne_zero_of_mod modAtHom hsP hsQ hres
    intro h0
    apply hr
    rw [DensePoly.toPolynomial_resultant, ← Bridge.natDegree_toPolynomial,
      ← Bridge.natDegree_toPolynomial, hmap, hmap,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlc p hp),
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlc q hq),
      Polynomial.resultant_map_map, h0, map_zero]
  have hQ0 : Bridge.toPolynomial (Poly.toUni q) ≠ 0 := fun h0 => hlc q hq (by
    rw [h0, Polynomial.leadingCoeff_zero, map_zero])
  refine ⟨?_, ?_⟩
  · rw [toPolynomial_polyView, toPolynomial_polyView]
    by_contra hc
    have hF := (Polynomial.resultant_eq_zero_iff
      (f := (Bridge.toPolynomial (Poly.toUni p)).map ofPolyHom)
      (g := (Bridge.toPolynomial (Poly.toUni q)).map ofPolyHom)).mpr
        ⟨Or.inr ((Polynomial.map_ne_zero_iff hinj).mpr hQ0), hc⟩
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hF
    exact hA ((map_eq_zero_iff _ hinj).mp hF)
  · intro h0
    have h1 := toPolynomial_polyView q
    rw [h0, Bridge.toPolynomial_zero] at h1
    exact (Polynomial.map_ne_zero_iff hinj).mpr hQ0 h1.symm

/-- The numerator and denominator of `P / Q` for coprime `P` and `Q`: each divided by the leading
coefficient of `Q`. -/
theorem num_denom_of_isCoprime {P Q : Polynomial (K n)} (h : IsCoprime P Q) (hQ : Q ≠ 0) :
    (algebraMap _ (RatFunc (K n)) P / algebraMap _ _ Q).num =
        Polynomial.C Q.leadingCoeff⁻¹ * P ∧
      (algebraMap _ (RatFunc (K n)) P / algebraMap _ _ Q).denom =
        Polynomial.C Q.leadingCoeff⁻¹ * Q := by
  have hg : gcd P Q = 1 := by
    rw [← normalize_gcd, normalize_eq_one]
    exact (gcd_isUnit_iff P Q).mpr h
  have e1 : Polynomial.C (Q / gcd P Q).leadingCoeff⁻¹ * (P / gcd P Q) =
      Polynomial.C Q.leadingCoeff⁻¹ * P := by
    rw [hg, EuclideanDomain.div_one, EuclideanDomain.div_one]
  have e2 : Polynomial.C (Q / gcd P Q).leadingCoeff⁻¹ * (Q / gcd P Q) =
      Polynomial.C Q.leadingCoeff⁻¹ * Q := by
    rw [hg, EuclideanDomain.div_one]
  rw [RatFunc.num_div, RatFunc.denom_div _ hQ]
  exact ⟨by convert e1, by convert e2⟩

theorem fracSplit_spec (a : Frac (n + 1)) :
    Bridge.toPolynomial (fracSplit a).1 = (algebraMap _ (RatFunc (K n))
        (Bridge.toPolynomial (polyView a.num)) /
          algebraMap _ _ (Bridge.toPolynomial (polyView a.den))).num ∧
      Bridge.toPolynomial (fracSplit a).2 = (algebraMap _ (RatFunc (K n))
        (Bridge.toPolynomial (polyView a.num)) /
          algebraMap _ _ (Bridge.toPolynomial (polyView a.den))).denom := by
  unfold fracSplit
  split
  · rename_i h
    obtain ⟨hc, hQ⟩ := coprimeAt_spec h
    have hQ' : Bridge.toPolynomial (polyView a.den) ≠ 0 := fun h0 =>
      hQ (Bridge.toPolynomial_injective (by rw [h0, Bridge.toPolynomial_zero]))
    obtain ⟨h1, h2⟩ := num_denom_of_isCoprime hc hQ'
    rw [h1, h2, Bridge.leadingCoeff_toPolynomial]
    exact ⟨Bridge.toPolynomial_scale _ _, Bridge.toPolynomial_scale _ _⟩
  · exact canonical_spec _ _

/-- An element of `K (n + 1)` as its coprime numerator and monic denominator in the newest
generator over `K n`. -/
def split : K (n + 1) → DensePoly (K n) × DensePoly (K n) :=
  Quotient.lift fracSplit fun a b h => by
    have e : stepHom (mk a) = stepHom (mk b) := congrArg stepHom (Quotient.sound h)
    rw [stepHom_mk, stepHom_mk] at e
    obtain ⟨h1, h2⟩ := fracSplit_spec a
    obtain ⟨h3, h4⟩ := fracSplit_spec b
    rw [e] at h1 h2
    exact Prod.ext (Bridge.toPolynomial_injective (h1.trans h3.symm))
      (Bridge.toPolynomial_injective (h2.trans h4.symm))

/-- `split` gives Mathlib's numerator and denominator of the rational function. -/
theorem toPolynomial_split (f : K (n + 1)) :
    Bridge.toPolynomial (split f).1 = (stepHom f).num ∧
      Bridge.toPolynomial (split f).2 = (stepHom f).denom := by
  induction f using ind with
  | h a =>
    rw [stepHom_mk]
    exact fracSplit_spec _

theorem split_snd_monic (f : K (n + 1)) : (Bridge.toPolynomial (split f).2).Monic := by
  rw [(toPolynomial_split f).2]
  exact RatFunc.monic_denom _

theorem split_isCoprime (f : K (n + 1)) :
    IsCoprime (Bridge.toPolynomial (split f).1) (Bridge.toPolynomial (split f).2) := by
  rw [(toPolynomial_split f).1, (toPolynomial_split f).2]
  exact RatFunc.isCoprime_num_denom _

theorem join_split (f : K (n + 1)) : join (split f).1 (split f).2 = f :=
  stepHom_injective (by
    rw [stepHom_join, (toPolynomial_split f).1, (toPolynomial_split f).2, RatFunc.num_div_denom])

theorem split_join (N D : DensePoly (K n)) : split (join N D) = canonical N D := by
  have h := toPolynomial_split (join N D)
  rw [stepHom_join] at h
  obtain ⟨h1, h2⟩ := canonical_spec N D
  exact Prod.ext (Bridge.toPolynomial_injective (h.1.trans h1.symm))
    (Bridge.toPolynomial_injective (h.2.trans h2.symm))

end K

end SympyProofs.Calculus.RischExpLog
