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
`stepHom : K (n + 1) →+* RatFunc (K n)`: `split` gives `RatFunc.num` and `RatFunc.denom`. The
newest generator is not `α` (`AlphaFits`). -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial natDegree_toPolynomial toPolynomial
  toPolynomial_C toPolynomial_gcd_associated toPolynomial_scale toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

variable {n : ℕ}

namespace K

/-- Polynomials in `n + 1` variables as rational functions in variable `0` over `K n`. -/
noncomputable def ratMv : MvPolynomial (Fin (n + 1)) ℤ →+* RatFunc (K (pα := pα) n) :=
  (algebraMap (Polynomial (K n)) (RatFunc (K n))).comp
    ((Polynomial.mapRingHom polyEmbed).comp (MvPolynomial.finSuccEquiv ℤ n).toRingHom)

theorem toPolynomial_polyView (p : Poly (n + 1)) :
    toPolynomial (polyView p) =
      Polynomial.map ofPolyHom (toPolynomial (Poly.toUni p)) := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

theorem ratMv_toMvPolynomial (p : Poly (n + 1)) :
    ratMv (pα := pα) (HexMvPolyTheory.toMvPolynomial p) =
      algebraMap _ _ (toPolynomial (polyView p)) := by
  change algebraMap _ _ (Polynomial.map polyEmbed
    (MvPolynomial.finSuccEquiv ℤ n (HexMvPolyTheory.toMvPolynomial p))) = _
  congr 1
  rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), Bridge.recursiveMap_eq,
    Polynomial.map_map, polyEmbed_comp, toPolynomial_polyView]
  rfl

/-- The constants `K n` as constant rational functions. -/
noncomputable def cst : K n →+* RatFunc (K n) :=
  (algebraMap (Polynomial (K n)) (RatFunc (K n))).comp Polynomial.C

theorem toPolynomial_polyView_lift (p : Poly n) :
    toPolynomial (polyView (Poly.lift p)) = Polynomial.C (ofPoly p) := by
  rw [toPolynomial_polyView, Poly.lift, Poly.toUni, Poly.ofUni,
    MvPoly.toUnivariate_ofUnivariate, toPolynomial_C, Polynomial.map_C]
  rfl

theorem canonical_spec (P Q : DensePoly (K n)) :
    toPolynomial (canonical P Q).1 = (algebraMap _ (RatFunc (K n))
        (toPolynomial P) / algebraMap _ _ (toPolynomial Q)).num ∧
      toPolynomial (canonical P Q).2 = (algebraMap _ (RatFunc (K n))
        (toPolynomial P) / algebraMap _ _ (toPolynomial Q)).denom := by
  unfold canonical
  split
  · rename_i hQ
    have hQ0 : Q = 0 := by simpa using hQ
    subst hQ0
    simp [toPolynomial_C]
  · rename_i hQ
    have hQ0 : Q ≠ 0 := by simpa using hQ
    have hQ' : toPolynomial Q ≠ 0 := fun h0 =>
      hQ0 (Bridge.toPolynomial_injective (by rw [h0, toPolynomial_zero]))
    dsimp only
    set P' := toPolynomial P
    set Q' := toPolynomial Q
    have hG : gcd P' Q' ≠ 0 := fun h0 => hQ' ((gcd_eq_zero_iff P' Q').mp h0).2
    have hassoc : Associated (toPolynomial (DensePoly.gcd P Q)) (gcd P' Q') :=
      (toPolynomial_gcd_associated P Q).trans
        (associated_of_dvd_dvd
          (dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
          (EuclideanDomain.dvd_gcd (gcd_dvd_left _ _) (gcd_dvd_right _ _)))
    obtain ⟨u, hu⟩ := hassoc
    have hg0 : DensePoly.gcd P Q ≠ 0 := fun h0 => hG (by rw [← hu, h0, toPolynomial_zero,
      zero_mul])
    have hdvdP : toPolynomial (DensePoly.gcd P Q) ∣ P' :=
      (Associated.dvd_iff_dvd_left ⟨u, hu⟩).mpr (gcd_dvd_left _ _)
    have hdvdQ : toPolynomial (DensePoly.gcd P Q) ∣ Q' :=
      (Associated.dvd_iff_dvd_left ⟨u, hu⟩).mpr (gcd_dvd_right _ _)
    have hg' : toPolynomial (DensePoly.gcd P Q) ≠ 0 := fun h0 => hG (by rw [← hu, h0,
      zero_mul])
    have key : ∀ A : Polynomial (K n), gcd P' Q' ∣ A →
        A / toPolynomial (DensePoly.gcd P Q) = A / gcd P' Q' * ↑u := by
      intro A hA
      symm
      apply EuclideanDomain.eq_div_of_mul_eq_left hg'
      rw [mul_assoc, ← mul_comm (toPolynomial (DensePoly.gcd P Q)), hu,
        mul_comm, EuclideanDomain.mul_div_cancel' hG hA]
    rw [toPolynomial_scale, toPolynomial_scale,
      Bridge.toPolynomial_div_of_dvd hg0 hdvdP, Bridge.toPolynomial_div_of_dvd hg0 hdvdQ,
      ← leadingCoeff_toPolynomial,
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

theorem atPointHom_ne_zero {c : Poly n} (h : MvPoly.eval point c ≠ 0) :
    atPointHom (pα := pα) c ≠ 0 := by
  rw [atPointHom_apply, atPoint, Ne, ← ofPoly_zero,
    (ofPoly_injective_of repEval_zero_injective).eq_iff]
  intro h0
  apply h
  simpa [Poly.C, MvPoly.coeff_C] using congrArg (fun p : Poly 0 => p.coeff Mono.zero) h0

/-- `modAt` as a ring homomorphism. -/
noncomputable def modAtHom : Poly n →+* ZMod64 modPrime :=
  (Int.castRingHom (ZMod64 modPrime)).comp (HexMvPolyTheory.eval₂Hom (RingHom.id ℤ) point)

theorem modAtHom_apply (c : Poly n) : modAtHom c = modAt c := by
  simp only [modAtHom, RingHom.comp_apply, HexMvPolyTheory.eval₂Hom_apply, eq_intCast, modAt]
  rfl

/-- Polynomials over a ring inside `K n` whose resultant is not `0`, the second not `0`, are
coprime over `K n`. -/
theorem isCoprime_map_of_resultant {R : Type} [CommRing R] (ι : R →+* K n)
    (hι : Function.Injective ι) {f g : Polynomial R} (hg : g ≠ 0)
    (h : f.resultant g f.natDegree g.natDegree ≠ 0) :
    IsCoprime (f.map ι) (g.map ι) ∧ g.map ι ≠ 0 := by
  have hg' : g.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hg
  refine ⟨?_, hg'⟩
  by_contra hc
  have hF := (Polynomial.resultant_eq_zero_iff (f := f.map ι) (g := g.map ι)).mpr ⟨Or.inr hg', hc⟩
  rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map] at hF
  exact h ((map_eq_zero_iff _ hι).mp hF)

/-- `Poly.val` as a ring homomorphism. -/
noncomputable def valHom : Poly n →+* RepRing pα n :=
  (RepRing.mk pα n).comp HexMvPolyTheory.equiv.toRingHom

/-- `RepRing p n` inside `K n`. -/
noncomputable def repHom : RepRing pα n →+* K n :=
  (equiv (n := n)).symm.toRingHom.comp (algebraMap (RepRing pα n) (KModel pα n))

theorem repHom_injective : Function.Injective (repHom (pα := pα) (n := n)) :=
  (equiv (n := n)).symm.injective.comp (IsFractionRing.injective _ _)

theorem repHom_comp_valHom : (repHom (pα := pα) (n := n)).comp valHom = ofPolyHom :=
  polyEmbed_comp

/-- The value at `pointAlpha r` modulo `q` on `RepRing p n`, for a root `r` of `p` modulo `q`:
`α` goes to `r`, so the multiples of `p(α)` go to `0`. -/
noncomputable def modAlphaHom (q : ℕ) [ZMod64.Bounds q] (r : ℤ)
    (hr : Polynomial.eval₂ (Int.castRingHom (ZMod64 q)) (r : ZMod64 q) (toPolynomial pα) = 0) :
    RepRing pα n →+* ZMod64 q :=
  RepRing.evalAt (r : ZMod64 q) (hr.trans Nat.cast_zero)
    (fun i => ((pointAlpha (pα := pα) r i : ℤ) : ZMod64 q)) fun i hi => by simp [pointAlpha, hi]

/-- What `alphaCoprimeAt` shows: `P` and `Q`, read over `K n`, are coprime, and the second is not
`0`. -/
theorem alphaCoprimeAt_spec (q : ℕ) [ZMod64.Bounds q] [ZMod64.PrimeModulus q]
    {P Q : DensePoly (Poly n)} (h : alphaCoprimeAt (pα := pα) q P Q = true) :
    IsCoprime ((toPolynomial P).map (ofPolyHom (pα := pα)))
        ((toPolynomial Q).map (ofPolyHom (pα := pα))) ∧
      (toPolynomial Q).map (ofPolyHom (pα := pα)) ≠ 0 := by
  unfold alphaCoprimeAt at h
  split at h
  · rename_i r hr
    have hroot := rootMod_spec hr
    dsimp only at h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
    obtain ⟨⟨⟨hQ0, hsP⟩, hsQ⟩, hres⟩ := h
    have hφ : ⇑((modAlphaHom (n := n) q r hroot).comp valHom) = modAtAlpha (pα := pα) q r := by
      funext c
      have h1 : (MvPoly.eval (pointAlpha (pα := pα) r) c : ℤ) =
          MvPolynomial.eval₂Hom (RingHom.id ℤ) (pointAlpha (pα := pα) r)
            (HexMvPolyTheory.equiv c) :=
        (HexMvPolyTheory.eval₂MathlibHom_apply (RingHom.id ℤ) _ c).symm
      have hmk : ∀ P, modAlphaHom q r hroot (RepRing.mk pα n P) = MvPolynomial.eval₂Hom
          (Int.castRingHom (ZMod64 q)) (fun i => ((pointAlpha (pα := pα) r i : ℤ) : ZMod64 q)) P :=
        fun P => RepRing.evalAt_mk _ _ _ _ P
      rw [modAtAlpha, h1, valHom, RingHom.comp_apply, RingHom.comp_apply, hmk,
        RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
        ← eq_intCast (Int.castRingHom (ZMod64 q)), MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [← hφ] at hsP hsQ hres
    have hR := resultant_ne_zero_of_map valHom (modAlphaHom (n := n) q r hroot) hsP hsQ hres
    have hQR : (toPolynomial Q).map (valHom (pα := pα)) ≠ 0 := by
      intro h0
      have hB : DensePoly.ofCoeffs
          (Q.toArray.map ((modAlphaHom (n := n) q r hroot).comp valHom)) = 0 := by
        apply Bridge.toPolynomial_injective
        rw [Bridge.toPolynomial_ofCoeffs_map, ← Polynomial.map_map, h0, Polynomial.map_zero,
          toPolynomial_zero]
      rw [hB, DensePoly.size_zero] at hsQ
      exact hQ0 hsQ.symm
    have hc := isCoprime_map_of_resultant repHom repHom_injective hQR hR
    rwa [Polynomial.map_map, Polynomial.map_map, repHom_comp_valHom] at hc
  · simp at h

/-- What `coprimeAt` shows: the two parts are coprime over `K n`, and the second is not `0`. -/
theorem coprimeAt_spec {p q : Poly (n + 1)} (h : coprimeAt p q = true) :
    IsCoprime (toPolynomial (polyView p)) (toPolynomial (polyView q)) ∧
      polyView q ≠ 0 := by
  unfold coprimeAt at h
  dsimp only at h
  split_ifs at h with hα
  swap
  · have hspec : IsCoprime ((toPolynomial (Poly.toUni p)).map (ofPolyHom (pα := pα)))
          ((toPolynomial (Poly.toUni q)).map (ofPolyHom (pα := pα))) ∧
        (toPolynomial (Poly.toUni q)).map (ofPolyHom (pα := pα)) ≠ 0 := by
      simp only [Bool.or_eq_true] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact alphaCoprimeAt_spec _ h
    rw [toPolynomial_polyView, toPolynomial_polyView]
    refine ⟨hspec.1, fun h0 => hspec.2 ?_⟩
    rw [← toPolynomial_polyView, h0, toPolynomial_zero]
  have hinj : Function.Injective (ofPolyHom (pα := pα) (n := n)) :=
    ofPoly_injective_of_alphaDeg hα
  have hne : ∀ c : Poly (n + 1), (Poly.toUni c).size ≠ 0 → polyView c ≠ 0 := by
    intro c hc h0
    have h1 := toPolynomial_polyView c
    rw [h0, toPolynomial_zero] at h1
    have h2 : toPolynomial (Poly.toUni c) ≠ 0 := fun h3 => hc (by
      rw [Bridge.toPolynomial_injective (h3.trans toPolynomial_zero.symm),
        DensePoly.size_zero])
    exact (Polynomial.map_ne_zero_iff hinj).mpr h2 h1.symm
  have hunit : ∀ c : Poly (n + 1), (Poly.toUni c).size = 1 →
      IsUnit (toPolynomial (polyView c)) := by
    intro c hc
    have h0 : toPolynomial (polyView c) ≠ 0 := fun h0 =>
      hne c (by omega) (Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm))
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree h0,
      toPolynomial_polyView, Polynomial.natDegree_map_eq_of_injective hinj,
      natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one, hc]
    rfl
  have hcop : ∀ {x y : Polynomial (K n)}, IsUnit y → IsCoprime x y := by
    rintro x y ⟨u, rfl⟩
    exact ⟨0, ↑u⁻¹, by simp⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with (hQ | ⟨hP, hQ⟩) | ⟨⟨hp, hq⟩, hr⟩
  · exact ⟨hcop (hunit q hQ), hne q (by omega)⟩
  · exact ⟨(hcop (hunit p hP)).symm, hne q hQ⟩
  have hlc : ∀ c : Poly (n + 1), MvPoly.eval point (Poly.toUni c).leadingCoeff ≠ 0 →
      atPointHom (toPolynomial (Poly.toUni c)).leadingCoeff ≠ 0 := fun c hc => by
    rw [leadingCoeff_toPolynomial]; exact atPointHom_ne_zero hc
  have hmap : ∀ c : Poly (n + 1), toPolynomial
      (DensePoly.ofCoeffs ((Poly.toUni c).toArray.map atPoint)) =
        (toPolynomial (Poly.toUni c)).map atPointHom := by
    intro c
    rw [← Bridge.toPolynomial_ofCoeffs_map,
      show (⇑atPointHom : Poly n → K 0) = atPoint from funext atPointHom_apply]
  have hA : (toPolynomial (Poly.toUni p)).resultant (toPolynomial (Poly.toUni q))
      (toPolynomial (Poly.toUni p)).natDegree
      (toPolynomial (Poly.toUni q)).natDegree ≠ 0 := by
    rcases hr with hmod | hr
    · simp only [modCoprime, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmod
      obtain ⟨⟨hsP, hsQ⟩, hres⟩ := hmod
      rw [show (modAt : Poly n → ZMod64 modPrime) = ⇑modAtHom from
        (funext modAtHom_apply).symm] at hsP hsQ hres
      exact resultant_ne_zero_of_mod modAtHom hsP hsQ hres
    intro h0
    apply hr
    rw [Hex.DensePoly.toPolynomial_resultant, ← natDegree_toPolynomial,
      ← natDegree_toPolynomial, hmap, hmap,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlc p hp),
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlc q hq),
      Polynomial.resultant_map_map, h0, map_zero]
  have hQ0 : toPolynomial (Poly.toUni q) ≠ 0 := fun h0 => hlc q hq (by
    rw [h0, Polynomial.leadingCoeff_zero, map_zero])
  have hc := isCoprime_map_of_resultant ofPolyHom hinj hQ0 hA
  rw [← toPolynomial_polyView, ← toPolynomial_polyView] at hc
  exact ⟨hc.1, fun h0 => hc.2 (by rw [h0, toPolynomial_zero])⟩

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
    toPolynomial (fracSplit a).1 = (algebraMap _ (RatFunc (K n))
        (toPolynomial (polyView a.num)) /
          algebraMap _ _ (toPolynomial (polyView a.den))).num ∧
      toPolynomial (fracSplit a).2 = (algebraMap _ (RatFunc (K n))
        (toPolynomial (polyView a.num)) /
          algebraMap _ _ (toPolynomial (polyView a.den))).denom := by
  unfold fracSplit
  split
  · rename_i h
    obtain ⟨hc, hQ⟩ := coprimeAt_spec h
    have hQ' : toPolynomial (polyView a.den) ≠ 0 := fun h0 =>
      hQ (Bridge.toPolynomial_injective (by rw [h0, toPolynomial_zero]))
    obtain ⟨h1, h2⟩ := num_denom_of_isCoprime hc hQ'
    rw [h1, h2, leadingCoeff_toPolynomial]
    exact ⟨toPolynomial_scale _ _, toPolynomial_scale _ _⟩
  · exact canonical_spec _ _

section Fits

variable [AlphaFits pα n]

/-- `ratMv` has the kernel of the value over `ℤ[α]`, when variable `0` is not `α`. -/
theorem ratMv_eq_zero {P : MvPolynomial (Fin (n + 1)) ℤ} :
    ratMv (pα := pα) P = 0 ↔ repEval pα (n + 1) P = 0 := by
  have e : ratMv (pα := pα) P = algebraMap _ (RatFunc (K n))
      (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv ℤ n P)) := rfl
  rw [e, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    ← map_eq_zero_iff _ (MvPolynomial.finSuccEquiv (ZAlpha pα) n).injective,
    finSuccEquiv_repEval]
  constructor
  · intro h
    ext i : 2
    have hi := congrArg (fun q : Polynomial _ => q.coeff i) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi ⊢
    exact polyEmbed_eq_zero.mp hi
  · intro h
    ext i : 2
    have hi := congrArg (fun q : Polynomial _ => q.coeff i) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi ⊢
    exact polyEmbed_eq_zero.mpr hi

/-- Values in `RepRing p (n + 1)` as rational functions in variable `0` over `K n`. -/
noncomputable def ratEmbed : RepRing pα (n + 1) →+* RatFunc (K (pα := pα) n) :=
  Ideal.Quotient.lift _ ratMv fun _ hP => ratMv_eq_zero.mpr (RingHom.mem_ker.mp hP)

theorem ratEmbed_mk (P : MvPolynomial (Fin (n + 1)) ℤ) :
    ratEmbed (RepRing.mk pα (n + 1) P) = ratMv P :=
  Ideal.Quotient.lift_mk _ _ _

theorem ratEmbed_injective : Function.Injective (ratEmbed (pα := pα) (n := n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := RepRing.mk_surjective z
  rw [ratEmbed_mk, ratMv_eq_zero] at hz
  exact RepRing.mk_eq_zero.mpr hz

/-- The step view: `K (n + 1)` as rational functions in the newest generator over `K n`. -/
noncomputable def stepHom : K (n + 1) →+* RatFunc (K n) :=
  (IsFractionRing.lift ratEmbed_injective).comp toModelHom

theorem stepHom_injective : Function.Injective (stepHom (pα := pα) (n := n)) := by
  intro x y h
  apply toModel_injective
  exact (IsFractionRing.lift (K := KModel pα (n + 1))
    (ratEmbed_injective (n := n))).injective h

theorem stepHom_mk (a : Frac (n + 1)) :
    stepHom (mk a) = algebraMap _ _ (toPolynomial (polyView a.num)) /
      algebraMap _ _ (toPolynomial (polyView a.den)) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_mk, Frac.toModel,
    Poly.toModel, Poly.val, map_div₀, IsFractionRing.lift_algebraMap, ratEmbed_mk,
    ratMv_toMvPolynomial]

theorem stepHom_ofPoly (p : Poly (n + 1)) :
    stepHom (ofPoly p) = ratMv (pα := pα) (HexMvPolyTheory.toMvPolynomial p) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_ofPoly, Poly.toModel,
    Poly.val, IsFractionRing.lift_algebraMap, ratEmbed_mk]

theorem stepHom_gen_zero :
    stepHom (gen 0 : K (pα := pα) (n + 1)) =
      algebraMap (Polynomial (K n)) (RatFunc (K n)) Polynomial.X := by
  rw [gen, stepHom_ofPoly]
  change algebraMap _ _ (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv ℤ n
    (HexMvPolyTheory.toMvPolynomial (Poly.X 0)))) = _
  simp [Poly.X, MvPolynomial.finSuccEquiv_X_zero]

theorem stepHom_mk_lift (a : Frac n) :
    stepHom (mk ⟨Poly.lift a.num, Poly.lift a.den⟩) = cst (mk a) := by
  rw [stepHom_mk, toPolynomial_polyView_lift, toPolynomial_polyView_lift, mk_eq_div, map_div₀]
  rfl

theorem stepHom_lift (x : K n) : stepHom (lift x) = cst x := by
  induction x using ind with
  | h a => rw [lift_mk]; exact stepHom_mk_lift a

theorem stepHom_evalGen (P : DensePoly (K n)) :
    stepHom (evalGen P) = algebraMap _ _ (toPolynomial P) := by
  have hsum : toPolynomial P =
      ∑ i ∈ Finset.range P.size, Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
    ext i : 2
    rw [coeff_toPolynomial, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · rfl
    · exact DensePoly.coeff_eq_zero_of_size_le P (Nat.le_of_not_gt hi)
  rw [hsum, evalGen, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, stepHom_lift, stepHom_gen_zero, map_mul, map_pow]
  rfl

theorem stepHom_join (N D : DensePoly (K n)) :
    stepHom (join N D) = algebraMap _ (RatFunc (K n)) (toPolynomial N) /
      algebraMap _ _ (toPolynomial D) := by
  rw [join, map_div₀, stepHom_evalGen, stepHom_evalGen]

/-- `fracSplit` gives the same parts on fractions with the same value. -/
theorem fracSplit_congr {a b : Frac (n + 1)} (h : a.sameValue pα b = true) :
    fracSplit a = fracSplit b := by
  have e : stepHom (mk a) = stepHom (mk b) := congrArg stepHom (Quotient.sound h)
  rw [stepHom_mk, stepHom_mk] at e
  obtain ⟨h1, h2⟩ := fracSplit_spec a
  obtain ⟨h3, h4⟩ := fracSplit_spec b
  rw [e] at h1 h2
  exact Prod.ext (Bridge.toPolynomial_injective (h1.trans h3.symm))
    (Bridge.toPolynomial_injective (h2.trans h4.symm))

end Fits

/-- An element of `K (n + 1)` as its coprime numerator and monic denominator in the newest
generator over `K n`; `(0, 1)` when the newest variable is `α`, which is algebraic over `K n`. -/
def split (f : K (pα := pα) (n + 1)) : DensePoly (K n) × DensePoly (K n) :=
  if h : alphaDeg pα = 0 ∨ 0 < n then
    haveI : AlphaFits pα n := ⟨h⟩
    Quotient.lift fracSplit (fun _ _ hab => fracSplit_congr hab) f
  else (0, DensePoly.C 1)

section Fits

variable [AlphaFits pα n]

theorem split_mk (a : Frac (n + 1)) : split (mk (pα := pα) a) = fracSplit a := by
  simp only [split, AlphaFits.fits, ↓reduceDIte]
  rfl

/-- `split` gives Mathlib's numerator and denominator of the rational function. -/
theorem toPolynomial_split (f : K (n + 1)) :
    toPolynomial (split f).1 = (stepHom f).num ∧
      toPolynomial (split f).2 = (stepHom f).denom := by
  induction f using ind with
  | h a =>
    rw [stepHom_mk, split_mk]
    exact fracSplit_spec _

theorem split_snd_monic (f : K (n + 1)) : (toPolynomial (split f).2).Monic := by
  rw [(toPolynomial_split f).2]
  exact RatFunc.monic_denom _

theorem split_isCoprime (f : K (n + 1)) :
    IsCoprime (toPolynomial (split f).1) (toPolynomial (split f).2) := by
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

end Fits

end K

end SympyProofs.Calculus.RischExpLog
