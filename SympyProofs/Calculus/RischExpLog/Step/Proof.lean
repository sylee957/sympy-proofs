module

public import SympyProofs.Calculus.RischExpLog.Step.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Tactic.Ring

/-! One step of a tower. An element of `K R (n + 1)` is a quotient of two polynomials in the
newest generator, variable `0`, over `K R n`. `split` computes the coprime numerator and the
monic denominator, and `join` evaluates them back. Both are specified through the injective
`stepHom : K R (n + 1) →+* RatFunc (K R n)`: `split` gives `RatFunc.num` and `RatFunc.denom`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  {n : ℕ}

namespace K

/-- Polynomials in `n` variables into `K R n`. -/
noncomputable def polyEmbed : MvPolynomial (Fin n) R →+* K R n :=
  (equiv (R := R) (n := n)).symm.toRingHom.comp (algebraMap _ (Model R n))

theorem polyEmbed_injective : Function.Injective (polyEmbed (R := R) (n := n)) :=
  (equiv (R := R) (n := n)).symm.injective.comp (IsFractionRing.injective _ _)

theorem polyEmbed_comp : (polyEmbed (R := R) (n := n)).comp (HexMvPolyTheory.equiv).toRingHom =
    ofPolyHom := by
  ext p
  apply (equiv (R := R) (n := n)).injective
  simp [polyEmbed, Poly.toModel]

/-- Polynomials in `n + 1` variables as rational functions in variable `0` over `K R n`. -/
noncomputable def ratEmbed : MvPolynomial (Fin (n + 1)) R →+* RatFunc (K R n) :=
  (algebraMap (Polynomial (K R n)) (RatFunc (K R n))).comp
    ((Polynomial.mapRingHom polyEmbed).comp (MvPolynomial.finSuccEquiv R n).toRingHom)

theorem ratEmbed_injective : Function.Injective (ratEmbed (R := R) (n := n)) :=
  (IsFractionRing.injective _ _).comp
    ((Polynomial.map_injective _ polyEmbed_injective).comp
      (MvPolynomial.finSuccEquiv R n).injective)

/-- The step view: `K R (n + 1)` as rational functions in the newest generator over `K R n`. -/
noncomputable def stepHom : K R (n + 1) →+* RatFunc (K R n) :=
  (IsFractionRing.lift ratEmbed_injective).comp toModelHom

theorem stepHom_injective : Function.Injective (stepHom (R := R) (n := n)) := by
  intro x y h
  apply toModel_injective
  exact (IsFractionRing.lift (K := Model R (n + 1))
    (ratEmbed_injective (R := R) (n := n))).injective h

theorem toPolynomial_polyView (p : Poly (n + 1) R) :
    Bridge.toPolynomial (polyView p) =
      Polynomial.map ofPolyHom (Bridge.toPolynomial (Poly.toUni p)) := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

theorem ratEmbed_toMvPolynomial (p : Poly (n + 1) R) :
    ratEmbed (HexMvPolyTheory.toMvPolynomial p) =
      algebraMap _ _ (Bridge.toPolynomial (polyView p)) := by
  change algebraMap _ _ (Polynomial.map polyEmbed
    (MvPolynomial.finSuccEquiv R n (HexMvPolyTheory.toMvPolynomial p))) = _
  congr 1
  rw [← BridgeMv.recursiveMap_toUnivariate (cmp' := Mono.lex), BridgeMv.recursiveMap,
    Polynomial.map_map, polyEmbed_comp, toPolynomial_polyView]
  rfl

theorem stepHom_mk (a : Frac (n + 1) R) :
    stepHom (mk a) = algebraMap _ _ (Bridge.toPolynomial (polyView a.num)) /
      algebraMap _ _ (Bridge.toPolynomial (polyView a.den)) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_mk, Frac.toModel,
    Poly.toModel, map_div₀, IsFractionRing.lift_algebraMap, ratEmbed_toMvPolynomial]

theorem stepHom_ofPoly (p : Poly (n + 1) R) :
    stepHom (ofPoly p) = ratEmbed (HexMvPolyTheory.toMvPolynomial p) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_ofPoly, Poly.toModel,
    IsFractionRing.lift_algebraMap]

theorem stepHom_gen_zero :
    stepHom (gen 0 : K R (n + 1)) =
      algebraMap (Polynomial (K R n)) (RatFunc (K R n)) Polynomial.X := by
  rw [gen, stepHom_ofPoly]
  change algebraMap _ _ (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv R n
    (HexMvPolyTheory.toMvPolynomial (Poly.X 0)))) = _
  simp [Poly.X, MvPolynomial.finSuccEquiv_X_zero]

/-- The constants `K R n` as constant rational functions. -/
noncomputable def cst : K R n →+* RatFunc (K R n) :=
  (algebraMap (Polynomial (K R n)) (RatFunc (K R n))).comp Polynomial.C

theorem toPolynomial_polyView_lift (p : Poly n R) :
    Bridge.toPolynomial (polyView (Poly.lift p)) = Polynomial.C (ofPoly p) := by
  rw [toPolynomial_polyView, Poly.lift, Poly.toUni, Poly.ofUni,
    MvPoly.toUnivariate_ofUnivariate, Bridge.toPolynomial_C, Polynomial.map_C]
  rfl

theorem stepHom_mk_lift (a : Frac n R) :
    stepHom (mk ⟨Poly.lift a.num, Poly.lift a.den⟩) = cst (mk a) := by
  rw [stepHom_mk, toPolynomial_polyView_lift, toPolynomial_polyView_lift, mk_eq_div, map_div₀]
  rfl

theorem stepHom_lift (x : K R n) : stepHom (lift x) = cst x := by
  induction x using ind with
  | h a => exact stepHom_mk_lift a

theorem stepHom_evalGen (P : DensePoly (K R n)) :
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

theorem stepHom_join (N D : DensePoly (K R n)) :
    stepHom (join N D) = algebraMap _ (RatFunc (K R n)) (Bridge.toPolynomial N) /
      algebraMap _ _ (Bridge.toPolynomial D) := by
  rw [join, map_div₀, stepHom_evalGen, stepHom_evalGen]

theorem canonical_spec (P Q : DensePoly (K R n)) :
    Bridge.toPolynomial (canonical P Q).1 = (algebraMap _ (RatFunc (K R n))
        (Bridge.toPolynomial P) / algebraMap _ _ (Bridge.toPolynomial Q)).num ∧
      Bridge.toPolynomial (canonical P Q).2 = (algebraMap _ (RatFunc (K R n))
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
    have key : ∀ A : Polynomial (K R n), gcd P' Q' ∣ A →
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
    have hcancel : ∀ (a : K R n) (A : Polynomial (K R n)),
        Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c) = Polynomial.C a * A := by
      intro a A
      calc Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c)
          = Polynomial.C a * A * (Polynomial.C c⁻¹ * Polynomial.C c) := by ring
        _ = Polynomial.C a * A := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, mul_one]
    exact ⟨by convert hcancel _ _, by convert hcancel _ _⟩

/-- An element of `K R (n + 1)` as its coprime numerator and monic denominator in the newest
generator over `K R n`. -/
def split : K R (n + 1) → DensePoly (K R n) × DensePoly (K R n) :=
  Quotient.lift fracSplit fun a b h => by
    have e : stepHom (mk a) = stepHom (mk b) := congrArg stepHom (Quotient.sound h)
    rw [stepHom_mk, stepHom_mk] at e
    obtain ⟨h1, h2⟩ := canonical_spec (polyView a.num) (polyView a.den)
    obtain ⟨h3, h4⟩ := canonical_spec (polyView b.num) (polyView b.den)
    rw [e] at h1 h2
    exact Prod.ext (Bridge.toPolynomial_injective (h1.trans h3.symm))
      (Bridge.toPolynomial_injective (h2.trans h4.symm))

/-- `split` gives Mathlib's numerator and denominator of the rational function. -/
theorem toPolynomial_split (f : K R (n + 1)) :
    Bridge.toPolynomial (split f).1 = (stepHom f).num ∧
      Bridge.toPolynomial (split f).2 = (stepHom f).denom := by
  induction f using ind with
  | h a =>
    rw [stepHom_mk]
    exact canonical_spec _ _

theorem split_snd_monic (f : K R (n + 1)) : (Bridge.toPolynomial (split f).2).Monic := by
  rw [(toPolynomial_split f).2]
  exact RatFunc.monic_denom _

theorem split_isCoprime (f : K R (n + 1)) :
    IsCoprime (Bridge.toPolynomial (split f).1) (Bridge.toPolynomial (split f).2) := by
  rw [(toPolynomial_split f).1, (toPolynomial_split f).2]
  exact RatFunc.isCoprime_num_denom _

theorem join_split (f : K R (n + 1)) : join (split f).1 (split f).2 = f :=
  stepHom_injective (by
    rw [stepHom_join, (toPolynomial_split f).1, (toPolynomial_split f).2, RatFunc.num_div_denom])

theorem split_join (N D : DensePoly (K R n)) : split (join N D) = canonical N D := by
  have h := toPolynomial_split (join N D)
  rw [stepHom_join] at h
  obtain ⟨h1, h2⟩ := canonical_spec N D
  exact Prod.ext (Bridge.toPolynomial_injective (h.1.trans h1.symm))
    (Bridge.toPolynomial_injective (h.2.trans h2.symm))

end K

end SympyProofs.Calculus.RischExpLog
