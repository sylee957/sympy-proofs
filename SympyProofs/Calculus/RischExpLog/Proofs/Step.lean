module

public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import HexMvPolyTheory.Aeval
public import HexPolyTheory.Euclid
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Tactic.Ring
import all SympyProofs.Calculus.RischExpLog.Programs.Step

/-! One step `K Γ (n + 1)` over `K Γ n`: `split`, `join` and `evalGen`, with the laws of the monic
gcd and of the resultant in `z`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! One step of a tower. An element of `K Γ (n + 1)` is a quotient of two polynomials in the
newest generator, variable `0`, over `K Γ n`. `split` computes the coprime numerator and the
monic denominator, and `join` evaluates them back. Both are specified through the injective
`stepHom : K Γ (n + 1) →+* RatFunc (K Γ n)`: `split` gives `RatFunc.num` and `RatFunc.denom`. -/

section StepLawsPart

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial natDegree_toPolynomial toPolynomial
  toPolynomial_C toPolynomial_gcd_associated toPolynomial_scale toPolynomial_zero)

variable {Γ : Consts}

open Hex
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

variable {n : ℕ}

namespace K

/-- Polynomials in `n + 1` variables as rational functions in variable `0` over `K Γ n`. -/
noncomputable def ratMv : MvPolynomial (Fin (Γ.vars (n + 1))) ℤ →+* RatFunc (K Γ n) :=
  (algebraMap (Polynomial (K Γ n)) (RatFunc (K Γ n))).comp
    ((Polynomial.mapRingHom polyEmbed).comp (MvPolynomial.finSuccEquiv ℤ (Γ.vars n)).toRingHom)

theorem toPolynomial_polyView (p : Poly (Γ.vars (n + 1))) :
    toPolynomial (polyView p) =
      Polynomial.map ofPolyHom (toPolynomial (Poly.toUni p)) := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

theorem ratMv_toMvPolynomial (p : Poly (Γ.vars (n + 1))) :
    ratMv (Γ := Γ) (HexMvPolyTheory.toMvPolynomial p) =
      algebraMap _ _ (toPolynomial (polyView p)) := by
  change algebraMap _ _ (Polynomial.map polyEmbed
    (MvPolynomial.finSuccEquiv ℤ (Γ.vars n) (HexMvPolyTheory.toMvPolynomial p))) = _
  congr 1
  rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), Bridge.recursiveMap_eq,
    Polynomial.map_map, polyEmbed_comp, toPolynomial_polyView]
  rfl

/-- The constants `K Γ n` as constant rational functions. -/
noncomputable def cst : K Γ n →+* RatFunc (K Γ n) :=
  (algebraMap (Polynomial (K Γ n)) (RatFunc (K Γ n))).comp Polynomial.C

theorem toPolynomial_polyView_lift (p : Poly (Γ.vars n)) :
    toPolynomial (polyView (Poly.lift p)) = Polynomial.C (ofPoly p) := by
  rw [toPolynomial_polyView, Poly.lift, Poly.toUni, Poly.ofUni,
    MvPoly.toUnivariate_ofUnivariate, toPolynomial_C, Polynomial.map_C]
  rfl

theorem canonical_spec (P Q : DensePoly (K Γ n)) :
    toPolynomial (canonical P Q).1 = (algebraMap _ (RatFunc (K Γ n))
        (toPolynomial P) / algebraMap _ _ (toPolynomial Q)).num ∧
      toPolynomial (canonical P Q).2 = (algebraMap _ (RatFunc (K Γ n))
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
    have key : ∀ A : Polynomial (K Γ n), gcd P' Q' ∣ A →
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
    have hcancel : ∀ (a : K Γ n) (A : Polynomial (K Γ n)),
        Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c) = Polynomial.C a * A := by
      intro a A
      calc Polynomial.C a * Polynomial.C c⁻¹ * (A * Polynomial.C c)
          = Polynomial.C a * A * (Polynomial.C c⁻¹ * Polynomial.C c) := by ring
        _ = Polynomial.C a * A := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, mul_one]
    exact ⟨by convert hcancel _ _, by convert hcancel _ _⟩

/-- Polynomials over a ring inside `K Γ n` whose resultant is not `0`, the second not `0`, are
coprime over `K Γ n`. -/
theorem isCoprime_map_of_resultant {R : Type} [CommRing R] (ι : R →+* K Γ n)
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
noncomputable def valHom : Poly (Γ.vars n) →+* RepRing Γ n :=
  (RepRing.mk Γ n).comp HexMvPolyTheory.equiv.toRingHom

/-- `RepRing Γ n` inside `K Γ n`. -/
noncomputable def repHom : RepRing Γ n →+* K Γ n :=
  (equiv (n := n)).symm.toRingHom.comp (algebraMap (RepRing Γ n) (KModel Γ n))

theorem repHom_injective : Function.Injective (repHom (Γ := Γ) (n := n)) :=
  (equiv (n := n)).symm.injective.comp (IsFractionRing.injective _ _)

theorem repHom_comp_valHom : (repHom (Γ := Γ) (n := n)).comp valHom = ofPolyHom :=
  polyEmbed_comp

/-- The evaluation of `lastEquiv`: the last variable at `r`, and the others at `x`. -/
theorem eval₂_lastCases {k : ℕ} {S : Type} [CommRing S] (r : S) (x : Fin k → S)
    (P : MvPolynomial (Fin (k + 1)) ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom S) (Fin.lastCases r x) P =
      (lastEquiv ℤ P).eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom S) x) r := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom S) (Fin.lastCases r x) =
      (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom S) x) r).comp
        (lastEquiv ℤ).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    change _ = Polynomial.eval₂ _ r (lastEquiv ℤ (MvPolynomial.X i))
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [lastEquiv_X_last]
    · simp [lastEquiv_X_castSucc]
  exact RingHom.congr_fun h P

/-- Hex's evaluation at integers is Mathlib's. -/
theorem eval_eq {k : ℕ} (x : Fin k → ℤ) (c : Poly k) : MvPoly.eval x c =
    MvPolynomial.eval₂Hom (RingHom.id ℤ) x (HexMvPolyTheory.toMvPolynomial c) := by
  rw [← HexMvPolyTheory.equiv_apply]
  exact (HexMvPolyTheory.eval₂MathlibHom_apply (RingHom.id ℤ) _ c).symm

/-- Hex's evaluation at integers, modulo `q`. -/
theorem intCast_eval {k : ℕ} (q : ℕ) [ZMod64.Bounds q] (x : Fin k → ℤ) (c : Poly k) :
    ((MvPoly.eval x c : ℤ) : ZMod64 q) = MvPolynomial.eval₂Hom (Int.castRingHom (ZMod64 q))
      (fun i => (x i : ZMod64 q)) (HexMvPolyTheory.toMvPolynomial c) := by
  rw [eval_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    ← eq_intCast (Int.castRingHom (ZMod64 q)), MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

/-- The value of `modAt` as a ring map from `RepRing Γ n`, for `r` a root of `constsAt` modulo
`q`: the multiples of `p(α)` go to `0`. -/
noncomputable def modHom (q : ℕ) [ZMod64.Bounds q] (r : ℤ)
    (hr : Polynomial.eval₂ (Int.castRingHom (ZMod64 q)) (r : ZMod64 q)
      (toPolynomial (constsAt Γ n)) = 0) : RepRing Γ n →+* ZMod64 q :=
  RepRing.eval (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod64 q))
      (Fin.lastCases (r : ZMod64 q) fun i => ((11 + 2 * (i.val : ℤ) : ℤ) : ZMod64 q))) (by
    have hmap : ∀ i, (toPolynomial (constsAt Γ n)).coeff i =
        MvPoly.eval (fun i => 11 + 2 * (i.val : ℤ)) ((Poly.toLast (Γ.poly n)).coeff i) :=
      fun i => by
      rw [constsAt, Bridge.coeff_toPolynomial_ofCoeffs_map _ (by rw [eval_eq]; simp),
        coeff_toPolynomial]
    rw [eval₂_lastCases, Γ.lastEquiv_mv, Bridge.recursiveMap_eq, Polynomial.eval₂_map]
    refine Eq.trans ?_ (hr.trans Nat.cast_zero)
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    congr 1
    ext i : 2
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hmap, coeff_toPolynomial, eq_intCast,
      intCast_eval, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      HexMvPolyTheory.equiv_apply])

/-- What `coprimeMod` shows: `P` and `Q`, read over `K Γ n`, are coprime, and the second is not
`0`. -/
theorem coprimeMod_spec (q : ℕ) [ZMod64.Bounds q] [ZMod64.PrimeModulus q]
    {P Q : DensePoly (Poly (Γ.vars n))} (h : coprimeMod (Γ := Γ) q P Q = some true) :
    IsCoprime ((toPolynomial P).map (ofPolyHom (Γ := Γ)))
        ((toPolynomial Q).map (ofPolyHom (Γ := Γ))) ∧
      (toPolynomial Q).map (ofPolyHom (Γ := Γ)) ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
  · have hroot := rootMod_spec hr
    dsimp only at h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
    obtain ⟨⟨⟨hQ0, hsP⟩, hsQ⟩, hres⟩ := h
    have hφ : ⇑((modHom (n := n) q r hroot).comp valHom) = modAt q r := by
      funext c
      rw [RingHom.comp_apply, valHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply, modHom, RepRing.eval_mk, modAt,
        intCast_eval]
      refine congrArg (fun x => MvPolynomial.eval₂Hom (Int.castRingHom (ZMod64 q)) x
        (HexMvPolyTheory.toMvPolynomial c)) ?_
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [← hφ] at hsP hsQ hres
    have hR := resultant_ne_zero_of_map valHom (modHom (n := n) q r hroot) hsP hsQ hres
    have hQR : (toPolynomial Q).map (valHom (Γ := Γ)) ≠ 0 := by
      intro h0
      have hB : DensePoly.ofCoeffs
          (Q.toArray.map ((modHom (n := n) q r hroot).comp valHom)) = 0 := by
        apply Bridge.toPolynomial_injective
        rw [Bridge.toPolynomial_ofCoeffs_map, ← Polynomial.map_map, h0, Polynomial.map_zero,
          toPolynomial_zero]
      rw [hB, DensePoly.size_zero] at hsQ
      exact hQ0 hsQ.symm
    have hc := isCoprime_map_of_resultant repHom repHom_injective hQR hR
    rwa [Polynomial.map_map, Polynomial.map_map, repHom_comp_valHom] at hc

/-- What `coprimeAt` shows: the two parts are coprime over `K Γ n`, and the second is not `0`. -/
theorem coprimeAt_spec {p q : Poly (Γ.vars (n + 1))} (h : coprimeAt (Γ := Γ) p q = true) :
    IsCoprime (toPolynomial (polyView (Γ := Γ) p)) (toPolynomial (polyView q)) ∧
      polyView (Γ := Γ) q ≠ 0 := by
  have hspec : IsCoprime ((toPolynomial (Poly.toUni p)).map (ofPolyHom (Γ := Γ)))
        ((toPolynomial (Poly.toUni q)).map (ofPolyHom (Γ := Γ))) ∧
      (toPolynomial (Poly.toUni q)).map (ofPolyHom (Γ := Γ)) ≠ 0 := by
    have hor : ∀ {a b : Option Bool}, (a <|> b) = some true → a = some true ∨ b = some true := by
      rintro (_ | _) b h <;> simp_all
    have h' := (Option.getD_eq_iff.mp h).resolve_right (by simp)
    rcases hor h' with h | h
    · exact coprimeMod_spec _ h
    iterate 6
      rcases hor h with h | h
      · exact coprimeMod_spec _ h
    exact coprimeMod_spec _ h
  rw [toPolynomial_polyView, toPolynomial_polyView]
  refine ⟨hspec.1, fun h0 => hspec.2 ?_⟩
  rw [← toPolynomial_polyView, h0, toPolynomial_zero]

/-- The numerator and denominator of `P / Q` for coprime `P` and `Q`: each divided by the leading
coefficient of `Q`. -/
theorem num_denom_of_isCoprime {P Q : Polynomial (K Γ n)} (h : IsCoprime P Q) (hQ : Q ≠ 0) :
    (algebraMap _ (RatFunc (K Γ n)) P / algebraMap _ _ Q).num =
        Polynomial.C Q.leadingCoeff⁻¹ * P ∧
      (algebraMap _ (RatFunc (K Γ n)) P / algebraMap _ _ Q).denom =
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

theorem fracSplit_spec (a : Frac Γ (n + 1)) :
    toPolynomial (fracSplit a).1 = (algebraMap _ (RatFunc (K Γ n))
        (toPolynomial (polyView a.num)) /
          algebraMap _ _ (toPolynomial (polyView a.den))).num ∧
      toPolynomial (fracSplit a).2 = (algebraMap _ (RatFunc (K Γ n))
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

/-- `ratMv` sends only the multiples of `p(α)` to `0`. -/
theorem ratMv_eq_zero {P : MvPolynomial (Fin (Γ.vars (n + 1))) ℤ} :
    ratMv P = 0 ↔ Γ.mv (n + 1) ∣ P := by
  change algebraMap _ (RatFunc (K Γ n))
    (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv ℤ (Γ.vars n) P)) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Γ.mv_succ,
    ← map_dvd_iff (MvPolynomial.finSuccEquiv ℤ (Γ.vars n))]
  refine Iff.trans ?_ (Iff.symm (Eq.to_iff (congrArg (· ∣ _) (Poly.finSuccEquiv_mvLift _))))
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  refine ⟨fun h i => polyEmbed_eq_zero.mp ?_, fun h => ?_⟩
  · rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
  · ext i : 2
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact polyEmbed_eq_zero.mpr (h i)

/-- Values in `RepRing Γ (n + 1)` as rational functions in variable `0` over `K Γ n`. -/
noncomputable def ratEmbed : RepRing Γ (n + 1) →+* RatFunc (K Γ n) :=
  RepRing.eval ratMv (ratMv_eq_zero.mpr dvd_rfl)

theorem ratEmbed_mk (P : MvPolynomial (Fin (Γ.vars (n + 1))) ℤ) :
    ratEmbed (RepRing.mk Γ (n + 1) P) = ratMv P :=
  RepRing.eval_mk _ _ _

theorem ratEmbed_injective : Function.Injective (ratEmbed (Γ := Γ) (n := n)) :=
  RepRing.eval_injective _ fun _ => ratMv_eq_zero.mp

/-- The step view: `K Γ (n + 1)` as rational functions in the newest generator over `K Γ n`. -/
noncomputable def stepHom : K Γ (n + 1) →+* RatFunc (K Γ n) :=
  (IsFractionRing.lift ratEmbed_injective).comp toModelHom

theorem stepHom_injective : Function.Injective (stepHom (Γ := Γ) (n := n)) := by
  intro x y h
  apply toModel_injective
  exact (IsFractionRing.lift (K := KModel Γ (n + 1))
    (ratEmbed_injective (n := n))).injective h

theorem stepHom_mk (a : Frac Γ (n + 1)) :
    stepHom (mk a) = algebraMap _ _ (toPolynomial (polyView a.num)) /
      algebraMap _ _ (toPolynomial (polyView a.den)) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_mk, Frac.toModel,
    Poly.toModel, Poly.val, map_div₀, IsFractionRing.lift_algebraMap, ratEmbed_mk,
    ratMv_toMvPolynomial]

theorem stepHom_ofPoly (p : Poly (Γ.vars (n + 1))) :
    stepHom (ofPoly p) = ratMv (Γ := Γ) (HexMvPolyTheory.toMvPolynomial p) := by
  simp only [stepHom, RingHom.comp_apply, toModelHom_apply, toModel_ofPoly, Poly.toModel,
    Poly.val, IsFractionRing.lift_algebraMap, ratEmbed_mk]

theorem stepHom_gen_zero :
    stepHom (gen 0 : K Γ (n + 1)) =
      algebraMap (Polynomial (K Γ n)) (RatFunc (K Γ n)) Polynomial.X := by
  rw [gen, stepHom_ofPoly]
  change algebraMap _ _ (Polynomial.map polyEmbed (MvPolynomial.finSuccEquiv ℤ (Γ.vars n)
    (HexMvPolyTheory.toMvPolynomial (Poly.X 0)))) = _
  simp [Poly.X, MvPolynomial.finSuccEquiv_X_zero]

theorem stepHom_mk_lift (a : Frac Γ n) :
    stepHom (mk ⟨Poly.lift a.num, Poly.lift a.den⟩) = cst (mk a) := by
  rw [stepHom_mk, toPolynomial_polyView_lift, toPolynomial_polyView_lift, mk_eq_div, map_div₀]
  rfl

theorem stepHom_lift (x : K Γ n) : stepHom (lift x) = cst x := by
  induction x using ind with
  | h a => rw [lift_mk]; exact stepHom_mk_lift a

theorem stepHom_evalGen (P : DensePoly (K Γ n)) :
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

theorem stepHom_join (N D : DensePoly (K Γ n)) :
    stepHom (join N D) = algebraMap _ (RatFunc (K Γ n)) (toPolynomial N) /
      algebraMap _ _ (toPolynomial D) := by
  rw [join, map_div₀, stepHom_evalGen, stepHom_evalGen]

/-- `fracSplit` gives the same parts on fractions with the same value. -/
theorem fracSplit_congr {a b : Frac Γ (n + 1)} (h : a.sameValue b = true) :
    fracSplit a = fracSplit b := by
  have e : stepHom (mk a) = stepHom (mk b) := congrArg stepHom (Quotient.sound h)
  rw [stepHom_mk, stepHom_mk] at e
  obtain ⟨h1, h2⟩ := fracSplit_spec a
  obtain ⟨h3, h4⟩ := fracSplit_spec b
  rw [e] at h1 h2
  exact Prod.ext (Bridge.toPolynomial_injective (h1.trans h3.symm))
    (Bridge.toPolynomial_injective (h2.trans h4.symm))

/-- An element of `K Γ (n + 1)` as its coprime numerator and monic denominator in the newest
generator over `K Γ n`. -/
def split (f : K Γ (n + 1)) : DensePoly (K Γ n) × DensePoly (K Γ n) :=
  Quotient.lift fracSplit (fun _ _ hab => fracSplit_congr hab) f

theorem split_mk (a : Frac Γ (n + 1)) : split (mk a) = fracSplit a := rfl

/-- `split` gives Mathlib's numerator and denominator of the rational function. -/
theorem toPolynomial_split (f : K Γ (n + 1)) :
    toPolynomial (split f).1 = (stepHom f).num ∧
      toPolynomial (split f).2 = (stepHom f).denom := by
  induction f using ind with
  | h a =>
    rw [stepHom_mk, split_mk]
    exact fracSplit_spec _

theorem split_snd_monic (f : K Γ (n + 1)) : (toPolynomial (split f).2).Monic := by
  rw [(toPolynomial_split f).2]
  exact RatFunc.monic_denom _

theorem split_isCoprime (f : K Γ (n + 1)) :
    IsCoprime (toPolynomial (split f).1) (toPolynomial (split f).2) := by
  rw [(toPolynomial_split f).1, (toPolynomial_split f).2]
  exact RatFunc.isCoprime_num_denom _

theorem join_split (f : K Γ (n + 1)) : join (split f).1 (split f).2 = f :=
  stepHom_injective (by
    rw [stepHom_join, (toPolynomial_split f).1, (toPolynomial_split f).2, RatFunc.num_div_denom])

end K

end StepLawsPart

/-! `evalGen` reads a polynomial in the newest generator `θ` over `F = K Γ n` as an element of
`F(θ) = K Γ (n + 1)`. Its body is `@[no_expose]`: other components see `evalGen` only through this
file, which sees the body with `import all`.

It is evaluation at `θ`: a map that adds and multiplies and takes each coefficient `a` to `lift a`
and `θ` to `gen 0` (`EvalGenSpec`), and the only one (`evalGen_unique`). Through
`toPolynomial` it is Mathlib's `eval₂ liftHom (gen 0)` (`evalGen_eq_eval₂`), so it is
`Σᵢ lift (P.coeff i) θⁱ` (`evalGen_eq_sum`), and its laws follow, stated over `K Γ n` as the
steps use them. It is injective (`evalGen_eq_zero`), since under `stepHom` it is the inclusion of
`F[θ]` in `F(θ)`. -/

section EvalGenPart

open HexPolyTheory (eval₂_toPolynomial ofPolynomial ofPolynomial_C ofPolynomial_add
  ofPolynomial_monomial ofPolynomial_mul ofPolynomial_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_monomial toPolynomial_mul toPolynomial_neg toPolynomial_one
  toPolynomial_scale toPolynomial_sub toPolynomial_zero)

variable {Γ : Consts}

open Hex Polynomial

namespace K

section Spec

variable {n : ℕ}

/-- `evalGen` is Mathlib's evaluation at the newest generator, with the coefficients lifted. -/
theorem evalGen_eq_eval₂ (P : DensePoly (K Γ n)) :
    evalGen P = (toPolynomial P).eval₂ liftHom (gen 0) :=
  (eval₂_toPolynomial liftHom P (gen 0)).symm

/-- The coefficient expansion: `evalGen P = Σᵢ lift (P.coeff i) θⁱ`. -/
theorem evalGen_eq_sum (P : DensePoly (K Γ n)) :
    evalGen P = ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i := by
  simp only [evalGen_eq_eval₂, eval₂_toPolynomial, liftHom_apply]

/-- **Evaluation at the newest generator** `θ`, from polynomials in `θ` over `F = K Γ n` to
`F(θ) = K Γ (n + 1)`: it adds and multiplies, takes each coefficient `a` to `lift a`, and takes `θ`
to the newest generator. -/
structure EvalGenSpec (φ : DensePoly (K Γ n) → K Γ (n + 1)) : Prop where
  /-- It adds. -/
  map_add (p q : DensePoly (K Γ n)) : φ (p + q) = φ p + φ q
  /-- It multiplies. -/
  map_mul (p q : DensePoly (K Γ n)) : φ (p * q) = φ p * φ q
  /-- It takes a coefficient `a` to `lift a`. -/
  map_C (a : K Γ n) : φ (DensePoly.C a) = lift a
  /-- It takes `θ` to the newest generator. -/
  map_X : φ (DensePoly.monomial 1 1) = gen 0

/-- **What `evalGen` is.** `evalGen` meets the specification of evaluation at the newest
generator. -/
theorem evalGen_spec : EvalGenSpec (evalGen (Γ := Γ) (n := n)) where
  map_add p q := by simp only [evalGen_eq_eval₂, toPolynomial_add, eval₂_add]
  map_mul p q := by simp only [evalGen_eq_eval₂, toPolynomial_mul, eval₂_mul]
  map_C a := by rw [evalGen_eq_eval₂, toPolynomial_C, eval₂_C, liftHom_apply]
  map_X := by
    rw [evalGen_eq_eval₂, toPolynomial_monomial, eval₂_monomial, map_one, one_mul, pow_one]

/-- **`evalGen` is unique.** A map that meets the specification is `evalGen`: the two agree on
the coefficients, and so, adding and multiplying by `θ`, on every polynomial. -/
theorem evalGen_unique {φ : DensePoly (K Γ n) → K Γ (n + 1)} (h : EvalGenSpec φ) : φ = evalGen := by
  have hX : ofPolynomial (X : (K Γ n)[X]) = DensePoly.monomial 1 1 := by
    rw [← monomial_one_one_eq_X, ofPolynomial_monomial]
  funext P
  obtain ⟨p, rfl⟩ : ∃ p, ofPolynomial p = P := ⟨_, ofPolynomial_toPolynomial P⟩
  induction p using Polynomial.induction_on with
  | C a => rw [ofPolynomial_C, h.map_C, evalGen_spec.map_C]
  | add p q hp hq => rw [ofPolynomial_add, h.map_add, evalGen_spec.map_add, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, ofPolynomial_mul, h.map_mul, evalGen_spec.map_mul, ih, hX,
      h.map_X, evalGen_spec.map_X]

/-- `evalGen` is characterized by the specification. -/
theorem evalGenSpec_iff {φ : DensePoly (K Γ n) → K Γ (n + 1)} : EvalGenSpec φ ↔ φ = evalGen :=
  ⟨evalGen_unique, fun h => h ▸ evalGen_spec⟩

end Spec

section Laws

variable {n : ℕ}

theorem evalGen_add (p q : DensePoly (K Γ n)) : evalGen (p + q) = evalGen p + evalGen q :=
  evalGen_spec.map_add p q

theorem evalGen_mul (p q : DensePoly (K Γ n)) : evalGen (p * q) = evalGen p * evalGen q :=
  evalGen_spec.map_mul p q

theorem evalGen_C (a : K Γ n) : evalGen (DensePoly.C a) = lift a :=
  evalGen_spec.map_C a

theorem evalGen_zero : evalGen (0 : DensePoly (K Γ n)) = 0 := by
  rw [evalGen_eq_eval₂, toPolynomial_zero, eval₂_zero]

theorem evalGen_one : evalGen (1 : DensePoly (K Γ n)) = 1 := by
  rw [evalGen_eq_eval₂, toPolynomial_one, eval₂_one]

theorem evalGen_neg (p : DensePoly (K Γ n)) : evalGen (-p) = -evalGen p := by
  simp only [evalGen_eq_eval₂, toPolynomial_neg, eval₂_neg]

theorem evalGen_sub (p q : DensePoly (K Γ n)) : evalGen (p - q) = evalGen p - evalGen q := by
  simp only [evalGen_eq_eval₂, toPolynomial_sub, eval₂_sub]

theorem evalGen_scale (c : K Γ n) (p : DensePoly (K Γ n)) :
    evalGen (DensePoly.scale c p) = lift c * evalGen p := by
  simp only [evalGen_eq_eval₂, toPolynomial_scale, eval₂_mul, eval₂_C, liftHom_apply]

theorem evalGen_monomial (k : ℕ) (c : K Γ n) :
    evalGen (DensePoly.monomial k c) = lift c * (gen 0 : K Γ (n + 1)) ^ k := by
  rw [evalGen_eq_eval₂, toPolynomial_monomial, eval₂_monomial, liftHom_apply]

/-- `evalGen` is injective: under `stepHom` it is the inclusion of `F[θ]` in `F(θ)`. -/
theorem evalGen_eq_zero {p : DensePoly (K Γ n)} : evalGen p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 := congrArg stepHom h
    rw [stepHom_evalGen, map_zero] at h1
    have h2 : toPolynomial p = 0 :=
      (IsFractionRing.injective (K Γ n)[X] (RatFunc (K Γ n)))
          (h1.trans (map_zero _).symm)
    exact Bridge.toPolynomial_injective (h2.trans toPolynomial_zero.symm)
  · rintro rfl
    exact evalGen_zero

end Laws

end K

end EvalGenPart

/-! `gcdMonic` is a gcd: the divisors of `gcdMonic p q` are the common divisors of `p` and `q`.

* A step replaces `(r₀, r₁)` by `(u r₁, r₀ mod u r₁)` for a nonzero constant `u`, which keeps the
  common divisors, and the size of the second polynomial falls, so `q.size + 1` steps suffice.
* So `gcdMonic p q` is associated with Mathlib's `EuclideanDomain.gcd`
  (`toPolynomial_gcdMonic_associated`). -/

section GcdPart

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial natDegree_toPolynomial
  toPolynomial toPolynomial_add toPolynomial_dvd toPolynomial_mod toPolynomial_mul
  toPolynomial_scale toPolynomial_zero)

open Hex Polynomial

variable {F : Type} [Field F] [DecidableEq F]

theorem toPolynomial_toMonic (p : DensePoly F) :
    ∃ u : F, u ≠ 0 ∧ toPolynomial (toMonic p) = C u * toPolynomial p := by
  unfold toMonic
  dsimp only
  split_ifs with h
  · exact ⟨1, one_ne_zero, by rw [C_1, one_mul]⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact ⟨p.leadingCoeff⁻¹, inv_ne_zero h.1, toPolynomial_scale _ _⟩

/-- The size of a polynomial is read off its degree. -/
theorem size_eq_of_degree_eq {p q : DensePoly F}
    (h : (toPolynomial p).degree = (toPolynomial q).degree) : p.size = q.size := by
  by_cases hp : toPolynomial p = 0
  · have hq : toPolynomial q = 0 := by
      rw [hp, degree_zero, eq_comm, degree_eq_bot] at h
      exact h
    rw [Bridge.toPolynomial_injective (hp.trans toPolynomial_zero.symm),
      Bridge.toPolynomial_injective (hq.trans toPolynomial_zero.symm)]
  · have hq : toPolynomial q ≠ 0 := fun h0 => hp (by rwa [h0, degree_zero,
      degree_eq_bot] at h)
    have hp0 : p ≠ 0 := fun h0 => hp (by rw [h0, toPolynomial_zero])
    have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, toPolynomial_zero])
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_inj,
      natDegree_toPolynomial, natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one] at h
    have hps : p.size ≠ 0 := fun h0 => hp0 ((DensePoly.size_eq_zero_iff p).mp h0)
    have hqs : q.size ≠ 0 := fun h0 => hq0 ((DensePoly.size_eq_zero_iff q).mp h0)
    omega

/-- A polynomial of smaller degree is shorter. -/
theorem size_lt_of_degree_lt {p q : DensePoly F}
    (h : (toPolynomial p).degree < (toPolynomial q).degree) : p.size < q.size := by
  have hq : toPolynomial q ≠ 0 := fun h0 => by simp [h0] at h
  have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, toPolynomial_zero])
  have hqs : q.size ≠ 0 := fun h0 => hq0 ((DensePoly.size_eq_zero_iff q).mp h0)
  by_cases hp : toPolynomial p = 0
  · rw [Bridge.toPolynomial_injective (hp.trans toPolynomial_zero.symm)]
    change (0 : DensePoly F).size < q.size
    rw [DensePoly.size_zero]
    omega
  · have hp0 : p ≠ 0 := fun h0 => hp (by rw [h0, toPolynomial_zero])
    have hps : p.size ≠ 0 := fun h0 => hp0 ((DensePoly.size_eq_zero_iff p).mp h0)
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_lt,
      natDegree_toPolynomial, natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one] at h
    omega

/-- One step keeps the common divisors, and the fuel exceeds the size of the second polynomial
until it is `0`. -/
theorem gcdMonicAux_dvd_iff : ∀ (fuel : ℕ) (r₀ r₁ : DensePoly F), r₁.size < fuel →
    ∀ d : F[X], d ∣ toPolynomial (gcdMonicAux fuel r₀ r₁) ↔
      d ∣ toPolynomial r₀ ∧ d ∣ toPolynomial r₁
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, r₀, r₁, h, d => by
    rw [gcdMonicAux]
    split_ifs with h0
    · rw [(DensePoly.size_eq_zero_iff r₁).mp (beq_iff_eq.mp h0), toPolynomial_zero]
      simp
    · obtain ⟨u, hu, hT⟩ := toPolynomial_toMonic r₁
      have hr₁ : toPolynomial r₁ ≠ 0 := fun h1 => h0 (by
        rw [Bridge.toPolynomial_injective (h1.trans toPolynomial_zero.symm)]
        rfl)
      have hM : toPolynomial (toMonic r₁) ≠ 0 := by
        rw [hT]
        exact mul_ne_zero (C_ne_zero.mpr hu) hr₁
      have hs : (toMonic r₁).size = r₁.size :=
        size_eq_of_degree_eq (by rw [hT, degree_C_mul hu])
      have hlt : (r₀ % toMonic r₁).size < fuel := by
        have := size_lt_of_degree_lt (p := r₀ % toMonic r₁) (q := toMonic r₁)
          (by rw [toPolynomial_mod]; exact degree_mod_lt _ hM)
        omega
      rw [gcdMonicAux_dvd_iff fuel _ _ hlt d, toPolynomial_mod]
      have hdM : d ∣ toPolynomial (toMonic r₁) ↔ d ∣ toPolynomial r₁ := by
        rw [hT]
        exact (isUnit_C.mpr (IsUnit.mk0 u hu)).dvd_mul_left
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(EuclideanDomain.dvd_mod_iff h1).mp h2, hdM.mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hdM.mpr h2, (EuclideanDomain.dvd_mod_iff (hdM.mpr h2)).mpr h1⟩

/-- The divisors of `gcdMonic p q` are the common divisors of `p` and `q`. -/
theorem toPolynomial_gcdMonic_dvd_iff (p q : DensePoly F) (d : F[X]) :
    d ∣ toPolynomial (gcdMonic p q) ↔
      d ∣ toPolynomial p ∧ d ∣ toPolynomial q :=
  gcdMonicAux_dvd_iff _ p q (Nat.lt_succ_self _) d

theorem toPolynomial_gcdMonic_dvd_left (p q : DensePoly F) :
    toPolynomial (gcdMonic p q) ∣ toPolynomial p :=
  ((toPolynomial_gcdMonic_dvd_iff p q _).mp dvd_rfl).1

theorem toPolynomial_gcdMonic_dvd_right (p q : DensePoly F) :
    toPolynomial (gcdMonic p q) ∣ toPolynomial q :=
  ((toPolynomial_gcdMonic_dvd_iff p q _).mp dvd_rfl).2

theorem dvd_toPolynomial_gcdMonic {p q : DensePoly F} {d : F[X]}
    (hp : d ∣ toPolynomial p) (hq : d ∣ toPolynomial q) :
    d ∣ toPolynomial (gcdMonic p q) :=
  (toPolynomial_gcdMonic_dvd_iff p q d).mpr ⟨hp, hq⟩

/-- `gcdMonic` is associated with Mathlib's gcd. -/
theorem toPolynomial_gcdMonic_associated (p q : DensePoly F) :
    Associated (toPolynomial (gcdMonic p q))
      (EuclideanDomain.gcd (toPolynomial p) (toPolynomial q)) :=
  associated_of_dvd_dvd
    (EuclideanDomain.dvd_gcd (toPolynomial_gcdMonic_dvd_left p q)
      (toPolynomial_gcdMonic_dvd_right p q))
    (dvd_toPolynomial_gcdMonic (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _))

/-- `toMonic` scales by the inverse of the leading coefficient. -/
theorem toMonic_eq (p : DensePoly F) : toMonic p = DensePoly.scale p.leadingCoeff⁻¹ p := by
  unfold toMonic
  dsimp only
  split_ifs with h
  · rcases (by simpa using h : p.leadingCoeff = 0 ∨ p.leadingCoeff = 1) with h0 | h1
    · have hp : toPolynomial p = 0 := by
        rwa [← leadingCoeff_toPolynomial, leadingCoeff_eq_zero] at h0
      apply Bridge.toPolynomial_injective
      rw [toPolynomial_scale, hp, mul_zero]
    · rw [h1, inv_one, DensePoly.scale_one]
  · rfl

/-- `invMod a p` is an inverse of `a` modulo `p`. -/
theorem invMod_spec {a p u : DensePoly F} (h : invMod a p = some u) :
    toPolynomial p ∣ toPolynomial a * toPolynomial u - 1 := by
  unfold invMod at h
  dsimp only at h
  split_ifs at h with hg
  obtain rfl := Option.some.inj h
  obtain ⟨t, ht⟩ := DensePoly.xgcdLeftMonic_bezout a p
  generalize DensePoly.xgcdLeftMonic a p = e at hg ht ⊢
  have hg0 : e.gcd.coeff 0 ≠ 0 := by
    have := DensePoly.coeff_last_ne_zero_of_pos_size e.gcd (by rw [beq_iff_eq.mp hg]; omega)
    rwa [beq_iff_eq.mp hg] at this
  have hC : toPolynomial e.gcd = C (e.gcd.coeff 0) := by
    ext i
    rw [coeff_toPolynomial, coeff_C]
    split_ifs with hi
    · rw [hi]
    · exact DensePoly.coeff_eq_zero_of_size_le _ (by rw [beq_iff_eq.mp hg]; omega)
  have hbez := congrArg toPolynomial ht
  rw [toPolynomial_add, toPolynomial_mul, toPolynomial_mul, hC] at hbez
  have hone : C (e.gcd.coeff 0)⁻¹ * C (e.gcd.coeff 0) = (1 : F[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hg0, C_1]
  have hm := EuclideanDomain.mod_add_div (C (e.gcd.coeff 0)⁻¹ * toPolynomial e.left)
    (toPolynomial p)
  rw [toPolynomial_mod, toPolynomial_scale]
  refine ⟨-(C (e.gcd.coeff 0)⁻¹ * toPolynomial t) - toPolynomial a *
    (C (e.gcd.coeff 0)⁻¹ * toPolynomial e.left / toPolynomial p), ?_⟩
  linear_combination toPolynomial a * hm + C (e.gcd.coeff 0)⁻¹ * hbez + hone

/-- `invMod a p` exists only for coprime `a` and `p`. -/
theorem isCoprime_of_invMod {a p u : DensePoly F} (h : invMod a p = some u) :
    IsCoprime (toPolynomial a) (toPolynomial p) := by
  obtain ⟨t, ht⟩ := invMod_spec h
  exact ⟨toPolynomial u, -t, by linear_combination ht⟩

/-- `invMod a p` exists for coprime `a` and `p`: the gcd divides both, so it is a constant. -/
theorem invMod_isSome {a p : DensePoly F} (h : IsCoprime (toPolynomial a) (toPolynomial p)) :
    ∃ u, invMod a p = some u := by
  have hu : IsUnit (toPolynomial (DensePoly.xgcdLeftMonic a p).gcd) :=
    h.isUnit_of_dvd' (toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd a p).1)
      (toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd a p).2)
  have hdeg := natDegree_eq_zero_of_isUnit hu
  have h0 : (DensePoly.xgcdLeftMonic a p).gcd.size ≠ 0 := fun h0 => hu.ne_zero (by
    rw [(DensePoly.size_eq_zero_iff _).mp h0, toPolynomial_zero])
  rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at hdeg
  have hs : (DensePoly.xgcdLeftMonic a p).gcd.size = 1 := by omega
  exact ⟨_, by simp only [invMod, hs, beq_self_eq_true, ↓reduceIte]; rfl⟩

end GcdPart

/-! The coefficients of `constZ d` and `subZMul A B`, their values at `z = a`, and their sizes. -/

section ResultantPart

open HexPolyTheory (coeff_toPolynomial natDegree_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_monomial toPolynomial_mul toPolynomial_sub toPolynomial_zero)

variable {Γ : Consts}

open Hex Polynomial

variable {n : ℕ}

theorem dense_C_zero : DensePoly.C (0 : K Γ n) = 0 := by
  apply DensePoly.ext_coeff
  intro j
  rw [DensePoly.coeff_C, DensePoly.coeff_zero]
  split_ifs <;> rfl

theorem dense_C_eq_zero {c : K Γ n} (h : DensePoly.C c = 0) : c = 0 := by
  have := congrArg (fun p => p.coeff 0) h
  simp only [DensePoly.coeff_C, ite_true, DensePoly.coeff_zero] at this
  exact this

theorem coeff_constZ (d : DensePoly (K Γ n)) (j : ℕ) :
    (constZ d).coeff j = DensePoly.C (d.coeff j) := by
  unfold constZ
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hj : j < d.size
  · rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp only [Option.map_some, Option.getD_some]
    rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
  · rw [Array.getElem?_eq_none (by simpa using hj), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le d (by omega)]
    exact dense_C_zero.symm

theorem coeff_subZMul (A B : DensePoly (K Γ n)) (j : ℕ) :
    (subZMul A B).coeff j = DensePoly.C (A.coeff j) - DensePoly.monomial 1 (B.coeff j) := by
  unfold subZMul
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hj : j < max A.size B.size
  · rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hj), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le A (by omega),
      DensePoly.coeff_eq_zero_of_size_le B (by omega)]
    apply Bridge.toPolynomial_injective
    rw [toPolynomial_sub, toPolynomial_C, toPolynomial_monomial]
    change toPolynomial 0 = C 0 - monomial 1 0
    rw [toPolynomial_zero]
    simp

theorem specialize_constZ (d : DensePoly (K Γ n)) (a : K Γ n) :
    Hex.DensePoly.specialize (constZ d) a = toPolynomial d := by
  ext j
  rw [Hex.DensePoly.coeff_specialize, coeff_toPolynomial, coeff_constZ,
    Hex.DensePoly.eval_toPolynomial, toPolynomial_C, eval_C]

theorem specialize_subZMul (A B : DensePoly (K Γ n)) (a : K Γ n) :
    Hex.DensePoly.specialize (subZMul A B) a =
      toPolynomial A - C a * toPolynomial B := by
  ext j
  rw [Hex.DensePoly.coeff_specialize, coeff_subZMul, Hex.DensePoly.eval_toPolynomial,
    toPolynomial_sub, toPolynomial_C, toPolynomial_monomial, eval_sub,
    eval_C, eval_monomial, pow_one, coeff_sub, coeff_C_mul, coeff_toPolynomial,
    coeff_toPolynomial, mul_comm]

theorem size_constZ (d : DensePoly (K Γ n)) : (constZ d).size = d.size := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have h1 := DensePoly.coeff_last_ne_zero_of_pos_size (constZ d) (by omega)
    rw [coeff_constZ, DensePoly.coeff_eq_zero_of_size_le d (by omega)] at h1
    exact h1 dense_C_zero
  · by_contra h
    rw [not_le] at h
    have h1 := DensePoly.coeff_last_ne_zero_of_pos_size d (by omega)
    have h2 := DensePoly.coeff_eq_zero_of_size_le (constZ d) (i := d.size - 1) (by omega)
    rw [coeff_constZ] at h2
    exact h1 (dense_C_eq_zero h2)

theorem natDegree_constZ (d : DensePoly (K Γ n)) :
    (constZ d).natDegree = (toPolynomial d).natDegree := by
  rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one,
    DensePoly.natDegree_eq_size_sub_one, size_constZ]

end ResultantPart

end SympyProofs.Calculus.RischExpLog
