module

public import SympyProofs.Calculus.RischExpLog.Constants.Program
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Floor
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra

/-! The arithmetic over `ℚ` behind the rational relations of the constants. `K 0` is `ℚ`
(`K.toRat`). With an algebraic constant, a constant of `K 1 = ℚ(α)` has coordinates in the basis
`1, α, …, α^{e−1}`: they are unique, since `pα` is the minimal polynomial of `α` by Gauss's lemma,
so the `e` rows of the coordinates of a row of constants vanish at a rational vector exactly when
the row does. A common denominator turns a rational vector into an integer one. A natural root
`m ≥ 1` of a nonzero `p` over `ℚ` has `m |lc p| ≤ Σ_{i < deg p} |pᵢ|`, and no root reaches a
`B > 0` at which the leading term dominates, `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ`. The laws of
`ratRows`, and of `natValue` and `natRoots` that read them, are in `Solve/`. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial eval_toPolynomial leadingCoeff_toPolynomial
  natDegree_toPolynomial toPolynomial toPolynomial_add toPolynomial_mul toPolynomial_scale
  toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ}

theorem rowValue_map_mul (r q : List ℚ) (d : ℚ) :
    rowValue r (q.map (· * d)) = rowValue r q * d := by
  induction r generalizing q with
  | nil => simp [rowValue]
  | cons a r ih =>
    cases q with
    | nil => simp [rowValue]
    | cons b q =>
      simp only [rowValue, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- A common denominator `D` of a list of rationals, with the integer vector `D · q`. -/
theorem exists_intVector (q : List ℚ) : ∃ (D : ℕ) (z : List ℤ), D ≠ 0 ∧ z.length = q.length ∧
    z.map (fun a : ℤ => (a : ℚ)) = q.map (· * (D : ℚ)) := by
  induction q with
  | nil => exact ⟨1, [], one_ne_zero, rfl, rfl⟩
  | cons a q ih =>
    obtain ⟨D, z, hD, hz, hzq⟩ := ih
    refine ⟨D * a.den, (a.num * D) :: z.map (· * a.den), mul_ne_zero hD a.den_nz,
      by simp [hz], ?_⟩
    simp only [List.map_cons, List.map_map]
    congr 1
    · push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    · have := congrArg (List.map (· * (a.den : ℚ))) hzq
      simp only [List.map_map] at this
      convert this using 2
      · funext x
        simp
      · funext x
        simp [mul_assoc]

/-- `pα` is irreducible over `ℚ`, by Gauss's lemma. -/
theorem irreducible_alphaRat [AlphaRoot pα] :
    Irreducible ((HexPolyTheory.toPolynomial pα).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (AlphaRoot.monic (p := pα)).isPrimitive).mp AlphaRoot.irreducible

variable [Alpha pα]

section Rat

open Hex

/-- The value of a polynomial in no variables is its constant coefficient. -/
theorem constantCoeff_toMvPolynomial (p : Poly 0) :
    MvPolynomial.constantCoeff (HexMvPolyTheory.toMvPolynomial p) = Poly.const p := by
  rw [MvPolynomial.constantCoeff_eq, ← HexMvPolyTheory.monoEquiv_zero,
    HexMvPolyTheory.coeff_toMvPolynomial]
  rfl

theorem constantCoeff_rat_injective :
    Function.Injective ((Int.castRingHom ℚ).comp
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) ℤ →+* ℤ)) := by
  intro p q h
  rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q]
  exact congrArg MvPolynomial.C (Int.cast_injective h)

/-- `RepRing p 0`, the polynomials in no variables, in `ℚ`. -/
noncomputable def repRat : RepRing pα 0 →+* ℚ :=
  Ideal.Quotient.lift _ ((Int.castRingHom ℚ).comp MvPolynomial.constantCoeff) fun P hP => by
    rw [RingHom.mem_ker, ← map_zero (repEval pα 0), repEval_zero_injective.eq_iff] at hP
    rw [hP, map_zero]

theorem repRat_mk (P : MvPolynomial (Fin 0) ℤ) :
    repRat (pα := pα) (RepRing.mk pα 0 P) = ((MvPolynomial.constantCoeff P : ℤ) : ℚ) :=
  Ideal.Quotient.lift_mk _ _ _

theorem repRat_injective : Function.Injective (repRat (pα := pα)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := RepRing.mk_surjective z
  rw [repRat_mk] at hz
  have hP : P = 0 := constantCoeff_rat_injective (hz.trans (map_zero _).symm)
  rw [hP, map_zero]

/-- The model of `K 0` in `ℚ`. -/
noncomputable def modelToRat : KModel pα 0 →+* ℚ :=
  IsFractionRing.lift repRat_injective

theorem modelToRat_toModel (p : Poly 0) :
    modelToRat (p.toModel (pα := pα)) = ((Poly.const p : ℤ) : ℚ) := by
  rw [modelToRat, Poly.toModel, IsFractionRing.lift_algebraMap, Poly.val, repRat_mk,
    constantCoeff_toMvPolynomial]

/-- The rational value of a constant over `ℤ`, from any fraction that stands for it. -/
def K.toRat : K (pα := pα) 0 → ℚ :=
  Quotient.lift (fun a : Frac 0 => ((Poly.const a.num : ℤ) : ℚ) / ((Poly.const a.den : ℤ) : ℚ))
    fun a b h => by
      have key : ∀ c : Frac 0, ((Poly.const c.num : ℤ) : ℚ) / ((Poly.const c.den : ℤ) : ℚ) =
          modelToRat (c.toModel (pα := pα)) := fun c => by
        rw [Frac.toModel, map_div₀, modelToRat_toModel, modelToRat_toModel]
      rw [key, key, (Frac.sameValue_iff a b).mp h]

theorem K.toRat_eq (x : K (pα := pα) 0) : K.toRat x = modelToRat (K.toModelHom x) := by
  induction x using K.ind with
  | h a =>
    change ((Poly.const a.num : ℤ) : ℚ) / ((Poly.const a.den : ℤ) : ℚ) = modelToRat a.toModel
    rw [Frac.toModel, map_div₀, modelToRat_toModel, modelToRat_toModel]

/-- The rational value as a ring homomorphism. -/
noncomputable def K.toRatHom : K (pα := pα) 0 →+* ℚ := modelToRat.comp K.toModelHom

theorem K.toRat_eq_hom (x : K (pα := pα) 0) : K.toRat x = K.toRatHom x := K.toRat_eq x

theorem K.toRatHom_injective : Function.Injective (K.toRatHom (pα := pα)) :=
  modelToRat.injective.comp K.toModel_injective

theorem K.ratCast_toRat (c : K (pα := pα) 0) : ((K.toRat c : ℚ) : K 0) = c :=
  K.toRatHom_injective (by rw [map_ratCast, K.toRat_eq_hom, Rat.cast_id])

/-- `K 0` is `ℚ`. -/
noncomputable def K.ratEquiv : ℚ ≃+* K (pα := pα) 0 :=
  RingEquiv.ofBijective (Rat.castHom (K 0))
    ⟨(Rat.castHom (K 0)).injective, fun c => ⟨K.toRat c, K.ratCast_toRat c⟩⟩

end Rat

section Coords

open Hex Polynomial

/-- The value of a polynomial in no variables, in `ℚ`. -/
noncomputable def constRat : Poly 0 →+* ℚ :=
  (Int.castRingHom ℚ).comp
    ((MvPolynomial.constantCoeff : MvPolynomial (Fin 0) ℤ →+* ℤ).comp
      (HexMvPolyTheory.equiv (cmp := lexArray)).toRingHom)

theorem constRat_apply (c : Poly 0) : constRat c = ((Poly.const c : ℤ) : ℚ) := by
  simp [constRat, constantCoeff_toMvPolynomial]

theorem toPolynomial_ratPoly (p : Poly 1) :
    toPolynomial (ratPoly p) = (toPolynomial (Poly.toUni p)).map constRat := by
  have h : (fun c : Poly 0 => ((Poly.const c : ℤ) : ℚ)) = ⇑constRat :=
    funext fun c => (constRat_apply c).symm
  rw [ratPoly, h, Bridge.toPolynomial_ofCoeffs_map]

theorem toPolynomial_alphaRat (pα : DensePoly ℤ) :
    toPolynomial (alphaRat pα) = (toPolynomial pα).map (Int.castRingHom ℚ) := by
  rw [alphaRat, ← Bridge.toPolynomial_ofCoeffs_map]
  rfl

/-- A polynomial in `α` alone, at `α`. -/
theorem K.aeval_ratPoly (p : Poly 1) :
    aeval (K.alpha : K (pα := pα) 1) (toPolynomial (ratPoly p)) = K.ofPoly p := by
  have hR : ((aeval (K.alpha : K (pα := pα) 1)).toRingHom.comp
      (mapRingHom ((Int.castRingHom ℚ).comp MvPolynomial.constantCoeff))).comp
        (MvPolynomial.finSuccEquiv ℤ 0).toRingHom = K.polyEmbed := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [MvPolynomial.finSuccEquiv_X_zero, K.alpha]
  have h := RingHom.congr_fun hR (HexMvPolyTheory.toMvPolynomial p)
  have h2 := RingHom.congr_fun (K.polyEmbed_comp (pα := pα) (n := 1)) p
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, K.ofPolyHom_apply] at h h2
  have hP : (toPolynomial (Poly.toUni p)).map constRat =
      (MvPolynomial.finSuccEquiv ℤ 0 (HexMvPolyTheory.toMvPolynomial p)).map
        ((Int.castRingHom ℚ).comp MvPolynomial.constantCoeff) := by
    rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), Bridge.recursiveMap_eq,
      Polynomial.map_map]
    rfl
  rw [← h2, ← h, toPolynomial_ratPoly, hP]
  rfl

variable [AlphaRoot pα]

/-- `α` is a root of `pα`. -/
theorem K.aeval_alpha_self : aeval (K.alpha : K (pα := pα) 1) (toPolynomial pα) = 0 := by
  have hC : algebraMap ℤ (K (pα := pα) 1) = K.polyEmbed.comp MvPolynomial.C := RingHom.ext_int _ _
  have hR : (repEval pα 1).comp MvPolynomial.C = MvPolynomial.C.comp ZAlpha.ofInt :=
    RingHom.ext_int _ _
  have hX : repEval pα 1 (MvPolynomial.X (Fin.last 0)) = MvPolynomial.C ZAlpha.root := by
    simp [repEval_X, isAlphaVar, ZAlpha.alphaDeg_pos]
  rw [aeval_def, hC, K.alpha, ← K.polyEmbed_X, ← hom_eval₂, K.polyEmbed_eq_zero, hom_eval₂, hR,
    hX, ← hom_eval₂, ZAlpha.eval₂_root_self, map_zero]

theorem K.aeval_alpha_alphaRat :
    aeval (K.alpha : K (pα := pα) 1) (toPolynomial (alphaRat pα)) = 0 := by
  rw [toPolynomial_alphaRat, ← algebraMap_int_eq, aeval_map_algebraMap, K.aeval_alpha_self]

/-- `pα` over `ℚ` is the minimal polynomial of `α`. -/
theorem K.minpoly_alpha :
    (toPolynomial pα).map (Int.castRingHom ℚ) = minpoly ℚ (K.alpha : K (pα := pα) 1) :=
  minpoly.eq_of_irreducible_of_monic irreducible_alphaRat
    (by rw [← toPolynomial_alphaRat]; exact K.aeval_alpha_alphaRat)
    ((AlphaRoot.monic (p := pα)).map _)

/-- **The powers of `α` below `e` are independent over `ℚ`.** -/
theorem K.eq_zero_of_aeval_alpha {R : ℚ[X]} (hR : R.natDegree < alphaDeg pα)
    (h : aeval (K.alpha : K (pα := pα) 1) R = 0) : R = 0 := by
  by_contra hne
  have hd := minpoly.dvd ℚ (K.alpha : K (pα := pα) 1) h
  rw [← K.minpoly_alpha] at hd
  have hle := Polynomial.natDegree_le_of_dvd hd hne
  rw [(AlphaRoot.monic (p := pα)).natDegree_map, ZAlpha.natDegree_eq] at hle
  omega

/-- **The coordinates are those of the value.** `coordPoly` has degree below `e`, and its value at
`α` is the fraction. -/
theorem Frac.coordPoly_spec (a : Frac 1) :
    aeval (K.alpha : K (pα := pα) 1) (toPolynomial (Frac.coordPoly pα a)) = K.mk a ∧
      (toPolynomial (Frac.coordPoly pα a)).natDegree < alphaDeg pα := by
  have he := ZAlpha.alphaDeg_pos (pα := pα)
  unfold Frac.coordPoly
  split
  · rename_i h
    rw [K.isZeroAlpha_iff_ofPoly] at h
    refine ⟨?_, by rw [toPolynomial_zero, natDegree_zero]; exact he⟩
    rw [toPolynomial_zero, map_zero, K.mk_eq_div, h, div_zero]
  rename_i h
  rw [Bool.not_eq_true, ← Bool.not_eq_true, K.isZeroAlpha_iff_ofPoly] at h
  have hDα : aeval (K.alpha : K (pα := pα) 1) (toPolynomial (ratPoly a.den)) ≠ 0 := by
    rw [K.aeval_ratPoly]; exact h
  have hPα := K.aeval_alpha_alphaRat (pα := pα)
  have hmonic : (toPolynomial (alphaRat pα)).Monic := by
    rw [toPolynomial_alphaRat]; exact (AlphaRoot.monic (p := pα)).map _
  have hPne : alphaRat pα ≠ 0 := fun h0 => hmonic.ne_zero (by rw [h0, toPolynomial_zero])
  generalize hr : DensePoly.xgcd (ratPoly a.den) (alphaRat pα) = r
  have hB : toPolynomial r.left * toPolynomial (ratPoly a.den) +
      toPolynomial r.right * toPolynomial (alphaRat pα) = toPolynomial r.gcd := by
    rw [← toPolynomial_mul, ← toPolynomial_mul, ← toPolynomial_add, ← hr,
      DensePoly.xgcd_bezout_field]
  have hdvd := DensePoly.gcd_dvd_inputs_field (ratPoly a.den) (alphaRat pα)
  rw [← DensePoly.xgcd_gcd_eq_gcd, hr] at hdvd
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := hdvd
  have hG : IsUnit (toPolynomial r.gcd) := by
    have hPw := congrArg toPolynomial hw
    rw [toPolynomial_mul] at hPw
    have hirr : Irreducible (toPolynomial (alphaRat pα)) := by
      rw [toPolynomial_alphaRat]; exact irreducible_alphaRat
    rcases hirr.isUnit_or_isUnit hPw with hg | ⟨v, hv⟩
    · exact hg
    · exfalso
      apply hDα
      have hDu := congrArg toPolynomial hu
      rw [toPolynomial_mul] at hDu
      have hGP : toPolynomial r.gcd = toPolynomial (alphaRat pα) * ↑v⁻¹ := by
        rw [hPw, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [hDu, hGP, map_mul, map_mul, hPα, zero_mul, zero_mul]
  obtain ⟨c, hc, hcG⟩ := Polynomial.isUnit_iff.mp hG
  have hc0 : r.gcd.coeff 0 = c := by rw [← coeff_toPolynomial, ← hcG, coeff_C_zero]
  have hlc : (alphaRat pα).leadingCoeff = 1 := by
    rw [← leadingCoeff_toPolynomial]; exact hmonic
  have hRem : ∀ f : DensePoly ℚ, aeval (K.alpha : K (pα := pα) 1)
      (toPolynomial (DensePoly.pseudoDivMod f (alphaRat pα)).2) =
        aeval (K.alpha : K (pα := pα) 1) (toPolynomial f) := fun f => by
    by_cases hlt : f.size < (alphaRat pα).size
    · rw [DensePoly.pseudoDivMod_of_size_lt _ _ hlt]
    · have hrec := congrArg (fun g => aeval (K.alpha : K (pα := pα) 1) (toPolynomial g))
        (DensePoly.pseudoDivMod_reconstruct f (alphaRat pα) hPne (by omega))
      simp only [toPolynomial_scale, toPolynomial_add, toPolynomial_mul, map_add, map_mul, hlc,
        one_pow, map_one, one_mul, hPα, mul_zero, zero_add] at hrec
      exact hrec.symm
  refine ⟨?_, ?_⟩
  · have hB' := congrArg (aeval (K.alpha : K (pα := pα) 1)) hB
    rw [map_add, map_mul, map_mul, hPα, mul_zero, add_zero, ← hcG, aeval_C, K.aeval_ratPoly] at hB'
    have hcK : algebraMap ℚ (K (pα := pα) 1) c ≠ 0 :=
      (map_ne_zero (algebraMap ℚ (K (pα := pα) 1))).mpr hc.ne_zero
    have hL : aeval (K.alpha : K (pα := pα) 1) (toPolynomial r.left) ≠ 0 := fun h0 =>
      hcK (by rw [← hB', h0, zero_mul])
    rw [toPolynomial_scale, map_mul, hRem, toPolynomial_mul, map_mul, K.aeval_ratPoly, hc0, aeval_C,
      K.mk_eq_div, map_inv₀, ← hB']
    field_simp
  · have hsize := DensePoly.pseudoDivMod_remainder_lt (ratPoly a.num * r.left) _ hPne
    have hPdeg : (alphaRat pα).size - 1 = alphaDeg pα := by
      rw [← DensePoly.natDegree_eq_size_sub_one, ← natDegree_toPolynomial, toPolynomial_alphaRat,
        (AlphaRoot.monic (p := pα)).natDegree_map, ZAlpha.natDegree_eq]
    rw [toPolynomial_scale]
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    omega

theorem Frac.coordPoly_eq {a b : Frac 1} (h : K.mk (pα := pα) a = K.mk b) :
    Frac.coordPoly pα a = Frac.coordPoly pα b := by
  obtain ⟨ha, hda⟩ := Frac.coordPoly_spec (pα := pα) a
  obtain ⟨hb, hdb⟩ := Frac.coordPoly_spec (pα := pα) b
  apply Bridge.toPolynomial_injective
  refine sub_eq_zero.mp (K.eq_zero_of_aeval_alpha ?_ (by rw [map_sub, ha, hb, h, sub_self]))
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hda hdb)

end Coords

/-- The coordinates of a constant in the basis `1, α, …, α^{e−1}`. -/
def K.coordsOf [AlphaRoot pα] : K (pα := pα) 1 → List ℚ :=
  Quotient.lift (fun a : Frac 1 => (List.range (alphaDeg pα)).map (Frac.coordPoly pα a).coeff)
    fun _ _ hab => by rw [Frac.coordPoly_eq (pα := pα) (Quotient.sound hab)]

/-- The coordinates of a constant in the basis `1, α, …, α^{e−1}`; `[]` without an algebraic
constant. -/
def K.coords (x : K (pα := pα) 1) : List ℚ :=
  if h : 0 < alphaDeg pα then
    haveI := Alpha.root h
    K.coordsOf x
  else []

section Coords

open Hex Polynomial

variable [AlphaRoot pα]

/-- The polynomial over `ℚ` of the coordinates. -/
noncomputable def K.coordPoly : K (pα := pα) 1 → ℚ[X] :=
  Quotient.lift (fun a : Frac 1 => toPolynomial (Frac.coordPoly pα a))
    fun _ _ h => by rw [Frac.coordPoly_eq (pα := pα) (Quotient.sound h)]

theorem K.coordPoly_spec (x : K (pα := pα) 1) :
    aeval K.alpha (K.coordPoly x) = x ∧ (K.coordPoly x).natDegree < alphaDeg pα := by
  induction x using K.ind with
  | h a => exact Frac.coordPoly_spec a

theorem K.coords_getD (x : K (pα := pα) 1) {k : ℕ} (hk : k < alphaDeg pα) :
    (K.coords x).getD k 0 = (K.coordPoly x).coeff k := by
  induction x using K.ind with
  | h a =>
    rw [K.coords, dite_eq_left (ZAlpha.alphaDeg_pos (pα := pα))]
    change ((List.range (alphaDeg pα)).map (Frac.coordPoly pα a).coeff).getD k 0 =
      (toPolynomial (Frac.coordPoly pα a)).coeff k
    rw [coeff_toPolynomial, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl

/-- A row of constants at a rational vector, through the coordinates. -/
theorem K.coords_rows (row : List (K (pα := pα) 1)) (q : List ℚ) :
    ∃ T : ℚ[X], T.natDegree < alphaDeg pα ∧
      aeval K.alpha T = (List.zipWith (· * ·) row (q.map fun a : ℚ => (a : K 1))).sum ∧
      ∀ k < alphaDeg pα, rowValue (row.map fun c => (K.coords c).getD k 0) q = T.coeff k := by
  have he := ZAlpha.alphaDeg_pos (pα := pα)
  induction row generalizing q with
  | nil => exact ⟨0, by simpa using he, by simp, fun k _ => by simp [rowValue]⟩
  | cons c row ih =>
    cases q with
    | nil => exact ⟨0, by simpa using he, by simp, fun k _ => by simp [rowValue]⟩
    | cons a q =>
      obtain ⟨T, hT, hv, hc⟩ := ih q
      obtain ⟨hcv, hcd⟩ := K.coordPoly_spec c
      refine ⟨C a * K.coordPoly c + T, ?_, ?_, fun k hk => ?_⟩
      · exact lt_of_le_of_lt (natDegree_add_le _ _)
          (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hcd) hT)
      · rw [map_add, map_mul, aeval_C, hcv, hv, List.map_cons, List.zipWith_cons_cons,
          List.sum_cons, eq_ratCast, mul_comm]
      · have hk' := hc k hk
        simp only [rowValue, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at hk' ⊢
        rw [hk', K.coords_getD c hk, coeff_add, coeff_C_mul, mul_comm]

/-- **Rows by coordinates.** The `e` rows of the coordinates of a row of constants vanish at `q`
exactly when the row does. -/
theorem K.coords_rows_iff (row : List (K (pα := pα) 1)) (q : List ℚ) :
    (∀ k < alphaDeg pα, rowValue (row.map fun c => (K.coords c).getD k 0) q = 0) ↔
      (List.zipWith (· * ·) row (q.map fun a : ℚ => (a : K 1))).sum = 0 := by
  obtain ⟨T, hT, hv, hc⟩ := K.coords_rows row q
  rw [← hv]
  constructor
  · intro h
    have hT0 : T = 0 := by
      ext k
      by_cases hk : k < alphaDeg pα
      · rw [← hc k hk, h k hk, coeff_zero]
      · rw [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hT0, map_zero]
  · intro h k hk
    rw [hc k hk, K.eq_zero_of_aeval_alpha hT h, coeff_zero]

end Coords

section Roots

open Polynomial

section Horner

variable {M : Type} [CommSemiring M]

/-- `Σⱼ cⱼ Xʲ` as a polynomial. -/
noncomputable def listPoly : List M → M[X]
  | [] => 0
  | c :: cs => C c + X * listPoly cs

theorem eval_listPoly (cs : List M) (x : M) : (listPoly cs).eval x = evalList cs x := by
  induction cs with
  | nil => simp [listPoly, evalList]
  | cons c cs ih =>
    simp only [listPoly, eval_add, eval_C, eval_mul, eval_X, ih]
    rfl

theorem coeff_listPoly (cs : List M) (i : ℕ) : (listPoly cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [listPoly]
  | cons c cs ih =>
    cases i with
    | zero => simp [listPoly]
    | succ i => simp [listPoly, coeff_X_mul, ih]

theorem listPoly_ne_zero {cs : List M} {c : M} (hc : c ∈ cs) (h0 : c ≠ 0) : listPoly cs ≠ 0 := by
  intro h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have := coeff_listPoly cs i
  rw [h, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at this
  exact h0 this.symm

/-- The values `cs.getD i 0` of `listPoly cs` give it back from any nonzero entry. -/
theorem listPoly_ne_zero_of_any {cs : List M} [DecidableEq M]
    (h : cs.any (· != 0) = true) : listPoly cs ≠ 0 := by
  obtain ⟨c, hc, hc0⟩ := List.any_eq_true.mp h
  exact listPoly_ne_zero hc (by simpa using hc0)

/-- `(1, x, …, x^{k−1})`. -/
def powers (x : M) : ℕ → List M
  | 0 => []
  | k + 1 => 1 :: (powers x k).map (x * ·)

theorem length_powers (x : M) (k : ℕ) : (powers x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powers, ih]

theorem map_powers {N : Type} [CommSemiring N] (φ : M →+* N) (x : M) (k : ℕ) :
    (powers x k).map φ = powers (φ x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powers, List.map_cons, map_one, List.map_map]
    congr 1
    rw [← ih, List.map_map]
    exact List.map_congr_left fun y _ => by simp

theorem sum_zipWith_map_mul (as bs : List M) (x : M) :
    (List.zipWith (· * ·) as (bs.map (x * ·))).sum = x * (List.zipWith (· * ·) as bs).sum := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
      ring

/-- Horner's rule is the value of the coefficients at the powers. -/
theorem sum_zipWith_powers (cs : List M) (x : M) :
    (List.zipWith (· * ·) cs (powers x cs.length)).sum = evalList cs x := by
  induction cs with
  | nil => simp [evalList]
  | cons c cs ih =>
    simp only [List.length_cons, powers, List.zipWith_cons_cons, List.sum_cons,
      sum_zipWith_map_mul, ih, mul_one]
    rfl

theorem evalList_map {N : Type} [CommSemiring N] (φ : M →+* N) (cs : List M) (x : M) :
    evalList (cs.map φ) (φ x) = φ (evalList cs x) := by
  induction cs with
  | nil => simp [evalList]
  | cons c cs ih =>
    simp only [List.map_cons, evalList, List.foldr_cons] at ih ⊢
    rw [ih, map_add, map_mul]

end Horner

/-- A natural root `m ≥ 1` of a nonzero `p` over `ℚ` has `m |lc p| ≤ Σ_{i < deg p} |pᵢ|`. -/
theorem natRoot_le {p : ℚ[X]} (hp : p ≠ 0) {m : ℕ} (hm : 0 < m) (h : p.eval (m : ℚ) = 0) :
    (m : ℚ) * |p.leadingCoeff| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| := by
  set d := p.natDegree with hd
  have hx : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exfalso
    have hp0 : p.natDegree = 0 := hd0
    rw [eq_C_of_natDegree_eq_zero hp0, eval_C] at h
    exact hp (by rw [eq_C_of_natDegree_eq_zero hp0, h, C_0])
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hd] at h
  have e : p.coeff d * (m : ℚ) ^ d = -∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i := by
    linear_combination h
  have key : |p.coeff d| * (m : ℚ) ^ d ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i := by
    calc |p.coeff d| * (m : ℚ) ^ d = |p.coeff d * (m : ℚ) ^ d| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) m) d)]
      _ = |∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i| := by rw [e, abs_neg]
      _ ≤ ∑ i ∈ Finset.range d, |p.coeff i * (m : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i := Finset.sum_congr rfl fun i _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) m) i)]
  have key2 : ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i ≤
      (∑ i ∈ Finset.range d, |p.coeff i|) * (m : ℚ) ^ (d - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have : i ≤ d - 1 := by
      rw [Finset.mem_range] at hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx this) (abs_nonneg _)
  have hpow : (m : ℚ) ^ d = m * m ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : (0 : ℚ) < (m : ℚ) ^ (d - 1) := by positivity
  rw [leadingCoeff, ← hd]
  rw [hpow] at key
  nlinarith

theorem sum_range_eq_list (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A natural number below a nonnegative rational is below the floor computed from its numerator
and denominator. -/
theorem le_num_div_den {x : ℚ} {m : ℕ} (h : (m : ℚ) ≤ x) : m ≤ x.num.toNat / x.den := by
  rw [Nat.le_div_iff_mul_le x.den_pos]
  have hx : 0 ≤ x := le_trans (Nat.cast_nonneg m) h
  have h2 : (0 : ℤ) ≤ x.num := Rat.num_nonneg.mpr hx
  have h1 : (m : ℚ) * x.den ≤ x.num := by
    calc (m : ℚ) * x.den ≤ x * x.den := by gcongr
      _ = x.num := Rat.mul_den_eq_num x
  have h3 : ((m * x.den : ℕ) : ℤ) ≤ x.num := by exact_mod_cast h1
  omega

/-- A natural root of a nonzero `p` is at most `natRootBound p`. -/
theorem le_natRootBound {p : Hex.DensePoly ℚ} (hp : p ≠ 0) {m : ℕ}
    (h : (toPolynomial p).eval (m : ℚ) = 0) : m ≤ natRootBound p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  have hT : toPolynomial p ≠ 0 := fun h0 =>
    hp ((HexPolyTheory.equiv (R := ℚ)).injective (h0.trans toPolynomial_zero.symm))
  have hle := natRoot_le hT hm h
  have hlc : 0 < |(toPolynomial p).leadingCoeff| :=
    abs_pos.mpr (leadingCoeff_ne_zero.mpr hT)
  have hm' : (m : ℚ) ≤ (∑ i ∈ Finset.range (toPolynomial p).natDegree,
      |(toPolynomial p).coeff i|) / |(toPolynomial p).leadingCoeff| := by
    rw [le_div_iff₀ hlc]
    exact hle
  have hb := le_num_div_den hm'
  unfold natRootBound
  simp only [natDegree_toPolynomial, coeff_toPolynomial,
    leadingCoeff_toPolynomial, Hex.DensePoly.natDegree_eq_size_sub_one] at hb
  dsimp only
  rw [sum_range_eq_list]
  omega

/-- At a root `x ≥ 0` of `p`, `|lc p| xᵈ ≤ Σ_{i < d} |pᵢ| xⁱ` for `d = deg p`. -/
theorem lc_mul_pow_le_of_root {p : ℚ[X]} {x : ℚ} (hx : 0 ≤ x) (h : p.eval x = 0) :
    |p.leadingCoeff| * x ^ p.natDegree ≤
      ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ i := by
  rw [eval_eq_sum_range, Finset.sum_range_succ] at h
  have e : p.coeff p.natDegree * x ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by linear_combination h
  calc |p.leadingCoeff| * x ^ p.natDegree = |p.coeff p.natDegree * x ^ p.natDegree| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx _), leadingCoeff]
    _ = |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| := by rw [e, abs_neg]
    _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ i :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]

/-- When the leading term of `p` dominates at `B > 0`, `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ`, no
`x ≥ B` is a root: `|lc p| xᵈ Bᵈ ≤ (Σ_{i < d} |pᵢ| xⁱ) Bᵈ ≤ xᵈ Σ_{i < d} |pᵢ| Bⁱ`. -/
theorem eval_ne_zero_of_dominates {p : ℚ[X]} {B x : ℚ} (hB : 0 < B) (hBx : B ≤ x)
    (hdom : ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * B ^ i <
      |p.leadingCoeff| * B ^ p.natDegree) : p.eval x ≠ 0 := by
  intro h
  have hx : 0 < x := lt_of_lt_of_le hB hBx
  have h1 := lc_mul_pow_le_of_root hx.le h
  set d := p.natDegree
  have h2 : (∑ i ∈ Finset.range d, |p.coeff i| * x ^ i) * B ^ d ≤
      x ^ d * ∑ i ∈ Finset.range d, |p.coeff i| * B ^ i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ d := (Finset.mem_range.mp hi).le
    have hpow : x ^ i * B ^ d ≤ x ^ d * B ^ i := by
      have e1 : B ^ d = B ^ i * B ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      have e2 : x ^ d = x ^ i * x ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      have h3 : B ^ (d - i) ≤ x ^ (d - i) := pow_le_pow_left₀ hB.le hBx _
      have h4 : 0 ≤ x ^ i * B ^ i := by positivity
      rw [e1, e2]
      nlinarith
    calc |p.coeff i| * x ^ i * B ^ d = |p.coeff i| * (x ^ i * B ^ d) := by ring
      _ ≤ |p.coeff i| * (x ^ d * B ^ i) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = x ^ d * (|p.coeff i| * B ^ i) := by ring
  have hxd : 0 < x ^ d := pow_pos hx d
  have hBd : 0 < B ^ d := pow_pos hB d
  have h5 : |p.leadingCoeff| * x ^ d * B ^ d ≤
      (∑ i ∈ Finset.range d, |p.coeff i| * x ^ i) * B ^ d :=
    mul_le_mul_of_nonneg_right h1 hBd.le
  have h6 : x ^ d * ∑ i ∈ Finset.range d, |p.coeff i| * B ^ i <
      x ^ d * (|p.leadingCoeff| * B ^ d) :=
    mul_lt_mul_of_pos_left hdom hxd
  nlinarith

/-- `dominatesAt` is the domination of the leading term, read on the polynomial. -/
theorem dominatesAt_iff (p : Hex.DensePoly ℚ) (B : ℕ) :
    dominatesAt p B = true ↔
      ∑ i ∈ Finset.range (toPolynomial p).natDegree,
          |(toPolynomial p).coeff i| * (B : ℚ) ^ i <
        |(toPolynomial p).leadingCoeff| * (B : ℚ) ^ (toPolynomial p).natDegree := by
  simp only [dominatesAt, decide_eq_true_eq, natDegree_toPolynomial,
    coeff_toPolynomial, leadingCoeff_toPolynomial,
    Hex.DensePoly.natDegree_eq_size_sub_one]
  rw [sum_range_eq_list]

/-- Every natural root of a nonzero `p` is below `doublingBound p fuel B`, from any `B ≥ 1`. -/
theorem lt_doublingBound {p : Hex.DensePoly ℚ} (hp : p ≠ 0) {m : ℕ}
    (h : (toPolynomial p).eval (m : ℚ) = 0) :
    ∀ (fuel B : ℕ), 1 ≤ B → m < doublingBound p fuel B
  | 0, _, _ => by
    have := le_natRootBound hp h
    unfold doublingBound
    omega
  | fuel + 1, B, hB => by
    unfold doublingBound
    split
    · rename_i hdom
      by_contra hmB
      exact eval_ne_zero_of_dominates (B := (B : ℚ)) (by exact_mod_cast hB)
        (by exact_mod_cast Nat.le_of_not_lt hmB) ((dominatesAt_iff p B).mp hdom) h
    · exact lt_doublingBound hp h fuel (2 * B) (by omega)

/-- The candidate of a linear `p` with root `r`: `r` when it is a natural number. -/
theorem mem_natCandidate (r : ℚ) (m : ℕ) :
    m ∈ (if (r.den == 1 && decide (0 ≤ r.num)) = true then [r.num.toNat] else []) ↔
      (m : ℚ) = r := by
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨hd, hn⟩ := hc
    rw [List.mem_singleton]
    have hr : ((r.num.toNat : ℕ) : ℚ) = r := by
      rw [← Rat.intCast_num_of_den_eq_one hd, ← Int.toNat_of_nonneg hn]
      norm_cast
    constructor
    · rintro rfl
      exact hr
    · intro h
      exact_mod_cast h.trans hr.symm
  · simp only [List.not_mem_nil, false_iff]
    intro h
    apply hc
    subst h
    simp [Rat.den_natCast, Rat.num_natCast]

/-- `natRootsQ` finds exactly the natural roots of a nonzero `p` over `ℚ`. -/
theorem natRootsQ_mem {p : Hex.DensePoly ℚ} (hp : p ≠ 0) (m : ℕ) :
    m ∈ natRootsQ p ↔ (toPolynomial p).eval (m : ℚ) = 0 := by
  have hT : toPolynomial p ≠ 0 := fun h0 =>
    hp ((HexPolyTheory.equiv (R := ℚ)).injective (h0.trans toPolynomial_zero.symm))
  unfold natRootsQ
  by_cases h2 : p.size = 2
  · have hdeg : (toPolynomial p).natDegree = 1 := by
      rw [natDegree_toPolynomial, Hex.DensePoly.natDegree_eq_size_sub_one, h2]
    have hc1 : p.coeff 1 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hT
      rwa [leadingCoeff, hdeg, coeff_toPolynomial] at this
    have heval : (toPolynomial p).eval (m : ℚ) = p.coeff 0 + p.coeff 1 * m := by
      rw [eval_eq_sum_range, hdeg]
      simp [Finset.sum_range_succ, coeff_toPolynomial]
    have key : (m : ℚ) = -p.coeff 0 / p.coeff 1 ↔ p.coeff 0 + p.coeff 1 * m = 0 := by
      rw [eq_div_iff hc1]
      constructor <;> intro h <;> linarith
    simp only [h2, beq_self_eq_true, ↓reduceIte]
    rw [heval, ← key]
    exact mem_natCandidate _ m
  · have h2' : (p.size == 2) = false := by simpa using h2
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filter, List.mem_range, beq_iff_eq, ← Hex.DensePoly.eval_eq_evalImpl,
      ← eval_toPolynomial]
    exact ⟨fun h => h.2, fun h => ⟨lt_doublingBound hp h _ 1 le_rfl, h⟩⟩

/-- The row polynomial over `ℚ` is `listPoly` of the row. -/
theorem toPolynomial_ofCoeffs_toArray (q : List ℚ) :
    toPolynomial (Hex.DensePoly.ofCoeffs q.toArray) = listPoly q := by
  ext i
  rw [coeff_toPolynomial, Hex.DensePoly.coeff_ofCoeffs, coeff_listPoly]
  simp
  rfl

theorem rowValue_of_forall_zero {r : List ℚ} (h : ∀ a ∈ r, a = 0) (q : List ℚ) :
    rowValue r q = 0 := by
  induction r generalizing q with
  | nil => simp [rowValue]
  | cons a r ih =>
    cases q with
    | nil => simp [rowValue]
    | cons b q =>
      have := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) q
      simp only [rowValue, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this, h a List.mem_cons_self, zero_mul, add_zero]

end Roots

end SympyProofs.Calculus.RischExpLog
