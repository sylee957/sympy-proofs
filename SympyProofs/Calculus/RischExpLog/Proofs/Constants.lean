module

public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import SympyProofs.Calculus.RischExpLog.Proofs.Step
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Floor
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! The arithmetic behind the rational relations of the constants. `K (free 0) 0` is `ℚ`
(`K.toRat`), and `K (free 0) m` is `ℚ(γ₁, …, γₘ)`. Over that field a constant has coordinates in
the basis `1, α, …, α^{e−1}`: they are unique, since `p` is the minimal polynomial of `α` by
Gauss's lemma, so the `e` rows of the coordinates of a row of constants vanish at a rational vector
exactly when the row does. A common denominator turns a rational vector into an integer one.

A natural root `m ≥ 1` of a nonzero `p` over `ℚ` has `m |lc p| ≤ Σ_{i < deg p} |pᵢ|`, and no root
reaches a `B > 0` at which the leading term dominates, `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ`. The laws
of `ratRows`, and of `natValue` and `natRoots` that read them, are in `Proofs/Linear`. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial eval_toPolynomial leadingCoeff_toPolynomial
  natDegree_toPolynomial toPolynomial toPolynomial_add toPolynomial_mul toPolynomial_scale
  toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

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

section Rat

open Hex

/-- In `free m`, `p(α)` is the last variable. -/
theorem Consts.mv_free (m n : ℕ) :
    (Consts.free m).mv n = MvPolynomial.X (Fin.last ((Consts.free m).m + n)) := by
  induction n with
  | zero =>
    apply (lastEquiv ℤ).injective
    refine (Consts.lastEquiv_mv_zero _).trans (Eq.trans ?_ (lastEquiv_X_last ℤ).symm)
    change HexMvPolyTheory.recursiveMap (DensePoly.monomial 1 1 : DensePoly (Poly m)) = _
    rw [Bridge.recursiveMap_eq, HexPolyTheory.toPolynomial_monomial, Polynomial.map_monomial,
      map_one, Polynomial.monomial_one_one_eq_X]
  | succ n ih =>
    rw [Consts.mv_succ, ih]
    exact Poly.mvLift_X _

/-- The last variable divides a polynomial without a constant coefficient in it. -/
theorem X_last_dvd_iff {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℤ) :
    MvPolynomial.X (Fin.last k) ∣ P ↔ (lastEquiv ℤ P).coeff 0 = 0 := by
  rw [← map_dvd_iff (lastEquiv ℤ), lastEquiv_X_last, Polynomial.X_dvd_iff]

/-- `RepRing (free 0) 0`, the polynomials in `α = 0` over `ℤ`, in `ℚ`. -/
noncomputable def repRat : RepRing (.free 0) 0 →+* ℚ :=
  RepRing.eval (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) fun _ => 0) (by
    rw [Consts.mv_free, MvPolynomial.eval₂Hom_X'])

theorem repRat_injective : Function.Injective repRat :=
  RepRing.eval_injective _ fun P hP => by
    rw [Consts.mv_free]
    refine (X_last_dvd_iff P).mpr ?_
    have hx : (fun _ : Fin (0 + 0 + 1) => (0 : ℚ)) =
        Fin.lastCases (motive := fun _ => ℚ) 0 fun _ => 0 := by
      funext i
      refine Fin.lastCases (Fin.lastCases_last (motive := fun _ => ℚ) ..).symm (fun j => j.elim0) i
    change MvPolynomial.eval₂Hom _ (fun _ : Fin (0 + 0 + 1) => (0 : ℚ)) P = 0 at hP
    rw [hx, K.eval₂_lastCases, Polynomial.eval₂_at_zero] at hP
    change (lastEquiv ℤ (n := 0) P).coeff 0 = 0
    rw [MvPolynomial.eq_C_of_isEmpty ((lastEquiv ℤ (n := 0) P).coeff 0)] at hP ⊢
    rw [MvPolynomial.eval₂Hom_C, eq_intCast, Int.cast_eq_zero] at hP
    rw [hP, map_zero]

/-- The model of `K (free 0) 0` in `ℚ`. -/
noncomputable def modelToRat : KModel (.free 0) 0 →+* ℚ :=
  IsFractionRing.lift repRat_injective

theorem modelToRat_toModel (p : Poly ((Consts.free 0).vars 0)) :
    modelToRat p.toModel = ((MvPoly.eval (fun _ => 0) p : ℤ) : ℚ) := by
  rw [modelToRat, Poly.toModel, IsFractionRing.lift_algebraMap, Poly.val, repRat, RepRing.eval_mk,
    K.eval_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, ← eq_intCast
    (Int.castRingHom ℚ), MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  congr 1

/-- The rational value of an element of `K (free 0) 0`, from any fraction that stands for it. -/
def K.toRat : K (.free 0) 0 → ℚ :=
  Quotient.lift (fun a : Frac (.free 0) 0 => ((MvPoly.eval (fun _ => 0) a.num : ℤ) : ℚ) /
      ((MvPoly.eval (fun _ => 0) a.den : ℤ) : ℚ))
    fun a b h => by
      rw [← modelToRat_toModel, ← modelToRat_toModel, ← modelToRat_toModel, ← modelToRat_toModel,
        ← map_div₀, ← map_div₀]
      exact congrArg _ ((Frac.sameValue_iff a b).mp h)

/-- The rational value as a ring homomorphism. -/
noncomputable def K.toRatHom : K (.free 0) 0 →+* ℚ := modelToRat.comp K.toModelHom

theorem K.toRat_eq_hom (x : K (.free 0) 0) : K.toRat x = K.toRatHom x := by
  induction x using K.ind with
  | h a =>
    change ((MvPoly.eval (fun _ => 0) a.num : ℤ) : ℚ) / ((MvPoly.eval (fun _ => 0) a.den : ℤ) : ℚ) =
      modelToRat a.toModel
    rw [Frac.toModel, map_div₀, modelToRat_toModel, modelToRat_toModel]

theorem K.toRatHom_injective : Function.Injective K.toRatHom := K.toRatHom.injective

theorem K.ratCast_toRat (c : K (.free 0) 0) : ((K.toRat c : ℚ) : K (.free 0) 0) = c :=
  K.toRatHom_injective (by rw [map_ratCast, K.toRat_eq_hom, Rat.cast_id])

end Rat

/-! `ℚ(γ₁, …, γₘ)`, the field `K (free 0) m`, is the field of fractions of `ℤ[γ₁, …, γₘ]`
(`gammaHom`), and it is inside the constants `K Γ 0` (`gammaEmbed`). There `p` is the minimal
polynomial of `α`, by Gauss's lemma, so each constant has unique coordinates. -/

section Gamma

open Hex

/-- `ℤ[γ₁, …, γₘ]` inside `ℚ(γ₁, …, γₘ)`. -/
noncomputable def gammaHom (m : ℕ) : MvPolynomial (Fin m) ℤ →+* K (.free 0) m :=
  K.polyEmbed.comp (MvPolynomial.rename fun i =>
    ((i.cast (Nat.zero_add m).symm).castSucc : Fin (0 + m + 1))).toRingHom

theorem lastEquiv_rename_castSucc {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    lastEquiv ℤ (MvPolynomial.rename Fin.castSucc P) = Polynomial.C P := by
  have h : (lastEquiv ℤ).toRingHom.comp (MvPolynomial.rename Fin.castSucc).toRingHom =
      (Polynomial.C : MvPolynomial (Fin k) ℤ →+* _) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    change lastEquiv ℤ (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, lastEquiv_X_castSucc]
  exact RingHom.congr_fun h P

theorem ofGamma_eq {m : ℕ} (p : Poly m) :
    ofGamma p = gammaHom m (HexMvPolyTheory.toMvPolynomial p) := by
  have h : HexMvPolyTheory.toMvPolynomial
      (Poly.ofLast (DensePoly.C (p.cast (Nat.zero_add m).symm)) : Poly (0 + m + 1)) =
      MvPolynomial.rename (fun i => ((i.cast (Nat.zero_add m).symm).castSucc : Fin (0 + m + 1)))
        (HexMvPolyTheory.toMvPolynomial p) := by
    apply (lastEquiv ℤ).injective
    rw [Poly.lastEquiv_toMvPolynomial, Poly.toLast_ofLast, Bridge.recursiveMap_eq,
      HexPolyTheory.toPolynomial_C, Polynomial.map_C, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply, Poly.toMvPolynomial_cast,
      ← lastEquiv_rename_castSucc, MvPolynomial.rename_rename]
    rfl
  rw [ofGamma, ← K.ofPolyHom_apply, ← K.polyEmbed_comp, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply]
  exact congrArg _ h

theorem gammaHom_injective (m : ℕ) : Function.Injective (gammaHom m) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have h := K.polyEmbed_eq_zero.mp hP
  rw [Consts.mv_free] at h
  have h' := (X_last_dvd_iff (k := 0 + m) _).mp h
  have e : MvPolynomial.rename
      (fun i => ((i.cast (Nat.zero_add m).symm).castSucc : Fin (0 + m + 1))) P =
        MvPolynomial.rename Fin.castSucc
          (MvPolynomial.rename (Fin.cast (Nat.zero_add m).symm) P) := by
    rw [MvPolynomial.rename_rename]
    rfl
  change (lastEquiv ℤ (MvPolynomial.rename _ P)).coeff 0 = 0 at h'
  rw [e, lastEquiv_rename_castSucc, Polynomial.coeff_C_zero] at h'
  exact MvPolynomial.rename_injective _ (Fin.cast_injective _) (h'.trans (map_zero _).symm)

theorem exists_gammaHom {m : ℕ} (Q : MvPolynomial (Fin (0 + m + 1)) ℤ) :
    ∃ P, gammaHom m P = K.polyEmbed (Γ := .free 0) (n := m) Q := by
  refine ⟨MvPolynomial.rename (Fin.cast (Nat.zero_add m)) ((lastEquiv ℤ Q).coeff 0), ?_⟩
  refine sub_eq_zero.mp (((map_sub K.polyEmbed _ _).symm).trans (K.polyEmbed_eq_zero.mpr ?_))
  rw [Consts.mv_free]
  refine (X_last_dvd_iff (k := 0 + m) _).mpr ?_
  change (lastEquiv ℤ (MvPolynomial.rename _ (MvPolynomial.rename _ _) - Q)).coeff 0 = 0
  have e : (fun i => ((i.cast (Nat.zero_add m).symm).castSucc : Fin (0 + m + 1))) ∘
      Fin.cast (Nat.zero_add m) = Fin.castSucc := rfl
  rw [MvPolynomial.rename_rename, e, map_sub, lastEquiv_rename_castSucc, Polynomial.coeff_sub,
    Polynomial.coeff_C_zero, sub_self]

/-- `ℚ(γ₁, …, γₘ)` as an algebra over `ℤ[γ₁, …, γₘ]`. -/
@[instance_reducible] noncomputable def gammaAlgebra (m : ℕ) :
    Algebra (MvPolynomial (Fin m) ℤ) (K (.free 0) m) := (gammaHom m).toAlgebra

attribute [local instance] gammaAlgebra

/-- `ℚ(γ₁, …, γₘ)` is the field of fractions of `ℤ[γ₁, …, γₘ]`. -/
theorem gamma_isFractionRing (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℤ) (K (.free 0) m) := by
  have : FaithfulSMul (MvPolynomial (Fin m) ℤ) (K (.free 0) m) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (gammaHom_injective m)
  refine IsFractionRing.of_field _ _ fun z => ?_
  induction z using K.ind with
  | h a =>
    have hp : ∀ p : Poly ((Consts.free 0).vars m), ∃ P, gammaHom m P = K.ofPoly p := fun p => by
      obtain ⟨P, hP⟩ := exists_gammaHom (HexMvPolyTheory.toMvPolynomial p)
      refine ⟨P, hP.trans ?_⟩
      rw [← K.ofPolyHom_apply, ← K.polyEmbed_comp, RingHom.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply]
    obtain ⟨P, hP⟩ := hp a.num
    obtain ⟨Q, hQ⟩ := hp a.den
    exact ⟨P, Q, by rw [K.mk_eq_div, ← hP, ← hQ]; rfl⟩

attribute [local instance] gamma_isFractionRing

/-- `ℤ[γ₁, …, γₘ]` inside the constants `K Γ 0`. -/
noncomputable def constHom (Γ : Consts) : MvPolynomial (Fin Γ.m) ℤ →+* K Γ 0 :=
  K.polyEmbed.comp (MvPolynomial.rename fun i => (i.castSucc : Fin (Γ.m + 0 + 1))).toRingHom

theorem constHom_injective : Function.Injective (constHom Γ) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have h := (map_dvd_iff (lastEquiv ℤ)).mpr (K.polyEmbed_eq_zero.mp hP)
  change _ ∣ lastEquiv ℤ (MvPolynomial.rename (Fin.castSucc (n := Γ.m)) P) at h
  rw [lastEquiv_rename_castSucc] at h
  by_contra hne
  refine (Γ.monic_mv 0).not_dvd_of_degree_lt (Polynomial.C_ne_zero.mpr hne) ?_ h
  rw [Polynomial.degree_C hne, Polynomial.degree_eq_natDegree (Γ.monic_mv 0).ne_zero,
    Γ.natDegree_mv]
  exact_mod_cast Γ.deg_pos

/-- `ℚ(γ₁, …, γₘ)` inside the constants `K Γ 0`. -/
noncomputable def gammaEmbed (Γ : Consts) : K (.free 0) Γ.m →+* K Γ 0 :=
  IsFractionRing.lift (A := MvPolynomial (Fin Γ.m) ℤ) (constHom_injective (Γ := Γ))

theorem gammaEmbed_gammaHom (P : MvPolynomial (Fin Γ.m) ℤ) :
    gammaEmbed Γ (gammaHom Γ.m P) = constHom Γ P :=
  IsFractionRing.lift_algebraMap _ P

end Gamma

section Coords

open Hex Polynomial

attribute [local instance] gammaAlgebra gamma_isFractionRing

theorem toPolynomial_alphaPoly {m : ℕ} (P : DensePoly (Poly m)) :
    toPolynomial (alphaPoly P) = (HexMvPolyTheory.recursiveMap P).map (gammaHom m) := by
  have h : (ofGamma : Poly m → _) =
      ⇑((gammaHom m).comp (HexMvPolyTheory.equiv (cmp := lexArray)).toRingHom) := by
    funext c
    rw [ofGamma_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      HexMvPolyTheory.equiv_apply]
  rw [alphaPoly, h, Bridge.toPolynomial_ofCoeffs_map, Bridge.recursiveMap_eq, Polynomial.map_map]

/-- A polynomial in the constants, at `α`. -/
theorem eval₂_alphaPoly (p : Poly (Γ.vars 0)) :
    (toPolynomial (alphaPoly (Poly.toLast p))).eval₂ (gammaEmbed Γ) K.alpha = K.ofPoly p := by
  have hR : (eval₂RingHom (constHom Γ) K.alpha).comp (lastEquiv ℤ).toRingHom =
      K.polyEmbed (Γ := Γ) (n := 0) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    change eval₂ (constHom Γ) K.alpha (lastEquiv ℤ (MvPolynomial.X i)) = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [lastEquiv_X_last, eval₂_X, K.polyEmbed_X]
      rfl
    · rw [lastEquiv_X_castSucc, eval₂_C]
      change K.polyEmbed (MvPolynomial.rename _ (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X]
  have hc : (gammaEmbed Γ).comp (gammaHom Γ.m) = constHom Γ := RingHom.ext gammaEmbed_gammaHom
  have h := RingHom.congr_fun hR (HexMvPolyTheory.toMvPolynomial p)
  have h2 := RingHom.congr_fun (K.polyEmbed_comp (Γ := Γ) (n := 0)) p
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, K.ofPolyHom_apply] at h2
  rw [← h2, ← h, toPolynomial_alphaPoly, eval₂_map]
  change eval₂ ((gammaEmbed Γ).comp (gammaHom Γ.m)) _ _ = eval₂ (constHom Γ) _ (lastEquiv ℤ _)
  rw [hc, Poly.lastEquiv_toMvPolynomial]

/-- `α` is a root of `p`. -/
theorem eval₂_alphaPoly_p : (toPolynomial (alphaPoly Γ.p)).eval₂ (gammaEmbed Γ) K.alpha = 0 := by
  have h := eval₂_alphaPoly (Γ.poly 0)
  rw [K.ofPoly_eq_zero.mpr Poly.val_poly] at h
  rw [← h]
  exact congrArg (fun P => eval₂ _ _ (toPolynomial (alphaPoly P))) (Poly.toLast_ofLast Γ.p).symm

theorem monic_alphaPoly : (toPolynomial (alphaPoly Γ.p)).Monic := by
  rw [toPolynomial_alphaPoly]
  exact Γ.monic.map _

/-- `p` is irreducible over `ℚ(γ₁, …, γₘ)`, by Gauss's lemma. -/
theorem irreducible_alphaPoly : Irreducible (toPolynomial (alphaPoly Γ.p)) := by
  rw [toPolynomial_alphaPoly]
  exact (Monic.irreducible_iff_irreducible_map_fraction_map (K := K (.free 0) Γ.m) Γ.monic).mp
    Γ.irreducible

theorem natDegree_alphaPoly : (toPolynomial (alphaPoly Γ.p)).natDegree = Γ.deg := by
  rw [toPolynomial_alphaPoly, Γ.monic.natDegree_map, ← Γ.natDegree_mv 0, Γ.lastEquiv_mv_zero]

/-- **The powers of `α` below `e` are independent over `ℚ(γ₁, …, γₘ)`.** -/
theorem eq_zero_of_eval₂_alpha {R : (K (.free 0) Γ.m)[X]} (hR : R.natDegree < Γ.deg)
    (h : R.eval₂ (gammaEmbed Γ) K.alpha = 0) : R = 0 := by
  let _ : Algebra (K (.free 0) Γ.m) (K Γ 0) := (gammaEmbed Γ).toAlgebra
  by_contra hne
  have hmin : toPolynomial (alphaPoly Γ.p) = minpoly _ (K.alpha : K Γ 0) :=
    minpoly.eq_of_irreducible_of_monic irreducible_alphaPoly eval₂_alphaPoly_p monic_alphaPoly
  have hd := minpoly.dvd (K (.free 0) Γ.m) (K.alpha : K Γ 0) h
  rw [← hmin] at hd
  have hle := natDegree_le_of_dvd hd hne
  rw [natDegree_alphaPoly] at hle
  omega

/-- **The coordinates are those of the value.** `coords` has degree below `e`, and its value at
`α` is the fraction. -/
theorem Frac.coords_spec (a : Frac Γ 0) :
    (toPolynomial a.coords).eval₂ (gammaEmbed Γ) K.alpha = K.mk a ∧
      (toPolynomial a.coords).natDegree < Γ.deg := by
  have he := Γ.deg_pos
  unfold Frac.coords
  split
  · rename_i h
    rw [K.isZero_iff_ofPoly] at h
    refine ⟨?_, by rw [toPolynomial_zero, natDegree_zero]; exact he⟩
    rw [toPolynomial_zero, eval₂_zero, K.mk_eq_div, h, div_zero]
  rename_i h
  rw [Bool.not_eq_true, ← Bool.not_eq_true, K.isZero_iff_ofPoly] at h
  dsimp only
  have hD := eval₂_alphaPoly a.den
  have hN := eval₂_alphaPoly a.num
  have hPα := eval₂_alphaPoly_p (Γ := Γ)
  have hmonic := monic_alphaPoly (Γ := Γ)
  have hirr := irreducible_alphaPoly (Γ := Γ)
  have hdeg := natDegree_alphaPoly (Γ := Γ)
  generalize alphaPoly (Poly.toLast a.den) = D at hD ⊢
  generalize alphaPoly (Poly.toLast a.num) = N at hN ⊢
  generalize alphaPoly Γ.p = P at hPα hmonic hirr hdeg ⊢
  have hPne : P ≠ 0 := fun h0 => hmonic.ne_zero (by rw [h0, toPolynomial_zero])
  generalize hr : DensePoly.xgcd D P = r
  have hB : toPolynomial r.left * toPolynomial D + toPolynomial r.right * toPolynomial P =
      toPolynomial r.gcd := by
    rw [← toPolynomial_mul, ← toPolynomial_mul, ← toPolynomial_add, ← hr,
      DensePoly.xgcd_bezout_field]
  have hdvd := DensePoly.gcd_dvd_inputs_field D P
  rw [← DensePoly.xgcd_gcd_eq_gcd, hr] at hdvd
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := hdvd
  have hG : IsUnit (toPolynomial r.gcd) := by
    have hPw := congrArg toPolynomial hw
    rw [toPolynomial_mul] at hPw
    rcases hirr.isUnit_or_isUnit hPw with hg | ⟨v, hv⟩
    · exact hg
    · exfalso
      apply h
      have hDu := congrArg toPolynomial hu
      rw [toPolynomial_mul] at hDu
      have hGP : toPolynomial r.gcd = toPolynomial P * ↑v⁻¹ := by
        rw [hPw, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [← hD, hDu, hGP, eval₂_mul, eval₂_mul, hPα, zero_mul, zero_mul]
  obtain ⟨c, hc, hcG⟩ := Polynomial.isUnit_iff.mp hG
  have hc0 : r.gcd.coeff 0 = c := by rw [← coeff_toPolynomial, ← hcG, coeff_C_zero]
  have hlc : P.leadingCoeff = 1 := by
    rw [← leadingCoeff_toPolynomial]; exact hmonic
  have hRem : ∀ f : DensePoly (K (.free 0) Γ.m),
      (toPolynomial (DensePoly.pseudoDivMod f P).2).eval₂ (gammaEmbed Γ) K.alpha =
        (toPolynomial f).eval₂ (gammaEmbed Γ) K.alpha := fun f => by
    by_cases hlt : f.size < P.size
    · rw [DensePoly.pseudoDivMod_of_size_lt _ _ hlt]
    · have hrec := congrArg (fun g => (toPolynomial g).eval₂ (gammaEmbed Γ) K.alpha)
        (DensePoly.pseudoDivMod_reconstruct f P hPne (by omega))
      simp only [toPolynomial_scale, toPolynomial_add, toPolynomial_mul, eval₂_add, eval₂_mul, hlc,
        one_pow, map_one, one_mul, hPα, mul_zero, zero_add] at hrec
      exact hrec.symm
  refine ⟨?_, ?_⟩
  · have hB' := congrArg (fun g => g.eval₂ (gammaEmbed Γ) K.alpha) hB
    simp only [eval₂_add, eval₂_mul] at hB'
    rw [hPα, mul_zero, add_zero, ← hcG, eval₂_C, hD] at hB'
    have hcK : gammaEmbed Γ c ≠ 0 := (_root_.map_ne_zero _).mpr hc.ne_zero
    have hL : (toPolynomial r.left).eval₂ (gammaEmbed Γ) K.alpha ≠ 0 := fun h0 =>
      hcK (by rw [← hB', h0, zero_mul])
    rw [toPolynomial_scale, eval₂_mul, hRem, toPolynomial_mul, eval₂_mul, hN, hc0, eval₂_C,
      K.mk_eq_div, map_inv₀, ← hB']
    field_simp
  · have hsize := DensePoly.pseudoDivMod_remainder_lt (N * r.left) _ hPne
    have hPdeg : P.size - 1 = Γ.deg := by
      rw [← DensePoly.natDegree_eq_size_sub_one, ← natDegree_toPolynomial, hdeg]
    rw [toPolynomial_scale]
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    omega

theorem Frac.coords_eq {a b : Frac Γ 0} (h : K.mk a = K.mk b) : a.coords = b.coords := by
  obtain ⟨ha, hda⟩ := Frac.coords_spec a
  obtain ⟨hb, hdb⟩ := Frac.coords_spec b
  apply Bridge.toPolynomial_injective
  refine sub_eq_zero.mp (eq_zero_of_eval₂_alpha ?_ (by rw [eval₂_sub, ha, hb, h, sub_self]))
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hda hdb)

/-- The coordinates of a constant: the polynomial over `ℚ(γ₁, …, γₘ)` of degree below `e` whose
value at `α` it is. -/
def K.coords : K Γ 0 → DensePoly (K (.free 0) Γ.m) :=
  Quotient.lift Frac.coords fun _ _ h => Frac.coords_eq (Quotient.sound h)

theorem K.coords_spec (x : K Γ 0) :
    (toPolynomial x.coords).eval₂ (gammaEmbed Γ) K.alpha = x ∧
      (toPolynomial x.coords).natDegree < Γ.deg := by
  induction x using K.ind with
  | h a => exact Frac.coords_spec a

/-- The value of a row at a rational vector, through the coordinates. -/
theorem K.coords_rows (row : List (K Γ 0)) (q : List ℚ) :
    ∃ T : (K (.free 0) Γ.m)[X], T.natDegree < Γ.deg ∧
      T.eval₂ (gammaEmbed Γ) K.alpha =
        (List.zipWith (· * ·) row (q.map fun a : ℚ => (a : K Γ 0))).sum ∧
      ∀ k, (List.zipWith (· * ·) (row.map fun c => c.coords.coeff k)
        (q.map fun a : ℚ => (a : K (.free 0) Γ.m))).sum = T.coeff k := by
  have he := Γ.deg_pos
  induction row generalizing q with
  | nil => exact ⟨0, by simpa using he, by simp, fun k => by simp⟩
  | cons c row ih =>
    cases q with
    | nil => exact ⟨0, by simpa using he, by simp, fun k => by simp⟩
    | cons a q =>
      obtain ⟨T, hT, hv, hc⟩ := ih q
      obtain ⟨hcv, hcd⟩ := K.coords_spec c
      refine ⟨C (a : K (.free 0) Γ.m) * toPolynomial c.coords + T, ?_, ?_, fun k => ?_⟩
      · exact lt_of_le_of_lt (natDegree_add_le _ _)
          (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hcd) hT)
      · rw [eval₂_add, eval₂_mul, eval₂_C, hcv, hv, List.map_cons, List.zipWith_cons_cons,
          List.sum_cons, map_ratCast, mul_comm]
      · rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, hc k, coeff_add,
          coeff_C_mul, coeff_toPolynomial, mul_comm]

/-- **Rows by coordinates.** The `e` rows of the coordinates of a row of constants vanish at `q`
exactly when the row does. -/
theorem K.coords_rows_iff (row : List (K Γ 0)) (q : List ℚ) :
    (∀ k < Γ.deg, (List.zipWith (· * ·) (row.map fun c => c.coords.coeff k)
        (q.map fun a : ℚ => (a : K (.free 0) Γ.m))).sum = 0) ↔
      (List.zipWith (· * ·) row (q.map fun a : ℚ => (a : K Γ 0))).sum = 0 := by
  obtain ⟨T, hT, hv, hc⟩ := K.coords_rows row q
  rw [← hv]
  constructor
  · intro h
    have hT0 : T = 0 := by
      ext k : 2
      by_cases hk : k < Γ.deg
      · rw [← hc k, h k hk, coeff_zero]
      · rw [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hT0, eval₂_zero]
  · intro h k _
    rw [hc k, eq_zero_of_eval₂_alpha hT h, coeff_zero]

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
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (le_natRootBound hp h), h⟩⟩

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
