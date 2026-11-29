module

public import SympyProofs.Calculus.RischExpLog.LogPart.Proof
public import SympyProofs.Calculus.RischExpLog.Reduced.Proof
public import SympyProofs.Calculus.RischExpLog.Bridge.Resultant
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.CharZero.Infinite

/-! The residue criterion for the logarithmic part: in an admissible tower, when the integrand
has a Liouville form, `logPart` does not answer `nonconstant`.

* At a root `β` of the squarefree denominator `d`, in an algebraic closure of `F`, the residue
  `a(β) / (D d)(β)` is a constant: the residue criterion of `Reduced/` at the minimal polynomial
  of `β`. In an admissible tower that constant lies in `k`.
* The resultant `r(z) = res_θ(d, a − z D d)` that `logPart` computes is, in the algebraic closure,
  `lc(d)ᴺ ∏_{d(β) = 0} (a(β) − z (D d)(β))`: both sides agree at every point of `K R (nc + n)`, by
  Hex's specialization of resultants, and `K R (nc + n)` is infinite.
* So `r ≠ 0`, and the monic `r` is `∏_{d(β) = 0} (z − a(β) / (D d)(β))`, whose coefficients
  lie in `k`. They are constants, and the check of `logPart` passes. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Root

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- At a root `β` of a squarefree `d` coprime to `D d`, in an algebraic closure of `F`: when
`a / d + r` has a Liouville form and `r` is integral at every irreducible factor of `d`, the
residue at `β` is a constant `c` of `F`, `a(β) = c (D d)(β)`. -/
theorem residue_at_root (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t))) {d a : F[X]}
    (hd : Squarefree d) (hcop : IsCoprime d (polyDelta D t d)) {r : L}
    (hr : ∀ P : F[X], Irreducible P → P ∣ d → IntegralAt P r)
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L t))
      (algebraMap F[X] L a / algebraMap F[X] L d + r))
    {β : AlgebraicClosure F} (hβ : aeval β d = 0) :
    ∃ c : F, D c = 0 ∧
      aeval β a = algebraMap F (AlgebraicClosure F) c * aeval β (polyDelta D t d) := by
  have hβi : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  have hP : Irreducible (minpoly F β) := minpoly.irreducible hβi
  have hPd : minpoly F β ∣ d := minpoly.dvd F β hβ
  have hn : ¬ minpoly F β ∣ polyDelta D t (minpoly F β) := by
    intro hPP
    obtain ⟨e, he⟩ := hPd
    have hdvd : minpoly F β ∣ polyDelta D t d := by
      rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hPP _)
    exact hP.not_isUnit (hcop.isUnit_of_dvd' ⟨e, he⟩ hdvd)
  obtain ⟨c, hcD, hdvd⟩ := residue_const hc hP hn hd hPd (hr _ hP hPd) h
  refine ⟨c, hcD, ?_⟩
  have h0 : aeval β (a - C c * polyDelta D t d) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  rwa [map_sub, map_mul, aeval_C, sub_eq_zero] at h0

end Root

section Identity

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] [CharZero R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

/-- `K R (nc + n)` read in an algebraic closure of the model. -/
noncomputable def closureVal : K R (nc + n) →+* AlgebraicClosure (Model k n) :=
  (algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp (K.val k)

omit [CharZero R] in
theorem closureVal_injective : Function.Injective (closureVal (R := R) (nc := nc) (n := n) k) :=
  (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective.comp (K.val_injective k)

/-- The resultant of `logPart` in an algebraic closure of the model:
`r(z) = lc(d)ᴺ ∏_{d(β) = 0} (A(β) − z B(β))`, at the formal degree `N` of `A − z B`. -/
theorem map_resultant (d A B : DensePoly (K R (nc + n))) :
    (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).map (closureVal k) =
      C (((Bridge.toPolynomial d).map (closureVal k)).leadingCoeff ^ (subZMul A B).natDegree) *
        (((Bridge.toPolynomial d).map (closureVal k)).roots.map fun β =>
          C (((Bridge.toPolynomial A).map (closureVal k)).eval β) -
            X * C (((Bridge.toPolynomial B).map (closureVal k)).eval β)).prod := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (closureVal_injective (R := R) (nc := nc) (n := n) k))
  rintro _ ⟨a, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hbound : ((Bridge.toPolynomial A - C a * Bridge.toPolynomial B).map
      (closureVal k)).natDegree ≤ (subZMul A B).natDegree :=
    natDegree_map_le.trans (specialize_subZMul A B a ▸ DensePoly.natDegree_specialize_le _ a)
  rw [eval_map, eval₂_at_apply, ← DensePoly.eval_toPolynomial, DensePoly.eval_resultant,
    specialize_constZ, specialize_subZMul, ← resultant_map_map, natDegree_constZ,
    ← natDegree_map (p := Bridge.toPolynomial d) (closureVal k),
    resultant_eq_prod_eval _ _ _ hbound (IsAlgClosed.splits _), eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_C]

end Identity

section Main

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (w : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

variable [CharZero R]

/-- The monic resultant of `logPart` in an algebraic closure of the model, when `d` is coprime to
`D d`: `r ≠ 0`, every `(D d)(β)` is nonzero, and the monic `r` is
`∏_{d(β) = 0} (z − a(β) / (D d)(β))`. -/
theorem map_monic_resultant {a d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    (hcopD : IsCoprime (Bridge.toPolynomial d) (Bridge.toPolynomial (polyD w m d))) :
    Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul a (polyD w m d))) ≠ 0 ∧
      (∀ β ∈ ((Bridge.toPolynomial d).map (closureVal k)).roots,
        ((Bridge.toPolynomial (polyD w m d)).map (closureVal k)).eval β ≠ 0) ∧
      (Bridge.toPolynomial (DensePoly.scale
          (DensePoly.resultant (constZ d) (subZMul a (polyD w m d))).leadingCoeff⁻¹
          (DensePoly.resultant (constZ d) (subZMul a (polyD w m d))))).map (closureVal k) =
        (((Bridge.toPolynomial d).map (closureVal k)).roots.map fun β =>
          X - C (((Bridge.toPolynomial a).map (closureVal k)).eval β /
            ((Bridge.toPolynomial (polyD w m d)).map (closureVal k)).eval β)).prod := by
  have hres := map_resultant k d a (polyD w m d)
  have hdΩ0 : (Bridge.toPolynomial d).map (closureVal k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd)
  have hcopΩ := (Polynomial.isCoprime_map (closureVal (R := R) (nc := nc) (n := n) k)).mpr hcopD
  generalize (Bridge.toPolynomial d).map (closureVal k) = dΩ at hres hdΩ0 hcopΩ ⊢
  generalize (Bridge.toPolynomial a).map (closureVal k) = aΩ at hres ⊢
  generalize (Bridge.toPolynomial (polyD w m d)).map (closureVal k) = bΩ at hres hcopΩ ⊢
  have hb0 : ∀ β ∈ dΩ.roots, bΩ.eval β ≠ 0 := by
    intro β hβ h0
    obtain ⟨u, v, huv⟩ := hcopΩ
    have := congrArg (eval β) huv
    rw [eval_add, eval_mul, eval_mul, ((mem_roots hdΩ0).mp hβ).eq_zero, h0, mul_zero,
      mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have hfactor : ∀ β ∈ dΩ.roots, C (aΩ.eval β) - X * C (bΩ.eval β) =
      C (-bΩ.eval β) * (X - C (aΩ.eval β / bΩ.eval β)) := by
    intro β hβ
    rw [mul_sub, ← C_mul, neg_mul, mul_div_cancel₀ _ (hb0 β hβ), C_neg, C_neg]
    ring
  have hC : (dΩ.roots.map fun β => C (-bΩ.eval β)).prod =
      C ((dΩ.roots.map fun β => -bΩ.eval β).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [Multiset.map_congr rfl hfactor, Multiset.prod_map_mul, ← mul_assoc, hC, ← C_mul] at hres
  generalize hMdef : (dΩ.roots.map fun β => X - C (aΩ.eval β / bΩ.eval β)).prod = M at hres ⊢
  have hκ0 : dΩ.leadingCoeff ^ (subZMul a (polyD w m d)).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hdΩ0))
      (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
        exact hb0 β hβ (neg_eq_zero.mp h))
  generalize dΩ.leadingCoeff ^ (subZMul a (polyD w m d)).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod = κ at hres hκ0
  have hMm : M.Monic := by
    rw [← hMdef]
    exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  generalize DensePoly.resultant (constZ d) (subZMul a (polyD w m d)) = r at hres ⊢
  have hr0 : Bridge.toPolynomial r ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hres
    exact mul_ne_zero (C_ne_zero.mpr hκ0) hMm.ne_zero hres.symm
  have hlc : closureVal k r.leadingCoeff = κ := by
    rw [← Bridge.leadingCoeff_toPolynomial, ← leadingCoeff_map, hres, leadingCoeff_mul,
      leadingCoeff_C, hMm.leadingCoeff, mul_one]
  refine ⟨hr0, hb0, ?_⟩
  rw [Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, hres, map_inv₀, hlc,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ0, C_1, one_mul]

/-- The residues are constants: in an admissible tower, when the integrand has a Liouville form,
`a(β) / (D d)(β)` lies in `k` at every root `β` of the denominator `d` of Hermite reduction. -/
theorem residue_mem_range
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {f : K R (nc + (n + 1))} {hr : HermiteResult R (nc + n)} (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    ∀ β ∈ ((Bridge.toPolynomial hr.den).map (closureVal k)).roots,
      ((Bridge.toPolynomial hr.num).map (closureVal k)).eval β /
          ((Bridge.toPolynomial (polyD w m hr.den)).map (closureVal k)).eval β ∈
        Set.range ((algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
          (algebraMap k (Model k n))) := by
  obtain ⟨hfeq, hden0, hsep, hcopD, -⟩ := hermiteReduce_spec w m hh
  obtain ⟨-, hb0, -⟩ := map_monic_resultant k w m (a := hr.num) hden0 hcopD
  set D := modelDer fun i => K.val k (w i) with hDdef
  set t := (Bridge.toPolynomial m.deriv).map (K.val k) with htdef
  have hc := noNewConstants_of_admissible w m k hk
  set dF := (Bridge.toPolynomial hr.den).map (K.val k) with hdFdef
  set aF := (Bridge.toPolynomial hr.num).map (K.val k) with haFdef
  have hδ : polyDelta D t dF = (Bridge.toPolynomial (polyD w m hr.den)).map (K.val k) :=
    (map_val_polyD w m k hr.den).symm
  -- the Liouville form of `a / d + r` in the model
  set rL := algebraMap (Model k n)[X] (Model k (n + 1))
      ((Bridge.toPolynomial hr.poly).map (K.val k)) +
    algebraMap (Model k n)[X] (Model k (n + 1))
        ((Bridge.toPolynomial hr.special).map (K.val k)) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (X ^ hr.k) with hrLdef
  have hmono : (Bridge.toPolynomial (DensePoly.monomial hr.k (1 : K R (nc + n)))).map (K.val k) =
      X ^ hr.k := by
    rw [Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul,
      Polynomial.map_pow, Polynomial.map_X]
  have hform : HasLiouvilleForm (stepDer D (algebraMap (Model k n)[X] (Model k (n + 1)) t))
      (algebraMap (Model k n)[X] (Model k (n + 1)) aF /
        algebraMap (Model k n)[X] (Model k (n + 1)) dF + rL) := by
    have h1 := hf.sub (HasLiouvilleForm.der (K.val k (n := n + 1) hr.g))
    rw [modelDer_tower] at h1
    convert h1 using 1
    rw [hfeq]
    simp only [map_add, K.join, map_div₀, K.val_der, modelDer_tower, K.val_evalGen, hmono,
      hrLdef]
    ring
  -- `d` is squarefree and coprime to `D d` in the model
  have hdsq : Squarefree dF :=
    ((show (Bridge.toPolynomial hr.den).Separable from hsep).map).squarefree
  have hcop : IsCoprime dF (polyDelta D t dF) := by
    rw [hδ, hdFdef, Polynomial.isCoprime_map]
    exact hcopD
  -- the reduced part is integral at every irreducible factor of `d`
  have hrint : ∀ P : (Model k n)[X], Irreducible P → P ∣ dF → IntegralAt P rL := by
    intro P hP hPd
    have hPX : ¬ P ∣ X ^ hr.k := by
      intro hPX
      cases m with
      | prim w₀ =>
        rw [hermiteReduce_k_prim w hh, pow_zero] at hPX
        exact hP.not_isUnit (isUnit_of_dvd_one hPX)
      | hexp w₀ =>
        have hXP : X ∣ P := hP.dvd_symm irreducible_X (hP.prime.dvd_of_dvd_pow hPX)
        have hXd : X ∣ dF := hXP.trans hPd
        have ht : t = C (K.val k w₀) * X := by
          rw [htdef, Monomial.deriv, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
        have hXδ : X ∣ polyDelta D t dF := by
          obtain ⟨e, he⟩ := hXd
          rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, polyDelta_X, ht]
          exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        exact not_isUnit_X (hcop.isUnit_of_dvd' hXd hXδ)
    have h1 : IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1))
        ((Bridge.toPolynomial hr.special).map (K.val k)) /
          algebraMap (Model k n)[X] (Model k (n + 1)) (X ^ hr.k)) := ⟨_, _, hPX, rfl⟩
    exact (integralAt_algebraMap hP.prime _).add hP.prime h1
  -- the residue at each root
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hmapι : ∀ p : DensePoly (K R (nc + n)), (Bridge.toPolynomial p).map (closureVal k) =
      ((Bridge.toPolynomial p).map (K.val k)).map
        (algebraMap (Model k n) (AlgebraicClosure (Model k n))) := fun p => by
    rw [Polynomial.map_map]
    rfl
  intro β hβ
  have hdΩ0 : (Bridge.toPolynomial hr.den).map (closureVal k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hden0)
  have hroot : aeval β dF = 0 := by
    have h1 := (mem_roots hdΩ0).mp hβ
    rwa [IsRoot.def, hmapι, eval_map_algebraMap] at h1
  obtain ⟨c, hcD, hres⟩ := residue_at_root hc hdsq hcop hrint hform hroot
  obtain ⟨c₀, rfl⟩ := constantsAre_of_admissible w m k hk c hcD
  refine ⟨c₀, ?_⟩
  rw [hδ, haFdef, ← eval_map_algebraMap, ← eval_map_algebraMap, ← hmapι, ← hmapι] at hres
  rw [hres, mul_div_cancel_right₀ _ (hb0 β hβ)]
  rfl

/-- The residue criterion: in an admissible tower, when the integrand has a Liouville form, the
monic resultant of the logarithmic part has constant coefficients, so `logPart` does not answer
`nonconstant`. -/
theorem logPartExact_ne_nonconstant
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {f : K R (nc + (n + 1))} {hr : HermiteResult R (nc + n)} (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    logPartExact w m hr.num hr.den ≠ .nonconstant := by
  obtain ⟨-, hden0, -, hcopD, -⟩ := hermiteReduce_spec w m hh
  obtain ⟨-, -, hmon⟩ := map_monic_resultant k w m (a := hr.num) hden0 hcopD
  have hρ := residue_mem_range k w m hk hh hf
  generalize ((Bridge.toPolynomial hr.den).map (closureVal k)).roots = rs at hmon hρ
  have hMl : (rs.map fun β => X - C (((Bridge.toPolynomial hr.num).map (closureVal k)).eval β /
      ((Bridge.toPolynomial (polyD w m hr.den)).map (closureVal k)).eval β)).prod ∈
      Polynomial.lifts ((algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
        (algebraMap k (Model k n))) := by
    refine Subsemiring.multiset_prod_mem _ _ fun x hx => ?_
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨c₀, hc₀⟩ := hρ β hβ
    rw [← hc₀]
    exact (mem_lifts _).mpr ⟨X - C c₀, by rw [Polynomial.map_sub, map_X, map_C]⟩
  rw [← hmon] at hMl
  unfold logPartExact
  dsimp only
  rw [resZ_eq]
  generalize DensePoly.resultant (constZ hr.den) (subZMul hr.num (polyD w m hr.den)) = r
    at hMl ⊢
  have hall : ∀ j, K.der w ((DensePoly.scale r.leadingCoeff⁻¹ r).coeff j) = 0 := by
    intro j
    obtain ⟨c₀, hc₀⟩ := (lifts_iff_coeff_lifts _).mp hMl j
    rw [Polynomial.coeff_map, Bridge.coeff_toPolynomial, closureVal, RingHom.comp_apply,
      RingHom.comp_apply] at hc₀
    have hval := (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective hc₀
    apply K.val_injective k
    rw [K.val_der, ← hval, modelDer_const, map_zero]
  -- the check of `logPart` passes
  by_cases ha : (hr.num == 0) = true
  · rw [ite_eq_left ha]
    exact fun h => by cases h
  rw [ite_eq_right ha]
  by_cases hz : (r == 0) = true
  · rw [ite_eq_left hz]
    exact fun h => by cases h
  rw [ite_eq_right hz]
  have hcheck : ¬ (!((DensePoly.scale r.leadingCoeff⁻¹ r).toArray.all fun c =>
      K.der w c == 0)) = true := by
    rw [all_of_coeff fun j => by rw [hall j]; exact beq_self_eq_true 0]
    decide
  rw [ite_eq_right hcheck]
  exact logPartWith_ne_nonconstant w m _ _ _

/-- The residue criterion for `logPart`, whose answer `nonconstant` is that of
`logPartExact`. -/
theorem logPart_ne_nonconstant
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) {nc' : ℕ}
    {f : K R (nc + (n + 1))} {hr : HermiteResult R (nc + n)} (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    logPart (nc := nc') w m hr.num hr.den ≠ .nonconstant := by
  rcases logPart_eq w m nc' hr.num hr.den with h | ⟨r, lp, -, h⟩ <;> rw [h]
  · exact logPartExact_ne_nonconstant k w m hk hh hf
  · exact fun h0 => by cases h0

end Main

end SympyProofs.Calculus.RischExpLog
