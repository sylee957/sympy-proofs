module

public import SympyProofs.Calculus.RischExpLog.Euclid.Proof
public import SympyProofs.Calculus.RischExpLog.Residue.Proof
public import Mathlib.Algebra.BigOperators.Field

/-! The logarithmic part is complete: in an admissible tower `logPart` never fails.

* A simple `a / d` whose residues are constants of `F` is a polynomial plus
  `Σ_α α D G_α / G_α`, for distinct `α` and `G_α` dividing `d` and `a − α D d`, when every root
  of `d` is a root of some `G_α`: at a root `β` of `d`, only the `G_α` with `α` the residue at
  `β` vanishes, and the numerator vanishes there.
* In an admissible tower, when the monic resultant `r` passes the check of `logPart`, it splits
  over `k`. Its squarefree part `Q` has the residues as its simple roots, so `gcdMod` gives pairs
  `(P, G)` whose roots `α` are the residues, each once, with `G(α)` the gcd of `d` and
  `a − α D d`.
* The checks of `logTerms` and `logDeriv` pass, and `h − L` is a polynomial. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Residues

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- A simple element whose residues are constants of `F`: when each `G` of a pair `(α, G)` divides
`d` and `a − α D d`, the `α` are distinct, and every root of `d` is a root of some `G`, then
`a / d − Σ α D G / G` is a polynomial. -/
theorem exists_poly_of_residues {d a : F[X]} (hd : Squarefree d)
    (hcop : IsCoprime d (polyDelta D t d)) (s : Finset (F × F[X]))
    (hinj : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y)
    (hdvd : ∀ x ∈ s, x.2 ∣ d ∧ x.2 ∣ a - C x.1 * polyDelta D t d)
    (hcover : ∀ β : AlgebraicClosure F, aeval β d = 0 → ∃ x ∈ s, aeval β x.2 = 0) :
    ∃ q : F[X], algebraMap F[X] L a / algebraMap F[X] L d -
      ∑ x ∈ s, algebraMap F[X] L (C x.1) *
        (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L x.2) / algebraMap F[X] L x.2) =
      algebraMap F[X] L q := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hx0 : ∀ x ∈ s, x.2 ≠ 0 := fun x hx h0 => hd0 (zero_dvd_iff.mp (h0 ▸ (hdvd x hx).1))
  set N := a - ∑ x ∈ s, C x.1 * polyDelta D t x.2 * (d / x.2) with hN
  -- `N` vanishes at every root of `d`
  have hroot : ∀ β : AlgebraicClosure F, aeval β d = 0 → aeval β N = 0 := by
    intro β hβ
    have hδ : aeval β (polyDelta D t d) ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (aeval β) huv
      rw [map_add, map_mul, map_mul, hβ, h0, mul_zero, mul_zero, add_zero, map_one] at this
      exact zero_ne_one this
    have hres : ∀ x ∈ s, aeval β x.2 = 0 →
        aeval β a = algebraMap F (AlgebraicClosure F) x.1 * aeval β (polyDelta D t d) := by
      intro x hx h0
      obtain ⟨e, he⟩ := (hdvd x hx).2
      have := congrArg (aeval β) he
      rw [map_sub, map_mul, map_mul, aeval_C, h0, zero_mul] at this
      exact sub_eq_zero.mp this
    obtain ⟨x₀, hx₀, hβx₀⟩ := hcover β hβ
    have hcof : ∀ x ∈ s, aeval β x.2 * aeval β (d / x.2) = aeval β d := fun x hx => by
      rw [← map_mul, EuclideanDomain.mul_div_cancel' (hx0 x hx) (hdvd x hx).1]
    rw [hN, map_sub, map_sum, Finset.sum_eq_single x₀]
    · obtain ⟨e, he⟩ := (hdvd x₀ hx₀).1
      have hde : d / x₀.2 = e := by rw [he, mul_div_cancel_left₀ _ (hx0 x₀ hx₀)]
      have hδd : aeval β (polyDelta D t d) = aeval β (polyDelta D t x₀.2) * aeval β e := by
        conv_lhs => rw [he]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hβx₀,
          zero_mul, zero_add, mul_comm]
      rw [hde, map_mul, map_mul, aeval_C, mul_assoc, ← hδd, ← hres x₀ hx₀ hβx₀, sub_self]
    · intro x hx hne
      have hβx : aeval β x.2 ≠ 0 := by
        intro h0
        refine hne (hinj x hx x₀ hx₀ ?_)
        have h1 := (hres x hx h0).symm.trans (hres x₀ hx₀ hβx₀)
        exact (algebraMap F (AlgebraicClosure F)).injective (mul_right_cancel₀ hδ h1)
      have h2 : aeval β (d / x.2) = 0 := by
        have := hcof x hx
        rw [hβ] at this
        exact (mul_eq_zero.mp this).resolve_left hβx
      rw [map_mul, h2, mul_zero]
    · exact fun h => absurd hx₀ h
  -- so `d` divides `N`
  have hdN : d ∣ N := by
    by_cases hN0 : N = 0
    · rw [hN0]
      exact dvd_zero d
    refine (dvd_iff_mult_le hd0 hN0).mpr fun β => ?_
    have h1 := (squarefree_iff_mult hd0).mp hd β
    rcases Nat.lt_or_ge (mult β d) 1 with h | h
    · omega
    have hβ : aeval β d = 0 := by
      have h3 : 0 < rootMultiplicity β (d.map (algebraMap F (AlgebraicClosure F))) := by
        unfold mult at h
        omega
      have := (rootMultiplicity_pos (Polynomial.map_ne_zero hd0)).mp h3
      rwa [IsRoot.def, eval_map_algebraMap] at this
    have h2 : 0 < mult β N := by
      unfold mult
      rw [rootMultiplicity_pos (Polynomial.map_ne_zero hN0), IsRoot.def, eval_map_algebraMap]
      exact hroot β hβ
    omega
  obtain ⟨q, hq⟩ := hdN
  refine ⟨q, ?_⟩
  have hterm : ∀ x ∈ s, algebraMap F[X] L (C x.1) *
      (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L x.2) / algebraMap F[X] L x.2) =
      algebraMap F[X] L (C x.1 * polyDelta D t x.2 * (d / x.2)) / algebraMap F[X] L d := by
    intro x hx
    rw [stepDer_algebraMap_delta]
    obtain ⟨e, he⟩ := (hdvd x hx).1
    have hde : d / x.2 = e := by rw [he, mul_div_cancel_left₀ _ (hx0 x hx)]
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [mul_zero] at he
      exact hd0 he
    rw [hde, he, map_mul, map_mul, map_mul]
    have h1 : algebraMap F[X] L x.2 ≠ 0 := algebraMap_ne_zero (hx0 x hx)
    have h2 : algebraMap F[X] L e ≠ 0 := algebraMap_ne_zero he0
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← map_sum, ← sub_div, ← map_sub, ← hN, hq,
    map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero hd0)]

end Residues

section Steps

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

open Hex

/-- `P` scaled by the inverse of its leading coefficient keeps its size and has leading
coefficient `1`. -/
theorem scale_monic {P : DensePoly (K R (nc + n))} (hP : P ≠ 0) :
    Bridge.toPolynomial (DensePoly.scale P.leadingCoeff⁻¹ P) =
        C P.leadingCoeff⁻¹ * Bridge.toPolynomial P ∧
      (DensePoly.scale P.leadingCoeff⁻¹ P).size = P.size ∧
      (DensePoly.scale P.leadingCoeff⁻¹ P).leadingCoeff = 1 := by
  have hT : Bridge.toPolynomial (DensePoly.scale P.leadingCoeff⁻¹ P) =
      C P.leadingCoeff⁻¹ * Bridge.toPolynomial P := Bridge.toPolynomial_scale _ _
  have hP0 : Bridge.toPolynomial P ≠ 0 := toPolynomial_ne_zero.mpr hP
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [← Bridge.leadingCoeff_toPolynomial]
    exact leadingCoeff_ne_zero.mpr hP0
  have hS0 : Bridge.toPolynomial (DensePoly.scale P.leadingCoeff⁻¹ P) ≠ 0 := by
    rw [hT]
    exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hlc)) hP0
  refine ⟨hT, ?_, ?_⟩
  · rw [size_eq_natDegree_add_one hS0, size_eq_natDegree_add_one hP0, hT,
      natDegree_C_mul (inv_ne_zero hlc)]
  · rw [← Bridge.leadingCoeff_toPolynomial, hT, leadingCoeff_mul, leadingCoeff_C,
      Bridge.leadingCoeff_toPolynomial, inv_mul_cancel₀ hlc]

/-- A degree below that of `P` is below the size of its monic associate minus one. -/
theorem degree_lt_size_scale {P : DensePoly (K R (nc + n))} (hP : P ≠ 0) {c : (K R (nc + n))[X]}
    (h : c.degree < (Bridge.toPolynomial P).degree) :
    c.degree < ((DensePoly.scale P.leadingCoeff⁻¹ P).size - 1 : ℕ) := by
  have hP0 : Bridge.toPolynomial P ≠ 0 := toPolynomial_ne_zero.mpr hP
  rw [(scale_monic hP).2.1, size_eq_natDegree_add_one hP0, Nat.add_sub_cancel,
    ← degree_eq_natDegree hP0]
  exact h

theorem coeff_toZPoly (S : DensePoly (DensePoly (K R (nc + n)))) (m l : ℕ) :
    (toZPoly S m).coeff l = if l < m then coeffZ S l else 0 := by
  unfold toZPoly
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hl : l < m
  · rw [Array.getElem?_eq_getElem (by simpa using hl), ite_eq_left hl]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hl), ite_eq_right hl]
    rfl

/-- The value of a polynomial of degree below `m` as a sum over `range m`. -/
theorem eval_eq_sum_range_of_degree_lt {A : Type} [Field A] {p : A[X]} {m : ℕ}
    (h : p.degree < m) (x : A) : p.eval x = ∑ l ∈ Finset.range m, p.coeff l * x ^ l := by
  by_cases hp : p = 0
  · simp [hp]
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp).mpr h) x

variable (k : Type) [Field k] [Algebra (K R nc) k] (w : Fin n → K R (nc + n))
    (m : Monomial (K R (nc + n)))

/-- A log argument read at a residue: when every coefficient of `G` has degree below `m` in `z`,
`toZPoly G m` at `z = α` is `evθ α G`, a polynomial in `θ` over the model. -/
theorem eval_toZPoly {G : DensePoly (DensePoly (K R (nc + n)))} {m : ℕ}
    (hG : ∀ i, (Bridge.toPolynomial (G.coeff i)).degree < m) (α : Model k n) :
    (zVal k (n' := n + 1) (toZPoly G m)).eval (liftModel α) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (evθ k α G) := by
  set B : ℕ → (Model k n)[X] := fun l =>
    (Bridge.toPolynomial (DensePoly.ofCoeffs (G.toArray.map fun c => c.coeff l))).map
      (K.val k) with hB
  have hBc : ∀ l i, (B l).coeff i = K.val k ((G.coeff i).coeff l) := by
    intro l i
    rw [hB, coeff_map, Bridge.coeff_toPolynomial,
      coeff_ofCoeffs_map (fun c : DensePoly (K R (nc + n)) => c.coeff l)
          (DensePoly.coeff_zero l) G i]
  have hz : zVal k (n' := n + 1) (toZPoly G m) = (∑ l ∈ Finset.range m, monomial l (B l)).map
      (algebraMap (Model k n)[X] (Model k (n + 1))) := by
    ext l
    rw [zVal, coeff_map, Bridge.coeff_toPolynomial, coeff_toZPoly, coeff_map, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hl
    · rw [coeffZ, K.val_evalGen]
    · rw [map_zero, map_zero]
  rw [hz, eval_map, show liftModel α = algebraMap (Model k n)[X] (Model k (n + 1)) (C α) by
    rw [algebraMap_step, stepEmbed_C], eval₂_at_apply]
  congr 1
  ext i
  rw [eval_finsetSum, finsetSum_coeff, coeff_evθ, evZ,
    eval_eq_sum_range_of_degree_lt (by rw [degree_map]; exact hG i) α]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_monomial, ← C_pow, coeff_mul_C, hBc, coeff_map, Bridge.coeff_toPolynomial]

/-- When `val f` is a polynomial in `θ` over the model, the denominator of `split f` is `1`. -/
theorem split_snd_eq_one {x : K R (nc + (n + 1))} {q : (Model k n)[X]}
    (h : K.val k x = algebraMap (Model k n)[X] (Model k (n + 1)) q) : (K.split x).2 = 1 := by
  have hval := congrArg (K.val k (n := n + 1)) (K.join_split x)
  rw [K.join, map_div₀, K.val_evalGen, K.val_evalGen, h] at hval
  have hmon := (K.split_snd_monic x).map (K.val k)
  have hE0 : algebraMap (Model k n)[X] (Model k (n + 1))
      ((Bridge.toPolynomial (K.split x).2).map (K.val k)) ≠ 0 :=
    algebraMap_ne_zero hmon.ne_zero
  have heq : (Bridge.toPolynomial (K.split x).1).map (K.val k) =
      q * (Bridge.toPolynomial (K.split x).2).map (K.val k) := by
    apply IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
    rw [map_mul, ← hval, div_mul_cancel₀ _ hE0]
  have hunit : IsUnit ((Bridge.toPolynomial (K.split x).2).map (K.val k)) :=
    ((Polynomial.isCoprime_map (K.val k)).mpr (K.split_isCoprime x)).isUnit_of_dvd'
      ⟨q, by rw [heq, mul_comm]⟩ dvd_rfl
  have hdeg : (Bridge.toPolynomial (K.split x).2).natDegree = 0 := by
    have := natDegree_eq_zero_of_isUnit hunit
    rwa [natDegree_map] at this
  apply Bridge.toPolynomial_injective
  rw [(K.split_snd_monic x).natDegree_eq_zero.mp hdeg, Bridge.toPolynomial_one]

variable [IsAlgClosed k]

/-- `logDeriv` succeeds when `S` vanishes at no root of the monic `P` with constant
coefficients. -/
theorem logDeriv_isSome (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {P : DensePoly (K R (nc + n))} {S : DensePoly (K R (nc + (n + 1)))} (hm : P.leadingCoeff = 1)
    (hc : ∀ j, K.der w (P.coeff j) = 0) (hsize : 1 < P.size)
    (hS : ∀ α ∈ zRoots k P, (zVal k S).eval (liftModel α) ≠ 0) :
    ∃ Li, logDeriv w m P S = some Li := by
  obtain ⟨hsplit, hmon, -⟩ := roots_of_const k w hk hm hc
  have hcopM : IsCoprime (zVal k S) (zVal k (liftZ P)) := by
    rw [zVal_liftZ, (hsplit.map liftModel).eq_prod_roots_of_monic (hmon.map _),
      hsplit.roots_map_of_injective liftModel.injective]
    have key : ∀ s : Multiset (Model k n), (∀ α ∈ s, (zVal k S).eval (liftModel α) ≠ 0) →
        IsCoprime (zVal k S) ((s.map liftModel).map fun a => X - C a).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp [isCoprime_one_right]
      | cons α s ih =>
        intro h
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
        refine IsCoprime.mul_right ?_ (ih fun β hβ => h β (Multiset.mem_cons_of_mem hβ))
        refine ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
        rw [dvd_iff_isRoot]
        exact h α (Multiset.mem_cons_self α s)
    exact key _ hS
  have hcop : IsCoprime (Bridge.toPolynomial S) (Bridge.toPolynomial (liftZ P)) :=
    (Polynomial.isCoprime_map (K.val k)).mp hcopM
  have hP0 : Bridge.toPolynomial P ≠ 0 := fun h0 => by
    rw [(Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm) : P = 0)] at hsize
    simp at hsize
  have hPz0 : Bridge.toPolynomial (liftZ P) ≠ 0 := by
    rw [toPolynomial_liftZ]
    exact Polynomial.map_ne_zero hP0
  have hPz : 1 < (liftZ P).size := by
    rw [size_eq_natDegree_add_one hPz0, toPolynomial_liftZ, natDegree_map]
    have := size_eq_natDegree_add_one hP0
    omega
  obtain ⟨hsz, hinv⟩ := xgcd_inv hcop hPz
  unfold logDeriv
  simp only [hsz, hinv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `logTerms` succeeds on pairs `(P, G)` with `P` not constant, its monic associate with constant
coefficients, the coefficients of `G` of degree below that of `P`, and `G` nonzero at every root
of `P`. The log arguments are the `G` read as polynomials in `z` over `F(θ)`. -/
theorem logTerms_eq_some (hk : ConstantsAre k (modelDer fun i => K.val k (w i))) :
    ∀ ps : List (DensePoly (K R (nc + n)) × DensePoly (DensePoly (K R (nc + n)))),
      (∀ x ∈ ps, 1 < x.1.size ∧
        (∀ j, K.der w ((DensePoly.scale x.1.leadingCoeff⁻¹ x.1).coeff j) = 0) ∧
        (∀ i, (Bridge.toPolynomial (x.2.coeff i)).degree < (Bridge.toPolynomial x.1).degree) ∧
        ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0) →
      ∃ L, logTerms w m ps = some (ps.map fun x =>
        (DensePoly.scale x.1.leadingCoeff⁻¹ x.1,
          toZPoly x.2 ((DensePoly.scale x.1.leadingCoeff⁻¹ x.1).size - 1)), L) := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨0, rfl⟩
  | cons x ps ih =>
    intro h
    obtain ⟨L₀, hL₀⟩ := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨hsize, hc, hdeg, hne⟩ := h x List.mem_cons_self
    obtain ⟨P, G⟩ := x
    dsimp only at hsize hc hdeg hne ⊢
    have hP0 : P ≠ 0 := fun h0 => by
      rw [h0] at hsize
      simp at hsize
    obtain ⟨hT, hsz, hlc⟩ := scale_monic hP0
    have hroots : ∀ α ∈ zRoots k (DensePoly.scale P.leadingCoeff⁻¹ P),
        (zVal k (n' := n + 1) (toZPoly G ((DensePoly.scale P.leadingCoeff⁻¹ P).size - 1))).eval
          (liftModel α) ≠ 0 := by
      intro α hα
      rw [eval_toZPoly k (fun i => degree_lt_size_scale hP0 (hdeg i)) α]
      have hαP : evZ k α P = 0 := by
        have h1 : evZ k α (DensePoly.scale P.leadingCoeff⁻¹ P) = 0 := isRoot_of_mem_roots hα
        rw [evZ_scale] at h1
        refine (mul_eq_zero.mp h1).resolve_left ((_root_.map_ne_zero _).mpr (inv_ne_zero ?_))
        rw [← Bridge.leadingCoeff_toPolynomial]
        exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr hP0)
      exact (map_ne_zero_iff _ (IsFractionRing.injective (Model k n)[X] (Model k (n + 1)))).mpr
        (hne α hαP)
    obtain ⟨Li, hLi⟩ := logDeriv_isSome k w m hk hlc hc (by omega) hroots
    rw [hsz] at hLi
    refine ⟨L₀ + Li, ?_⟩
    have hall : (DensePoly.scale P.leadingCoeff⁻¹ P).toArray.all (fun c => K.der w c == 0) =
        true := all_of_coeff fun j => by rw [hc j]; exact beq_self_eq_true 0
    simp only [logTerms, hL₀, hsz, hlc, hall, hLi, List.map_cons, bne_self_eq_false,
      Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, not_le.mpr hsize]

end Steps

section Complete

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (w : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
theorem evθ_constZ (α : Model k n) (d : DensePoly (K R (nc + n))) :
    evθ k α (constZ d) = (Bridge.toPolynomial d).map (K.val k) := by
  ext i
  rw [coeff_evθ, coeff_constZ, evZ_C, coeff_map, Bridge.coeff_toPolynomial]

omit [CharZero R] in
theorem evθ_subZMul (α : Model k n) (A B : DensePoly (K R (nc + n))) :
    evθ k α (subZMul A B) =
      (Bridge.toPolynomial A).map (K.val k) - C α * (Bridge.toPolynomial B).map (K.val k) := by
  ext i
  rw [coeff_evθ, coeff_subZMul, evZ_sub, evZ_C, evZ_monomial_one, coeff_sub, coeff_C_mul,
    coeff_map, coeff_map, Bridge.coeff_toPolynomial, Bridge.coeff_toPolynomial, mul_comm]

omit [CharZero R] in
theorem zRoots_scale {P : DensePoly (K R (nc + n))} (hP : P ≠ 0) :
    zRoots k (DensePoly.scale P.leadingCoeff⁻¹ P) = zRoots k P := by
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [← Bridge.leadingCoeff_toPolynomial]
    exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr hP)
  rw [zRoots, zRoots, (scale_monic hP).1, Polynomial.map_mul, Polynomial.map_C,
    roots_C_mul _ ((_root_.map_ne_zero _).mpr (inv_ne_zero hlc))]

variable [IsAlgClosed k]

omit [CharZero R] in
/-- A monic divisor of a monic polynomial with constant coefficients has constant coefficients:
both split over `k`. -/
theorem der_coeff_of_dvd (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {f P : DensePoly (K R (nc + n))} (hf : f.leadingCoeff = 1) (hc : ∀ j, K.der w (f.coeff j) = 0)
    (hP : P.leadingCoeff = 1) (hdvd : Bridge.toPolynomial P ∣ Bridge.toPolynomial f) (j : ℕ) :
    K.der w (P.coeff j) = 0 := by
  obtain ⟨hsplit, hmon, hroots⟩ := roots_of_const k w hk hf hc
  have hPm : ((Bridge.toPolynomial P).map (K.val k)).Monic :=
    Monic.map _ (by rw [Monic, Bridge.leadingCoeff_toPolynomial, hP])
  have hdvdF := Polynomial.map_dvd (K.val k) hdvd
  have hlift := (hsplit.of_dvd hmon.ne_zero hdvdF).mem_lift_of_roots_mem_range hPm
    (algebraMap k (Model k n)) fun α hα => by
      obtain ⟨c, hc⟩ := hroots α (Multiset.subset_of_le (roots.le_of_dvd hmon.ne_zero hdvdF) hα)
      exact RingHom.mem_range.mpr ⟨c, hc⟩
  obtain ⟨c, hc'⟩ := (lifts_iff_coeff_lifts _).mp hlift j
  apply K.val_injective k
  rw [K.val_der, map_zero, ← Bridge.coeff_toPolynomial, ← coeff_map, ← hc', modelDer_const]

/-- In an admissible tower `logPartExact` never fails: for `d` squarefree and coprime to `D d`, it
answers `found` or `nonconstant`. -/
theorem logPartExact_ne_failed (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {a d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    (hsep : IsCoprime (Bridge.toPolynomial d) (Bridge.toPolynomial d).derivative)
    (hcopD : IsCoprime (Bridge.toPolynomial d) (Bridge.toPolynomial (polyD w m d))) :
    logPartExact w m a d ≠ .failed := by
  have hk0 : ConstantsAre k (modelDer fun i => K.val k (w i)) :=
    constantsAre_of_admissible w m k hk
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  obtain ⟨hr0, hb0, hmon⟩ := map_monic_resultant k w m (a := a) hd hcopD
  unfold logPartExact
  dsimp only
  rw [resZ_eq]
  by_cases ha : (a == 0) = true
  · rw [ite_eq_left ha]
    exact fun h => by cases h
  rw [ite_eq_right ha]
  generalize DensePoly.resultant (constZ d) (subZMul a (polyD w m d)) = r at hr0 hmon ⊢
  have hrne : r ≠ 0 := toPolynomial_ne_zero.mp hr0
  have hrz : ¬ (r == 0) = true := fun h0 => hrne (by simpa using h0)
  rw [ite_eq_right hrz]
  by_cases hchk : (!((DensePoly.scale r.leadingCoeff⁻¹ r).toArray.all fun c =>
      K.der w c == 0)) = true
  · rw [ite_eq_left hchk]
    exact fun h => by cases h
  rw [ite_eq_right hchk]
  have hall : ∀ j, K.der w ((DensePoly.scale r.leadingCoeff⁻¹ r).coeff j) = 0 := by
    intro j
    have := coeff_of_all (P := DensePoly.scale r.leadingCoeff⁻¹ r) (by simpa using hchk)
      (by simp [K.der_zero]) j
    simpa using this
  obtain ⟨-, -, hrlc⟩ := scale_monic hrne
  generalize DensePoly.scale r.leadingCoeff⁻¹ r = rm at hall hmon hrlc ⊢
  unfold logPartWith
  dsimp only
  have hrm0 : Bridge.toPolynomial rm ≠ 0 := by
    intro h0
    have := congrArg Polynomial.leadingCoeff h0
    rw [Bridge.leadingCoeff_toPolynomial, hrlc, leadingCoeff_zero] at this
    exact one_ne_zero this
  obtain ⟨hsplit, -, -⟩ := roots_of_const k w hk0 hrlc hall
  -- the squarefree part `Q` of `rm`
  obtain ⟨-, hQrm, hQ0, hQm⟩ := sqfPart_spec hrm0
  have hQpow : Bridge.toPolynomial rm ∣ Bridge.toPolynomial
      (rm / gcdMonic rm rm.derivative) ^ (Bridge.toPolynomial rm).natDegree := by
    refine (dvd_iff_mult_le hrm0 (pow_ne_zero _ hQ0)).mpr fun t => ?_
    rw [mult_pow hQ0, hQm t]
    have := mult_le_natDegree (p := Bridge.toPolynomial rm) t
    split_ifs with h1 <;> omega
  have hQsep : (Bridge.toPolynomial (rm / gcdMonic rm rm.derivative)).Separable := by
    refine PerfectField.separable_iff_squarefree.mpr ((squarefree_iff_mult hQ0).mpr fun t => ?_)
    rw [hQm t]
    split_ifs <;> omega
  have hQrmdvd : Bridge.toPolynomial (rm / gcdMonic rm rm.derivative) ∣
      Bridge.toPolynomial rm := Dvd.intro_left _ hQrm.symm
  generalize rm / gcdMonic rm rm.derivative = Q at hQ0 hQpow hQsep hQrmdvd ⊢
  -- Euclid's algorithm over `F[z]/(Q)`
  have hdF0 : (Bridge.toPolynomial d).map (K.val k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd)
  obtain ⟨hassoc, hout⟩ := gcdMod_spec (k := k) (Q.size + (subZMul a (polyD w m d)).size + 1) Q
    (constZ d) (subZMul a (polyD w m d)) hQ0 (by omega) fun α _ => by
      rw [evθ_constZ]
      exact hdF0
  generalize gcdMod (Q.size + (subZMul a (polyD w m d)).size + 1) Q (constZ d)
    (subZMul a (polyD w m d)) = ps at hassoc hout ⊢
  have hps0 : ∀ x ∈ ps, x.1 ≠ 0 := fun x hx h0 => by
    have := (hout x hx).1
    rw [h0] at this
    simp at this
  -- the checks of `logTerms` pass
  obtain ⟨L, hL⟩ := logTerms_eq_some k w m hk0 ps fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hout x hx
    obtain ⟨hT, -, hlc⟩ := scale_monic (hps0 x hx)
    have hlc0 : x.1.leadingCoeff ≠ 0 := by
      rw [← Bridge.leadingCoeff_toPolynomial]
      exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr (hps0 x hx))
    refine ⟨h1, der_coeff_of_dvd k w hk0 hrlc hall hlc ?_, h3, fun α hα => (h4 α hα).1⟩
    rw [hT]
    exact (isUnit_C.mpr (inv_ne_zero hlc0).isUnit).mul_left_dvd.mpr (h2.trans hQrmdvd)
  have hLval := (logTerms_spec k w m hk0 _ _ _ hL).1
  rw [List.map_map] at hLval
  rw [hL]
  dsimp only
  -- the residue sum in the model
  set D := modelDer fun i => K.val k (w i) with hDdef
  set t := (Bridge.toPolynomial m.deriv).map (K.val k) with htdef
  set dF := (Bridge.toPolynomial d).map (K.val k) with hdFdef
  set aF := (Bridge.toPolynomial a).map (K.val k) with haFdef
  have hδ : polyDelta D t dF = (Bridge.toPolynomial (polyD w m d)).map (K.val k) :=
    (map_val_polyD w m k d).symm
  set Mp : Multiset (Model k n × (Model k n)[X]) :=
    (ps : Multiset (DensePoly (K R (nc + n)) × DensePoly (DensePoly (K R (nc + n))))).bind fun x =>
      (zRoots k x.1).map fun α => (α, evθ k α x.2) with hMp
  have hmemMp : ∀ y ∈ Mp, ∃ x ∈ ps, y.1 ∈ zRoots k x.1 ∧ y.2 = evθ k y.1 x.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Multiset.mem_bind.mp hy
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨x, Multiset.mem_coe.mp hx, hα, rfl⟩
  have hfst : Mp.map Prod.fst =
      ((ps.map fun x => Bridge.toPolynomial x.1).prod.map (K.val k)).roots := by
    rw [hMp, Multiset.map_bind, Polynomial.map_list_prod, List.map_map, roots_list_prod,
      ← Multiset.map_coe, Multiset.bind_map]
    · simp only [Multiset.map_map, Function.comp_def, Multiset.map_id']
      rfl
    · intro h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr (hps0 x hx)) hx0
  have hnd : (Mp.map Prod.fst).Nodup := by
    rw [hfst]
    exact nodup_roots (hQsep.of_dvd hassoc.symm.dvd).map
  have hdivs : ∀ x ∈ ps, ∀ α ∈ zRoots k x.1, evθ k α x.2 ∣ dF ∧
      evθ k α x.2 ∣ aF - C α * polyDelta D t dF := by
    intro x hx α hα
    have h := ((hout x hx).2.2.2 α (isRoot_of_mem_roots hα)).2 (evθ k α x.2)
    rw [evθ_constZ, evθ_subZMul, ← hδ] at h
    exact h.mp dvd_rfl
  have hmapι : ∀ p : DensePoly (K R (nc + n)), (Bridge.toPolynomial p).map (closureVal k) =
      ((Bridge.toPolynomial p).map (K.val k)).map
        (algebraMap (Model k n) (AlgebraicClosure (Model k n))) := fun p => by
    rw [Polynomial.map_map]
    rfl
  -- every root of `d` is a root of the gcd at its residue
  have hcover : ∀ β : AlgebraicClosure (Model k n), aeval β dF = 0 →
      ∃ y ∈ Mp, aeval β y.2 = 0 := by
    intro β hβ
    have hβr : β ∈ ((Bridge.toPolynomial d).map (closureVal k)).roots := by
      rw [mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd)), IsRoot.def, hmapι,
        eval_map_algebraMap]
      exact hβ
    have hρ : ((Bridge.toPolynomial a).map (closureVal k)).eval β /
        ((Bridge.toPolynomial (polyD w m d)).map (closureVal k)).eval β ∈
        ((Bridge.toPolynomial rm).map (closureVal k)).roots := by
      have h := roots_multiset_prod_X_sub_C
        (((Bridge.toPolynomial d).map (closureVal k)).roots.map fun β =>
          ((Bridge.toPolynomial a).map (closureVal k)).eval β /
            ((Bridge.toPolynomial (polyD w m d)).map (closureVal k)).eval β)
      rw [Multiset.map_map, Function.comp_def] at h
      rw [hmon, h]
      exact Multiset.mem_map_of_mem _ hβr
    rw [hmapι, hsplit.roots_map_of_injective
      (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective] at hρ
    obtain ⟨c, hc, hcρ⟩ := Multiset.mem_map.mp hρ
    have hcQ : evZ k c Q = 0 := by
      have h1 : ((Bridge.toPolynomial rm).map (K.val k)).eval c = 0 := isRoot_of_mem_roots hc
      obtain ⟨e, he⟩ := hQpow
      have h2 := congrArg (fun p => (p.map (K.val k)).eval c) he
      simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, h1, zero_mul] at h2
      exact (pow_eq_zero_iff'.mp h2).1
    obtain ⟨x, hx, hcx⟩ : ∃ x ∈ ps, evZ k c x.1 = 0 := by
      obtain ⟨e, he⟩ := hassoc.dvd
      have h2 := congrArg (fun p => (p.map (K.val k)).eval c) he
      simp only [Polynomial.map_mul, eval_mul] at h2
      rw [show ((Bridge.toPolynomial Q).map (K.val k)).eval c = 0 from hcQ, zero_mul,
        Polynomial.map_list_prod, eval_list_prod, List.prod_eq_zero_iff, List.map_map,
        List.map_map, List.mem_map] at h2
      obtain ⟨x, hx, hx0⟩ := h2
      exact ⟨x, hx, hx0⟩
    have hcroot : c ∈ zRoots k x.1 := by
      rw [zRoots, mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr (hps0 x hx)))]
      exact hcx
    refine ⟨(c, evθ k c x.2), Multiset.mem_bind.mpr
      ⟨x, Multiset.mem_coe.mpr hx, Multiset.mem_map_of_mem _ hcroot⟩, ?_⟩
    have hβi : IsIntegral (Model k n) β := Algebra.IsIntegral.isIntegral β
    have hmind : minpoly (Model k n) β ∣ evθ k c x.2 := by
      refine (((hout x hx).2.2.2 c hcx).2 _).mpr ⟨?_, ?_⟩
      · rw [evθ_constZ]
        exact minpoly.dvd _ _ hβ
      · rw [evθ_subZMul]
        refine minpoly.dvd _ _ ?_
        rw [map_sub, map_mul, aeval_C, ← eval_map_algebraMap, ← eval_map_algebraMap, ← hmapι,
          ← hmapι, hcρ, div_mul_cancel₀ _ (hb0 β hβr), sub_self]
    obtain ⟨e, he⟩ := hmind
    change aeval β (evθ k c x.2) = 0
    rw [he, map_mul, minpoly.aeval, zero_mul]
  -- the simple part minus the residue sum is a polynomial
  have hsq : Squarefree dF :=
    ((show (Bridge.toPolynomial d).Separable from hsep).map).squarefree
  have hcop : IsCoprime dF (polyDelta D t dF) := by
    rw [hδ, hdFdef, Polynomial.isCoprime_map]
    exact hcopD
  obtain ⟨q, hq⟩ := exists_poly_of_residues (L := Model k (n + 1)) hsq hcop ⟨Mp, hnd.of_map _⟩
    (fun x hx y hy hxy => Multiset.inj_on_of_nodup_map hnd x hx y hy hxy)
    (fun y hy => by
      obtain ⟨x, hx, hα, hy2⟩ := hmemMp y hy
      rw [hy2]
      exact hdivs x hx y.1 hα)
    hcover
  have hvalL : K.val k (n := n + 1) L = ∑ y ∈ (⟨Mp, hnd.of_map _⟩ : Finset _),
      algebraMap (Model k n)[X] (Model k (n + 1)) (C y.1) *
        (stepDer D (algebraMap (Model k n)[X] (Model k (n + 1)) t)
          (algebraMap (Model k n)[X] (Model k (n + 1)) y.2) /
            algebraMap (Model k n)[X] (Model k (n + 1)) y.2) := by
    rw [hLval, Finset.sum_mk, hMp, Multiset.map_bind, Multiset.sum_bind, Multiset.map_coe,
      Multiset.sum_coe]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, logSum, Multiset.map_map]
    rw [zRoots_scale k (hps0 x hx)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun α _ => ?_)
    rw [eval_toZPoly k (fun i => degree_lt_size_scale (hps0 x hx) ((hout x hx).2.2.1 i)) α,
      modelDer_tower, show liftModel α = algebraMap (Model k n)[X] (Model k (n + 1)) (C α) by
        rw [algebraMap_step, stepEmbed_C], mul_div_assoc]
  have hval : K.val k (n := n + 1) (K.join a d - L) = algebraMap (Model k n)[X] (Model k (n + 1))
      q := by
    rw [map_sub, K.join, map_div₀, K.val_evalGen, K.val_evalGen, hvalL]
    exact hq
  rw [split_snd_eq_one k hval]
  simp

/-- In an admissible tower `logPart` never fails, since its answer `failed` is that of
`logPartExact`. -/
theorem logPart_ne_failed (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) {nc' : ℕ}
    {a d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    (hsep : IsCoprime (Bridge.toPolynomial d) (Bridge.toPolynomial d).derivative)
    (hcopD : IsCoprime (Bridge.toPolynomial d) (Bridge.toPolynomial (polyD w m d))) :
    logPart (nc := nc') w m a d ≠ .failed := by
  rcases logPart_eq w m nc' a d with h | ⟨r, lp, -, h⟩ <;> rw [h]
  · exact logPartExact_ne_failed k w m hk hd hsep hcopD
  · exact fun h0 => by cases h0

/-- The logarithmic part is complete: in an admissible tower, when the integrand has a Liouville
form, `logPart` finds the logarithmic part of the simple part of Hermite reduction. -/
theorem logPart_found (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {nc' : ℕ} {f : K R (nc + (n + 1))} {hr : HermiteResult R (nc + n)}
    (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    ∃ lp, logPart (nc := nc') w m hr.num hr.den = .found lp := by
  obtain ⟨-, hden0, hsep, hcopD, -⟩ := hermiteReduce_spec w m hh
  have h1 := logPart_ne_nonconstant k w m hk (nc' := nc') hh hf
  have h2 := logPart_ne_failed k w m hk (nc' := nc') (a := hr.num) hden0 hsep hcopD
  generalize logPart (nc := nc') w m hr.num hr.den = o at h1 h2 ⊢
  cases o with
  | nonconstant => exact absurd rfl h1
  | found lp => exact ⟨lp, rfl⟩
  | failed => exact absurd rfl h2

end Complete

end SympyProofs.Calculus.RischExpLog
