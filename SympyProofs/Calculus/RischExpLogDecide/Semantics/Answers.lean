module

public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Values
public import SympyProofs.Calculus.RischExpLog.Tower.Proof
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The values of answers along a path, and their derivatives.

* **The value of an answer** (`answerValue`). At a point `v`, an answer
  `u + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` has the value of `u` plus, for each log term, the sum over
  the roots `α ∈ ℂ` of `Rⱼ` at `v`, with multiplicity, of `α log Sⱼ(α)`, with the principal
  logarithm and the coefficients of `Rⱼ` and `Sⱼ` at their values at `v` (`zValue`).
* **The check at a point** (`logDerivAt_hasValue`). The elements with a value at `v` form a
  subring on which the value is a ring hom, and one with a nonzero value is a unit there. When
  `Sⱼ` vanishes at no root of the monic `Rⱼ` at `v`, their resultant has a nonzero value, so they
  are coprime among the elements with a value, and the inverse of `Sⱼ` modulo `Rⱼ` that the check
  computes agrees there with one in that subring. The value of the check is then the sum over the
  roots of `α Sⱼ′(α) / Sⱼ(α)`.
* **The derivative** (`answerValue_hasDerivAt`). On an open preconnected set where the derivation
  is the derivative of values and the answer is regular (`AnswerRegularAt`), the coefficients of
  each `Rⱼ` have derivative zero, so its roots are the same at every point. Each logarithm is then
  differentiated at a fixed root, and the value of an answer whose check gives `f` has the value
  of `f` as its derivative. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial toPolynomial
  toPolynomial_derivative toPolynomial_mod toPolynomial_monomial toPolynomial_mul toPolynomial_one)

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section ValueRing

open Polynomial

variable {m : ℕ} (v : Fin m → ℂ) (hv : AlphaAt pα v)

/-- The elements of `K m` with a value at `v`, a point that sends `α` to a root: a local subring,
on which the value is a ring hom. -/
def valueSubring : Subring (K m) where
  carrier := {x | ∃ z, HasValue v x z}
  mul_mem' := fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z * w, hz.mul hw⟩
  one_mem' := ⟨1, hasValue_one hv⟩
  add_mem' := fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, hz.add hw⟩
  zero_mem' := ⟨0, hasValue_zero hv⟩
  neg_mem' := fun ⟨z, hz⟩ => ⟨-z, hz.neg⟩

/-- The value at `v`, a ring hom on the elements with a value. -/
noncomputable def valueHom : valueSubring v hv →+* ℂ where
  toFun x := valueAt v x
  map_one' := (hasValue_one hv).valueAt_eq
  map_mul' x y := by
    obtain ⟨z, hz⟩ := x.2
    obtain ⟨w, hw⟩ := y.2
    rw [Subring.coe_mul, (hz.mul hw).valueAt_eq, hz.valueAt_eq, hw.valueAt_eq]
  map_zero' := valueAt_zero v
  map_add' x y := by
    obtain ⟨z, hz⟩ := x.2
    obtain ⟨w, hw⟩ := y.2
    rw [Subring.coe_add, (hz.add hw).valueAt_eq, hz.valueAt_eq, hw.valueAt_eq]

theorem valueHom_apply (x : valueSubring v hv) : valueHom v hv x = valueAt v x := rfl

/-- An element with a nonzero value is a unit among the elements with a value. -/
theorem isUnit_of_valueHom_ne_zero {x : valueSubring v hv} (h : valueHom v hv x ≠ 0) :
    IsUnit x := by
  obtain ⟨z, hz⟩ := x.2
  rw [valueHom_apply, hz.valueAt_eq] at h
  have hx : (x : K m) ≠ 0 := fun h0 => h (by
    rw [h0] at hz
    exact ((hasValue_zero hv).unique hz).symm)
  refine IsUnit.of_mul_eq_one (⟨(x : K m)⁻¹, ⟨z⁻¹, hz.inv h⟩⟩ : valueSubring v hv)
    (Subtype.ext ?_)
  rw [Subring.coe_mul, Subring.coe_one]
  exact mul_inv_cancel₀ hx

/-- The polynomial over `ℂ` of the values at `v` of the coefficients of `Q`. -/
noncomputable def zValue (Q : (K m)[X]) : ℂ[X] :=
  ∑ j ∈ Q.support, monomial j (valueAt v (Q.coeff j))

theorem coeff_zValue (Q : (K m)[X]) (j : ℕ) : (zValue v Q).coeff j = valueAt v (Q.coeff j) := by
  rw [zValue, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valueAt_zero]

theorem zValue_map (Q : (valueSubring v hv)[X]) :
    zValue v (Q.map (valueSubring v hv).subtype) = Q.map (valueHom v hv) := by
  ext j
  rw [coeff_zValue, coeff_map, coeff_map]
  rfl

theorem exists_lift {Q : (K m)[X]} (h : ∀ j, ∃ z, HasValue v (Q.coeff j) z) :
    ∃ Q' : (valueSubring v hv)[X], Q'.map (valueSubring v hv).subtype = Q :=
  (mem_lifts Q).mp ((lifts_iff_coeff_lifts Q).mpr fun j => ⟨⟨Q.coeff j, h j⟩, rfl⟩)

/-- **Inverses modulo a monic polynomial.** Among the elements with a value at `v`, a monic `P`
and `S` are coprime when `S` vanishes at no root of `P` at `v`: their resultant has a nonzero
value, so it is a unit. -/
theorem isCoprime_of_roots {P S : (valueSubring v hv)[X]} (hP : P.Monic)
    (hne : ∀ α ∈ (P.map (valueHom v hv)).roots, (S.map (valueHom v hv)).eval α ≠ 0) :
    IsCoprime P S := by
  have hPm : (P.map (valueHom v hv)).Monic := hP.map _
  have hcop : IsCoprime (P.map (valueHom v hv)) (S.map (valueHom v hv)) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    simp only [coe_aeval_eq_eval]
    by_cases ha : (P.map (valueHom v hv)).eval a = 0
    · exact Or.inr (hne a ((mem_roots hPm.ne_zero).mpr ha))
    · exact Or.inl ha
  have hres := (isUnit_resultant_iff_isCoprime hPm).mpr hcop
  rw [← isUnit_resultant_iff_isCoprime hP]
  apply isUnit_of_valueHom_ne_zero
  rw [← resultant_map_map]
  have hdeg : (P.map (valueHom v hv)).natDegree = P.natDegree := hP.natDegree_map _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := valueHom v hv) (p := S))
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hdeg, hPm.coeff_natDegree, one_pow,
    one_mul]
  exact hres.ne_zero

theorem lift_monic {P' : (K m)[X]} {PR : (valueSubring v hv)[X]}
    (h : PR.map (valueSubring v hv).subtype = P') (hm : P'.Monic) : PR.Monic := by
  have hl := leadingCoeff_map_of_injective (valueSubring v hv).subtype_injective PR
  rw [h, hm.leadingCoeff] at hl
  exact Subtype.ext hl.symm

end ValueRing

section LogDeriv

open Polynomial

/-- **The check of a log term at a point.** Where the coefficients of `P` and `S`, and the
derivatives of those of `S`, have values, and `S` vanishes at no root of `P`, `logDerivAt` has
the value `Σ_{P(α) = 0} α S′(α) / S(α)`, over the roots in `ℂ` with multiplicity. -/
theorem logDerivAt_hasValue {nc n' : ℕ} (w : Fin n' → K (nc + n')) (v : Fin (nc + n') → ℂ)
    {P S : Hex.DensePoly (K (nc + n'))} {x : K (nc + n')} (h : logDerivAt (K.der w) P S = some x)
    (hP : ∀ j, ∃ z, HasValue v (P.coeff j) z) (hS : ∀ j, ∃ z, HasValue v (S.coeff j) z)
    (hDS : ∀ j, ∃ z, HasValue v (K.der w (S.coeff j)) z)
    (hne : ∀ α ∈ (zValue v (toPolynomial P)).roots,
      (zValue v (toPolynomial S)).eval α ≠ 0) :
    HasValue v x (((zValue v (toPolynomial P)).roots.map fun α =>
      α * (zValue v (toPolynomial
        (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))))).eval α /
        (zValue v (toPolynomial S)).eval α).sum) := by
  obtain ⟨hsize, hlc, -, Sinv, hinv, rfl⟩ := logDerivAt_eq_some w h
  have hv : AlphaAt pα v := (hP 0).choose_spec.alphaAt
  set ι := (valueSubring v hv).subtype
  set φ := valueHom v hv
  set P' := toPolynomial P with hP'
  set S' := toPolynomial S with hS'
  set DS' := toPolynomial (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))) with hDS'
  set Sinv' := toPolynomial Sinv
  have hPm : P'.Monic := by rw [Monic, hP', leadingCoeff_toPolynomial, hlc]
  obtain ⟨PR, hPR⟩ := exists_lift v hv (Q := P') fun j => by
    rw [hP', coeff_toPolynomial]; exact hP j
  obtain ⟨SR, hSR⟩ := exists_lift v hv (Q := S') fun j => by
    rw [hS', coeff_toPolynomial]; exact hS j
  obtain ⟨DR, hDR⟩ := exists_lift v hv (Q := DS') fun j => by
    rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), coeff_toPolynomial]
    exact hDS j
  have hPRm : PR.Monic := lift_monic v hv hPR hPm
  have hzP : zValue v P' = PR.map φ := by rw [← hPR, zValue_map]
  have hzS : zValue v S' = SR.map φ := by rw [← hSR, zValue_map]
  have hzD : zValue v DS' = DR.map φ := by rw [← hDR, zValue_map]
  rw [hzP, hzS] at hne
  obtain ⟨a, b, hab⟩ := isCoprime_of_roots v hv hPRm hne
  -- in `K[X]`, `Sinv ≡ b` modulo `P`, as both are inverses of `S`
  have hmodK : (S' * Sinv') %ₘ P' = 1 := by
    have h1 := congrArg toPolynomial hinv
    rw [toPolynomial_mod, toPolynomial_mul, toPolynomial_one, mod_def,
      hPm.leadingCoeff, inv_one, C_1, mul_one] at h1
    exact h1
  have hcopK : IsCoprime P' S' := by
    have := (isCoprime_of_roots v hv hPRm hne).map (mapRingHom ι)
    rwa [coe_mapRingHom, hPR, hSR] at this
  have hdvd : P' ∣ Sinv' - b.map ι := by
    have h1 := modByMonic_add_div (S' * Sinv') P'
    rw [hmodK] at h1
    have h2 := congrArg (Polynomial.map ι) hab
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, hPR,
      hSR] at h2
    refine hcopK.dvd_of_dvd_mul_left ⟨(S' * Sinv') /ₘ P' + a.map ι, ?_⟩
    linear_combination -h1 - h2
  -- the computation of the check, with `b` for `Sinv`, among the elements with a value
  have hdvd' : P' ∣ X * DS' * Sinv' * derivative P' - X * DS' * b.map ι * derivative P' := by
    obtain ⟨r, hr⟩ := hdvd
    exact ⟨X * DS' * derivative P' * r, by linear_combination (X * DS' * derivative P') * hr⟩
  have hx : toPolynomial ((Hex.DensePoly.monomial 1 1 *
      Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w)) * Sinv * P.derivative) % P) =
      ((X * DR * b * derivative PR) %ₘ PR).map ι := by
    rw [toPolynomial_mod, toPolynomial_mul, toPolynomial_mul,
      toPolynomial_mul, toPolynomial_monomial, toPolynomial_derivative,
      monomial_one_one_eq_X, ← hP', ← hDS', mod_def, hPm.leadingCoeff, inv_one, C_1, mul_one,
      modByMonic_eq_of_dvd_sub hPm hdvd', map_modByMonic ι hPRm, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, hDR, ← derivative_map, hPR]
  rw [← coeff_toPolynomial, hx, coeff_map]
  obtain ⟨z, hz⟩ := (((X * DR * b * derivative PR) %ₘ PR).coeff (P.size - 2)).2
  refine hz.congr ?_
  rw [← hz.valueAt_eq]
  change φ (((X * DR * b * derivative PR) %ₘ PR).coeff (P.size - 2)) = _
  rw [← coeff_map, map_modByMonic φ hPRm, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_X, ← derivative_map, hzP, hzS, hzD]
  have hdeg : (PR.map φ).natDegree - 1 = P.size - 2 := by
    rw [hPRm.natDegree_map, ← hPRm.natDegree_map ι, hPR, hP',
      natDegree_toPolynomial_eq (by omega)]
    omega
  have hsr := sum_roots_eval_eq_coeff (IsAlgClosed.splits (PR.map φ)) (hPRm.map φ)
    (X * DR.map φ * b.map φ)
  rw [hdeg] at hsr
  rw [← hsr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun α hα => ?_)
  have hroot : (PR.map φ).eval α = 0 := (mem_roots (hPRm.map φ).ne_zero).mp hα
  have hb : (b.map φ).eval α * (SR.map φ).eval α = 1 := by
    have h3 := congrArg (fun q => (q.map φ).eval α) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, hroot, mul_zero, zero_add] at h3
    exact h3
  have hSne : (SR.map φ).eval α ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hb
    exact zero_ne_one hb
  simp only [eval_mul, eval_X]
  rw [eq_div_iff hSne]
  linear_combination (α * (DR.map φ).eval α) * hb

end LogDeriv

section Answers

open Polynomial

variable {m : ℕ}

/-- The value at `v` of a log term `Σ_{R(α) = 0} α log S(α)`, over the roots of `R` at `v` in
`ℂ`, with multiplicity. -/
noncomputable def logTermValue (v : Fin m → ℂ)
    (p : Hex.DensePoly (K m) × Hex.DensePoly (K m)) : ℂ :=
  ((zValue v (toPolynomial p.1)).roots.map fun α =>
    α * Complex.log ((zValue v (toPolynomial p.2)).eval α)).sum

/-- The value at `v` of an answer `u + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)`. -/
noncomputable def answerValue (v : Fin m → ℂ) (e : Elementary m) : ℂ :=
  valueAt v e.rational + (e.logs.map (logTermValue v)).sum

/-- An answer is regular at `t` on a path `P`: its rational part and the coefficients of its log
terms have values at `P t`, and each logarithm `log S(α)`, at each root `α` of `R` there, is
regular at `t`. -/
structure AnswerRegularAt (P : ℝ → Fin m → ℂ) (e : Elementary m) (t : ℝ) : Prop where
  rational : ∃ z, HasValue (P t) e.rational z
  coeffs : ∀ p ∈ e.logs, ∀ j, (∃ z, HasValue (P t) (p.1.coeff j) z) ∧
    ∃ z, HasValue (P t) (p.2.coeff j) z
  log : ∀ p ∈ e.logs, ∀ α ∈ (zValue (P t) (toPolynomial p.1)).roots,
    LogRegularAt (fun s => (zValue (P s) (toPolynomial p.2)).eval α) t

theorem eval_zValue (v : Fin m → ℂ) (Q : (K m)[X]) (α : ℂ) {N : ℕ} (hN : Q.natDegree < N) :
    (zValue v Q).eval α = ∑ j ∈ Finset.range N, valueAt v (Q.coeff j) * α ^ j := by
  have hd : (zValue v Q).natDegree < N := by
    have hle : (zValue v Q).natDegree ≤ N - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_zValue, coeff_eq_zero_of_natDegree_lt (by omega), valueAt_zero]
    omega
  rw [eval_eq_sum_range' hd]
  simp only [coeff_zValue]

theorem zValue_congr {v v' : Fin m → ℂ} {Q : (K m)[X]}
    (h : ∀ j, valueAt v (Q.coeff j) = valueAt v' (Q.coeff j)) : zValue v Q = zValue v' Q := by
  ext j
  rw [coeff_zValue, coeff_zValue, h]

theorem hasDerivAt_multiset_sum {α : Type} (M : Multiset α) {g : α → ℝ → ℂ} {g' : α → ℂ}
    {t : ℝ} (h : ∀ a ∈ M, HasDerivAt (g a) (g' a) t) :
    HasDerivAt (fun s => (M.map fun a => g a s).sum) (M.map g').sum t := by
  induction M using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | cons a M ih =>
    simpa using (h a (Multiset.mem_cons_self a M)).fun_add
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem hasDerivAt_list_sum {α : Type} (l : List α) {f : α → ℝ → ℂ} {f' : α → ℂ} {t : ℝ}
    (h : ∀ x ∈ l, HasDerivAt (f x) (f' x) t) :
    HasDerivAt (fun s => (l.map fun x => f x s).sum) (l.map f').sum t := by
  induction l with
  | nil => simpa using hasDerivAt_const t (0 : ℂ)
  | cons x l ih =>
    simpa using (h x List.mem_cons_self).fun_add (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem logsDeriv_some_mem {D : K m → K m} :
    ∀ (ts : List (Hex.DensePoly (K m) × Hex.DensePoly (K m))) {y : K m}, logsDeriv D ts = some y →
      ∀ p ∈ ts, ∃ x, logDerivAt D p.1 p.2 = some x
  | [], _, _, p, hp => absurd hp (by simp)
  | (P, S) :: ts, y, h, p, hp => by
    simp only [logsDeriv] at h
    split at h
    · rename_i x y' hx hy
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨x, hx⟩
      · exact logsDeriv_some_mem ts hy p hp
    · cases h

variable {nc n' : ℕ} (w : Fin n' → K (nc + n'))

/-- The sum of the checks of log terms, at a point: the sum over their roots. -/
theorem logsDeriv_hasValue (v : Fin (nc + n') → ℂ) (hv : AlphaAt pα v)
    (hder : ∀ x z, HasValue v x z → ∃ z', HasValue v (K.der w x) z') :
    ∀ (ts : List (Hex.DensePoly (K (nc + n')) × Hex.DensePoly (K (nc + n')))) {y : K (nc + n')},
      logsDeriv (K.der w) ts = some y →
      (∀ p ∈ ts, ∀ j, (∃ z, HasValue v (p.1.coeff j) z) ∧ ∃ z, HasValue v (p.2.coeff j) z) →
      (∀ p ∈ ts, ∀ α ∈ (zValue v (toPolynomial p.1)).roots,
        (zValue v (toPolynomial p.2)).eval α ≠ 0) →
      HasValue v y ((ts.map fun p => ((zValue v (toPolynomial p.1)).roots.map fun α =>
        α * (zValue v (toPolynomial
          (Hex.DensePoly.ofCoeffs (p.2.toArray.map (K.der w))))).eval α /
          (zValue v (toPolynomial p.2)).eval α).sum).sum)
  | [], y, h, _, _ => by
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simpa using hasValue_zero hv
  | (P, S) :: ts, y, h, hc, hne => by
    simp only [logsDeriv] at h
    split at h
    · rename_i x y' hx hy
      simp only [Option.some.injEq] at h
      subst h
      have hc0 := hc (P, S) List.mem_cons_self
      have h1 := logDerivAt_hasValue w v hx (fun j => (hc0 j).1) (fun j => (hc0 j).2)
        (fun j => by
          obtain ⟨z, hz⟩ := (hc0 j).2
          exact hder _ _ hz) (hne (P, S) List.mem_cons_self)
      have h2 := logsDeriv_hasValue v hv hder ts hy (fun p hp => hc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      rw [List.map_cons, List.sum_cons]
      exact h1.add h2
    · cases h

/-- **The derivative of a log term.** On an open preconnected set where its coefficients have
values, a log term whose check passes has the same roots everywhere, and where its logarithms are
regular its value has the derivative `Σ_{R(α) = 0} α S′(α) / S(α)`. -/
theorem logTerm_hasDerivAt {P : ℝ → Fin (nc + n') → ℂ} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, ∀ x z, HasValue (P s) x z →
      HasValue (P s) (K.der w x) (valueAt (P s) (K.der w x)) ∧
        HasDerivAt (fun r => valueAt (P r) x) (valueAt (P s) (K.der w x)) s)
    {R S : Hex.DensePoly (K (nc + n'))} {x : K (nc + n')} (hx : logDerivAt (K.der w) R S = some x)
    (hc : ∀ s ∈ I, ∀ j, (∃ z, HasValue (P s) (R.coeff j) z) ∧ ∃ z, HasValue (P s) (S.coeff j) z)
    {t : ℝ} (ht : t ∈ I)
    (hlog : ∀ α ∈ (zValue (P t) (toPolynomial R)).roots,
      LogRegularAt (fun s => (zValue (P s) (toPolynomial S)).eval α) t) :
    HasDerivAt (fun s => logTermValue (P s) (R, S))
      (((zValue (P t) (toPolynomial R)).roots.map fun α =>
        α * (zValue (P t) (toPolynomial
          (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))))).eval α /
          (zValue (P t) (toPolynomial S)).eval α).sum) t := by
  obtain ⟨-, -, hR0, -⟩ := logDerivAt_eq_some w hx
  -- the coefficients of `R` are constant on `I`
  have hconst : ∀ s ∈ I,
      zValue (P s) (toPolynomial R) = zValue (P t) (toPolynomial R) := by
    intro s hs
    refine zValue_congr fun j => ?_
    rw [coeff_toPolynomial]
    refine eq_of_hasDerivAt_zero hIo hIc (f := fun r => valueAt (P r) (R.coeff j))
      (fun r hr => ?_) hs ht
    obtain ⟨z, hz⟩ := (hc r hr j).1
    have h1 := (hder r hr _ _ hz).2
    rwa [hR0 j, valueAt_zero] at h1
  set S' := toPolynomial S with hS'
  set DS' := toPolynomial (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))) with hDS'
  -- `S` at each root, as a function of the point
  have hS : ∀ α : ℂ,
      HasDerivAt (fun s => (zValue (P s) S').eval α) ((zValue (P t) DS').eval α) t := by
    intro α
    have hN : S'.natDegree < S'.natDegree + 1 := Nat.lt_succ_self _
    have hND : DS'.natDegree < S'.natDegree + 1 := by
      have hle : DS'.natDegree ≤ S'.natDegree := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w),
          coeff_eq_zero_of_natDegree_lt hj, K.der_zero]
      omega
    simp only [eval_zValue _ _ α hN, eval_zValue _ _ α hND]
    refine HasDerivAt.fun_sum fun j _ => ?_
    rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), hS',
      coeff_toPolynomial]
    obtain ⟨z, hz⟩ := (hc t ht j).2
    exact (hder t ht _ _ hz).2.mul_const _
  -- the log term near `t`, over the roots at `t`
  have hev : (fun s => logTermValue (P s) (R, S)) =ᶠ[𝓝 t] fun s =>
      ((zValue (P t) (toPolynomial R)).roots.map fun α =>
        α * Complex.log ((zValue (P s) S').eval α)).sum := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    rw [logTermValue, hconst s hs]
  refine (hasDerivAt_multiset_sum _ fun α hα => ?_).congr_of_eventuallyEq hev
  have h2 := ((hlog α hα).hasDerivAt (hS α)).const_mul α
  convert h2 using 1
  ring

/-- **The derivative of an answer.** On an open preconnected set where the derivation is the
derivative of values and the answer `e` is regular, `e.deriv D = some f` gives `f` a value, and
the value of `e` has, along the path, the value of `f` as its derivative. -/
theorem answerValue_hasDerivAt {P : ℝ → Fin (nc + n') → ℂ} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, ∀ x z, HasValue (P s) x z →
      HasValue (P s) (K.der w x) (valueAt (P s) (K.der w x)) ∧
        HasDerivAt (fun r => valueAt (P r) x) (valueAt (P s) (K.der w x)) s)
    {e : Elementary (nc + n')} (he : ∀ s ∈ I, AnswerRegularAt P e s) {f : K (nc + n')}
    (hf : e.deriv (K.der w) = some f) {t : ℝ} (ht : t ∈ I) :
    HasValue (P t) f (valueAt (P t) f) ∧
      HasDerivAt (fun s => answerValue (P s) e) (valueAt (P t) f) t := by
  unfold Elementary.deriv at hf
  split at hf
  · rename_i y hy
    simp only [Option.some.injEq] at hf
    subst hf
    obtain ⟨z, hz⟩ := (he t ht).rational
    obtain ⟨hDv, hderv⟩ := hder t ht _ _ hz
    have hne : ∀ p ∈ e.logs, ∀ α ∈ (zValue (P t) (toPolynomial p.1)).roots,
        (zValue (P t) (toPolynomial p.2)).eval α ≠ 0 := fun p hp α hα =>
      LogRegularAt.ne_zero ((he t ht).log p hp α hα)
    have hy' := logsDeriv_hasValue w (P t) hz.alphaAt (fun x z hz => ⟨_, (hder t ht x z hz).1⟩)
      e.logs hy (he t ht).coeffs hne
    have hfv := hDv.add hy'
    refine ⟨hfv.congr hfv.valueAt_eq.symm, ?_⟩
    have hlogs := hasDerivAt_list_sum e.logs (f := fun p s => logTermValue (P s) p) fun p hp => by
      obtain ⟨x, hx⟩ := logsDeriv_some_mem e.logs hy p hp
      exact logTerm_hasDerivAt w hIo hIc hder hx (fun s hs j => (he s hs).coeffs p hp j) ht
        ((he t ht).log p hp)
    rw [hfv.valueAt_eq]
    exact hderv.fun_add hlogs
  · cases hf

end Answers

end SympyProofs.Calculus.RischExpLogDecide
