module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Proofs.Hermite
public import SympyProofs.Calculus.RischExpLog.Proofs.Normal
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field

/-! The derivative of an elementary integral is correct. In the model over an algebraically closed
`k`, when the constants of the model of `K (nc + n)` are `k`, `Elementary.deriv` gives

  `D v + Σⱼ Σ_{Rⱼ(α) = 0} α Sⱼ(α)′ / Sⱼ(α)`,

with every residue `α` in `k` and every `Sⱼ(α)` nonzero.

* **Sums over roots.** For a monic `P` that splits, `Σ_{P(α) = 0} c(α)` is the coefficient of
  `X^{deg P − 1}` in `c P′ mod P` (`sum_roots_eval_eq_coeff`). So `logDerivAt` is the sum over the
  roots of its term (`logDerivAt_spec`).
* **Soundness.** An integral whose derivative is the integrand integrates it in the model
  (`Elementary.toModel_integrates`), so it is a Liouville form of it.
* **Lifting.** The log terms of the level below keep their derivatives one level up
  (`logsDeriv_lift`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial natDegree_toPolynomial
  toPolynomial toPolynomial_mod toPolynomial_monomial toPolynomial_mul toPolynomial_one
  toPolynomial_sub toPolynomial_zero)

open Hex Polynomial

section Dense

variable {F : Type} [Field F] [DecidableEq F]

theorem dense_zero_mod (P : DensePoly F) : (0 : DensePoly F) % P = 0 := by
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_mod, toPolynomial_zero, EuclideanDomain.zero_mod]

theorem dense_mul_zero (c : DensePoly F) : c * 0 = 0 := by
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_mul, toPolynomial_zero, mul_zero]

theorem dense_sub_zero (p : DensePoly F) : p - 0 = p := by
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_sub, toPolynomial_zero, sub_zero]

theorem dense_mul_one (c : DensePoly F) : c * 1 = c := by
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_mul, toPolynomial_one, mul_one]

theorem dense_sub_self (c : DensePoly F) : c - c = 0 := by
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_sub, toPolynomial_zero, sub_self]

/-- A dense polynomial whose coefficients vanish from `s` on has size at most `s`. -/
theorem size_le_of_coeff_eq_zero {A : Type} [Zero A] [DecidableEq A] {p : DensePoly A} {s : ℕ}
    (h : ∀ i, s ≤ i → p.coeff i = Zero.zero) : p.size ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  exact DensePoly.coeff_last_ne_zero_of_pos_size p (by omega) (h _ (by omega))

/-- The coefficients of a dense polynomial built from a mapped coefficient array. -/
theorem coeff_ofCoeffs_map {A B : Type} [Zero A] [DecidableEq A] [Zero B] [DecidableEq B]
    (f : A → B) (hf : f Zero.zero = Zero.zero) (p : DensePoly A) (i : ℕ) :
    (DensePoly.ofCoeffs (p.toArray.map f)).coeff i = f (p.coeff i) := by
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hi : i < p.size
  · rw [Array.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some,
      ← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  · rw [Array.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le p (by omega), hf]

end Dense

section Size

variable {nc n : ℕ}

/-- The size of a nonzero dense polynomial is its degree plus one. -/
theorem size_eq_natDegree_add_one {P : DensePoly (K (nc + n))} (hP : toPolynomial P ≠ 0) :
    P.size = (toPolynomial P).natDegree + 1 := by
  have hpos : 0 < P.size := Nat.pos_of_ne_zero fun h0 =>
    hP (by rw [(DensePoly.size_eq_zero_iff P).mp h0, toPolynomial_zero])
  rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
  omega

/-- `x % P = 1` when `P` divides `x − 1` and is not constant. -/
theorem mod_eq_one {x P : DensePoly (K (nc + n))} (hP : 1 < P.size)
    (h : toPolynomial P ∣ toPolynomial x - 1) : x % P = 1 := by
  have hP0 : toPolynomial P ≠ 0 := fun h0 => by
    rw [(Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm) : P = 0)] at hP
    simp at hP
  have hdeg : 0 < (toPolynomial P).degree := by
    rw [← natDegree_pos_iff_degree_pos]
    have := size_eq_natDegree_add_one hP0
    omega
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_mod, toPolynomial_one]
  have hm := EuclideanDomain.mod_add_div (toPolynomial x) (toPolynomial P)
  have hdvd : toPolynomial P ∣ toPolynomial x % toPolynomial P - 1 := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t - toPolynomial x / toPolynomial P, by linear_combination ht + hm⟩
  have hlt : (toPolynomial x % toPolynomial P - 1).degree <
      (toPolynomial P).degree :=
    lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (degree_mod_lt _ hP0) (by rwa [degree_one]))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hlt)

end Size

section Trace

variable {L : Type} [Field L]

/-- For `Q = ∏_{α ∈ s} (X − α)`, the sum of `c` over `s` is the coefficient of `X^{|s| − 1}` in
`c Q′ mod Q`. -/
theorem sum_eval_eq_coeff_modByMonic (c : L[X]) (s : Multiset L) :
    (s.map c.eval).sum = ((c * derivative (s.map (X - C ·)).prod) %ₘ
      (s.map (X - C ·)).prod).coeff (Multiset.card s - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    set Q := (t.map (X - C ·)).prod with hQ
    have hQm : Q.Monic := monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C β
    have hQd : Q.natDegree = Multiset.card t := natDegree_multiset_prod_X_sub_C_eq_card t
    have hQdeg : Q.degree = (Multiset.card t : WithBot ℕ) := by
      rw [degree_eq_natDegree hQm.ne_zero, hQd]
    have hP : ((α ::ₘ t).map (X - C ·)).prod = (X - C α) * Q := by
      rw [Multiset.map_cons, Multiset.prod_cons]
    have hPm : ((X - C α) * Q).Monic := (monic_X_sub_C α).mul hQm
    set T := (c * derivative Q) %ₘ Q with hT
    have hTdeg : T.degree < Q.degree := degree_modByMonic_lt _ hQm
    have hrem : (c * derivative ((X - C α) * Q)) %ₘ ((X - C α) * Q) =
        C (c.eval α) * Q + (X - C α) * T := by
      refine (div_modByMonic_unique (c /ₘ (X - C α) + (c * derivative Q) /ₘ Q) _ hPm
        ⟨?_, ?_⟩).2
      · have h1 := modByMonic_add_div c (X - C α)
        have h2 := modByMonic_add_div (c * derivative Q) Q
        rw [modByMonic_X_sub_C_eq_C_eval] at h1
        rw [← hT] at h2
        rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        linear_combination Q * h1 + (X - C α) * h2
      · rw [degree_mul, degree_X_sub_C]
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · have hle : (C (c.eval α) * Q).degree ≤ Q.degree := by
            by_cases h0 : c.eval α = 0
            · simp [h0]
            · rw [degree_C_mul h0]
          refine lt_of_le_of_lt hle ?_
          rw [hQdeg]
          exact_mod_cast (by omega : Multiset.card t < 1 + Multiset.card t)
        · rw [degree_mul, degree_X_sub_C]
          exact WithBot.add_lt_add_left (by simp) hTdeg
    rw [hP, hrem, Multiset.card_cons, Nat.add_sub_cancel, Multiset.map_cons, Multiset.sum_cons, ih,
      coeff_add, coeff_C_mul, ← hQd, hQm.coeff_natDegree, mul_one, hQd]
    rw [hQdeg] at hTdeg
    generalize Multiset.card t = j at hTdeg ⊢
    cases j with
    | zero =>
      have hT0 : T.coeff 0 = 0 := coeff_eq_zero_of_degree_lt hTdeg
      rw [Nat.zero_sub, hT0, mul_coeff_zero, hT0, mul_zero]
    | succ j =>
      rw [coeff_X_sub_C_mul, Nat.add_sub_cancel, coeff_eq_zero_of_degree_lt hTdeg, mul_zero,
        sub_zero]

/-- For a monic `P` that splits, `Σ_{P(α) = 0} c(α)` is the coefficient of `X^{deg P − 1}` in
`c P′ mod P`. -/
theorem sum_roots_eval_eq_coeff {P : L[X]} (hs : P.Splits) (hm : P.Monic) (c : L[X]) :
    (P.roots.map c.eval).sum = ((c * derivative P) %ₘ P).coeff (P.natDegree - 1) := by
  have h := sum_eval_eq_coeff_modByMonic c P.roots
  rwa [← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots] at h

/-- A derivation at the value of a polynomial at a constant `β`: `D (Q β) = (D Q)(β)`, with `D`
on the coefficients. -/
theorem der_eval_of_der_eq_zero (D : Derivation ℤ L L) (Q : L[X]) {β : L} (hβ : D β = 0) :
    D (Q.eval β) = (coeffDer D Q).eval β := by
  induction Q using Polynomial.induction_on with
  | C a => rw [eval_C, coeffDer_C, eval_C]
  | add p q hp hq => rw [eval_add, map_add, hp, hq, map_add, eval_add]
  | monomial m a hm =>
    have e : C a * X ^ (m + 1) = C a * X ^ m * X := by ring
    have h1 : D ((C a * X ^ m).eval β * β) = β * D ((C a * X ^ m).eval β) := by
      rw [Derivation.leibniz, hβ, smul_zero, zero_add, smul_eq_mul]
    have h2 : coeffDer D (C a * X ^ m * X) = X * coeffDer D (C a * X ^ m) := by
      rw [Derivation.leibniz, coeffDer_X, smul_zero, zero_add, smul_eq_mul]
    rw [e, eval_mul, eval_X, h1, hm, h2, eval_mul, eval_X]

end Trace

section Coeffs

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

theorem toPolynomial_liftZ (P : DensePoly (K (nc + n))) :
    toPolynomial (liftZ P) = (toPolynomial P).map K.liftHom := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

/-- A test on all stored coefficients, true at `0`, holds for every coefficient. -/
theorem coeff_of_all {F : Type} [Zero F] [DecidableEq F] {P : DensePoly F} {f : F → Bool}
    (h : P.toArray.all f = true) (hf : f 0 = true) (j : ℕ) : f (P.coeff j) = true := by
  rw [Array.all_eq_true] at h
  unfold DensePoly.coeff
  unfold DensePoly.toArray at h
  rw [Array.getD_eq_getD_getElem?]
  by_cases hj : j < P.coeffs.size
  · rw [Array.getElem?_eq_getElem hj, Option.getD_some]
    exact h j hj
  · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    exact hf

/-- A check that every coefficient passes is passed by the coefficient array. -/
theorem all_of_coeff {F : Type} [Zero F] [DecidableEq F] {P : DensePoly F} {f : F → Bool}
    (h : ∀ j, f (P.coeff j) = true) : P.toArray.all f = true := by
  rw [Array.all_eq_true]
  intro i hi
  have := h i
  rwa [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Option.getD_some] at this

variable [AlphaFits pα nc]

/-- The roots of a polynomial in `z` over `F`, in the model of height `n`. -/
noncomputable def zRoots (P : DensePoly (K (nc + n))) : Multiset (Model k n) :=
  ((toPolynomial P).map (K.val k)).roots

theorem polyVal_liftZ (P : DensePoly (K (nc + n))) :
    polyVal k (n := n + 1) (liftZ P) = ((toPolynomial P).map (K.val k)).map liftModel := by
  rw [polyVal, toPolynomial_liftZ, Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext x
  exact K.val_lift k x

theorem polyVal_derCoeffs {n' : ℕ} (v : Fin n' → K (nc + n')) (S : DensePoly (K (nc + n'))) :
    polyVal k (DensePoly.ofCoeffs (S.toArray.map (K.der v))) =
      coeffDer (modelDer fun i => K.val k (v i)) (polyVal k S) := by
  ext l
  rw [polyVal, coeff_map, Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero _), coeff_coeffDer,
    polyVal, coeff_map, K.val_der]

theorem polyVal_modByMonic {n' : ℕ} {A B : DensePoly (K (nc + n'))}
    (hB : (toPolynomial B).Monic) : polyVal k (A % B) = polyVal k A %ₘ polyVal k B := by
  rw [polyVal, toPolynomial_mod, ← modByMonic_eq_mod _ hB, map_modByMonic _ hB, polyVal,
    polyVal]

theorem polyVal_X {n' : ℕ} : polyVal k (DensePoly.monomial 1 (1 : K (nc + n'))) = X := by
  rw [polyVal, toPolynomial_monomial, Polynomial.map_monomial, map_one,
    Polynomial.monomial_one_one_eq_X]

/-- The degree of a nonzero dense polynomial is its size minus one. -/
theorem natDegree_toPolynomial_eq {F : Type} [Field F] [DecidableEq F] {P : DensePoly F}
    (h : 0 < P.size) : (toPolynomial P).natDegree = P.size - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_toPolynomial]
    exact DensePoly.coeff_eq_zero_of_size_le P (by exact_mod_cast (by omega : P.size ≤ j))
  · rw [coeff_toPolynomial]
    exact DensePoly.coeff_last_ne_zero_of_pos_size P h

variable [IsAlgClosed k] (w : Fin n → K (nc + n))

/-- A monic polynomial over `F` with constant coefficients splits in the model, with its roots
in `k`. -/
theorem roots_of_const (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {P : DensePoly (K (nc + n))} (hm : P.leadingCoeff = 1) (hc : ∀ j, K.der w (P.coeff j) = 0) :
    ((toPolynomial P).map (K.val k)).Splits ∧
      ((toPolynomial P).map (K.val k)).Monic ∧
      ∀ α ∈ zRoots k P, α ∈ Set.range (algebraMap k (Model k n)) := by
  have hmon : ((toPolynomial P).map (K.val k)).Monic := by
    refine Monic.map _ ?_
    rw [Monic, leadingCoeff_toPolynomial, hm]
  have hlifts : (toPolynomial P).map (K.val k) ∈ lifts (algebraMap k (Model k n)) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_map, coeff_toPolynomial]
    refine hk _ ?_
    rw [← K.val_der, hc, map_zero]
  obtain ⟨q, hq, -, -⟩ := lifts_and_degree_eq_and_monic hlifts hmon
  have hqs := IsAlgClosed.splits q
  refine ⟨hq ▸ hqs.map _, hmon, fun α hα => ?_⟩
  rw [zRoots, ← hq, hqs.roots_map_of_injective (algebraMap k (Model k n)).injective] at hα
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hα
  exact ⟨a, rfl⟩

end Coeffs

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] (v : Fin n → K (nc + n))

/-- What the checks of `logDerivAt` give. -/
theorem logDerivAt_eq_some {P S : DensePoly (K (nc + n))} {x : K (nc + n)}
    (h : logDerivAt (K.der v) P S = some x) :
    1 < P.size ∧ P.leadingCoeff = 1 ∧ (∀ j, K.der v (P.coeff j) = 0) ∧
      ∃ Sinv : DensePoly (K (nc + n)), invMod S P = some Sinv ∧
        x = ((DensePoly.monomial 1 1 * DensePoly.ofCoeffs (S.toArray.map (K.der v)) * Sinv *
          P.derivative) % P).coeff (P.size - 2) := by
  unfold logDerivAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      not_or, not_le, not_not, Bool.not_eq_false] at hchk
    obtain ⟨⟨hsize, hlc⟩, hall⟩ := hchk
    obtain ⟨Sinv, hinv, hx⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hsize, hlc, fun j => by simpa using coeff_of_all hall (by simp [K.der_zero]) j,
      Sinv, hinv, hx.symm⟩

section Deriv

variable [AlphaFits pα nc]

/-- `Σ_{P(β) = 0} β S(β)′ / S(β)` in the model of height `n`, for `P` and `S` over
`K (nc + n)`. -/
noncomputable def logSumAt (P S : DensePoly (K (nc + n))) : Model k n :=
  ((polyVal k P).roots.map fun β =>
    β * modelDer (fun i => K.val k (v i)) ((polyVal k S).eval β) / (polyVal k S).eval β).sum

variable [IsAlgClosed k]

/-- The check of one log term: the derivative of `Σ_{P(β) = 0} β log S(β)`, with each residue in
`k` and each `S(β)` nonzero. -/
theorem logDerivAt_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {P S : DensePoly (K (nc + n))} {x : K (nc + n)} (h : logDerivAt (K.der v) P S = some x) :
    K.val k x = logSumAt k v P S ∧ ∀ β ∈ (polyVal k P).roots,
      β ∈ Set.range (algebraMap k (Model k n)) ∧ (polyVal k S).eval β ≠ 0 := by
  obtain ⟨hsize, hlc, hc, Sinv, hinv, rfl⟩ := logDerivAt_eq_some v h
  obtain ⟨hsplit, hmon, hroots⟩ := roots_of_const k v hk hlc hc
  change (polyVal k P).Splits at hsplit
  change (polyVal k P).Monic at hmon
  change ∀ α ∈ (polyVal k P).roots, α ∈ Set.range (algebraMap k (Model k n)) at hroots
  have hPm : (toPolynomial P).Monic := by
    rw [Monic, leadingCoeff_toPolynomial, hlc]
  have hone : ∀ β ∈ (polyVal k P).roots, (polyVal k S).eval β * (polyVal k Sinv).eval β = 1 := by
    intro β hβ
    obtain ⟨t, ht⟩ := invMod_spec hinv
    have h2 := congrArg (fun q => (q.map (K.val k)).eval β) ht
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, eval_sub, eval_one,
      eval_mul] at h2
    change (polyVal k S).eval β * (polyVal k Sinv).eval β - 1 = (polyVal k P).eval β * _ at h2
    rwa [(mem_roots hmon.ne_zero).mp hβ, zero_mul, sub_eq_zero] at h2
  refine ⟨?_, fun β hβ => ⟨hroots β hβ, fun h0 => by simpa [h0] using hone β hβ⟩⟩
  have hsz : (polyVal k P).natDegree - 1 = P.size - 2 := by
    rw [polyVal, natDegree_map, natDegree_toPolynomial_eq (by omega)]
    omega
  rw [← coeff_toPolynomial, ← coeff_map, ← polyVal, polyVal_modByMonic k hPm, polyVal_mul,
    polyVal_mul, polyVal_mul, polyVal_X, polyVal_derCoeffs, polyVal_derivative, ← hsz,
    ← sum_roots_eval_eq_coeff hsplit hmon, logSumAt]
  congr 1
  refine Multiset.map_congr rfl fun β hβ => ?_
  obtain ⟨a, rfl⟩ := hroots β hβ
  have hconst : modelDer (fun i => K.val k (v i)) (algebraMap k (Model k n) a) = 0 :=
    modelDer_const _ a
  have hS := hone _ hβ
  simp only [eval_mul, eval_X]
  rw [← der_eval_of_der_eq_zero _ _ hconst, eq_inv_of_mul_eq_one_right hS]
  ring

/-- The check of a list of log terms. -/
theorem logsDeriv_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i))) :
    ∀ (ts : List (DensePoly (K (nc + n)) × DensePoly (K (nc + n)))) (x : K (nc + n)),
      logsDeriv (K.der v) ts = some x →
        K.val k x = (ts.map fun (P, S) => logSumAt k v P S).sum ∧
        ∀ P S, (P, S) ∈ ts → ∀ β ∈ (polyVal k P).roots,
          β ∈ Set.range (algebraMap k (Model k n)) ∧ (polyVal k S).eval β ≠ 0 := by
  intro ts
  induction ts with
  | nil =>
    intro x h
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simp
  | cons t ts ih =>
    intro x h
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h
    split at h
    · rename_i x₁ y₁ h₁ h₂
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hv₁, hr₁⟩ := logDerivAt_spec k v hk h₁
      obtain ⟨hv₂, hr₂⟩ := ih _ h₂
      refine ⟨by rw [map_add, hv₁, hv₂, List.map_cons, List.sum_cons], fun P' S' ht => ?_⟩
      rcases List.mem_cons.mp ht with h | ht
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact hr₁
      · exact hr₂ P' S' ht
    · exact absurd h (by simp)

/-- The check of an elementary integral: `D v + Σⱼ Σ_{Rⱼ(β) = 0} β Sⱼ(β)′ / Sⱼ(β)` in the model,
with every residue in `k` and every `Sⱼ(β)` nonzero. -/
theorem Elementary.deriv_spec (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {e : Elementary (nc + n)} {x : K (nc + n)} (h : e.deriv (K.der v) = some x) :
    K.val k x = modelDer (fun i => K.val k (v i)) (K.val k e.rational) +
        (e.logs.map fun (R, S) => logSumAt k v R S).sum ∧
      ∀ R S, (R, S) ∈ e.logs → ∀ β ∈ (polyVal k R).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (polyVal k S).eval β ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hv, hr⟩ := logsDeriv_spec k v hk _ _ hy
  exact ⟨by rw [map_add, K.val_der, hv], hr⟩

/-- An answer `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` read in the model over `k`. -/
noncomputable def Elementary.toModel (e : Elementary (nc + n)) : ElementaryForm (Model k n) where
  rational := K.val k e.rational
  logs := e.logs.map fun (R, S) => (polyVal k R, polyVal k S)

/-- **An answer that passes the check integrates the integrand**, in the model. -/
theorem Elementary.toModel_integrates (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {e : Elementary (nc + n)} {x : K (nc + n)} (h : e.deriv (K.der v) = some x) :
    (e.toModel k).Integrates (modelDer fun i => K.val k (v i)) (K.val k x) := by
  obtain ⟨hv, hr⟩ := Elementary.deriv_spec k v hk h
  refine ⟨fun R S hl β hβ => ?_, fun R S hl β hβ => ?_, ?_⟩
  · obtain ⟨⟨R₀, S₀⟩, ht, h⟩ := List.mem_map.mp hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨⟨a, rfl⟩, -⟩ := hr R₀ S₀ ht β hβ
    exact modelDer_const _ a
  · obtain ⟨⟨R₀, S₀⟩, ht, h⟩ := List.mem_map.mp hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (hr R₀ S₀ ht β hβ).2
  · rw [hv, ElementaryForm.deriv, Elementary.toModel, List.map_map]
    rfl

/-- An answer that passes the check is a Liouville form of the integrand. -/
theorem Elementary.hasLiouvilleForm (hk : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {e : Elementary (nc + n)} {f : K (nc + n)} (h : e.deriv (K.der v) = some f) :
    HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k f) :=
  (Elementary.toModel_integrates k v hk h).hasLiouvilleForm

end Deriv

section Lift

variable (m : Monomial (K (nc + n)))

theorem coeff_liftZ (P : DensePoly (K (nc + n))) (j : ℕ) : (liftZ P).coeff j = K.lift
    (P.coeff j) :=
  coeff_ofCoeffs_map K.lift (map_zero K.liftHom) P j

theorem size_liftZ (P : DensePoly (K (nc + n))) : (liftZ P).size = P.size := by
  by_cases hP : toPolynomial P = 0
  · have h0 : toPolynomial (liftZ P) = 0 := by
      rw [toPolynomial_liftZ, hP, Polynomial.map_zero]
    rw [(DensePoly.size_eq_zero_iff _).mpr (toPolynomial_ne_zero.not_left.mp (not_not.mpr h0)),
      (DensePoly.size_eq_zero_iff _).mpr (toPolynomial_ne_zero.not_left.mp (not_not.mpr hP))]
  · have hPz : toPolynomial (liftZ P) ≠ 0 := by
      rw [toPolynomial_liftZ]
      exact Polynomial.map_ne_zero hP
    rw [size_eq_natDegree_add_one hPz, size_eq_natDegree_add_one hP, toPolynomial_liftZ,
      natDegree_map]

theorem leadingCoeff_liftZ (P : DensePoly (K (nc + n))) :
    (liftZ P).leadingCoeff = K.lift P.leadingCoeff := by
  rw [← leadingCoeff_toPolynomial, toPolynomial_liftZ, leadingCoeff_map,
    leadingCoeff_toPolynomial, K.liftHom_apply]

/-- The sum of the derivatives of two lists of log terms. -/
theorem logsDeriv_append (D : K (nc + n) → K (nc + n)) {l₁ l₂ : List
    (DensePoly (K (nc + n)) × DensePoly (K (nc + n)))}
    {x y : K (nc + n)} (h₁ : logsDeriv D l₁ = some x) (h₂ : logsDeriv D l₂ = some y) :
    logsDeriv D (l₁ ++ l₂) = some (x + y) := by
  induction l₁ generalizing x with
  | nil =>
    simp only [logsDeriv, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | cons t l₁ ih =>
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h₁
    split at h₁
    · rename_i x₁ y₁ hx₁ hy₁
      simp only [Option.some.injEq] at h₁
      subst h₁
      simp only [List.cons_append, logsDeriv, hx₁, ih hy₁, add_assoc]
    · exact absurd h₁ (by simp)

/-- `logDerivAt` succeeds for a monic `P` with constant coefficients and an `S` coprime to it. -/
theorem logDerivAt_isSome (D : K (nc + n) → K (nc + n)) {P S : DensePoly (K (nc + n))}
    (hsize : 1 < P.size)
    (hlc : P.leadingCoeff = 1) (hc : ∀ j, D (P.coeff j) = 0)
    (hcop : IsCoprime (toPolynomial S) (toPolynomial P)) :
    ∃ x, logDerivAt D P S = some x := by
  obtain ⟨Sinv, hinv⟩ := invMod_isSome hcop
  have hall : P.toArray.all (fun c => D c == 0) = true :=
    all_of_coeff fun j => by rw [hc j]; exact beq_self_eq_true 0
  unfold logDerivAt
  simp only [not_le.mpr hsize, hlc, hall, hinv, bne_self_eq_false, Bool.not_true, Bool.or_false,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A list of log terms has a derivative when every term has one. -/
theorem logsDeriv_isSome (D : K (nc + n) → K (nc + n)) :
    ∀ {ts : List (DensePoly (K (nc + n)) × DensePoly (K (nc + n)))},
      (∀ t ∈ ts, ∃ x, logDerivAt D t.1 t.2 = some x) → ∃ y, logsDeriv D ts = some y
  | [], _ => ⟨0, rfl⟩
  | t :: ts, h => by
    obtain ⟨x, hx⟩ := h t List.mem_cons_self
    obtain ⟨y, hy⟩ := logsDeriv_isSome D fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨x + y, by simp only [logsDeriv, hx, hy]⟩

variable [AlphaFits pα nc] [IsAlgClosed k]

/-- The sum over the roots of lifted log terms is the lifted sum. -/
theorem logSumAt_lift (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {P S : DensePoly (K (nc + n))} (hlc : P.leadingCoeff = 1)
        (hc : ∀ j, K.der v (P.coeff j) = 0) :
    logSumAt k (n := n + 1) (m.tower v) (liftZ P) (liftZ S) = liftModel (logSumAt k v P S) := by
  obtain ⟨hsplit, -, -⟩ := roots_of_const k v hk0 hlc hc
  unfold logSumAt
  rw [polyVal_liftZ k P, hsplit.roots_map_of_injective liftModel.injective, Multiset.map_map,
    map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply]
  rw [polyVal_liftZ k S, eval_map, eval₂_at_apply, modelDer_tower_liftModel, map_div₀, map_mul]
  rfl

/-- A log term from below passes the check once lifted, with the lifted value. -/
theorem logDerivAt_lift (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {P S : DensePoly (K (nc + n))} {x : K (nc + n)} (h : logDerivAt (K.der v) P S = some x) :
    logDerivAt (K.der (m.tower v)) (liftZ P) (liftZ S) = some (K.lift x) := by
  have hk0 := constantsAre_of_admissible v m k hk
  obtain ⟨hsize, hlc, hc, Sinv, hinv, -⟩ := logDerivAt_eq_some v h
  have hcop : IsCoprime (toPolynomial (liftZ S)) (toPolynomial (liftZ P)) := by
    rw [toPolynomial_liftZ, toPolynomial_liftZ]
    exact (Polynomial.isCoprime_map _).mpr (isCoprime_of_invMod hinv)
  obtain ⟨y, hy⟩ := logDerivAt_isSome (K.der (m.tower v)) (by rw [size_liftZ]; exact hsize)
    (by rw [leadingCoeff_liftZ, hlc, ← K.liftHom_apply, map_one])
    (fun j => by rw [coeff_liftZ, K.der_tower_lift, hc, ← K.liftHom_apply, map_zero]) hcop
  rw [hy]
  congr 1
  apply K.val_injective k (n := n + 1)
  rw [(logDerivAt_spec k _ hk hy).1, K.val_lift, (logDerivAt_spec k v hk0 h).1,
    logSumAt_lift k v m hk0 hlc hc]

/-- Log terms from below pass the check once lifted, with the lifted value. -/
theorem logsDeriv_lift (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i))) :
    ∀ (ts : List (DensePoly (K (nc + n)) × DensePoly (K (nc + n)))) (x : K (nc + n)),
      logsDeriv (K.der v) ts = some x →
        logsDeriv (K.der (m.tower v)) (ts.map fun (P, S) => (liftZ P, liftZ S)) =
          some (K.lift x) := by
  intro ts
  induction ts with
  | nil =>
    intro x h
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simp [logsDeriv, ← K.liftHom_apply]
  | cons t ts ih =>
    intro x h
    obtain ⟨P, S⟩ := t
    unfold logsDeriv at h
    split at h
    · rename_i x₁ y₁ hx₁ hy₁
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, logsDeriv, logDerivAt_lift k v m hk hx₁, ih y₁ hy₁,
        ← K.liftHom_apply, map_add]
    · exact absurd h (by simp)

end Lift

end SympyProofs.Calculus.RischExpLog
