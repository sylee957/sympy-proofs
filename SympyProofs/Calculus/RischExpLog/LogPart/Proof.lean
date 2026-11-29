module

public import SympyProofs.Calculus.RischExpLog.LogPart.Program
public import SympyProofs.Calculus.RischExpLog.Hermite.Proof
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The logarithmic part is sound. In the model over an algebraically closed `k`, when the
constants of the field below are `k`, `logPart` gives

  `h = (h − L) + Σᵢ Σ_{Rᵢ(α) = 0} α Sᵢ(α)′ / Sᵢ(α)`,

with each `α` in `k` and each `Sᵢ(α)` nonzero. The sum over the roots is computed by
`sum_roots_eval_eq_coeff`: for a monic `P` that splits, `Σ_{P(α) = 0} c(α)` is the coefficient
of `X^{deg P − 1}` in `c P′ mod P`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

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

section Spec

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (w : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

/-- A polynomial in `z` over `K R (nc + n')`, in the model. -/
noncomputable def zVal {n' : ℕ} (S : DensePoly (K R (nc + n'))) : (Model k n')[X] :=
  (Bridge.toPolynomial S).map (K.val k)

/-- The roots of a polynomial in `z` over `F`, in the model of height `n`. -/
noncomputable def zRoots (P : DensePoly (K R (nc + n))) : Multiset (Model k n) :=
  ((Bridge.toPolynomial P).map (K.val k)).roots

/-- `Σ_{P(α) = 0} α S(α)′ / S(α)` in the model of height `n + 1`. -/
noncomputable def logSum (P : DensePoly (K R (nc + n))) (S : DensePoly (K R (nc + (n + 1)))) :
    Model k (n + 1) :=
  ((zRoots k P).map fun α => liftModel α *
    modelDer (fun i => K.val k (n := n + 1) (m.tower w i)) ((zVal k S).eval (liftModel α)) /
      (zVal k S).eval (liftModel α)).sum

variable [IsAlgClosed k]

/-- A monic polynomial over `F` with constant coefficients splits in the model, with its roots
in `k`. -/
theorem roots_of_const (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {P : DensePoly (K R (nc + n))} (hm : P.leadingCoeff = 1) (hc : ∀ j, K.der w (P.coeff j) = 0) :
    ((Bridge.toPolynomial P).map (K.val k)).Splits ∧
      ((Bridge.toPolynomial P).map (K.val k)).Monic ∧
      ∀ α ∈ zRoots k P, α ∈ Set.range (algebraMap k (Model k n)) := by
  have hmon : ((Bridge.toPolynomial P).map (K.val k)).Monic := by
    refine Monic.map _ ?_
    rw [Monic, Bridge.leadingCoeff_toPolynomial, hm]
  have hlifts : (Bridge.toPolynomial P).map (K.val k) ∈ lifts (algebraMap k (Model k n)) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_map, Bridge.coeff_toPolynomial]
    refine hk _ ?_
    rw [← K.val_der, hc, map_zero]
  obtain ⟨q, hq, -, -⟩ := lifts_and_degree_eq_and_monic hlifts hmon
  have hqs := IsAlgClosed.splits q
  refine ⟨hq ▸ hqs.map _, hmon, fun α hα => ?_⟩
  rw [zRoots, ← hq, hqs.roots_map_of_injective (algebraMap k (Model k n)).injective] at hα
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hα
  exact ⟨a, rfl⟩

omit [IsAlgClosed k] in
theorem toPolynomial_liftZ (P : DensePoly (K R (nc + n))) :
    Bridge.toPolynomial (liftZ P) = (Bridge.toPolynomial P).map K.liftHom := by
  rw [← Bridge.toPolynomial_ofCoeffs_map]
  rfl

omit [IsAlgClosed k] in
theorem zVal_liftZ (P : DensePoly (K R (nc + n))) :
    zVal k (n' := n + 1) (liftZ P) = ((Bridge.toPolynomial P).map (K.val k)).map liftModel := by
  rw [zVal, toPolynomial_liftZ, Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext x
  exact K.val_lift k x

omit [IsAlgClosed k] in
theorem zVal_derCoeffs {n' : ℕ} (v : Fin n' → K R (nc + n')) (S : DensePoly (K R (nc + n'))) :
    zVal k (DensePoly.ofCoeffs (S.toArray.map (K.der v))) =
      coeffDer (modelDer fun i => K.val k (v i)) (zVal k S) := by
  ext l
  rw [zVal, coeff_map, Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero _), coeff_coeffDer,
    zVal, coeff_map, K.val_der]

omit [IsAlgClosed k] in
theorem zVal_mul {n' : ℕ} (A B : DensePoly (K R (nc + n'))) : zVal k (A * B) = zVal k A
    * zVal k B := by
  rw [zVal, Bridge.toPolynomial_mul, Polynomial.map_mul, zVal, zVal]

omit [IsAlgClosed k] in
theorem zVal_mod {n' : ℕ} {A B : DensePoly (K R (nc + n'))} (hB : (Bridge.toPolynomial B).Monic) :
    zVal k (A % B) = zVal k A %ₘ zVal k B := by
  rw [zVal, Bridge.toPolynomial_mod, ← modByMonic_eq_mod _ hB, map_modByMonic _ hB, zVal, zVal]

omit [IsAlgClosed k] in
/-- What the checks of `logDeriv` give: an inverse of `S` modulo `P`, and the value. -/
theorem logDeriv_eq_some {P : DensePoly (K R (nc + n))} {S : DensePoly (K R (nc + (n + 1)))}
    {Li : K R (nc + (n + 1))} (h : logDeriv w m P S = some Li) :
    ∃ Sinv : DensePoly (K R (nc + (n + 1))), (S * Sinv) % liftZ P = 1 ∧
      Li = ((DensePoly.monomial 1 1 * DensePoly.ofCoeffs (S.toArray.map (K.der (m.tower w))) *
        Sinv * (liftZ P).derivative) % liftZ P).coeff (P.size - 2) := by
  unfold logDeriv at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i hinv
      simp only [Option.some.injEq] at h
      exact ⟨_, by simpa using hinv, h.symm⟩

omit [IsAlgClosed k] in
theorem zVal_monomial_one {n' : ℕ} : zVal k (DensePoly.monomial 1 (1 : K R (nc + n'))) = X := by
  rw [zVal, Bridge.toPolynomial_monomial, Polynomial.map_monomial, map_one,
    Polynomial.monomial_one_one_eq_X]

omit [IsAlgClosed k] in
theorem zVal_derivative {n' : ℕ} (A : DensePoly (K R (nc + n'))) :
    zVal k A.derivative = derivative (zVal k A) := by
  rw [zVal, Bridge.toPolynomial_derivative, ← Polynomial.derivative_map, zVal]

/-- The degree of a nonzero dense polynomial is its size minus one. -/
theorem natDegree_toPolynomial_eq {F : Type} [Field F] [DecidableEq F] {P : DensePoly F}
    (h : 0 < P.size) : (Bridge.toPolynomial P).natDegree = P.size - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Bridge.coeff_toPolynomial]
    exact DensePoly.coeff_eq_zero_of_size_le P (by exact_mod_cast (by omega : P.size ≤ j))
  · rw [Bridge.coeff_toPolynomial]
    exact DensePoly.coeff_last_ne_zero_of_pos_size P h

/-- The derivative of one log term: `L = Σ_{P(α) = 0} α S(α)′ / S(α)`, with each `S(α)`
nonzero. -/
theorem logDeriv_spec (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {P : DensePoly (K R (nc + n))} {S : DensePoly (K R (nc + (n + 1)))} {Li : K R (nc + (n + 1))}
    (h : logDeriv w m P S = some Li) (hm : P.leadingCoeff = 1)
    (hc : ∀ j, K.der w (P.coeff j) = 0) (hsize : 1 < P.size) :
    K.val k Li = logSum k w m P S ∧ ∀ α ∈ zRoots k P, (zVal k S).eval (liftModel α) ≠ 0 := by
  obtain ⟨hsplit, hmon, hroots⟩ := roots_of_const k w hk hm hc
  obtain ⟨Sinv, hinv, rfl⟩ := logDeriv_eq_some w m h
  have hPm : (Bridge.toPolynomial (liftZ P)).Monic := by
    rw [toPolynomial_liftZ]
    exact Monic.map _ (by rw [Monic, Bridge.leadingCoeff_toPolynomial, hm])
  have hPz := zVal_liftZ k P
  have hPzm : (zVal k (n' := n + 1) (liftZ P)).Monic := by rw [hPz]; exact hmon.map _
  have hPzs : (zVal k (n' := n + 1) (liftZ P)).Splits := by rw [hPz]; exact hsplit.map _
  have hPzroots : (zVal k (n' := n + 1) (liftZ P)).roots = (zRoots k P).map liftModel := by
    rw [hPz, zRoots, hsplit.roots_map_of_injective liftModel.injective]
  have hone : ∀ α ∈ zRoots k P,
      (zVal k S).eval (liftModel α) * (zVal k Sinv).eval (liftModel α) = 1 := by
    intro α hα
    have hβ : liftModel α ∈ (zVal k (n' := n + 1) (liftZ P)).roots := by
      rw [hPzroots]
      exact Multiset.mem_map_of_mem _ hα
    have hroot : (zVal k (n' := n + 1) (liftZ P)).eval (liftModel α) = 0 :=
        (mem_roots hPzm.ne_zero).mp hβ
    have hmod : Bridge.toPolynomial (S * Sinv) % Bridge.toPolynomial (liftZ P) = 1 := by
      rw [← Bridge.toPolynomial_mod, hinv, Bridge.toPolynomial_one]
    have hdm := EuclideanDomain.mod_add_div (Bridge.toPolynomial (S * Sinv))
      (Bridge.toPolynomial (liftZ P))
    rw [hmod] at hdm
    have h2 := congrArg (fun q => (q.map (K.val k)).eval (liftModel α)) hdm
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, eval_add, eval_one,
      eval_mul] at h2
    change 1 + (zVal k (n' := n + 1) (liftZ P)).eval _ * _ = (zVal k (S * Sinv)).eval _ at h2
    rw [hroot, zero_mul, add_zero, zVal_mul, eval_mul] at h2
    exact h2.symm
  refine ⟨?_, fun α hα h0 => by simpa [h0] using hone α hα⟩
  have hsz : (zVal k (n' := n + 1) (liftZ P)).natDegree - 1 = P.size - 2 := by
    rw [hPz, natDegree_map, natDegree_map, natDegree_toPolynomial_eq (by omega)]
    omega
  rw [← Bridge.coeff_toPolynomial, ← coeff_map, ← zVal, zVal_mod k (n' := n + 1) hPm, zVal_mul,
      zVal_mul,
    zVal_mul, zVal_monomial_one, zVal_derCoeffs, zVal_derivative, ← hsz,
    ← sum_roots_eval_eq_coeff hPzs hPzm, hPzroots, Multiset.map_map, logSum]
  congr 1
  refine Multiset.map_congr rfl fun α hα => ?_
  obtain ⟨a, rfl⟩ := hroots α hα
  have hconst : modelDer (fun i => K.val k (n := n + 1) (m.tower w i))
      (liftModel (algebraMap k (Model k n) a)) = 0 := by
    rw [liftModel_algebraMap_const, modelDer_const]
  have hS := hone _ hα
  simp only [Function.comp_apply, eval_mul, eval_X]
  rw [← der_eval_of_der_eq_zero _ _ hconst, eq_inv_of_mul_eq_one_right hS]
  ring

omit [IsAlgClosed k] in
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

omit [IsAlgClosed k] in
/-- A check that every coefficient passes is passed by the coefficient array. -/
theorem all_of_coeff {F : Type} [Zero F] [DecidableEq F] {P : DensePoly F} {f : F → Bool}
    (h : ∀ j, f (P.coeff j) = true) : P.toArray.all f = true := by
  rw [Array.all_eq_true]
  intro i hi
  have := h i
  rwa [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Option.getD_some] at this

/-- The log terms over the squarefree factors of `r`: the sum of their derivatives, with each
residue in `k` and each log argument nonzero there. -/
theorem logTerms_spec (hk : ConstantsAre k (modelDer fun i => K.val k (w i))) :
    ∀ (ps : List (DensePoly (K R (nc + n)) × DensePoly (DensePoly (K R (nc + n)))))
      (ts : List (DensePoly (K R (nc + n)) × DensePoly (K R (nc + (n + 1)))))
          (L : K R (nc + (n + 1))),
      logTerms w m ps = some (ts, L) →
        K.val k L = (ts.map fun t => logSum k w m t.1 t.2).sum ∧
        ∀ t ∈ ts, ∀ α ∈ zRoots k t.1, α ∈ Set.range (algebraMap k (Model k n)) ∧
          (zVal k (n' := n + 1) t.2).eval (liftModel α) ≠ 0 := by
  intro ps
  induction ps with
  | nil =>
    intro ts L h
    simp only [logTerms, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons pg ps ih =>
    obtain ⟨P, G⟩ := pg
    intro ts L h
    unfold logTerms at h
    split at h
    · exact absurd h (by simp)
    · rename_i ts₀ L₀ hrec
      obtain ⟨hL₀, hts₀⟩ := ih _ _ hrec
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hL₀, hts₀⟩
      · rename_i hsize
        split at h
        · exact absurd h (by simp)
        · rename_i hchk
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, not_not,
            Bool.not_eq_false] at hchk
          obtain ⟨hlc, hall⟩ := hchk
          have hc : ∀ j, K.der w ((DensePoly.scale P.leadingCoeff⁻¹ P).coeff j) = 0 := by
            intro j
            have := coeff_of_all hall (by simp [K.der_zero]) j
            simpa using this
          split at h
          · exact absurd h (by simp)
          · rename_i Li hLi
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hval, hne⟩ := logDeriv_spec k w m hk hLi hlc hc (by omega)
            refine ⟨?_, ?_⟩
            · rw [map_add, hL₀, hval, List.map_cons, List.sum_cons]
              exact add_comm _ _
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · intro α hα
                exact ⟨(roots_of_const k w hk hlc hc).2.2 α hα, hne α hα⟩
              · exact hts₀ t ht

/-- The logarithmic part from any `r` is sound: `h = (h − L) + L` with `h − L` a polynomial in
`θ`, and in the model `L = Σᵢ Σ_{Rᵢ(α) = 0} α Sᵢ(α)′ / Sᵢ(α)`, with each residue `α` in `k` and
each `Sᵢ(α)` nonzero. -/
theorem logPartWith_spec (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {a d r : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)}
    (h : logPartWith w m a d r = .found lp) :
    K.join a d = K.evalGen lp.poly + lp.deriv ∧
      K.val k (n := n + 1) lp.deriv = (lp.terms.map fun t => logSum k w m t.1 t.2).sum ∧
      ∀ t ∈ lp.terms, ∀ α ∈ zRoots k t.1, α ∈ Set.range (algebraMap k (Model k n)) ∧
        (zVal k (n' := n + 1) t.2).eval (liftModel α) ≠ 0 := by
  unfold logPartWith at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i ts L hterms
    split at h
    · rename_i hs
      simp only [LogOutcome.found.injEq] at h
      subst h
      obtain ⟨hval, hroots⟩ := logTerms_spec k w m hk _ _ _ hterms
      refine ⟨?_, hval, hroots⟩
      have hs1 : (K.split (K.join a d - L)).2 = 1 := by simpa using hs
      have hj := K.join_split (K.join a d - L)
      rw [K.join, hs1, K.evalGen_one, div_one] at hj
      dsimp only
      rw [hj]
      ring
    · exact absurd h (by simp)

/-- `logPartWith` finds a logarithmic part or fails. -/
theorem logPartWith_ne_nonconstant (a d r : DensePoly (K R (nc + n))) :
    logPartWith w m a d r ≠ .nonconstant := by
  unfold logPartWith
  dsimp only
  split
  · exact fun h => by cases h
  · split_ifs
    · exact fun h => by cases h
    · exact fun h => by cases h

/-- `logPart` is `logPartExact`, or the logarithmic part from the resultant at a point. -/
theorem logPart_eq (nc' : ℕ) (a d : DensePoly (K R (nc + n))) :
    logPart (nc := nc') w m a d = logPartExact w m a d ∨
      ∃ r lp, logPartWith w m a d r = .found lp ∧ logPart (nc := nc') w m a d = .found lp := by
  unfold logPart
  split_ifs
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rename_i r _
      split
      · rename_i lp hlp
        exact Or.inr ⟨r, lp, hlp, rfl⟩
      · exact Or.inl rfl

/-- A logarithmic part that `logPart` finds comes from `logPartWith`, or is `0` for `a = 0`. -/
theorem logPart_found_cases {nc' : ℕ} {a d : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)}
    (h : logPart (nc := nc') w m a d = .found lp) :
    (a = 0 ∧ lp = ⟨[], 0, 0⟩) ∨ ∃ r, logPartWith w m a d r = .found lp := by
  rcases logPart_eq w m nc' a d with he | ⟨r, lp', hlp', he⟩
  · rw [he] at h
    unfold logPartExact at h
    split at h
    · rename_i ha
      simp only [LogOutcome.found.injEq] at h
      exact Or.inl ⟨by simpa using ha, h.symm⟩
    · dsimp only at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · exact Or.inr ⟨_, h⟩
  · rw [he] at h
    obtain rfl := LogOutcome.found.inj h
    exact Or.inr ⟨r, hlp'⟩

/-- The logarithmic part is sound. `h = (h − L) + L` with `h − L` a polynomial in `θ`, and in
the model `L = Σᵢ Σ_{Rᵢ(α) = 0} α Sᵢ(α)′ / Sᵢ(α)`, with each residue `α` in `k` and each
`Sᵢ(α)` nonzero. -/
theorem logPart_spec (hk : ConstantsAre k (modelDer fun i => K.val k (w i))) {nc' : ℕ}
    {a d : DensePoly (K R (nc + n))} {lp : LogPart R (nc + n)}
    (h : logPart (nc := nc') w m a d = .found lp) :
    K.join a d = K.evalGen lp.poly + lp.deriv ∧
      K.val k (n := n + 1) lp.deriv = (lp.terms.map fun t => logSum k w m t.1 t.2).sum ∧
      ∀ t ∈ lp.terms, ∀ α ∈ zRoots k t.1, α ∈ Set.range (algebraMap k (Model k n)) ∧
        (zVal k (n' := n + 1) t.2).eval (liftModel α) ≠ 0 := by
  rcases logPart_found_cases w m h with ⟨rfl, rfl⟩ | ⟨r, hr⟩
  · refine ⟨?_, by simp, by simp⟩
    simp [K.join, K.evalGen_zero]
  · exact logPartWith_spec k w m hk hr

end Spec

end SympyProofs.Calculus.RischExpLog
