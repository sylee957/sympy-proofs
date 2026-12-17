module

public import SympyProofs.Calculus.RischExpLog.Hyperexp.Program
public import SympyProofs.Calculus.RischExpLog.Elementary.Proof
public import SympyProofs.Calculus.RischExpLog.Simple.Proof

/-! Integration at a hyperexponential step is sound: an elementary answer has passed the check of
its derivative, so it is a Liouville form of the integrand in the model. Nothing is assumed of
the level below.

It is complete when the level below meets its specification and `θ = exp u`, in an admissible
tower over an algebraically closed `k`. When the integrand has a Liouville form, so does the
Laurent polynomial `Σᵢ pᵢ θⁱ` left by Hermite reduction and the logarithmic part. By `Reduced/`,
each Risch equation `y′ + i w₀ y = pᵢ` with `i ≠ 0` has a solution, and `p₀` is `c w₀` plus a
Liouville form below, where `c w₀ = (c u)′` is a derivative. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial toPolynomial toPolynomial_monomial)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {nc n : ℕ}

/-- An elementary answer at a hyperexponential step has passed the check of its derivative. -/
theorem integrateHexp_sound {B : Below nc (nc + n)} {v : Fin n → K (nc + n)} {w₀ : K (nc + n)}
    {f : K (nc + (n + 1))} {e : Elementary (nc + (n + 1))}
        (h : integrateHexp B v w₀ f = .elementary e) :
    e.deriv (K.der ((Monomial.hexp w₀).tower v)) = some f := by
  unfold integrateHexp at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · dsimp only at h
      split at h
      · split at h
        · rename_i hchk
          simp only [Result.elementary.injEq] at h
          subst h
          simpa using hchk
        · exact absurd h (by simp)
      · exact absurd h (by simp)

/-- An elementary answer at a hyperexponential step is a Liouville form of the integrand, in the
model over an algebraically closed `k` whose constants are `k`. -/
theorem integrateHexp_hasLiouvilleForm (k : Type) [Field k] [IsAlgClosed k] [Algebra (K nc) k]
    [AlphaFits pα nc]
    {B : Below nc (nc + n)} {v : Fin n → K (nc + n)} {w₀ : K (nc + n)}
        {f : K (nc + (n + 1))}
    {e : Elementary (nc + (n + 1))}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (h : integrateHexp B v w₀ f = .elementary e) :
    HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i))
        (K.val k f) :=
  Elementary.hasLiouvilleForm k _ hk (integrateHexp_sound h)

section Complete

open Polynomial

/-- A generator other than `α` is not `0`. -/
theorem K.gen_ne_zero {N : ℕ} (i : Fin N) (hi : isAlphaVar pα i = false) :
    (K.gen i : K N) ≠ 0 := by
  rw [K.gen, Ne, K.ofPoly_eq_zero, Poly.val_eq_zero, Poly.X, HexMvPolyTheory.toMvPolynomial_X,
    repEval_X_of_not i hi]
  exact MvPolynomial.X_ne_zero i

variable [AlphaFits pα nc]

/-- The derivative of a power of a hyperexponential `θ`: `(θⁱ)′ = i w₀ θⁱ`. -/
theorem der_hexp_zpow (v : Fin n → K (nc + n)) (w₀ : K (nc + n)) (i : ℤ) :
    K.der ((Monomial.hexp w₀).tower v) (K.gen 0 ^ i) =
      (i : K (nc + (n + 1))) * K.lift w₀ * K.gen 0 ^ i := by
  have hθ : K.der ((Monomial.hexp w₀).tower v) (K.gen 0) = K.lift w₀ * K.gen 0 := by
    rw [K.der_gen_zero, Monomial.tower_zero, Monomial.deriv, K.evalGen_monomial, pow_one]
  rw [← K.derivation_apply, Derivation.leibniz_zpow, K.derivation_apply, hθ, zsmul_eq_mul,
    smul_eq_mul, zpow_sub_one₀ (K.gen_ne_zero 0 (isAlphaVar_of_lt _ (by simp)))]
  field_simp [K.gen_ne_zero (N := nc + (n + 1)) 0 (isAlphaVar_of_lt _ (by simp))]

/-- A list sum over `List.range` is the sum over `Finset.range`. -/
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- The Laurent terms `(i, pᵢ)` are the Laurent polynomial `p + s / θᵏ` without its constant
term. -/
theorem laurentTerms_sum (p s : DensePoly (K (nc + n))) (e : ℕ) (hs : s.size ≤ e) :
    ((laurentTerms p s e).map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum =
      K.evalGen p - K.lift (p.coeff 0) + K.join s (DensePoly.monomial e 1) := by
  have hfilter : ∀ l : List (ℤ × K (nc + n)),
      ((l.filter (·.2 != 0)).map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum =
        (l.map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      by_cases ht : t.2 = 0
      · rw [List.filter_cons_of_neg (by simp [ht]), ih, List.map_cons, List.sum_cons, ht,
          ← K.liftHom_apply, map_zero, zero_mul, zero_add]
      · rw [List.filter_cons_of_pos (by simp [ht]), List.map_cons, List.map_cons, List.sum_cons,
          List.sum_cons, ih]
  have h0 : (K.gen 0 : K (nc + (n + 1))) ≠ 0 := K.gen_ne_zero 0 (isAlphaVar_of_lt _ (by simp))
  unfold laurentTerms
  rw [hfilter, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · -- the positive powers
    rw [K.evalGen_eq_sum]
    rcases Nat.eq_zero_or_pos p.size with hp | hp
    · rw [hp, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
      change _ = _ - K.lift 0
      simp [← K.liftHom_apply]
    · obtain ⟨N, hN⟩ : ∃ N, p.size = N + 1 := ⟨p.size - 1, by omega⟩
      rw [hN, List.range_succ_eq_map, List.filter_cons_of_neg (by simp),
        List.filter_eq_self.mpr (fun i hi => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
          simp),
        List.map_map, list_sum_range, Finset.sum_range_succ']
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_zero, mul_one]
      rw [add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_natCast]
  · -- the negative powers
    rw [list_sum_range]
    simp only [Function.comp_apply, zpow_sub₀ h0, zpow_natCast, K.join, K.evalGen_monomial,
      ← K.liftHom_apply, map_one, one_mul, ← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    rw [K.evalGen_eq_sum]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hs) fun j _ hj => ?_).symm
    rw [Finset.mem_range, not_lt] at hj
    rw [DensePoly.coeff_eq_zero_of_size_le s hj]
    change K.liftHom 0 * _ = 0
    rw [map_zero, zero_mul]

variable (k : Type) [Field k] [Algebra (K nc) k] {B : Below nc (nc + n)}
    {v : Fin n → K (nc + n)}
  {w₀ : K (nc + n)}

/-- The Laurent part is integrated term by term when each Risch equation has a solution. -/
theorem laurentIntegrate_spec (hB : B.Spec k v) :
    ∀ ts : List (ℤ × K (nc + n)),
      (∀ t ∈ ts, ∃ y : Model k n, modelDer (fun i => K.val k (v i)) y +
        K.val k ((t.1 : K (nc + n)) * w₀) * y = K.val k t.2) →
      ∃ Y, laurentIntegrate B w₀ ts = some Y ∧
        K.der ((Monomial.hexp w₀).tower v) Y =
          (ts.map fun t => K.lift t.2 * (K.gen 0 : K (nc + (n + 1))) ^ t.1).sum := by
  intro ts
  induction ts with
  | nil => intro _; exact ⟨0, rfl, by simp [K.der_zero]⟩
  | cons t ts ih =>
    intro h
    obtain ⟨Y₀, hY₀, hdY₀⟩ := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    obtain ⟨y₀, hy₀⟩ := h t List.mem_cons_self
    obtain ⟨i, a⟩ := t
    cases hr : B.risch ((i : K (nc + n)) * w₀) a with
    | none => exact absurd hy₀ (hB.risch_complete hr y₀)
    | some y =>
      have hy := hB.risch_sound hr
      refine ⟨K.lift y * K.gen 0 ^ i + Y₀, ?_, ?_⟩
      · simp only [laurentIntegrate, hr, hY₀]
      · rw [K.der_add, K.der_mul, K.der_tower_lift, der_hexp_zpow, hdY₀, List.map_cons,
          List.sum_cons, ← hy]
        simp only [← K.liftHom_apply, map_add, map_mul, map_intCast]
        ring

variable [IsAlgClosed k]

/-- Integration at a hyperexponential step is complete: in an admissible tower over an
algebraically closed `k`, with the level below meeting its specification and `θ = exp u`, an
integrand with a Liouville form has an elementary answer. -/
theorem integrateHexp_complete (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hw : ∃ u : K (nc + n), K.der v u = w₀) {f : K (nc + (n + 1))}
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i))
      (K.val k f)) :
    ∃ e, integrateHexp B v w₀ f = .elementary e := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  obtain ⟨hr, hh⟩ := hermiteReduce_isSome_of_admissible v (.hexp w₀) k hk f
  obtain ⟨lp, hlp⟩ := logPart_found k v (.hexp w₀) hk (nc' := nc) hh hf
  obtain ⟨hfeq, -, -, -, -⟩ := hermiteReduce_spec v (.hexp w₀) hh
  obtain ⟨hjoin, -, -⟩ :=
    logPart_spec k v (.hexp w₀) (constantsAre_of_admissible v (.hexp w₀) k hk) hlp
  have hsp := hermiteReduce_special_size v (.hexp w₀) hh
  have hfp : f = K.der ((Monomial.hexp w₀).tower v) hr.g +
      (K.evalGen (hr.poly + lp.poly) + K.join hr.special (DensePoly.monomial hr.k 1)) +
        lp.deriv := by
    rw [hfeq, hjoin, K.evalGen_add]
    ring
  have hLF : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1)
      ((Monomial.hexp w₀).tower v i))
      (K.val k (n := n + 1) (K.evalGen (hr.poly + lp.poly) +
        K.join hr.special (DensePoly.monomial hr.k 1))) := by
    have e : K.evalGen (hr.poly + lp.poly) + K.join hr.special (DensePoly.monomial hr.k 1) =
        f - K.der ((Monomial.hexp w₀).tower v) hr.g - lp.deriv := by
      rw [hfp]
      ring
    rw [e, map_sub, map_sub, K.val_der]
    exact (hf.sub (HasLiouvilleForm.der _)).sub (logPart_hasLiouvilleForm k v (.hexp w₀) hk hlp)
  simp only [integrateHexp, hh, hlp]
  generalize hr.poly + lp.poly = p at hfp hLF ⊢
  -- in the model, the Laurent polynomial is `s / θᵏ`
  have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
  have ht : (toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
      C (K.val k w₀) * X := by
    rw [Monomial.deriv, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
  rw [ht] at hc
  have hmono : (toPolynomial (DensePoly.monomial hr.k (1 : K (nc + n)))).map (K.val k) =
      X ^ hr.k := by
    rw [toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul,
      Polynomial.map_pow, Polynomial.map_X]
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have e : K.val k (n := n + 1) (K.evalGen p + K.join hr.special (DensePoly.monomial hr.k 1)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
          ((toPolynomial p).map (K.val k) * X ^ hr.k +
            (toPolynomial hr.special).map (K.val k)) /
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ hr.k := by
    rw [map_add, K.join, map_div₀, K.val_evalGen, K.val_evalGen, K.val_evalGen, hmono, map_add,
      map_mul, map_pow]
    field_simp
  rw [e, modelDer_tower, ht] at hLF
  obtain ⟨hcoef, c, hcD, hcLF⟩ := hexp_coeff hc hLF
  have hsF : ∀ i, ((toPolynomial p).map (K.val k) * X ^ hr.k +
      (toPolynomial hr.special).map (K.val k)).coeff i =
        (if hr.k ≤ i then K.val k (p.coeff (i - hr.k)) else 0) +
          K.val k (hr.special.coeff i) := fun i => by
    rw [Polynomial.coeff_add, coeff_mul_X_pow', coeff_map, coeff_map, coeff_toPolynomial,
      coeff_toPolynomial]
  have hsp0 : ∀ i, hr.k ≤ i → K.val k (hr.special.coeff i) = 0 := fun i hi => by
    rw [DensePoly.coeff_eq_zero_of_size_le _ (by omega)]
    exact map_zero _
  -- the Risch equations of the Laurent terms have solutions
  have hterms : ∀ t ∈ laurentTerms p hr.special hr.k, ∃ y : Model k n,
      modelDer (fun i => K.val k (v i)) y + K.val k ((t.1 : K (nc + n)) * w₀) * y =
        K.val k t.2 := by
    intro t ht
    unfold laurentTerms at ht
    obtain ⟨ht, -⟩ := List.mem_filter.mp ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      obtain ⟨-, hi0⟩ := List.mem_filter.mp hi
      have hi0 : i ≠ 0 := by simpa using hi0
      obtain ⟨y, hy⟩ := hcoef (i + hr.k) (by omega)
      refine ⟨y, ?_⟩
      rw [hsF, ite_eq_left (by omega : hr.k ≤ i + hr.k), Nat.add_sub_cancel,
        hsp0 _ (by omega), add_zero] at hy
      rw [map_mul, map_intCast]
      convert hy using 3
      push_cast
      ring
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hj
      obtain ⟨y, hy⟩ := hcoef j (by omega)
      refine ⟨y, ?_⟩
      rw [hsF, ite_eq_right (by omega : ¬ hr.k ≤ j), zero_add] at hy
      rw [map_mul, map_intCast]
      exact hy
  obtain ⟨Y, hY, hdY⟩ := laurentIntegrate_spec k hB _ hterms
  -- the constant term has a Liouville form below
  have hLF0 : HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k (p.coeff 0)) := by
    obtain ⟨u, hu⟩ := hw
    have e1 : ((toPolynomial p).map (K.val k) * X ^ hr.k +
        (toPolynomial hr.special).map (K.val k)).coeff hr.k = K.val k (p.coeff 0) := by
      rw [hsF, ite_eq_left le_rfl, Nat.sub_self, hsp0 _ le_rfl, add_zero]
    have e2 : c * K.val k w₀ = modelDer (fun i => K.val k (v i)) (c * K.val k u) := by
      rw [Derivation.leibniz, hcD, smul_zero, add_zero, smul_eq_mul, ← K.val_der, hu]
    have h2 := hcLF.add (HasLiouvilleForm.der (D := modelDer fun i => K.val k (v i))
      (c * K.val k u))
    rwa [← e2, sub_add_cancel, e1] at h2
  cases hint : B.integrate (p.coeff 0) with
  | nonelementary => exact absurd hLF0 (hB.integrate_complete hint)
  | elementary e₀ =>
    have hcheck := Elementary.deriv_assemble k v (.hexp w₀) hk hlp (hB.integrate_sound hint)
      (hr.g + Y)
    have hfinal : K.der ((Monomial.hexp w₀).tower v) (hr.g + Y) + lp.deriv +
        K.lift (p.coeff 0) = f := by
      rw [K.der_add, hdY, laurentTerms_sum p hr.special hr.k hsp, hfp]
      ring
    rw [hfinal] at hcheck
    refine ⟨⟨hr.g + Y + K.lift e₀.rational,
      lp.terms.map (fun t => (liftZ t.1, t.2)) ++ e₀.lift.logs⟩, ?_⟩
    simp only [hY, hcheck, beq_self_eq_true, ↓reduceIte]

/-- At a hyperexponential step, `nonelementary` means that the integrand has no Liouville
form. -/
theorem integrateHexp_nonelementary (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (hw : ∃ u : K (nc + n), K.der v u = w₀) {f : K (nc + (n + 1))}
    (h : integrateHexp B v w₀ f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i))
      (K.val k f) := fun hf => by
  obtain ⟨e, he⟩ := integrateHexp_complete k hB hk hw hf
  rw [he] at h
  exact absurd h (by simp)

end Complete

end SympyProofs.Calculus.RischExpLog
