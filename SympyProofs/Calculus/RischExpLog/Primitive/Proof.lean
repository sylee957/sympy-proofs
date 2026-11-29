module

public import SympyProofs.Calculus.RischExpLog.Primitive.Program
public import SympyProofs.Calculus.RischExpLog.Elementary.Proof
public import SympyProofs.Calculus.RischExpLog.Simple.Proof

/-! Integration at a primitive step is sound: an elementary answer has passed the check of its
derivative, so it is a Liouville form of the integrand in the model. Nothing is assumed of the
level below.

It is complete when the level below meets its specification and `θ` is `x` over the constants or
a logarithm, in an admissible tower over an algebraically closed `k`. When the integrand has a
Liouville form, so does the polynomial part `p` left by Hermite reduction and the logarithmic
part. By `Reduced/`, its top coefficient is `D b + c w₀` with `c` a constant, so limited
integration below succeeds, and the constant left is `c w₀` plus a Liouville form below: over the
constants it is `c w₀` itself, and for a logarithm `c w₀` is a logarithmic derivative. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- An elementary answer at a primitive step has passed the check of its derivative. -/
theorem integratePrim_sound {B : Below R nc (nc + n)} {v : Fin n → K R (nc + n)} {w₀ : K R (nc + n)}
    {f : K R (nc + (n + 1))} {e : Elementary R (nc + (n + 1))}
        (h : integratePrim B v w₀ f = .elementary e) :
    e.deriv (K.der ((Monomial.prim w₀).tower v)) = some f := by
  unfold integratePrim at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · dsimp only at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · rename_i hchk
          simp only [Result.elementary.injEq] at h
          subst h
          simpa using hchk
        · exact absurd h (by simp)

/-- An elementary answer at a primitive step is a Liouville form of the integrand, in the model
over an algebraically closed `k` whose constants are `k`. -/
theorem integratePrim_hasLiouvilleForm (k : Type) [Field k] [IsAlgClosed k] [Algebra (K R nc) k]
    {B : Below R nc (nc + n)} {v : Fin n → K R (nc + n)} {w₀ : K R (nc + n)}
        {f : K R (nc + (n + 1))}
    {e : Elementary R (nc + (n + 1))}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (h : integratePrim B v w₀ f = .elementary e) :
    HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
        (K.val k f) :=
  Elementary.hasLiouvilleForm k _ hk (integratePrim_sound h)

section Complete

open Polynomial

variable (k : Type) [Field k] [Algebra (K R nc) k] {B : Below R nc (nc + n)}
    {v : Fin n → K R (nc + n)}
  {w₀ : K R (nc + n)}

omit [Algebra (K R nc) k] in
/-- The coefficients of `polyD` for a primitive `θ`. -/
theorem coeff_polyD_prim (v : Fin n → K R (nc + n)) (w₀ : K R (nc + n))
    (q : DensePoly (K R (nc + n))) (i : ℕ) :
    (polyD v (.prim w₀) q).coeff i =
      K.der v (q.coeff i) + q.coeff (i + 1) * ((i + 1 : ℕ) : K R (nc + n)) * w₀ := by
  rw [← Bridge.coeff_toPolynomial, polyD, Bridge.toPolynomial_add, Bridge.toPolynomial_mul,
    Bridge.toPolynomial_derivative, Monomial.deriv, Bridge.toPolynomial_C, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_derivative,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero v), Bridge.coeff_toPolynomial,
    Bridge.coeff_toPolynomial]
  push_cast
  ring

omit [Algebra (K R nc) k] in
/-- A polynomial of size at most `1` is a constant. -/
theorem evalGen_of_size_le_one {p : DensePoly (K R (nc + n))} (h : p.size ≤ 1) :
    K.evalGen p = K.lift (p.coeff 0) := by
  unfold K.evalGen
  rcases Nat.lt_or_ge p.size 1 with h0 | h1
  · have hs : p.size = 0 := by omega
    rw [hs, Finset.sum_range_zero, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    exact (map_zero K.liftHom).symm
  · have hs : p.size = 1 := by omega
    rw [hs, Finset.sum_range_one, pow_zero, mul_one]

variable [IsAlgClosed k] [CharZero R]

omit [IsAlgClosed k] in
/-- The polynomial part for a primitive `θ` is integrated when it has a Liouville form: with `q'`
integrated in `θ` and `g₀` integrated below by `e₀`, `p + D q = D q' + g₀`. -/
theorem primPoly_spec (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (hw : n = 0 ∨ ∃ a : K R (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a) :
    ∀ (j : ℕ) (p q : DensePoly (K R (nc + n))), p.size ≤ j + 1 →
      HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
        (K.val k (n := n + 1) (K.evalGen p)) →
      ∃ (q' : DensePoly (K R (nc + n))) (e₀ : Elementary R (nc + n)) (g₀ : K R (nc + n)),
        primPoly B v w₀ j p q = some (q', e₀) ∧ e₀.deriv (K.der v) = some g₀ ∧
        K.evalGen p + K.der ((Monomial.prim w₀).tower v) (K.evalGen q) =
          K.der ((Monomial.prim w₀).tower v) (K.evalGen q') + K.lift g₀ := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hc := noNewConstants_of_admissible v (.prim w₀) k hk
  have ht : (Bridge.toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
    rw [Monomial.deriv, Bridge.toPolynomial_C, Polynomial.map_C]
  rw [ht] at hc
  have hform : ∀ p : DensePoly (K R (nc + n)),
      HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
        (K.val k (n := n + 1) (K.evalGen p)) →
      HasLiouvilleForm (stepDer (modelDer fun i => K.val k (v i))
          (algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k w₀))))
        (algebraMap (Model k n)[X] (Model k (n + 1)) ((Bridge.toPolynomial p).map (K.val k))) := by
    intro p h
    rwa [modelDer_tower, ht, K.val_evalGen] at h
  have hθ : K.der ((Monomial.prim w₀).tower v) (K.gen 0) = K.lift w₀ := by
    rw [K.der_gen_zero, Monomial.tower, Fin.cons_zero, Monomial.deriv, K.evalGen_C]
  have hdeg : ∀ (p : DensePoly (K R (nc + n))) (j : ℕ), p.size ≤ j + 1 →
      ((Bridge.toPolynomial p).map (K.val k)).natDegree ≤ j := fun p j hp => by
    rw [natDegree_map, Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    omega
  intro j
  induction j with
  | zero =>
    intro p q hp hLF
    have hp0 : K.evalGen p = K.lift (p.coeff 0) := evalGen_of_size_le_one hp
    obtain ⟨-, h0⟩ := prim_coeff hc (hform p hLF) (hdeg p 0 hp)
    obtain ⟨c, hcD, hcLF⟩ := h0 rfl
    rw [coeff_map, Bridge.coeff_toPolynomial] at hcLF
    cases hli : B.limitedIntegrate (p.coeff 0) w₀ with
    | some bc =>
      obtain ⟨b, c'⟩ := bc
      obtain ⟨hab, hc'⟩ := hB.limitedIntegrate_sound hli
      refine ⟨q + DensePoly.C b + DensePoly.monomial 1 c', ⟨0, []⟩, 0, ?_,
        Elementary.deriv_zero v, ?_⟩
      · simp only [primPoly, hli]
      · rw [K.evalGen_add, K.evalGen_add, K.evalGen_C, K.evalGen_monomial, pow_one, K.der_add,
          K.der_add, K.der_mul, K.der_tower_lift, K.der_tower_lift, hθ, hc', hp0, hab]
        simp only [← K.liftHom_apply, map_add, map_mul, map_zero]
        ring
    | none =>
      have hLFp : HasLiouvilleForm (modelDer fun i => K.val k (v i)) (K.val k (p.coeff 0)) := by
        rcases hw with rfl | ⟨a, ha, hda⟩
        · exfalso
          have h1 := hcLF.eq_zero (modelDer_height_zero _)
          refine hB.limitedIntegrate_complete hli 0 c hcD ?_
          rw [map_zero, zero_add]
          exact sub_eq_zero.mp h1
        · have hva : K.val k a ≠ 0 := (_root_.map_ne_zero _).mpr ha
          have hca : c * K.val k w₀ =
              c * (modelDer (fun i => K.val k (v i)) (K.val k a) / K.val k a) := by
            rw [← K.val_der, hda, map_mul, mul_div_cancel_right₀ _ hva]
          have h2 := hcLF.add (hca ▸ HasLiouvilleForm.log hcD)
          rwa [sub_add_cancel] at h2
      cases hint : B.integrate (p.coeff 0) with
      | elementary e =>
        refine ⟨q, e, p.coeff 0, ?_, hB.integrate_sound hint, ?_⟩
        · simp only [primPoly, hli, hint]
        · rw [hp0]
          exact add_comm _ _
      | nonelementary => exact absurd hLFp (hB.integrate_complete hint)
  | succ j ih =>
    intro p q hp hLF
    obtain ⟨h1, -⟩ := prim_coeff hc (hform p hLF) (hdeg p (j + 1) hp)
    obtain ⟨b, c, hcD, hbc⟩ := h1 (by omega)
    rw [coeff_map, Bridge.coeff_toPolynomial] at hbc
    cases hli : B.limitedIntegrate (p.coeff (j + 1)) w₀ with
    | none => exact absurd hbc (hB.limitedIntegrate_complete hli b c hcD)
    | some bc =>
      obtain ⟨b', c'⟩ := bc
      obtain ⟨hab, hc'⟩ := hB.limitedIntegrate_sound hli
      have hn0 : ((j + 2 : ℕ) : K R (nc + n)) ≠ 0 := K.natCast_ne_zero (by omega)
      have hdiv : K.der v (c' / ((j + 2 : ℕ) : K R (nc + n))) = 0 := by
        rw [← K.derivation_apply, Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _),
          K.derivation_apply, hc', smul_zero]
      set q₀ := DensePoly.monomial (j + 2) (c' / ((j + 2 : ℕ) : K R (nc + n))) +
        DensePoly.monomial (j + 1) b' with hq₀
      have hq₀c : ∀ i, q₀.coeff i = (if j + 2 = i then c' / ((j + 2 : ℕ) : K R (nc + n)) else 0) +
          if j + 1 = i then b' else 0 := fun i => by
        rw [hq₀, ← Bridge.coeff_toPolynomial, Bridge.toPolynomial_add,
          Bridge.toPolynomial_monomial, Bridge.toPolynomial_monomial, Polynomial.coeff_add,
          coeff_monomial_apply, coeff_monomial_apply]
      have hp' : (p - polyD v (.prim w₀) q₀).size ≤ j + 1 := by
        refine size_le_of_coeff_eq_zero fun i hi => ?_
        change _ = (0 : K R (nc + n))
        rw [← Bridge.coeff_toPolynomial, Bridge.toPolynomial_sub, Polynomial.coeff_sub,
          Bridge.coeff_toPolynomial, Bridge.coeff_toPolynomial, coeff_polyD_prim, hq₀c, hq₀c]
        rcases Nat.lt_or_ge i (j + 2) with hlt | hge
        · have hi' : i = j + 1 := by omega
          subst hi'
          simp only [show ¬ (j + 2 = j + 1) from by omega, ite_true, ite_false, zero_add,
            add_zero, show j + 1 + 1 = j + 2 from rfl, show ¬ (j + 1 = j + 2) from by omega]
          rw [div_mul_cancel₀ _ hn0, hab]
          ring
        · rw [DensePoly.coeff_eq_zero_of_size_le p (by omega)]
          rcases Nat.lt_or_ge i (j + 3) with hlt' | hge'
          · have hi' : i = j + 2 := by omega
            subst hi'
            simp only [ite_true, show ¬ (j + 1 = j + 2) from by omega, ite_false, add_zero,
              show ¬ (j + 2 = j + 2 + 1) from by omega, show ¬ (j + 1 = j + 2 + 1) from by omega,
              zero_mul, hdiv]
            exact sub_zero _
          · simp only [show ¬ (j + 2 = i) from by omega, show ¬ (j + 1 = i) from by omega,
              show ¬ (j + 2 = i + 1) from by omega, show ¬ (j + 1 = i + 1) from by omega,
              ite_false, add_zero, zero_mul, K.der_zero]
            exact sub_zero _
      have hLF' : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1)
          ((Monomial.prim w₀).tower v i))
          (K.val k (n := n + 1) (K.evalGen (p - polyD v (.prim w₀) q₀))) := by
        rw [K.evalGen_sub, ← K.der_evalGen, map_sub, K.val_der]
        exact hLF.sub (HasLiouvilleForm.der _)
      obtain ⟨q', e₀, g₀, hrec, he₀, hid⟩ := ih _ (q + q₀) hp' hLF'
      refine ⟨q', e₀, g₀, ?_, he₀, ?_⟩
      · simp only [primPoly, hli]
        exact hrec
      · have e1 : K.evalGen (p - polyD v (.prim w₀) q₀) =
            K.evalGen p - K.der ((Monomial.prim w₀).tower v) (K.evalGen q₀) := by
          rw [K.evalGen_sub, K.der_evalGen]
        have e2 : K.der ((Monomial.prim w₀).tower v) (K.evalGen (q + q₀)) =
            K.der ((Monomial.prim w₀).tower v) (K.evalGen q) +
              K.der ((Monomial.prim w₀).tower v) (K.evalGen q₀) := by
          rw [K.evalGen_add, K.der_add]
        rw [e1, e2] at hid
        linear_combination hid

/-- Integration at a primitive step is complete: in an admissible tower over an algebraically
closed `k`, with the level below meeting its specification and `θ` either `x` over the constants
or a logarithm `θ′ = a′ / a`, an integrand with a Liouville form has an elementary answer. -/
theorem integratePrim_complete (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (hw : n = 0 ∨ ∃ a : K R (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a) {f : K R (nc + (n + 1))}
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
      (K.val k f)) :
    ∃ e, integratePrim B v w₀ f = .elementary e := by
  obtain ⟨hr, hh⟩ := hermiteReduce_isSome_of_admissible v (.prim w₀) k hk f
  obtain ⟨lp, hlp⟩ := logPart_found k v (.prim w₀) hk (nc' := nc) hh hf
  obtain ⟨hfeq, -, -, -, -⟩ := hermiteReduce_spec v (.prim w₀) hh
  obtain ⟨hjoin, -, -⟩ :=
    logPart_spec k v (.prim w₀) (constantsAre_of_admissible v (.prim w₀) k hk) hlp
  have hsp : hr.special = 0 := by
    have := hermiteReduce_special_size v (.prim w₀) hh
    rw [hermiteReduce_k_prim v hh] at this
    exact (DensePoly.size_eq_zero_iff _).mp (by omega)
  have hfp : f = K.der ((Monomial.prim w₀).tower v) hr.g + K.evalGen (hr.poly + lp.poly) +
      lp.deriv := by
    rw [hfeq, hjoin, hsp, K.join, K.evalGen_zero, zero_div, add_zero, K.evalGen_add]
    ring
  have hLFp : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1)
      ((Monomial.prim w₀).tower v i))
      (K.val k (n := n + 1) (K.evalGen (hr.poly + lp.poly))) := by
    have e : K.evalGen (hr.poly + lp.poly) =
        f - K.der ((Monomial.prim w₀).tower v) hr.g - lp.deriv := by
      rw [hfp]
      ring
    rw [e, map_sub, map_sub, K.val_der]
    exact (hf.sub (HasLiouvilleForm.der _)).sub (logPart_hasLiouvilleForm k v (.prim w₀) hk hlp)
  obtain ⟨q, e₀, g₀, hpp, he₀, hid⟩ := primPoly_spec k hB hk hw
    ((hr.poly + lp.poly).size - 1) (hr.poly + lp.poly) 0 (by omega) hLFp
  rw [K.evalGen_zero, K.der_zero, add_zero] at hid
  have hcheck := Elementary.deriv_assemble k v (.prim w₀) hk hlp he₀ (hr.g + K.evalGen q)
  have hfinal : K.der ((Monomial.prim w₀).tower v) (hr.g + K.evalGen q) + lp.deriv +
      K.lift g₀ = f := by
    rw [hfp, hid, K.der_add]
    ring
  rw [hfinal] at hcheck
  refine ⟨⟨hr.g + K.evalGen q + K.lift e₀.rational,
    lp.terms.map (fun t => (liftZ t.1, t.2)) ++ e₀.lift.logs⟩, ?_⟩
  simp only [integratePrim, hh, hlp, hpp, hcheck, beq_self_eq_true, ↓reduceIte]

/-- At a primitive step, `nonelementary` means that the integrand has no Liouville form. -/
theorem integratePrim_nonelementary (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (hw : n = 0 ∨ ∃ a : K R (nc + n), a ≠ 0 ∧ K.der v a = w₀ * a) {f : K R (nc + (n + 1))}
    (h : integratePrim B v w₀ f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i))
      (K.val k f) := fun hf => by
  obtain ⟨e, he⟩ := integratePrim_complete k hB hk hw hf
  rw [he] at h
  exact absurd h (by simp)

end Complete

end SympyProofs.Calculus.RischExpLog
