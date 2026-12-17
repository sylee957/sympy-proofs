module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Tower.Proof

/-! Values of the elements of `K` at a point of `ℂ`, through ring maps and the derivation.

* **Polynomials.** `mvK` sends Mathlib's polynomials over `ℤ` into `K`, with `Xᵢ` the generator
  `i`, and `K.ofPoly p` is `mvK` of `p` in Mathlib's terms (`mvK_toMv`). So a ring map of `K`
  that sends generators to generators keeps values (`HasValue.map`), as `lift` and `ofBase` do.
* **Derivatives** (`HasValue.hasDerivAt`). Along a path `γ` of points, with derivative `γ'`, let
  the derivative `K.der v (gen i)` of each generator have the value `γ' i` at `γ t`. If `y` has
  the value `φ s` at `γ s` for every `s` near `t`, then `K.der v y` has the value `φ' t`: the
  chain rule on polynomials, and the quotient rule. An element with a value at `γ t` has values
  near `t`, so its value `valueAt` along the path has the value of `K.der v y` as its derivative
  (`HasValue.hasDerivAt_valueAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Maps

variable {m m' : ℕ}

/-- Mathlib's polynomials over `ℤ` in `K m`, with `Xᵢ` the generator `i`. -/
noncomputable def mvK : MvPolynomial (Fin m) ℤ →+* K m :=
  MvPolynomial.eval₂Hom (Int.castRingHom (K m)) K.gen

theorem mvK_X (i : Fin m) : mvK (MvPolynomial.X i) = K.gen i := by
  simp [mvK]

/-- `K.ofPoly p` is `mvK` of `p` in Mathlib's terms. -/
theorem mvK_toMv (p : Poly m) : mvK (HexMvPolyTheory.toMvPolynomial p) = K.ofPoly p := by
  suffices h : ∀ P : MvPolynomial (Fin m) ℤ, ∀ p : Poly m,
      HexMvPolyTheory.toMvPolynomial p = P → mvK P = K.ofPoly p from h _ p rfl
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro p hp
    have : p = (c : Poly m) := HexMvPolyTheory.toMvPolynomial_injective (by simp [hp])
    subst this
    rw [← K.ofPolyHom_apply, map_intCast]
    simp [mvK]
  | add P Q hP hQ =>
    intro p hp
    obtain ⟨p₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
    obtain ⟨q₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) Q
    have : p = p₁ + q₁ := HexMvPolyTheory.toMvPolynomial_injective (by simp [hp])
    subst this
    rw [map_add, hP p₁ rfl, hQ q₁ rfl, K.ofPoly_add]
  | mul_X P i hP =>
    intro p hp
    obtain ⟨p₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
    have : p = p₁ * Poly.X i := HexMvPolyTheory.toMvPolynomial_injective (by simp [hp, Poly.X])
    subst this
    rw [map_mul, hP p₁ rfl, K.ofPoly_mul, mvK_X]
    rw [K.gen_eq_ofPoly]

/-- A ring map of `K` that sends each generator `i` to the generator `σ i` keeps values, at
points `v'` with `v' (σ i) = v i`. -/
theorem HasValue.map {v : Fin m → ℂ} {v' : Fin m' → ℂ} (φ : K m →+* K m') (σ : Fin m → Fin m')
    (hφ : ∀ i, φ (K.gen i) = K.gen (σ i)) (hv : ∀ i, v' (σ i) = v i) (hα : AlphaAt pα v') {x : K m}
    {z : ℂ}
    (h : HasValue v x z) : HasValue v' (φ x) z := by
  have hcomp : φ.comp mvK = mvK.comp (MvPolynomial.rename σ).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [mvK]) (fun i => by simp [mvK, hφ])
  have key : ∀ p : Poly m, ∃ p' : Poly m',
      φ (K.ofPoly p) = K.ofPoly p' ∧ polyAt v' p' = polyAt v p := by
    intro p
    obtain ⟨p', hp'⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray)
      (MvPolynomial.rename σ (HexMvPolyTheory.toMvPolynomial p))
    refine ⟨p', ?_, ?_⟩
    · rw [← mvK_toMv, ← mvK_toMv, hp']
      exact RingHom.congr_fun hcomp _
    · have hv' : v' ∘ σ = v := funext hv
      simp only [polyAt, hp', MvPolynomial.aeval_rename, hv']
  obtain ⟨-, p, q, hq, rfl, rfl⟩ := h
  obtain ⟨p', hp, hpv⟩ := key p
  obtain ⟨q', hq', hqv⟩ := key q
  exact ⟨hα, p', q', hqv ▸ hq, by rw [map_div₀, hp, hq'], by rw [hpv, hqv]⟩

/-- `lift` keeps values, at a point whose variables after the newest are the point below. -/
theorem HasValue.lift [AlphaFits pα m] {v : Fin m → ℂ} {v' : Fin (m + 1) → ℂ}
    (hv : ∀ i, v' i.succ = v i)
    {x : K m} {z : ℂ} (h : HasValue v x z) : HasValue v' (K.lift x) z :=
  h.map K.liftHom Fin.succ (fun i => by rw [K.liftHom_apply, K.lift_gen]) hv
    (AlphaAt.of_tail ((funext hv : Fin.tail v' = v) ▸ h.alphaAt))

/-- `ofBase` of a generator is the generator `n` places further. -/
theorem K.ofBase_gen {nc : ℕ} (i : Fin nc) : ∀ n : ℕ,
    K.ofBase (nc + n) (K.gen i) = K.gen (Fin.addNat i n)
  | 0 => K.ofBase_self _
  | n + 1 => by
    rw [K.ofBase_succ, K.ofBase_gen i n, K.lift_gen]
    rfl

omit [Alpha pα] in
/-- A point whose last variables are a point that sends `α` to a root does so too. -/
theorem AlphaAt.ofBase {nc n : ℕ} [AlphaFits pα nc] {v : Fin nc → ℂ} {v' : Fin (nc + n) → ℂ}
    (hv : ∀ i, v' (Fin.addNat i n) = v i) (h : AlphaAt pα v) : AlphaAt pα v' := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨a, ha, fun i hi => ?_⟩
  have hn : ¬ i.val < n := fun hlt => by
    rw [isAlphaVar_of_lt i hlt] at hi
    exact Bool.false_ne_true hi
  rw [isAlphaVar_inr i hn] at hi
  rw [← hx _ hi, ← hv]
  exact congrArg v' (Fin.ext (by simp only [Fin.val_addNat]; omega))

/-- `ofBase` keeps values, at a point whose last variables are the point below. -/
theorem HasValue.ofBase {nc n : ℕ} [AlphaFits pα nc] {v : Fin nc → ℂ} {v' : Fin (nc + n) → ℂ}
    (hv : ∀ i, v' (Fin.addNat i n) = v i) {x : K nc} {z : ℂ} (h : HasValue v x z) :
    HasValue v' (K.ofBase (nc + n) x) z := by
  rw [← K.ofBaseHom_apply]
  exact h.map (K.ofBaseHom n) (Fin.addNat · n)
    (fun i => by rw [K.ofBaseHom_apply, K.ofBase_gen]) hv (h.alphaAt.ofBase hv)

end Maps

section ValueAt

variable {m : ℕ} {v : Fin m → ℂ} {x : K m} {z : ℂ}

theorem HasValue.hasValue_valueAt (h : HasValue v x z) : HasValue v x (valueAt v x) :=
  h.congr h.valueAt_eq.symm

end ValueAt

section Deriv

variable {m ng : ℕ} {γ : ℝ → Fin m → ℂ} {γ' : Fin m → ℂ} {t : ℝ} {v : Fin ng → K m}

/-- The quotient rule of `K.der`. -/
theorem K.der_div (x y : K m) (hy : y ≠ 0) :
    K.der v (x / y) = (K.der v x * y - x * K.der v y) / y ^ 2 := by
  have h := K.der_mul v (x / y) y
  have hxy : x / y * y = x := div_mul_cancel₀ x hy
  rw [hxy] at h
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination (-y) * h + (-K.der v y) * hxy

/-- The chain rule on polynomials: along a path whose generators have derivatives with the
values of `K.der v` on them, `K.der v` of a polynomial has the value of the derivative. -/
theorem hasDerivAt_mvK (hα : AlphaAt pα (γ t)) (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) (P : MvPolynomial (Fin m) ℤ) :
    ∃ z, HasValue (γ t) (K.der v (mvK P)) z ∧
      HasDerivAt (fun s => MvPolynomial.aeval (γ s) P) z t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · have : mvK (MvPolynomial.C c : MvPolynomial (Fin m) ℤ) = K.ofInt c := by
        simp [mvK]
        rfl
      rw [this, K.der_ofInt]
      exact hasValue_zero hα
    · simpa using hasDerivAt_const t ((c : ℤ) : ℂ)
  | add P Q hP hQ =>
    obtain ⟨z, hz, hd⟩ := hP
    obtain ⟨w, hw, he⟩ := hQ
    refine ⟨z + w, ?_, ?_⟩
    · rw [map_add, K.der_add]
      exact hz.add hw
    · simp only [map_add]
      exact hd.fun_add he
  | mul_X P i hP =>
    obtain ⟨z, hz, hd⟩ := hP
    refine ⟨z * γ t i + MvPolynomial.aeval (γ t) P * γ' i, ?_, ?_⟩
    · rw [map_mul, K.der_mul, mvK_X]
      refine (hz.mul (hasValue_gen hα i)).add ((?_ : HasValue _ _ _).mul (hv i))
      obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
      rw [mvK_toMv]
      exact hasValue_ofPoly hα p
    · simp only [map_mul, MvPolynomial.aeval_X]
      exact hd.fun_mul (hγ i)

/-- **Derivatives of values.** Along a path `γ` whose generators have derivatives with the values
of `K.der v` on them: if `y` has the value `φ s` at `γ s` for `s` near `t`, then `K.der v y` has
the value of the derivative of `φ` at `t`. -/
theorem HasValue.hasDerivAt (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K m} {φ : ℝ → ℂ}
    (hy : ∀ᶠ s in 𝓝 t, HasValue (γ s) y (φ s)) :
    ∃ z, HasValue (γ t) (K.der v y) z ∧ HasDerivAt φ z t := by
  obtain ⟨hα, p, q, hq, rfl, -⟩ := hy.self_of_nhds
  obtain ⟨zp, hzp, hdp⟩ := hasDerivAt_mvK hα hγ hv (HexMvPolyTheory.toMvPolynomial p)
  obtain ⟨zq, hzq, hdq⟩ := hasDerivAt_mvK hα hγ hv (HexMvPolyTheory.toMvPolynomial q)
  rw [mvK_toMv] at hzp hzq
  have hq_near : ∀ᶠ s in 𝓝 t, polyAt (γ s) q ≠ 0 := hdq.continuousAt.eventually_ne hq
  have heq : (fun s => polyAt (γ s) p / polyAt (γ s) q) =ᶠ[𝓝 t] φ := by
    filter_upwards [hy, hq_near] with s hs hqs
    exact (HasValue.unique ⟨hs.alphaAt, p, q, hqs, rfl, rfl⟩ hs)
  refine ⟨(zp * polyAt (γ t) q - polyAt (γ t) p * zq) / polyAt (γ t) q ^ 2, ?_, ?_⟩
  · rw [K.der_div _ _ (ofPoly_ne_zero hα hq)]
    exact ((hzp.mul (hasValue_ofPoly hα q)).sub ((hasValue_ofPoly hα p).mul hzq)).div
      ((hasValue_ofPoly hα q).pow 2) (pow_ne_zero 2 hq)
  · exact (hdp.div hdq hq).congr_of_eventuallyEq heq.symm

/-- **Derivatives of values**, at one point. Along a path `γ` whose generators have derivatives
with the values of `K.der v` on them: if `y` has a value at `γ t`, it has one at `γ s` for `s`
near `t`, and `K.der v y` has the value at `γ t` of the derivative of the value of `y`. -/
theorem HasValue.hasDerivAt_valueAt (hα : ∀ᶠ s in 𝓝 t, AlphaAt pα (γ s))
    (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K m} {z : ℂ}
    (hy : HasValue (γ t) y z) :
    HasValue (γ t) (K.der v y) (valueAt (γ t) (K.der v y)) ∧
      HasDerivAt (fun s => valueAt (γ s) y) (valueAt (γ t) (K.der v y)) t := by
  have hev : ∀ᶠ s in 𝓝 t, HasValue (γ s) y (valueAt (γ s) y) := by
    obtain ⟨hα₀, p, q, hq, rfl, -⟩ := hy
    obtain ⟨_, -, hdq⟩ := hasDerivAt_mvK hα₀ hγ hv (HexMvPolyTheory.toMvPolynomial q)
    filter_upwards [hdq.continuousAt.eventually_ne hq, hα] with s hs hαs
    exact HasValue.hasValue_valueAt ⟨hαs, p, q, hs, rfl, rfl⟩
  obtain ⟨w, hw, hd⟩ := HasValue.hasDerivAt hγ hv hev
  rw [hw.valueAt_eq]
  exact ⟨hw, hd⟩

end Deriv

end SympyProofs.Calculus.RischExpLogDecide
