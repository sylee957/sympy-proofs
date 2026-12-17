module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Tower.Proof

/-! Values of the elements of `K` at a point of `ℂ`, through ring maps and the derivation.

* **Polynomials.** `mvK` sends Mathlib's polynomials over `ℤ` into `K`, with `Xᵢ` the generator
  `i`, and `K.ofPoly p` is `mvK` of `p` in Mathlib's terms (`mvK_toMv`).
* **Constants.** `K.ofBase` keeps values, at a point whose last variables are the point below
  (`HasValue.ofBase`).
* **Derivatives** (`HasValue.hasDerivAt`). Along a path `γ` of points, with derivative `γ'`, let
  the derivative `K.der v (gen i)` of each generator have the value `γ' i` at `γ t`. If `y` has
  the value `φ s` at `γ s` for every `s` near `t`, then `K.der v y` has the value `φ' t`: the
  chain rule on polynomials, and the quotient rule. An element with a value at `γ t` has values
  near `t`, so its value `valueAt` along the path has the value of `K.der v y` as its derivative
  (`HasValue.hasDerivAt_valueAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology

variable {Γ : Consts}

section Maps

variable {n : ℕ}

/-- Mathlib's polynomials over `ℤ` in `K Γ n`, with `Xᵢ` the generator `i`. -/
noncomputable def mvK : MvPolynomial (Fin (Γ.vars n)) ℤ →+* K Γ n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (K Γ n)) K.gen

theorem mvK_X (i : Fin (Γ.vars n)) : mvK (MvPolynomial.X i) = (K.gen i : K Γ n) := by
  simp [mvK]

/-- `K.ofPoly p` is `mvK` of `p` in Mathlib's terms. -/
theorem mvK_toMv (p : RischExpLog.Poly (Γ.vars n)) :
    mvK (HexMvPolyTheory.toMvPolynomial p) = K.ofPoly p := by
  suffices h : ∀ P : MvPolynomial (Fin (Γ.vars n)) ℤ, ∀ p : RischExpLog.Poly (Γ.vars n),
      HexMvPolyTheory.toMvPolynomial p = P → mvK P = K.ofPoly p from h _ p rfl
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro p hp
    have : p = (c : RischExpLog.Poly (Γ.vars n)) :=
      HexMvPolyTheory.toMvPolynomial_injective (by simp [hp])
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

/-- The variable of a constant, `n` places after its own in the field of the constants. -/
def constVar (n : ℕ) (i : Fin (Γ.vars 0)) : Fin (Γ.vars n) :=
  ⟨i + n, by have := i.isLt; unfold Consts.vars at *; omega⟩

/-- A point sends `α` to a root when its last variables are a point that does. -/
theorem AlphaAt.ofBase {v : Fin (Γ.vars 0) → ℂ} (h : AlphaAt Γ (n := 0) v) : ∀ {n : ℕ}
    {v' : Fin (Γ.vars n) → ℂ}, (∀ i, v' (constVar n i) = v i) → AlphaAt Γ v'
  | 0, v', hv => by rwa [show v' = v from funext hv]
  | n + 1, v', hv => alphaAt_succ.2 (h.ofBase hv)

/-- `ofBase` keeps values, at a point whose last variables are the point below. -/
theorem HasValue.ofBase {v : Fin (Γ.vars 0) → ℂ} {x : K Γ 0} {z : ℂ}
    (h : HasValue (n := 0) v x z) : ∀ {n : ℕ} {v' : Fin (Γ.vars n) → ℂ},
      (∀ i, v' (constVar n i) = v i) → HasValue v' (K.ofBase n x) z
  | 0, v', hv => by rwa [show v' = v from funext hv]
  | n + 1, v', hv => (h.ofBase (v' := Fin.tail v') hv).lift

/-- An element below a new generator keeps its value, at a point whose other variables are the
point below. -/
theorem HasValue.lift_of {w : Fin (Γ.vars n) → ℂ} {x : K Γ n} {z : ℂ} (h : HasValue w x z)
    {v : Fin (Γ.vars (n + 1)) → ℂ} (hv : ∀ i : Fin (Γ.vars n), v i.succ = w i) :
    HasValue (n := n + 1) v (K.lift x) z :=
  HasValue.lift (show HasValue (Fin.tail v) x z by rwa [show Fin.tail v = w from funext hv])

end Maps

section ValueAt

variable {n : ℕ} {v : Fin (Γ.vars n) → ℂ} {x : K Γ n} {z : ℂ}

theorem HasValue.hasValue_valueAt (h : HasValue v x z) : HasValue v x (valueAt v x) :=
  h.congr h.valueAt_eq.symm

end ValueAt

section Deriv

variable {n : ℕ} {γ : ℝ → Fin (Γ.vars n) → ℂ} {γ' : Fin (Γ.vars n) → ℂ} {t : ℝ}
  {v : Fin n → K Γ n}

/-- The quotient rule of `K.der`. -/
theorem K.der_div (x y : K Γ n) (hy : y ≠ 0) :
    K.der v (x / y) = (K.der v x * y - x * K.der v y) / y ^ 2 := by
  have h := K.der_mul v (x / y) y
  have hxy : x / y * y = x := div_mul_cancel₀ x hy
  rw [hxy] at h
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination (-y) * h + (-K.der v y) * hxy

/-- The chain rule on polynomials: along a path whose generators have derivatives with the
values of `K.der v` on them, `K.der v` of a polynomial has the value of the derivative. -/
theorem hasDerivAt_mvK (hα : AlphaAt Γ (γ t)) (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) (P : MvPolynomial (Fin (Γ.vars n)) ℤ) :
    ∃ z, HasValue (γ t) (K.der v (mvK P)) z ∧
      HasDerivAt (fun s => MvPolynomial.aeval (γ s) P) z t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · have : mvK (MvPolynomial.C c : MvPolynomial (Fin (Γ.vars n)) ℤ) = K.ofInt c := by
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
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K Γ n} {φ : ℝ → ℂ}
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
theorem HasValue.hasDerivAt_valueAt (hα : ∀ᶠ s in 𝓝 t, AlphaAt Γ (γ s))
    (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K Γ n} {z : ℂ}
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
