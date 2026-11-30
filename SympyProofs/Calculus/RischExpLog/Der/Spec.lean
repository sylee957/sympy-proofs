module

public import SympyProofs.Calculus.RischExpLog.Der.Proof
public import SympyProofs.Calculus.RischExpLog.Field.Lift

/-! `K.der v` by its property: the derivation of `K n` that gives each generator `gen i`,
`i < ng`, the derivative `vᵢ`, and each later variable, a constant, the derivative `0`
(`DerSpec`, `der_spec`). It is the only one (`der_unique`): `K n` is the field of fractions of
the polynomials over `ℤ` in its variables, so a derivation of it is determined at the variables
(`derivation_ext`), on polynomials by Leibniz's rule and on fractions by the quotient rule. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

namespace K

variable {n ng : ℕ}

/-- A polynomial in the field of fractions of Mathlib's polynomials. -/
theorem equiv_ofPoly (p : Poly n) :
    equiv (ofPoly p) = algebraMap _ (Model ℤ n) (HexMvPolyTheory.toMvPolynomial p) := by
  rw [equiv_apply, toModel_ofPoly, Poly.toModel]

/-- Derivations of `K n` are determined by their values at the variables: on polynomials by
Leibniz's rule, and on fractions by the quotient rule. -/
theorem derivation_ext {D₁ D₂ : Derivation ℤ (K n) (K n)} (h : ∀ i, D₁ (gen i) = D₂ (gen i)) :
    D₁ = D₂ := by
  let φ : MvPolynomial (Fin n) ℤ →+* K n :=
    equiv.symm.toRingHom.comp (algebraMap _ (Model ℤ n))
  have hφ : ∀ q, D₁ (φ q) = D₂ (φ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [eq_intCast MvPolynomial.C c, map_intCast, D₁.map_intCast, D₂.map_intCast]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have hX : φ (MvPolynomial.X i) = gen i := (RingEquiv.symm_apply_eq _).mpr (equiv_gen i).symm
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hX, h i]
  have hofPoly : ∀ p : Poly n, ofPoly p = φ (HexMvPolyTheory.toMvPolynomial p) := fun p =>
    ((RingEquiv.symm_apply_eq _).mpr (equiv_ofPoly p).symm).symm
  ext x
  obtain ⟨p, q, -, rfl⟩ := eq_div x
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hofPoly p, hofPoly q, hφ, hφ]

/-- **The derivation of `K n` with the derivatives `v`**: it adds, satisfies Leibniz's rule,
gives each generator `gen i`, `i < ng`, the derivative `vᵢ`, and each later variable, a constant,
the derivative `0`. -/
structure DerSpec (v : Fin ng → K n) (D : K n → K n) : Prop where
  /-- It adds. -/
  map_add (x y : K n) : D (x + y) = D x + D y
  /-- Leibniz's rule. -/
  leibniz (x y : K n) : D (x * y) = D x * y + x * D y
  /-- Each generator has its derivative. -/
  gen_lt (i : Fin n) (h : i.val < ng) : D (gen i) = v ⟨i, h⟩
  /-- Each constant has derivative `0`. -/
  gen_le (i : Fin n) (h : ng ≤ i.val) : D (gen i) = 0

/-- **What `der` is.** `der v` meets the specification of the derivation with the derivatives
`v`. -/
theorem der_spec (v : Fin ng → K n) : DerSpec v (der v) :=
  ⟨der_add v, der_mul v, fun i h => by rw [der_gen, varDer_of_lt v i h],
    fun i h => by rw [der_gen, varDer_of_le v i h]⟩

/-- **`der` is unique.** A map that meets the specification is `der v`: it is a derivation of
`K n`, and it agrees with `der v` at the variables. -/
theorem der_unique {v : Fin ng → K n} {D : K n → K n} (h : DerSpec v D) : D = der v := by
  let D' : Derivation ℤ (K n) (K n) :=
    Derivation.mk' (AddMonoidHom.mk' D h.map_add).toIntLinearMap fun x y => by
      change D (x * y) = x • D y + y • D x
      rw [h.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have hD : D' = derivation v := derivation_ext fun i => by
    change D (gen i) = derivation v (gen i)
    rw [derivation_apply, der_gen]
    by_cases hi : i.val < ng
    · rw [h.gen_lt i hi, varDer_of_lt v i hi]
    · rw [h.gen_le i (Nat.le_of_not_lt hi), varDer_of_le v i (Nat.le_of_not_lt hi)]
  funext x
  have := DFunLike.congr_fun hD x
  rwa [derivation_apply] at this

/-- `der` is characterized by the specification. -/
theorem derSpec_iff {v : Fin ng → K n} {D : K n → K n} : DerSpec v D ↔ D = der v :=
  ⟨der_unique, fun h => h ▸ der_spec v⟩

end K

end SympyProofs.Calculus.RischExpLog
