module

public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Proofs.Field
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The derivation of `K n` from the derivatives of its generators, and its characterization. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! The derivation of a tower: the quotient rule gives the same value on fractions with the same
value, so it defines `der` on `K n`, and `der` is a derivation that sends generator `i` to
`vᵢ`. -/

section DerLawsPart

open Hex

variable {n ng : ℕ}

/-- The quotient rule with a common divisor `g` of `q` and `D q` cancelled. -/
theorem quotient_rule_cancel {F : Type} [Field F] {Dp p q qb g W Dq : F} (hg : g ≠ 0)
    (hq : q = qb * g) (hD : Dq = g * W) :
    (Dp * qb - p * W) / (q * qb) = (Dp * q - p * Dq) / q ^ 2 := by
  subst hq hD
  by_cases hqb : qb = 0
  · simp [hqb]
  · field_simp

namespace K

theorem varDer_of_lt (v : Fin ng → K n) (i : Fin n) (h : i.val < ng)
    (hα : isAlphaVar pα i = false) : varDer v i = v ⟨i, h⟩ := by
  simp [varDer, h, hα]

theorem varDer_of_le (v : Fin ng → K n) (i : Fin n) (h : ng ≤ i.val) : varDer v i = 0 := by
  simp [varDer, List.getD_eq_getElem?_getD, Nat.not_lt.mpr h]

theorem varDer_of_alpha (v : Fin ng → K n) (i : Fin n) (hα : isAlphaVar pα i = true) :
    varDer v i = 0 := by
  simp [varDer, hα]

/-- `polyDer` is `Σᵢ ∂p/∂xᵢ · vᵢ` over all the variables, with `0` for the constants. -/
theorem polyDer_eq_sum (v : Fin ng → K n) (p : Poly n) :
    polyDer v p = ∑ i, ofPoly (MvPoly.derivative i p) * varDer v i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [varDer_of_le v i (Nat.le_of_not_lt h), mul_zero]

/-- `polyDer` depends only on the value: `α` is a constant. -/
theorem polyDer_congr (v : Fin ng → K n) {p q : Poly n} (h : p.val pα = q.val pα) :
    polyDer v p = polyDer v q := by
  simp only [polyDer_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : isAlphaVar pα i
  · congr 1
    refine ofPoly_eq_ofPoly.mpr ?_
    rw [Poly.val_eq_val] at h ⊢
    rw [Poly.toMvPolynomial_derivative, Poly.toMvPolynomial_derivative, repEval_pderiv i hi,
      repEval_pderiv i hi, h]
  · rw [varDer_of_alpha v i hi, mul_zero, mul_zero]

theorem polyDer_add (v : Fin ng → K n) (p q : Poly n) :
    polyDer v (p + q) = polyDer v p + polyDer v q := by
  simp [polyDer_eq_sum, Poly.derivative_add, ofPoly_add, add_mul, Finset.sum_add_distrib]

theorem polyDer_mul (v : Fin ng → K n) (p q : Poly n) :
    polyDer v (p * q) = polyDer v p * ofPoly q + ofPoly p * polyDer v q := by
  simp only [polyDer_eq_sum, Poly.derivative_mul, ofPoly_add, ofPoly_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polyDer_zero (v : Fin ng → K n) : polyDer v (0 : Poly n) = 0 := by
  simp [polyDer_eq_sum, Poly.derivative_zero, ofPoly_zero]

theorem polyDer_C (v : Fin ng → K n) (c : ℤ) : polyDer v (Poly.C c : Poly n) = 0 := by
  simp [polyDer_eq_sum, Poly.derivative_C, ofPoly_zero]

theorem polyDer_X (v : Fin ng → K n) (j : Fin n) : polyDer v (Poly.X j) = varDer v j := by
  simp [polyDer_eq_sum, Poly.derivative_X, apply_ite, ofPoly_zero, ofPoly_C_one]

/-- `fracDer` is the quotient rule. -/
theorem fracDer_eq_quotient (v : Fin ng → K n) (a : Frac n) :
    fracDer v a = (polyDer v a.num * ofPoly a.den - ofPoly a.num * polyDer v a.den) /
      ofPoly a.den ^ 2 := by
  unfold fracDer
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
      List.mem_finRange, forall_const, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hq⟩, hd⟩ := h
    rw [divPoly_eq, ofPoly_mul]
    by_cases hq0 : ofPoly (pα := pα) a.den = 0
    · simp [hq0]
    have hg : ofPoly (pα := pα) (Poly.repeatedPart ng a.den) ≠ 0 := fun h0 =>
      hq0 (by rw [← hq, ofPoly_mul, h0, mul_zero])
    refine quotient_rule_cancel (g := ofPoly (Poly.repeatedPart ng a.den)) hg
      (by rw [← ofPoly_mul, hq]) ?_
    simp only [polyDer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have e := congrArg (ofPoly (pα := pα)) ((hd i).resolve_left (Nat.not_le.mpr hi))
      rw [ofPoly_mul] at e
      rw [← e]
      ring
    · rw [mul_zero]
  · rfl

/-- The quotient rule gives the same value on every fraction with the same value. -/
theorem fracDer_eq (v : Fin ng → K n) {a b : Frac n} (h : a.toModel (pα := pα) = b.toModel) :
    fracDer v a = fracDer v b := by
  have hab : ofPoly (pα := pα) a.num / ofPoly a.den = ofPoly b.num / ofPoly b.den := by
    rw [← mk_eq_div, ← mk_eq_div]
    exact mk_eq_mk.mpr h
  have zero_of {c : Frac n} (hc : ofPoly (pα := pα) c.num = 0 ∨ ofPoly (pα := pα) c.den = 0) :
      fracDer v c = 0 := by
    rcases hc with hc | hc
    · rw [fracDer_eq_quotient,
        polyDer_congr v (q := 0) (by rw [← ofPoly_eq_ofPoly, hc, ofPoly_zero]), polyDer_zero, hc]
      simp
    · simp [fracDer_eq_quotient, hc]
  by_cases ha : ofPoly (pα := pα) a.den = 0
  · have hb : ofPoly (pα := pα) b.num = 0 ∨ ofPoly (pα := pα) b.den = 0 := by
      rw [ha, div_zero, eq_comm, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of (Or.inr ha), zero_of hb]
  by_cases hb : ofPoly (pα := pα) b.den = 0
  · have ha' : ofPoly (pα := pα) a.num = 0 ∨ ofPoly (pα := pα) a.den = 0 := by
      rw [hb, div_zero, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of ha', zero_of (Or.inr hb)]
  have e1 : ofPoly (pα := pα) a.num * ofPoly b.den = ofPoly b.num * ofPoly a.den := by
    rw [div_eq_div_iff ha hb] at hab; exact hab
  have e2 : polyDer v (a.num * b.den) = polyDer v (b.num * a.den) :=
    polyDer_congr v (ofPoly_eq_ofPoly.mp (by rw [ofPoly_mul, ofPoly_mul, e1]))
  rw [polyDer_mul, polyDer_mul] at e2
  rw [fracDer_eq_quotient, fracDer_eq_quotient,
    div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)]
  linear_combination (ofPoly (pα := pα) a.den * ofPoly b.den) * e2 -
    (polyDer v a.den * ofPoly b.den + polyDer v b.den * ofPoly a.den) * e1

/-- The derivation of the tower whose generator `i` has derivative `vᵢ`. Its body is visible only
in this file; others use `der_mk`, the laws below and the characterization `der_spec`. -/
@[no_expose]
def der (v : Fin ng → K n) : K n → K n :=
  Quotient.lift (fracDer v) fun _ _ h => fracDer_eq v ((Frac.sameValue_iff _ _).mp h)

/-- `der` acts on a representative. -/
@[simp] theorem der_mk (v : Fin ng → K n) (a : Frac n) : der v (mk a) = fracDer v a := by
  unfold der
  rfl

/-- `der` on any fraction `p / q` of polynomials is the quotient rule. -/
theorem der_div_ofPoly (v : Fin ng → K n) (p q : Poly n) :
    der v (ofPoly p / ofPoly q) = fracDer v ⟨p, q⟩ := by
  rw [← mk_eq_div ⟨p, q⟩, der_mk]

theorem eq_div (x : K n) :
    ∃ p q : Poly n, ofPoly (pα := pα) q ≠ 0 ∧ x = ofPoly p / ofPoly q := by
  induction x using ind with
  | h a =>
    by_cases hq : ofPoly (pα := pα) a.den = 0
    · refine ⟨0, Poly.C 1, by rw [ofPoly_C_one]; exact one_ne_zero, ?_⟩
      rw [mk_eq_div, hq, div_zero, ofPoly_zero, zero_div]
    · exact ⟨a.num, a.den, hq, mk_eq_div a⟩

theorem der_ofPoly (v : Fin ng → K n) (p : Poly n) : der v (ofPoly p) = polyDer v p := by
  have : ofPoly (pα := pα) p = ofPoly p / ofPoly (Poly.C 1) := by
    rw [ofPoly_C_one, div_one]
  rw [this, der_div_ofPoly]
  simp [fracDer_eq_quotient, polyDer_C, ofPoly_C_one]

theorem der_add (v : Fin ng → K n) (x y : K n) : der v (x + y) = der v x + der v y := by
  obtain ⟨p, q, hq, rfl⟩ := eq_div x
  obtain ⟨p', q', hq', rfl⟩ := eq_div y
  have : ofPoly (pα := pα) p / ofPoly q + ofPoly p' / ofPoly q' =
      ofPoly (p * q' + p' * q) / ofPoly (q * q') := by
    rw [ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul, div_add_div _ _ hq hq']
    ring
  rw [this, der_div_ofPoly, der_div_ofPoly, der_div_ofPoly]
  simp only [fracDer_eq_quotient, polyDer_add, polyDer_mul, ofPoly_add, ofPoly_mul]
  field_simp
  ring

theorem der_mul (v : Fin ng → K n) (x y : K n) :
    der v (x * y) = der v x * y + x * der v y := by
  obtain ⟨p, q, hq, rfl⟩ := eq_div x
  obtain ⟨p', q', hq', rfl⟩ := eq_div y
  have : ofPoly (pα := pα) p / ofPoly q * (ofPoly p' / ofPoly q') =
      ofPoly (p * p') / ofPoly (q * q') := by
    rw [ofPoly_mul, ofPoly_mul, div_mul_div_comm]
  rw [this, der_div_ofPoly, der_div_ofPoly, der_div_ofPoly]
  simp only [fracDer_eq_quotient, polyDer_mul, ofPoly_mul]
  field_simp
  ring

theorem der_gen (v : Fin ng → K n) (i : Fin n) : der v (gen i) = varDer v i := by
  rw [gen, der_ofPoly, polyDer_X]

/-- `α` is a constant. -/
theorem der_gen_alpha (v : Fin ng → K n) (i : Fin n) (hα : isAlphaVar pα i = true) :
    der v (gen i) = 0 := by
  rw [der_gen, varDer_of_alpha v i hα]

/-- The newest variable `0` is a generator, with derivative `v 0`. -/
theorem der_gen_zero [AlphaFits pα n] (v : Fin (ng + 1) → K (pα := pα) (n + 1)) :
    der v (gen 0) = v 0 := by
  rw [der_gen, varDer_of_lt v 0 (Nat.succ_pos ng) isAlphaVar_zero]
  rfl

theorem der_ofInt (v : Fin ng → K n) (k : ℤ) : der v (ofInt k) = 0 := by
  have : (ofInt k : K n) = ofPoly (Poly.C (k : ℤ)) := toModel_injective (by simp)
  rw [this, der_ofPoly, polyDer_C]

/-- The derivation of the tower, as Mathlib's `Derivation`. -/
def derivation (v : Fin ng → K n) : Derivation ℤ (K n) (K n) :=
  Derivation.mk' (AddMonoidHom.mk' (der v) (der_add v)).toIntLinearMap fun x y => by
    change der v (x * y) = x • der v y + y • der v x
    rw [der_mul, smul_eq_mul, smul_eq_mul]
    ring

@[simp] theorem derivation_apply (v : Fin ng → K n) (x : K n) : derivation v x = der v x :=
  rfl

theorem der_zero (v : Fin ng → K n) : der v 0 = 0 := by
  rw [← derivation_apply]
  exact map_zero _

end K

end DerLawsPart

/-! `K.der v` by its property: the derivation of `K n` that gives each generator `gen i`,
`i < ng`, the derivative `vᵢ`, each later variable, a constant, the derivative `0`, and `α` the
derivative `0` (`DerSpec`, `der_spec`). It is the only one (`der_unique`): `K n` is the field of
fractions of a quotient of the polynomials over `ℤ` in its variables, so a derivation of it is
determined at the variables (`derivation_ext`), on polynomials by Leibniz's rule and on fractions
by the quotient rule. -/

section SpecPart

namespace K

variable {n ng : ℕ}

/-- A polynomial in the model. -/
theorem equiv_ofPoly (p : Poly n) :
    equiv (ofPoly p : K n) = algebraMap (RepRing pα n) (KModel pα n) (p.val pα) := by
  rw [equiv_apply, toModel_ofPoly, Poly.toModel]

/-- Derivations of `K n` are determined by their values at the variables: on polynomials by
Leibniz's rule, and on fractions by the quotient rule. -/
theorem derivation_ext {D₁ D₂ : Derivation ℤ (K n) (K n)} (h : ∀ i, D₁ (gen i) = D₂ (gen i)) :
    D₁ = D₂ := by
  let φ : MvPolynomial (Fin n) ℤ →+* K n :=
    (equiv.symm.toRingHom.comp (algebraMap (RepRing pα n) (KModel pα n))).comp (RepRing.mk pα n)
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
gives each generator `gen i`, `i < ng`, the derivative `vᵢ`, each later variable, a constant,
the derivative `0`, and `α` the derivative `0`. -/
structure DerSpec (v : Fin ng → K n) (D : K n → K n) : Prop where
  /-- It adds. -/
  map_add (x y : K n) : D (x + y) = D x + D y
  /-- Leibniz's rule. -/
  leibniz (x y : K n) : D (x * y) = D x * y + x * D y
  /-- Each generator has its derivative. -/
  gen_lt (i : Fin n) (h : i.val < ng) (hα : isAlphaVar pα i = false) : D (gen i) = v ⟨i, h⟩
  /-- Each constant has derivative `0`. -/
  gen_le (i : Fin n) (h : ng ≤ i.val) : D (gen i) = 0
  /-- `α` is a constant. -/
  gen_alpha (i : Fin n) (hα : isAlphaVar pα i = true) : D (gen i) = 0

/-- **What `der` is.** `der v` meets the specification of the derivation with the derivatives
`v`. -/
theorem der_spec (v : Fin ng → K n) : DerSpec v (der v) :=
  ⟨der_add v, der_mul v, fun i h hα => by rw [der_gen, varDer_of_lt v i h hα],
    fun i h => by rw [der_gen, varDer_of_le v i h], der_gen_alpha v⟩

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
    cases hα : isAlphaVar pα i
    · by_cases hi : i.val < ng
      · rw [h.gen_lt i hi hα, varDer_of_lt v i hi hα]
      · rw [h.gen_le i (Nat.le_of_not_lt hi), varDer_of_le v i (Nat.le_of_not_lt hi)]
    · rw [h.gen_alpha i hα, varDer_of_alpha v i hα]
  funext x
  have := DFunLike.congr_fun hD x
  rwa [derivation_apply] at this

/-- `der` is characterized by the specification. -/
theorem derSpec_iff {v : Fin ng → K n} {D : K n → K n} : DerSpec v D ↔ D = der v :=
  ⟨der_unique, fun h => h ▸ der_spec v⟩

end K

end SpecPart

end SympyProofs.Calculus.RischExpLog
