module

public import SympyProofs.Calculus.RischExpLog.Der.Program
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The derivation of a tower: the quotient rule gives the same value on fractions with the same
value, so it defines `der` on `K n`, and `der` is a derivation that sends generator `i` to
`vᵢ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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

theorem varDer_of_lt (v : Fin ng → K n) (i : Fin n) (h : i.val < ng) :
    varDer v i = v ⟨i, h⟩ := by
  simp [varDer, h]

theorem varDer_of_le (v : Fin ng → K n) (i : Fin n) (h : ng ≤ i.val) : varDer v i = 0 := by
  simp [varDer, List.getD_eq_getElem?_getD, Nat.not_lt.mpr h]

theorem varDer_self (v : Fin n → K n) (i : Fin n) : varDer v i = v i :=
  varDer_of_lt v i i.isLt

/-- `polyDer` is `Σᵢ ∂p/∂xᵢ · vᵢ` over all the variables, with `0` for the constants. -/
theorem polyDer_eq_sum (v : Fin ng → K n) (p : Poly n) :
    polyDer v p = ∑ i, ofPoly (MvPoly.derivative i p) * varDer v i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [varDer_of_le v i (Nat.le_of_not_lt h), mul_zero]

theorem polyDer_add (v : Fin ng → K n) (p q : Poly n) :
    polyDer v (p + q) = polyDer v p + polyDer v q := by
  simp [polyDer_eq_sum, Poly.derivative_add, ofPoly_add, add_mul, Finset.sum_add_distrib]

theorem polyDer_mul (v : Fin ng → K n) (p q : Poly n) :
    polyDer v (p * q) = polyDer v p * ofPoly q + ofPoly p * polyDer v q := by
  simp only [polyDer_eq_sum, Poly.derivative_mul, ofPoly_add, ofPoly_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polyDer_zero (v : Fin ng → K n) : polyDer v 0 = 0 := by
  simp [polyDer_eq_sum, Poly.derivative_zero, ofPoly_zero]

theorem polyDer_C (v : Fin ng → K n) (c : ℤ) : polyDer v (Poly.C c) = 0 := by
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
    obtain ⟨⟨hg, hq⟩, hd⟩ := h
    rw [divPoly_eq, ofPoly_mul]
    refine quotient_rule_cancel (g := ofPoly (Poly.repeatedPart ng a.den))
      (fun h0 => hg (ofPoly_eq_zero.mp h0)) (by rw [← ofPoly_mul, hq]) ?_
    simp only [polyDer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have e := congrArg ofPoly ((hd i).resolve_left (Nat.not_le.mpr hi))
      rw [ofPoly_mul] at e
      rw [← e]
      ring
    · rw [mul_zero]
  · rfl

theorem toModel_frac (a : Frac n) : a.toModel = (ofPoly a.num / ofPoly a.den).toModel := by
  simp [Frac.toModel]

/-- The quotient rule gives the same value on every fraction with the same value. -/
theorem fracDer_eq (v : Fin ng → K n) {a b : Frac n} (h : a.toModel = b.toModel) :
    fracDer v a = fracDer v b := by
  have hab : ofPoly a.num / ofPoly a.den = ofPoly b.num / ofPoly b.den :=
    toModel_injective (by rw [← toModel_frac, ← toModel_frac, h])
  have zero_of {c : Frac n} (hc : ofPoly c.num = 0 ∨ ofPoly c.den = 0) : fracDer v c = 0 := by
    rcases hc with hc | hc
    · rw [ofPoly_eq_zero] at hc
      simp [fracDer_eq_quotient, hc, polyDer_zero, ofPoly_zero]
    · rw [ofPoly_eq_zero] at hc
      simp [fracDer_eq_quotient, hc, ofPoly_zero]
  by_cases ha : ofPoly a.den = 0
  · have hb : ofPoly b.num = 0 ∨ ofPoly b.den = 0 := by
      rw [ha, div_zero, eq_comm, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of (Or.inr ha), zero_of hb]
  by_cases hb : ofPoly b.den = 0
  · have ha' : ofPoly a.num = 0 ∨ ofPoly a.den = 0 := by
      rw [hb, div_zero, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of ha', zero_of (Or.inr hb)]
  have e1 : ofPoly a.num * ofPoly b.den = ofPoly b.num * ofPoly a.den := by
    rw [div_eq_div_iff ha hb] at hab; exact hab
  have e1' : a.num * b.den = b.num * a.den :=
    ofPoly_injective (by rw [ofPoly_mul, ofPoly_mul, e1])
  have e2 := congrArg (polyDer v) e1'
  rw [polyDer_mul, polyDer_mul] at e2
  rw [fracDer_eq_quotient, fracDer_eq_quotient,
    div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)]
  linear_combination (ofPoly a.den * ofPoly b.den) * e2 -
    (polyDer v a.den * ofPoly b.den + polyDer v b.den * ofPoly a.den) * e1

/-- The derivation of the tower whose generator `i` has derivative `vᵢ`. Its body is visible only
to the proofs of `Der/`; other components use `der_mk` and the laws below, and its
characterization in `Der/Spec.lean`. -/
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
  have : ofPoly p / ofPoly q = mk ⟨p, q⟩ := toModel_injective (by simp)
  rw [this, der_mk]

theorem eq_div (x : K n) : ∃ p q : Poly n, ofPoly q ≠ 0 ∧ x = ofPoly p / ofPoly q := by
  induction x using ind with
  | h a =>
    by_cases hq : ofPoly a.den = 0
    · refine ⟨0, Poly.C 1, by rw [ofPoly_C_one]; exact one_ne_zero, ?_⟩
      apply toModel_injective
      have : a.den = 0 := ofPoly_eq_zero.mp hq
      simp [Frac.toModel, this]
    · exact ⟨a.num, a.den, hq, toModel_injective (by simp [Frac.toModel])⟩

theorem der_ofPoly (v : Fin ng → K n) (p : Poly n) : der v (ofPoly p) = polyDer v p := by
  have : ofPoly p = ofPoly p / ofPoly (Poly.C 1) := by rw [ofPoly_C_one, div_one]
  rw [this, der_div_ofPoly]
  simp [fracDer_eq_quotient, polyDer_C, ofPoly_C_one]

theorem der_add (v : Fin ng → K n) (x y : K n) : der v (x + y) = der v x + der v y := by
  obtain ⟨p, q, hq, rfl⟩ := eq_div x
  obtain ⟨p', q', hq', rfl⟩ := eq_div y
  have : ofPoly p / ofPoly q + ofPoly p' / ofPoly q' =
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
  have : ofPoly p / ofPoly q * (ofPoly p' / ofPoly q') =
      ofPoly (p * p') / ofPoly (q * q') := by
    rw [ofPoly_mul, ofPoly_mul, div_mul_div_comm]
  rw [this, der_div_ofPoly, der_div_ofPoly, der_div_ofPoly]
  simp only [fracDer_eq_quotient, polyDer_mul, ofPoly_mul]
  field_simp
  ring

theorem der_gen (v : Fin ng → K n) (i : Fin n) : der v (gen i) = varDer v i := by
  rw [gen, der_ofPoly, polyDer_X]

/-- The newest variable `0` is a generator, with derivative `v 0`. -/
theorem der_gen_zero (v : Fin (ng + 1) → K (n + 1)) : der v (gen 0) = v 0 := by
  rw [der_gen, varDer_of_lt v 0 (Nat.succ_pos ng)]
  rfl

theorem der_ofInt (v : Fin ng → K n) (k : ℤ) : der v (ofInt k) = 0 := by
  have : (ofInt k : K n) = ofPoly (Poly.C (k : ℤ)) := toModel_injective (by
    simp [Poly.toModel_C])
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

end SympyProofs.Calculus.RischExpLog
