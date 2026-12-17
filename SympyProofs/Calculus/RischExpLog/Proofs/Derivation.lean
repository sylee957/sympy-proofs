module

public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Proofs.Field
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The derivation of `K Γ n` from the derivatives of its generators, and its characterization. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

/-! The derivation of a tower: the quotient rule gives the same value on fractions with the same
value, so it defines `der` on `K Γ n`, and `der` is a derivation that sends generator `i` to
`vᵢ`. -/

section DerLawsPart

open Hex

variable {n : ℕ}

/-- The quotient rule with a common divisor `g` of `q` and `D q` cancelled. -/
theorem quotient_rule_cancel {F : Type} [Field F] {Dp p q qb g W Dq : F} (hg : g ≠ 0)
    (hq : q = qb * g) (hD : Dq = g * W) :
    (Dp * qb - p * W) / (q * qb) = (Dp * q - p * Dq) / q ^ 2 := by
  subst hq hD
  by_cases hqb : qb = 0
  · simp [hqb]
  · field_simp

namespace K

/-- The derivative of `p(α)` in a generator is `0`. -/
theorem pderiv_mv (i : Fin n) : MvPolynomial.pderiv (Γ.genVar i) (Γ.mv n) = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Γ.mv_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Poly.pderiv_zero_mvLift _
    · exact (Poly.pderiv_succ_mvLift (Γ.genVar j) _).trans ((congrArg _ (ih j)).trans (map_zero _))

/-- `polyDer` depends only on the value: `α` is a constant. -/
theorem polyDer_congr (v : Fin n → K Γ n) {p q : Poly (Γ.vars n)} (h : p.val Γ = q.val Γ) :
    polyDer v p = polyDer v q := by
  refine Finset.sum_congr rfl fun i _ => congrArg (· * v i) (ofPoly_eq_ofPoly.mpr ?_)
  rw [Poly.val_eq_val] at h ⊢
  obtain ⟨r, hr⟩ := h
  rw [Poly.toMvPolynomial_derivative, Poly.toMvPolynomial_derivative, ← map_sub, hr,
    Derivation.leibniz, pderiv_mv, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

theorem polyDer_add (v : Fin n → K Γ n) (p q : Poly (Γ.vars n)) :
    polyDer v (p + q) = polyDer v p + polyDer v q := by
  simp [polyDer, Poly.derivative_add, ofPoly_add, add_mul, Finset.sum_add_distrib]

theorem polyDer_mul (v : Fin n → K Γ n) (p q : Poly (Γ.vars n)) :
    polyDer v (p * q) = polyDer v p * ofPoly q + ofPoly p * polyDer v q := by
  simp only [polyDer, Poly.derivative_mul, ofPoly_add, ofPoly_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polyDer_zero (v : Fin n → K Γ n) : polyDer v (0 : Poly (Γ.vars n)) = 0 := by
  simp [polyDer, Poly.derivative_zero, ofPoly_zero]

theorem polyDer_C (v : Fin n → K Γ n) (c : ℤ) : polyDer v (Poly.C c : Poly (Γ.vars n)) = 0 := by
  simp [polyDer, Poly.derivative_C, ofPoly_zero]

theorem polyDer_X (v : Fin n → K Γ n) (j : Fin n) : polyDer v (Poly.X (Γ.genVar j)) = v j := by
  have h : ∀ i, Γ.genVar j = Γ.genVar i ↔ j = i := fun i => by simp [Consts.genVar, Fin.ext_iff]
  simp [polyDer, Poly.derivative_X, apply_ite, ofPoly_zero, ofPoly_C_one, h]

theorem polyDer_X_of_le (v : Fin n → K Γ n) (j : Fin (Γ.vars n)) (h : n ≤ j.val) :
    polyDer v (Poly.X j) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : j ≠ Γ.genVar i := fun h' => by
    have := congrArg Fin.val h'
    simp only [Consts.genVar] at this
    omega
  simp [Poly.derivative_X, hi, ofPoly_zero]

/-- `fracDer` is the quotient rule. -/
theorem fracDer_eq_quotient (v : Fin n → K Γ n) (a : Frac Γ n) :
    fracDer v a = (polyDer v a.num * ofPoly a.den - ofPoly a.num * polyDer v a.den) /
      ofPoly a.den ^ 2 := by
  unfold fracDer
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
      List.mem_finRange, forall_const] at h
    obtain ⟨⟨-, hq⟩, hd⟩ := h
    rw [divPoly_eq, ofPoly_mul]
    by_cases hq0 : ofPoly (Γ := Γ) a.den = 0
    · simp [hq0]
    have hg : ofPoly (Γ := Γ) (Poly.repeatedPart n a.den) ≠ 0 := fun h0 =>
      hq0 (by rw [← hq, ofPoly_mul, h0, mul_zero])
    refine quotient_rule_cancel (g := ofPoly (Poly.repeatedPart n a.den)) hg
      (by rw [← ofPoly_mul, hq]) ?_
    simp only [polyDer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := congrArg (ofPoly (Γ := Γ)) (hd i)
    rw [ofPoly_mul] at e
    rw [← e]
    ring
  · rfl

/-- The quotient rule gives the same value on every fraction with the same value. -/
theorem fracDer_eq (v : Fin n → K Γ n) {a b : Frac Γ n} (h : a.toModel (Γ := Γ) = b.toModel) :
    fracDer v a = fracDer v b := by
  have hab : ofPoly (Γ := Γ) a.num / ofPoly a.den = ofPoly b.num / ofPoly b.den := by
    rw [← mk_eq_div, ← mk_eq_div]
    exact mk_eq_mk.mpr h
  have zero_of {c : Frac Γ n} (hc : ofPoly (Γ := Γ) c.num = 0 ∨ ofPoly (Γ := Γ) c.den = 0) :
      fracDer v c = 0 := by
    rcases hc with hc | hc
    · rw [fracDer_eq_quotient,
        polyDer_congr v (q := 0) (by rw [← ofPoly_eq_ofPoly, hc, ofPoly_zero]), polyDer_zero, hc]
      simp
    · simp [fracDer_eq_quotient, hc]
  by_cases ha : ofPoly (Γ := Γ) a.den = 0
  · have hb : ofPoly (Γ := Γ) b.num = 0 ∨ ofPoly (Γ := Γ) b.den = 0 := by
      rw [ha, div_zero, eq_comm, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of (Or.inr ha), zero_of hb]
  by_cases hb : ofPoly (Γ := Γ) b.den = 0
  · have ha' : ofPoly (Γ := Γ) a.num = 0 ∨ ofPoly (Γ := Γ) a.den = 0 := by
      rw [hb, div_zero, div_eq_zero_iff] at hab
      exact hab
    rw [zero_of ha', zero_of (Or.inr hb)]
  have e1 : ofPoly (Γ := Γ) a.num * ofPoly b.den = ofPoly b.num * ofPoly a.den := by
    rw [div_eq_div_iff ha hb] at hab; exact hab
  have e2 : polyDer v (a.num * b.den) = polyDer v (b.num * a.den) :=
    polyDer_congr v (ofPoly_eq_ofPoly.mp (by rw [ofPoly_mul, ofPoly_mul, e1]))
  rw [polyDer_mul, polyDer_mul] at e2
  rw [fracDer_eq_quotient, fracDer_eq_quotient,
    div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)]
  linear_combination (ofPoly (Γ := Γ) a.den * ofPoly b.den) * e2 -
    (polyDer v a.den * ofPoly b.den + polyDer v b.den * ofPoly a.den) * e1

/-- The derivation of the tower whose generator `i` has derivative `vᵢ`. Its body is visible only
in this file; others use `der_mk`, the laws below and the characterization `der_spec`. -/
@[no_expose]
def der (v : Fin n → K Γ n) : K Γ n → K Γ n :=
  Quotient.lift (fracDer v) fun _ _ h => fracDer_eq v ((Frac.sameValue_iff _ _).mp h)

/-- `der` acts on a representative. -/
@[simp] theorem der_mk (v : Fin n → K Γ n) (a : Frac Γ n) : der v (mk a) = fracDer v a := by
  unfold der
  rfl

/-- `der` on any fraction `p / q` of polynomials is the quotient rule. -/
theorem der_div_ofPoly (v : Fin n → K Γ n) (p q : Poly (Γ.vars n)) :
    der v (ofPoly p / ofPoly q) = fracDer v ⟨p, q⟩ := by
  rw [← mk_eq_div ⟨p, q⟩, der_mk]

theorem eq_div (x : K Γ n) :
    ∃ p q : Poly (Γ.vars n), ofPoly (Γ := Γ) q ≠ 0 ∧ x = ofPoly p / ofPoly q := by
  induction x using ind with
  | h a =>
    by_cases hq : ofPoly (Γ := Γ) a.den = 0
    · refine ⟨0, Poly.C 1, by rw [ofPoly_C_one]; exact one_ne_zero, ?_⟩
      rw [mk_eq_div, hq, div_zero, ofPoly_zero, zero_div]
    · exact ⟨a.num, a.den, hq, mk_eq_div a⟩

theorem der_ofPoly (v : Fin n → K Γ n) (p : Poly (Γ.vars n)) : der v (ofPoly p) = polyDer v p := by
  have : ofPoly (Γ := Γ) p = ofPoly p / ofPoly (Poly.C 1) := by
    rw [ofPoly_C_one, div_one]
  rw [this, der_div_ofPoly]
  simp [fracDer_eq_quotient, polyDer_C, ofPoly_C_one]

theorem der_add (v : Fin n → K Γ n) (x y : K Γ n) : der v (x + y) = der v x + der v y := by
  obtain ⟨p, q, hq, rfl⟩ := eq_div x
  obtain ⟨p', q', hq', rfl⟩ := eq_div y
  have : ofPoly (Γ := Γ) p / ofPoly q + ofPoly p' / ofPoly q' =
      ofPoly (p * q' + p' * q) / ofPoly (q * q') := by
    rw [ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul, div_add_div _ _ hq hq']
    ring
  rw [this, der_div_ofPoly, der_div_ofPoly, der_div_ofPoly]
  simp only [fracDer_eq_quotient, polyDer_add, polyDer_mul, ofPoly_add, ofPoly_mul]
  field_simp
  ring

theorem der_mul (v : Fin n → K Γ n) (x y : K Γ n) :
    der v (x * y) = der v x * y + x * der v y := by
  obtain ⟨p, q, hq, rfl⟩ := eq_div x
  obtain ⟨p', q', hq', rfl⟩ := eq_div y
  have : ofPoly (Γ := Γ) p / ofPoly q * (ofPoly p' / ofPoly q') =
      ofPoly (p * p') / ofPoly (q * q') := by
    rw [ofPoly_mul, ofPoly_mul, div_mul_div_comm]
  rw [this, der_div_ofPoly, der_div_ofPoly, der_div_ofPoly]
  simp only [fracDer_eq_quotient, polyDer_mul, ofPoly_mul]
  field_simp
  ring

theorem der_gen (v : Fin n → K Γ n) (i : Fin n) : der v (gen (Γ.genVar i)) = v i := by
  rw [gen, der_ofPoly, polyDer_X]

/-- The constants have derivative `0`. -/
theorem der_gen_of_le (v : Fin n → K Γ n) (i : Fin (Γ.vars n)) (h : n ≤ i.val) :
    der v (gen i) = 0 := by
  rw [gen, der_ofPoly, polyDer_X_of_le v i h]

/-- The newest generator has the derivative `v 0`. -/
theorem der_gen_zero (v : Fin (n + 1) → K Γ (n + 1)) : der v (gen 0) = v 0 := der_gen v 0

theorem der_ofInt (v : Fin n → K Γ n) (k : ℤ) : der v (ofInt k) = 0 := by
  have : (ofInt k : K Γ n) = ofPoly (Poly.C (k : ℤ)) := toModel_injective (by simp)
  rw [this, der_ofPoly, polyDer_C]

/-- The derivation of the tower, as Mathlib's `Derivation`. -/
def derivation (v : Fin n → K Γ n) : Derivation ℤ (K Γ n) (K Γ n) :=
  Derivation.mk' (AddMonoidHom.mk' (der v) (der_add v)).toIntLinearMap fun x y => by
    change der v (x * y) = x • der v y + y • der v x
    rw [der_mul, smul_eq_mul, smul_eq_mul]
    ring

@[simp] theorem derivation_apply (v : Fin n → K Γ n) (x : K Γ n) : derivation v x = der v x :=
  rfl

theorem der_zero (v : Fin n → K Γ n) : der v 0 = 0 := by
  rw [← derivation_apply]
  exact map_zero _

end K

end DerLawsPart

/-! `K.der v` by its property: the derivation of `K Γ n` that gives each generator the derivative
`vᵢ`, and each constant the derivative `0` (`DerSpec`, `der_spec`). It is the only one
(`der_unique`): `K Γ n` is the field of fractions of a quotient of the polynomials over `ℤ` in its
variables, so a derivation of it is determined at the variables (`derivation_ext`), on polynomials
by Leibniz's rule and on fractions by the quotient rule. -/

section SpecPart

namespace K

variable {n : ℕ}

/-- A polynomial in the model. -/
theorem equiv_ofPoly (p : Poly (Γ.vars n)) :
    equiv (ofPoly p : K Γ n) = algebraMap (RepRing Γ n) (KModel Γ n) (p.val Γ) := by
  rw [equiv_apply, toModel_ofPoly, Poly.toModel]

/-- Derivations of `K Γ n` are determined by their values at the variables: on polynomials by
Leibniz's rule, and on fractions by the quotient rule. -/
theorem derivation_ext {D₁ D₂ : Derivation ℤ (K Γ n) (K Γ n)} (h : ∀ i, D₁ (gen i) = D₂ (gen i)) :
    D₁ = D₂ := by
  let φ : MvPolynomial (Fin (Γ.vars n)) ℤ →+* K Γ n :=
    (equiv.symm.toRingHom.comp (algebraMap (RepRing Γ n) (KModel Γ n))).comp (RepRing.mk Γ n)
  have hφ : ∀ q, D₁ (φ q) = D₂ (φ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [eq_intCast MvPolynomial.C c, map_intCast, D₁.map_intCast, D₂.map_intCast]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have hX : φ (MvPolynomial.X i) = gen i := (RingEquiv.symm_apply_eq _).mpr (equiv_gen i).symm
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hX, h i]
  have hofPoly : ∀ p : Poly (Γ.vars n), ofPoly p = φ (HexMvPolyTheory.toMvPolynomial p) := fun p =>
    ((RingEquiv.symm_apply_eq _).mpr (equiv_ofPoly p).symm).symm
  ext x
  obtain ⟨p, q, -, rfl⟩ := eq_div x
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hofPoly p, hofPoly q, hφ, hφ]

/-- **The derivation of `K Γ n` with the derivatives `v`**: it adds, satisfies Leibniz's rule,
and gives each generator the derivative `vᵢ` and each constant the derivative `0`. -/
structure DerSpec (v : Fin n → K Γ n) (D : K Γ n → K Γ n) : Prop where
  /-- It adds. -/
  map_add (x y : K Γ n) : D (x + y) = D x + D y
  /-- Leibniz's rule. -/
  leibniz (x y : K Γ n) : D (x * y) = D x * y + x * D y
  /-- Each generator has its derivative. -/
  gen (i : Fin n) : D (gen (Γ.genVar i)) = v i
  /-- Each constant has derivative `0`. -/
  const (i : Fin (Γ.vars n)) (h : n ≤ i.val) : D (K.gen i) = 0

/-- **What `der` is.** `der v` meets the specification of the derivation with the derivatives
`v`. -/
theorem der_spec (v : Fin n → K Γ n) : DerSpec v (der v) :=
  ⟨der_add v, der_mul v, der_gen v, der_gen_of_le v⟩

/-- **`der` is unique.** A map that meets the specification is `der v`: it is a derivation of
`K Γ n`, and it agrees with `der v` at the variables. -/
theorem der_unique {v : Fin n → K Γ n} {D : K Γ n → K Γ n} (h : DerSpec v D) : D = der v := by
  let D' : Derivation ℤ (K Γ n) (K Γ n) :=
    Derivation.mk' (AddMonoidHom.mk' D h.map_add).toIntLinearMap fun x y => by
      change D (x * y) = x • D y + y • D x
      rw [h.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have hD : D' = derivation v := derivation_ext fun i => by
    change D (K.gen i) = der v (K.gen i)
    by_cases hi : i.val < n
    · exact (h.gen ⟨i, hi⟩).trans (der_gen v ⟨i, hi⟩).symm
    · rw [h.const i (Nat.le_of_not_lt hi), der_gen_of_le v i (Nat.le_of_not_lt hi)]
  funext x
  have := DFunLike.congr_fun hD x
  rwa [derivation_apply] at this

/-- `der` is characterized by the specification. -/
theorem derSpec_iff {v : Fin n → K Γ n} {D : K Γ n → K Γ n} : DerSpec v D ↔ D = der v :=
  ⟨der_unique, fun h => h ▸ der_spec v⟩

end K

end SpecPart

end SympyProofs.Calculus.RischExpLog
