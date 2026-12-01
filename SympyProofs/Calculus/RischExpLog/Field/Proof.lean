module

public import SympyProofs.Calculus.RischExpLog.Field.Program
public import SympyProofs.Calculus.RischExpLog.Poly.Proof
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The field `K n` of a tower with `n` generators: fractions of two polynomials, as a
quotient of `Frac n` by equality of value in Mathlib's `FractionRing (MvPolynomial (Fin n) ℤ)`.
Its field instance is the arithmetic of `Field/Program`, and its laws are transported from that
fraction field. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexMvPolyTheory

/-- The rational functions in `n` variables over `R`: the fractions of Mathlib's polynomials.
Over `ℤ` it is the model of `K n`, and over a field `k` the model of a tower. It is a definition, so
that all of its algebra comes from the instances below. -/
def Model (R : Type) [CommRing R] (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) R)

namespace Model

variable (R : Type) [CommRing R] [IsDomain R] (n : ℕ)

noncomputable instance : Field (Model R n) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial (Fin n) R)))

noncomputable instance : Algebra (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (Algebra _ (FractionRing (MvPolynomial (Fin n) R)))

instance : IsFractionRing (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (IsFractionRing _ (FractionRing (MvPolynomial (Fin n) R)))

noncomputable instance : Algebra R (Model R n) :=
  inferInstanceAs (Algebra R (FractionRing (MvPolynomial (Fin n) R)))

instance : IsScalarTower R (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (IsScalarTower R _ (FractionRing (MvPolynomial (Fin n) R)))

end Model

variable {n : ℕ}

namespace Poly

/-- A polynomial as an element of the model. -/
noncomputable def toModel (p : Poly n) : Model ℤ n :=
  algebraMap (MvPolynomial (Fin n) ℤ) (Model ℤ n) (HexMvPolyTheory.toMvPolynomial p)

@[simp] theorem toModel_zero : (0 : Poly n).toModel = 0 := by simp [toModel]

@[simp] theorem toModel_one : (1 : Poly n).toModel = 1 := by simp [toModel]

@[simp] theorem toModel_C (c : ℤ) : (C c : Poly n).toModel = algebraMap ℤ (Model ℤ n) c := by
  simp [toModel, C, IsScalarTower.algebraMap_apply ℤ (MvPolynomial (Fin n) ℤ) (Model ℤ n)]

@[simp] theorem toModel_add (p q : Poly n) : (p + q).toModel = p.toModel + q.toModel := by
  simp [toModel]

@[simp] theorem toModel_mul (p q : Poly n) : (p * q).toModel = p.toModel * q.toModel := by
  simp [toModel]

@[simp] theorem toModel_neg (p : Poly n) : (-p).toModel = -p.toModel := by
  simp [toModel]

@[simp] theorem toModel_sub (p q : Poly n) : (p - q).toModel = p.toModel - q.toModel := by
  simp [toModel]

@[simp] theorem toModel_pow (p : Poly n) (k : ℕ) : (p ^ k).toModel = p.toModel ^ k := by
  simp [toModel]

theorem toModel_injective : Function.Injective (toModel (n := n)) := fun _ _ h =>
  HexMvPolyTheory.toMvPolynomial_injective (IsFractionRing.injective _ _ h)

@[simp] theorem toModel_eq_zero {p : Poly n} : p.toModel = 0 ↔ p = 0 := by
  rw [← toModel_zero]; exact toModel_injective.eq_iff

theorem toModel_C_one : (C 1 : Poly n).toModel = 1 := by simp

/-- A polynomial has no term exactly when it is `0`. -/
theorem termCount_eq_zero_iff {p : Poly n} : p.termCount = 0 ↔ p = 0 := by
  constructor
  · intro h
    have ht : p.termsInternal = ∅ := Std.ExtTreeMap.eq_empty_iff_size_eq_zero.mpr h
    cases p with
    | mk pt hp =>
      simp only at ht
      subst ht
      rfl
  · rintro rfl
    exact Std.ExtTreeMap.eq_empty_iff_size_eq_zero.mp rfl

theorem C_one_ne_zero : (C 1 : Poly n) ≠ 0 := fun h => by
  simpa using congrArg toModel h

theorem mul_ne_zero {p q : Poly n} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := fun h => by
  have h' := congrArg toModel h
  rw [toModel_mul, toModel_zero, _root_.mul_eq_zero, toModel_eq_zero, toModel_eq_zero] at h'
  exact h'.elim hp hq

end Poly

/-- The rational functions in `n` variables inside those in `n + 1`, through `Poly.mvLift`. -/
noncomputable def liftModel {R : Type} [CommRing R] [IsDomain R] : Model R n →+* Model R (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) R) (Model R (n + 1))).comp Poly.mvLift)
    ((IsFractionRing.injective _ (Model R (n + 1))).comp Poly.mvLift_injective)

/-- The rational functions in `n` variables as an algebra under those in `n + 1`, by
`liftModel`. -/
noncomputable instance {R : Type} [CommRing R] [IsDomain R] :
    Algebra (Model R n) (Model R (n + 1)) :=
  liftModel.toAlgebra

theorem algebraMap_model {R : Type} [CommRing R] [IsDomain R] (z : Model R n) :
    algebraMap (Model R n) (Model R (n + 1)) z = liftModel z :=
  rfl

theorem Poly.toModel_lift (p : Poly n) : (lift p).toModel = liftModel p.toModel := by
  simp [toModel, liftModel, toMvPolynomial_lift]

namespace Frac

/-- The value of a fraction in the model. A vanishing denominator gives `0`. -/
noncomputable def toModel (a : Frac n) : Model ℤ n := a.num.toModel / a.den.toModel

@[simp] theorem toModel_mk (p q : Poly n) : (⟨p, q⟩ : Frac n).toModel = p.toModel / q.toModel :=
  rfl

@[simp] theorem toModel_zero : (zero : Frac n).toModel = 0 := by simp [zero]

@[simp] theorem toModel_one : (one : Frac n).toModel = 1 := by simp [one]

@[simp] theorem toModel_ofPoly (p : Poly n) : (ofPoly p).toModel = p.toModel := by
  simp [ofPoly]

@[simp] theorem toModel_norm (a : Frac n) : a.norm.toModel = a.toModel := by
  unfold norm
  split
  · rename_i h
    have : a.den = 0 := by simpa using h
    simp [toModel, this, zero]
  · rfl

theorem norm_den_ne_zero (a : Frac n) : a.norm.den.toModel ≠ 0 := by
  unfold norm
  split
  · simp [zero]
  · rename_i h
    simpa using h

/-- A fraction is `0` exactly when its numerator or its denominator has no term. -/
theorem toModel_eq_zero_iff (a : Frac n) :
    a.toModel = 0 ↔ (a.num.termCount == 0 || a.den.termCount == 0) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq, Poly.termCount_eq_zero_iff, toModel, div_eq_zero_iff,
    Poly.toModel_eq_zero]

theorem sameValue_iff (a b : Frac n) : a.sameValue b = true ↔ a.toModel = b.toModel := by
  have ha := toModel_eq_zero_iff a
  have hb := toModel_eq_zero_iff b
  unfold sameValue
  dsimp only
  split_ifs with hz h
  · rw [Bool.and_eq_true, ← ha, ← hb]
    rcases Bool.or_eq_true _ _ ▸ hz with hz | hz
    · rw [ha.mpr hz]
      exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
    · rw [hb.mpr hz]
      exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · simp only [Bool.and_eq_true, denOne, beq_iff_eq] at h
    rw [beq_iff_eq, toModel, toModel, h.1, h.2, Poly.toModel_C_one, div_one, div_one]
    exact Poly.toModel_injective.eq_iff.symm
  · simp only [Bool.or_eq_true, beq_iff_eq, Poly.termCount_eq_zero_iff, not_or] at hz
    have had : a.den.toModel ≠ 0 := Poly.toModel_eq_zero.not.mpr hz.1.2
    have hbd : b.den.toModel ≠ 0 := Poly.toModel_eq_zero.not.mpr hz.2.2
    simp only [beq_iff_eq]
    rw [← Poly.toModel_injective.eq_iff, Poly.toModel_mul, Poly.toModel_mul, toModel, toModel,
      div_eq_div_iff had hbd]

@[simp] theorem toModel_neg (a : Frac n) : a.neg.toModel = -a.toModel := by
  simp [neg, toModel, neg_div]

@[simp] theorem toModel_inv (a : Frac n) : a.inv.toModel = a.toModel⁻¹ := by
  simp [inv, toModel]

@[simp] theorem toModel_npow (a : Frac n) (k : ℕ) : (a.npow k).toModel = a.toModel ^ k := by
  simp [npow, toModel, div_pow]

@[simp] theorem toModel_zpow (a : Frac n) (k : ℤ) : (a.zpow k).toModel = a.toModel ^ k := by
  cases k with
  | ofNat k => simp [zpow]
  | negSucc k => simp [zpow, zpow_negSucc]

@[simp] theorem toModel_ofInt (k : ℤ) : (ofInt k : Frac n).toModel = k := by
  simp [ofInt]

@[simp] theorem toModel_lift (a : Frac n) : a.lift.toModel = liftModel a.toModel := by
  simp [lift, toModel, Poly.toModel_lift, map_div₀]


@[simp] theorem toModel_unitNorm (a : Frac n) : a.unitNorm.toModel = a.toModel := by
  unfold unitNorm
  dsimp only
  split
  · rfl
  · have hinj : Function.Injective (algebraMap ℤ (Model ℤ n)) := by
      rw [IsScalarTower.algebraMap_eq ℤ (MvPolynomial (Fin n) ℤ) (Model ℤ n)]
      exact (IsFractionRing.injective (MvPolynomial (Fin n) ℤ) (Model ℤ n)).comp
        (MvPolynomial.C_injective (Fin n) ℤ)
    have hu : (Poly.C (normUnit (MvPoly.leadingCoeff a.den) : ℤ) : Poly n).toModel ≠ 0 := by
      rw [Poly.toModel_C]
      exact (map_ne_zero_iff _ hinj).mpr (Units.ne_zero _)
    rw [toModel_mk, Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hu]
    rfl

@[simp] theorem toModel_cancel (p q g : Poly n) :
    (cancel p q g).toModel = p.toModel / q.toModel := by
  unfold cancel
  rw [toModel_unitNorm]
  split
  · rfl
  · rename_i hg
    dsimp only
    generalize Poly.exactDiv n p g = p'
    generalize Poly.exactDiv n q g = q'
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc hg
      obtain ⟨h1, h2⟩ := hc
      rw [toModel_mk]
      conv_rhs => rw [← h1, ← h2]
      rw [Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ (by simpa using hg)]
    · rfl

@[simp] theorem toModel_reduce (p q : Poly n) :
    (reduce p q).toModel = p.toModel / q.toModel := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp [h]
  · split
    · rfl
    · exact toModel_cancel _ _ _

@[simp] theorem toModel_divPoly (a : Frac n) (d s : Poly n) :
    (a.divPoly d s).toModel = a.toModel / d.toModel := by
  rw [divPoly, toModel_cancel, Poly.toModel_mul, toModel, div_div]

@[simp] theorem toModel_add (a b : Frac n) : (add a b).toModel = a.toModel + b.toModel := by
  rw [← toModel_norm a, ← toModel_norm b]
  have ha := norm_den_ne_zero a
  have hb := norm_den_ne_zero b
  unfold add
  generalize a.norm = a at ha
  generalize b.norm = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, beq_iff_eq] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_add, Poly.toModel_C_one, div_one,
      div_one, div_one]
  split
  · rename_i h
    have h : a.den = b.den := by simpa using h
    rw [toModel_reduce, toModel, toModel, Poly.toModel_add, h, add_div]
  · generalize Poly.gcd n a.den b.den = g
    generalize hA : Poly.exactDiv n a.den g = ad
    generalize hB : Poly.exactDiv n b.den g = bd
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel ≠ 0 := fun h0 => ha (by rw [← h1, Poly.toModel_mul, h0, mul_zero])
      have had : ad.toModel ≠ 0 := fun h0 => ha (by rw [← h1, Poly.toModel_mul, h0, zero_mul])
      have hbd : bd.toModel ≠ 0 := fun h0 => hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
      have key : (a.num * bd + b.num * ad).toModel / (ad * b.den).toModel =
          a.toModel + b.toModel := by
        simp only [toModel, ← h1, ← h2, Poly.toModel_add, Poly.toModel_mul]
        field_simp
      split
      · rw [toModel_unitNorm]; exact key
      · rw [toModel_cancel]; exact key
    · rw [toModel_reduce, toModel, toModel, Poly.toModel_add, Poly.toModel_mul, Poly.toModel_mul,
        Poly.toModel_mul, div_add_div _ _ ha hb, mul_comm b.num.toModel]

@[simp] theorem toModel_mul (a b : Frac n) : (mul a b).toModel = a.toModel * b.toModel := by
  rw [← toModel_norm a, ← toModel_norm b]
  have ha := norm_den_ne_zero a
  have hb := norm_den_ne_zero b
  unfold mul
  generalize a.norm = a at ha
  generalize b.norm = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, beq_iff_eq] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_mul, Poly.toModel_C_one, div_one,
      div_one, div_one]
  generalize Poly.gcd n a.num b.den = g₁
  generalize Poly.gcd n b.num a.den = g₂
  generalize Poly.exactDiv n a.num g₁ = an
  generalize Poly.exactDiv n b.den g₁ = bd
  generalize Poly.exactDiv n b.num g₂ = bn
  generalize Poly.exactDiv n a.den g₂ = ad
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hg₁ : g₁.toModel ≠ 0 := fun h0 => hb (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
    have hg₂ : g₂.toModel ≠ 0 := fun h0 => ha (by rw [← h4, Poly.toModel_mul, h0, mul_zero])
    have hbd : bd.toModel ≠ 0 := fun h0 => hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
    have had : ad.toModel ≠ 0 := fun h0 => ha (by rw [← h4, Poly.toModel_mul, h0, zero_mul])
    rw [toModel_unitNorm, toModel_mk, toModel, toModel]
    conv_rhs => rw [← h1, ← h2, ← h3, ← h4]
    simp only [Poly.toModel_mul]
    field_simp
  · rw [toModel_reduce, toModel, toModel, Poly.toModel_mul, Poly.toModel_mul, div_mul_div_comm]

@[simp] theorem toModel_sub (a b : Frac n) : (sub a b).toModel = a.toModel - b.toModel := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem toModel_div (a b : Frac n) : (div a b).toModel = a.toModel / b.toModel := by
  simp [div, div_eq_mul_inv]

@[simp] theorem toModel_ofRat (q : ℚ) : (ofRat q : Frac n).toModel = q := by
  simp [ofRat, Rat.cast_def]

@[simp] theorem toModel_ofNNRat (q : ℚ≥0) : (ofNNRat q : Frac n).toModel = q := by
  simp [ofNNRat, NNRat.cast_def]

end Frac

/-- Fractions with the same value, compared by cross multiplication. -/
def Frac.setoid (n : ℕ) :
    Setoid (Frac n) where
  r a b := a.sameValue b = true
  iseqv := by
    refine ⟨fun a => (Frac.sameValue_iff a a).mpr rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · exact (Frac.sameValue_iff _ _).mpr ((Frac.sameValue_iff _ _).mp h).symm
    · exact (Frac.sameValue_iff _ _).mpr
        (((Frac.sameValue_iff _ _).mp h₁).trans ((Frac.sameValue_iff _ _).mp h₂))

/-- The field of a tower with `n` generators, over `ℤ`. -/
def K (n : ℕ) : Type :=
  Quotient (Frac.setoid n)

namespace K

/-- The element a fraction stands for. -/
def mk (a : Frac n) : K n := Quotient.mk _ a

/-- Two fractions stand for the same element exactly when their values agree. -/
theorem mk_eq_mk {a b : Frac n} : mk a = mk b ↔ a.toModel = b.toModel :=
  Quotient.eq.trans (Frac.sameValue_iff a b)

/-- The value in the model. -/
noncomputable def toModel : K n → Model ℤ n :=
  Quotient.lift Frac.toModel fun a b h => (Frac.sameValue_iff a b).mp h

@[simp] theorem toModel_mk (a : Frac n) : toModel (mk a) = a.toModel := rfl

theorem ind {motive : K n → Prop} (h : ∀ a, motive (mk a)) (x : K n) : motive x :=
  Quotient.inductionOn x h

theorem toModel_injective : Function.Injective (toModel (n := n)) := by
  intro x y h
  induction x using ind
  induction y using ind
  exact mk_eq_mk.mpr h

/-- Equality is decided by cross multiplication. -/
instance instDecidableEq : DecidableEq (K n) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (a.sameValue b = true) ⟨fun h => Quotient.sound h, Quotient.exact⟩

theorem respects₁ {m : ℕ} {f : Frac n → Frac m} {g : Model ℤ n → Model ℤ m}
    (hf : ∀ a, (f a).toModel = g a.toModel) :
    ∀ a a' : Frac n, a.sameValue a' = true → (f a).sameValue (f a') = true := fun a a' ha =>
  (Frac.sameValue_iff _ _).mpr (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha])

theorem respects₂ {f : Frac n → Frac n → Frac n} {g : Model ℤ n → Model ℤ n → Model ℤ n}
    (hf : ∀ a b, (f a b).toModel = g a.toModel b.toModel) :
    ∀ a a' : Frac n, a.sameValue a' = true → ∀ b b' : Frac n, b.sameValue b' = true →
      (f a b).sameValue (f a' b') = true := fun a a' ha b b' hb =>
  (Frac.sameValue_iff _ _).mpr
    (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha, (Frac.sameValue_iff b b').mp hb])

/-- The negation. -/
def neg : K n → K n := Quotient.map Frac.neg (respects₁ Frac.toModel_neg)

/-- The inverse; `0` is its own inverse. -/
def inv : K n → K n := Quotient.map Frac.inv (respects₁ Frac.toModel_inv)

/-- The power with a natural exponent. -/
def npow (x : K n) (k : ℕ) : K n :=
  Quotient.map (Frac.npow · k)
    (respects₁ (g := fun y : Model ℤ n => y ^ k) (fun a => Frac.toModel_npow a k)) x

/-- The power with an integer exponent. -/
def zpow (x : K n) (k : ℤ) : K n :=
  Quotient.map (Frac.zpow · k)
    (respects₁ (g := fun y : Model ℤ n => y ^ k) (fun a => Frac.toModel_zpow a k)) x

/-- The integer `k`. -/
def ofInt (k : ℤ) : K n := mk (Frac.ofInt k)

/-- A polynomial as an element of the field. -/
def ofPoly (p : Poly n) : K n := mk (Frac.ofPoly p)

/-- The generator `xᵢ`. -/
def gen (i : Fin n) : K n := ofPoly (Poly.X i)

@[simp] theorem toModel_negFn (x : K n) : (neg x).toModel = -x.toModel := by
  induction x using ind
  exact Frac.toModel_neg _

@[simp] theorem toModel_invFn (x : K n) : (inv x).toModel = x.toModel⁻¹ := by
  induction x using ind
  exact Frac.toModel_inv _

@[simp] theorem toModel_npowFn (x : K n) (k : ℕ) : (npow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_npow _ _

@[simp] theorem toModel_zpowFn (x : K n) (k : ℤ) : (zpow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_zpow _ _

@[simp] theorem toModel_ofIntFn (k : ℤ) : (ofInt k : K n).toModel = k := Frac.toModel_ofInt k

@[simp] theorem toModel_ofPoly (p : Poly n) : (ofPoly p).toModel = p.toModel :=
  Frac.toModel_ofPoly p

theorem toModel_surjective : Function.Surjective (toModel (n := n)) := by
  intro z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℤ) z
  obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) a
  obtain ⟨q, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) b
  exact ⟨mk ⟨p, q⟩, rfl⟩

/-- The field `K n` inside `K (n + 1)`: no dependence on the newest generator. Its body is
visible only to the proofs of `Field/`; other components use `lift_mk`, `toModel_lift` and its
characterization in `Field/Lift.lean`. -/
@[elab_without_expected_type, no_expose]
def lift : K n → K (n + 1) := Quotient.map Frac.lift (respects₁ Frac.toModel_lift)

/-- `lift` acts on a representative. -/
theorem lift_mk (a : Frac n) : lift (mk a) = mk a.lift := by
  unfold lift
  rfl

@[simp] theorem toModel_lift (x : K n) : (lift x).toModel = liftModel x.toModel := by
  induction x using ind
  exact Frac.toModel_lift _


/-- The sum. -/
def add : K n → K n → K n := Quotient.map₂ Frac.add (respects₂ Frac.toModel_add)

/-- The product. -/
def mul : K n → K n → K n := Quotient.map₂ Frac.mul (respects₂ Frac.toModel_mul)

/-- The difference. -/
def sub : K n → K n → K n := Quotient.map₂ Frac.sub (respects₂ Frac.toModel_sub)

/-- The quotient; division by `0` gives `0`. -/
def div : K n → K n → K n := Quotient.map₂ Frac.div (respects₂ Frac.toModel_div)

/-- The rational number `q`. -/
def ofRat (q : ℚ) : K n := mk (Frac.ofRat q)

/-- The nonnegative rational number `q`. -/
def ofNNRat (q : ℚ≥0) : K n := mk (Frac.ofNNRat q)

@[simp] theorem toModel_addFn (x y : K n) : (add x y).toModel = x.toModel + y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_add _ _

@[simp] theorem toModel_mulFn (x y : K n) : (mul x y).toModel = x.toModel * y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_mul _ _

@[simp] theorem toModel_subFn (x y : K n) : (sub x y).toModel = x.toModel - y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_sub _ _

@[simp] theorem toModel_divFn (x y : K n) : (div x y).toModel = x.toModel / y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_div _ _

@[simp] theorem toModel_ofRatFn (q : ℚ) : (ofRat q : K n).toModel = q := Frac.toModel_ofRat q

@[simp] theorem toModel_ofNNRatFn (q : ℚ≥0) : (ofNNRat q : K n).toModel = q :=
  Frac.toModel_ofNNRat q

/-- `x / d` for a polynomial `d`, cancelled only by the common divisor of the numerator and `s`.
-/
def divPoly (x : K n) (d s : Poly n) : K n :=
  Quotient.map (Frac.divPoly · d s)
    (respects₁ (g := fun y : Model ℤ n => y / d.toModel) (fun a => Frac.toModel_divPoly a d s)) x

@[simp] theorem toModel_divPoly (x : K n) (d s : Poly n) :
    (divPoly x d s).toModel = x.toModel / d.toModel := by
  induction x using ind
  exact Frac.toModel_divPoly _ _ _

/-- The field laws, transported from the model. The instance below takes its operations from
`Frac` and only its proofs from here. -/
@[instance_reducible] noncomputable def fieldLaws : Field (K n) :=
  letI : Zero (K n) := ⟨mk Frac.zero⟩
  letI : One (K n) := ⟨mk Frac.one⟩
  letI : Add (K n) := ⟨add⟩
  letI : Mul (K n) := ⟨mul⟩
  letI : Neg (K n) := ⟨neg⟩
  letI : Sub (K n) := ⟨sub⟩
  letI : Inv (K n) := ⟨inv⟩
  letI : Div (K n) := ⟨div⟩
  letI : NatCast (K n) := ⟨fun k => ofInt k⟩
  letI : IntCast (K n) := ⟨ofInt⟩
  letI : NNRatCast (K n) := ⟨ofNNRat⟩
  letI : RatCast (K n) := ⟨ofRat⟩
  letI : SMul ℕ (K n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℤ (K n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℚ≥0 (K n) := ⟨fun q x => mul (ofNNRat q) x⟩
  letI : SMul ℚ (K n) := ⟨fun q x => mul (ofRat q) x⟩
  letI : Pow (K n) ℕ := ⟨npow⟩
  letI : Pow (K n) ℤ := ⟨zpow⟩
  Function.Injective.field toModel toModel_injective
    Frac.toModel_zero Frac.toModel_one toModel_addFn toModel_mulFn toModel_negFn toModel_subFn
    toModel_invFn toModel_divFn
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, nsmul_eq_mul, Int.cast_natCast])
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, zsmul_eq_mul])
    (fun q x => by
      change (mul (ofNNRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofNNRatFn, NNRat.smul_def])
    (fun q x => by
      change (mul (ofRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofRatFn, Rat.smul_def])
    toModel_npowFn toModel_zpowFn
    (fun k => by
      change (ofInt k).toModel = _
      rw [toModel_ofIntFn, Int.cast_natCast])
    toModel_ofIntFn toModel_ofNNRatFn toModel_ofRatFn

/-- The field of a tower: the arithmetic of `Frac`, with the laws of `fieldLaws`. The laws are
proofs, so the instance computes with `Frac` alone. -/
instance instField : Field (K n) where
  zero := mk Frac.zero
  one := mk Frac.one
  add := add
  mul := mul
  neg := neg
  sub := sub
  inv := inv
  div := div
  nsmul := fun k x => mul (ofInt k) x
  zsmul := fun k x => mul (ofInt k) x
  nnqsmul := fun q x => mul (ofNNRat q) x
  qsmul := fun q x => mul (ofRat q) x
  npow := fun k x => npow x k
  zpow := fun k x => zpow x k
  natCast := fun k => ofInt k
  intCast := ofInt
  nnratCast := ofNNRat
  ratCast := ofRat
  add_assoc := by let _ := fieldLaws (n := n); exact add_assoc
  zero_add := by let _ := fieldLaws (n := n); exact zero_add
  add_zero := by let _ := fieldLaws (n := n); exact add_zero
  nsmul_zero := by let _ := fieldLaws (n := n); exact AddMonoid.nsmul_zero
  nsmul_succ := by let _ := fieldLaws (n := n); exact AddMonoid.nsmul_succ
  add_comm := by let _ := fieldLaws (n := n); exact add_comm
  mul_assoc := by let _ := fieldLaws (n := n); exact mul_assoc
  one_mul := by let _ := fieldLaws (n := n); exact one_mul
  mul_one := by let _ := fieldLaws (n := n); exact mul_one
  npow_zero := by let _ := fieldLaws (n := n); exact Monoid.npow_zero
  npow_succ := by let _ := fieldLaws (n := n); exact Monoid.npow_succ
  zero_mul := by let _ := fieldLaws (n := n); exact zero_mul
  mul_zero := by let _ := fieldLaws (n := n); exact mul_zero
  left_distrib := by let _ := fieldLaws (n := n); exact left_distrib
  right_distrib := by let _ := fieldLaws (n := n); exact right_distrib
  natCast_zero := by let _ := fieldLaws (n := n); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by let _ := fieldLaws (n := n); exact AddMonoidWithOne.natCast_succ
  sub_eq_add_neg := by let _ := fieldLaws (n := n); exact SubNegMonoid.sub_eq_add_neg
  zsmul_zero' := by let _ := fieldLaws (n := n); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by let _ := fieldLaws (n := n); exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by let _ := fieldLaws (n := n); exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by let _ := fieldLaws (n := n); exact neg_add_cancel
  intCast_ofNat := by let _ := fieldLaws (n := n); exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by let _ := fieldLaws (n := n); exact AddGroupWithOne.intCast_negSucc
  mul_comm := by let _ := fieldLaws (n := n); exact mul_comm
  div_eq_mul_inv := by let _ := fieldLaws (n := n); exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by let _ := fieldLaws (n := n); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by let _ := fieldLaws (n := n); exact DivInvMonoid.zpow_succ'
  zpow_neg' := by let _ := fieldLaws (n := n); exact DivInvMonoid.zpow_neg'
  exists_pair_ne := by let _ := fieldLaws (n := n); exact exists_pair_ne _
  mul_inv_cancel := by let _ := fieldLaws (n := n); exact DivisionRing.mul_inv_cancel
  inv_zero := by let _ := fieldLaws (n := n); exact DivisionRing.inv_zero
  nnratCast_def := by let _ := fieldLaws (n := n); exact DivisionRing.nnratCast_def
  nnqsmul_def := by let _ := fieldLaws (n := n); exact DivisionRing.nnqsmul_def
  ratCast_def := by let _ := fieldLaws (n := n); exact DivisionRing.ratCast_def
  qsmul_def := by let _ := fieldLaws (n := n); exact DivisionRing.qsmul_def

@[simp] theorem toModel_zero : (0 : K n).toModel = 0 := Frac.toModel_zero

@[simp] theorem toModel_one : (1 : K n).toModel = 1 := Frac.toModel_one

@[simp] theorem toModel_add (x y : K n) : (x + y).toModel = x.toModel + y.toModel :=
  toModel_addFn x y

@[simp] theorem toModel_mul (x y : K n) : (x * y).toModel = x.toModel * y.toModel :=
  toModel_mulFn x y

@[simp] theorem toModel_neg (x : K n) : (-x).toModel = -x.toModel := toModel_negFn x

@[simp] theorem toModel_sub (x y : K n) : (x - y).toModel = x.toModel - y.toModel :=
  toModel_subFn x y

@[simp] theorem toModel_inv (x : K n) : x⁻¹.toModel = x.toModel⁻¹ := toModel_invFn x

@[simp] theorem toModel_div (x y : K n) : (x / y).toModel = x.toModel / y.toModel :=
  toModel_divFn x y

@[simp] theorem toModel_pow (x : K n) (k : ℕ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_npowFn x k

@[simp] theorem toModel_zpow (x : K n) (k : ℤ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_zpowFn x k

@[simp] theorem toModel_natCast (k : ℕ) : (k : K n).toModel = k := by
  change (ofInt k).toModel = _
  rw [toModel_ofIntFn, Int.cast_natCast]

@[simp] theorem toModel_intCast (k : ℤ) : (k : K n).toModel = k := toModel_ofIntFn k

@[simp] theorem toModel_ratCast (q : ℚ) : (q : K n).toModel = q := toModel_ofRatFn q

theorem ofPoly_add (p q : Poly n) : ofPoly (p + q) = ofPoly p + ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_mul (p q : Poly n) : ofPoly (p * q) = ofPoly p * ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_zero : ofPoly (0 : Poly n) = 0 :=
  toModel_injective (by simp)

theorem ofPoly_C_one : ofPoly (Poly.C 1 : Poly n) = 1 :=
  toModel_injective (by simp)

theorem ofPoly_injective : Function.Injective (ofPoly (n := n)) := fun p q h =>
  Poly.toModel_injective (by simpa using congrArg toModel h)

theorem ofPoly_eq_zero {p : Poly n} : ofPoly p = 0 ↔ p = 0 := by
  rw [← ofPoly_zero]; exact ofPoly_injective.eq_iff

/-- `ofPoly` as a ring homomorphism. -/
def ofPolyHom : Poly n →+* K n where
  toFun := ofPoly
  map_one' := toModel_injective (by simp)
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

@[simp] theorem ofPolyHom_apply (p : Poly n) : ofPolyHom p = ofPoly p := rfl

theorem divPoly_eq (x : K n) (d s : Poly n) : divPoly x d s = x / ofPoly d :=
  toModel_injective (by simp)

/-- Every element is the fraction its representative stands for. -/
theorem mk_eq_div (a : Frac n) : mk a = ofPoly a.num / ofPoly a.den :=
  toModel_injective (by simp [Frac.toModel])

/-- The value in the model as a ring homomorphism. -/
noncomputable def toModelHom : K n →+* Model ℤ n where
  toFun := toModel
  map_zero' := Frac.toModel_zero
  map_one' := Frac.toModel_one
  map_add' := toModel_addFn
  map_mul' := toModel_mulFn

@[simp] theorem toModelHom_apply (x : K n) : toModelHom x = x.toModel := rfl

/-- `K n` is the field of fractions of Mathlib's polynomials in `n` variables over `ℤ`. -/
noncomputable def equiv : K n ≃+* Model ℤ n :=
  RingEquiv.ofBijective toModelHom ⟨toModel_injective, toModel_surjective⟩

@[simp] theorem equiv_apply (x : K n) : equiv x = x.toModel := rfl

/-- `lift` as a ring homomorphism. -/
def liftHom : K n →+* K (n + 1) where
  toFun := lift
  map_one' := toModel_injective (by simp)
  map_mul' _ _ := toModel_injective (by simp)
  map_zero' := toModel_injective (by simp)
  map_add' _ _ := toModel_injective (by simp)

@[simp] theorem liftHom_apply (x : K n) : liftHom x = lift x := rfl

/-- `x` at the height `b`, when `b` is its own height `a`, and `0` otherwise. Programs read the
constants `K nc` with it in a field whose height they compare with `nc`. -/
def recast {a b : ℕ} (x : K a) : K b := if h : a = b then h ▸ x else 0

@[simp] theorem recast_self (x : K n) : recast (b := n) x = x := by simp [recast]

@[simp] theorem recast_eq_id : (recast : K n → K n) = id := funext recast_self

theorem denLcm_ne_zero {c : Poly n} (hc : c ≠ 0) (a : Frac n) : a.denLcm c ≠ 0 := by
  unfold Frac.denLcm
  dsimp only
  split_ifs with h hq
  · exact hc
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    refine Poly.mul_ne_zero hc fun h0 => h.1 ?_
    rw [← beq_iff_eq.mp hq, h0, zero_mul]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact Poly.mul_ne_zero hc h.1

/-- `k c` for a nonzero multiple `c` of `c₀` and of the denominators of representatives of the
elements of `xs`. The target has at most one element, so the result does not depend on the
representatives. -/
def withDenMultiple {T : Sort*} [Subsingleton T] :
    List (K n) → (c₀ : Poly n) → c₀ ≠ 0 → ((c : Poly n) → c ≠ 0 → T) → T
  | [], c₀, h₀, k => k c₀ h₀
  | x :: xs, c₀, h₀, k => Quotient.recOnSubsingleton (motive := fun _ => T) x fun a =>
    withDenMultiple xs (a.denLcm c₀) (denLcm_ne_zero h₀ a) k


/-- A positive integer is not `0` in the tower. -/
theorem natCast_ne_zero {m j : ℕ} (hj : j ≠ 0) : (j : K m) ≠ 0 := by
  intro h
  have h1 := congrArg K.toModel h
  rw [toModel_natCast, toModel_zero,
    ← map_natCast (algebraMap (MvPolynomial (Fin m) ℤ) (Model ℤ m))] at h1
  have h2 : (j : MvPolynomial (Fin m) ℤ) = 0 :=
    (IsFractionRing.injective _ (Model ℤ m)) (h1.trans (map_zero _).symm)
  exact hj (by exact_mod_cast h2)

/-- The tower has characteristic `0`. -/
instance instCharZero {m : ℕ} : CharZero (K m) :=
  charZero_of_inj_zero fun j hj => by
    by_contra h
    exact natCast_ne_zero h hj

end K

end SympyProofs.Calculus.RischExpLog
