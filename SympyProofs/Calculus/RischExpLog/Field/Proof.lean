module

public import SympyProofs.Calculus.RischExpLog.Field.Rep
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The field `K n` of a tower with `n` variables, `α` last when there is an algebraic constant:
fractions of two polynomials in the variables, as a quotient of `Frac n` by equality of value in
`KModel p n`, the field of fractions of `RepRing p n`. Its field instance is the arithmetic of
`Field/Program`, and its laws are transported from that fraction field. -/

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

variable {n : ℕ} {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- The model of `K n`: the field of fractions of `RepRing p n`, the polynomials over `ℤ` in the
variables of `K n` modulo the multiples of `p(α)`. -/
def KModel (pα : Hex.DensePoly ℤ) (n : ℕ) : Type := FractionRing (RepRing pα n)

namespace KModel

noncomputable instance : Field (KModel pα n) :=
  inferInstanceAs (Field (FractionRing (RepRing pα n)))

noncomputable instance : Algebra (RepRing pα n) (KModel pα n) :=
  inferInstanceAs (Algebra _ (FractionRing (RepRing pα n)))

instance : IsFractionRing (RepRing pα n) (KModel pα n) :=
  inferInstanceAs (IsFractionRing _ (FractionRing (RepRing pα n)))

/-- `KModel p n` inside `KModel p (n + 1)`, through the new variable `0`. -/
noncomputable def lift : KModel pα n →+* KModel pα (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (RepRing pα (n + 1)) (KModel pα (n + 1))).comp RepRing.lift)
    ((IsFractionRing.injective _ (KModel pα (n + 1))).comp RepRing.lift_injective)

theorem lift_algebraMap (z : RepRing pα n) :
    lift (algebraMap (RepRing pα n) (KModel pα n) z) =
      algebraMap (RepRing pα (n + 1)) (KModel pα (n + 1)) (RepRing.lift z) :=
  IsFractionRing.lift_algebraMap _ _

end KModel

namespace Poly

/-- A polynomial in the variables of `K n` as an element of the model. -/
noncomputable def toModel (p : Poly n) : KModel pα n :=
  algebraMap (RepRing pα n) (KModel pα n) (p.val pα)

@[simp] theorem toModel_zero : (0 : Poly n).toModel (pα := pα) = 0 := by simp [toModel]

@[simp] theorem toModel_C (c : ℤ) : (C c : Poly n).toModel (pα := pα) = c := by
  rw [toModel, val_C, map_intCast]

@[simp] theorem toModel_one : (1 : Poly n).toModel (pα := pα) = 1 := by
  have h : (1 : Poly n) = C 1 := rfl
  rw [h, toModel_C, Int.cast_one]

@[simp] theorem toModel_add (p q : Poly n) :
    (p + q).toModel (pα := pα) = p.toModel + q.toModel := by
  simp [toModel]

@[simp] theorem toModel_mul (p q : Poly n) :
    (p * q).toModel (pα := pα) = p.toModel * q.toModel := by
  simp [toModel]

@[simp] theorem toModel_neg (p : Poly n) : (-p).toModel (pα := pα) = -p.toModel := by
  simp [toModel]

@[simp] theorem toModel_sub (p q : Poly n) :
    (p - q).toModel (pα := pα) = p.toModel - q.toModel := by
  simp [toModel]

@[simp] theorem toModel_pow (p : Poly n) (k : ℕ) :
    (p ^ k).toModel (pα := pα) = p.toModel ^ k := by
  simp [toModel]

theorem toModel_eq_zero_iff {p : Poly n} : p.toModel (pα := pα) = 0 ↔ p.val pα = 0 :=
  (map_eq_zero_iff _ (IsFractionRing.injective _ _))

theorem toModel_eq_iff {p q : Poly n} :
    p.toModel (pα := pα) = q.toModel ↔ p.val pα = q.val pα :=
  (IsFractionRing.injective _ _).eq_iff

@[simp] theorem toModel_reduceAlpha (p : Poly n) :
    (reduceAlpha pα p).toModel (pα := pα) = p.toModel := by
  rw [toModel, val_reduceAlpha, toModel]

theorem isZeroAlpha_iff_toModel (p : Poly n) :
    isZeroAlpha pα p = true ↔ p.toModel (pα := pα) = 0 := by
  rw [isZeroAlpha_iff, toModel_eq_zero_iff]

theorem toModel_C_one : (C 1 : Poly n).toModel (pα := pα) = 1 := by simp

theorem mul_ne_zero {p q : Poly n} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := fun h => by
  have h' := congrArg HexMvPolyTheory.toMvPolynomial h
  rw [HexMvPolyTheory.toMvPolynomial_mul, HexMvPolyTheory.toMvPolynomial_zero,
    _root_.mul_eq_zero] at h'
  rcases h' with h' | h'
  · exact hp (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))
  · exact hq (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))

theorem toModel_lift (p : Poly n) : (lift p).toModel (pα := pα) = KModel.lift p.toModel := by
  rw [toModel, val_lift, toModel, KModel.lift_algebraMap]

end Poly

/-- The rational functions in `n` variables over `R` inside those in `n + 1`, through
`Poly.mvLift`. -/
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

namespace Frac

/-- The value of a fraction in the model. A denominator that is `0` there gives `0`. -/
noncomputable def toModel (a : Frac n) : KModel pα n := a.num.toModel / a.den.toModel

@[simp] theorem toModel_mk (p q : Poly n) :
    (⟨p, q⟩ : Frac n).toModel (pα := pα) = p.toModel / q.toModel :=
  rfl

@[simp] theorem toModel_zero : (zero : Frac n).toModel (pα := pα) = 0 := by simp [zero]

@[simp] theorem toModel_one : (one : Frac n).toModel (pα := pα) = 1 := by simp [one]

@[simp] theorem toModel_ofPoly (p : Poly n) :
    (ofPoly pα p).toModel (pα := pα) = p.toModel := by
  simp [ofPoly]

@[simp] theorem toModel_norm (a : Frac n) : (a.norm pα).toModel (pα := pα) = a.toModel := by
  unfold norm
  split
  · rename_i h
    rw [Poly.isZeroAlpha_iff_toModel] at h
    simp [toModel, h, zero]
  · rfl

theorem norm_den_ne_zero (a : Frac n) : (a.norm pα).den.toModel (pα := pα) ≠ 0 := by
  unfold norm
  split
  · simp [zero]
  · rename_i h
    rwa [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZeroAlpha_iff_toModel] at h

/-- A fraction is `0` exactly when its numerator or its denominator reduces to `0`. -/
theorem toModel_eq_zero_iff (a : Frac n) :
    a.toModel (pα := pα) = 0 ↔ (isZeroAlpha pα a.num || isZeroAlpha pα a.den) = true := by
  simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, toModel, div_eq_zero_iff]

theorem sameValue_iff (a b : Frac n) :
    a.sameValue pα b = true ↔ a.toModel (pα := pα) = b.toModel := by
  have ha := toModel_eq_zero_iff (pα := pα) a
  have hb := toModel_eq_zero_iff (pα := pα) b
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
    rw [beq_iff_eq, toModel, toModel, h.1, h.2, Poly.toModel_C_one, div_one, div_one,
      reduceAlpha_eq_iff, Poly.toModel_eq_iff]
  · simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, not_or] at hz
    rw [beq_iff_eq, reduceAlpha_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul,
      Poly.toModel_mul, toModel, toModel, div_eq_div_iff hz.1.2 hz.2.2]

@[simp] theorem toModel_neg (a : Frac n) : a.neg.toModel (pα := pα) = -a.toModel := by
  simp [neg, toModel, neg_div]

@[simp] theorem toModel_npow (a : Frac n) (k : ℕ) :
    (a.npow pα k).toModel (pα := pα) = a.toModel ^ k := by
  simp [npow, toModel, div_pow]

@[simp] theorem toModel_ofInt (k : ℤ) : (ofInt k : Frac n).toModel (pα := pα) = k := by
  simp [ofInt]

@[simp] theorem toModel_lift (a : Frac n) :
    a.lift.toModel (pα := pα) = KModel.lift a.toModel := by
  simp [lift, toModel, Poly.toModel_lift, map_div₀]

@[simp] theorem toModel_unitNorm (a : Frac n) :
    a.unitNorm.toModel (pα := pα) = a.toModel := by
  unfold unitNorm
  dsimp only
  split
  · rfl
  · have hu : (Poly.C (normUnit (MvPoly.leadingCoeff a.den) : ℤ) : Poly n).toModel
        (pα := pα) ≠ 0 := by
      rw [Poly.toModel_C]
      exact ((Units.isUnit _).map (Int.castRingHom (KModel pα n))).ne_zero
    rw [toModel_mk, Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hu]
    rfl

theorem toModel_cancel (p q g : Poly n) (hq : q.toModel (pα := pα) ≠ 0) :
    (cancel p q g).toModel (pα := pα) = p.toModel / q.toModel := by
  unfold cancel
  rw [toModel_unitNorm]
  split
  · rfl
  · dsimp only
    generalize Poly.exactDiv n p g = p'
    generalize Poly.exactDiv n q g = q'
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel (pα := pα) ≠ 0 := fun h0 =>
        hq (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
      rw [toModel_mk]
      conv_rhs => rw [← h1, ← h2]
      rw [Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hg]
    · rfl

@[simp] theorem toModel_reduce (p q : Poly n) :
    (reduce pα p q).toModel (pα := pα) = p.toModel / q.toModel := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel] at h
    rcases h with h | h <;> simp [h]
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, not_or] at h
    split
    · rfl
    · exact toModel_cancel _ _ _ h.1

/-- **The inverse**: `den s / N` once `s num = N ≠ 0` checks modulo `p`, which is
`den / num`, and otherwise `den / num` itself. -/
@[simp] theorem toModel_inv (a : Frac n) : (a.inv pα).toModel (pα := pα) = a.toModel⁻¹ := by
  unfold inv
  split
  · rename_i s N _
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨hN, hs⟩ := h
      rw [reduceAlpha_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul] at hs
      have hN' : N.toModel (pα := pα) ≠ 0 := by
        rwa [Ne, ← Poly.isZeroAlpha_iff_toModel, Bool.not_eq_true]
      have hs0 : s.toModel (pα := pα) ≠ 0 := fun h0 => hN' (by rw [← hs, h0, zero_mul])
      rw [toModel_reduce, Poly.toModel_mul, toModel, ← hs, inv_div, mul_comm (s.toModel),
        mul_div_mul_right _ _ hs0]
    · simp [toModel]
  · simp [toModel]

@[simp] theorem toModel_zpow (a : Frac n) (k : ℤ) :
    (a.zpow pα k).toModel (pα := pα) = a.toModel ^ k := by
  cases k with
  | ofNat k => simp [zpow]
  | negSucc k => simp [zpow, zpow_negSucc]

@[simp] theorem toModel_divPoly (a : Frac n) (d s : Poly n) :
    (a.divPoly pα d s).toModel (pα := pα) = a.toModel / d.toModel := by
  unfold divPoly
  dsimp only
  split
  · rename_i h
    rw [Poly.isZeroAlpha_iff_toModel, Poly.toModel_mul, _root_.mul_eq_zero] at h
    rcases h with h | h <;> simp [toModel, h, zero]
  · rename_i h
    rw [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZeroAlpha_iff_toModel] at h
    rw [toModel_cancel _ _ _ h, Poly.toModel_mul, toModel, div_div]

@[simp] theorem toModel_add (a b : Frac n) :
    (add pα a b).toModel (pα := pα) = a.toModel + b.toModel := by
  rw [← toModel_norm (pα := pα) a, ← toModel_norm (pα := pα) b]
  have ha := norm_den_ne_zero (pα := pα) a
  have hb := norm_den_ne_zero (pα := pα) b
  unfold add
  generalize a.norm pα = a at ha
  generalize b.norm pα = b at hb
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
      have hg : g.toModel (pα := pα) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, mul_zero])
      have had : ad.toModel (pα := pα) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, zero_mul])
      have hbd : bd.toModel (pα := pα) ≠ 0 := fun h0 =>
        hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
      have key : (reduceAlpha pα (a.num * bd + b.num * ad)).toModel (pα := pα) /
          (ad * b.den).toModel = a.toModel + b.toModel := by
        simp only [toModel, ← h1, ← h2, Poly.toModel_reduceAlpha, Poly.toModel_add,
          Poly.toModel_mul]
        field_simp
      have hden : (ad * b.den).toModel (pα := pα) ≠ 0 := by
        rw [Poly.toModel_mul]; exact _root_.mul_ne_zero had hb
      split
      · rw [toModel_unitNorm]; exact key
      · rw [toModel_cancel _ _ _ hden]; exact key
    · rw [toModel_reduce, toModel, toModel, Poly.toModel_add, Poly.toModel_mul, Poly.toModel_mul,
        Poly.toModel_mul, div_add_div _ _ ha hb, mul_comm b.num.toModel]

@[simp] theorem toModel_mul (a b : Frac n) :
    (mul pα a b).toModel (pα := pα) = a.toModel * b.toModel := by
  rw [← toModel_norm (pα := pα) a, ← toModel_norm (pα := pα) b]
  have ha := norm_den_ne_zero (pα := pα) a
  have hb := norm_den_ne_zero (pα := pα) b
  unfold mul
  generalize a.norm pα = a at ha
  generalize b.norm pα = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, beq_iff_eq] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_reduceAlpha, Poly.toModel_mul,
      Poly.toModel_C_one, div_one, div_one, div_one]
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
    have hg₁ : g₁.toModel (pα := pα) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
    have hg₂ : g₂.toModel (pα := pα) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, mul_zero])
    have hbd : bd.toModel (pα := pα) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
    have had : ad.toModel (pα := pα) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, zero_mul])
    rw [toModel_unitNorm, toModel_mk, toModel, toModel, Poly.toModel_reduceAlpha]
    conv_rhs => rw [← h1, ← h2, ← h3, ← h4]
    simp only [Poly.toModel_mul]
    field_simp
  · rw [toModel_reduce, toModel, toModel, Poly.toModel_reduceAlpha, Poly.toModel_mul,
      Poly.toModel_mul, div_mul_div_comm]

@[simp] theorem toModel_sub (a b : Frac n) :
    (sub pα a b).toModel (pα := pα) = a.toModel - b.toModel := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem toModel_div (a b : Frac n) :
    (div pα a b).toModel (pα := pα) = a.toModel / b.toModel := by
  simp [div, div_eq_mul_inv]

@[simp] theorem toModel_ofRat (q : ℚ) : (ofRat pα q : Frac n).toModel (pα := pα) = q := by
  simp [ofRat, Rat.cast_def]

@[simp] theorem toModel_ofNNRat (q : ℚ≥0) :
    (ofNNRat pα q : Frac n).toModel (pα := pα) = q := by
  simp [ofNNRat, NNRat.cast_def]

end Frac

/-- Fractions with the same value, compared by their reduced cross products. -/
def Frac.setoid (n : ℕ) : Setoid (Frac n) where
  r a b := a.sameValue pα b = true
  iseqv := by
    refine ⟨fun a => (Frac.sameValue_iff a a).mpr rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · exact (Frac.sameValue_iff _ _).mpr ((Frac.sameValue_iff _ _).mp h).symm
    · exact (Frac.sameValue_iff _ _).mpr
        (((Frac.sameValue_iff _ _).mp h₁).trans ((Frac.sameValue_iff _ _).mp h₂))

/-- The field of a tower with `n` generators, over `ℤ`, with the algebraic constant `α`, a root
of `pα`. -/
def K {pα : Hex.DensePoly ℤ} [Alpha pα] (n : ℕ) : Type :=
  Quotient (Frac.setoid (pα := pα) n)

namespace K

/-- The element a fraction stands for. -/
def mk (a : Frac n) : K n := Quotient.mk (Frac.setoid (pα := pα) n) a

/-- Two fractions stand for the same element exactly when their values agree. -/
theorem mk_eq_mk {a b : Frac n} : mk (pα := pα) a = mk b ↔ a.toModel (pα := pα) = b.toModel :=
  Quotient.eq.trans (Frac.sameValue_iff a b)

/-- The value in the model. -/
noncomputable def toModel : K n → KModel pα n :=
  Quotient.lift Frac.toModel fun a b h => (Frac.sameValue_iff a b).mp h

@[simp] theorem toModel_mk (a : Frac n) : toModel (mk (pα := pα) a) = a.toModel := rfl

theorem ind {motive : K n → Prop} (h : ∀ a, motive (mk a)) (x : K n) : motive x :=
  Quotient.inductionOn x h

theorem toModel_injective : Function.Injective (toModel (pα := pα) (n := n)) := by
  intro x y h
  induction x using ind
  induction y using ind
  exact mk_eq_mk.mpr h

/-- Equality is decided by the reduced cross products. -/
instance instDecidableEq : DecidableEq (K n) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (a.sameValue pα b = true) ⟨fun h => Quotient.sound h, Quotient.exact⟩

theorem respects₁ {m : ℕ} {f : Frac n → Frac m} {g : KModel pα n → KModel pα m}
    (hf : ∀ a, (f a).toModel (pα := pα) = g a.toModel) :
    ∀ a a' : Frac n, a.sameValue pα a' = true → (f a).sameValue pα (f a') = true :=
  fun a a' ha => (Frac.sameValue_iff _ _).mpr (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha])

theorem respects₂ {f : Frac n → Frac n → Frac n}
    {g : KModel pα n → KModel pα n → KModel pα n}
    (hf : ∀ a b, (f a b).toModel (pα := pα) = g a.toModel b.toModel) :
    ∀ a a' : Frac n, a.sameValue pα a' = true → ∀ b b' : Frac n, b.sameValue pα b' = true →
      (f a b).sameValue pα (f a' b') = true := fun a a' ha b b' hb =>
  (Frac.sameValue_iff _ _).mpr
    (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha, (Frac.sameValue_iff b b').mp hb])

/-- The negation. -/
def neg : K n → K n := Quotient.map Frac.neg (respects₁ Frac.toModel_neg)

/-- The inverse; `0` is its own inverse. -/
def inv : K n → K n := Quotient.map (Frac.inv pα) (respects₁ Frac.toModel_inv)

/-- The power with a natural exponent. -/
def npow (x : K n) (k : ℕ) : K n :=
  Quotient.map (Frac.npow pα · k)
    (respects₁ (g := fun y : KModel pα n => y ^ k) (fun a => Frac.toModel_npow a k)) x

/-- The power with an integer exponent. -/
def zpow (x : K n) (k : ℤ) : K n :=
  Quotient.map (Frac.zpow pα · k)
    (respects₁ (g := fun y : KModel pα n => y ^ k) (fun a => Frac.toModel_zpow a k)) x

/-- The integer `k`. -/
def ofInt (k : ℤ) : K n := mk (Frac.ofInt k)

/-- A polynomial in the variables as an element of the field. -/
def ofPoly (p : Poly n) : K n := mk (Frac.ofPoly pα p)

/-- The variable `xᵢ`: a generator, or `α` when it is last and there is an algebraic constant. -/
def gen (i : Fin n) : K n := ofPoly (Poly.X i)

/-- The last variable of `K (m + 1)`: the algebraic constant `α`, a root of `pα`, when there is
one. -/
def alpha {m : ℕ} : K (pα := pα) (m + 1) := gen (Fin.last m)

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

@[simp] theorem toModel_ofPoly (p : Poly n) : (ofPoly p : K n).toModel = p.toModel :=
  Frac.toModel_ofPoly p

@[simp] theorem toModel_gen (i : Fin n) :
    (gen i : K n).toModel =
      algebraMap (RepRing pα n) (KModel pα n) (RepRing.mk pα n (MvPolynomial.X i)) := by
  rw [gen, toModel_ofPoly, Poly.toModel, Poly.val, Poly.X, HexMvPolyTheory.toMvPolynomial_X]

theorem toModel_surjective : Function.Surjective (toModel (pα := pα) (n := n)) := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := RepRing pα n) z
  obtain ⟨p, rfl⟩ := Poly.val_surjective (pα := pα) a
  obtain ⟨q, rfl⟩ := Poly.val_surjective (pα := pα) b
  exact ⟨mk ⟨p, q⟩, rfl⟩

/-- The field `K n` inside `K (n + 1)`: no dependence on the newest generator. Its body is
visible only to the proofs of `Field/`; other components use `lift_mk`, `toModel_lift` and its
characterization in `Field/Lift.lean`. -/
@[elab_without_expected_type, no_expose]
def lift : K n → K (n + 1) := Quotient.map Frac.lift (respects₁ Frac.toModel_lift)

/-- `lift` acts on a representative. -/
theorem lift_mk (a : Frac n) : lift (mk (pα := pα) a) = mk a.lift := by
  unfold lift
  rfl

@[simp] theorem toModel_lift (x : K n) : (lift x).toModel = KModel.lift x.toModel := by
  induction x using ind
  exact Frac.toModel_lift _

/-- The sum. -/
def add : K n → K n → K n := Quotient.map₂ (Frac.add pα) (respects₂ Frac.toModel_add)

/-- The product. -/
def mul : K n → K n → K n := Quotient.map₂ (Frac.mul pα) (respects₂ Frac.toModel_mul)

/-- The difference. -/
def sub : K n → K n → K n := Quotient.map₂ (Frac.sub pα) (respects₂ Frac.toModel_sub)

/-- The quotient; division by `0` gives `0`. -/
def div : K n → K n → K n := Quotient.map₂ (Frac.div pα) (respects₂ Frac.toModel_div)

/-- The rational number `q`. -/
def ofRat (q : ℚ) : K n := mk (Frac.ofRat pα q)

/-- The nonnegative rational number `q`. -/
def ofNNRat (q : ℚ≥0) : K n := mk (Frac.ofNNRat pα q)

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

/-- `x / d` for a polynomial `d` in the variables, cancelled only by the common divisor
of the numerator and `s`. -/
def divPoly (x : K n) (d s : Poly n) : K n :=
  Quotient.map (Frac.divPoly pα · d s)
    (respects₁ (g := fun y : KModel pα n => y / d.toModel)
      (fun a => Frac.toModel_divPoly a d s)) x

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
  add_assoc := by let _ := fieldLaws (pα := pα) (n := n); exact add_assoc
  zero_add := by let _ := fieldLaws (pα := pα) (n := n); exact zero_add
  add_zero := by let _ := fieldLaws (pα := pα) (n := n); exact add_zero
  nsmul_zero := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoid.nsmul_zero
  nsmul_succ := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoid.nsmul_succ
  add_comm := by let _ := fieldLaws (pα := pα) (n := n); exact add_comm
  mul_assoc := by let _ := fieldLaws (pα := pα) (n := n); exact mul_assoc
  one_mul := by let _ := fieldLaws (pα := pα) (n := n); exact one_mul
  mul_one := by let _ := fieldLaws (pα := pα) (n := n); exact mul_one
  npow_zero := by let _ := fieldLaws (pα := pα) (n := n); exact Monoid.npow_zero
  npow_succ := by let _ := fieldLaws (pα := pα) (n := n); exact Monoid.npow_succ
  zero_mul := by let _ := fieldLaws (pα := pα) (n := n); exact zero_mul
  mul_zero := by let _ := fieldLaws (pα := pα) (n := n); exact mul_zero
  left_distrib := by let _ := fieldLaws (pα := pα) (n := n); exact left_distrib
  right_distrib := by let _ := fieldLaws (pα := pα) (n := n); exact right_distrib
  natCast_zero := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoidWithOne.natCast_succ
  sub_eq_add_neg := by
    let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.sub_eq_add_neg
  zsmul_zero' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by let _ := fieldLaws (pα := pα) (n := n); exact neg_add_cancel
  intCast_ofNat := by let _ := fieldLaws (pα := pα) (n := n); exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by
    let _ := fieldLaws (pα := pα) (n := n); exact AddGroupWithOne.intCast_negSucc
  mul_comm := by let _ := fieldLaws (pα := pα) (n := n); exact mul_comm
  div_eq_mul_inv := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_succ'
  zpow_neg' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_neg'
  exists_pair_ne := by let _ := fieldLaws (pα := pα) (n := n); exact exists_pair_ne _
  mul_inv_cancel := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.mul_inv_cancel
  inv_zero := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.inv_zero
  nnratCast_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.nnratCast_def
  nnqsmul_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.nnqsmul_def
  ratCast_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.ratCast_def
  qsmul_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.qsmul_def

@[simp] theorem toModel_zero : (0 : K n).toModel (pα := pα) = 0 := Frac.toModel_zero

@[simp] theorem toModel_one : (1 : K n).toModel (pα := pα) = 1 := Frac.toModel_one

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

@[simp] theorem toModel_natCast (k : ℕ) : (k : K n).toModel (pα := pα) = k := by
  change (ofInt k).toModel = _
  rw [toModel_ofIntFn, Int.cast_natCast]

@[simp] theorem toModel_intCast (k : ℤ) : (k : K n).toModel (pα := pα) = k := toModel_ofIntFn k

@[simp] theorem toModel_ratCast (q : ℚ) : (q : K n).toModel (pα := pα) = q := toModel_ofRatFn q

theorem ofPoly_add (p q : Poly n) : ofPoly (pα := pα) (p + q) = ofPoly p + ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_mul (p q : Poly n) : ofPoly (pα := pα) (p * q) = ofPoly p * ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_zero : ofPoly (pα := pα) (0 : Poly n) = 0 :=
  toModel_injective (by simp)

theorem ofPoly_C (c : ℤ) : ofPoly (pα := pα) (Poly.C c : Poly n) = c :=
  toModel_injective (by simp)

theorem ofPoly_C_one : ofPoly (pα := pα) (Poly.C 1 : Poly n) = 1 :=
  toModel_injective (by simp)

/-- `ofPoly p` is `0` exactly when the value of `p` is. -/
theorem ofPoly_eq_zero {p : Poly n} : ofPoly (pα := pα) p = 0 ↔ p.val pα = 0 := by
  rw [← Poly.toModel_eq_zero_iff, ← toModel_ofPoly, ← toModel_zero (n := n)]
  exact toModel_injective.eq_iff.symm

/-- `isZeroAlpha` decides whether `ofPoly` is `0`. -/
theorem isZeroAlpha_iff_ofPoly (p : Poly n) :
    isZeroAlpha pα p = true ↔ ofPoly (pα := pα) p = 0 :=
  (isZeroAlpha_iff p).trans ofPoly_eq_zero.symm

theorem ofPoly_eq_ofPoly {p q : Poly n} :
    ofPoly (pα := pα) p = ofPoly q ↔ p.val pα = q.val pα := by
  rw [← Poly.toModel_eq_iff, ← toModel_ofPoly, ← toModel_ofPoly]
  exact toModel_injective.eq_iff.symm

theorem ofPoly_injective_of (h : Function.Injective (repEval pα n)) :
    Function.Injective (ofPoly (pα := pα) (n := n)) := fun p q e => by
  rw [ofPoly_eq_ofPoly, Poly.val_eq_val, h.eq_iff] at e
  exact HexMvPolyTheory.toMvPolynomial_injective e

/-- Without an algebraic constant, a polynomial is its own value. -/
theorem ofPoly_injective_of_alphaDeg (h : alphaDeg pα = 0) :
    Function.Injective (ofPoly (pα := pα) (n := n)) :=
  ofPoly_injective_of (repEval_injective_of_alphaDeg h)

/-- `ofPoly` as a ring homomorphism. -/
def ofPolyHom : Poly n →+* K n where
  toFun := ofPoly
  map_one' := toModel_injective (by simp)
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

@[simp] theorem ofPolyHom_apply (p : Poly n) : ofPolyHom (pα := pα) p = ofPoly p := rfl

/-- The variable `xᵢ` is the polynomial `xᵢ`. -/
theorem gen_eq_ofPoly (i : Fin n) : gen (pα := pα) i = ofPoly (Poly.X i) := rfl

/-- `lift` of a polynomial is the polynomial with the new variable `0` in front. -/
theorem lift_ofPoly (p : Poly n) : lift (ofPoly (pα := pα) p) = ofPoly (Poly.lift p) :=
  toModel_injective (by rw [toModel_lift, toModel_ofPoly, toModel_ofPoly, Poly.toModel_lift])

theorem divPoly_eq (x : K n) (d s : Poly n) : divPoly x d s = x / ofPoly d :=
  toModel_injective (by simp)

/-- Every element is the fraction its representative stands for. -/
theorem mk_eq_div (a : Frac n) : mk (pα := pα) a = ofPoly a.num / ofPoly a.den :=
  toModel_injective (by simp [Frac.toModel])

/-- The value in the model as a ring homomorphism. -/
noncomputable def toModelHom : K n →+* KModel pα n where
  toFun := toModel
  map_zero' := Frac.toModel_zero
  map_one' := Frac.toModel_one
  map_add' := toModel_addFn
  map_mul' := toModel_mulFn

@[simp] theorem toModelHom_apply (x : K n) : toModelHom x = x.toModel := rfl

/-- `K n` is the field of fractions of `RepRing p n`. -/
noncomputable def equiv : K n ≃+* KModel pα n :=
  RingEquiv.ofBijective toModelHom ⟨toModel_injective, toModel_surjective⟩

@[simp] theorem equiv_apply (x : K n) : equiv x = x.toModel := rfl

/-- Polynomials in `n` variables into `K n`. -/
noncomputable def polyEmbed : MvPolynomial (Fin n) ℤ →+* K n :=
  (equiv (n := n)).symm.toRingHom.comp
    ((algebraMap (RepRing pα n) (KModel pα n)).comp (RepRing.mk pα n))

theorem polyEmbed_eq_zero {P : MvPolynomial (Fin n) ℤ} :
    polyEmbed (pα := pα) P = 0 ↔ repEval pα n P = 0 := by
  change (equiv (n := n)).symm (algebraMap _ (KModel pα n) (RepRing.mk pα n P)) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv (n := n)).symm.injective,
    map_eq_zero_iff _ (IsFractionRing.injective _ _), RepRing.mk_eq_zero]

theorem polyEmbed_comp : (polyEmbed (pα := pα) (n := n)).comp (HexMvPolyTheory.equiv).toRingHom =
    ofPolyHom := by
  ext p
  apply (equiv (n := n)).injective
  simp [polyEmbed, Poly.toModel, Poly.val]

@[simp] theorem polyEmbed_X (i : Fin n) : polyEmbed (pα := pα) (MvPolynomial.X i) = gen i := by
  change equiv.symm (algebraMap _ (KModel pα n) (RepRing.mk pα n (MvPolynomial.X i))) = gen i
  rw [RingEquiv.symm_apply_eq, equiv_apply, toModel_gen]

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
def recast {a b : ℕ} (x : K a) : K (pα := pα) b := if h : a = b then h ▸ x else 0

@[simp] theorem recast_self (x : K n) : recast (b := n) x = x := by simp [recast]

@[simp] theorem recast_eq_id : (recast : K n → K n) = id := funext recast_self

theorem denLcm_ne_zero {c : Poly n} (hc : c.val pα ≠ 0) (a : Frac n) :
    (a.denLcm pα c).val pα ≠ 0 := by
  unfold Frac.denLcm
  dsimp only
  split_ifs with h hq
  · exact hc
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or, isZeroAlpha_iff] at h
    rw [Poly.val_mul]
    refine _root_.mul_ne_zero hc fun h0 => h.1 ?_
    rw [← beq_iff_eq.mp hq, Poly.val_mul, h0, zero_mul]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or, isZeroAlpha_iff] at h
    rw [Poly.val_mul]
    exact _root_.mul_ne_zero hc h.1

/-- `k c` for a multiple `c` of `c₀` and of the denominators of representatives of the elements
of `xs`, with a nonzero value. The target has at most one element, so the result does not depend
on the representatives. -/
def withDenMultiple {T : Sort*} [Subsingleton T] :
    List (K n) → (c₀ : Poly n) → c₀.val pα ≠ 0 → ((c : Poly n) → c.val pα ≠ 0 → T) → T
  | [], c₀, h₀, k => k c₀ h₀
  | x :: xs, c₀, h₀, k => Quotient.recOnSubsingleton (motive := fun _ => T) x fun a =>
    withDenMultiple xs (a.denLcm pα c₀) (denLcm_ne_zero h₀ a) k

/-- A positive integer is not `0` in the tower. -/
theorem natCast_ne_zero {m j : ℕ} (hj : j ≠ 0) : (j : K (pα := pα) m) ≠ 0 := by
  intro h
  have h1 := congrArg K.toModel h
  rw [toModel_natCast, toModel_zero, ← Int.cast_natCast, ← Poly.toModel_C,
    Poly.toModel_eq_zero_iff, Poly.val_eq_zero, Poly.C, HexMvPolyTheory.toMvPolynomial_C,
    repEval_C, MvPolynomial.C_eq_zero, ← map_zero ZAlpha.ofInt] at h1
  exact hj (by exact_mod_cast ZAlpha.ofInt_injective h1)

/-- The tower has characteristic `0`. -/
instance instCharZero {m : ℕ} : CharZero (K (pα := pα) m) :=
  charZero_of_inj_zero fun j hj => by
    by_contra h
    exact natCast_ne_zero h hj

end K

end SympyProofs.Calculus.RischExpLog
