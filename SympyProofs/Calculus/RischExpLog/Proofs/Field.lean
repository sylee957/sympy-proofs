module

public import SympyProofs.Calculus.RischExpLog.Programs.Fraction
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The field `K Γ n`: the values of representatives, the quotient with its `Field` instance, and
its inclusion in `K Γ (n + 1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! The value of a representative. A polynomial in the variables of `K Γ n` has its value in
`RepRing Γ n`, the polynomials over `ℤ` modulo `p(α)`.

* `p(α)` stays irreducible when generators are added (`Consts.prime_mv`), so `RepRing Γ n` is a
  domain.
* `p(α)` is monic in `α`, so a nonzero multiple of it has degree at least `e` in `α`: a
  polynomial of lower degree is determined by its value, and `reduce`, which keeps the value and
  leaves a degree below `e` (`Consts.reduce_spec`), decides equality (`Consts.reduce_eq_iff`).
* The new variable `0` of `lift` sends `p(α)` to itself, so `RepRing Γ n` is inside
  `RepRing Γ (n + 1)`, and the derivative of `p(α)` in a generator is `0`. -/

section RepPart

open HexPolyTheory (toPolynomial toPolynomial_C toPolynomial_add toPolynomial_mul
  toPolynomial_scale)

open Hex
open scoped HexMvPolyTheory

/-- `lastEquiv` commutes with a new variable `0`. -/
theorem lastEquiv_mvLift {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℤ) :
    lastEquiv ℤ (Poly.mvLift P) = (lastEquiv ℤ P).map Poly.mvLift := by
  have h : (lastEquiv ℤ).toRingHom.comp (Poly.mvLift (R := ℤ) (n := k + 1)) =
      (Polynomial.mapRingHom Poly.mvLift).comp (lastEquiv ℤ).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    change lastEquiv ℤ (Poly.mvLift (MvPolynomial.X i)) =
      (lastEquiv ℤ (MvPolynomial.X i)).map Poly.mvLift
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Poly.mvLift_X, Fin.succ_last, lastEquiv_X_last, lastEquiv_X_last, Polynomial.map_X]
    · rw [Poly.mvLift_X, Fin.succ_castSucc, lastEquiv_X_castSucc, lastEquiv_X_castSucc,
        Polynomial.map_C, Poly.mvLift_X]
  exact RingHom.congr_fun h P

namespace Consts

variable (Γ : Consts) (n : ℕ)

/-- `p(α)` in Mathlib's polynomials. -/
noncomputable def mv : MvPolynomial (Fin (Γ.vars n)) ℤ := HexMvPolyTheory.toMvPolynomial (Γ.poly n)

theorem mv_succ : Γ.mv (n + 1) = Poly.mvLift (Γ.mv n) := Poly.toMvPolynomial_lift _

theorem lastEquiv_mv : lastEquiv ℤ (Γ.mv n) =
    HexMvPolyTheory.recursiveMap (Poly.toLast (Γ.poly n)) :=
  Poly.lastEquiv_toMvPolynomial _

theorem lastEquiv_mv_zero : lastEquiv ℤ (Γ.mv 0) = HexMvPolyTheory.recursiveMap Γ.p :=
  (Γ.lastEquiv_mv 0).trans (congrArg _ (Poly.toLast_ofLast Γ.p))

/-- `p(α)` is irreducible at every height. -/
theorem prime_mv : Prime (Γ.mv n) := by
  induction n with
  | zero =>
    refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
    refine (MulEquiv.irreducible_iff (lastEquiv ℤ)).mp ?_
    exact Γ.lastEquiv_mv_zero ▸ Γ.irreducible
  | succ n ih =>
    rw [mv_succ]
    exact (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℤ _).symm).mpr
      (Polynomial.prime_C_iff.mpr ih)

/-- `p(α)` is monic in `α` at every height. -/
theorem monic_mv : (lastEquiv ℤ (Γ.mv n)).Monic := by
  induction n with
  | zero => exact Γ.lastEquiv_mv_zero ▸ Γ.monic
  | succ n ih =>
    rw [mv_succ]
    exact (lastEquiv_mvLift _).symm ▸ ih.map _

/-- `p(α)` has degree `e` in `α`. -/
theorem natDegree_mv : (lastEquiv ℤ (Γ.mv n)).natDegree = Γ.deg := by
  induction n with
  | zero =>
    refine (congrArg _ Γ.lastEquiv_mv_zero).trans ?_
    rw [Bridge.recursiveMap_eq, Polynomial.natDegree_map_eq_of_injective
      (HexMvPolyTheory.equiv (cmp := lexArray)).injective, HexPolyTheory.natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one, deg]
  | succ n ih =>
    rw [mv_succ]
    exact (congrArg _ (lastEquiv_mvLift _)).trans (((Γ.monic_mv n).natDegree_map _).trans ih)

theorem deg_pos : 0 < Γ.deg := by
  rw [← Γ.natDegree_mv 0, (Γ.monic_mv 0).natDegree_pos, Γ.lastEquiv_mv_zero]
  exact fun h => Γ.irreducible.not_isUnit (h ▸ isUnit_one)

end Consts

variable {Γ : Consts} {n : ℕ}

/-- The polynomials in the variables of `K Γ n` modulo `p(α)`. -/
def RepRing (Γ : Consts) (n : ℕ) : Type :=
  MvPolynomial (Fin (Γ.vars n)) ℤ ⧸ Ideal.span {Γ.mv n}

noncomputable instance : CommRing (RepRing Γ n) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin (Γ.vars n)) ℤ ⧸ Ideal.span {Γ.mv n}))

instance : IsDomain (RepRing Γ n) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (Γ.prime_mv n).ne_zero).mpr (Γ.prime_mv n))

namespace RepRing

/-- A polynomial over `ℤ` in `RepRing Γ n`. -/
noncomputable def mk (Γ : Consts) (n : ℕ) : MvPolynomial (Fin (Γ.vars n)) ℤ →+* RepRing Γ n :=
  Ideal.Quotient.mk _

theorem mk_surjective : Function.Surjective (mk Γ n) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {P : MvPolynomial (Fin (Γ.vars n)) ℤ} : mk Γ n P = 0 ↔ Γ.mv n ∣ P :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem mk_eq_mk {P Q : MvPolynomial (Fin (Γ.vars n)) ℤ} :
    mk Γ n P = mk Γ n Q ↔ Γ.mv n ∣ P - Q := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

/-- A ring homomorphism from the polynomials that sends `p(α)` to `0`, on `RepRing Γ n`. -/
noncomputable def eval {S : Type*} [CommRing S] (f : MvPolynomial (Fin (Γ.vars n)) ℤ →+* S)
    (h : f (Γ.mv n) = 0) : RepRing Γ n →+* S :=
  Ideal.Quotient.lift _ f fun P hP => by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, h, zero_mul]

@[simp] theorem eval_mk {S : Type*} [CommRing S] (f : MvPolynomial (Fin (Γ.vars n)) ℤ →+* S)
    (h : f (Γ.mv n) = 0) (P : MvPolynomial (Fin (Γ.vars n)) ℤ) : eval f h (mk Γ n P) = f P :=
  Ideal.Quotient.lift_mk _ _ _

/-- `eval f` is injective when `f` sends only the multiples of `p(α)` to `0`. -/
theorem eval_injective {S : Type*} [CommRing S] {f : MvPolynomial (Fin (Γ.vars n)) ℤ →+* S}
    (h : f (Γ.mv n) = 0) (hf : ∀ P, f P = 0 → Γ.mv n ∣ P) : Function.Injective (eval f h) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := mk_surjective z
  exact mk_eq_zero.mpr (hf P ((eval_mk f h P).symm.trans hz))

end RepRing

/-- The value of a representative of `K Γ n`. -/
noncomputable def Poly.val (Γ : Consts) {n : ℕ} (p : Poly (Γ.vars n)) : RepRing Γ n :=
  RepRing.mk Γ n (HexMvPolyTheory.toMvPolynomial p)

namespace Poly

@[simp] theorem val_zero : (0 : Poly (Γ.vars n)).val Γ = 0 := by simp [val]

@[simp] theorem val_add (p q : Poly (Γ.vars n)) : (p + q).val Γ = p.val Γ + q.val Γ := by
  simp [val]

@[simp] theorem val_mul (p q : Poly (Γ.vars n)) : (p * q).val Γ = p.val Γ * q.val Γ := by
  simp [val]

@[simp] theorem val_neg (p : Poly (Γ.vars n)) : (-p).val Γ = -p.val Γ := by simp [val]

@[simp] theorem val_sub (p q : Poly (Γ.vars n)) : (p - q).val Γ = p.val Γ - q.val Γ := by
  simp [val]

@[simp] theorem val_pow (p : Poly (Γ.vars n)) (k : ℕ) : (p ^ k).val Γ = p.val Γ ^ k := by
  simp [val]

@[simp] theorem val_C (c : ℤ) : (C c : Poly (Γ.vars n)).val Γ = c := by
  simp [val, C, eq_intCast MvPolynomial.C c]

theorem val_eq_val {p q : Poly (Γ.vars n)} : p.val Γ = q.val Γ ↔
    Γ.mv n ∣ HexMvPolyTheory.toMvPolynomial p - HexMvPolyTheory.toMvPolynomial q :=
  RepRing.mk_eq_mk

theorem val_surjective : Function.Surjective (Poly.val Γ (n := n)) := fun z => by
  obtain ⟨P, rfl⟩ := RepRing.mk_surjective z
  obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
  exact ⟨p, rfl⟩

/-- `p(α) = 0`. -/
theorem val_poly : (Γ.poly n).val Γ = 0 := RepRing.mk_eq_zero.mpr dvd_rfl

end Poly

namespace Consts

/-- **Reduction keeps the value**, and leaves a degree below `e` in `α`. -/
theorem reduce_spec (q : Poly (Γ.vars n)) :
    (Γ.reduce q).val Γ = q.val Γ ∧
      (lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial (Γ.reduce q))).degree <
        (lastEquiv ℤ (Γ.mv n)).degree := by
  have hdeg : ∀ A : Poly (Γ.vars n), (Poly.toLast A).size ≤ Γ.deg →
      (lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial A)).degree <
        (lastEquiv ℤ (Γ.mv n)).degree := fun A hA => by
    rw [Polynomial.degree_eq_natDegree (Γ.monic_mv n).ne_zero, Γ.natDegree_mv,
      Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Poly.lastEquiv_toMvPolynomial, Bridge.recursiveMap_eq, Polynomial.coeff_map,
      HexPolyTheory.coeff_toPolynomial, DensePoly.coeff_eq_zero_of_size_le A.toLast (by omega)]
    exact map_zero _
  unfold reduce
  split
  · exact ⟨rfl, hdeg _ (Poly.size_toLast_le (by assumption))⟩
  have hM : HexMvPolyTheory.recursiveMap (Poly.toLast (Γ.poly n)) = lastEquiv ℤ (Γ.mv n) :=
    (Γ.lastEquiv_mv n).symm
  have hP : Poly.toLast (Γ.poly n) ≠ 0 := fun h => (Γ.monic_mv n).ne_zero (by
    rw [← hM, h]; exact HexMvPolyTheory.recursiveMap_zero)
  have hmap := Bridge.recursiveMap_eq (Poly.toLast (Γ.poly n))
  have hinj := (HexMvPolyTheory.equiv (n := Γ.m + n) (R := ℤ) (cmp := lexArray)).injective
  have hlc : (Poly.toLast (Γ.poly n)).leadingCoeff = 1 := by
    rw [← HexPolyTheory.leadingCoeff_toPolynomial]
    apply hinj
    have := (Γ.monic_mv n).leadingCoeff
    rw [← hM, hmap, Polynomial.leadingCoeff_map_of_injective hinj] at this
    exact this.trans (map_one _).symm
  have hsize : (Poly.toLast (Γ.poly n)).size - 1 = Γ.deg := by
    rw [← DensePoly.natDegree_eq_size_sub_one, ← HexPolyTheory.natDegree_toPolynomial,
      ← Γ.natDegree_mv n, ← hM, hmap, Polynomial.natDegree_map_eq_of_injective hinj]
  refine ⟨?_, hdeg _ ?_⟩
  · by_cases hlt : (Poly.toLast q).size < (Poly.toLast (Γ.poly n)).size
    · rw [DensePoly.pseudoDivMod_of_size_lt _ _ hlt, Poly.ofLast_toLast]
    · have h := DensePoly.pseudoDivMod_reconstruct (Poly.toLast q) _ hP (by omega)
      generalize DensePoly.pseudoDivMod (Poly.toLast q) (Poly.toLast (Γ.poly n)) = r at h ⊢
      rw [hlc, one_pow] at h
      refine RepRing.mk_eq_mk.mpr ((map_dvd_iff (lastEquiv ℤ)).mp ?_)
      have h' := congrArg HexMvPolyTheory.recursiveMap h
      rw [HexMvPolyTheory.recursiveMap_add, HexMvPolyTheory.recursiveMap_mul, hM,
        Bridge.recursiveMap_eq (DensePoly.scale _ _), toPolynomial_scale, map_one, one_mul,
        ← Bridge.recursiveMap_eq, ← Poly.lastEquiv_toMvPolynomial] at h'
      rw [map_sub, Poly.lastEquiv_toMvPolynomial (Poly.ofLast r.2), Poly.toLast_ofLast, h']
      exact ⟨-HexMvPolyTheory.recursiveMap r.1, by ring⟩
  · rw [Poly.toLast_ofLast]
    have := DensePoly.pseudoDivMod_remainder_lt (Poly.toLast q) _ hP
    omega

/-- **Reduction keeps the value.** -/
theorem val_reduce (q : Poly (Γ.vars n)) : (Γ.reduce q).val Γ = q.val Γ := (reduce_spec q).1

/-- Two representatives reduce to the same polynomial exactly when their values are equal. -/
theorem reduce_eq_iff (p q : Poly (Γ.vars n)) : Γ.reduce p = Γ.reduce q ↔ p.val Γ = q.val Γ := by
  refine ⟨fun h => by rw [← val_reduce p, h, val_reduce], fun h => ?_⟩
  rw [← val_reduce p, ← val_reduce q, Poly.val_eq_val, ← map_dvd_iff (lastEquiv ℤ), map_sub] at h
  refine HexMvPolyTheory.toMvPolynomial_injective ((lastEquiv ℤ).injective (sub_eq_zero.mp ?_))
  by_contra hne
  exact (Γ.monic_mv n).not_dvd_of_degree_lt hne (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    (max_lt (reduce_spec p).2 (reduce_spec q).2)) h

theorem reduce_zero : Γ.reduce (0 : Poly (Γ.vars n)) = 0 := by
  have h : Poly.degLast (0 : Poly (Γ.vars n)) < Γ.deg := by
    simpa [Poly.degLast] using Γ.deg_pos
  simp [reduce, h]

/-- **`isZero` decides whether the value is `0`.** -/
theorem isZero_iff (q : Poly (Γ.vars n)) : Γ.isZero q = true ↔ q.val Γ = 0 := by
  rw [isZero, beq_iff_eq, Poly.termCount_eq_zero_iff, ← reduce_zero, reduce_eq_iff, Poly.val_zero]

end Consts

/-- `RepRing Γ n` inside `RepRing Γ (n + 1)`, through the new variable `0`. -/
noncomputable def RepRing.lift : RepRing Γ n →+* RepRing Γ (n + 1) :=
  RepRing.eval ((RepRing.mk Γ (n + 1)).comp Poly.mvLift)
    (RepRing.mk_eq_zero.mpr (Γ.mv_succ n).dvd)

@[simp] theorem RepRing.lift_mk (P : MvPolynomial (Fin (Γ.vars n)) ℤ) :
    RepRing.lift (RepRing.mk Γ n P) = RepRing.mk Γ (n + 1) (Poly.mvLift P) :=
  RepRing.eval_mk _ _ _

theorem RepRing.lift_injective : Function.Injective (RepRing.lift (Γ := Γ) (n := n)) :=
  RepRing.eval_injective _ fun P hP => by
    have h := (map_dvd_iff (MvPolynomial.finSuccEquiv ℤ _)).mpr (RepRing.mk_eq_zero.mp hP)
    rw [Γ.mv_succ] at h
    change MvPolynomial.finSuccEquiv ℤ _ (Poly.mvLift _) ∣
      MvPolynomial.finSuccEquiv ℤ _ (Poly.mvLift P) at h
    rw [Poly.finSuccEquiv_mvLift, Poly.finSuccEquiv_mvLift] at h
    simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h 0

theorem Poly.val_lift (p : Poly (Γ.vars n)) :
    (Poly.lift p : Poly (Γ.vars (n + 1))).val Γ = RepRing.lift (p.val Γ) := by
  rw [Poly.val, Poly.val, RepRing.lift_mk]
  exact congrArg _ (Poly.toMvPolynomial_lift p)

end RepPart

/-! The field `K Γ n` of a tower with `n` variables, `α` last when there is an algebraic constant:
fractions of two polynomials in the variables, as a quotient of `Frac Γ n` by equality of value in
`KModel Γ n`, the field of fractions of `RepRing Γ n`. Its field instance is the arithmetic of
`Programs/Fraction`, and its laws are transported from that fraction field. -/

section FieldLawsPart

open Hex
open scoped HexMvPolyTheory

/-- The rational functions in `n` variables over `R`: the fractions of Mathlib's polynomials.
Over `ℤ` it is the model of `K Γ n`, and over a field `k` the model of a tower. It is a
definition, so that all of its algebra comes from the instances below. -/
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

variable {n : ℕ} {Γ : Consts}

/-- The model of `K Γ n`: the field of fractions of `RepRing Γ n`, the polynomials over `ℤ` in the
variables of `K Γ n` modulo the multiples of `p(α)`. -/
def KModel (Γ : Consts) (n : ℕ) : Type := FractionRing (RepRing Γ n)

namespace KModel

noncomputable instance : Field (KModel Γ n) :=
  inferInstanceAs (Field (FractionRing (RepRing Γ n)))

noncomputable instance : Algebra (RepRing Γ n) (KModel Γ n) :=
  inferInstanceAs (Algebra _ (FractionRing (RepRing Γ n)))

instance : IsFractionRing (RepRing Γ n) (KModel Γ n) :=
  inferInstanceAs (IsFractionRing _ (FractionRing (RepRing Γ n)))

/-- `KModel Γ n` inside `KModel Γ (n + 1)`, through the new variable `0`. -/
noncomputable def lift : KModel Γ n →+* KModel Γ (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (RepRing Γ (n + 1)) (KModel Γ (n + 1))).comp RepRing.lift)
    ((IsFractionRing.injective _ (KModel Γ (n + 1))).comp RepRing.lift_injective)

theorem lift_algebraMap (z : RepRing Γ n) :
    lift (algebraMap (RepRing Γ n) (KModel Γ n) z) =
      algebraMap (RepRing Γ (n + 1)) (KModel Γ (n + 1)) (RepRing.lift z) :=
  IsFractionRing.lift_algebraMap _ _

end KModel

namespace Poly

/-- A polynomial in the variables of `K Γ n` as an element of the model. -/
noncomputable def toModel (p : Poly (Γ.vars n)) : KModel Γ n :=
  algebraMap (RepRing Γ n) (KModel Γ n) (p.val Γ)

@[simp] theorem toModel_zero : (0 : Poly (Γ.vars n)).toModel (Γ := Γ) = 0 := by simp [toModel]

@[simp] theorem toModel_C (c : ℤ) : (C c : Poly (Γ.vars n)).toModel (Γ := Γ) = c := by
  rw [toModel, val_C, map_intCast]

@[simp] theorem toModel_one : (1 : Poly (Γ.vars n)).toModel (Γ := Γ) = 1 := by
  have h : (1 : Poly (Γ.vars n)) = C 1 := rfl
  rw [h, toModel_C, Int.cast_one]

@[simp] theorem toModel_add (p q : Poly (Γ.vars n)) :
    (p + q).toModel (Γ := Γ) = p.toModel + q.toModel := by
  simp [toModel]

@[simp] theorem toModel_mul (p q : Poly (Γ.vars n)) :
    (p * q).toModel (Γ := Γ) = p.toModel * q.toModel := by
  simp [toModel]

@[simp] theorem toModel_neg (p : Poly (Γ.vars n)) : (-p).toModel (Γ := Γ) = -p.toModel := by
  simp [toModel]

@[simp] theorem toModel_sub (p q : Poly (Γ.vars n)) :
    (p - q).toModel (Γ := Γ) = p.toModel - q.toModel := by
  simp [toModel]

@[simp] theorem toModel_pow (p : Poly (Γ.vars n)) (k : ℕ) :
    (p ^ k).toModel (Γ := Γ) = p.toModel ^ k := by
  simp [toModel]

theorem toModel_eq_zero_iff {p : Poly (Γ.vars n)} : p.toModel (Γ := Γ) = 0 ↔ p.val Γ = 0 :=
  (map_eq_zero_iff _ (IsFractionRing.injective _ _))

theorem toModel_eq_iff {p q : Poly (Γ.vars n)} :
    p.toModel (Γ := Γ) = q.toModel ↔ p.val Γ = q.val Γ :=
  (IsFractionRing.injective _ _).eq_iff

@[simp] theorem toModel_reduceConst (p : Poly (Γ.vars n)) :
    (Γ.reduce p).toModel (Γ := Γ) = p.toModel := by
  rw [toModel, Consts.val_reduce, toModel]

theorem isZero_iff_toModel (p : Poly (Γ.vars n)) :
    Γ.isZero p = true ↔ p.toModel (Γ := Γ) = 0 := by
  rw [Γ.isZero_iff, toModel_eq_zero_iff]

theorem toModel_C_one : (C 1 : Poly (Γ.vars n)).toModel (Γ := Γ) = 1 := by simp

theorem mul_ne_zero {p q : Poly (Γ.vars n)} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := fun h => by
  have h' := congrArg HexMvPolyTheory.toMvPolynomial h
  rw [HexMvPolyTheory.toMvPolynomial_mul, HexMvPolyTheory.toMvPolynomial_zero,
    _root_.mul_eq_zero] at h'
  rcases h' with h' | h'
  · exact hp (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))
  · exact hq (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))

theorem toModel_lift (p : Poly (Γ.vars n)) : (lift p).toModel (Γ := Γ) = KModel.lift p.toModel := by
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
noncomputable def toModel (a : Frac Γ n) : KModel Γ n := a.num.toModel / a.den.toModel

@[simp] theorem toModel_mk (p q : Poly (Γ.vars n)) :
    (⟨p, q⟩ : Frac Γ n).toModel (Γ := Γ) = p.toModel / q.toModel :=
  rfl

@[simp] theorem toModel_zero : (zero : Frac Γ n).toModel (Γ := Γ) = 0 := by simp [zero]

@[simp] theorem toModel_one : (one : Frac Γ n).toModel (Γ := Γ) = 1 := by simp [one]

@[simp] theorem toModel_ofPoly (p : Poly (Γ.vars n)) :
    (ofPoly p).toModel (Γ := Γ) = p.toModel := by
  simp [ofPoly]

@[simp] theorem toModel_norm (a : Frac Γ n) : (a.norm).toModel (Γ := Γ) = a.toModel := by
  unfold norm
  split
  · rename_i h
    rw [Poly.isZero_iff_toModel] at h
    simp [toModel, h, zero]
  · rfl

theorem norm_den_ne_zero (a : Frac Γ n) : (a.norm).den.toModel (Γ := Γ) ≠ 0 := by
  unfold norm
  split
  · simp [zero]
  · rename_i h
    rwa [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZero_iff_toModel] at h

/-- A fraction is `0` exactly when its numerator or its denominator reduces to `0`. -/
theorem toModel_eq_zero_iff (a : Frac Γ n) :
    a.toModel (Γ := Γ) = 0 ↔ (Γ.isZero a.num || Γ.isZero a.den) = true := by
  simp only [Bool.or_eq_true, Poly.isZero_iff_toModel, toModel, div_eq_zero_iff]

theorem sameValue_iff (a b : Frac Γ n) :
    a.sameValue b = true ↔ a.toModel (Γ := Γ) = b.toModel := by
  have ha := toModel_eq_zero_iff (Γ := Γ) a
  have hb := toModel_eq_zero_iff (Γ := Γ) b
  unfold sameValue
  dsimp only
  split_ifs with hz h
  · rw [Bool.and_eq_true, ← ha, ← hb]
    rcases Bool.or_eq_true _ _ ▸ hz with hz | hz
    · rw [ha.mpr hz]
      exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
    · rw [hb.mpr hz]
      exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [beq_iff_eq, toModel, toModel, h.1, h.2, Poly.toModel_C_one, div_one, div_one,
      Consts.reduce_eq_iff, Poly.toModel_eq_iff]
  · simp only [Bool.or_eq_true, Poly.isZero_iff_toModel, not_or] at hz
    rw [beq_iff_eq, Consts.reduce_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul,
      Poly.toModel_mul, toModel, toModel, div_eq_div_iff hz.1.2 hz.2.2]

@[simp] theorem toModel_neg (a : Frac Γ n) : a.neg.toModel (Γ := Γ) = -a.toModel := by
  simp [neg, toModel, neg_div]

@[simp] theorem toModel_npow (a : Frac Γ n) (k : ℕ) :
    (a.npow k).toModel (Γ := Γ) = a.toModel ^ k := by
  simp [npow, toModel, div_pow]

@[simp] theorem toModel_ofInt (k : ℤ) : (ofInt k : Frac Γ n).toModel (Γ := Γ) = k := by
  simp [ofInt]

@[simp] theorem toModel_lift (a : Frac Γ n) :
    a.lift.toModel (Γ := Γ) = KModel.lift a.toModel := by
  simp [lift, toModel, Poly.toModel_lift, map_div₀]

@[simp] theorem toModel_unitNorm (a : Frac Γ n) :
    a.unitNorm.toModel (Γ := Γ) = a.toModel := by
  unfold unitNorm
  dsimp only
  split
  · rfl
  · have hu : (Poly.C (normUnit (MvPoly.leadingCoeff a.den) : ℤ) : Poly (Γ.vars n)).toModel
        (Γ := Γ) ≠ 0 := by
      rw [Poly.toModel_C]
      exact ((Units.isUnit _).map (Int.castRingHom (KModel Γ n))).ne_zero
    rw [toModel_mk, Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hu]
    rfl

theorem toModel_cancel (p q g : Poly (Γ.vars n)) (hq : q.toModel (Γ := Γ) ≠ 0) :
    (cancel p q g).toModel (Γ := Γ) = p.toModel / q.toModel := by
  unfold cancel
  rw [toModel_unitNorm]
  split
  · rfl
  · dsimp only
    generalize Poly.exactDiv _ p g = p'
    generalize Poly.exactDiv _ q g = q'
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel (Γ := Γ) ≠ 0 := fun h0 =>
        hq (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
      rw [toModel_mk]
      conv_rhs => rw [← h1, ← h2]
      rw [Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hg]
    · rfl

@[simp] theorem toModel_reduce (p q : Poly (Γ.vars n)) :
    (reduce p q).toModel (Γ := Γ) = p.toModel / q.toModel := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZero_iff_toModel] at h
    rcases h with h | h <;> simp [h]
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZero_iff_toModel, not_or] at h
    split
    · rfl
    · exact toModel_cancel _ _ _ h.1

/-- **The inverse**: `den s / N` once `s num = N ≠ 0` checks modulo `p`, which is
`den / num`, and otherwise `den / num` itself. -/
@[simp] theorem toModel_inv (a : Frac Γ n) : (a.inv).toModel (Γ := Γ) = a.toModel⁻¹ := by
  unfold inv
  split
  · rename_i s N _
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨hN, hs⟩ := h
      rw [Consts.reduce_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul] at hs
      have hN' : N.toModel (Γ := Γ) ≠ 0 := by
        rwa [Ne, ← Poly.isZero_iff_toModel, Bool.not_eq_true]
      have hs0 : s.toModel (Γ := Γ) ≠ 0 := fun h0 => hN' (by rw [← hs, h0, zero_mul])
      rw [toModel_reduce, Poly.toModel_mul, toModel, ← hs, inv_div, mul_comm (s.toModel),
        mul_div_mul_right _ _ hs0]
    · simp [toModel]
  · simp [toModel]

@[simp] theorem toModel_zpow (a : Frac Γ n) (k : ℤ) :
    (a.zpow k).toModel (Γ := Γ) = a.toModel ^ k := by
  cases k with
  | ofNat k => simp [zpow]
  | negSucc k => simp [zpow, zpow_negSucc]

@[simp] theorem toModel_divPoly (a : Frac Γ n) (d s : Poly (Γ.vars n)) :
    (a.divPoly d s).toModel (Γ := Γ) = a.toModel / d.toModel := by
  unfold divPoly
  dsimp only
  split
  · rename_i h
    rw [Poly.isZero_iff_toModel, Poly.toModel_mul, _root_.mul_eq_zero] at h
    rcases h with h | h <;> simp [toModel, h, zero]
  · rename_i h
    rw [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZero_iff_toModel] at h
    rw [toModel_cancel _ _ _ h, Poly.toModel_mul, toModel, div_div]

@[simp] theorem toModel_add (a b : Frac Γ n) :
    (add a b).toModel (Γ := Γ) = a.toModel + b.toModel := by
  rw [← toModel_norm (Γ := Γ) a, ← toModel_norm (Γ := Γ) b]
  have ha := norm_den_ne_zero (Γ := Γ) a
  have hb := norm_den_ne_zero (Γ := Γ) b
  unfold add
  generalize a.norm = a at ha
  generalize b.norm = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_add, Poly.toModel_C_one, div_one,
      div_one, div_one]
  split
  · rename_i h
    have h : a.den = b.den := by simpa using h
    rw [toModel_reduce, toModel, toModel, Poly.toModel_add, h, add_div]
  · generalize Poly.gcd _ a.den b.den = g
    generalize hA : Poly.exactDiv _ a.den g = ad
    generalize hB : Poly.exactDiv _ b.den g = bd
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel (Γ := Γ) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, mul_zero])
      have had : ad.toModel (Γ := Γ) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, zero_mul])
      have hbd : bd.toModel (Γ := Γ) ≠ 0 := fun h0 =>
        hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
      have key : (Γ.reduce (a.num * bd + b.num * ad)).toModel (Γ := Γ) /
          (ad * b.den).toModel = a.toModel + b.toModel := by
        simp only [toModel, ← h1, ← h2, Poly.toModel_reduceConst, Poly.toModel_add,
          Poly.toModel_mul]
        field_simp
      have hden : (ad * b.den).toModel (Γ := Γ) ≠ 0 := by
        rw [Poly.toModel_mul]; exact _root_.mul_ne_zero had hb
      split
      · rw [toModel_unitNorm]; exact key
      · rw [toModel_cancel _ _ _ hden]; exact key
    · rw [toModel_reduce, toModel, toModel, Poly.toModel_add, Poly.toModel_mul, Poly.toModel_mul,
        Poly.toModel_mul, div_add_div _ _ ha hb, mul_comm b.num.toModel]

@[simp] theorem toModel_mul (a b : Frac Γ n) :
    (mul a b).toModel (Γ := Γ) = a.toModel * b.toModel := by
  rw [← toModel_norm (Γ := Γ) a, ← toModel_norm (Γ := Γ) b]
  have ha := norm_den_ne_zero (Γ := Γ) a
  have hb := norm_den_ne_zero (Γ := Γ) b
  unfold mul
  generalize a.norm = a at ha
  generalize b.norm = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_reduceConst, Poly.toModel_mul,
      Poly.toModel_C_one, div_one, div_one, div_one]
  generalize Poly.gcd _ a.num b.den = g₁
  generalize Poly.gcd _ b.num a.den = g₂
  generalize Poly.exactDiv _ a.num g₁ = an
  generalize Poly.exactDiv _ b.den g₁ = bd
  generalize Poly.exactDiv _ b.num g₂ = bn
  generalize Poly.exactDiv _ a.den g₂ = ad
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hg₁ : g₁.toModel (Γ := Γ) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
    have hg₂ : g₂.toModel (Γ := Γ) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, mul_zero])
    have hbd : bd.toModel (Γ := Γ) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
    have had : ad.toModel (Γ := Γ) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, zero_mul])
    rw [toModel_unitNorm, toModel_mk, toModel, toModel, Poly.toModel_reduceConst]
    conv_rhs => rw [← h1, ← h2, ← h3, ← h4]
    simp only [Poly.toModel_mul]
    field_simp
  · rw [toModel_reduce, toModel, toModel, Poly.toModel_reduceConst, Poly.toModel_mul,
      Poly.toModel_mul, div_mul_div_comm]

@[simp] theorem toModel_sub (a b : Frac Γ n) :
    (sub a b).toModel (Γ := Γ) = a.toModel - b.toModel := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem toModel_div (a b : Frac Γ n) :
    (div a b).toModel (Γ := Γ) = a.toModel / b.toModel := by
  simp [div, div_eq_mul_inv]

@[simp] theorem toModel_ofRat (q : ℚ) : (ofRat q : Frac Γ n).toModel (Γ := Γ) = q := by
  simp [ofRat, Rat.cast_def]

@[simp] theorem toModel_ofNNRat (q : ℚ≥0) :
    (ofNNRat q : Frac Γ n).toModel (Γ := Γ) = q := by
  simp [ofNNRat, NNRat.cast_def]

end Frac

/-- Fractions with the same value, compared by their reduced cross products. -/
def Frac.setoid (n : ℕ) : Setoid (Frac Γ n) where
  r a b := a.sameValue b = true
  iseqv := by
    refine ⟨fun a => (Frac.sameValue_iff a a).mpr rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · exact (Frac.sameValue_iff _ _).mpr ((Frac.sameValue_iff _ _).mp h).symm
    · exact (Frac.sameValue_iff _ _).mpr
        (((Frac.sameValue_iff _ _).mp h₁).trans ((Frac.sameValue_iff _ _).mp h₂))

/-- The field of a tower with `n` generators over the constants `Γ`. -/
def K (Γ : Consts) (n : ℕ) : Type :=
  Quotient (Frac.setoid (Γ := Γ) n)

namespace K

/-- The element a fraction stands for. -/
def mk (a : Frac Γ n) : K Γ n := Quotient.mk (Frac.setoid (Γ := Γ) n) a

/-- Two fractions stand for the same element exactly when their values agree. -/
theorem mk_eq_mk {a b : Frac Γ n} : mk (Γ := Γ) a = mk b ↔ a.toModel (Γ := Γ) = b.toModel :=
  Quotient.eq.trans (Frac.sameValue_iff a b)

/-- The value in the model. -/
noncomputable def toModel : K Γ n → KModel Γ n :=
  Quotient.lift Frac.toModel fun a b h => (Frac.sameValue_iff a b).mp h

@[simp] theorem toModel_mk (a : Frac Γ n) : toModel (mk (Γ := Γ) a) = a.toModel := rfl

theorem ind {motive : K Γ n → Prop} (h : ∀ a, motive (mk a)) (x : K Γ n) : motive x :=
  Quotient.inductionOn x h

theorem toModel_injective : Function.Injective (toModel (Γ := Γ) (n := n)) := by
  intro x y h
  induction x using ind
  induction y using ind
  exact mk_eq_mk.mpr h

/-- Equality is decided by the reduced cross products. -/
instance instDecidableEq : DecidableEq (K Γ n) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (a.sameValue b = true) ⟨fun h => Quotient.sound h, Quotient.exact⟩

theorem respects₁ {m : ℕ} {f : Frac Γ n → Frac Γ m} {g : KModel Γ n → KModel Γ m}
    (hf : ∀ a, (f a).toModel (Γ := Γ) = g a.toModel) :
    ∀ a a' : Frac Γ n, a.sameValue a' = true → (f a).sameValue (f a') = true :=
  fun a a' ha => (Frac.sameValue_iff _ _).mpr (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha])

theorem respects₂ {f : Frac Γ n → Frac Γ n → Frac Γ n}
    {g : KModel Γ n → KModel Γ n → KModel Γ n}
    (hf : ∀ a b, (f a b).toModel (Γ := Γ) = g a.toModel b.toModel) :
    ∀ a a' : Frac Γ n, a.sameValue a' = true → ∀ b b' : Frac Γ n, b.sameValue b' = true →
      (f a b).sameValue (f a' b') = true := fun a a' ha b b' hb =>
  (Frac.sameValue_iff _ _).mpr
    (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha, (Frac.sameValue_iff b b').mp hb])

/-- The negation. -/
def neg : K Γ n → K Γ n := Quotient.map Frac.neg (respects₁ Frac.toModel_neg)

/-- The inverse; `0` is its own inverse. -/
def inv : K Γ n → K Γ n := Quotient.map (Frac.inv) (respects₁ Frac.toModel_inv)

/-- The power with a natural exponent. -/
def npow (x : K Γ n) (k : ℕ) : K Γ n :=
  Quotient.map (Frac.npow · k)
    (respects₁ (g := fun y : KModel Γ n => y ^ k) (fun a => Frac.toModel_npow a k)) x

/-- The power with an integer exponent. -/
def zpow (x : K Γ n) (k : ℤ) : K Γ n :=
  Quotient.map (Frac.zpow · k)
    (respects₁ (g := fun y : KModel Γ n => y ^ k) (fun a => Frac.toModel_zpow a k)) x

/-- The integer `k`. -/
def ofInt (k : ℤ) : K Γ n := mk (Frac.ofInt k)

/-- A polynomial in the variables as an element of the field. -/
def ofPoly (p : Poly (Γ.vars n)) : K Γ n := mk (Frac.ofPoly p)

/-- Variable `i`: a generator for `i < n`, then the constants `γ₁, …, γₘ`, and `α` last. -/
def gen (i : Fin (Γ.vars n)) : K Γ n := ofPoly (Poly.X i)

/-- The algebraic constant `α`, the last variable. -/
def alpha : K Γ n := gen (Fin.last _)

@[simp] theorem toModel_negFn (x : K Γ n) : (neg x).toModel = -x.toModel := by
  induction x using ind
  exact Frac.toModel_neg _

@[simp] theorem toModel_invFn (x : K Γ n) : (inv x).toModel = x.toModel⁻¹ := by
  induction x using ind
  exact Frac.toModel_inv _

@[simp] theorem toModel_npowFn (x : K Γ n) (k : ℕ) : (npow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_npow _ _

@[simp] theorem toModel_zpowFn (x : K Γ n) (k : ℤ) : (zpow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_zpow _ _

@[simp] theorem toModel_ofIntFn (k : ℤ) : (ofInt k : K Γ n).toModel = k := Frac.toModel_ofInt k

@[simp] theorem toModel_ofPoly (p : Poly (Γ.vars n)) : (ofPoly p : K Γ n).toModel = p.toModel :=
  Frac.toModel_ofPoly p

@[simp] theorem toModel_gen (i : Fin (Γ.vars n)) :
    (gen i : K Γ n).toModel =
      algebraMap (RepRing Γ n) (KModel Γ n) (RepRing.mk Γ n (MvPolynomial.X i)) := by
  rw [gen, toModel_ofPoly, Poly.toModel, Poly.val, Poly.X, HexMvPolyTheory.toMvPolynomial_X]

theorem toModel_surjective : Function.Surjective (toModel (Γ := Γ) (n := n)) := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := RepRing Γ n) z
  obtain ⟨p, rfl⟩ := Poly.val_surjective (Γ := Γ) a
  obtain ⟨q, rfl⟩ := Poly.val_surjective (Γ := Γ) b
  exact ⟨mk ⟨p, q⟩, rfl⟩

/-- The field `K Γ n` inside `K Γ (n + 1)`: no dependence on the newest generator. Its body is
visible only in this file; others use `lift_mk`, `toModel_lift` and the characterization
`lift_spec`. -/
@[elab_without_expected_type, no_expose]
def lift : K Γ n → K Γ (n + 1) := Quotient.map Frac.lift (respects₁ Frac.toModel_lift)

/-- `lift` acts on a representative. -/
theorem lift_mk (a : Frac Γ n) : lift (mk (Γ := Γ) a) = mk a.lift := by
  unfold lift
  rfl

@[simp] theorem toModel_lift (x : K Γ n) : (lift x).toModel = KModel.lift x.toModel := by
  induction x using ind
  exact Frac.toModel_lift _

/-- The sum. -/
def add : K Γ n → K Γ n → K Γ n := Quotient.map₂ (Frac.add) (respects₂ Frac.toModel_add)

/-- The product. -/
def mul : K Γ n → K Γ n → K Γ n := Quotient.map₂ (Frac.mul) (respects₂ Frac.toModel_mul)

/-- The difference. -/
def sub : K Γ n → K Γ n → K Γ n := Quotient.map₂ (Frac.sub) (respects₂ Frac.toModel_sub)

/-- The quotient; division by `0` gives `0`. -/
def div : K Γ n → K Γ n → K Γ n := Quotient.map₂ (Frac.div) (respects₂ Frac.toModel_div)

/-- The rational number `q`. -/
def ofRat (q : ℚ) : K Γ n := mk (Frac.ofRat q)

/-- The nonnegative rational number `q`. -/
def ofNNRat (q : ℚ≥0) : K Γ n := mk (Frac.ofNNRat q)

@[simp] theorem toModel_addFn (x y : K Γ n) : (add x y).toModel = x.toModel + y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_add _ _

@[simp] theorem toModel_mulFn (x y : K Γ n) : (mul x y).toModel = x.toModel * y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_mul _ _

@[simp] theorem toModel_subFn (x y : K Γ n) : (sub x y).toModel = x.toModel - y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_sub _ _

@[simp] theorem toModel_divFn (x y : K Γ n) : (div x y).toModel = x.toModel / y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_div _ _

@[simp] theorem toModel_ofRatFn (q : ℚ) : (ofRat q : K Γ n).toModel = q := Frac.toModel_ofRat q

@[simp] theorem toModel_ofNNRatFn (q : ℚ≥0) : (ofNNRat q : K Γ n).toModel = q :=
  Frac.toModel_ofNNRat q

/-- `x / d` for a polynomial `d` in the variables, cancelled only by the common divisor
of the numerator and `s`. -/
def divPoly (x : K Γ n) (d s : Poly (Γ.vars n)) : K Γ n :=
  Quotient.map (Frac.divPoly · d s)
    (respects₁ (g := fun y : KModel Γ n => y / d.toModel)
      (fun a => Frac.toModel_divPoly a d s)) x

@[simp] theorem toModel_divPoly (x : K Γ n) (d s : Poly (Γ.vars n)) :
    (divPoly x d s).toModel = x.toModel / d.toModel := by
  induction x using ind
  exact Frac.toModel_divPoly _ _ _

/-- The field laws, transported from the model. The instance below takes its operations from
`Frac` and only its proofs from here. -/
@[instance_reducible] noncomputable def fieldLaws : Field (K Γ n) :=
  letI : Zero (K Γ n) := ⟨mk Frac.zero⟩
  letI : One (K Γ n) := ⟨mk Frac.one⟩
  letI : Add (K Γ n) := ⟨add⟩
  letI : Mul (K Γ n) := ⟨mul⟩
  letI : Neg (K Γ n) := ⟨neg⟩
  letI : Sub (K Γ n) := ⟨sub⟩
  letI : Inv (K Γ n) := ⟨inv⟩
  letI : Div (K Γ n) := ⟨div⟩
  letI : NatCast (K Γ n) := ⟨fun k => ofInt k⟩
  letI : IntCast (K Γ n) := ⟨ofInt⟩
  letI : NNRatCast (K Γ n) := ⟨ofNNRat⟩
  letI : RatCast (K Γ n) := ⟨ofRat⟩
  letI : SMul ℕ (K Γ n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℤ (K Γ n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℚ≥0 (K Γ n) := ⟨fun q x => mul (ofNNRat q) x⟩
  letI : SMul ℚ (K Γ n) := ⟨fun q x => mul (ofRat q) x⟩
  letI : Pow (K Γ n) ℕ := ⟨npow⟩
  letI : Pow (K Γ n) ℤ := ⟨zpow⟩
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
instance instField : Field (K Γ n) where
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
  add_assoc := by let _ := fieldLaws (Γ := Γ) (n := n); exact add_assoc
  zero_add := by let _ := fieldLaws (Γ := Γ) (n := n); exact zero_add
  add_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact add_zero
  nsmul_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact AddMonoid.nsmul_zero
  nsmul_succ := by let _ := fieldLaws (Γ := Γ) (n := n); exact AddMonoid.nsmul_succ
  add_comm := by let _ := fieldLaws (Γ := Γ) (n := n); exact add_comm
  mul_assoc := by let _ := fieldLaws (Γ := Γ) (n := n); exact mul_assoc
  one_mul := by let _ := fieldLaws (Γ := Γ) (n := n); exact one_mul
  mul_one := by let _ := fieldLaws (Γ := Γ) (n := n); exact mul_one
  npow_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact Monoid.npow_zero
  npow_succ := by let _ := fieldLaws (Γ := Γ) (n := n); exact Monoid.npow_succ
  zero_mul := by let _ := fieldLaws (Γ := Γ) (n := n); exact zero_mul
  mul_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact mul_zero
  left_distrib := by let _ := fieldLaws (Γ := Γ) (n := n); exact left_distrib
  right_distrib := by let _ := fieldLaws (Γ := Γ) (n := n); exact right_distrib
  natCast_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by let _ := fieldLaws (Γ := Γ) (n := n); exact AddMonoidWithOne.natCast_succ
  sub_eq_add_neg := by
    let _ := fieldLaws (Γ := Γ) (n := n); exact SubNegMonoid.sub_eq_add_neg
  zsmul_zero' := by let _ := fieldLaws (Γ := Γ) (n := n); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by let _ := fieldLaws (Γ := Γ) (n := n); exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by let _ := fieldLaws (Γ := Γ) (n := n); exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by let _ := fieldLaws (Γ := Γ) (n := n); exact neg_add_cancel
  intCast_ofNat := by let _ := fieldLaws (Γ := Γ) (n := n); exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by
    let _ := fieldLaws (Γ := Γ) (n := n); exact AddGroupWithOne.intCast_negSucc
  mul_comm := by let _ := fieldLaws (Γ := Γ) (n := n); exact mul_comm
  div_eq_mul_inv := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivInvMonoid.zpow_succ'
  zpow_neg' := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivInvMonoid.zpow_neg'
  exists_pair_ne := by let _ := fieldLaws (Γ := Γ) (n := n); exact exists_pair_ne _
  mul_inv_cancel := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.mul_inv_cancel
  inv_zero := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.inv_zero
  nnratCast_def := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.nnratCast_def
  nnqsmul_def := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.nnqsmul_def
  ratCast_def := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.ratCast_def
  qsmul_def := by let _ := fieldLaws (Γ := Γ) (n := n); exact DivisionRing.qsmul_def

@[simp] theorem toModel_zero : (0 : K Γ n).toModel (Γ := Γ) = 0 := Frac.toModel_zero

@[simp] theorem toModel_one : (1 : K Γ n).toModel (Γ := Γ) = 1 := Frac.toModel_one

@[simp] theorem toModel_add (x y : K Γ n) : (x + y).toModel = x.toModel + y.toModel :=
  toModel_addFn x y

@[simp] theorem toModel_mul (x y : K Γ n) : (x * y).toModel = x.toModel * y.toModel :=
  toModel_mulFn x y

@[simp] theorem toModel_neg (x : K Γ n) : (-x).toModel = -x.toModel := toModel_negFn x

@[simp] theorem toModel_sub (x y : K Γ n) : (x - y).toModel = x.toModel - y.toModel :=
  toModel_subFn x y

@[simp] theorem toModel_inv (x : K Γ n) : x⁻¹.toModel = x.toModel⁻¹ := toModel_invFn x

@[simp] theorem toModel_div (x y : K Γ n) : (x / y).toModel = x.toModel / y.toModel :=
  toModel_divFn x y

@[simp] theorem toModel_pow (x : K Γ n) (k : ℕ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_npowFn x k

@[simp] theorem toModel_zpow (x : K Γ n) (k : ℤ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_zpowFn x k

@[simp] theorem toModel_natCast (k : ℕ) : (k : K Γ n).toModel (Γ := Γ) = k := by
  change (ofInt k).toModel = _
  rw [toModel_ofIntFn, Int.cast_natCast]

@[simp] theorem toModel_intCast (k : ℤ) : (k : K Γ n).toModel (Γ := Γ) = k := toModel_ofIntFn k

@[simp] theorem toModel_ratCast (q : ℚ) : (q : K Γ n).toModel (Γ := Γ) = q := toModel_ofRatFn q

theorem ofPoly_add (p q : Poly (Γ.vars n)) : ofPoly (Γ := Γ) (p + q) = ofPoly p + ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_mul (p q : Poly (Γ.vars n)) : ofPoly (Γ := Γ) (p * q) = ofPoly p * ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_zero : ofPoly (Γ := Γ) (0 : Poly (Γ.vars n)) = 0 :=
  toModel_injective (by simp)

theorem ofPoly_C_one : ofPoly (Γ := Γ) (Poly.C 1 : Poly (Γ.vars n)) = 1 :=
  toModel_injective (by simp)

/-- `ofPoly p` is `0` exactly when the value of `p` is. -/
theorem ofPoly_eq_zero {p : Poly (Γ.vars n)} : ofPoly (Γ := Γ) p = 0 ↔ p.val Γ = 0 := by
  rw [← Poly.toModel_eq_zero_iff, ← toModel_ofPoly, ← toModel_zero (n := n)]
  exact toModel_injective.eq_iff.symm

/-- `isZero` decides whether `ofPoly` is `0`. -/
theorem isZero_iff_ofPoly (p : Poly (Γ.vars n)) :
    Γ.isZero p = true ↔ ofPoly (Γ := Γ) p = 0 :=
  (Γ.isZero_iff p).trans ofPoly_eq_zero.symm

theorem ofPoly_eq_ofPoly {p q : Poly (Γ.vars n)} :
    ofPoly (Γ := Γ) p = ofPoly q ↔ p.val Γ = q.val Γ := by
  rw [← Poly.toModel_eq_iff, ← toModel_ofPoly, ← toModel_ofPoly]
  exact toModel_injective.eq_iff.symm

/-- `ofPoly` as a ring homomorphism. -/
def ofPolyHom : Poly (Γ.vars n) →+* K Γ n where
  toFun := ofPoly
  map_one' := toModel_injective (by simp)
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

@[simp] theorem ofPolyHom_apply (p : Poly (Γ.vars n)) : ofPolyHom (Γ := Γ) p = ofPoly p := rfl

/-- The variable `xᵢ` is the polynomial `xᵢ`. -/
theorem gen_eq_ofPoly (i : Fin (Γ.vars n)) : gen (Γ := Γ) i = ofPoly (Poly.X i) := rfl

theorem divPoly_eq (x : K Γ n) (d s : Poly (Γ.vars n)) : divPoly x d s = x / ofPoly d :=
  toModel_injective (by simp)

/-- Every element is the fraction its representative stands for. -/
theorem mk_eq_div (a : Frac Γ n) : mk (Γ := Γ) a = ofPoly a.num / ofPoly a.den :=
  toModel_injective (by simp [Frac.toModel])

/-- The value in the model as a ring homomorphism. -/
noncomputable def toModelHom : K Γ n →+* KModel Γ n where
  toFun := toModel
  map_zero' := Frac.toModel_zero
  map_one' := Frac.toModel_one
  map_add' := toModel_addFn
  map_mul' := toModel_mulFn

@[simp] theorem toModelHom_apply (x : K Γ n) : toModelHom x = x.toModel := rfl

/-- `K Γ n` is the field of fractions of `RepRing Γ n`. -/
noncomputable def equiv : K Γ n ≃+* KModel Γ n :=
  RingEquiv.ofBijective toModelHom ⟨toModel_injective, toModel_surjective⟩

@[simp] theorem equiv_apply (x : K Γ n) : equiv x = x.toModel := rfl

/-- Polynomials in `n` variables into `K Γ n`. -/
noncomputable def polyEmbed : MvPolynomial (Fin (Γ.vars n)) ℤ →+* K Γ n :=
  (equiv (n := n)).symm.toRingHom.comp
    ((algebraMap (RepRing Γ n) (KModel Γ n)).comp (RepRing.mk Γ n))

theorem polyEmbed_eq_zero {P : MvPolynomial (Fin (Γ.vars n)) ℤ} :
    polyEmbed (Γ := Γ) P = 0 ↔ Γ.mv n ∣ P := by
  change (equiv (n := n)).symm (algebraMap _ (KModel Γ n) (RepRing.mk Γ n P)) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv (n := n)).symm.injective,
    map_eq_zero_iff _ (IsFractionRing.injective _ _), RepRing.mk_eq_zero]

theorem polyEmbed_comp : (polyEmbed (Γ := Γ) (n := n)).comp (HexMvPolyTheory.equiv).toRingHom =
    ofPolyHom := by
  ext p
  apply (equiv (n := n)).injective
  simp [polyEmbed, Poly.toModel, Poly.val]

@[simp] theorem polyEmbed_X (i : Fin (Γ.vars n)) :
    polyEmbed (Γ := Γ) (MvPolynomial.X i) = gen i := by
  change equiv.symm (algebraMap _ (KModel Γ n) (RepRing.mk Γ n (MvPolynomial.X i))) = gen i
  rw [RingEquiv.symm_apply_eq, equiv_apply, toModel_gen]

/-- `lift` as a ring homomorphism. -/
def liftHom : K Γ n →+* K Γ (n + 1) where
  toFun := lift
  map_one' := toModel_injective (by simp)
  map_mul' _ _ := toModel_injective (by simp)
  map_zero' := toModel_injective (by simp)
  map_add' _ _ := toModel_injective (by simp)

@[simp] theorem liftHom_apply (x : K Γ n) : liftHom x = lift x := rfl

/-- A positive integer is not `0` in the tower. -/
theorem natCast_ne_zero {j : ℕ} (hj : j ≠ 0) : (j : K Γ n) ≠ 0 := by
  intro h
  have h1 := congrArg K.toModel h
  rw [toModel_natCast, toModel_zero, ← Int.cast_natCast, ← Poly.toModel_C,
    Poly.toModel_eq_zero_iff, Poly.val, RepRing.mk_eq_zero, Poly.C,
    HexMvPolyTheory.toMvPolynomial_C, ← map_dvd_iff (lastEquiv ℤ), ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes] at h1
  have hc : (algebraMap ℤ (Polynomial (MvPolynomial (Fin (Γ.m + n)) ℤ)) j) =
      Polynomial.C (MvPolynomial.C (j : ℤ)) := rfl
  have hne : MvPolynomial.C (σ := Fin (Γ.m + n)) (j : ℤ) ≠ 0 := by simpa using hj
  refine (Γ.monic_mv n).not_dvd_of_degree_lt (q := _) ?_ ?_ h1
  · rw [hc]; simpa using hne
  · rw [hc, Polynomial.degree_C hne, Polynomial.degree_eq_natDegree (Γ.monic_mv n).ne_zero,
      Γ.natDegree_mv]
    exact_mod_cast Γ.deg_pos

/-- The tower has characteristic `0`. -/
instance instCharZero : CharZero (K Γ n) :=
  charZero_of_inj_zero fun j hj => by
    by_contra h
    exact natCast_ne_zero h hj

end K

end FieldLawsPart

/-! `lift` puts the field `K Γ n` inside `K Γ (n + 1)`, below the newest generator. Its body is
`@[no_expose]`: other files see `lift` through `lift_mk`, `toModel_lift` and the laws below.

It adds and multiplies, keeps `1`, and moves each variable `gen i` up to `gen i.succ`, which
leaves variable `0` to the newest generator and keeps `α` last (`LiftSpec`, `lift_spec`). It is
the only map that does (`lift_unique`): `K Γ n` is the field of fractions of a quotient of the
polynomials over `ℤ` in its variables, so a ring homomorphism out of it is determined at the
variables (`ringHom_ext`). -/

section LiftPart

variable {Γ : Consts}

namespace K

variable {n : ℕ}

/-- The variable `gen i` is the variable `i` of the model. -/
theorem equiv_gen (i : Fin (Γ.vars n)) :
    equiv (gen i : K Γ n) =
      algebraMap (RepRing Γ n) (KModel Γ n) (RepRing.mk Γ n (MvPolynomial.X i)) := by
  rw [equiv_apply, toModel_gen]

/-- Ring homomorphisms out of `K Γ n` are determined by their values at the variables. -/
theorem ringHom_ext {L : Type*} [Semiring L] {f g : K Γ n →+* L}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  have hm : f.comp equiv.symm.toRingHom = g.comp equiv.symm.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (RepRing Γ n))
      (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by
        change f (equiv.symm (algebraMap (RepRing Γ n) (KModel Γ n)
            (RepRing.mk Γ n (MvPolynomial.X i)))) =
          g (equiv.symm (algebraMap (RepRing Γ n) (KModel Γ n)
            (RepRing.mk Γ n (MvPolynomial.X i))))
        rw [← equiv_gen, RingEquiv.symm_apply_apply, h]))
  ext x
  obtain ⟨y, rfl⟩ := equiv.symm.surjective x
  exact RingHom.congr_fun hm y

/-- `lift` moves the variable `i` up to `i + 1`, below the newest generator `0`. -/
theorem lift_gen (i : Fin (Γ.vars n)) : lift (gen i : K Γ n) = gen i.succ := by
  apply toModel_injective
  rw [toModel_lift, toModel_gen, toModel_gen, KModel.lift_algebraMap, RepRing.lift_mk,
    Poly.mvLift_X]

/-- **The field `K Γ n` inside `K Γ (n + 1)`**, below the newest generator: a map that adds and
multiplies, keeps `1`, and moves each variable `gen i` up to `gen i.succ`. -/
structure LiftSpec (φ : K Γ n → K Γ (n + 1)) : Prop where
  /-- It keeps `1`. -/
  map_one : φ 1 = 1
  /-- It adds. -/
  map_add (x y : K Γ n) : φ (x + y) = φ x + φ y
  /-- It multiplies. -/
  map_mul (x y : K Γ n) : φ (x * y) = φ x * φ y
  /-- It moves each variable up by one. -/
  map_gen (i : Fin (Γ.vars n)) : φ (gen i) = gen i.succ

/-- **What `lift` is.** `lift` meets the specification of the field `K Γ n` inside `K Γ (n + 1)`. -/
theorem lift_spec : LiftSpec (lift (Γ := Γ) (n := n)) where
  map_one := map_one liftHom
  map_add := map_add liftHom
  map_mul := map_mul liftHom
  map_gen := lift_gen

/-- **`lift` is unique.** A map that meets the specification is `lift`: both are ring
homomorphisms out of `K Γ n`, and they agree at the variables. -/
theorem lift_unique {φ : K Γ n → K Γ (n + 1)} (h : LiftSpec φ) : φ = lift := by
  have hφ : RingHom.mk' ⟨⟨φ, h.map_one⟩, h.map_mul⟩ h.map_add = liftHom :=
    ringHom_ext fun i => (h.map_gen i).trans (lift_gen i).symm
  funext x
  exact RingHom.congr_fun hφ x

/-- `lift` is characterized by the specification. -/
theorem liftSpec_iff {φ : K Γ n → K Γ (n + 1)} : LiftSpec φ ↔ φ = lift :=
  ⟨lift_unique, fun h => h ▸ lift_spec⟩

end K

end LiftPart

end SympyProofs.Calculus.RischExpLog
