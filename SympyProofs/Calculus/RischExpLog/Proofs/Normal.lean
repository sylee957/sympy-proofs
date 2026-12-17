module

public import SympyProofs.Calculus.RischExpLog.Proofs.Model
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Normal polynomials, orders at an irreducible, and Liouville forms of reduced elements. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! Normal polynomials, and orders at a normal irreducible, for a step `F(θ)`, a field of fractions
`L` of `F[θ]`. The derivation of `F[θ]` applies `D` to the coefficients and sends `θ` to `t`:
`t = w` for a primitive `θ`, and `t = w θ` for a hyperexponential one.

* When the step adds no constants, every nonconstant `P` is normal, `P ∤ D P`, for a primitive `θ`,
  and every nonconstant `P` with `P(0) ≠ 0` for a hyperexponential one. A squarefree `d` whose
  irreducible factors are normal is coprime to `D d`.
* At an irreducible `P`, an element is integral when it is `a / b` with `P ∤ b`, a unit when also
  `P ∤ a`, and vanishes when `P ∣ a`. A nonzero `u` is `Pⁱ / Pʲ · u₀` with `u₀` a unit, so
  `D u / u − (i − j) D P / P` is integral.
* At a normal `P`, a derivative with a pole has a pole of order at least `2`. In a Liouville form
  `f = Σⱼ cⱼ D uⱼ / uⱼ + D v` of an `f` with at most a simple pole at `P`, the potential `v` has no
  pole at `P`, and `P f − c D P` vanishes at `P` for the constant `c = Σⱼ cⱼ (iⱼ − jⱼ)`.
* An element with no pole at any irreducible is a polynomial, and one with no pole at any
  irreducible other than `θ` is a polynomial divided by a power of `θ`. -/

section NormalPart

open Polynomial

section Delta

variable {F : Type} [Field F]

/-- The derivation of `F[X]` that applies `D` to the coefficients and sends `X` to `t`. -/
noncomputable def polyDelta (D : Derivation ℤ F F) (t : F[X]) : Derivation ℤ F[X] F[X] :=
  coeffDer D + (mkDerivation F t).restrictScalars ℤ

theorem polyDelta_apply (D : Derivation ℤ F F) (t p : F[X]) :
    polyDelta D t p = coeffDer D p + derivative p * t := by
  simp [polyDelta, mkDerivation_apply]

theorem polyDelta_C (D : Derivation ℤ F F) (t : F[X]) (a : F) :
    polyDelta D t (C a) = C (D a) := by
  rw [polyDelta_apply, coeffDer_C, derivative_C, zero_mul, add_zero]

theorem coeff_polyDelta_prim (D : Derivation ℤ F F) (w : F) (p : F[X]) (i : ℕ) :
    (polyDelta D (C w) p).coeff i = D (p.coeff i) + p.coeff (i + 1) * (i + 1) * w := by
  rw [polyDelta_apply, coeff_add, coeff_coeffDer, coeff_mul_C, coeff_derivative]

theorem coeffDer_X_pow (D : Derivation ℤ F F) (m : ℕ) : coeffDer D ((X : F[X]) ^ m) = 0 := by
  rw [Derivation.leibniz_pow, coeffDer_X, smul_zero, smul_zero]

theorem coeff_polyDelta_hexp (D : Derivation ℤ F F) (w : F) (p : F[X]) (i : ℕ) :
    (polyDelta D (C w * X) p).coeff i = D (p.coeff i) + i * w * p.coeff i := by
  rw [polyDelta_apply, coeff_add, coeff_coeffDer, ← mul_assoc]
  rcases i with _ | i
  · rw [coeff_mul_X_zero]
    simp
  · rw [coeff_mul_X, coeff_mul_C, coeff_derivative]
    push_cast
    ring

variable {L : Type} [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

theorem stepDer_algebraMap_delta (D : Derivation ℤ F F) (t p : F[X]) :
    stepDer D (algebraMap F[X] L t) (algebraMap F[X] L p) =
      algebraMap F[X] L (polyDelta D t p) := by
  rw [stepDer_algebraMap, polyDelta_apply, map_add, map_mul]

variable (F) in
/-- The step adds no constants: every constant of `L` comes from `F`. -/
def NoNewConstants (D : Derivation ℤ L L) : Prop :=
  ∀ x : L, D x = 0 → ∃ a : F, x = algebraMap F[X] L (C a)

/-- `P` is associated to a monic polynomial of the same degree whose divisibility of its
derivative is the same. -/
theorem dvd_delta_monic (D : Derivation ℤ F F) (t : F[X]) {P : F[X]} (hP : P ≠ 0)
    (h : P ∣ polyDelta D t P) :
    ∃ Q : F[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ (Q.coeff 0 = 0 ↔ P.coeff 0 = 0) ∧
      Q ∣ polyDelta D t Q := by
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  refine ⟨C P.leadingCoeff⁻¹ * P, monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
    by rw [natDegree_C_mul (inv_ne_zero hc)], ?_, ?_⟩
  · rw [coeff_C_mul, mul_eq_zero, or_iff_right (inv_ne_zero hc)]
  · have hQ : C P.leadingCoeff⁻¹ * P ∣ P :=
      ⟨C P.leadingCoeff, by rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]⟩
    refine hQ.trans ?_
    rw [Derivation.leibniz, polyDelta_C, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

/-- For a primitive `θ` with no new constants, every nonconstant polynomial is normal. -/
theorem prim_normal {D : Derivation ℤ F F} {w : F}
    (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) {P : F[X]}
    (hP : 0 < P.natDegree) : ¬ P ∣ polyDelta D (C w) P := by
  intro h
  obtain ⟨Q, hQm, hQd, -, hQ⟩ := dvd_delta_monic D (C w) (ne_zero_of_natDegree_gt hP) h
  rw [← hQd] at hP
  have hlt : (polyDelta D (C w) Q).natDegree < Q.natDegree := by
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt hP one_pos)
    rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < N + 1),
      zero_mul, zero_mul, add_zero]
    rcases Nat.lt_or_ge Q.natDegree N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
    · rw [show N = Q.natDegree by omega, ← leadingCoeff, hQm.leadingCoeff,
        Derivation.map_one_eq_zero]
  have h0 := eq_zero_of_dvd_of_natDegree_lt hQ hlt
  obtain ⟨a, ha⟩ := hc _ (by rw [stepDer_algebraMap_delta, h0, map_zero])
  have := congrArg natDegree (IsFractionRing.injective F[X] L ha)
  rw [natDegree_C] at this
  omega

/-- For a hyperexponential `θ` with no new constants, every nonconstant `P` with `P(0) ≠ 0` is
normal. -/
theorem hexp_normal {D : Derivation ℤ F F} {w : F}
    (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X)))) {P : F[X]}
    (hP : 0 < P.natDegree) (h0 : P.coeff 0 ≠ 0) : ¬ P ∣ polyDelta D (C w * X) P := by
  intro h
  obtain ⟨Q, hQm, hQd, hQ0, hQ⟩ := dvd_delta_monic D (C w * X) (ne_zero_of_natDegree_gt hP) h
  rw [← hQd] at hP
  replace h0 : Q.coeff 0 ≠ 0 := fun e => h0 (hQ0.mp e)
  set m := Q.natDegree with hm
  -- `D Q = m w Q`, by degree
  have hlt : (polyDelta D (C w * X) Q - C (m * w) * Q).natDegree < m := by
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt hP one_pos)
    rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul]
    rcases Nat.lt_or_ge m N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · rw [show N = m by omega, hm, ← leadingCoeff, hQm.leadingCoeff, Derivation.map_one_eq_zero]
      ring
  have hdvd : Q ∣ polyDelta D (C w * X) Q - C (m * w) * Q :=
    dvd_sub hQ (dvd_mul_left _ _)
  have heq := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdvd hlt)
  have hcoeff : D (Q.coeff 0) = m * w * Q.coeff 0 := by
    have := congrArg (fun p => p.coeff 0) heq
    simp only [coeff_polyDelta_hexp, coeff_C_mul] at this
    simpa using this
  -- then `Q(0) / θᵐ` is a constant
  have hX : algebraMap F[X] L (X ^ m) ≠ 0 := algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hconst : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L (C (Q.coeff 0)) / algebraMap F[X] L (X ^ m)) = 0 := by
    rw [der_div, stepDer_algebraMap_delta, stepDer_algebraMap_delta, polyDelta_C, hcoeff,
      polyDelta_apply, coeffDer_X_pow, derivative_X_pow, zero_add, div_eq_zero_iff]
    left
    rw [sub_eq_zero, ← map_mul, ← map_mul]
    congr 1
    rw [show (C (↑m * w * Q.coeff 0) : F[X]) = C (m : F) * C w * C (Q.coeff 0) by
      rw [← C_mul, ← C_mul]]
    rcases m with _ | m
    · simp
    · rw [pow_succ]
      push_cast
      ring
  obtain ⟨a, ha⟩ := hc _ hconst
  rw [div_eq_iff hX, ← map_mul] at ha
  have hpoly := IsFractionRing.injective F[X] L ha
  have hm' : (C (Q.coeff 0) : F[X]).coeff m = (C a * X ^ m).coeff m := by rw [hpoly]
  rw [coeff_C, ite_eq_right (by omega), coeff_C_mul_X_pow, ite_eq_left rfl] at hm'
  rw [← hm', C_0, zero_mul, C_eq_zero] at hpoly
  exact h0 hpoly

/-- A squarefree `d` whose irreducible factors are normal is coprime to its derivative. -/
theorem isCoprime_der_of_squarefree (δ : Derivation ℤ F[X] F[X]) {d : F[X]} (hd : Squarefree d)
    (hn : ∀ Q : F[X], Irreducible Q → Q ∣ d → ¬ Q ∣ δ Q) : IsCoprime d (δ d) := by
  refine isCoprime_of_irreducible_dvd (fun h => hd.ne_zero h.1) fun Q hQ hQd hQδ => ?_
  obtain ⟨e, rfl⟩ := hQd
  have he : ¬ Q ∣ e := fun ⟨e', he'⟩ => hQ.not_isUnit (hd Q ⟨e', by rw [he', mul_assoc]⟩)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hQδ
  have : Q ∣ e * δ Q := (dvd_add_right (dvd_mul_right Q (δ e))).mp hQδ
  rcases hQ.prime.dvd_or_dvd this with h | h
  · exact he h
  · exact hn Q hQ (dvd_mul_right _ _) h

end Delta

section Order

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L]

/-- `x` has no pole at `P`: it is `a / b` with `P ∤ b`. -/
def IntegralAt (P : F[X]) (x : L) : Prop :=
  ∃ a b : F[X], ¬ P ∣ b ∧ x = algebraMap F[X] L a / algebraMap F[X] L b

/-- `x` vanishes at `P`: it is `a / b` with `P ∣ a` and `P ∤ b`. -/
def VanishesAt (P : F[X]) (x : L) : Prop :=
  ∃ a b : F[X], P ∣ a ∧ ¬ P ∣ b ∧ x = algebraMap F[X] L a / algebraMap F[X] L b

/-- `x` is a unit at `P`: it is `a / b` with `P ∤ a` and `P ∤ b`. -/
def UnitAt (P : F[X]) (x : L) : Prop :=
  ∃ a b : F[X], ¬ P ∣ a ∧ ¬ P ∣ b ∧ x = algebraMap F[X] L a / algebraMap F[X] L b

variable {P : F[X]}

theorem not_dvd_one (hP : Prime P) : ¬ P ∣ 1 := fun h => hP.not_isUnit (isUnit_of_dvd_one h)

theorem integralAt_algebraMap (hP : Prime P) (p : F[X]) : IntegralAt P (algebraMap F[X] L p) :=
  ⟨p, 1, not_dvd_one hP, by rw [map_one, div_one]⟩

theorem IntegralAt.zero (hP : Prime P) : IntegralAt P (0 : L) := by
  simpa using integralAt_algebraMap (L := L) hP 0

theorem IntegralAt.mul (hP : Prime P) {x y : L} (hx : IntegralAt P x) (hy : IntegralAt P y) :
    IntegralAt P (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨a', b', hb', rfl⟩ := hy
  exact ⟨a * a', b * b', fun h => (hP.dvd_or_dvd h).elim hb hb', by
    rw [div_mul_div_comm, map_mul, map_mul]⟩

theorem IntegralAt.neg {x : L} (hx : IntegralAt P x) : IntegralAt P (-x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩

theorem integralAt_intCast (hP : Prime P) (n : ℤ) : IntegralAt P (n : L) := by
  rw [← map_intCast (algebraMap F[X] L)]
  exact integralAt_algebraMap hP _

theorem VanishesAt.integralAt {x : L} (h : VanishesAt P x) : IntegralAt P x := by
  obtain ⟨a, b, -, hb, rfl⟩ := h
  exact ⟨a, b, hb, rfl⟩

theorem VanishesAt.mul (hP : Prime P) {x y : L} (hx : VanishesAt P x) (hy : IntegralAt P y) :
    VanishesAt P (x * y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨a', b', hb', rfl⟩ := hy
  exact ⟨a * a', b * b', dvd_mul_of_dvd_left ha _, fun h => (hP.dvd_or_dvd h).elim hb hb', by
    rw [div_mul_div_comm, map_mul, map_mul]⟩

theorem VanishesAt.neg {x : L} (hx : VanishesAt P x) : VanishesAt P (-x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  exact ⟨-a, b, (dvd_neg).mpr ha, hb, by rw [map_neg, neg_div]⟩

/-- `P x` vanishes at `P` when `x` is integral there. -/
theorem vanishesAt_mul_self {x : L} (hx : IntegralAt P x) :
    VanishesAt P (algebraMap F[X] L P * x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨P * a, b, dvd_mul_right _ _, hb, by rw [map_mul, mul_div_assoc]⟩

theorem UnitAt.integralAt {x : L} (h : UnitAt P x) : IntegralAt P x := by
  obtain ⟨a, b, -, hb, rfl⟩ := h
  exact ⟨a, b, hb, rfl⟩

theorem unitAt_algebraMap {p : F[X]} (hp : ¬ P ∣ p) (hP : Prime P) :
    UnitAt P (algebraMap F[X] L p) :=
  ⟨p, 1, hp, not_dvd_one hP, by rw [map_one, div_one]⟩

theorem UnitAt.mul (hP : Prime P) {x y : L} (hx : UnitAt P x) (hy : UnitAt P y) :
    UnitAt P (x * y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', rfl⟩ := hy
  exact ⟨a * a', b * b', fun h => (hP.dvd_or_dvd h).elim ha ha',
    fun h => (hP.dvd_or_dvd h).elim hb hb', by rw [div_mul_div_comm, map_mul, map_mul]⟩

theorem UnitAt.neg {x : L} (hx : UnitAt P x) : UnitAt P (-x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  exact ⟨-a, b, fun h => ha ((dvd_neg).mp h), hb, by rw [map_neg, neg_div]⟩

variable [IsFractionRing F[X] L]

theorem algebraMap_ne_zero_of_not_dvd {b : F[X]} (h : ¬ P ∣ b) : algebraMap F[X] L b ≠ 0 :=
  algebraMap_ne_zero fun h0 => h (h0 ▸ dvd_zero P)

theorem IntegralAt.add (hP : Prime P) {x y : L} (hx : IntegralAt P x) (hy : IntegralAt P y) :
    IntegralAt P (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨a', b', hb', rfl⟩ := hy
  refine ⟨a * b' + b * a', b * b', fun h => (hP.dvd_or_dvd h).elim hb hb', ?_⟩
  rw [div_add_div _ _ (algebraMap_ne_zero_of_not_dvd hb) (algebraMap_ne_zero_of_not_dvd hb'),
    map_add, map_mul, map_mul, map_mul]

theorem IntegralAt.sub (hP : Prime P) {x y : L} (hx : IntegralAt P x) (hy : IntegralAt P y) :
    IntegralAt P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hP hy.neg

theorem IntegralAt.sum (hP : Prime P) {ι : Type} (s : Finset ι) {f : ι → L}
    (h : ∀ i ∈ s, IntegralAt P (f i)) : IntegralAt P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IntegralAt.zero (L := L) hP
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hP
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem vanishesAt_algebraMap_iff (hP : Prime P) {p : F[X]} :
    VanishesAt P (algebraMap F[X] L p) ↔ P ∣ p := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [eq_div_iff (algebraMap_ne_zero_of_not_dvd hb), ← map_mul] at h
    rw [← IsFractionRing.injective F[X] L h] at ha
    exact (hP.dvd_or_dvd ha).resolve_right hb
  · intro h
    exact ⟨p, 1, h, not_dvd_one hP, by rw [map_one, div_one]⟩

theorem VanishesAt.add (hP : Prime P) {x y : L} (hx : VanishesAt P x) (hy : VanishesAt P y) :
    VanishesAt P (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', rfl⟩ := hy
  refine ⟨a * b' + b * a', b * b', dvd_add (dvd_mul_of_dvd_left ha _)
    (dvd_mul_of_dvd_right ha' _), fun h => (hP.dvd_or_dvd h).elim hb hb', ?_⟩
  rw [div_add_div _ _ (algebraMap_ne_zero_of_not_dvd hb) (algebraMap_ne_zero_of_not_dvd hb'),
    map_add, map_mul, map_mul, map_mul]

theorem VanishesAt.sub (hP : Prime P) {x y : L} (hx : VanishesAt P x) (hy : VanishesAt P y) :
    VanishesAt P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hP hy.neg

theorem UnitAt.ne_zero {x : L} (h : UnitAt P x) : x ≠ 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact div_ne_zero (algebraMap_ne_zero_of_not_dvd ha) (algebraMap_ne_zero_of_not_dvd hb)

/-- A unit at `P` does not vanish there. -/
theorem UnitAt.not_vanishesAt (hP : Prime P) {x : L} (hu : UnitAt P x) : ¬ VanishesAt P x := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  rintro ⟨a', b', ha', hb', h⟩
  rw [div_eq_div_iff (algebraMap_ne_zero_of_not_dvd hb) (algebraMap_ne_zero_of_not_dvd hb'),
    ← map_mul, ← map_mul] at h
  have hdvd : P ∣ a * b' := IsFractionRing.injective F[X] L h ▸ dvd_mul_of_dvd_left ha' _
  exact (hP.dvd_or_dvd hdvd).elim ha hb'

/-- A unit plus an element that vanishes is a unit. -/
theorem UnitAt.add_vanishesAt (hP : Prime P) {x y : L} (hu : UnitAt P x) (hv : VanishesAt P y) :
    UnitAt P (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  obtain ⟨a', b', ha', hb', rfl⟩ := hv
  refine ⟨a * b' + b * a', b * b', fun h => ?_, fun h => (hP.dvd_or_dvd h).elim hb hb', ?_⟩
  · have : P ∣ a * b' := (dvd_add_left (dvd_mul_of_dvd_right ha' _)).mp h
    exact (hP.dvd_or_dvd this).elim ha hb'
  · rw [div_add_div _ _ (algebraMap_ne_zero_of_not_dvd hb) (algebraMap_ne_zero_of_not_dvd hb'),
      map_add, map_mul, map_mul, map_mul]

/-- A nonzero `x` is `Pⁱ / Pʲ · u` with `u` a unit at `P`. -/
theorem exists_pow_unitAt (hP : Irreducible P) {x : L} (hx : x ≠ 0) :
    ∃ (i j : ℕ) (u : L), UnitAt P u ∧
      x = algebraMap F[X] L P ^ i / algebraMap F[X] L P ^ j * u := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨i, a₀, ha₀, rfl⟩ := WfDvdMonoid.max_power_factor ha hP
  obtain ⟨j, b₀, hb₀, rfl⟩ := WfDvdMonoid.max_power_factor hb hP
  refine ⟨i, j, algebraMap F[X] L a₀ / algebraMap F[X] L b₀, ⟨a₀, b₀, ha₀, hb₀, rfl⟩, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, div_mul_div_comm]

/-- `a / b` with `P ∣ b` and `P ∤ a` has a pole at `P`. -/
theorem not_integralAt (hP : Prime P) {a b : F[X]} (ha : ¬ P ∣ a) (hb : P ∣ b) (hb0 : b ≠ 0) :
    ¬ IntegralAt P (algebraMap F[X] L a / algebraMap F[X] L b) := by
  rintro ⟨a', b', hb', h⟩
  rw [div_eq_div_iff (algebraMap_ne_zero hb0) (algebraMap_ne_zero_of_not_dvd hb'),
    ← map_mul, ← map_mul] at h
  have hdvd : P ∣ a * b' := IsFractionRing.injective F[X] L h ▸ dvd_mul_of_dvd_right hb _
  exact (hP.dvd_or_dvd hdvd).elim ha hb'

/-- An element with no pole at any irreducible is a polynomial. -/
theorem exists_eq_algebraMap {x : L} (h : ∀ P : F[X], Irreducible P → IntegralAt P x) :
    ∃ p : F[X], x = algebraMap F[X] L p := by
  obtain ⟨a, ⟨b, hb⟩, hab, rfl⟩ := IsFractionRing.exists_reduced_fraction F[X] x
  rw [IsFractionRing.mk'_eq_div] at h ⊢
  dsimp only at hab h ⊢
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  clear hb
  by_cases hu : IsUnit b
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨a * C c⁻¹, ?_⟩
    rw [div_eq_iff (algebraMap_ne_zero hb0), ← map_mul, mul_assoc, ← C_mul,
      inv_mul_cancel₀ hc.ne_zero, C_1, mul_one]
  · obtain ⟨P, hP, hPb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0
    exact absurd (h P hP)
      (not_integralAt hP.prime (fun hPa => hP.not_isUnit (hab hPa hPb)) hPb hb0)

/-- An element with no pole at any irreducible other than `X` is a polynomial divided by a power
of `X`. -/
theorem exists_eq_div_X_pow {x : L}
    (h : ∀ P : F[X], Irreducible P → ¬ X ∣ P → IntegralAt P x) :
    ∃ (p : F[X]) (s : ℕ), x = algebraMap F[X] L p / algebraMap F[X] L X ^ s := by
  obtain ⟨a, ⟨b, hb⟩, hab, rfl⟩ := IsFractionRing.exists_reduced_fraction F[X] x
  rw [IsFractionRing.mk'_eq_div] at h ⊢
  dsimp only at hab h ⊢
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  clear hb
  obtain ⟨s, b₀, hb₀, rfl⟩ := WfDvdMonoid.max_power_factor hb0 irreducible_X
  have hb₀0 : b₀ ≠ 0 := right_ne_zero_of_mul hb0
  by_cases hu : IsUnit b₀
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨a * C c⁻¹, s, ?_⟩
    rw [div_eq_div_iff (algebraMap_ne_zero hb0)
      (pow_ne_zero _ (algebraMap_ne_zero X_ne_zero)), ← map_pow, ← map_mul, ← map_mul]
    congr 1
    rw [mul_comm (X ^ s), ← mul_assoc, mul_assoc a, ← C_mul, inv_mul_cancel₀ hc.ne_zero, C_1,
      mul_one]
  · obtain ⟨P, hP, hPb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb₀0
    have hXP : ¬ X ∣ P := fun hX => hb₀ (hX.trans hPb)
    have hPb' : P ∣ X ^ s * b₀ := dvd_mul_of_dvd_right hPb _
    exact absurd (h P hP hXP)
      (not_integralAt hP.prime (fun hPa => hP.not_isUnit (hab hPa hPb')) hPb' hb0)

end Order

section Der

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L]

/-- The logarithmic derivative of a product. -/
theorem logDer_mul (D : Derivation ℤ L L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The logarithmic derivative of a quotient. -/
theorem logDer_div (D : Derivation ℤ L L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [der_div]
  field_simp

/-- The logarithmic derivative of a power. -/
theorem logDer_pow (D : Derivation ℤ L L) {x : L} (hx : x ≠ 0) (n : ℕ) :
    D (x ^ n) / x ^ n = n * (D x / x) := by
  rcases n with _ | n
  · simp
  · rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    field_simp
    ring

variable {D : Derivation ℤ L L} {δ : F[X] → F[X]} {P : F[X]}
  (hD : ∀ p, D (algebraMap F[X] L p) = algebraMap F[X] L (δ p))
include hD

theorem IntegralAt.der (hP : Prime P) {x : L} (hx : IntegralAt P x) : IntegralAt P (D x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  rw [der_div, hD, hD]
  exact ⟨δ a * b - a * δ b, b ^ 2, fun h => hb (hP.dvd_of_dvd_pow h), by
    rw [map_sub, map_mul, map_mul, map_pow]⟩

variable [IsFractionRing F[X] L]

/-- The logarithmic derivative of a unit at `P` is integral at `P`. -/
theorem UnitAt.logDer_integralAt (hP : Prime P) {u : L} (hu : UnitAt P u) :
    IntegralAt P (D u / u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  rw [logDer_div D (algebraMap_ne_zero_of_not_dvd ha) (algebraMap_ne_zero_of_not_dvd hb), hD, hD]
  have h1 : IntegralAt P (algebraMap F[X] L (δ a) / algebraMap F[X] L a) := ⟨δ a, a, ha, rfl⟩
  have h2 : IntegralAt P (algebraMap F[X] L (δ b) / algebraMap F[X] L b) := ⟨δ b, b, hb, rfl⟩
  exact h1.sub hP h2

/-- At an irreducible `P`, `D u / u` is `e D P / P` up to an integral term. -/
theorem exists_logDer_sub (hP : Irreducible P) (u : L) :
    ∃ e : ℤ, IntegralAt P
      (D u / u - e * (D (algebraMap F[X] L P) / algebraMap F[X] L P)) := by
  by_cases hu : u = 0
  · exact ⟨0, by simpa [hu] using IntegralAt.zero (L := L) hP.prime⟩
  obtain ⟨i, j, u₀, hu₀, rfl⟩ := exists_pow_unitAt hP hu
  have hp : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  refine ⟨i - j, ?_⟩
  rw [logDer_mul D (div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)) hu₀.ne_zero,
    logDer_div D (pow_ne_zero _ hp) (pow_ne_zero _ hp), logDer_pow D hp, logDer_pow D hp]
  have e : (i : L) * (D (algebraMap F[X] L P) / algebraMap F[X] L P) -
      j * (D (algebraMap F[X] L P) / algebraMap F[X] L P) + D u₀ / u₀ -
      ((i - j : ℤ) : L) * (D (algebraMap F[X] L P) / algebraMap F[X] L P) = D u₀ / u₀ := by
    push_cast
    ring
  rw [e]
  exact hu₀.logDer_integralAt hD hP.prime

/-- At a normal `P`, a derivative with a pole has a pole of order at least `2`: if `P D v` is
integral at `P`, so is `v`. -/
theorem integralAt_of_mul_der [CharZero F] (hP : Irreducible P) (hn : ¬ P ∣ δ P) {v : L}
    (h : IntegralAt P (algebraMap F[X] L P * D v)) : IntegralAt P v := by
  by_contra hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (IntegralAt.zero hP.prime)
  obtain ⟨i, j, u, hu, rfl⟩ := exists_pow_unitAt hP hv0
  set p := algebraMap F[X] L P with hpdef
  have hp : p ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have hij : i < j := by
    by_contra hij
    apply hv
    have : p ^ i / p ^ j * u = algebraMap F[X] L (P ^ (i - j)) * u := by
      rw [map_pow, ← hpdef, pow_sub₀ _ hp (by omega), div_eq_mul_inv]
    rw [this]
    exact (integralAt_algebraMap hP.prime _).mul hP.prime hu.integralAt
  obtain ⟨e, rfl⟩ : ∃ e, j = i + (e + 1) := ⟨j - i - 1, by omega⟩
  have hv' : p ^ i / p ^ (i + (e + 1)) * u = u / p ^ (e + 1) := by
    rw [pow_add]
    field_simp
  rw [hv'] at h
  have hkey : p ^ (e + 1) * (p * D (u / p ^ (e + 1))) =
      p * D u - ((e + 1 : ℕ) : L) * (u * D p) := by
    rw [der_div, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  have hl : VanishesAt P (p ^ (e + 1) * (p * D (u / p ^ (e + 1)))) := by
    rw [show p ^ (e + 1) * (p * D (u / p ^ (e + 1))) =
      p * (p ^ e * (p * D (u / p ^ (e + 1)))) by ring]
    exact vanishesAt_mul_self
      ((by rw [hpdef, ← map_pow]; exact integralAt_algebraMap hP.prime _ :
        IntegralAt P (p ^ e)).mul hP.prime h)
  have hc : UnitAt P ((e + 1 : ℕ) : L) := by
    rw [← map_natCast (algebraMap F[X] L), ← C_eq_natCast]
    refine unitAt_algebraMap (fun hdvd => hP.not_isUnit (isUnit_of_dvd_unit hdvd ?_)) hP.prime
    exact isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e)))
  have hr : UnitAt P (p * D u - ((e + 1 : ℕ) : L) * (u * D p)) := by
    rw [sub_eq_add_neg, add_comm]
    refine UnitAt.add_vanishesAt hP.prime (UnitAt.neg (hc.mul hP.prime (hu.mul hP.prime ?_)))
      (vanishesAt_mul_self (hu.integralAt.der hD hP.prime))
    rw [hpdef, hD]
    exact unitAt_algebraMap hn hP.prime
  rw [hkey] at hl
  exact hr.not_vanishesAt hP.prime hl

/-- A Liouville form at a normal `P`. If `P f` is integral at `P`, then in a Liouville form
`f = Σⱼ cⱼ D uⱼ / uⱼ + D v` with constants `cⱼ` integral at `P`, the potential `v` is integral at
`P`, and `P f − c D P` vanishes at `P` for a constant `c` integral at `P`. -/
theorem liouville_at [CharZero F] (hP : Irreducible P) (hn : ¬ P ∣ δ P) {f : L}
    (hf : IntegralAt P (algebraMap F[X] L P * f)) {ι : Type} [Fintype ι] (c : ι → L)
    (hc : ∀ j, D (c j) = 0) (hci : ∀ j, IntegralAt P (c j)) (u : ι → L) (v : L)
    (h : f = ∑ j, c j * (D (u j) / u j) + D v) :
    IntegralAt P v ∧ ∃ c₀ : L, D c₀ = 0 ∧ IntegralAt P c₀ ∧
      VanishesAt P (algebraMap F[X] L P * f - c₀ * D (algebraMap F[X] L P)) := by
  set p := algebraMap F[X] L P with hpdef
  have hp : p ≠ 0 := algebraMap_ne_zero hP.ne_zero
  choose e he using fun j => exists_logDer_sub hD hP (u j)
  set I : ι → L := fun j => D (u j) / u j - e j * (D p / p) with hIdef
  set c₀ : L := ∑ j, c j * e j with hc₀def
  have hsum : ∑ j, c j * (D (u j) / u j) = c₀ * (D p / p) + ∑ j, c j * I j := by
    rw [hc₀def, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hIdef]; ring
  have hI : IntegralAt P (∑ j, c j * I j) :=
    IntegralAt.sum hP.prime _ fun j _ => (hci j).mul hP.prime (he j)
  have hc₀ : IntegralAt P c₀ :=
    IntegralAt.sum hP.prime _ fun j _ => (hci j).mul hP.prime (integralAt_intCast hP.prime _)
  have hDp : IntegralAt P (D p) := by
    rw [hpdef, hD]
    exact integralAt_algebraMap hP.prime _
  have hpf : p * f = c₀ * D p + p * (∑ j, c j * I j) + p * D v := by
    rw [h, hsum]
    field_simp
  have hv : IntegralAt P v := by
    refine integralAt_of_mul_der hD hP hn ?_
    have e1 : p * D v = p * f - (c₀ * D p + p * ∑ j, c j * I j) := by
      rw [hpf]
      ring
    rw [e1]
    exact hf.sub hP.prime ((hc₀.mul hP.prime hDp).add hP.prime
      ((integralAt_algebraMap hP.prime P).mul hP.prime hI))
  refine ⟨hv, c₀, ?_, hc₀, ?_⟩
  · rw [hc₀def, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Derivation.leibniz, hc, Derivation.map_intCast, smul_zero, smul_zero, add_zero]
  · have e2 : p * f - c₀ * D p = p * (∑ j, c j * I j) + p * D v := by
      rw [hpf]
      ring
    rw [e2]
    exact (vanishesAt_mul_self hI).add hP.prime (vanishesAt_mul_self (hv.der hD hP.prime))

end Der

end NormalPart

/-! Liouville forms of reduced elements at a step `F(θ)` that adds no constants, with `θ` primitive,
`θ′ = w`, or hyperexponential, `θ′ = w θ`.

* A proper fraction is `N / E` with `E` monic and `deg N < deg E`, away from `θ` when also
  `E(0) ≠ 0`. A polynomial that is a proper fraction is `0`, and so is a polynomial over a power of
  `θ` that is a proper fraction away from `θ`.
* `D u / u` is `D λ / λ` up to a proper fraction, with `λ ∈ F`, for a primitive `θ`, and
  `D λ / λ + e w` up to a proper fraction away from `θ`, with `e ∈ ℤ`, for a hyperexponential one.
* For a primitive `θ`, a polynomial `p` with a Liouville form is `D q + g` with `q` a polynomial and
  `g ∈ F` with a Liouville form over `F`. Then `deg q ≤ n + 1` for `n ≥ deg p`, since `w` is not a
  derivative in `F`: the coefficient of `θⁿ`, `n ≥ 1`, is `D b + c w` with `c` a constant, and
  for `p ∈ F`, some `p − c w` has a Liouville form over `F`.
* For a hyperexponential `θ`, a Laurent polynomial `s / θᵏ` with a Liouville form is
  `D (q / θᵏ') + g + b w` with `b` a constant. The coefficient of `θⁱ`, `i ≠ 0`, is `D y + i w y`
  for some `y ∈ F`, and some `s₀ − c w` has a Liouville form over `F`. -/

section ReducedPart

open Polynomial

section Proper

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L]

/-- `x` is a proper fraction `N / E` with `E` monic, `S E` and `deg N < deg E`. -/
def IsProperWith (S : F[X] → Prop) (x : L) : Prop :=
  ∃ N E : F[X], E.Monic ∧ S E ∧ N.degree < E.degree ∧
    x = algebraMap F[X] L N / algebraMap F[X] L E

variable {S : F[X] → Prop}

theorem IsProperWith.zero (h1 : S 1) : IsProperWith S (0 : L) :=
  ⟨0, 1, monic_one, h1, by rw [degree_zero, degree_one]; exact WithBot.bot_lt_coe 0, by simp⟩

theorem IsProperWith.neg {x : L} (hx : IsProperWith S x) : IsProperWith S (-x) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  exact ⟨-N, E, hE, hSE, by rwa [degree_neg], by rw [map_neg, neg_div]⟩

theorem IsProperWith.const_mul (a : F) {x : L} (hx : IsProperWith S x) :
    IsProperWith S (algebraMap F[X] L (C a) * x) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  refine ⟨C a * N, E, hE, hSE, ?_, by rw [map_mul, mul_div_assoc]⟩
  by_cases ha : a = 0
  · rw [ha, C_0, zero_mul, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hE.ne_zero)
  · rwa [degree_C_mul ha]

/-- `p E = N` with `deg N < deg E` forces `p = 0`. -/
theorem eq_zero_of_mul_eq {p N E : F[X]} (hN : N.degree < E.degree) (h : p * E = N) : p = 0 := by
  by_contra hp
  rw [← h, degree_mul] at hN
  exact absurd (lt_of_le_of_lt (le_add_of_nonneg_left (zero_le_degree_iff.mpr hp)) hN)
    (lt_irrefl _)

variable [IsFractionRing F[X] L]

theorem IsProperWith.add (hS : ∀ a b, S a → S b → S (a * b)) {x y : L}
    (hx : IsProperWith S x) (hy : IsProperWith S y) : IsProperWith S (x + y) := by
  obtain ⟨N, E, hE, hSE, hN, rfl⟩ := hx
  obtain ⟨N', E', hE', hSE', hN', rfl⟩ := hy
  refine ⟨N * E' + E * N', E * E', hE.mul hE', hS _ _ hSE hSE', ?_, ?_⟩
  · rw [degree_mul]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hE'.ne_zero) hN
    · rw [degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hE.ne_zero) hN'
  · rw [div_add_div _ _ (algebraMap_ne_zero hE.ne_zero) (algebraMap_ne_zero hE'.ne_zero),
      map_add, map_mul, map_mul, map_mul]

theorem IsProperWith.sub (hS : ∀ a b, S a → S b → S (a * b)) {x y : L}
    (hx : IsProperWith S x) (hy : IsProperWith S y) : IsProperWith S (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hS hy.neg

theorem IsProperWith.sum (h1 : S 1) (hS : ∀ a b, S a → S b → S (a * b)) {ι : Type}
    (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, IsProperWith S (f i)) :
    IsProperWith S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsProperWith.zero (L := L) h1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hS
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial that is a proper fraction is `0`. -/
theorem eq_zero_of_isProperWith {p : F[X]} (h : IsProperWith S (algebraMap F[X] L p)) :
    p = 0 := by
  obtain ⟨N, E, hE, -, hN, h⟩ := h
  rw [eq_div_iff (algebraMap_ne_zero hE.ne_zero), ← map_mul] at h
  exact eq_zero_of_mul_eq hN (IsFractionRing.injective F[X] L h)

/-- A polynomial over a power of `X` that is a proper fraction away from `X` is `0`. -/
theorem eq_zero_of_isProperWith_div_X_pow {p : F[X]} {k : ℕ}
    (h : IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L p / algebraMap F[X] L X ^ k)) : p = 0 := by
  obtain ⟨N, E, hE, hE0, hN, h⟩ := h
  have hX : algebraMap F[X] L X ^ k ≠ 0 := pow_ne_zero _ (algebraMap_ne_zero X_ne_zero)
  rw [div_eq_div_iff hX (algebraMap_ne_zero hE.ne_zero), ← map_pow, ← map_mul, ← map_mul] at h
  have h' := IsFractionRing.injective F[X] L h
  have hcop : IsCoprime (X ^ k) E :=
    IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).mpr fun hd => hE0 (X_dvd_iff.mp hd))
  obtain ⟨p', rfl⟩ : X ^ k ∣ p := hcop.dvd_of_dvd_mul_right ⟨N, by rw [h', mul_comm]⟩
  have h'' : p' * E = N := by
    refine mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := F))) ?_
    rw [← mul_assoc, h', mul_comm]
  rw [eq_zero_of_mul_eq hN h'', mul_zero]

end Proper

section LogDer

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] {D : Derivation ℤ F F} {w : F}

theorem polyDelta_X (D : Derivation ℤ F F) (t : F[X]) : polyDelta D t X = t := by
  rw [polyDelta_apply, coeffDer_X, derivative_X, one_mul, zero_add]

theorem polyDelta_hexp_X_pow (D : Derivation ℤ F F) (w : F) (m : ℕ) :
    polyDelta D (C w * X) (X ^ m) = C (m * w) * X ^ m := by
  rw [polyDelta_apply, coeffDer_X_pow, derivative_X_pow, zero_add, C_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem algebraMap_C_div (a b : F) :
    algebraMap F[X] L (C (a / b)) = algebraMap F[X] L (C a) / algebraMap F[X] L (C b) :=
  map_div₀ ((algebraMap F[X] L).comp C) a b

variable [IsFractionRing F[X] L]

/-- For a primitive `θ`, `D` lowers the degree of a monic polynomial. -/
theorem degree_polyDelta_prim_lt (D : Derivation ℤ F F) (w : F) {A : F[X]} (hA : A.Monic) :
    (polyDelta D (C w) A).degree < A.degree := by
  rcases Nat.eq_zero_or_pos A.natDegree with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hA h0, Derivation.map_one_eq_zero, degree_zero,
      degree_one]
    exact WithBot.bot_lt_coe 0
  · apply degree_lt_degree
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt h0 one_pos)
    rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < N + 1),
      zero_mul, zero_mul, add_zero]
    rcases Nat.lt_or_ge A.natDegree N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
    · rw [show N = A.natDegree by omega, ← leadingCoeff, hA.leadingCoeff,
        Derivation.map_one_eq_zero]

/-- For a hyperexponential `θ`, `D A − (deg A) w A` has degree below `deg A` for a monic `A`. -/
theorem degree_polyDelta_hexp_sub_lt (D : Derivation ℤ F F) (w : F) {A : F[X]}
    (hA : A.Monic) :
    (polyDelta D (C w * X) A - C (A.natDegree * w) * A).degree < A.degree := by
  rcases Nat.eq_zero_or_pos A.natDegree with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hA h0, Derivation.map_one_eq_zero, natDegree_one,
      Nat.cast_zero, zero_mul, C_0, zero_mul, sub_zero, degree_zero, degree_one]
    exact WithBot.bot_lt_coe 0
  · apply degree_lt_degree
    refine lt_of_le_of_lt ((natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_)
      (Nat.sub_lt h0 one_pos)
    rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul]
    rcases Nat.lt_or_ge A.natDegree N with hlt | hle
    · rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · rw [show N = A.natDegree by omega, ← leadingCoeff, hA.leadingCoeff,
        Derivation.map_one_eq_zero]
      ring

/-- A nonzero polynomial is `C c · A` with `A` monic. -/
theorem exists_C_mul_monic {a : F[X]} (ha : a ≠ 0) : ∃ c A, c ≠ 0 ∧ A.Monic ∧ a = C c * A := by
  have hc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  exact ⟨a.leadingCoeff, C a.leadingCoeff⁻¹ * a, hc,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
    by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]⟩

/-- A nonzero polynomial is `Xᵐ · C c · A` with `A` monic and `A(0) ≠ 0`. -/
theorem exists_X_pow_C_mul_monic {a : F[X]} (ha : a ≠ 0) :
    ∃ m c A, c ≠ 0 ∧ A.Monic ∧ A.coeff 0 ≠ 0 ∧ a = X ^ m * (C c * A) := by
  obtain ⟨m, a₀, ha₀, rfl⟩ := WfDvdMonoid.max_power_factor ha irreducible_X
  obtain ⟨c, A, hc, hAm, rfl⟩ := exists_C_mul_monic (right_ne_zero_of_mul ha)
  exact ⟨m, c, A, hc, hAm, fun h0 => ha₀ (dvd_mul_of_dvd_right (X_dvd_iff.mpr h0) _), rfl⟩

/-- For a primitive `θ`, the logarithmic derivative of a nonzero polynomial is `D λ / λ` up to a
proper fraction. -/
theorem exists_logDer_poly_prim {a : F[X]} (ha : a ≠ 0) :
    ∃ l : F, l ≠ 0 ∧ IsProperWith (fun _ : F[X] => True)
      (algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D l / l))) := by
  obtain ⟨c, A, hc, hAm, rfl⟩ := exists_C_mul_monic ha
  refine ⟨c, hc, ?_⟩
  have hA0 : algebraMap F[X] L A ≠ 0 := algebraMap_ne_zero hAm.ne_zero
  have hC0 : algebraMap F[X] L (C c) ≠ 0 := algebraMap_ne_zero (C_ne_zero.mpr hc)
  have e : algebraMap F[X] L (polyDelta D (C w) (C c * A)) / algebraMap F[X] L (C c * A) -
      algebraMap F[X] L (C (D c / c)) =
      algebraMap F[X] L (polyDelta D (C w) A) / algebraMap F[X] L A := by
    rw [Derivation.leibniz, polyDelta_C, smul_eq_mul, smul_eq_mul, algebraMap_C_div]
    simp only [map_add, map_mul]
    field_simp
    ring
  rw [e]
  exact ⟨_, A, hAm, trivial, degree_polyDelta_prim_lt D w hAm, rfl⟩

/-- For a primitive `θ`, `D u / u` is `D λ / λ` up to a proper fraction. -/
theorem exists_logDer_prim (u : L) :
    ∃ l : F, l ≠ 0 ∧ IsProperWith (fun _ : F[X] => True)
      (stepDer D (algebraMap F[X] L (C w)) u / u - algebraMap F[X] L (C (D l / l))) := by
  by_cases hu : u = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hu, div_zero, Derivation.map_one_eq_zero, zero_div, C_0, map_zero, sub_zero]
    exact IsProperWith.zero trivial
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) u
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨la, hla, hpa⟩ := exists_logDer_poly_prim (L := L) (D := D) (w := w) ha
  obtain ⟨lb, hlb, hpb⟩ := exists_logDer_poly_prim (L := L) (D := D) (w := w) hb
  refine ⟨la / lb, div_ne_zero hla hlb, ?_⟩
  rw [logDer_div _ (algebraMap_ne_zero ha) (algebraMap_ne_zero hb), stepDer_algebraMap_delta,
    stepDer_algebraMap_delta, logDer_div D hla hlb, C_sub, map_sub]
  have e : algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
      algebraMap F[X] L (polyDelta D (C w) b) / algebraMap F[X] L b -
      (algebraMap F[X] L (C (D la / la)) - algebraMap F[X] L (C (D lb / lb))) =
      (algebraMap F[X] L (polyDelta D (C w) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D la / la))) -
      (algebraMap F[X] L (polyDelta D (C w) b) / algebraMap F[X] L b -
        algebraMap F[X] L (C (D lb / lb))) := by ring
  rw [e]
  exact hpa.sub (fun _ _ _ _ => trivial) hpb

/-- For a hyperexponential `θ`, the logarithmic derivative of a nonzero polynomial is
`D λ / λ + e w` up to a proper fraction away from `θ`. -/
theorem exists_logDer_poly_hexp {a : F[X]} (ha : a ≠ 0) :
    ∃ (l : F) (e : ℕ), l ≠ 0 ∧ IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D l / l + e * w))) := by
  obtain ⟨m, c, A, hc, hAm, hA0', rfl⟩ := exists_X_pow_C_mul_monic ha
  refine ⟨c, m + A.natDegree, hc, ?_⟩
  have hA0 : algebraMap F[X] L A ≠ 0 := algebraMap_ne_zero hAm.ne_zero
  have hC0 : algebraMap F[X] L (C c) ≠ 0 := algebraMap_ne_zero (C_ne_zero.mpr hc)
  have hX0 : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have e : algebraMap F[X] L (polyDelta D (C w * X) (X ^ m * (C c * A))) /
        algebraMap F[X] L (X ^ m * (C c * A)) -
      algebraMap F[X] L (C (D c / c + ((m + A.natDegree : ℕ) : F) * w)) =
      algebraMap F[X] L (polyDelta D (C w * X) A - C (A.natDegree * w) * A) /
        algebraMap F[X] L A := by
    rw [Derivation.leibniz, Derivation.leibniz, polyDelta_C, polyDelta_hexp_X_pow]
    simp only [smul_eq_mul, map_natCast, Nat.cast_add, map_add, map_mul, map_sub, map_pow,
      algebraMap_C_div]
    field_simp
    ring
  rw [e]
  exact ⟨_, A, hAm, hA0', degree_polyDelta_hexp_sub_lt D w hAm, rfl⟩

/-- For a hyperexponential `θ`, `D u / u` is `D λ / λ + e w` up to a proper fraction away from
`θ`. -/
theorem exists_logDer_hexp (u : L) :
    ∃ (l : F) (e : ℤ), l ≠ 0 ∧ IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (stepDer D (algebraMap F[X] L (C w * X)) u / u -
        algebraMap F[X] L (C (D l / l + e * w))) := by
  have hS : ∀ a b : F[X], a.coeff 0 ≠ 0 → b.coeff 0 ≠ 0 → (a * b).coeff 0 ≠ 0 :=
    fun a b ha hb => by rw [mul_coeff_zero]; exact mul_ne_zero ha hb
  by_cases hu : u = 0
  · refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [hu, div_zero, Derivation.map_one_eq_zero, zero_div, Int.cast_zero, zero_mul, add_zero,
      C_0, map_zero, sub_zero]
    exact IsProperWith.zero (by simp)
  obtain ⟨a, b, hb, rfl⟩ := exists_div (A := F[X]) u
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨la, ea, hla, hpa⟩ := exists_logDer_poly_hexp (L := L) (D := D) (w := w) ha
  obtain ⟨lb, eb, hlb, hpb⟩ := exists_logDer_poly_hexp (L := L) (D := D) (w := w) hb
  refine ⟨la / lb, (ea : ℤ) - eb, div_ne_zero hla hlb, ?_⟩
  rw [logDer_div _ (algebraMap_ne_zero ha) (algebraMap_ne_zero hb), stepDer_algebraMap_delta,
    stepDer_algebraMap_delta, logDer_div D hla hlb]
  have e : algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
      algebraMap F[X] L (polyDelta D (C w * X) b) / algebraMap F[X] L b -
      algebraMap F[X] L (C (D la / la - D lb / lb + (((ea : ℤ) - eb : ℤ) : F) * w)) =
      (algebraMap F[X] L (polyDelta D (C w * X) a) / algebraMap F[X] L a -
        algebraMap F[X] L (C (D la / la + ea * w))) -
      (algebraMap F[X] L (polyDelta D (C w * X) b) / algebraMap F[X] L b -
        algebraMap F[X] L (C (D lb / lb + eb * w))) := by
    simp only [map_add, map_sub, map_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [e]
  exact hpa.sub hS hpb

end LogDer

section Structure

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

/-- The constants of `L` in a Liouville form come from constants of `F`. -/
theorem exists_const {t : F[X]} (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t)))
    {ι : Type} (c : ι → L) (hcD : ∀ j, stepDer D (algebraMap F[X] L t) (c j) = 0) :
    ∃ a : ι → F, (∀ j, D (a j) = 0) ∧ ∀ j, c j = algebraMap F[X] L (C (a j)) := by
  choose a ha using fun j => hc (c j) (hcD j)
  refine ⟨a, fun j => ?_, ha⟩
  have h0 := hcD j
  rw [ha j, stepDer_C] at h0
  exact C_eq_zero.mp (IsFractionRing.injective F[X] L (h0.trans (map_zero _).symm))

/-- For a primitive `θ` with no new constants, `w` is not a derivative in `F`. -/
theorem prim_not_der (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) (y : F) :
    D y ≠ w := by
  intro hy
  obtain ⟨a, ha⟩ := hc (algebraMap F[X] L (X - C y)) (by
    rw [stepDer_algebraMap_delta, map_sub, polyDelta_X, polyDelta_C, hy, sub_self, map_zero])
  have := congrArg natDegree (IsFractionRing.injective F[X] L ha)
  rw [natDegree_X_sub_C, natDegree_C] at this
  exact one_ne_zero this

variable [CharZero F]

/-- For a primitive `θ` with no new constants, a polynomial with a Liouville form is `D q + g` with
`q` a polynomial and `g ∈ F` with a Liouville form over `F`. -/
theorem prim_reduced (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) {p : F[X]}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w))) (algebraMap F[X] L p)) :
    ∃ (q : F[X]) (g : F), HasLiouvilleForm D g ∧ p = polyDelta D (C w) q + C g := by
  obtain ⟨ι, _, c, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D (C w)
  obtain ⟨a, haD, ha⟩ := exists_const hc c hcD
  obtain ⟨q, rfl⟩ : ∃ q : F[X], v = algebraMap F[X] L q := by
    refine exists_eq_algebraMap fun P hP => ?_
    have hdeg : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)
    exact (liouville_at hD hP (prim_normal hc hdeg)
      ((integralAt_algebraMap hP.prime P).mul hP.prime (integralAt_algebraMap hP.prime p)) c hcD
      (fun j => by rw [ha j]; exact integralAt_algebraMap hP.prime _) u _ hpv).1
  choose l hl hprop using fun j => exists_logDer_prim (D := D) (w := w) (u j)
  refine ⟨q, ∑ j, a j * (D (l j) / l j),
    ⟨ι, inferInstance, a, haD, l, 0, by rw [map_zero, add_zero]⟩, ?_⟩
  have hg : algebraMap F[X] L (C (∑ j, a j * (D (l j) / l j))) =
      ∑ j, algebraMap F[X] L (C (a j)) * algebraMap F[X] L (C (D (l j) / l j)) := by
    simp only [map_sum, map_mul]
  have key : algebraMap F[X] L (p - polyDelta D (C w) q - C (∑ j, a j * (D (l j) / l j))) =
      ∑ j, algebraMap F[X] L (C (a j)) * (stepDer D (algebraMap F[X] L (C w)) (u j) / u j -
        algebraMap F[X] L (C (D (l j) / l j))) := by
    rw [map_sub, map_sub, hpv, ← hD, hg]
    simp only [ha, mul_sub, Finset.sum_sub_distrib]
    ring
  have hprop' : IsProperWith (fun _ : F[X] => True)
      (algebraMap F[X] L (p - polyDelta D (C w) q - C (∑ j, a j * (D (l j) / l j)))) := by
    rw [key]
    exact IsProperWith.sum trivial (fun _ _ _ _ => trivial) _ fun j _ => (hprop j).const_mul _
  linear_combination eq_zero_of_isProperWith hprop'

/-- For a hyperexponential `θ` with no new constants, a Laurent polynomial `s / θᵏ` with a
Liouville form is `D (q / θᵏ') + g + b w`, with `b` a constant and `g ∈ F` with a Liouville form
over `F`, cleared of denominators. -/
theorem hexp_reduced (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {s : F[X]} {k : ℕ}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w * X)))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :
    ∃ (q : F[X]) (k' : ℕ) (g b : F), D b = 0 ∧ HasLiouvilleForm D g ∧
      s * X ^ k' = (polyDelta D (C w * X) q - C (k' * w) * q) * X ^ k +
        C (g + b * w) * X ^ (k + k') := by
  obtain ⟨ι, _, c, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D (C w * X)
  obtain ⟨a, haD, ha⟩ := exists_const hc c hcD
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  obtain ⟨q, k', rfl⟩ : ∃ (q : F[X]) (k' : ℕ),
      v = algebraMap F[X] L q / algebraMap F[X] L X ^ k' := by
    refine exists_eq_div_X_pow fun P hP hXP => ?_
    have hdeg : 0 < P.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)
    have h0 : P.coeff 0 ≠ 0 := fun h0 => hXP (X_dvd_iff.mpr h0)
    have hPX : ¬ P ∣ X ^ k := fun hd =>
      hXP (hP.dvd_symm irreducible_X (hP.prime.dvd_of_dvd_pow hd))
    have hint : IntegralAt P
        (algebraMap F[X] L P * (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :=
      ⟨P * s, X ^ k, hPX, by rw [map_mul, map_pow, mul_div_assoc]⟩
    exact (liouville_at hD hP (hexp_normal hc hdeg h0) hint c hcD
      (fun j => by rw [ha j]; exact integralAt_algebraMap hP.prime _) u _ hpv).1
  choose l e hl hprop using fun j => exists_logDer_hexp (D := D) (w := w) (u j)
  set g := ∑ j, a j * (D (l j) / l j) with hgdef
  set b := ∑ j, a j * (e j : F) with hbdef
  have hb : D b = 0 := by
    rw [hbdef, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Derivation.leibniz, haD, Derivation.map_intCast, smul_zero, smul_zero, add_zero]
  refine ⟨q, k', g, b, hb, ⟨ι, inferInstance, a, haD, l, 0, by rw [map_zero, add_zero]⟩, ?_⟩
  set R := polyDelta D (C w * X) q - C (k' * w) * q with hRdef
  have hDv : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L q / algebraMap F[X] L X ^ k') =
      algebraMap F[X] L R / algebraMap F[X] L X ^ k' := by
    rw [der_div, hD, ← map_pow, hD, polyDelta_hexp_X_pow, hRdef]
    simp only [map_sub, map_mul, map_pow]
    field_simp
  have hgb : g + b * w = ∑ j, a j * (D (l j) / l j + e j * w) := by
    rw [hgdef, hbdef, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set N := s * X ^ k' - R * X ^ k - C (g + b * w) * X ^ (k + k') with hNdef
  have key : algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k') =
      ∑ j, algebraMap F[X] L (C (a j)) * (stepDer D (algebraMap F[X] L (C w * X)) (u j) / u j -
        algebraMap F[X] L (C (D (l j) / l j + e j * w))) := by
    have e1 : algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k') =
        algebraMap F[X] L s / algebraMap F[X] L X ^ k -
          algebraMap F[X] L R / algebraMap F[X] L X ^ k' - algebraMap F[X] L (C (g + b * w)) := by
      rw [hNdef]
      simp only [map_sub, map_mul, map_pow]
      field_simp
      ring
    rw [e1, hpv, hDv, hgb]
    simp only [map_sum, map_mul, ha, mul_sub, Finset.sum_sub_distrib]
    ring
  have hS : ∀ a b : F[X], a.coeff 0 ≠ 0 → b.coeff 0 ≠ 0 → (a * b).coeff 0 ≠ 0 :=
    fun a b ha hb => by rw [mul_coeff_zero]; exact mul_ne_zero ha hb
  have hprop' : IsProperWith (fun E : F[X] => E.coeff 0 ≠ 0)
      (algebraMap F[X] L N / algebraMap F[X] L X ^ (k + k')) := by
    rw [key]
    exact IsProperWith.sum (by simp) hS _ fun j _ => (hprop j).const_mul _
  linear_combination eq_zero_of_isProperWith_div_X_pow hprop'

/-- For a primitive `θ` with no new constants, the coefficient problems of a polynomial `p` with a
Liouville form, for `n ≥ deg p`: the coefficient of `θⁿ`, `n ≥ 1`, is `D b + c w` with `c` a
constant, and for `n = 0`, some `p₀ − c w` has a Liouville form over `F`. -/
theorem prim_coeff (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w)))) {p : F[X]}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w))) (algebraMap F[X] L p))
    {n : ℕ} (hn : p.natDegree ≤ n) :
    (1 ≤ n → ∃ b c : F, D c = 0 ∧ p.coeff n = D b + c * w) ∧
      (n = 0 → ∃ c : F, D c = 0 ∧ HasLiouvilleForm D (p.coeff 0 - c * w)) := by
  obtain ⟨q, g, hg, hpq⟩ := prim_reduced hc h
  have hcoeff : ∀ i, p.coeff i =
      D (q.coeff i) + q.coeff (i + 1) * (i + 1) * w + if i = 0 then g else 0 := fun i => by
    rw [hpq, coeff_add, coeff_polyDelta_prim, coeff_C]
  have hq : q.natDegree ≤ n + 1 := by
    by_contra hlt
    rw [not_le] at hlt
    set M := q.natDegree with hMdef
    have hM : q.coeff M ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hlt)
    have cM := hcoeff M
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < M),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < M + 1), ite_eq_right (by omega)]
      at cM
    have cM1 := hcoeff (M - 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < M - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ M), ite_eq_right (by omega)] at cM1
    have hMc : ((M - 1 : ℕ) : F) + 1 = M := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hM0 : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply prim_not_der hc (-(q.coeff (M - 1)) / ((M : F) * q.coeff M))
    have hDM : D ((M : F) * q.coeff M) = 0 := by
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
      linear_combination -(M : F) * cM
    rw [hMc] at cM1
    rw [Derivation.leibniz_div_const _ _ _ hDM, map_neg, smul_eq_mul]
    field_simp
    linear_combination cM1
  constructor
  · intro hn1
    refine ⟨q.coeff n, q.coeff (n + 1) * (n + 1), ?_, ?_⟩
    · have c1 := hcoeff (n + 1)
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 1 + 1),
        ite_eq_right (by omega)] at c1
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← Nat.cast_add_one,
        Derivation.map_natCast]
      push_cast at c1 ⊢
      linear_combination -((n : F) + 1) * c1
    · rw [hcoeff n, ite_eq_right (by omega)]
      ring
  · rintro rfl
    refine ⟨q.coeff 1, ?_, ?_⟩
    · have c1 := hcoeff 1
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 1),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < 1 + 1),
        ite_eq_right (by omega)] at c1
      linear_combination -c1
    · have h0 : p.coeff 0 - q.coeff 1 * w = D (q.coeff 0) + g := by
        rw [hcoeff 0, ite_eq_left rfl]
        ring
      rw [h0]
      exact (HasLiouvilleForm.der _).add hg

/-- For a hyperexponential `θ` with no new constants, the coefficient problems of a Laurent
polynomial `s / θᵏ` with a Liouville form: the coefficient of `θⁿ⁻ᵏ`, `n ≠ k`, is
`D y + (n − k) w y` for some `y ∈ F`, and some `sₖ − c w` has a Liouville form over `F`, with `c` a
constant. -/
theorem hexp_coeff (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))))
    {s : F[X]} {k : ℕ}
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L (C w * X)))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) :
    (∀ n, n ≠ k → ∃ y : F, D y + (((n : ℤ) - k : ℤ) : F) * w * y = s.coeff n) ∧
      ∃ c : F, D c = 0 ∧ HasLiouvilleForm D (s.coeff k - c * w) := by
  obtain ⟨q, k', g, b, hb, hg, hid⟩ := hexp_reduced hc h
  have hcoeff : ∀ n, s.coeff n =
      (if k ≤ n + k' then (polyDelta D (C w * X) q - C (k' * w) * q).coeff (n + k' - k)
        else 0) + if n = k then g + b * w else 0 := by
    intro n
    have := congrArg (fun r => r.coeff (n + k')) hid
    rw [coeff_mul_X_pow, coeff_add, coeff_C_mul_X_pow, coeff_mul_X_pow'] at this
    rw [this]
    congr 1
    by_cases hnk : n = k
    · rw [ite_eq_left (by omega), ite_eq_left hnk]
    · rw [ite_eq_right (by omega), ite_eq_right hnk]
  refine ⟨fun n hn => ?_, b, hb, ?_⟩
  · rw [hcoeff n, ite_eq_right hn, add_zero]
    split_ifs with hle
    · refine ⟨q.coeff (n + k' - k), ?_⟩
      rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul]
      have hcast : ((n + k' - k : ℕ) : F) = (n : F) + k' - k := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hcast]
      push_cast
      ring
    · exact ⟨0, by simp⟩
  · rw [hcoeff k, ite_eq_left (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left, coeff_sub,
      coeff_polyDelta_hexp, coeff_C_mul]
    have e : D (q.coeff k') + k' * w * q.coeff k' - k' * w * q.coeff k' + (g + b * w) - b * w =
        D (q.coeff k') + g := by ring
    rw [e]
    exact (HasLiouvilleForm.der _).add hg

end Structure

section Residue

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- The residue criterion at a normal irreducible `P` dividing a squarefree `d`: when `a / d + r`
has a Liouville form and `r` is integral at `P`, the residue at `P` is a constant `c`, that is
`P ∣ a − c D d`. -/
theorem residue_const (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t))) {P d a : F[X]}
    (hP : Irreducible P) (hn : ¬ P ∣ polyDelta D t P) (hd : Squarefree d) (hPd : P ∣ d)
    {r : L} (hr : IntegralAt P r)
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L t))
      (algebraMap F[X] L a / algebraMap F[X] L d + r)) :
    ∃ c : F, D c = 0 ∧ P ∣ a - C c * polyDelta D t d := by
  obtain ⟨ι, _, cs, hcD, u, v, hpv⟩ := h
  have hD := stepDer_algebraMap_delta (L := L) D t
  obtain ⟨as, -, has⟩ := exists_const hc cs hcD
  obtain ⟨e, rfl⟩ := hPd
  have he : ¬ P ∣ e := fun ⟨e', he'⟩ => hP.not_isUnit (hd P ⟨e', by rw [he', mul_assoc]⟩)
  have hP0 : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have he0 : algebraMap F[X] L e ≠ 0 := algebraMap_ne_zero_of_not_dvd he
  have hf : IntegralAt P (algebraMap F[X] L P * (algebraMap F[X] L a /
      algebraMap F[X] L (P * e) + r)) := by
    have e1 : algebraMap F[X] L P * (algebraMap F[X] L a / algebraMap F[X] L (P * e) + r) =
        algebraMap F[X] L a / algebraMap F[X] L e + algebraMap F[X] L P * r := by
      rw [map_mul]
      field_simp
    rw [e1]
    have h1 : IntegralAt P (algebraMap F[X] L a / algebraMap F[X] L e) := ⟨a, e, he, rfl⟩
    exact h1.add hP.prime ((integralAt_algebraMap hP.prime P).mul hP.prime hr)
  obtain ⟨-, c₀, hc₀, -, hvan⟩ := liouville_at hD hP hn hf cs hcD
    (fun j => by rw [has j]; exact integralAt_algebraMap hP.prime _) u v hpv
  obtain ⟨c, rfl⟩ := hc c₀ hc₀
  have hcD' : D c = 0 := by
    have h0 := hc₀
    rw [stepDer_C] at h0
    exact C_eq_zero.mp (IsFractionRing.injective F[X] L (h0.trans (map_zero _).symm))
  refine ⟨c, hcD', (vanishesAt_algebraMap_iff (L := L) hP.prime).mp ?_⟩
  -- `(P f − c D P) · e` vanishes at `P`, and it is `a − c D (P e)` up to a multiple of `P`
  have hmul := hvan.mul hP.prime (integralAt_algebraMap hP.prime e)
  have e2 : (algebraMap F[X] L P * (algebraMap F[X] L a / algebraMap F[X] L (P * e) + r) -
      algebraMap F[X] L (C c) * stepDer D (algebraMap F[X] L t) (algebraMap F[X] L P)) *
        algebraMap F[X] L e =
      algebraMap F[X] L (a - C c * polyDelta D t (P * e)) +
        algebraMap F[X] L P * (r * algebraMap F[X] L e +
          algebraMap F[X] L (C c * polyDelta D t e)) := by
    rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [map_sub, map_mul, map_add]
    field_simp
    ring
  rw [e2] at hmul
  have hrest : VanishesAt P (algebraMap F[X] L P * (r * algebraMap F[X] L e +
      algebraMap F[X] L (C c * polyDelta D t e))) :=
    vanishesAt_mul_self ((hr.mul hP.prime (integralAt_algebraMap hP.prime e)).add hP.prime
      (integralAt_algebraMap hP.prime _))
  simpa using hmul.sub hP.prime hrest

end Residue

end ReducedPart

end SympyProofs.Calculus.RischExpLog
