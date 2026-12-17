module

public import SympyProofs.Calculus.RischExpLog.Model.Proof
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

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

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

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

end SympyProofs.Calculus.RischExpLog
