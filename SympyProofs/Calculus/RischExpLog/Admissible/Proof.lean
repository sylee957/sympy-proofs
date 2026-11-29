module

public import SympyProofs.Calculus.RischExpLog.Admissible.Program
public import SympyProofs.Calculus.RischExpLog.Denominator.Proof
public import SympyProofs.Calculus.RischExpLog.Bound.Proof

/-! The check of a step is equivalent to no new constants, when the constants below are `k`.

* **Primitive `θ′ = w`.** When `w` is not a derivative, a polynomial `p` of degree `N ≥ 1` has
  `D p ≠ 0`: its top coefficient would be a constant `c`, and the next coefficient would give
  `D p_{N−1} + N c w = 0`. So every nonconstant irreducible is normal, a constant has no pole, and
  it is a polynomial `p` with `D p = 0`, that is an element of `F`. Conversely `θ − y` is a new
  constant when `D y = w`.
* **Hyperexponential `θ′ = w θ`.** When only `λ = 0` makes `λ w` a logarithmic derivative, a
  monic `P` of degree `N ≥ 1` with `P(0) ≠ 0` dividing `D P` would have `D P = N w P`, so
  `D p₀ = N w p₀` for its coefficient `p₀`. So such a `P` is normal, and a constant is a Laurent
  polynomial `Σᵢ cᵢ θⁱ` with `D cᵢ + i w cᵢ = 0`, so only `c₀` is nonzero. Conversely `θ^λ / z` is a
  new constant when `D z = λ w z`.
* **The check.** The specification of the level below reads both conditions off the Risch
  equation `y′ = w` and off `logRelations ⟨0, [w], [], [[]]⟩`, a well-formed problem since
  `w = u′` at `exp u`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Abstract

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

omit [Field L] [Algebra F[X] L] [IsFractionRing F[X] L] in
/-- For a primitive `θ′ = w` with `w` not a derivative, a polynomial with `D p = 0` is constant:
its top coefficient is a constant `c`, and the next one gives `D p_{N−1} + N c w = 0`. -/
theorem prim_natDegree_eq_zero (hw : ∀ y : F, D y ≠ w) {p : F[X]}
    (h : polyDelta D (C w) p = 0) : p.natDegree = 0 := by
  by_contra hne
  set N := p.natDegree with hNdef
  have hN : 0 < N := Nat.pos_of_ne_zero hne
  have hp0 : p ≠ 0 := fun h0 => hne (by rw [hNdef, h0, natDegree_zero])
  have hpN : p.coeff N ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hcoeff : ∀ i, D (p.coeff i) + p.coeff (i + 1) * (i + 1) * w = 0 := fun i => by
    rw [← coeff_polyDelta_prim, h, coeff_zero]
  have cN := hcoeff N
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self N), zero_mul, zero_mul, add_zero] at cN
  have cN1 := hcoeff (N - 1)
  rw [Nat.sub_add_cancel hN] at cN1
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hMc : ((N - 1 : ℕ) : F) + 1 = N := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]
  rw [hMc] at cN1
  have hDM : D ((N : F) * p.coeff N) = 0 := by
    rw [Derivation.leibniz, cN, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
  apply hw (-(p.coeff (N - 1)) / ((N : F) * p.coeff N))
  rw [Derivation.leibniz_div_const _ _ _ hDM, map_neg, smul_eq_mul]
  field_simp
  linear_combination -cN1

omit [IsFractionRing F[X] L] in
/-- For a primitive `θ′ = w` with `w` not a derivative, every nonconstant polynomial is normal. -/
theorem prim_normal_of_not_der (hw : ∀ y : F, D y ≠ w) {P : F[X]} (hP : 0 < P.natDegree) :
    ¬ P ∣ polyDelta D (C w) P := by
  intro h
  obtain ⟨Q, hQm, hQd, -, hQ⟩ := dvd_delta_monic D (C w) (ne_zero_of_natDegree_gt hP) h
  have h0 := eq_zero_of_dvd_of_degree_lt hQ (degree_polyDelta_prim_lt D w hQm)
  have := prim_natDegree_eq_zero hw h0
  omega

/-- For a primitive `θ′ = w` with `w` not a derivative below, `F(θ)` has no new constants. -/
theorem noNewConstants_prim (hw : ∀ y : F, D y ≠ w) :
    NoNewConstants F (stepDer D (algebraMap F[X] L (C w))) := by
  intro x hx
  have hD := stepDer_algebraMap_delta (L := L) D (C w)
  obtain ⟨p, rfl⟩ := exists_eq_algebraMap (L := L) fun P hP =>
    integralAt_of_mul_der hD hP (prim_normal_of_not_der hw
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)))
      (by rw [hx, mul_zero]; exact IntegralAt.zero hP.prime)
  rw [hD] at hx
  have hp := prim_natDegree_eq_zero hw
    (IsFractionRing.injective F[X] L (hx.trans (map_zero _).symm))
  exact ⟨p.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hp]⟩

omit [IsFractionRing F[X] L] in
/-- For `θ′ = w θ` with only `λ = 0` making `λ w` a logarithmic derivative, every nonconstant `P`
with `P(0) ≠ 0` is normal. -/
theorem hexp_normal_of_unique (hu : ∀ j : ℤ, IsLogDeriv D ((j : F) * w) → j = 0) {P : F[X]}
    (hP : 0 < P.natDegree) (h0 : P.coeff 0 ≠ 0) : ¬ P ∣ polyDelta D (C w * X) P := by
  intro h
  obtain ⟨Q, hQm, hQd, hQ0, hQ⟩ := dvd_delta_monic D (C w * X) (ne_zero_of_natDegree_gt hP) h
  rw [← hQd] at hP
  replace h0 : Q.coeff 0 ≠ 0 := fun e => h0 (hQ0.mp e)
  have hdvd : Q ∣ polyDelta D (C w * X) Q - C (Q.natDegree * w) * Q :=
    dvd_sub hQ (dvd_mul_left _ _)
  have heq := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd
    (degree_polyDelta_hexp_sub_lt D w hQm))
  have hcoeff : D (Q.coeff 0) = Q.natDegree * w * Q.coeff 0 := by
    have := congrArg (fun p => p.coeff 0) heq
    simp only [coeff_polyDelta_hexp, coeff_C_mul] at this
    simpa using this
  have hj := hu Q.natDegree ⟨Q.coeff 0, h0, by rw [hcoeff]; push_cast; ring⟩
  omega

/-- For `θ′ = w θ` with only `λ = 0` making `λ w` a logarithmic derivative below, `F(θ)` has no
new constants: a constant is a Laurent polynomial `Σᵢ cᵢ θⁱ` with `D cᵢ + i w cᵢ = 0`. -/
theorem noNewConstants_hexp (hu : ∀ j : ℤ, IsLogDeriv D ((j : F) * w) → j = 0) :
    NoNewConstants F (stepDer D (algebraMap F[X] L (C w * X))) := by
  intro x hx
  have hD := stepDer_algebraMap_delta (L := L) D (C w * X)
  obtain ⟨s, e, rfl⟩ := exists_eq_div_X_pow (L := L) fun P hP hX =>
    integralAt_of_mul_der hD hP (hexp_normal_of_unique hu
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP))
      fun h0 => hX (X_dvd_iff.mpr h0)) (by rw [hx, mul_zero]; exact IntegralAt.zero hP.prime)
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hDs : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ e) =
      algebraMap F[X] L (polyDelta D (C w * X) s - C (e * w) * s) /
        algebraMap F[X] L X ^ e := by
    rw [der_div, ← map_pow, hD, hD, polyDelta_hexp_X_pow]
    simp only [map_sub, map_mul, map_pow]
    field_simp
  rw [hDs, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hX)] at hx
  have hs := IsFractionRing.injective F[X] L (hx.trans (map_zero _).symm)
  have hcoeff : ∀ i, D (s.coeff i) = (((e : ℤ) - i : ℤ) : F) * w * s.coeff i := fun i => by
    have := congrArg (·.coeff i) hs
    simp only [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul, coeff_zero] at this
    push_cast
    linear_combination this
  have hse : ∀ i, i ≠ e → s.coeff i = 0 := by
    intro i hi
    by_contra hne
    have := hu ((e : ℤ) - i) ⟨s.coeff i, hne, hcoeff i⟩
    omega
  refine ⟨s.coeff e, ?_⟩
  have hs' : s = C (s.coeff e) * X ^ e := by
    ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact hse i h
  conv_lhs => rw [hs']
  rw [map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hX)]

end Abstract

section Model

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- The constants of height `0` are `k`: `Model k 0` is `k`. -/
theorem constantsAre_height_zero (w : Fin 0 → Model k 0) : ConstantsAre k (modelDer w) := by
  intro x _
  obtain ⟨p, q, -, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) x
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [map_div₀, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 0) k) (Model k 0),
    MvPolynomial.algebraMap_eq, ← MvPolynomial.eq_C_of_isEmpty,
    ← MvPolynomial.eq_C_of_isEmpty]

/-- With the constants `k` below, the step has the constants `k` exactly when it adds none. -/
theorem constantsAre_tower_iff (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i))) :
    ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) ↔
      NoNewConstants (Model k n) (stepDer (modelDer fun i => K.val k (v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k m.deriv))) := by
  constructor
  · exact noNewConstants_of_admissible v m k
  · intro hc x hx
    rw [modelDer_tower v m k] at hx
    obtain ⟨a, rfl⟩ := hc x hx
    rw [stepDer_C] at hx
    have ha : modelDer (fun i => K.val k (v i)) a = 0 :=
      C_injective (IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
        (by rw [hx, C_0, map_zero]))
    obtain ⟨c, rfl⟩ := hk0 a ha
    exact ⟨c, algebraMap_const k c⟩

end Model

section Check

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

/-- **The check of a step.** When the constants below are `k` and the level below meets its
specification, the step adds no constants exactly when `stepAdmissible` passes: for a primitive
`θ′ = w`, exactly when `w` is not a derivative below, and for `θ = exp u`, exactly when only
`λ = 0` makes `λ u′` a logarithmic derivative below. -/
theorem stepAdmissible_iff {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀) :
    stepAdmissible B m = true ↔ ConstantsAre k (modelDer fun i => K.val k (n := n + 1)
        (m.tower v i)) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  rw [constantsAre_tower_iff k v m hk0]
  cases m with
  | prim w₀ =>
    have e : polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) := polyVal_C k w₀
    rw [e]
    simp only [stepAdmissible, Option.isNone_iff_eq_none]
    constructor
    · intro hr
      exact noNewConstants_prim fun y hy =>
        hB.risch_complete hr y (by rw [map_zero, zero_mul, add_zero, hy])
    · intro hc
      cases hr : B.risch 0 w₀ with
      | none => rfl
      | some y =>
        exfalso
        have h := hB.risch_sound hr
        rw [zero_mul, add_zero] at h
        exact prim_not_der hc (K.val k y) (by rw [← K.val_der, h])
  | hexp w₀ =>
    obtain ⟨u, hu⟩ := hw w₀ rfl
    have hwf := LogProblem.wellFormed_single v (0 : K R (nc + n)) (w := w₀) ⟨u, hu⟩
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    rw [e]
    have hval : ∀ j : ℤ, (⟨0, [w₀], [], [[]]⟩ : LogProblem R nc (nc + n)).value k [j] =
        (j : Model k n) * K.val k w₀ := fun j => by
      simp [LogProblem.value]
    simp only [stepAdmissible, beq_iff_eq]
    constructor
    · intro h
      refine noNewConstants_hexp fun j hj => ?_
      have := hB.logRelations_unique hwf h [j] rfl (by rw [hval]; exact hj)
      simpa using this
    · intro hc
      refine hB.logRelations_complete hwf rfl (by rw [hval]; simpa using isLogDeriv_zero _)
        fun ms hms h => ?_
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hms
      rw [hval] at h
      have hj := hexp_isLogDeriv_unique hc (x := 0) (μ₁ := j) (μ₂ := 0)
        (by rwa [zero_add]) (by simpa using isLogDeriv_zero _)
      rw [hj]

end Check

end SympyProofs.Calculus.RischExpLog
