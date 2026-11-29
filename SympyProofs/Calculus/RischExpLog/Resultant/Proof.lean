module

public import SympyProofs.Calculus.RischExpLog.Resultant.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Resultant
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra

/-! `res_θ(d, A − z B)` computed over cleared denominators is the resultant over `F`.

* The coefficients of `constZ d` and `subZMul A B`, their values at `z = a`, and their sizes.
* Scaling `d` by `c` and `A` and `B` by `e` scales the resultant by `cᴺ eᴹ`, by Mathlib's
  `resultant_C_mul_left` and `resultant_C_mul_right` through `resultant_scale_C`. So
  `resScaled c e d A B` is the resultant for all nonzero `c` and `e`.
* `resZ d A B` takes `c` and `e` from representatives of the coefficients, through
  `K.withDenMultiple`, into the subtype of the resultant, which has one element. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {n : ℕ}

theorem dense_C_zero : DensePoly.C (0 : K R n) = 0 := by
  apply DensePoly.ext_coeff
  intro j
  rw [DensePoly.coeff_C, DensePoly.coeff_zero]
  split_ifs <;> rfl

theorem dense_C_eq_zero {c : K R n} (h : DensePoly.C c = 0) : c = 0 := by
  have := congrArg (fun p => p.coeff 0) h
  simp only [DensePoly.coeff_C, ite_true, DensePoly.coeff_zero] at this
  exact this

theorem coeff_constZ (d : DensePoly (K R n)) (j : ℕ) :
    (constZ d).coeff j = DensePoly.C (d.coeff j) := by
  unfold constZ
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hj : j < d.size
  · rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp only [Option.map_some, Option.getD_some]
    rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
  · rw [Array.getElem?_eq_none (by simpa using hj), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le d (by omega)]
    exact dense_C_zero.symm

theorem coeff_subZMul (A B : DensePoly (K R n)) (j : ℕ) :
    (subZMul A B).coeff j = DensePoly.C (A.coeff j) - DensePoly.monomial 1 (B.coeff j) := by
  unfold subZMul
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hj : j < max A.size B.size
  · rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hj), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le A (by omega),
      DensePoly.coeff_eq_zero_of_size_le B (by omega)]
    apply Bridge.toPolynomial_injective
    rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_C, Bridge.toPolynomial_monomial]
    change Bridge.toPolynomial 0 = C 0 - monomial 1 0
    rw [Bridge.toPolynomial_zero]
    simp

theorem specialize_constZ (d : DensePoly (K R n)) (a : K R n) :
    DensePoly.specialize (constZ d) a = Bridge.toPolynomial d := by
  ext j
  rw [DensePoly.coeff_specialize, Bridge.coeff_toPolynomial, coeff_constZ,
    DensePoly.eval_toPolynomial, Bridge.toPolynomial_C, eval_C]

theorem specialize_subZMul (A B : DensePoly (K R n)) (a : K R n) :
    DensePoly.specialize (subZMul A B) a =
      Bridge.toPolynomial A - C a * Bridge.toPolynomial B := by
  ext j
  rw [DensePoly.coeff_specialize, coeff_subZMul, DensePoly.eval_toPolynomial,
    Bridge.toPolynomial_sub, Bridge.toPolynomial_C, Bridge.toPolynomial_monomial, eval_sub,
    eval_C, eval_monomial, pow_one, coeff_sub, coeff_C_mul, Bridge.coeff_toPolynomial,
    Bridge.coeff_toPolynomial, mul_comm]

theorem size_constZ (d : DensePoly (K R n)) : (constZ d).size = d.size := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have h1 := DensePoly.coeff_last_ne_zero_of_pos_size (constZ d) (by omega)
    rw [coeff_constZ, DensePoly.coeff_eq_zero_of_size_le d (by omega)] at h1
    exact h1 dense_C_zero
  · by_contra h
    rw [not_le] at h
    have h1 := DensePoly.coeff_last_ne_zero_of_pos_size d (by omega)
    have h2 := DensePoly.coeff_eq_zero_of_size_le (constZ d) (i := d.size - 1) (by omega)
    rw [coeff_constZ] at h2
    exact h1 (dense_C_eq_zero h2)

theorem natDegree_constZ (d : DensePoly (K R n)) :
    (constZ d).natDegree = (Bridge.toPolynomial d).natDegree := by
  rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one,
    DensePoly.natDegree_eq_size_sub_one, size_constZ]

/-- Two polynomials with the same vanishing coefficients have the same size. -/
theorem size_eq_of_coeff_eq_zero_iff {S : Type} [Zero S] [DecidableEq S] {p q : DensePoly S}
    (h : ∀ j, p.coeff j = 0 ↔ q.coeff j = 0) : p.size = q.size := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    exact DensePoly.coeff_last_ne_zero_of_pos_size p (by omega)
      ((h _).mpr (DensePoly.coeff_eq_zero_of_size_le q (by omega)))
  · by_contra hlt
    rw [not_le] at hlt
    exact DensePoly.coeff_last_ne_zero_of_pos_size q (by omega)
      ((h _).mp (DensePoly.coeff_eq_zero_of_size_le p (by omega)))

theorem coeff_scale_C_eq_zero_iff {u : K R n} (hu : u ≠ 0) (P : DensePoly (DensePoly (K R n)))
    (j : ℕ) : (DensePoly.scale (DensePoly.C u) P).coeff j = 0 ↔ P.coeff j = 0 := by
  rw [DensePoly.coeff_scale_semiring, ← Bridge.toPolynomial_injective.eq_iff,
    ← Bridge.toPolynomial_injective.eq_iff (b := 0), Bridge.toPolynomial_mul,
    Bridge.toPolynomial_C, Bridge.toPolynomial_zero, mul_eq_zero, C_eq_zero]
  simp [hu]

/-- Scaling by a nonzero constant keeps the degree in `θ`. -/
theorem natDegree_scale_C {u : K R n} (hu : u ≠ 0) (P : DensePoly (DensePoly (K R n))) :
    (DensePoly.scale (DensePoly.C u) P).natDegree = P.natDegree := by
  rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one,
    size_eq_of_coeff_eq_zero_iff (coeff_scale_C_eq_zero_iff hu P)]

theorem constZ_scale (c : K R n) (d : DensePoly (K R n)) :
    constZ (DensePoly.scale c d) = DensePoly.scale (DensePoly.C c) (constZ d) := by
  apply DensePoly.ext_coeff
  intro j
  rw [coeff_constZ, DensePoly.coeff_scale_semiring, DensePoly.coeff_scale_semiring,
    coeff_constZ]
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_C, Bridge.toPolynomial_mul, Bridge.toPolynomial_C,
    Bridge.toPolynomial_C, C_mul]

theorem subZMul_scale (e : K R n) (A B : DensePoly (K R n)) :
    subZMul (DensePoly.scale e A) (DensePoly.scale e B) =
      DensePoly.scale (DensePoly.C e) (subZMul A B) := by
  apply DensePoly.ext_coeff
  intro j
  rw [coeff_subZMul, DensePoly.coeff_scale_semiring, DensePoly.coeff_scale_semiring,
    DensePoly.coeff_scale_semiring, coeff_subZMul]
  apply Bridge.toPolynomial_injective
  simp only [Bridge.toPolynomial_sub, Bridge.toPolynomial_mul, Bridge.toPolynomial_C,
    Bridge.toPolynomial_monomial, C_mul, ← C_mul_monomial]
  ring

/-- `resScaled` is the resultant for nonzero `c` and `e`. -/
theorem resScaled_eq {c e : K R n} (hc : c ≠ 0) (he : e ≠ 0) (d A B : DensePoly (K R n)) :
    resScaled c e d A B = DensePoly.resultant (constZ d) (subZMul A B) := by
  unfold resScaled
  rw [constZ_scale, subZMul_scale, DensePoly.resultant_scale_C _ _ _ _
    (natDegree_scale_C hc _) (natDegree_scale_C he _), DensePoly.scale_scale,
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ he)), DensePoly.scale_one]

/-- `res_θ(d, A − z B)` with its proof, from `resScaled` at multiples of the denominators of
representatives of the coefficients of `d`, and of `A` and `B`. -/
def resZSpec (d A B : DensePoly (K R n)) :
    {r : DensePoly (K R n) // r = DensePoly.resultant (constZ d) (subZMul A B)} :=
  haveI : Subsingleton {r : DensePoly (K R n) //
      r = DensePoly.resultant (constZ d) (subZMul A B)} :=
    ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  K.withDenMultiple d.toArray.toList (Poly.C 1) Poly.C_one_ne_zero fun c hc =>
    K.withDenMultiple (A.toArray.toList ++ B.toArray.toList) (Poly.C 1) Poly.C_one_ne_zero
      fun e he => ⟨resScaled (K.ofPoly c) (K.ofPoly e) d A B,
        resScaled_eq (K.ofPoly_eq_zero.not.mpr hc) (K.ofPoly_eq_zero.not.mpr he) d A B⟩

/-- `res_θ(d, A − z B)`, computed over cleared denominators. -/
def resZ (d A B : DensePoly (K R n)) : DensePoly (K R n) := (resZSpec d A B).val

theorem resZ_eq (d A B : DensePoly (K R n)) :
    resZ d A B = DensePoly.resultant (constZ d) (subZMul A B) := (resZSpec d A B).property

end SympyProofs.Calculus.RischExpLog
