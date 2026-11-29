module

public import SympyProofs.Calculus.RischExpLog.Constants.Program
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Floor

/-! The law of `RationalRelations`, and the rational value of a constant of `K ℤ 0`. The law is
stated for integer vectors. It gives the rational relations among the constants in any field of
characteristic zero that contains them, so `natValue` finds every natural number.

The natural roots of `Σⱼ cⱼ zʲ` over `C` are found from a nonzero row: a root `m` makes `(mʲ)ⱼ`
an integer relation, so it is a root of the row polynomial over `ℚ`. A natural root `m ≥ 1` of a
nonzero `p` over `ℚ` has `m |lc p| ≤ Σ_{i < deg p} |pᵢ|`, and no root reaches a `B > 0` at which
the leading term dominates, `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The law of `RationalRelations`. -/
class LawfulRationalRelations (R : Type) [CommRing R] [RationalRelations R] : Prop where
  /-- Each row has one entry per constant. -/
  length_rows (cs : List R) : ∀ r ∈ RationalRelations.rows cs, r.length = cs.length
  /-- An integer vector satisfies the rows exactly when its combination of the constants is
  `0`. -/
  rows_iff (cs : List R) (z : List ℤ) (hz : z.length = cs.length) :
    (∀ r ∈ RationalRelations.rows cs, rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0) ↔
      (List.zipWith (fun (a : ℤ) (c : R) => (a : R) * c) z cs).sum = 0

theorem rowValue_map_mul (r q : List ℚ) (d : ℚ) :
    rowValue r (q.map (· * d)) = rowValue r q * d := by
  induction r generalizing q with
  | nil => simp [rowValue]
  | cons a r ih =>
    cases q with
    | nil => simp [rowValue]
    | cons b q =>
      simp only [rowValue, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- A common denominator `D` of a list of rationals, with the integer vector `D · q`. -/
theorem exists_intVector (q : List ℚ) : ∃ (D : ℕ) (z : List ℤ), D ≠ 0 ∧ z.length = q.length ∧
    z.map (fun a : ℤ => (a : ℚ)) = q.map (· * (D : ℚ)) := by
  induction q with
  | nil => exact ⟨1, [], one_ne_zero, rfl, rfl⟩
  | cons a q ih =>
    obtain ⟨D, z, hD, hz, hzq⟩ := ih
    refine ⟨D * a.den, (a.num * D) :: z.map (· * a.den), mul_ne_zero hD a.den_nz,
      by simp [hz], ?_⟩
    simp only [List.map_cons, List.map_map]
    congr 1
    · push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    · have := congrArg (List.map (· * (a.den : ℚ))) hzq
      simp only [List.map_map] at this
      convert this using 2
      · funext x
        simp
      · funext x
        simp [mul_assoc]

/-- The rows describe the rational relations among the constants in any field of characteristic
zero that contains them. -/
theorem rows_iff_field {R : Type} [CommRing R] [RationalRelations R] [LawfulRationalRelations R]
    {k : Type} [Field k] [CharZero k] (f : R →+* k) (hf : Function.Injective f)
    (cs : List R) (q : List ℚ) (hq : q.length = cs.length) :
    (∀ r ∈ RationalRelations.rows cs, rowValue r q = 0) ↔
      (List.zipWith (fun (a : ℚ) (c : R) => (a : k) * f c) q cs).sum = 0 := by
  obtain ⟨D, z, hD, hz, hzq⟩ := exists_intVector q
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hDk : (D : k) ≠ 0 := by exact_mod_cast hD
  have h1 : ∀ r, rowValue r q = 0 ↔ rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0 := fun r => by
    rw [hzq, rowValue_map_mul, mul_eq_zero, or_iff_left hDq]
  have h2 : (List.zipWith (fun (a : ℤ) (c : R) => (a : R) * c) z cs).sum = 0 ↔
      (List.zipWith (fun (a : ℚ) (c : R) => (a : k) * f c) q cs).sum = 0 := by
    rw [← map_eq_zero_iff f hf, map_list_sum, List.map_zipWith]
    simp only [map_mul, map_intCast]
    have e : ∀ a : ℤ, (a : k) = ((a : ℚ) : k) := fun a => (Rat.cast_intCast a).symm
    simp only [e]
    rw [← List.zipWith_map_left (f := fun a : ℤ => (a : ℚ))
      (g := fun (b : ℚ) (c : R) => (b : k) * f c), hzq, List.zipWith_map_left]
    simp only [Rat.cast_mul, Rat.cast_natCast, mul_right_comm _ (D : k)]
    rw [← List.map_zipWith (f := (· * (D : k))) (g := fun (a : ℚ) (c : R) => (a : k) * f c),
      List.sum_map_mul_right]
    simp [hDk]
  simp_rw [h1]
  rw [LawfulRationalRelations.rows_iff cs z (hz.trans hq), h2]

section Rat

open Hex

/-- The value of a polynomial in no variables is its constant coefficient. -/
theorem constantCoeff_toMvPolynomial {R : Type} [CommRing R] [DecidableEq R] (p : Poly 0 R) :
    MvPolynomial.constantCoeff (HexMvPolyTheory.toMvPolynomial p) = Poly.const p := by
  rw [MvPolynomial.constantCoeff_eq, ← HexMvPolyTheory.monoEquiv_zero,
    HexMvPolyTheory.coeff_toMvPolynomial]
  rfl

theorem constantCoeff_rat_injective :
    Function.Injective ((Int.castRingHom ℚ).comp
      (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) ℤ →+* ℤ)) := by
  intro p q h
  rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q]
  exact congrArg MvPolynomial.C (Int.cast_injective h)

/-- The model of `K ℤ 0` in `ℚ`. -/
noncomputable def modelToRat : Model ℤ 0 →+* ℚ :=
  IsFractionRing.lift constantCoeff_rat_injective

theorem modelToRat_toModel (p : Poly 0 ℤ) :
    modelToRat p.toModel = ((Poly.const p : ℤ) : ℚ) := by
  rw [modelToRat, Poly.toModel, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
    constantCoeff_toMvPolynomial, eq_intCast]

/-- The rational value of a constant over `ℤ`, from any fraction that stands for it. -/
def K.toRat : K ℤ 0 → ℚ :=
  Quotient.lift (fun a : Frac 0 ℤ => ((Poly.const a.num : ℤ) : ℚ) / ((Poly.const a.den : ℤ) : ℚ))
    fun a b h => by
      have key : ∀ c : Frac 0 ℤ, ((Poly.const c.num : ℤ) : ℚ) / ((Poly.const c.den : ℤ) : ℚ) =
          modelToRat c.toModel := fun c => by
        rw [Frac.toModel, map_div₀, modelToRat_toModel, modelToRat_toModel]
      rw [key, key, (Frac.sameValue_iff a b).mp h]

theorem K.toRat_eq (x : K ℤ 0) : K.toRat x = modelToRat (K.toModelHom x) := by
  induction x using K.ind with
  | h a =>
    change ((Poly.const a.num : ℤ) : ℚ) / ((Poly.const a.den : ℤ) : ℚ) = modelToRat a.toModel
    rw [Frac.toModel, map_div₀, modelToRat_toModel, modelToRat_toModel]

/-- The rational value as a ring homomorphism. -/
noncomputable def K.toRatHom : K ℤ 0 →+* ℚ := modelToRat.comp K.toModelHom

theorem K.toRat_eq_hom (x : K ℤ 0) : K.toRat x = K.toRatHom x := K.toRat_eq x

theorem K.toRatHom_injective : Function.Injective K.toRatHom :=
  modelToRat.injective.comp K.toModel_injective

end Rat

section Base

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem constantCoeff_injective :
    Function.Injective (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) F →+* F) := by
  intro p q h
  rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q]
  exact congrArg MvPolynomial.C h

/-- The model of `K F 0` in a field `F`. -/
noncomputable def modelToBase : Model F 0 →+* F :=
  IsFractionRing.lift constantCoeff_injective

theorem modelToBase_toModel (p : Poly 0 F) : modelToBase p.toModel = Poly.const p := by
  rw [modelToBase, Poly.toModel, IsFractionRing.lift_algebraMap, constantCoeff_toMvPolynomial]

/-- The element of a field `F` that a constant over `F` stands for, from any fraction that
stands for it. -/
def K.toBase : K F 0 → F :=
  Quotient.lift (fun a : Frac 0 F => Poly.const a.num / Poly.const a.den) fun a b h => by
    have key : ∀ c : Frac 0 F, Poly.const c.num / Poly.const c.den = modelToBase c.toModel :=
      fun c => by rw [Frac.toModel, map_div₀, modelToBase_toModel, modelToBase_toModel]
    rw [key, key, (Frac.sameValue_iff a b).mp h]

variable [PolyGcd F]

/-- The element of `F` as a ring homomorphism. -/
noncomputable def K.toBaseHom : K F 0 →+* F := modelToBase.comp K.toModelHom

theorem K.toBase_eq_hom (x : K F 0) : K.toBase x = K.toBaseHom x := by
  induction x using K.ind with
  | h a =>
    change Poly.const a.num / Poly.const a.den = modelToBase a.toModel
    rw [Frac.toModel, map_div₀, modelToBase_toModel, modelToBase_toModel]

theorem K.toBaseHom_injective : Function.Injective (K.toBaseHom (F := F)) :=
  (modelToBase (F := F)).injective.comp K.toModel_injective

/-- Rows on the constants over a field `F`, given by rows on their elements of `F`, are lawful
when those are. -/
theorem K.lawful_of_toBase [RationalRelations (K F 0)] (rows : List F → List (List ℚ))
    (hrows : ∀ cs, RationalRelations.rows cs = rows (cs.map K.toBase))
    (hlen : ∀ as, ∀ r ∈ rows as, r.length = as.length)
    (hiff : ∀ as (z : List ℤ), z.length = as.length →
      ((∀ r ∈ rows as, rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0) ↔
        (List.zipWith (fun (a : ℤ) (c : F) => (a : F) * c) z as).sum = 0)) :
    LawfulRationalRelations (K F 0) where
  length_rows cs r hr := by
    rw [hrows] at hr
    simpa using hlen _ r hr
  rows_iff cs z hz := by
    rw [hrows, hiff _ z (by simpa using hz),
      ← map_eq_zero_iff K.toBaseHom K.toBaseHom_injective, map_list_sum, List.map_zipWith]
    simp only [map_mul, map_intCast, ← K.toBase_eq_hom, List.zipWith_map_right]

end Base

section Value

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

/-- An answer of `natValue` is the constant. -/
theorem natValue_some [RationalRelations (K R nc)] {y : K R nc} {m : ℕ}
    (h : natValue y = some m) : y = m := by
  unfold natValue at h
  split at h
  · exact absurd h (by simp)
  · dsimp only at h
    split_ifs at h with hy
    simp only [Option.some.injEq] at h
    subst h
    exact beq_iff_eq.mp hy

/-- `natValue` finds every natural number. -/
theorem natValue_natCast [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    [CharZero (K R nc)] (m : ℕ) : natValue (m : K R nc) = some m := by
  have hrel : ∀ q0 q1 : ℚ, (∀ r ∈ RationalRelations.rows [(m : K R nc), 1],
      rowValue r [q0, q1] = 0) ↔ (q0 : K R nc) * m + (q1 : K R nc) = 0 := fun q0 q1 => by
    rw [rows_iff_field (RingHom.id (K R nc)) Function.injective_id [(m : K R nc), 1] [q0, q1] rfl]
    simp
  have h1 := (hrel 1 (-m)).mpr (by push_cast; ring)
  have h0 : ¬ ∀ r ∈ RationalRelations.rows [(m : K R nc), 1], rowValue r [0, 1] = 0 := by
    rw [hrel]
    simp
  have hlen : ∀ r ∈ RationalRelations.rows [(m : K R nc), 1], r.length = 2 := fun r hr =>
    LawfulRationalRelations.length_rows _ r hr
  have hval : ∀ r ∈ RationalRelations.rows [(m : K R nc), 1], ∀ q0 q1 : ℚ,
      rowValue r [q0, q1] = r.getD 0 0 * q0 + r.getD 1 0 * q1 := fun r hr q0 q1 => by
    obtain ⟨r0, r1, rfl⟩ := List.length_eq_two.mp (hlen r hr)
    simp [rowValue]
  unfold natValue
  split
  · rename_i hnone
    refine absurd (fun r hr => ?_) h0
    have hr1 : r.getD 1 0 = 0 := by
      have := List.find?_eq_none.mp hnone r hr
      simpa using this
    rw [hval r hr, hr1]
    simp
  · rename_i r hfind
    have hr := List.mem_of_find?_eq_some hfind
    have hr1 : r.getD 1 0 ≠ 0 := by simpa using List.find?_some hfind
    have hm := h1 r hr
    rw [hval r hr] at hm
    have hq : r.getD 0 0 / r.getD 1 0 = m := by
      field_simp
      linear_combination hm
    dsimp only
    rw [hq, Rat.num_natCast, Int.toNat_natCast]
    simp

end Value

section Roots

open Polynomial

section Horner

variable {M : Type} [CommSemiring M]

/-- `Σⱼ cⱼ Xʲ` as a polynomial. -/
noncomputable def listPoly : List M → M[X]
  | [] => 0
  | c :: cs => C c + X * listPoly cs

theorem eval_listPoly (cs : List M) (x : M) : (listPoly cs).eval x = evalList cs x := by
  induction cs with
  | nil => simp [listPoly, evalList]
  | cons c cs ih =>
    simp only [listPoly, eval_add, eval_C, eval_mul, eval_X, ih]
    rfl

theorem coeff_listPoly (cs : List M) (i : ℕ) : (listPoly cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [listPoly]
  | cons c cs ih =>
    cases i with
    | zero => simp [listPoly]
    | succ i => simp [listPoly, coeff_X_mul, ih]

theorem listPoly_ne_zero {cs : List M} {c : M} (hc : c ∈ cs) (h0 : c ≠ 0) : listPoly cs ≠ 0 := by
  intro h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have := coeff_listPoly cs i
  rw [h, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at this
  exact h0 this.symm

/-- The values `cs.getD i 0` of `listPoly cs` give it back from any nonzero entry. -/
theorem listPoly_ne_zero_of_any {cs : List M} [DecidableEq M]
    (h : cs.any (· != 0) = true) : listPoly cs ≠ 0 := by
  obtain ⟨c, hc, hc0⟩ := List.any_eq_true.mp h
  exact listPoly_ne_zero hc (by simpa using hc0)

/-- `(1, x, …, x^{k−1})`. -/
def powers (x : M) : ℕ → List M
  | 0 => []
  | k + 1 => 1 :: (powers x k).map (x * ·)

theorem length_powers (x : M) (k : ℕ) : (powers x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powers, ih]

theorem map_powers {N : Type} [CommSemiring N] (φ : M →+* N) (x : M) (k : ℕ) :
    (powers x k).map φ = powers (φ x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powers, List.map_cons, map_one, List.map_map]
    congr 1
    rw [← ih, List.map_map]
    exact List.map_congr_left fun y _ => by simp

theorem sum_zipWith_map_mul (as bs : List M) (x : M) :
    (List.zipWith (· * ·) as (bs.map (x * ·))).sum = x * (List.zipWith (· * ·) as bs).sum := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
      ring

/-- Horner's rule is the value of the coefficients at the powers. -/
theorem sum_zipWith_powers (cs : List M) (x : M) :
    (List.zipWith (· * ·) cs (powers x cs.length)).sum = evalList cs x := by
  induction cs with
  | nil => simp [evalList]
  | cons c cs ih =>
    simp only [List.length_cons, powers, List.zipWith_cons_cons, List.sum_cons,
      sum_zipWith_map_mul, ih, mul_one]
    rfl

theorem evalList_map {N : Type} [CommSemiring N] (φ : M →+* N) (cs : List M) (x : M) :
    evalList (cs.map φ) (φ x) = φ (evalList cs x) := by
  induction cs with
  | nil => simp [evalList]
  | cons c cs ih =>
    simp only [List.map_cons, evalList, List.foldr_cons] at ih ⊢
    rw [ih, map_add, map_mul]

end Horner

/-- A natural root `m ≥ 1` of a nonzero `p` over `ℚ` has `m |lc p| ≤ Σ_{i < deg p} |pᵢ|`. -/
theorem natRoot_le {p : ℚ[X]} (hp : p ≠ 0) {m : ℕ} (hm : 0 < m) (h : p.eval (m : ℚ) = 0) :
    (m : ℚ) * |p.leadingCoeff| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| := by
  set d := p.natDegree with hd
  have hx : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exfalso
    have hp0 : p.natDegree = 0 := hd0
    rw [eq_C_of_natDegree_eq_zero hp0, eval_C] at h
    exact hp (by rw [eq_C_of_natDegree_eq_zero hp0, h, C_0])
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hd] at h
  have e : p.coeff d * (m : ℚ) ^ d = -∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i := by
    linear_combination h
  have key : |p.coeff d| * (m : ℚ) ^ d ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i := by
    calc |p.coeff d| * (m : ℚ) ^ d = |p.coeff d * (m : ℚ) ^ d| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) m) d)]
      _ = |∑ i ∈ Finset.range d, p.coeff i * (m : ℚ) ^ i| := by rw [e, abs_neg]
      _ ≤ ∑ i ∈ Finset.range d, |p.coeff i * (m : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i := Finset.sum_congr rfl fun i _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) m) i)]
  have key2 : ∑ i ∈ Finset.range d, |p.coeff i| * (m : ℚ) ^ i ≤
      (∑ i ∈ Finset.range d, |p.coeff i|) * (m : ℚ) ^ (d - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have : i ≤ d - 1 := by
      rw [Finset.mem_range] at hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx this) (abs_nonneg _)
  have hpow : (m : ℚ) ^ d = m * m ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : (0 : ℚ) < (m : ℚ) ^ (d - 1) := by positivity
  rw [leadingCoeff, ← hd]
  rw [hpow] at key
  nlinarith

theorem sum_range_eq_list (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A natural number below a nonnegative rational is below the floor computed from its numerator
and denominator. -/
theorem le_num_div_den {x : ℚ} {m : ℕ} (h : (m : ℚ) ≤ x) : m ≤ x.num.toNat / x.den := by
  rw [Nat.le_div_iff_mul_le x.den_pos]
  have hx : 0 ≤ x := le_trans (Nat.cast_nonneg m) h
  have h2 : (0 : ℤ) ≤ x.num := Rat.num_nonneg.mpr hx
  have h1 : (m : ℚ) * x.den ≤ x.num := by
    calc (m : ℚ) * x.den ≤ x * x.den := by gcongr
      _ = x.num := Rat.mul_den_eq_num x
  have h3 : ((m * x.den : ℕ) : ℤ) ≤ x.num := by exact_mod_cast h1
  omega

/-- A natural root of a nonzero `p` is at most `natRootBound p`. -/
theorem le_natRootBound {p : Hex.DensePoly ℚ} (hp : p ≠ 0) {m : ℕ}
    (h : (Bridge.toPolynomial p).eval (m : ℚ) = 0) : m ≤ natRootBound p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  have hT : Bridge.toPolynomial p ≠ 0 := fun h0 =>
    hp ((Bridge.equiv (R := ℚ)).injective (h0.trans Bridge.toPolynomial_zero.symm))
  have hle := natRoot_le hT hm h
  have hlc : 0 < |(Bridge.toPolynomial p).leadingCoeff| :=
    abs_pos.mpr (leadingCoeff_ne_zero.mpr hT)
  have hm' : (m : ℚ) ≤ (∑ i ∈ Finset.range (Bridge.toPolynomial p).natDegree,
      |(Bridge.toPolynomial p).coeff i|) / |(Bridge.toPolynomial p).leadingCoeff| := by
    rw [le_div_iff₀ hlc]
    exact hle
  have hb := le_num_div_den hm'
  unfold natRootBound
  simp only [Bridge.natDegree_toPolynomial, Bridge.coeff_toPolynomial,
    Bridge.leadingCoeff_toPolynomial, Hex.DensePoly.natDegree_eq_size_sub_one] at hb
  dsimp only
  rw [sum_range_eq_list]
  omega

/-- At a root `x ≥ 0` of `p`, `|lc p| xᵈ ≤ Σ_{i < d} |pᵢ| xⁱ` for `d = deg p`. -/
theorem lc_mul_pow_le_of_root {p : ℚ[X]} {x : ℚ} (hx : 0 ≤ x) (h : p.eval x = 0) :
    |p.leadingCoeff| * x ^ p.natDegree ≤
      ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ i := by
  rw [eval_eq_sum_range, Finset.sum_range_succ] at h
  have e : p.coeff p.natDegree * x ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by linear_combination h
  calc |p.leadingCoeff| * x ^ p.natDegree = |p.coeff p.natDegree * x ^ p.natDegree| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx _), leadingCoeff]
    _ = |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| := by rw [e, abs_neg]
    _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * x ^ i :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]

/-- When the leading term of `p` dominates at `B > 0`, `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ`, no
`x ≥ B` is a root: `|lc p| xᵈ Bᵈ ≤ (Σ_{i < d} |pᵢ| xⁱ) Bᵈ ≤ xᵈ Σ_{i < d} |pᵢ| Bⁱ`. -/
theorem eval_ne_zero_of_dominates {p : ℚ[X]} {B x : ℚ} (hB : 0 < B) (hBx : B ≤ x)
    (hdom : ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * B ^ i <
      |p.leadingCoeff| * B ^ p.natDegree) : p.eval x ≠ 0 := by
  intro h
  have hx : 0 < x := lt_of_lt_of_le hB hBx
  have h1 := lc_mul_pow_le_of_root hx.le h
  set d := p.natDegree
  have h2 : (∑ i ∈ Finset.range d, |p.coeff i| * x ^ i) * B ^ d ≤
      x ^ d * ∑ i ∈ Finset.range d, |p.coeff i| * B ^ i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ d := (Finset.mem_range.mp hi).le
    have hpow : x ^ i * B ^ d ≤ x ^ d * B ^ i := by
      have e1 : B ^ d = B ^ i * B ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      have e2 : x ^ d = x ^ i * x ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      have h3 : B ^ (d - i) ≤ x ^ (d - i) := pow_le_pow_left₀ hB.le hBx _
      have h4 : 0 ≤ x ^ i * B ^ i := by positivity
      rw [e1, e2]
      nlinarith
    calc |p.coeff i| * x ^ i * B ^ d = |p.coeff i| * (x ^ i * B ^ d) := by ring
      _ ≤ |p.coeff i| * (x ^ d * B ^ i) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = x ^ d * (|p.coeff i| * B ^ i) := by ring
  have hxd : 0 < x ^ d := pow_pos hx d
  have hBd : 0 < B ^ d := pow_pos hB d
  have h5 : |p.leadingCoeff| * x ^ d * B ^ d ≤
      (∑ i ∈ Finset.range d, |p.coeff i| * x ^ i) * B ^ d :=
    mul_le_mul_of_nonneg_right h1 hBd.le
  have h6 : x ^ d * ∑ i ∈ Finset.range d, |p.coeff i| * B ^ i <
      x ^ d * (|p.leadingCoeff| * B ^ d) :=
    mul_lt_mul_of_pos_left hdom hxd
  nlinarith

/-- `dominatesAt` is the domination of the leading term, read on the polynomial. -/
theorem dominatesAt_iff (p : Hex.DensePoly ℚ) (B : ℕ) :
    dominatesAt p B = true ↔
      ∑ i ∈ Finset.range (Bridge.toPolynomial p).natDegree,
          |(Bridge.toPolynomial p).coeff i| * (B : ℚ) ^ i <
        |(Bridge.toPolynomial p).leadingCoeff| * (B : ℚ) ^ (Bridge.toPolynomial p).natDegree := by
  simp only [dominatesAt, decide_eq_true_eq, Bridge.natDegree_toPolynomial,
    Bridge.coeff_toPolynomial, Bridge.leadingCoeff_toPolynomial,
    Hex.DensePoly.natDegree_eq_size_sub_one]
  rw [sum_range_eq_list]

/-- Every natural root of a nonzero `p` is below `doublingBound p fuel B`, from any `B ≥ 1`. -/
theorem lt_doublingBound {p : Hex.DensePoly ℚ} (hp : p ≠ 0) {m : ℕ}
    (h : (Bridge.toPolynomial p).eval (m : ℚ) = 0) :
    ∀ (fuel B : ℕ), 1 ≤ B → m < doublingBound p fuel B
  | 0, _, _ => by
    have := le_natRootBound hp h
    unfold doublingBound
    omega
  | fuel + 1, B, hB => by
    unfold doublingBound
    split
    · rename_i hdom
      by_contra hmB
      exact eval_ne_zero_of_dominates (B := (B : ℚ)) (by exact_mod_cast hB)
        (by exact_mod_cast Nat.le_of_not_lt hmB) ((dominatesAt_iff p B).mp hdom) h
    · exact lt_doublingBound hp h fuel (2 * B) (by omega)

/-- The candidate of a linear `p` with root `r`: `r` when it is a natural number. -/
theorem mem_natCandidate (r : ℚ) (m : ℕ) :
    m ∈ (if (r.den == 1 && decide (0 ≤ r.num)) = true then [r.num.toNat] else []) ↔
      (m : ℚ) = r := by
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨hd, hn⟩ := hc
    rw [List.mem_singleton]
    have hr : ((r.num.toNat : ℕ) : ℚ) = r := by
      rw [← Rat.intCast_num_of_den_eq_one hd, ← Int.toNat_of_nonneg hn]
      norm_cast
    constructor
    · rintro rfl
      exact hr
    · intro h
      exact_mod_cast h.trans hr.symm
  · simp only [List.not_mem_nil, false_iff]
    intro h
    apply hc
    subst h
    simp [Rat.den_natCast, Rat.num_natCast]

/-- `natRootsQ` finds exactly the natural roots of a nonzero `p` over `ℚ`. -/
theorem natRootsQ_mem {p : Hex.DensePoly ℚ} (hp : p ≠ 0) (m : ℕ) :
    m ∈ natRootsQ p ↔ (Bridge.toPolynomial p).eval (m : ℚ) = 0 := by
  have hT : Bridge.toPolynomial p ≠ 0 := fun h0 =>
    hp ((Bridge.equiv (R := ℚ)).injective (h0.trans Bridge.toPolynomial_zero.symm))
  unfold natRootsQ
  by_cases h2 : p.size = 2
  · have hdeg : (Bridge.toPolynomial p).natDegree = 1 := by
      rw [Bridge.natDegree_toPolynomial, Hex.DensePoly.natDegree_eq_size_sub_one, h2]
    have hc1 : p.coeff 1 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hT
      rwa [leadingCoeff, hdeg, Bridge.coeff_toPolynomial] at this
    have heval : (Bridge.toPolynomial p).eval (m : ℚ) = p.coeff 0 + p.coeff 1 * m := by
      rw [eval_eq_sum_range, hdeg]
      simp [Finset.sum_range_succ, Bridge.coeff_toPolynomial]
    have key : (m : ℚ) = -p.coeff 0 / p.coeff 1 ↔ p.coeff 0 + p.coeff 1 * m = 0 := by
      rw [eq_div_iff hc1]
      constructor <;> intro h <;> linarith
    simp only [h2, beq_self_eq_true, ↓reduceIte]
    rw [heval, ← key]
    exact mem_natCandidate _ m
  · have h2' : (p.size == 2) = false := by simpa using h2
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filter, List.mem_range, beq_iff_eq, ← Hex.DensePoly.eval_eq_evalImpl,
      ← Bridge.eval_toPolynomial]
    exact ⟨fun h => h.2, fun h => ⟨lt_doublingBound hp h _ 1 le_rfl, h⟩⟩

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

/-- The row polynomial over `ℚ` is `listPoly` of the row. -/
theorem toPolynomial_ofCoeffs_toArray (q : List ℚ) :
    Bridge.toPolynomial (Hex.DensePoly.ofCoeffs q.toArray) = listPoly q := by
  ext i
  rw [Bridge.coeff_toPolynomial, Hex.DensePoly.coeff_ofCoeffs, coeff_listPoly]
  simp
  rfl

/-- A natural number `x` is a root of `Σⱼ cⱼ zʲ` exactly when `(xʲ)ⱼ` satisfies the rows. -/
theorem rows_powers_iff [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (cs : List (K R nc)) (x : ℕ) :
    (∀ r ∈ RationalRelations.rows cs, rowValue r (powers (x : ℚ) cs.length) = 0) ↔
      evalList cs (x : K R nc) = 0 := by
  have h := LawfulRationalRelations.rows_iff cs (powers (x : ℤ) cs.length) (length_powers _ _)
  have e1 : (powers (x : ℤ) cs.length).map (fun a : ℤ => (a : ℚ)) =
      powers (x : ℚ) cs.length := by
    simpa using map_powers (Int.castRingHom ℚ) (x : ℤ) cs.length
  have e2 : (powers (x : ℤ) cs.length).map (fun a : ℤ => (a : K R nc)) =
      powers (x : K R nc) cs.length := by
    simpa using map_powers (Int.castRingHom (K R nc)) (x : ℤ) cs.length
  rw [e1] at h
  have e3 : (List.zipWith (fun (a : ℤ) (c : K R nc) => (a : K R nc) * c)
      (powers (x : ℤ) cs.length) cs).sum =
      (List.zipWith (· * ·) cs ((powers (x : ℤ) cs.length).map fun a : ℤ => (a : K R nc))).sum := by
    rw [List.zipWith_map_right, List.zipWith_comm]
    simp [mul_comm]
  rw [h, e3, e2, sum_zipWith_powers]

theorem rowValue_of_forall_zero {r : List ℚ} (h : ∀ a ∈ r, a = 0) (q : List ℚ) :
    rowValue r q = 0 := by
  induction r generalizing q with
  | nil => simp [rowValue]
  | cons a r ih =>
    cases q with
    | nil => simp [rowValue]
    | cons b q =>
      have := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) q
      simp only [rowValue, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this, h a List.mem_cons_self, zero_mul, add_zero]

/-- `natRoots` finds exactly the natural roots of a nonzero `Σⱼ cⱼ zʲ` over `C`. -/
theorem natRoots_mem [CharZero (K R nc)] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {cs : List (K R nc)} (hcs : listPoly cs ≠ 0) (m : ℕ) :
    m ∈ natRoots cs ↔ evalList cs (m : K R nc) = 0 := by
  unfold natRoots
  split
  · rename_i hnone
    exfalso
    refine hcs (eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : K R nc))
      Nat.cast_injective fun x => ?_
    simp only [Set.mem_ofPred_eq, IsRoot, eval_listPoly]
    refine (rows_powers_iff cs x).mp fun r hr => rowValue_of_forall_zero ?_ _
    simpa using List.find?_eq_none.mp hnone r hr
  · rename_i q hfind
    rw [List.mem_filter, beq_iff_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hq := List.mem_of_find?_eq_some hfind
    have hq1 := List.find?_some hfind
    have hq0 : listPoly q ≠ 0 := listPoly_ne_zero_of_any hq1
    have hqd : Hex.DensePoly.ofCoeffs q.toArray ≠ 0 := fun h0 => hq0 (by
      rw [← toPolynomial_ofCoeffs_toArray, h0]
      exact Bridge.toPolynomial_zero)
    rw [natRootsQ_mem hqd, toPolynomial_ofCoeffs_toArray, eval_listPoly,
      ← sum_zipWith_powers, LawfulRationalRelations.length_rows cs q hq]
    exact (rows_powers_iff cs m).mpr h q hq

end Roots

end SympyProofs.Calculus.RischExpLog
