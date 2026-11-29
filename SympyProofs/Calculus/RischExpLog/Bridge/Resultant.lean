/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

Vendored into sympy-proofs from leanprover/hex v0.10.0, HexResultantTheory/Basic.lean,
Sylvester.lean and Specialize.lean, and adapted to Mathlib v4.36.0. Changes: the imports,
references to the bridge, the parts kept, proof repairs, and `resultant_scale_C`, which is new.
-/

module

public import SympyProofs.Calculus.RischExpLog.Bridge.Polynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.Fin.Rev
public import HexResultant

public section

/-!
The executable resultant of two dense bivariate polynomials, specialized in the coefficient
variable, is the formal-degree Mathlib resultant of the specialized inputs.

* `specialize f a` evaluates each coefficient of `f`, a polynomial over `R[z]`, at `z = a`.
* The executable subresultant minors are Mathlib's Sylvester determinants.
* `eval_resultant`: evaluating `resultant f g` at `a` gives the resultant of the
  specializations, at the formal degrees of `f` and `g`.
* `resultant_scale_C`: scaling `f` by `C c` and `g` by `C e` scales `resultant f g` by
  `c ^ deg g · e ^ deg f`, by Mathlib's `resultant_C_mul_left` and `resultant_C_mul_right`.
-/

open scoped BigOperators
open SympyProofs.Calculus.RischExpLog

namespace Hex.DensePoly

universe u

variable {R : Type u}

/-- Horner evaluation agrees with evaluation after conversion to Mathlib's polynomials. -/
theorem eval_toPolynomial [CommSemiring R] [DecidableEq R] (p : DensePoly R) (x : R) :
    eval p x = (Bridge.toPolynomial p).eval x :=
  (Bridge.eval_toPolynomial p x).symm

/-- Specialize the coefficient variable of a dense bivariate polynomial while
retaining its outer polynomial variable. -/
@[expose]
noncomputable def specialize [CommRing R] [DecidableEq R]
    (f : DensePoly (DensePoly R)) (a : R) : Polynomial R :=
  Finset.sum (Finset.range f.size) fun i =>
    Polynomial.monomial i (eval (f.coeff i) a)

/-- Specialization evaluates each stored coefficient, with the dense zero
extension supplying the coefficients outside the stored range. -/
@[simp]
theorem coeff_specialize [CommRing R] [DecidableEq R]
    (f : DensePoly (DensePoly R)) (a : R) (n : Nat) :
    (specialize f a).coeff n = eval (f.coeff n) a := by
  unfold specialize
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < f.size
  · rw [Finset.sum_eq_single n]
    · exact Polynomial.coeff_monomial_same _ _
    · intro i _ hi
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hi)
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero]
    · rw [coeff_eq_zero_of_size_le f (Nat.le_of_not_gt hn)]
      have heval : eval (Zero.zero : DensePoly R) a = (Zero.zero : R) := rfl
      rw [heval]
      exact (Lean.Grind.Semiring.ofNat_eq_natCast (α := R) 0).trans
        Lean.Grind.Semiring.natCast_zero
    · intro i hi
      have hin : i < f.size := Finset.mem_range.mp hi
      have hne : i ≠ n := by omega
      exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)

/-- The zero dense polynomial specializes to the zero Mathlib polynomial. -/
@[simp]
theorem specialize_zero [CommRing R] [DecidableEq R] (a : R) :
    specialize (0 : DensePoly (DensePoly R)) a = 0 := by
  unfold specialize
  rw [size_zero]
  simp


end Hex.DensePoly

namespace Hex

universe u

variable {R : Type u}

namespace SubresultantMinor

/-- The parity sign used by the proof-only Laplace recursion is the usual
power of `-1`. -/
theorem sign_eq_pow [CommRing R] (j : Nat) :
    Hex.SubresultantMinor.sign (R := R) j = (-1 : R) ^ j := by
  induction j with
  | zero => simp [Hex.SubresultantMinor.sign]
  | succ j ih =>
      rw [Hex.SubresultantMinor.sign_succ, ih, pow_succ]
      ring

/-- The dependency-free Laplace determinant used by `hex-resultant` agrees
with Mathlib's determinant on the same finite square matrix. -/
theorem det_eq_matrixDet [CommRing R] {n : Nat}
    (M : Hex.SubresultantMinor.Square R n) :
    Hex.SubresultantMinor.det M = _root_.Matrix.det (_root_.Matrix.of M) := by
  induction n with
  | zero => simp [Hex.SubresultantMinor.det]
  | succ n ih =>
      let term := fun j : Fin (n + 1) =>
        Hex.SubresultantMinor.sign (R := R) j.val * M 0 j *
          Hex.SubresultantMinor.det (Hex.SubresultantMinor.deleteFirst M j)
      have hfold (xs : List (Fin (n + 1))) (acc : R) :
          xs.foldl (fun a j => a + term j) acc = acc + (xs.map term).sum := by
        induction xs generalizing acc with
        | nil => simp
        | cons j js hjs =>
            simp only [List.foldl_cons, List.map_cons, List.sum_cons, hjs]
            ring
      have hfold0 :
          (List.finRange (n + 1)).foldl (fun a j => a + term j) 0 =
            ∑ j, term j := by
        rw [hfold]
        calc
          0 + (List.map term (List.finRange (n + 1))).sum =
              (List.map term (List.finRange (n + 1))).sum := by ring
          _ = ∑ j, term j := by
            rw [← List.sum_toFinset term (List.nodup_finRange _),
              List.toFinset_finRange]
      rw [Hex.SubresultantMinor.det]
      change (List.finRange (n + 1)).foldl (fun a j => a + term j) 0 = _
      rw [hfold0]
      rw [_root_.Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, _root_.Matrix.of_apply]
      rw [sign_eq_pow, ih]
      congr 3

end SubresultantMinor

namespace DensePoly
namespace Subresultant

/-- A value-indexed presentation of Mathlib's Sylvester matrix. -/
private def sylvesterByVal [CommRing R] (f g : Polynomial R) (df dg : Nat) :
    _root_.Matrix (Fin (df + dg)) (Fin (df + dg)) R :=
  _root_.Matrix.of fun i j =>
    if _ : j.val < df then
      if j.val ≤ i.val ∧ i.val ≤ j.val + dg then
        g.coeff (i.val - j.val)
      else 0
    else
      let jj := j.val - df
      if jj ≤ i.val ∧ i.val ≤ jj + df then
        f.coeff (i.val - jj)
      else 0

/-- Mathlib's `Fin.addCases`-defined Sylvester matrix agrees with its
value-indexed presentation, which rewrites cleanly against the numeric
indexing of `coeffMatrixAt`. -/
private theorem sylvester_eq_byVal [CommRing R] (f g : Polynomial R)
    (df dg : Nat) :
    Polynomial.sylvester f g df dg = sylvesterByVal f g df dg := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
      have hle : Fin.castAdd dg j ≤ i ↔ j.val ≤ i.val := by
        change (Fin.castAdd dg j).val ≤ i.val ↔ j.val ≤ i.val
        rw [Fin.val_castAdd]
      simp [Polynomial.sylvester, sylvesterByVal, Set.mem_Icc]
      simp only [hle]
  | right j =>
      simp [Polynomial.sylvester, sylvesterByVal, Set.mem_Icc]
      split <;> simp_all <;> omega

/-- Integer coefficient lookup is the bounded coefficient selected by one
reversed Sylvester block. -/
private theorem coeffInt_eq_ite [CommRing R] [DecidableEq R]
    (p : DensePoly R) (d i j : Nat) (hp : p.size ≤ d + 1) :
    coeffInt p ((d : Int) - (i : Int) + (j : Int)) =
      if j ≤ i ∧ i ≤ d + j then p.coeff (d + j - i) else 0 := by
  unfold coeffInt
  by_cases hnonneg : 0 ≤ (d : Int) - (i : Int) + (j : Int)
  · rw [ite_eq_right (by omega)]
    have hnat : ((d : Int) - (i : Int) + (j : Int)).toNat = d + j - i := by
      omega
    rw [hnat]
    by_cases hji : j ≤ i
    · have hidj : i ≤ d + j := by omega
      rw [ite_eq_left ⟨hji, hidj⟩]
    · rw [ite_eq_right (by omega)]
      exact coeff_eq_zero_of_size_le p (by omega)
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- At index zero, the generalized coefficient matrix is Mathlib's
Sylvester matrix with both axes reversed. -/
private theorem coeffMatrixAt_zero_eq_sylvester [CommRing R] [DecidableEq R]
    (df dg : Nat) (f g : DensePoly R) (hf : f.size ≤ df + 1)
    (hg : g.size ≤ dg + 1) :
    _root_.Matrix.of (coeffMatrixAt df dg 0 0 f g) =
      (Polynomial.sylvester (Bridge.toPolynomial f)
        (Bridge.toPolynomial g) df dg).submatrix
          Fin.revPerm Fin.revPerm := by
  rw [sylvester_eq_byVal]
  ext i j
  simp only [_root_.Matrix.of_apply, _root_.Matrix.submatrix_apply, Fin.revPerm_apply]
  unfold coeffMatrixAt sylvesterByVal
  simp only [Nat.sub_zero, _root_.Matrix.of_apply, Bridge.coeff_toPolynomial,
    Int.ofNat_eq_natCast, Int.natCast_zero]
  by_cases hj : j.val < dg
  · rw [ite_eq_left hj]
    have hiBound : i.val < df + dg := by simp
    have hrow :
        (if i.val = df + dg - 1 then
            coeffInt f ((0 : Int) - (dg - 1 : Nat) + j.val)
          else coeffInt f ((df : Int) - i.val + j.val)) =
          coeffInt f ((df : Int) - i.val + j.val) := by
      by_cases hi : i.val = df + dg - 1
      · rw [ite_eq_left hi]
        congr 1
        omega
      · rw [ite_eq_right hi]
    rw [hrow, coeffInt_eq_ite f df i.val j.val hf]
    have hjrev : ¬(Fin.rev j).val < df := by
      simp [Fin.rev]
      omega
    rw [dite_eq_right hjrev]
    by_cases hji : j.val ≤ i.val ∧ i.val ≤ df + j.val
    · rw [ite_eq_left hji]
      have hraw :
          (Fin.rev j).val - df ≤ (Fin.rev i).val ∧
            (Fin.rev i).val ≤ (Fin.rev j).val - df + df := by
        simp [Fin.rev]
        omega
      rw [ite_eq_left hraw]
      congr 1
      simp [Fin.rev]
      omega
    · rw [ite_eq_right hji]
      rw [ite_eq_right]
      simp [Fin.rev] at hji ⊢
      omega
  · rw [ite_eq_right hj]
    have hiBound : i.val < df + dg := by simp
    have hrow :
        (if i.val = df + dg - 1 then
            coeffInt g
              ((0 : Int) - (df - 1 : Nat) + ((j.val - dg : Nat) : Int))
          else coeffInt g
            ((dg : Int) - i.val + ((j.val - dg : Nat) : Int))) =
          coeffInt g
            ((dg : Int) - i.val + ((j.val - dg : Nat) : Int)) := by
      by_cases hi : i.val = df + dg - 1
      · rw [ite_eq_left hi]
        congr 1
        omega
      · rw [ite_eq_right hi]
    rw [hrow, coeffInt_eq_ite g dg i.val (j.val - dg) hg]
    have hjrev : (Fin.rev j).val < df := by
      simp [Fin.rev]
      omega
    rw [dite_eq_left hjrev]
    by_cases hji : j.val - dg ≤ i.val ∧ i.val ≤ dg + (j.val - dg)
    · rw [ite_eq_left hji]
      have hraw :
          (Fin.rev j).val ≤ (Fin.rev i).val ∧
            (Fin.rev i).val ≤ (Fin.rev j).val + dg := by
        simp [Fin.rev]
        omega
      rw [ite_eq_left hraw]
      congr 1
      simp [Fin.rev]
      omega
    · rw [ite_eq_right hji]
      rw [ite_eq_right]
      simp [Fin.rev] at hji ⊢
      omega

/-- The zeroth generalized coefficient minor at explicit degree bounds is
Mathlib's Sylvester determinant at those same bounds. -/
theorem coeffMinorAt_zero_eq_resultant [CommRing R] [DecidableEq R]
    (df dg : Nat) (f g : DensePoly R)
    (hf : f.size ≤ df + 1) (hg : g.size ≤ dg + 1) :
    coeffMinorAt df dg 0 0 f g =
      Polynomial.resultant (Bridge.toPolynomial f)
        (Bridge.toPolynomial g)
        (m := df) (n := dg) := by
  unfold coeffMinorAt Polynomial.resultant
  rw [Hex.SubresultantMinor.det_eq_matrixDet]
  rw [coeffMatrixAt_zero_eq_sylvester _ _ f g hf hg]
  exact _root_.Matrix.det_submatrix_equiv_self Fin.revPerm _

/-- The zeroth generalized coefficient minor is Mathlib's Sylvester
determinant at the same formal degrees. -/
theorem coeffMinor_zero_eq_resultant [CommRing R] [DecidableEq R]
    (f g : DensePoly R) :
    coeffMinor 0 0 f g =
      Polynomial.resultant (Bridge.toPolynomial f)
        (Bridge.toPolynomial g)
        (m := formalDegree f) (n := formalDegree g) := by
  have hf : f.size ≤ formalDegree f + 1 := by
    unfold formalDegree
    omega
  have hg : g.size ≤ formalDegree g + 1 := by
    unfold formalDegree
    omega
  unfold coeffMinor
  exact coeffMinorAt_zero_eq_resultant _ _ f g hf hg

end Subresultant

/-- The executable and Mathlib resultants agree under dense-polynomial
correspondence, with the executable default formal degrees made explicit. -/
theorem toPolynomial_resultant [CommRing R] [DecidableEq R]
    [Div R] [Hex.ExactDivLaws R] (f g : DensePoly R) :
    resultant f g =
      Polynomial.resultant (Bridge.toPolynomial f)
        (Bridge.toPolynomial g)
        (m := f.natDegree) (n := g.natDegree) := by
  by_cases hf : f = 0
  · subst f
    have hz : (0 : DensePoly R).isZero = true :=
      (isZero_eq_true_iff (0 : DensePoly R)).2 rfl
    have hzdeg : (0 : DensePoly R).natDegree = 0 := by simp
    by_cases hgsmall : g.size ≤ 1
    · have hgdeg : g.natDegree = 0 := by
        by_cases hg : g = 0
        · subst g
          simp
        · have hgpos : 0 < g.size := by
            by_contra h
            apply hg
            exact (size_eq_zero_iff g).mp (by omega)
          rw [natDegree_eq_size_sub_one]
          omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_left hgsmall, Bridge.toPolynomial_zero, hzdeg, hgdeg]
      simp [Polynomial.resultant]
    · have hgdeg : 0 < g.natDegree := by
        have hgpos : 0 < g.size := by omega
        rw [natDegree_eq_size_sub_one]
        omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_right hgsmall, Bridge.toPolynomial_zero, hzdeg,
        Polynomial.resultant_zero_left]
      simp [hgdeg.ne']
  · by_cases hg : g = 0
    · subst g
      have hz : (0 : DensePoly R).isZero = true :=
        (isZero_eq_true_iff (0 : DensePoly R)).2 rfl
      have hzdeg : (0 : DensePoly R).natDegree = 0 := by simp
      have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      by_cases hfsmall : f.size ≤ 1
      · have hfdeg : f.natDegree = 0 := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hfsmall, Bridge.toPolynomial_zero, hzdeg, hfdeg]
        simp [Polynomial.resultant]
      · have hfdeg : 0 < f.natDegree := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right hfsmall, Bridge.toPolynomial_zero, hzdeg,
          Polynomial.resultant_zero_right]
        simp [hfdeg.ne']
    · have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hgpos : 0 < g.size := by
        by_contra h
        apply hg
        exact (size_eq_zero_iff g).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      have hgz : g.isZero = false := (isZero_eq_false_iff g).2 hgpos
      have hdf : f.natDegree = Subresultant.formalDegree f := by
        rw [natDegree_eq_size_sub_one]
        rfl
      have hdg : g.natDegree = Subresultant.formalDegree g := by
        rw [natDegree_eq_size_sub_one]
        rfl
      unfold resultant
      simp only [hfz, hgz, Bool.false_eq_true, ↓reduceIte]
      by_cases hfg : f.size < g.size
      · rw [ite_eq_left hfg]
        rw [resultantOrdered_eq_coeffMinor g f hg hf (by omega)]
        rw [Subresultant.coeffMinor_zero_eq_resultant]
        rw [hdf, hdg]
        rw [negOnePow_eq_sign,
          Hex.SubresultantMinor.sign_eq_pow]
        exact (Polynomial.resultant_comm
          (Bridge.toPolynomial f) (Bridge.toPolynomial g)
          (Subresultant.formalDegree f) (Subresultant.formalDegree g)).symm
      · rw [ite_eq_right hfg]
        rw [resultantOrdered_eq_coeffMinor f g hf hg (by omega)]
        rw [Subresultant.coeffMinor_zero_eq_resultant, hdf, hdg]


end DensePoly
end Hex


namespace Hex.DensePoly

universe u

variable {R : Type u}

section DenseCommRing

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- The Mathlib ring structure induced by the executable dense-polynomial
operations. It remains proof-local: the public API deliberately does not
install a global `CommRing (DensePoly R)` instance. -/
@[implicit_reducible]
private noncomputable def denseCommRing [CommRing R] [DecidableEq R] :
    CommRing (DensePoly R) :=
  let s := (inferInstance : Lean.Grind.CommRing (DensePoly R))
  { s with
    zero_add := Lean.Grind.AddCommMonoid.zero_add
    right_distrib := Lean.Grind.Semiring.right_distrib
    mul_zero := Lean.Grind.Semiring.mul_zero
    one_mul := Lean.Grind.Semiring.one_mul
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    natCast := Nat.cast
    natCast_zero := Lean.Grind.Semiring.natCast_zero
    natCast_succ n := Lean.Grind.Semiring.natCast_succ n
    intCast := Int.cast
    intCast_ofNat := Lean.Grind.Ring.intCast_natCast
    intCast_negSucc n := by
      rw [Int.negSucc_eq, Lean.Grind.Ring.intCast_neg,
        Lean.Grind.Ring.intCast_natCast_add_one,
        Lean.Grind.Semiring.natCast_succ] }

end DenseCommRing

/-- Evaluation carries an explicit-degree coefficient minor to the resultant
of the specialized inputs. This is the direct coefficient-map transfer; it
does not instantiate the executable resultant correspondence over
`DensePoly R`. -/
private theorem eval_coeffMinorAt_zero [CommRing R] [DecidableEq R]
    (df dg : Nat) (f g : DensePoly (DensePoly R)) (a : R)
    (hf : f.size ≤ df + 1) (hg : g.size ≤ dg + 1) :
    eval (Subresultant.coeffMinorAt df dg 0 0 f g) a =
      Polynomial.resultant (specialize f a) (specialize g a)
        (m := df) (n := dg) := by
  let _ : CommRing (DensePoly R) := denseCommRing
  let ε : DensePoly R →+* R :=
    (Polynomial.evalRingHom a).comp
      (Bridge.equiv (R := R)).toRingHom
  have hε (p : DensePoly R) : ε p = eval p a := by
    change (Bridge.toPolynomial p).eval a = eval p a
    exact (eval_toPolynomial p a).symm
  have hfMap :
      (Bridge.toPolynomial f).map ε = specialize f a := by
    ext i
    rw [Polynomial.coeff_map, Bridge.coeff_toPolynomial,
      coeff_specialize, hε]
  have hgMap :
      (Bridge.toPolynomial g).map ε = specialize g a := by
    ext i
    rw [Polynomial.coeff_map, Bridge.coeff_toPolynomial,
      coeff_specialize, hε]
  rw [← hε]
  have hminor :=
    Subresultant.coeffMinorAt_zero_eq_resultant df dg f g hf hg
  calc
    ε (Subresultant.coeffMinorAt df dg 0 0 f g) =
        ε (Polynomial.resultant (Bridge.toPolynomial f)
          (Bridge.toPolynomial g) df dg) := congrArg ε hminor
    _ = Polynomial.resultant (specialize f a) (specialize g a) df dg := by
      rw [← Polynomial.resultant_map_map, hfMap, hgMap]

/-- Specializing the coefficient variable after elimination agrees with the
formal-degree Mathlib resultant of the specialized inputs. -/
theorem eval_resultant [CommRing R] [DecidableEq R]
    [Div R] [Hex.ExactDivLaws R]
    (f g : DensePoly (DensePoly R)) (a : R) :
    eval (resultant f g) a =
      Polynomial.resultant (specialize f a) (specialize g a)
        (m := f.natDegree) (n := g.natDegree) := by
  by_cases hf : f = 0
  · subst f
    have hz : (0 : DensePoly (DensePoly R)).isZero = true :=
      (isZero_eq_true_iff (0 : DensePoly (DensePoly R))).2 rfl
    have hzdeg : (0 : DensePoly (DensePoly R)).natDegree = 0 := by
      simp
    by_cases hgsmall : g.size ≤ 1
    · have hgdeg : g.natDegree = 0 := by
        by_cases hg : g = 0
        · subst g
          simp
        · have hgpos : 0 < g.size := by
            by_contra h
            apply hg
            exact (size_eq_zero_iff g).mp (by omega)
          rw [natDegree_eq_size_sub_one]
          omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_left hgsmall, specialize_zero, hzdeg, hgdeg,
        eval_toPolynomial, Bridge.toPolynomial_one]
      simp [Polynomial.resultant]
    · have hgdeg : 0 < g.natDegree := by
        have hgpos : 0 < g.size := by omega
        rw [natDegree_eq_size_sub_one]
        omega
      unfold resultant
      rw [hz]
      simp only [↓reduceIte]
      rw [ite_eq_right hgsmall, specialize_zero, hzdeg,
        eval_toPolynomial, Bridge.toPolynomial_zero,
        Polynomial.eval_zero, Polynomial.resultant_zero_left]
      simp [hgdeg.ne']
  · by_cases hg : g = 0
    · subst g
      have hz : (0 : DensePoly (DensePoly R)).isZero = true :=
        (isZero_eq_true_iff (0 : DensePoly (DensePoly R))).2 rfl
      have hzdeg : (0 : DensePoly (DensePoly R)).natDegree = 0 := by
        simp
      have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      by_cases hfsmall : f.size ≤ 1
      · have hfdeg : f.natDegree = 0 := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hfsmall, specialize_zero, hzdeg, hfdeg,
          eval_toPolynomial, Bridge.toPolynomial_one]
        simp [Polynomial.resultant]
      · have hfdeg : 0 < f.natDegree := by
          rw [natDegree_eq_size_sub_one]
          omega
        unfold resultant
        rw [hfz, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right hfsmall, specialize_zero, hzdeg,
          eval_toPolynomial, Bridge.toPolynomial_zero,
          Polynomial.eval_zero, Polynomial.resultant_zero_right]
        simp [hfdeg.ne']
    · have hfpos : 0 < f.size := by
        by_contra h
        apply hf
        exact (size_eq_zero_iff f).mp (by omega)
      have hgpos : 0 < g.size := by
        by_contra h
        apply hg
        exact (size_eq_zero_iff g).mp (by omega)
      have hfz : f.isZero = false := (isZero_eq_false_iff f).2 hfpos
      have hgz : g.isZero = false := (isZero_eq_false_iff g).2 hgpos
      have hdf : f.natDegree = Subresultant.formalDegree f := by
        rw [natDegree_eq_size_sub_one]
        rfl
      have hdg : g.natDegree = Subresultant.formalDegree g := by
        rw [natDegree_eq_size_sub_one]
        rfl
      have hfBound : f.size ≤ Subresultant.formalDegree f + 1 := by
        unfold Subresultant.formalDegree
        omega
      have hgBound : g.size ≤ Subresultant.formalDegree g + 1 := by
        unfold Subresultant.formalDegree
        omega
      rw [hdf, hdg]
      unfold resultant
      simp only [hfz, hgz, Bool.false_eq_true, ↓reduceIte]
      by_cases hfg : f.size < g.size
      · rw [ite_eq_left hfg]
        rw [resultantOrdered_eq_coeffMinor g f hg hf (by omega),
          negOnePow_eq_sign]
        have hswap := Subresultant.coeffMinor_swap 0 0 f g
        simp only [Nat.sub_zero, Subresultant.formalDegree] at hswap
        rw [← hswap]
        unfold Subresultant.coeffMinor
        exact eval_coeffMinorAt_zero _ _ f g a hfBound hgBound
      · rw [ite_eq_right hfg]
        rw [resultantOrdered_eq_coeffMinor f g hf hg (by omega)]
        unfold Subresultant.coeffMinor
        exact eval_coeffMinorAt_zero _ _ f g a hfBound hgBound

/-- Specialization cannot increase the outer degree. -/
theorem natDegree_specialize_le [CommRing R] [DecidableEq R]
    (f : DensePoly (DensePoly R)) (a : R) :
    (specialize f a).natDegree ≤ f.natDegree := by
  by_cases hfsize : f.size = 0
  · have hf : f = 0 := (size_eq_zero_iff f).mp hfsize
    subst f
    simp
  · have hfpos : 0 < f.size := Nat.pos_of_ne_zero hfsize
    rw [natDegree_eq_size_sub_one]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_specialize]
    have hsize : f.size ≤ n := by omega
    rw [coeff_eq_zero_of_size_le f hsize]
    have heval : eval (Zero.zero : DensePoly R) a = (Zero.zero : R) := rfl
    rw [heval]
    exact ((Lean.Grind.Semiring.ofNat_eq_natCast (α := R) 0).trans
      Lean.Grind.Semiring.natCast_zero).symm

/-- Scaling the first input by a constant `C c` and the second by `C e` scales the resultant by
`c ^ deg g · e ^ deg f`, when the scalings keep the outer degrees. -/
theorem resultant_scale_C [CommRing R] [DecidableEq R] [Div R] [Hex.ExactDivLaws R]
    (f g : DensePoly (DensePoly R)) (c e : R)
    (hf : (scale (C c) f).natDegree = f.natDegree)
    (hg : (scale (C e) g).natDegree = g.natDegree) :
    resultant (scale (C c) f) (scale (C e) g) =
      scale (c ^ g.natDegree * e ^ f.natDegree) (resultant f g) := by
  let _ : CommRing (DensePoly R) := denseCommRing
  rw [toPolynomial_resultant (R := DensePoly R) (scale (C c) f) (scale (C e) g),
    toPolynomial_resultant (R := DensePoly R) f g, hf, hg, Bridge.toPolynomial_scale,
    Bridge.toPolynomial_scale, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_C_mul_right]
  apply (Bridge.equiv (R := R)).injective
  rw [← mul_assoc, map_mul, map_mul, map_pow, map_pow]
  simp only [Bridge.equiv_apply]
  rw [Bridge.toPolynomial_scale, Bridge.toPolynomial_C, Bridge.toPolynomial_C, ← Polynomial.C_pow,
    ← Polynomial.C_pow, ← Polynomial.C_mul]

end Hex.DensePoly
