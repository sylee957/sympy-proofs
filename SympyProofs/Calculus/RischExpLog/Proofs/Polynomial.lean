module

public import SympyProofs.Calculus.RischExpLog.Programs.Polynomial
public import HexModArith
public import HexModArithTheory.Ring
public import HexMvPolyTheory.Recursive
public import HexPolyTheory.Euclid
public import HexResultantTheory.Specialize
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Facts about Hex that its theory lacks, and the theory of `Programs/Polynomial` through
Mathlib's polynomials. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! Facts about Hex's correspondences `DensePoly ↔ Polynomial` and `MvPoly ↔ MvPolynomial` that
`HexPolyTheory` and `HexMvPolyTheory` lack. -/

section ExtraPart

namespace Bridge

open Hex HexPolyTheory

/-- Mapping the coefficients of a dense polynomial is `Polynomial.map`. -/
theorem toPolynomial_ofCoeffs_map {A B : Type} [CommRing A] [DecidableEq A] [CommRing B]
    [DecidableEq B] (f : A →+* B) (P : DensePoly A) :
    toPolynomial (DensePoly.ofCoeffs (P.toArray.map f)) = Polynomial.map f (toPolynomial P) := by
  ext i : 2
  rw [coeff_toPolynomial, Polynomial.coeff_map, coeff_toPolynomial, DensePoly.coeff_ofCoeffs]
  unfold DensePoly.coeff DensePoly.toArray Array.getD
  by_cases h : i < P.coeffs.size
  · simp [h]
  · simp only [h, Array.size_map, dite_false]
    exact (map_zero f).symm

/-- Mapping the coefficients by a function that keeps `0` maps each coefficient. -/
theorem coeff_toPolynomial_ofCoeffs_map {A B : Type} [Semiring A] [DecidableEq A] [Semiring B]
    [DecidableEq B] (f : A → B) (hf : f 0 = 0) (P : DensePoly A) (i : ℕ) :
    (toPolynomial (DensePoly.ofCoeffs (P.toArray.map f))).coeff i =
      f ((toPolynomial P).coeff i) := by
  rw [coeff_toPolynomial, coeff_toPolynomial, DensePoly.coeff_ofCoeffs]
  unfold DensePoly.coeff DensePoly.toArray Array.getD
  by_cases h : i < P.coeffs.size
  · simp [h]
  · simp only [h, Array.size_map, dite_false]
    exact hf.symm

/-- `toPolynomial` is injective, as the forward map of `HexPolyTheory.equiv`. -/
theorem toPolynomial_injective {F : Type} [Semiring F] [DecidableEq F] :
    Function.Injective (toPolynomial (R := F)) :=
  (HexPolyTheory.equiv (R := F)).injective

/-- Exact division of dense polynomials over a field is Mathlib's division. -/
theorem toPolynomial_div_of_dvd {F : Type} [Field F] [DecidableEq F] {p q : DensePoly F}
    (hq : q ≠ 0) (h : toPolynomial q ∣ toPolynomial p) :
    toPolynomial (DensePoly.divMod p q).1 = toPolynomial p / toPolynomial q := by
  have hq' : toPolynomial q ≠ 0 := fun h0 =>
    hq (toPolynomial_injective (by rw [h0, toPolynomial_zero]))
  have hr : (DensePoly.divMod p q).2 = 0 := by
    apply toPolynomial_injective
    change toPolynomial (p % q) = toPolynomial 0
    rw [toPolynomial_mod, toPolynomial_zero, EuclideanDomain.mod_eq_zero.mpr h]
  have hspec := congrArg toPolynomial (DensePoly.DivModLaws.divMod_spec p q)
  simp only [hr, toPolynomial_add, toPolynomial_mul, toPolynomial_zero, add_zero] at hspec
  exact EuclideanDomain.eq_div_of_mul_eq_left hq' hspec

/-- The comparison map of the recursive view maps the coefficients of `toPolynomial` by
`HexMvPolyTheory.equiv`, which is its definition. -/
theorem recursiveMap_eq {n : ℕ} {R : Type*} [CommSemiring R] [DecidableEq R]
    {cmp' : Mono n → Mono n → Ordering} [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']
    (q : DensePoly (MvPoly n R cmp')) :
    HexMvPolyTheory.recursiveMap q =
      Polynomial.map (HexMvPolyTheory.equiv (cmp := cmp')).toRingHom (toPolynomial q) := by
  ext e d
  obtain ⟨m, rfl⟩ := HexMvPolyTheory.monoEquiv.surjective d
  rw [HexMvPolyTheory.coeff_coeff_recursiveMap, Polynomial.coeff_map, coeff_toPolynomial]
  simp

end Bridge

end ExtraPart

/-! Specialization does not raise the outer degree: a fact that `HexResultantTheory` lacks. -/

section ResultantPart

namespace Bridge.DensePoly

open Hex Hex.DensePoly

universe u

variable {R : Type u}

/-- Specialization does not raise the outer degree. -/
theorem natDegree_specialize_le [CommRing R] [DecidableEq R]
    (f : DensePoly (DensePoly R)) (a : R) :
    (specialize f a).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [natDegree_eq_size_sub_one] at hn
  rw [coeff_specialize, coeff_eq_zero_of_size_le f (by omega)]
  exact eval_zero a

end Bridge.DensePoly

end ResultantPart

/-! Polynomials in Mathlib's terms: Hex's formal derivative is Mathlib's partial derivative, and
`lift` puts a polynomial into the constant coefficients in the new variable `0`. -/

section PolyLawsPart

open HexPolyTheory (toPolynomial_C)

open Hex
open scoped HexMvPolyTheory

namespace Poly

variable {n : ℕ}

theorem monoEquiv_succAt (i : Fin n) (m : Mono n) :
    HexMvPolyTheory.monoEquiv (Mono.succAt i m) =
      HexMvPolyTheory.monoEquiv m + Finsupp.single i 1 := by
  simp [Mono.succAt]

/-- Hex's formal derivative is Mathlib's partial derivative. -/
theorem toMvPolynomial_derivative (i : Fin n) (p : Poly n) :
    HexMvPolyTheory.toMvPolynomial (MvPoly.derivative i p) =
      MvPolynomial.pderiv i (HexMvPolyTheory.toMvPolynomial p) := by
  apply MvPolynomial.ext
  intro d
  rcases HexMvPolyTheory.monoEquiv.surjective d with ⟨m, rfl⟩
  rw [HexMvPolyTheory.coeff_toMvPolynomial, MvPoly.coeff_derivative,
    MvPolynomial.coeff_pderiv, ← monoEquiv_succAt, HexMvPolyTheory.coeff_toMvPolynomial]
  simp [Mono.degreeOf, mul_comm]

theorem derivative_add (i : Fin n) (p q : Poly n) :
    MvPoly.derivative i (p + q) = MvPoly.derivative i p + MvPoly.derivative i q :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative])

theorem derivative_mul (i : Fin n) (p q : Poly n) :
    MvPoly.derivative i (p * q) = MvPoly.derivative i p * q + p * MvPoly.derivative i q :=
  HexMvPolyTheory.toMvPolynomial_injective (by
    simp [toMvPolynomial_derivative, Derivation.leibniz, add_comm, mul_comm])

theorem derivative_zero (i : Fin n) : MvPoly.derivative i (0 : Poly n) = 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative])

theorem derivative_C (i : Fin n) (c : ℤ) : MvPoly.derivative i (C c : Poly n) = 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by simp [toMvPolynomial_derivative, C])

theorem derivative_X (i j : Fin n) :
    MvPoly.derivative i (X j : Poly n) = if j = i then C 1 else 0 :=
  HexMvPolyTheory.toMvPolynomial_injective (by
    rw [toMvPolynomial_derivative]
    simp only [X, HexMvPolyTheory.toMvPolynomial_X, MvPolynomial.pderiv_X, Pi.single_apply]
    split <;> simp [C])

/-- Mathlib's polynomials in `n` variables as the constant coefficients in a new variable `0`.
-/
noncomputable def mvLift {R : Type} [CommRing R] :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n + 1)) R :=
  (MvPolynomial.finSuccEquiv R n).symm.toRingHom.comp Polynomial.C

theorem finSuccEquiv_mvLift {R : Type} [CommRing R] (P : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (mvLift P) = Polynomial.C P :=
  (MvPolynomial.finSuccEquiv R n).apply_symm_apply _

theorem mvLift_injective {R : Type} [CommRing R] : Function.Injective (mvLift (R := R) (n := n)) :=
  (MvPolynomial.finSuccEquiv R n).symm.injective.comp Polynomial.C_injective

theorem mvLift_C {R : Type} [CommRing R] (c : R) :
    mvLift (MvPolynomial.C c : MvPolynomial (Fin n) R) = MvPolynomial.C c :=
  RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C n) c

theorem mvLift_X {R : Type} [CommRing R] (i : Fin n) :
    mvLift (MvPolynomial.X i : MvPolynomial (Fin n) R) = MvPolynomial.X i.succ := by
  change (MvPolynomial.finSuccEquiv R n).symm (Polynomial.C (MvPolynomial.X i)) = _
  rw [AlgEquiv.symm_apply_eq, MvPolynomial.finSuccEquiv_X_succ]

/-- A polynomial does not depend on a new variable `0`. -/
theorem pderiv_zero_mvLift {R : Type} [CommRing R] (P : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv 0 (mvLift P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [mvLift_C, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, mvLift_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i),
      smul_zero, smul_zero, add_zero]

/-- The derivatives in the other variables commute with a new variable `0`. -/
theorem pderiv_succ_mvLift {R : Type} [CommRing R] (i : Fin n) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv i.succ (mvLift P) = mvLift (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [mvLift_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hX : MvPolynomial.pderiv i.succ (mvLift (MvPolynomial.X j : MvPolynomial (Fin n) R)) =
        mvLift (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [mvLift_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
      by_cases h : j = i <;> simp [h]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

/-- `lift` is `mvLift` in Mathlib's polynomials. -/
theorem toMvPolynomial_lift (p : Poly n) :
    HexMvPolyTheory.toMvPolynomial (lift p) = mvLift (HexMvPolyTheory.toMvPolynomial p) := by
  apply (MvPolynomial.finSuccEquiv ℤ n).injective
  rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), lift, ofUni,
    MvPoly.toUnivariate_ofUnivariate]
  simp [mvLift, Bridge.recursiveMap_eq, toPolynomial_C]

/-- `isOne` is the test for `1`. -/
theorem isOne_iff {n : ℕ} {p : Poly n} : isOne p = true ↔ p = C 1 := by
  have hC : (C 1 : Poly n).termsInternal.toList = [(Mono.zero, 1)] := by
    have h := MvPoly.termsList_C (n := n) (R := ℤ) (cmp := lexArray) 1
    rwa [ite_eq_right one_ne_zero] at h
  unfold isOne MvPoly.termCount MvPoly.foldTerms
  rw [← Std.ExtTreeMap.length_toList, Std.ExtTreeMap.foldl_eq_foldl_toList]
  constructor
  · intro h
    obtain ⟨hs, hf⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨m, c⟩, hl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hs)
    rw [hl] at hf
    simp only [List.foldl_cons, List.foldl_nil, Bool.and_eq_true, beq_iff_eq,
      Vector.all_eq_true] at hf
    obtain ⟨rfl, hm⟩ := hf
    have hm0 : m = Mono.zero := Vector.ext fun i hi => by
      rw [hm i hi]
      simp [Mono.zero]
    refine MvPoly.termsList_inj ?_
    change _ = (C 1 : Poly n).termsInternal.toList
    rw [hC, ← hm0]
    exact hl
  · rintro rfl
    rw [hC]
    simp [Mono.zero]

end Poly

end PolyLawsPart

/-! Polynomials in their last variable, in Mathlib's terms. `lastEquiv` views Mathlib's
polynomials in `n + 1` variables as polynomials in the last over those in the others, and
`toLast` is that view (`lastEquiv_toMvPolynomial`). So `toLast` adds and multiplies, and a
degree below `e` in the last variable leaves only the first `e` coefficients. -/

section LastPart

open HexPolyTheory (toPolynomial toPolynomial_C)

open Hex
open scoped HexMvPolyTheory

variable {n : ℕ}

/-- Mathlib's polynomials in `n + 1` variables as polynomials in the last variable over those in
the others: the last variable is renamed `none`, and the others `some i`. -/
noncomputable def lastEquiv (R : Type) [CommRing R] :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finSuccEquiv' (Fin.last n))).trans
    (MvPolynomial.optionEquivLeft R (Fin n))

theorem lastEquiv_X_castSucc (R : Type) [CommRing R] (i : Fin n) :
    lastEquiv R (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have h : finSuccEquiv' (Fin.last n) i.castSucc = some i := by
    rw [← Fin.succAbove_last, finSuccEquiv'_succAbove]
  simp [lastEquiv, MvPolynomial.rename_X, h]

theorem lastEquiv_X_last (R : Type) [CommRing R] :
    lastEquiv R (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [lastEquiv, MvPolynomial.rename_X, finSuccEquiv'_at]

/-- The exponents of `insertVar (last n) j m`, renamed as by `lastEquiv`: `j` at `none`. -/
theorem mapDomain_insertVar_last (j : ℕ) (m : Mono n) :
    (HexMvPolyTheory.monoEquiv (MvPoly.insertVar (Fin.last n) j m)).mapDomain
        (finSuccEquiv' (Fin.last n)) = (HexMvPolyTheory.monoEquiv m).optionElim j := by
  ext o
  rw [Finsupp.mapDomain_equiv_apply, HexMvPolyTheory.monoEquiv_apply]
  cases o with
  | none =>
    rw [finSuccEquiv'_symm_none]
    simp [MvPoly.insertVar]
  | some k =>
    rw [finSuccEquiv'_symm_some, Fin.succAbove_last]
    have hk : (k : ℕ) ≠ n := k.isLt.ne
    simp [MvPoly.insertVar, hk]

/-- The coefficients of `lastEquiv`: the coefficient of `xᵐ` in the coefficient of `tʲ` is
the coefficient of `xᵐ tʲ`. -/
theorem coeff_coeff_lastEquiv (R : Type) [CommRing R] (P : MvPolynomial (Fin (n + 1)) R)
    (j : ℕ) (m : Mono n) :
    ((lastEquiv R P).coeff j).coeff (HexMvPolyTheory.monoEquiv m) =
      P.coeff (HexMvPolyTheory.monoEquiv (MvPoly.insertVar (Fin.last n) j m)) := by
  rw [lastEquiv, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_coeff_coeff,
    MvPolynomial.renameEquiv_apply, ← mapDomain_insertVar_last,
    MvPolynomial.coeff_rename_mapDomain _ (finSuccEquiv' (Fin.last n)).injective]

namespace Poly

/-- **`toLast` is `lastEquiv`** in Mathlib's polynomials. -/
theorem lastEquiv_toMvPolynomial (p : Poly (n + 1)) :
    lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial p) =
      HexMvPolyTheory.recursiveMap (toLast p) := by
  ext j d
  rcases HexMvPolyTheory.monoEquiv.surjective d with ⟨m, rfl⟩
  rw [coeff_coeff_lastEquiv, HexMvPolyTheory.coeff_toMvPolynomial,
    HexMvPolyTheory.coeff_coeff_recursiveMap, toLast, MvPoly.toUnivariate_coeff]

theorem toLast_ofLast (q : DensePoly (Poly n)) : toLast (ofLast q) = q :=
  MvPoly.toUnivariate_ofUnivariate _ q

theorem ofLast_toLast (p : Poly (n + 1)) : ofLast (toLast p) = p :=
  MvPoly.ofUnivariate_toUnivariate _ p

theorem toMvPolynomial_cast {a b : ℕ} (h : a = b) (p : Poly a) :
    HexMvPolyTheory.toMvPolynomial (Poly.cast h p) =
      MvPolynomial.rename (Fin.cast h) (HexMvPolyTheory.toMvPolynomial p) := by
  subst h
  simp [Poly.cast]

theorem toLast_injective : Function.Injective (toLast (n := n)) := fun p q h => by
  rw [← ofLast_toLast p, ← ofLast_toLast q, h]

/-- A degree below `e` in the last variable leaves at most `e` coefficients in it. -/
theorem size_toLast_le {p : Poly (n + 1)} {e : ℕ} (h : degLast p < e) :
    (toLast p).size ≤ e := by
  have hz : ∀ j, e ≤ j → (toLast p).coeff j = 0 := fun j hj => by
    apply MvPoly.ext
    intro m
    rw [toLast, MvPoly.toUnivariate_coeff, MvPoly.coeff_zero]
    by_contra hne
    have hmem : MvPoly.insertVar (Fin.last n) j m ∈ p.monomials :=
      (MvPoly.mem_monomials_iff _ _).mpr hne
    have hle := MvPoly.degreeOf_monomial_le (Fin.last n) p hmem
    rw [MvPoly.degreeOf_insertVar] at hle
    exact absurd (lt_of_le_of_lt hle h) (by unfold degLast at *; omega)
  by_contra hlt
  have hpos : 0 < (toLast p).size := by omega
  exact DensePoly.coeff_last_ne_zero_of_pos_size _ hpos (hz _ (by omega))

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

end Poly

end LastPart

/-! Hex's `ZMod64 q` is a field for `q = modPrime` and the seven primes below it, each prime by
Hex's trial division, which the kernel checks. The coprimality test `coprimeAt` sends `α` to a root
of its minimal polynomial modulo one of them, from `rootMod`, which checks it. A resultant is not
`0` when its image under a ring map to `ZMod64 q` that keeps the degrees is not `0`, since the
resultant of the images is the image of the resultant. -/

section ModularPart

open HexPolyTheory (natDegree_toPolynomial toPolynomial)

open Hex
open scoped HexModArithTheory.ZMod64

/-- `modPrime` is below `2³¹`, as `ZMod64` takes it. -/
instance : ZMod64.Bounds modPrime := ⟨by decide, by decide⟩

/-- `modPrime` is prime. -/
theorem modPrime_prime : Hex.Nat.Prime modPrime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- `ZMod64 modPrime` is a field. -/
instance : ZMod64.PrimeModulus modPrime := ZMod64.primeModulusOfPrime modPrime_prime

/-- `2147483629` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483629 := ⟨by decide, by decide⟩
/-- `2147483629` is prime. -/
instance : ZMod64.PrimeModulus 2147483629 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483587` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483587 := ⟨by decide, by decide⟩
/-- `2147483587` is prime. -/
instance : ZMod64.PrimeModulus 2147483587 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483579` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483579 := ⟨by decide, by decide⟩
/-- `2147483579` is prime. -/
instance : ZMod64.PrimeModulus 2147483579 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483563` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483563 := ⟨by decide, by decide⟩
/-- `2147483563` is prime. -/
instance : ZMod64.PrimeModulus 2147483563 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483549` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483549 := ⟨by decide, by decide⟩
/-- `2147483549` is prime. -/
instance : ZMod64.PrimeModulus 2147483549 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483543` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483543 := ⟨by decide, by decide⟩
/-- `2147483543` is prime. -/
instance : ZMod64.PrimeModulus 2147483543 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))
/-- `2147483497` is below `2³¹`. -/
instance : ZMod64.Bounds 2147483497 := ⟨by decide, by decide⟩
/-- `2147483497` is prime. -/
instance : ZMod64.PrimeModulus 2147483497 :=
  ZMod64.primeModulusOfPrime (Hex.Nat.isPrimeTrial_isPrime (by decide))

variable {q : ℕ} [ZMod64.Bounds q]

/-- Division in `ZMod64 q` is exact for a prime `q`. -/
instance [ZMod64.PrimeModulus q] : ExactDivLaws (ZMod64 q) where
  mul_div_cancel_right a b hb := by
    change a * b * b⁻¹ = a
    rw [mul_assoc, show b * b⁻¹ = 1 from ZMod64.mul_inv_eq_one_of_ne_zero hb]
    exact Lean.Grind.Semiring.mul_one a

/-- `rootMod` gives a root of `f` modulo `q`. -/
theorem rootMod_spec {f : DensePoly ℤ} {r : ℤ} (h : rootMod q f = some r) :
    Polynomial.eval₂ (Int.castRingHom (ZMod64 q)) (r : ZMod64 q) (toPolynomial f) = 0 := by
  unfold rootMod at h
  dsimp only at h
  split at h
  · split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq] at he
      rw [← Polynomial.eval_map, ← Bridge.toPolynomial_ofCoeffs_map,
        HexPolyTheory.eval_toPolynomial]
      exact he
    · simp at h
  · simp at h

/-- A resultant over `T` is not `0` when its image under a ring map `φ` to `ZMod64 q`, for a prime
`q`, is not, and `φ` keeps the degrees: for polynomials over `S` read in `T` by `ψ`. -/
theorem resultant_ne_zero_of_map [ZMod64.PrimeModulus q] {S T : Type} [CommRing S]
    [DecidableEq S] [CommRing T] (ψ : S →+* T) (φ : T →+* ZMod64 q) {P Q : DensePoly S}
    (hP : (DensePoly.ofCoeffs (P.toArray.map (φ.comp ψ))).size = P.size)
    (hQ : (DensePoly.ofCoeffs (Q.toArray.map (φ.comp ψ))).size = Q.size)
    (h : DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map (φ.comp ψ)))
      (DensePoly.ofCoeffs (Q.toArray.map (φ.comp ψ))) ≠ 0) :
    ((toPolynomial P).map ψ).resultant ((toPolynomial Q).map ψ)
      ((toPolynomial P).map ψ).natDegree ((toPolynomial Q).map ψ).natDegree ≠ 0 := by
  intro h0
  apply h
  have deg : ∀ {R : DensePoly S},
      (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).size = R.size →
        (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
          ((toPolynomial R).map ψ).natDegree := by
    intro R hR
    have e : (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
        (toPolynomial R).natDegree := by
      rw [DensePoly.natDegree_eq_size_sub_one, hR, natDegree_toPolynomial,
        DensePoly.natDegree_eq_size_sub_one]
    have e' : (DensePoly.ofCoeffs (R.toArray.map (φ.comp ψ))).natDegree =
        (((toPolynomial R).map ψ).map φ).natDegree := by
      rw [← natDegree_toPolynomial, Bridge.toPolynomial_ofCoeffs_map, Polynomial.map_map]
    refine le_antisymm ?_ ?_
    · rw [e']
      exact Polynomial.natDegree_map_le
    · rw [e]
      exact Polynomial.natDegree_map_le
  rw [Hex.DensePoly.toPolynomial_resultant, deg hP, deg hQ, Bridge.toPolynomial_ofCoeffs_map,
    Bridge.toPolynomial_ofCoeffs_map, ← Polynomial.map_map, ← Polynomial.map_map,
    Polynomial.resultant_map_map, h0, map_zero]
  rfl

end ModularPart

end SympyProofs.Calculus.RischExpLog
