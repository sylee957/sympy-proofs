module

public import SympyProofs.Calculus.RischExpLog.Poly.Proof
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Polynomials in their last variable, in Mathlib's terms. `lastEquiv` views Mathlib's
polynomials in `n + 1` variables as polynomials in the last over those in the others, and
`toLast` is that view (`lastEquiv_toMvPolynomial`). So `toLast` adds and multiplies, and a
degree below `e` in the last variable leaves only the first `e` coefficients. -/

@[expose] public section

open HexPolyTheory (toPolynomial toPolynomial_C)

namespace SympyProofs.Calculus.RischExpLog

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

theorem lastEquiv_C (R : Type) [CommRing R] (c : R) :
    lastEquiv R (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) R) =
      Polynomial.C (MvPolynomial.C c) := by
  simp [lastEquiv]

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

theorem toLast_injective : Function.Injective (toLast (n := n)) := fun p q h => by
  rw [← ofLast_toLast p, ← ofLast_toLast q, h]

theorem toLast_add (p q : Poly (n + 1)) : toLast (p + q) = toLast p + toLast q :=
  HexMvPolyTheory.recursiveMap_injective (by
    rw [HexMvPolyTheory.recursiveMap_add, ← lastEquiv_toMvPolynomial,
      ← lastEquiv_toMvPolynomial, ← lastEquiv_toMvPolynomial,
      HexMvPolyTheory.toMvPolynomial_add, map_add])

theorem toLast_mul (p q : Poly (n + 1)) : toLast (p * q) = toLast p * toLast q :=
  HexMvPolyTheory.recursiveMap_injective (by
    rw [HexMvPolyTheory.recursiveMap_mul, ← lastEquiv_toMvPolynomial,
      ← lastEquiv_toMvPolynomial, ← lastEquiv_toMvPolynomial,
      HexMvPolyTheory.toMvPolynomial_mul, map_mul])

theorem toLast_zero : toLast (0 : Poly (n + 1)) = 0 :=
  HexMvPolyTheory.recursiveMap_injective (by
    rw [HexMvPolyTheory.recursiveMap_zero, ← lastEquiv_toMvPolynomial,
      HexMvPolyTheory.toMvPolynomial_zero, map_zero])

/-- `liftLast` is a constant in the last variable. -/
theorem lastEquiv_liftLast (p : Poly n) :
    lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial (liftLast p)) =
      Polynomial.C (HexMvPolyTheory.toMvPolynomial p) := by
  rw [lastEquiv_toMvPolynomial, liftLast, toLast_ofLast, Bridge.recursiveMap_eq, toPolynomial_C,
    Polynomial.map_C]
  simp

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

/-- A polynomial without the last variable is its coefficient at `0`, lifted. -/
theorem liftLast_dropLast {p : Poly (n + 1)} (h : degLast p = 0) : liftLast (dropLast p) = p := by
  apply toLast_injective
  rw [liftLast, toLast_ofLast, dropLast]
  have hs := size_toLast_le (e := 1) (by omega : degLast p < 1)
  apply DensePoly.ext_coeff
  intro j
  rw [DensePoly.coeff_C]
  split_ifs with hj
  · rw [hj]
  · exact (DensePoly.coeff_eq_zero_of_size_le _ (by omega)).symm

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
  have := congrArg HexMvPolyTheory.toMvPolynomial h
  simp [C] at this

end Poly

end SympyProofs.Calculus.RischExpLog
