module

public import HexPoly
public import HexPolyTheory.PolynomialEquivalence
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision

/-! The algebraic constant `α` of the constants: a root of a monic polynomial `p ∈ ℤ[t]` that is
irreducible, or no algebraic constant, `p = 0` (`Alpha.none`). `Alpha p` is part of the type of
the field `K n` of a tower. With an algebraic constant, `α` is the last variable of `K n` for
`n ≥ 1` (`isAlphaVar`), and `K 0 = ℚ`. A tower with `α` has it among its constants, which needs
at least one constant variable (`AlphaFits`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- `p` is monic and irreducible in `ℤ[t]`: the minimal polynomial of an algebraic integer. -/
class AlphaRoot (p : DensePoly ℤ) : Prop where
  /-- `p` is monic. -/
  monic : (HexPolyTheory.toPolynomial p).Monic
  /-- `p` is irreducible. -/
  irreducible : Irreducible (HexPolyTheory.toPolynomial p)

/-- **The algebraic constant** `α` of the constants: `p = 0` when there is none, and otherwise a
root of `p`, which is monic and irreducible. `p` is an `outParam`, so the field `K n` of a tower
finds it from the instance. -/
class Alpha (p : outParam (DensePoly ℤ)) : Prop where
  /-- No algebraic constant, or `p` is the minimal polynomial of one. -/
  spec : p = 0 ∨ AlphaRoot p

/-- The degree `e` of `p`, the number of coordinates of an element of `ℤ[α]`; `0` without an
algebraic constant. -/
def alphaDeg (pα : DensePoly ℤ) : ℕ := pα.size - 1

/-- No algebraic constant: `p = 0`. -/
theorem Alpha.none : Alpha (0 : DensePoly ℤ) := ⟨Or.inl rfl⟩

/-- Without an algebraic constant, `e = 0`. -/
theorem alphaDeg_none : alphaDeg (0 : DensePoly ℤ) = 0 := by
  decide

/-- Whether variable `i` of `K n` is `α`: the last, when there is an algebraic constant. -/
def isAlphaVar (pα : DensePoly ℤ) {n : ℕ} (i : Fin n) : Bool :=
  decide (0 < alphaDeg pα) && i.val + 1 == n

/-- Without an algebraic constant no variable is `α`. -/
theorem isAlphaVar_none {n : ℕ} (i : Fin n) : isAlphaVar 0 i = false := by
  simp [isAlphaVar, alphaDeg_none]

/-- `K n` has room for `α`: no algebraic constant, or at least one variable. A tower with `α`
over the constants `K nc` needs it at `nc`, so that `α` is a constant variable. -/
class AlphaFits (pα : DensePoly ℤ) (n : ℕ) : Prop where
  /-- No algebraic constant, or a variable for it. -/
  fits : alphaDeg pα = 0 ∨ 0 < n

instance AlphaFits.succ {pα : DensePoly ℤ} {n : ℕ} : AlphaFits pα (n + 1) :=
  ⟨Or.inr (Nat.succ_pos n)⟩

instance AlphaFits.add {pα : DensePoly ℤ} {nc n : ℕ} [h : AlphaFits pα nc] :
    AlphaFits pα (nc + n) :=
  ⟨h.fits.imp_right fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right nc n)⟩

/-- `AlphaFits.add` at `Nat.add nc n`, the height that unifying `nc + (n + 1)` with `?m + 1`
gives. -/
instance AlphaFits.natAdd {pα : DensePoly ℤ} {nc n : ℕ} [AlphaFits pα nc] :
    AlphaFits pα (Nat.add nc n) :=
  AlphaFits.add

/-- Without an algebraic constant, every height has room. -/
instance AlphaFits.none {n : ℕ} : AlphaFits (0 : DensePoly ℤ) n := ⟨Or.inl alphaDeg_none⟩

/-- Room for `α` in `K 0` means there is no algebraic constant, so there is room at every height. -/
theorem AlphaFits.of_zero {pα : DensePoly ℤ} [h : AlphaFits pα 0] (n : ℕ) : AlphaFits pα n :=
  ⟨Or.inl (h.fits.resolve_right (Nat.lt_irrefl 0))⟩

/-- Room for `α` at a height means room at every height above it. -/
theorem AlphaFits.of_le {pα : DensePoly ℤ} {b n : ℕ} [h : AlphaFits pα b] (hb : b ≤ n) :
    AlphaFits pα n :=
  ⟨h.fits.imp_right fun h => Nat.lt_of_lt_of_le h hb⟩

/-- A variable of `K (nc + n)` after the first `n` is `α` exactly when its place among the last `nc`
is. -/
theorem isAlphaVar_inr {pα : DensePoly ℤ} {nc n : ℕ} (i : Fin (nc + n)) (h : ¬ i.val < n) :
    isAlphaVar pα i = isAlphaVar pα (⟨i - n, by have := i.isLt; omega⟩ : Fin nc) := by
  have e : (i.val + 1 == nc + n) = (i.val - n + 1 == nc) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  simp only [isAlphaVar, e]

/-- One of the first `n` variables of `K (nc + n)`, a generator, is not `α`. -/
theorem isAlphaVar_of_lt {pα : DensePoly ℤ} {nc n : ℕ} [h : AlphaFits pα nc] (i : Fin (nc + n))
    (hi : i.val < n) : isAlphaVar pα i = false := by
  rcases h.fits with h | h
  · simp [isAlphaVar, h]
  · have hj : i.val + 1 ≠ nc + n := by omega
    simp [isAlphaVar, hj]

/-- `isAlphaVar_of_lt` at a generator of `K n`, read in `K (nc + n)`. -/
theorem isAlphaVar_castLE {pα : DensePoly ℤ} {nc n : ℕ} [AlphaFits pα nc] (j : Fin n) :
    isAlphaVar pα (Fin.castLE (Nat.le_add_left n nc) j) = false :=
  isAlphaVar_of_lt _ j.isLt

end SympyProofs.Calculus.RischExpLog
