module

public import SympyProofs.Calculus.RischExpLog.Field.Alpha
public import HexBerlekampZassenhausTheory.FactorSoundness

/-! The algebraic constant of the constants: `pα` checked monic and irreducible by `alphaCheck`,
through Hex's Berlekamp–Zassenhaus factorization, which is proved correct, and the instance
`Alpha pα` from the check (`Alpha.ofCheck`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

/-- Whether `p` is monic and irreducible, by Hex's factorization of `p`. -/
def alphaCheck (p : Hex.DensePoly ℤ) : Bool :=
  p.leadingCoeff == 1 && Hex.ZPoly.isIrreducible p

/-- A polynomial that passes `alphaCheck` is the minimal polynomial of an algebraic integer. -/
theorem alphaRoot_of_check {p : Hex.DensePoly ℤ} (h : alphaCheck p = true) : AlphaRoot p := by
  simp only [alphaCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, HexPolyTheory.leadingCoeff_toPolynomial, h.1]
  · exact (Hex.ZPoly.Irreducible_iff_polynomialIrreducible p).mp
      ((Hex.ZPoly.isIrreducible_iff p).mp h.2)

/-- The algebraic constant of a polynomial that passes `alphaCheck`. -/
theorem Alpha.ofCheck {p : Hex.DensePoly ℤ} (h : alphaCheck p = true) : Alpha p :=
  ⟨Or.inr (alphaRoot_of_check h)⟩

end SympyProofs.Calculus.RischExpLogFrontend
