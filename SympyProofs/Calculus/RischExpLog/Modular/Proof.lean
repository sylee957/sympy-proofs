module

public import SympyProofs.Calculus.RischExpLog.Modular.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import SympyProofs.Calculus.RischExpLog.Bridge.Resultant
public import HexModArith
public import HexModArithTheory.Ring

/-! Hex's `ZMod64 modPrime` is a field, since `modPrime` is prime by Hex's trial division, which
the kernel checks. A resultant is not `0` when its image under a ring map to `ZMod64 modPrime`
that keeps the degrees is not `0`, since the resultant of the images is the image of the
resultant. -/

@[expose] public section

open HexPolyTheory (natDegree_toPolynomial toPolynomial)

namespace SympyProofs.Calculus.RischExpLog

open Hex
open scoped HexModArithTheory.ZMod64

/-- `modPrime` is below `2³¹`, as `ZMod64` takes it. -/
instance : ZMod64.Bounds modPrime := ⟨by decide, by decide⟩

/-- `modPrime` is prime. -/
theorem modPrime_prime : Hex.Nat.Prime modPrime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- `ZMod64 modPrime` is a field. -/
instance : ZMod64.PrimeModulus modPrime := ZMod64.primeModulusOfPrime modPrime_prime

/-- Division in `ZMod64 modPrime` is exact. -/
instance : ExactDivLaws (ZMod64 modPrime) where
  mul_div_cancel_right a b hb := by
    change a * b * b⁻¹ = a
    rw [mul_assoc, show b * b⁻¹ = 1 from ZMod64.mul_inv_eq_one_of_ne_zero hb]
    exact Lean.Grind.Semiring.mul_one a

/-- A resultant is not `0` when its image under a ring map `φ` to `ZMod64 modPrime` is not, and
`φ` keeps the degrees. -/
theorem resultant_ne_zero_of_mod {S : Type} [CommRing S] [DecidableEq S]
    (φ : S →+* ZMod64 modPrime) {P Q : DensePoly S}
    (hP : (DensePoly.ofCoeffs (P.toArray.map φ)).size = P.size)
    (hQ : (DensePoly.ofCoeffs (Q.toArray.map φ)).size = Q.size)
    (h : DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map φ))
      (DensePoly.ofCoeffs (Q.toArray.map φ)) ≠ 0) :
    (toPolynomial P).resultant (toPolynomial Q) (toPolynomial P).natDegree
      (toPolynomial Q).natDegree ≠ 0 := by
  intro h0
  apply h
  have dP : (DensePoly.ofCoeffs (P.toArray.map φ)).natDegree =
      (toPolynomial P).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, hP, natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one]
  have dQ : (DensePoly.ofCoeffs (Q.toArray.map φ)).natDegree =
      (toPolynomial Q).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, hQ, natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one]
  rw [Hex.DensePoly.toPolynomial_resultant, dP, dQ, Bridge.toPolynomial_ofCoeffs_map,
    Bridge.toPolynomial_ofCoeffs_map, Polynomial.resultant_map_map, h0, map_zero]
  rfl

end SympyProofs.Calculus.RischExpLog
