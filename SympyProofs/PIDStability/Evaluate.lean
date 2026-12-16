import HexRealRoots.Var
import Mathlib.Data.Rat.Defs

/-!
# Values of integer polynomials on integers

For a polynomial `p` of degree `n`, the numbers `d ^ n * p(a / d)` and `p(a / d)` have the same
sign, and Horner's rule gives the first one with no fractions to reduce.
-/

namespace PIDStability
open Hex

/-- `d ^ n * p(a / d)` for a polynomial `p` of degree `n`. The second component of the state is a
power of `d`; it is not needed at integers. -/
def scaledEval (p : ZPoly) (a : ℤ) (d : ℕ) : ℤ :=
  if d = 1 then p.eval a
  else (p.toArray.foldr (fun c s => (s.1 * a + c * s.2, s.2 * d)) ((0 : ℤ), (1 : ℤ))).1

/-- The sign of `p(x)`. -/
def signAt (p : ZPoly) (x : ℚ) : ℤ := (scaledEval p x.num x.den).sign

/-- The number of sign changes in the values of a list of polynomials at `x`. -/
def variationsAt (chain : Array ZPoly) (x : Dyadic) : ℕ :=
  let q := x.toRat
  signVar (chain.toList.map fun p => signAt p q)

/-- `d ^ (n - 1) * p(y / d)` as a polynomial in `y`, where `n` is the degree and `d` the absolute
value of the leading coefficient of `p`. Its coefficients are integers and the leading one is `±1`,
so `y` is an integer when `y / d` is a rational root of `p`. -/
def monicScale (p : ZPoly) : ZPoly :=
  let d : ℤ := p.leadingCoeff.natAbs
  let n := p.natDegree
  DensePoly.ofCoeffs (Array.ofFn fun i : Fin p.size =>
    if i = n then p.leadingCoeff.sign else p.coeff i * d ^ (n - 1 - i))

end PIDStability
