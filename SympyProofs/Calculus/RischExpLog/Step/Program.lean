module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! One step of a tower on representatives. A polynomial in `n + 1` variables is a polynomial in
the newest generator, variable `0`, over `K R n`. `canonical` makes a quotient of two such
polynomials coprime with a monic denominator, and `join` evaluates one at the newest generator.
-/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  {n : ℕ}

namespace K

/-- A polynomial in `n + 1` variables as a polynomial in variable `0` over `K R n`. -/
def polyView (p : Poly (n + 1) R) : DensePoly (K R n) :=
  DensePoly.ofCoeffs ((Poly.toUni p).toArray.map ofPoly)

/-- The coprime numerator and monic denominator of `P / Q`; `(0, 1)` when `Q = 0`. -/
def canonical (P Q : DensePoly (K R n)) : DensePoly (K R n) × DensePoly (K R n) :=
  if Q == 0 then (0, DensePoly.C 1) else
  let g := DensePoly.gcd P Q
  let P' := (DensePoly.divMod P g).1
  let Q' := (DensePoly.divMod Q g).1
  let c := Q'.leadingCoeff⁻¹
  (DensePoly.scale c P', DensePoly.scale c Q')

/-- A fraction in `n + 1` variables as the coprime numerator and monic denominator in the newest
generator over `K R n`. -/
def fracSplit (a : Frac (n + 1) R) : DensePoly (K R n) × DensePoly (K R n) :=
  canonical (polyView a.num) (polyView a.den)

/-- `P` evaluated at the newest generator. -/
def evalGen (P : DensePoly (K R n)) : K R (n + 1) :=
  ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i

/-- `N / D`, evaluated at the newest generator. -/
def join (N D : DensePoly (K R n)) : K R (n + 1) := evalGen N / evalGen D

end K

end SympyProofs.Calculus.RischExpLog
