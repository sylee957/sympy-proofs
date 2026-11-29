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
  [PolyGcd R] {n : ℕ}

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

/-- The point at which `coprimeAt` evaluates the variables of `K R n`. -/
def point (i : Fin n) : R := ((11 + 2 * i.val : ℕ) : R)

/-- A polynomial at `point`, as a constant. -/
def atPoint (c : Poly n R) : K R 0 := ofPoly (Poly.C (MvPoly.eval point c))

/-- A check that `p` and `q`, as polynomials in variable `0` over `K R n`, are coprime, with `q`
not `0`: one of them is a nonzero constant, or at `point` neither leading coefficient vanishes and
the resultant is not zero. That resultant is the value at `point` of the resultant over `K R n`,
which is then not zero either. -/
def coprimeAt (p q : Poly (n + 1) R) : Bool :=
  let P := Poly.toUni p
  let Q := Poly.toUni q
  Q.size == 1 || (P.size == 1 && Q.size != 0) ||
    MvPoly.eval point P.leadingCoeff != 0 && MvPoly.eval point Q.leadingCoeff != 0 &&
      DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map atPoint))
        (DensePoly.ofCoeffs (Q.toArray.map atPoint)) != 0

/-- A fraction in `n + 1` variables as the coprime numerator and monic denominator in the newest
generator over `K R n`. When `coprimeAt` shows the two parts coprime, only the leading
coefficient of the denominator is divided out; otherwise `canonical` takes their gcd. -/
def fracSplit (a : Frac (n + 1) R) : DensePoly (K R n) × DensePoly (K R n) :=
  let P := polyView a.num
  let Q := polyView a.den
  if coprimeAt a.num a.den then
    let c := Q.leadingCoeff⁻¹
    (DensePoly.scale c P, DensePoly.scale c Q)
  else canonical P Q

/-- `P` evaluated at the newest generator. -/
@[elab_without_expected_type]
def evalGen (P : DensePoly (K R n)) : K R (n + 1) :=
  ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i

/-- `N / D`, evaluated at the newest generator. -/
@[elab_without_expected_type]
def join (N D : DensePoly (K R n)) : K R (n + 1) := evalGen N / evalGen D

end K

end SympyProofs.Calculus.RischExpLog
