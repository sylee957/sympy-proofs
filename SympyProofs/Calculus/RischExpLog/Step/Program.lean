module

public import SympyProofs.Calculus.RischExpLog.Field.Proof
public import SympyProofs.Calculus.RischExpLog.Modular.Proof

/-! One step of a tower on representatives. A polynomial in the `n + 1` variables of `K (n + 1)`
is a polynomial in the newest generator, variable `0`, over `K n`. `canonical` makes a quotient
of two such polynomials coprime with a monic denominator, and `join` evaluates one at the newest
generator. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {n : ℕ}

namespace K

/-- A polynomial in the variables of `K (n + 1)` as a polynomial in variable `0` over `K n`. -/
def polyView (p : Poly (n + 1)) : DensePoly (K n) :=
  DensePoly.ofCoeffs ((Poly.toUni p).toArray.map ofPoly)

/-- The coprime numerator and monic denominator of `P / Q`; `(0, 1)` when `Q = 0`. -/
def canonical (P Q : DensePoly (K n)) : DensePoly (K n) × DensePoly (K n) :=
  if Q == 0 then (0, DensePoly.C 1) else
  let g := DensePoly.gcd P Q
  let P' := (DensePoly.divMod P g).1
  let Q' := (DensePoly.divMod Q g).1
  let c := Q'.leadingCoeff⁻¹
  (DensePoly.scale c P', DensePoly.scale c Q')

/-- The point at which `coprimeAt` evaluates the variables of `K n`. -/
def point (i : Fin n) : ℤ := ((11 + 2 * i.val : ℕ) : ℤ)

/-- A polynomial at `point`, as a constant. -/
def atPoint (c : Poly n) : K 0 := ofPoly (Poly.C (MvPoly.eval point c))

/-- A polynomial at `point`, modulo `modPrime`. -/
def modAt (c : Poly n) : ZMod64 modPrime := ((MvPoly.eval point c : ℤ) : ZMod64 modPrime)

/-- Whether the resultant of `P` and `Q` at `point` is not `0` modulo `modPrime`, with both
degrees kept, which shows that the resultant at `point` is not `0`. -/
def modCoprime (P Q : DensePoly (Poly n)) : Bool :=
  let A := DensePoly.ofCoeffs (P.toArray.map modAt)
  let B := DensePoly.ofCoeffs (Q.toArray.map modAt)
  A.size == P.size && B.size == Q.size && DensePoly.resultant A B != 0

/-- `point`, with `α` at `r`. -/
def pointAlpha (r : ℤ) (i : Fin n) : ℤ := if isAlphaVar pα i then r else point i

/-- A polynomial at `pointAlpha r`, modulo `q`. -/
def modAtAlpha (q : ℕ) [ZMod64.Bounds q] (r : ℤ) (c : Poly n) : ZMod64 q :=
  ((MvPoly.eval (pointAlpha (pα := pα) r) c : ℤ) : ZMod64 q)

/-- Whether the resultant of `P` and `Q`, with `Q` not `0`, is not `0` at `point` with `α` at a
root `r` of `p` modulo the prime `q` (`rootMod`), modulo `q` and with both degrees kept. A ring
map from the polynomials modulo `p(α)` to `ZMod64 q` sends `α` to `r`, so the resultant over
`K n` is not `0` either. `false` when `p` has no root modulo `q`. -/
def alphaCoprimeAt (q : ℕ) [ZMod64.Bounds q] (P Q : DensePoly (Poly n)) : Bool :=
  match rootMod q pα with
  | some r =>
    let A := DensePoly.ofCoeffs (P.toArray.map (modAtAlpha (pα := pα) q r))
    let B := DensePoly.ofCoeffs (Q.toArray.map (modAtAlpha (pα := pα) q r))
    Q.size != 0 && A.size == P.size && B.size == Q.size && DensePoly.resultant A B != 0
  | none => false

/-- A check that `p` and `q`, as polynomials in variable `0` over `K n`, are coprime, with `q`
not `0`. Without an algebraic constant: one of them is a nonzero constant, or at `point` neither
leading coefficient vanishes and the resultant is not zero, modulo `modPrime` first and exactly
when that is `0`. That resultant is the value at `point` of the resultant over `K n`, which is
then not zero either. With one, a polynomial that is not `0` can stand for `0`, and the test is
`alphaCoprimeAt` at `modPrime` and the seven primes below it, in turn. -/
def coprimeAt (p q : Poly (n + 1)) : Bool :=
  let P := Poly.toUni p
  let Q := Poly.toUni q
  if alphaDeg pα = 0 then
    Q.size == 1 || (P.size == 1 && Q.size != 0) ||
      MvPoly.eval point P.leadingCoeff != 0 && MvPoly.eval point Q.leadingCoeff != 0 &&
        (modCoprime P Q || DensePoly.resultant (DensePoly.ofCoeffs (P.toArray.map atPoint))
          (DensePoly.ofCoeffs (Q.toArray.map atPoint)) != 0)
  else
    alphaCoprimeAt (pα := pα) modPrime P Q || alphaCoprimeAt (pα := pα) 2147483629 P Q ||
      alphaCoprimeAt (pα := pα) 2147483587 P Q || alphaCoprimeAt (pα := pα) 2147483579 P Q ||
      alphaCoprimeAt (pα := pα) 2147483563 P Q || alphaCoprimeAt (pα := pα) 2147483549 P Q ||
      alphaCoprimeAt (pα := pα) 2147483543 P Q || alphaCoprimeAt (pα := pα) 2147483497 P Q

/-- A fraction in `n + 1` variables as the coprime numerator and monic denominator in the newest
generator over `K n`. When `coprimeAt` shows the two parts coprime, only the leading
coefficient of the denominator is divided out; otherwise `canonical` takes their gcd. -/
def fracSplit (a : Frac (n + 1)) : DensePoly (K n) × DensePoly (K n) :=
  let P := polyView a.num
  let Q := polyView a.den
  if coprimeAt a.num a.den then
    let c := Q.leadingCoeff⁻¹
    (DensePoly.scale c P, DensePoly.scale c Q)
  else canonical P Q

/-- `P` evaluated at the newest generator. Its body is visible only to the proofs of `Step/`;
other components use its characterization in `Step/EvalGen.lean`. -/
@[elab_without_expected_type, no_expose]
def evalGen (P : DensePoly (K n)) : K (n + 1) :=
  ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i

/-- `N / D`, evaluated at the newest generator. -/
@[elab_without_expected_type]
def join (N D : DensePoly (K n)) : K (n + 1) := evalGen N / evalGen D

end K

end SympyProofs.Calculus.RischExpLog
