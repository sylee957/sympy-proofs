module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The derivation of a tower on representatives: `D p = Σᵢ ∂p/∂xᵢ · vᵢ` on a polynomial, where
`vᵢ` is the derivative of generator `i`, and the quotient rule on a fraction, with the repeated
part of the denominator cancelled first. It is one formula at every height. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  {n : ℕ}

namespace K

/-- `Σᵢ ∂p/∂xᵢ · vᵢ`: the derivation of polynomials that sends `xᵢ` to `vᵢ`. -/
def polyDer (v : Fin n → K R n) (p : Poly n R) : K R n :=
  ∑ i, ofPoly (MvPoly.derivative i p) * v i

/-- The quotient rule on one fraction `p / q`. Let `g` be the repeated part of `q` and
`q̄ = q / g`. Then `D q = g · w` with `w = Σᵢ (∂q/∂xᵢ / g) · vᵢ`, and
`D (p / q) = (D p · q̄ - p · w) / (q · q̄)`. Only special factors of `q` could still cancel: those
that divide their own derivative, such as `t = eᵘ`, and those of the denominators of the `vᵢ`.
Each is a factor of `q̄`, so a gcd of the numerator with `q̄` cancels them, and the numerator meets
no other gcd. If an exact division by `g` fails its check, the quotient rule is used as it
stands. -/
def fracDer (v : Fin n → K R n) (a : Frac n R) : K R n :=
  let p := a.num
  let q := a.den
  let g := Poly.repeatedPart q
  let qbar := Poly.exactDiv n q g
  let dq : Fin n → Poly n R := fun i => Poly.exactDiv n (MvPoly.derivative i q) g
  if g != 0 && qbar * g == q &&
      (List.finRange n).all fun i => dq i * g == MvPoly.derivative i q then
    divPoly (polyDer v p * ofPoly qbar - ofPoly p * ∑ i, ofPoly (dq i) * v i) (q * qbar) qbar
  else
    (polyDer v p * ofPoly q - ofPoly p * polyDer v q) / ofPoly q ^ 2

end K

end SympyProofs.Calculus.RischExpLog
