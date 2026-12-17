module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The derivation of a tower on representatives: `D p = Σᵢ ∂p/∂xᵢ · vᵢ` on a polynomial, where
`vᵢ` is the derivative of generator `i`, and the quotient rule on a fraction, with the repeated
part of the denominator cancelled first. It is one formula at every height. The derivatives `v`
are those of the first `ng` variables, the generators; the later variables are constants, with
derivative `0`, and so is `α`, wherever it stands. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {n ng : ℕ}

namespace K

/-- The derivative of variable `i`: `vᵢ` for the first `ng` variables, `0` for `α` and for the
constants after them. -/
def varDer (v : Fin ng → K n) (i : Fin n) : K n :=
  if isAlphaVar pα i then 0 else (List.ofFn v).getD i 0

/-- `Σᵢ ∂p/∂xᵢ · vᵢ` over the first `ng` variables: the derivation of polynomials that sends `xᵢ`
to `vᵢ`, and `α` and the later variables to `0`. -/
def polyDer (v : Fin ng → K n) (p : Poly n) : K n :=
  ∑ i : Fin n, if i.val < ng then ofPoly (MvPoly.derivative i p) * varDer v i else 0

/-- The quotient rule on one fraction `p / q`. Let `g` be the repeated part of `q` and
`q̄ = q / g`. Then `D q = g · w` with `w = Σᵢ (∂q/∂xᵢ / g) · vᵢ`, and
`D (p / q) = (D p · q̄ - p · w) / (q · q̄)`. Only special factors of `q` could still cancel: those
that divide their own derivative, such as `t = eᵘ`, and those of the denominators of the `vᵢ`.
Each is a factor of `q̄`, so a gcd of the numerator with `q̄` cancels them, and the numerator meets
no other gcd. If an exact division by `g` fails its check, the quotient rule is used as it
stands. -/
def fracDer (v : Fin ng → K n) (a : Frac n) : K n :=
  let p := a.num
  let q := a.den
  let g := Poly.repeatedPart ng q
  let qbar := Poly.exactDiv n q g
  let dq : Fin n → Poly n := fun i => Poly.exactDiv n (MvPoly.derivative i q) g
  if g != 0 && qbar * g == q &&
      (List.finRange n).all fun i => decide (ng ≤ i.val) || dq i * g == MvPoly.derivative i q then
    divPoly (polyDer v p * ofPoly qbar - ofPoly p *
      ∑ i : Fin n, (if i.val < ng then ofPoly (dq i) * varDer v i else 0)) (q * qbar) qbar
  else
    (polyDer v p * ofPoly q - ofPoly p * polyDer v q) / ofPoly q ^ 2

end K

end SympyProofs.Calculus.RischExpLog
