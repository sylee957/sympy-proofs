module

public import HexPoly
public import Mathlib.Data.Rat.Defs

/-! A number field `ℚ[t]/(p)` on representatives: polynomials over `ℚ` in Hex's `DensePoly`,
standing for their classes modulo `p`.

* **Arithmetic.** Sums and differences are those of the representatives; products are reduced
  modulo `p`.
* **The inverse.** For the remainder `r` of a representative, Hex's extended gcd gives
  `s r + t p = g`. When `g` is a nonzero constant, `s / g` is an inverse modulo `p`, and
  otherwise the answer is `0`. For an irreducible `p` the gcd is constant exactly when the class
  is nonzero.
* **Equality.** Two representatives stand for the same element when their remainders modulo `p`
  agree. The remainder's coefficients are the coordinates in `1, t, …, t^{d−1}`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

namespace NumField

/-- The product of two representatives, reduced modulo `p`. -/
def mulRep (p r s : DensePoly ℚ) : DensePoly ℚ := (r * s) % p

/-- An inverse of `r` modulo `p`, from the extended gcd `s (r mod p) + t p = g`: `s / g` when
`g` is a nonzero constant, and `0` otherwise. -/
def invRep (p r : DensePoly ℚ) : DensePoly ℚ :=
  let e := DensePoly.xgcd (r % p) p
  if e.gcd.size == 1 then (e.left * DensePoly.C (e.gcd.coeff 0)⁻¹) % p else 0

/-- `r ^ k` modulo `p`. -/
def powRep (p r : DensePoly ℚ) : ℕ → DensePoly ℚ
  | 0 => 1
  | k + 1 => mulRep p (powRep p r k) r

/-- Two representatives stand for the same element when their remainders modulo `p` agree. -/
def sameValue (p r s : DensePoly ℚ) : Bool := r % p == s % p

/-- `t² + 1`, whose field is the Gaussian rationals `ℚ(i)`. -/
def gaussian : DensePoly ℚ := DensePoly.ofCoeffs #[1, 0, 1]

end NumField

end SympyProofs.Calculus.RischExpLog
