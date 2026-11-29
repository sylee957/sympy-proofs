module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! `res_θ(d, A − z B)` for polynomials `d`, `A` and `B` in `θ` over `F = K R n`, as a polynomial
in `z` over `F`.

* `constZ d` and `subZMul A B` are `d` and `A − z B` with coefficients in `F[z]`.
* `resScaled c e d A B` reads the resultant off `res_θ(c d, e A − z e B) = cᴺ eᴹ res_θ(d, A − z B)`,
  for nonzero `c` and `e`, with `M` and `N` the degrees in `θ` of `d` and of `A − z B`. When `c`
  and `e` are multiples of the denominators of the coefficients, the coefficients of the
  subresultant chain are polynomials with denominator `1`, and its arithmetic takes no gcd. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {n : ℕ}

/-- `a − z b` as a polynomial in `θ` with coefficients in `F[z]`. -/
def subZMul (a b : DensePoly (K R n)) : DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs ((List.range (max a.size b.size)).toArray.map fun j =>
    DensePoly.C (a.coeff j) - DensePoly.monomial 1 (b.coeff j))

/-- A polynomial in `θ` over `F` as one with coefficients in `F[z]` that are constant in `z`. -/
def constZ (d : DensePoly (K R n)) : DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs (d.toArray.map DensePoly.C)

/-- `res_θ(d, A − z B)` from `res_θ(c d, e A − z e B)`, which is `cᴺ eᴹ` times it for nonzero `c`
and `e`, with `M` and `N` the degrees in `θ` of `d` and of `A − z B`. -/
def resScaled (c e : K R n) (d A B : DensePoly (K R n)) : DensePoly (K R n) :=
  DensePoly.scale (c ^ (subZMul A B).natDegree * e ^ (constZ d).natDegree)⁻¹
    (DensePoly.resultant (constZ (DensePoly.scale c d))
      (subZMul (DensePoly.scale e A) (DensePoly.scale e B)))

end SympyProofs.Calculus.RischExpLog
