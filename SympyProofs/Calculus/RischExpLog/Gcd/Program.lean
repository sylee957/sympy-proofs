module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The gcd of two polynomials over a field, by Euclid's algorithm with monic remainders: each
remainder is divided by its leading coefficient before it divides. The gcd is then monic unless
the second polynomial is `0`, and so are the squarefree parts, factors and denominators taken
with it. Hex's `DensePoly.gcd` returns the last remainder as it comes; over fractions its leading
coefficient is a large fraction, which every later product carries. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {F : Type} [Field F] [DecidableEq F]

/-- `p` divided by its leading coefficient, unless that is `0` or `1`. -/
def toMonic (p : DensePoly F) : DensePoly F :=
  let c := p.leadingCoeff
  if c == 0 || c == 1 then p else DensePoly.scale c⁻¹ p

/-- Euclid's algorithm from `r₀` and `r₁`, with each remainder made monic before it divides. -/
def gcdMonicAux : ℕ → DensePoly F → DensePoly F → DensePoly F
  | 0, r₀, _ => r₀
  | fuel + 1, r₀, r₁ =>
    if r₁.size == 0 then r₀ else
    let r := toMonic r₁
    gcdMonicAux fuel r (r₀ % r)

/-- The gcd of `p` and `q`, by Euclid's algorithm with monic remainders. -/
def gcdMonic (p q : DensePoly F) : DensePoly F := gcdMonicAux (q.size + 1) p q

end SympyProofs.Calculus.RischExpLog
