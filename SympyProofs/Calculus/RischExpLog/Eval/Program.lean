module

public import SympyProofs.Calculus.RischExpLog.Step.Proof

/-! The newest variable at a point. For `x ∈ K R (k + 1)` and a natural number `t`, the value of
`x` at `t` in the newest variable lies in `K R k`, and there is none at a pole.

* `K.splitValue t x` is `N(t) / D(t)` for `(N, D) = split x`, when `D(t) ≠ 0`. Since `N` and `D`
  are coprime, this is the value whenever `x` has one.
* `Frac.valueNewest t a` reads it on a representative `P / Q`, with `P` and `Q` polynomials in
  the newest variable over `Poly k R`: `P(t) / Q(t)`, unreduced, when `Q(t) ≠ 0`, and no value
  when only `Q(t)` vanishes. Only when both vanish does it take `split`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {k : ℕ}

/-- `x` at `t` in the newest variable, from `split`: `N(t) / D(t)` when `D(t) ≠ 0`. -/
def K.splitValue (t : ℕ) (x : K R (k + 1)) : Option (K R k) :=
  let p := K.split x
  let d := p.2.evalImpl (t : K R k)
  if d == 0 then none else some (p.1.evalImpl (t : K R k) / d)

/-- `a` at `t` in the newest variable, on the representative: `P(t) / Q(t)` for its numerator `P`
and denominator `Q` in that variable when `Q(t) ≠ 0`, no value when only `Q(t)` vanishes, and
otherwise the value from `split`. A vanishing denominator stands for `0`. -/
def Frac.valueNewest (t : ℕ) (a : Frac (k + 1) R) : Option (K R k) :=
  if a.den == 0 then some 0 else
  let c : Poly k R := Poly.C (t : R)
  let q := (Poly.toUni a.den).evalImpl c
  let p := (Poly.toUni a.num).evalImpl c
  if q != 0 then some (K.mk ⟨p, q⟩) else if p != 0 then none else K.splitValue t (K.mk a)

end SympyProofs.Calculus.RischExpLog
