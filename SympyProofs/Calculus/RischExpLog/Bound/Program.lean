module

public import SympyProofs.Calculus.RischExpLog.PolyRde.Program
public import SympyProofs.Calculus.RischExpLog.Constants.Program

/-! A bound on the degree of every polynomial solution `q ∈ F[θ]` of `a q′ + b q = Σⱼ cⱼ Gⱼ`, with
`A = deg a`, `B = deg b`, `c = maxⱼ deg Gⱼ` and `α = −lc b / lc a`. It comes from the coefficients
of degree `A + deg q` and `A + deg q − 1`, which vanish above `c`.

* `B > A`: `c − B`.
* Primitive `θ`, `B < A − 1` or `b = 0`: `c + 1 − A`. For `B = A − 1` also the natural number `m`
  with `α = z′ + m θ′`, and for `B = A` the one with `β = z′ + m θ′`, where
  `β = (a_{A−1} lc b / lc a − b_{A−1}) / lc a`; both come from limited integration below.
* `θ = exp u`, `B < A` or `b = 0`: `c − A`. For `B = A` also `−λ` for the integer `λ` that makes
  `α + λ u′` a logarithmic derivative, from `logRelations` below.

A natural number that is a constant of `K R n` is read in `C` by `constValue` and `natValue`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- The natural number equal to a constant of `K R n`, if there is one. -/
def natOfConst [RationalRelations (K R nc)] (c : K R n) : Option ℕ :=
  (constValue (nc := nc) c).bind (natValue (nc := nc))

/-- The natural number `m` with `γ = z′ + m w`, from limited integration below, or `0`. -/
def limitedDegree [RationalRelations (K R nc)] (B : Below R nc n) (γ w : K R n) : ℕ :=
  match B.limitedIntegrate γ w with
  | some (_, c) => (natOfConst (nc := nc) c).getD 0
  | none => 0

/-- `−λ` for the integer `λ` that makes `α + λ w` a logarithmic derivative, from `logRelations`
below, or `0`. -/
def logDegree (B : Below R nc n) (α w : K R n) : ℕ :=
  match B.logRelations ⟨α, [w], [], [[]]⟩ with
  | some [l] => (-l).toNat
  | _ => 0

/-- The coefficient below the top, `0` for a constant. -/
def prevCoeff (p : DensePoly (K R n)) : K R n :=
  if p.size ≤ 1 then 0 else p.coeff (p.size - 2)

/-- A bound on `deg q` for the polynomial solutions `q` of `a q′ + b q = Σⱼ cⱼ Gⱼ`. -/
def degreeBound [RationalRelations (K R nc)] (B : Below R nc n) (m : Monomial (K R n))
    (a b : DensePoly (K R n)) (Gs : List (DensePoly (K R n))) : ℕ :=
  let dA := a.size - 1
  let c := maxSize Gs - 1
  if b.size == 0 then
    match m with
    | .prim _ => c + 1 - dA
    | .hexp _ => c - dA
  else
    let dB := b.size - 1
    let α := -(b.leadingCoeff / a.leadingCoeff)
    match m with
    | .prim w =>
      if dA < dB then c - dB
      else if dB + 1 < dA then c + 1 - dA
      else if dB + 1 = dA then max (c + 1 - dA) (limitedDegree B α w)
      else
        max (c + 1 - dA) (limitedDegree B
          ((prevCoeff a * b.leadingCoeff / a.leadingCoeff - prevCoeff b) / a.leadingCoeff) w)
    | .hexp w =>
      if dA < dB then c - dB
      else if dB < dA then c - dA
      else max (c - dA) (logDegree B α w)

end SympyProofs.Calculus.RischExpLog
