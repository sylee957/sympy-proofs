module

public import SympyProofs.Calculus.RischExpLog.LogPart.Program
public import SympyProofs.Calculus.RischExpLog.LogRelations.Program

/-! Elementary integrals and their check. An answer over `K n` is
`v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)`, with each `Rⱼ` a monic polynomial in `z` with constant
coefficients and `Sⱼ` a polynomial in `z`. `Elementary.deriv` computes its derivative without the
roots, as in the logarithmic part, so that every answer is checked by differentiating. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {nc n : ℕ}

/-- An elementary integral `rational + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` over `K n`. -/
structure Elementary (n : ℕ) where
  /-- The rational part `v`. -/
  rational : K n
  /-- The pairs `(Rⱼ, Sⱼ)` of polynomials in `z`. -/
  logs : List (DensePoly (K n) × DensePoly (K n))

/-- The answer to an integration problem. -/
inductive Result (n : ℕ)
  /-- An elementary integral, checked by differentiating. -/
  | elementary (e : Elementary n)
  /-- No elementary integral. -/
  | nonelementary

/-- The level below, as a step uses it. Its answers are candidates, checked by the step. -/
structure Below (nc n : ℕ) where
  /-- Limited integration: `(b, c)` with `a = D b + c w` and `c` a constant. -/
  limitedIntegrate : K n → K n → Option (K n × K n)
  /-- The Risch equation: `y` with `D y + f y = g`. -/
  risch : K n → K n → Option (K n)
  /-- Integration. -/
  integrate : K n → Result n
  /-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ`. -/
  solve : K n → List (K n) → Solution nc n
  /-- The structure theorem: the integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic
  derivative, when they are unique. -/
  logRelations : LogProblem nc n → Option (List ℤ)

/-- The level of the constants, where `D = 0`: `a = D b + c w` has the solution `c = a / w`, or
`c = 0` when `a = w = 0`; `f y = g` has the solution `y = g / f`; only `0` has an elementary
integral; and only `0` is a logarithmic derivative, so `logRelations` solves a linear system. -/
def Below.base : Below nc nc where
  limitedIntegrate a w :=
    if w == 0 then (if a == 0 then some (0, 0) else none) else some (0, a / w)
  risch f g := if f == 0 then (if g == 0 then some 0 else none) else some (g / f)
  integrate f := if f == 0 then .elementary ⟨0, []⟩ else .nonelementary
  solve := solveBase
  logRelations := logRelationsBase

/-- The level below from `solve`, `integrate` and `logRelations`: limited integration and the
Risch equation are `solve` with `c₁ = 1`. -/
def Below.ofSolve (solve : K n → List (K n) → Solution nc n)
    (integrate : K n → Result n) (logRelations : LogProblem nc n → Option (List ℤ)) :
    Below nc n where
  limitedIntegrate := limitedIntegrateOf solve
  risch := rischOf solve
  integrate := integrate
  solve := solve
  logRelations := logRelations

/-- `Σ_{P(α) = 0} α S(α)′ / S(α)` for a derivation `D`, `P` monic with constant coefficients and
`S` a polynomial in `z`: the coefficient of `z^{m−1}` in `z S′ S⁻¹ P′ mod P`. The constancy of
`P` and the inverse of `S` modulo `P` are checked. -/
def logDerivAt (D : K n → K n) (P S : DensePoly (K n)) : Option (K n) :=
  if P.size ≤ 1 || P.leadingCoeff != 1 || !(P.toArray.all fun c => D c == 0) then none else
  let e := DensePoly.xgcdLeftMonic S P
  if e.gcd.size != 1 then none else
  let Sinv := DensePoly.scale (e.gcd.coeff 0)⁻¹ e.left
  if (S * Sinv) % P != 1 then none else
  let DS := DensePoly.ofCoeffs (S.toArray.map D)
  some (((DensePoly.monomial 1 1 * DS * Sinv * P.derivative) % P).coeff (P.size - 2))

/-- The sum of the derivatives of a list of log terms. -/
def logsDeriv (D : K n → K n) : List (DensePoly (K n) × DensePoly (K n)) →
    Option (K n)
  | [] => some 0
  | (P, S) :: ts =>
    match logDerivAt D P S, logsDeriv D ts with
    | some x, some y => some (x + y)
    | _, _ => none

/-- The derivative of an elementary integral for the derivation `D`. -/
def Elementary.deriv (D : K n → K n) (e : Elementary n) : Option (K n) :=
  match logsDeriv D e.logs with
  | some y => some (D e.rational + y)
  | none => none

/-- An elementary integral over `K n` as one over `K (n + 1)`. -/
def Elementary.lift (e : Elementary n) : Elementary (n + 1) :=
  ⟨K.lift e.rational, e.logs.map fun (R, S) => (liftZ R, liftZ S)⟩

end SympyProofs.Calculus.RischExpLog
