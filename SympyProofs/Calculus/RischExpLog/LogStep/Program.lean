module

public import SympyProofs.Calculus.RischExpLog.LogRelations.Program
public import SympyProofs.Calculus.RischExpLog.Denominator.Program
public import SympyProofs.Calculus.RischExpLog.PolyRde.Program

/-! `logRelations` at a step `F(θ)`, for `x(λ) = b + Σⱼ λⱼ wⱼ` with `b` and the `wⱼ` in `F(θ)`.

* **Shape.** Over the common denominator `M` of `b` and the `wⱼ`, let `d` be the squarefree part
  of the normal part of `M`, and `S = M / d`. With `gᵢ = Pᵢ / M` and `Pᵢ = S Qᵢ + Rᵢ`, the element
  `d Σᵢ cᵢ gᵢ` is a polynomial of degree at most `deg d` exactly when `Σᵢ cᵢ Rᵢ = 0` and `Σᵢ cᵢ Qᵢ`
  has no coefficient above `deg d`. These are rows over `C` at `(1, λ)`, and every logarithmic
  derivative meets them. After their elimination, `b` and the `wⱼ` are `Q / d` with
  `deg Q ≤ deg d`, and the quotients `Q` combine like the elements.
* **Logarithm arguments.** Each `ℓₖ` is checked to be nonzero, and each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` to
  have no normal pole: the normal part of its denominator is a constant. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The squarefree part `f / gcd(f, ∂f)`, with each root of `f` once. -/
def sqfPart (f : DensePoly (K R n)) : DensePoly (K R n) :=
  f / DensePoly.gcd f f.derivative

/-- The shape of `g₁, …, gₘ ∈ F(θ)`: over the common denominator `M`, `d` is the squarefree part of
the normal part of `M`, `S = M / d`, and `gᵢ = Pᵢ / M` with `Pᵢ = S Qᵢ + Rᵢ`. -/
structure Shape (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ) where
  /-- The squarefree part of the normal part of the common denominator. -/
  d : DensePoly (K R n)
  /-- The quotients `Qᵢ`. -/
  quots : List (DensePoly (K R n))
  /-- The remainders `Rᵢ`. -/
  rems : List (DensePoly (K R n))

/-- The shape of `g₁, …, gₘ`. -/
def stepShape (m : Monomial (K R n)) (gs : List (K R (n + 1))) : Shape R n :=
  let M := commonDen gs
  let d := sqfPart (normalPart m M)
  let S := M / d
  let ps := gs.map fun g => (K.split g).1 * (M / (K.split g).2)
  ⟨d, ps.map (· / S), ps.map (· % S)⟩

/-- The rows over `C` at `c`: `Σᵢ cᵢ Rᵢ = 0`, and `Σᵢ cᵢ Qᵢ` has no coefficient above `deg d`. -/
def Shape.rows (sh : Shape R n) : List (List (K R nc)) :=
  polyRows sh.rems ++ topRows sh.quots (sh.d.size - 1)

/-- `Σⱼ qⱼ pⱼ` for rationals `qⱼ` and polynomials `pⱼ`. -/
def ratComb (qs : List ℚ) (ps : List (DensePoly (K R n))) : DensePoly (K R n) :=
  (List.zipWith (fun (q : ℚ) p => DensePoly.scale (q : K R n) p) qs ps).foldr (· + ·) 0

/-- The quotients `Q_b, Q₁, …` after `λ = λ₀ + Σₗ μₗ Nₗ`: `Q_b + Σⱼ λ₀ⱼ Qⱼ`, and `Σⱼ Nₗⱼ Qⱼ` for
each `Nₗ`. -/
def substQuots (e : Elim) : List (DensePoly (K R n)) → List (DensePoly (K R n))
  | [] => []
  | qb :: qs => (qb + ratComb e.point qs) :: e.basis.map (ratComb · qs)

/-- The elimination of the shape rows of a problem at a step. -/
def shapeElim [RationalRelations (K R nc)] (m : Monomial (K R n)) (p : LogProblem R nc (n + 1)) :
    Option Elim :=
  eliminate (qRows (nc := nc) (stepShape m (p.b :: p.ws)).rows) p.ws.length

/-- The logarithm arguments are nonzero, and each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` has no normal pole: the
normal part of its denominator is a constant. -/
def logArgsOk (v : Fin ng → K R n) (m : Monomial (K R n)) (p : LogProblem R nc (n + 1)) : Bool :=
  p.logs.all (· != 0) && (List.range p.ws.length).all fun j =>
    (normalPart m (K.split (p.ws.getD j 0 -
      logCombo (m.tower v) (p.coeffs.getD j []) p.logs)).2).size == 1

end SympyProofs.Calculus.RischExpLog
