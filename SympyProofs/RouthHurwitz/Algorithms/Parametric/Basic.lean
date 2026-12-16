import SympyProofs.RouthHurwitz.Table.Row

/-! The parametric algorithm: inequalities in the parameters that hold exactly when the polynomial
is stable. `A` may itself be a ring of dense polynomials in one or many parameters. -/
namespace RouthHurwitz.Parametric
open Hex

/-- The rows of the table. They end at the first row whose first entry is zero. -/
structure Result (A : Type*) [Zero A] [DecidableEq A] where
  rows : List (DensePoly A)
  deriving Repr

/-- The expressions that must be positive: the first column of the table. -/
def Result.positive {A : Type*} [Zero A] [DecidableEq A] (result : Result A) : List A :=
  result.rows.map (·.coeff 0)

/-- The inequalities hold for the parameter values given by `f`, which need not be injective. -/
def Result.Holds {A : Type*} [CommRing A] [DecidableEq A] (result : Result A)
    (f : A →+* ℝ) : Prop :=
  ∀ a ∈ result.positive, 0 < f a

variable {A : Type*} [CommRing A] [DecidableEq A] [Div A]

/-- The row below `upper` and `lower`, where `upper` has degree `d`. -/
def eliminate (d : ℕ) (upper lower : DensePoly A) (divisor : A) : DensePoly A :=
  row (d - 2) fun j =>
    (lower.coeff 0 * upper.coeff (j+1) - upper.coeff 0 * lower.coeff (j+1)) / divisor

/-- The polynomial is first multiplied by its leading coefficient `a`. The first inequality is then
`0 < a²`, which excludes parameter values where the degree drops. -/
def run (p : DensePoly A) : Result A := Id.run do
  let n := p.natDegree
  let a := p.leadingCoeff
  let mut upper := row n fun j => a * p.coeff (n - 2*j)
  let mut lower := row (n - 1) fun j => a * p.coeff (n - 1 - 2*j)
  let mut rows := [upper]
  let mut divisor := 1
  let mut nextDivisor := 1
  for k in List.range n do
    rows := rows ++ [lower]
    if lower.coeff 0 = 0 then break
    let next := eliminate (n - k) upper lower divisor
    divisor := nextDivisor
    nextDivisor := lower.coeff 0
    upper := lower
    lower := next
  return { rows }

end RouthHurwitz.Parametric
