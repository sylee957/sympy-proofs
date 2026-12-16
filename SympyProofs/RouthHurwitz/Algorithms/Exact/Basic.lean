import SympyProofs.RouthHurwitz.Table.Row

/-! The numeric algorithm: repairs, elimination, the loop, and the acceptance test.
All arithmetic is in the coefficient ring, and every division is exact. -/
namespace RouthHurwitz.Exact
open Hex

/-- The rows, the number of sign changes in the first column, and whether a row was zero before
its repair. The zero polynomial also counts as degenerate. -/
structure Result (A : Type*) [Zero A] [DecidableEq A] where
  rows : List (DensePoly A)
  signChanges : ℕ
  degenerate : Bool
  deriving Repr

variable {A : Type*} [CommRing A]

/-- Make the first entry of `raw` nonzero, where `upper` is the row above it and has degree `d`.
A zero row becomes the derivative of `upper`. Otherwise the first nonzero entry is added in front,
with a sign. -/
def repair [DecidableEq A] (d : ℕ) (upper raw : DensePoly A) : DensePoly A :=
  if raw = 0 then
    row (d - 1) fun j => upper.coeff j * (d - 2*j : ℕ)
  else if raw.coeff 0 = 0 then
    let k := (List.range raw.size).findIdx fun j => raw.coeff j ≠ 0
    row (d - 1) fun j => raw.coeff j + (-1)^k * raw.coeff (j + k)
  else raw

variable [LinearOrder A] [Div A]

/-- The row below `upper` and `lower`, where `upper` has degree `d`. -/
def eliminate (d : ℕ) (upper lower : DensePoly A) (divisor : A) : DensePoly A :=
  let sign := if lower.coeff 0 < 0 then -1 else 1
  row (d - 2) fun j =>
    sign * (lower.coeff 0 * upper.coeff (j+1) - upper.coeff 0 * lower.coeff (j+1)) / divisor

/-- Each pass repairs the row below `upper`, counts a sign change, and eliminates. The divisors
are earlier pivots, and start again at one after a repair. -/
def run (p : DensePoly A) : Result A := Id.run do
  let n := p.natDegree
  let mut upper := row n fun j => p.coeff (n - 2*j)
  let mut raw := row (n - 1) fun j => p.coeff (n - 1 - 2*j)
  let mut rows := [upper]
  let mut signChanges : ℕ := 0
  let mut degenerate := decide (p = 0)
  let mut divisor := 1
  let mut nextDivisor := 1
  for k in List.range n do
    let d := n - k
    let lower := repair d upper raw
    rows := rows ++ [lower]
    signChanges := signChanges + if upper.coeff 0 * lower.coeff 0 < 0 then 1 else 0
    degenerate := degenerate || decide (raw = 0)
    divisor := if raw.coeff 0 = 0 then 1 else divisor
    nextDivisor := if raw.coeff 0 = 0 then 1 else nextDivisor
    raw := eliminate d upper lower divisor
    divisor := nextDivisor
    nextDivisor := |lower.coeff 0|
    upper := lower
  return { rows, signChanges, degenerate }

/-- The stability test: no row was zero and the first column has no sign change. -/
def accepts (result : Result A) : Bool :=
  !result.degenerate && decide (result.signChanges = 0)

end RouthHurwitz.Exact
