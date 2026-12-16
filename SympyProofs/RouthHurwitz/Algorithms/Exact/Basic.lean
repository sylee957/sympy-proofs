import HexPoly
import SympyProofs.RouthHurwitz.Table.Bounds

/-! The numeric algorithm: initial rows, repairs, the elimination loop, and the acceptance test.
Fraction-free arithmetic performed in the coefficient domain itself.
Sign normalization belongs to this numeric interface, not the unsigned core. -/
namespace RouthHurwitz.Exact
open Hex Table.Bounds
variable {A : Type*}

section Rows
variable [Ring A] [DecidableEq A]

/-- Linear scan restricted to indices known to lie inside the row. -/
def scan {W : ℕ} (w : Fin (W + 1)) (raw : Vector A W) : ℕ :=
  (List.finRange w.val).findIdx (fun j => decide (raw[j.val]'(by omega) ≠ 0))

/-- Nonempty rows and the active-prefix bound are encoded in the parameter types. -/
def repair {W : ℕ} (d : ℕ) (w : Fin (W + 2))
    (previous raw : Vector A (W + 1)) : Vector A (W + 1) × Bool := Id.run do
  let k := scan w raw
  if k < w then
    if raw[0] = 0 then
      let row := Vector.ofFn (fun j : Fin (W + 1) =>
        if h : j.val + k < w then raw[j.val] + (-1 : A) ^ k * raw[j.val + k]'(by omega)
        else raw[j.val])
      return (row, true)
    else
      return (raw, true)
  else
    return (Vector.ofFn (fun j : Fin (W + 1) => previous[j.val] * (d - 2 * j.val : ℕ)), false)

/-- Finite table with fixed-width rows and the accumulated count and degeneracy flag. -/
structure Result (A : Type*) (W : ℕ) where
  rows : List (Vector A W)
  signChanges : ℕ
  /-- A zero raw row occurred, or the input polynomial was zero. -/
  degenerate : Bool
  deriving Repr, DecidableEq

/-- Form a row from descending coefficients, padding beyond the degree with zero. -/
def initialCoefficients (n : ℕ) (coeff : ℕ → A) (parity : ℕ) : Vector A (width n) :=
  Vector.ofFn (fun j => if 2*j.val+parity ≤ n then coeff (n-(2*j.val+parity)) else 0)

end Rows

/-- Constant-time acceptance check using the accumulated state. -/
def accepts {W : ℕ} (result : Result A W) : Bool :=
  !result.degenerate && decide (result.signChanges = 0)

variable [CommRing A] [LinearOrder A] [Div A]

/-- Comparisons use the coefficient domain's linear order. Its real interpretation
is needed only by correctness proofs. All arithmetic, including quotients and
repairs, stays in `A`. -/
def run (p : DensePoly A) : Result A (width p.natDegree) := Id.run do
  let n := p.natDegree
  let coeff := p.coeff
  let W := width n
  have hW : 0 < W := width_pos n
  let mut upper := initialCoefficients n coeff 0
  if n = 0 then
    return { rows := [upper], signChanges := 0, degenerate := decide (coeff 0 = 0) }
  else
    let raw := initialCoefficients n coeff 1
    let (firstLower, valid) : Vector A W × Bool := repair n ⟨W, Nat.lt_succ_self W⟩ upper raw
    let mut lower := firstLower
    let mut rows := [upper, lower]
    let mut count : ℕ := if (upper[0] * lower[0]) < 0 then 1 else 0
    let mut degenerate := !valid
    let mut divisor := 1
    let mut nextDivisor := 1
    for k in List.range (n-1) do
      let w : Fin (W+1) := ⟨activeWidth n (k+2), Nat.lt_succ_of_le (activeWidth_le n _)⟩
      let raw := Vector.ofFn (fun j : Fin W =>
        if hj : j.val < w then
          ((if lower[0] < 0 then (-1 : A) else 1) *
            (lower[0] * upper[j.val+1]'(next_index_lt n k j.val hj) -
              upper[0] * lower[j.val+1]'(next_index_lt n k j.val hj))) / divisor
        else 0)
      let (row, valid) : Vector A W × Bool := repair (n+1-(k+2)) w lower raw
      divisor := if raw[0] = 0 then 1 else nextDivisor
      nextDivisor := if raw[0] = 0 then 1 else |lower[0]|
      rows := List.append rows [row]
      count := count + if (lower[0] * row[0]) < 0 then 1 else 0
      degenerate := degenerate || !valid
      upper := lower
      lower := row
    return { rows := rows, signChanges := count, degenerate := degenerate }

end RouthHurwitz.Exact
