module

public import Mathlib.Data.Rat.Defs
public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The one data class the constants provide: the rational relations among a list of constants,
as rational linear equations. The programs use it on the computational constants `C = K R 0`,
and a constant that is a natural number is found from its rows. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- Rational relations among constants in `C`. -/
class RationalRelations (C : Type) where
  /-- Rational equations whose solutions are exactly the `q` with `Σ qⱼ cⱼ = 0`. -/
  rows : List C → List (List ℚ)

/-- The value `Σⱼ rⱼ qⱼ` of the row `r` at the vector `q`. -/
def rowValue (r q : List ℚ) : ℚ := (List.zipWith (· * ·) r q).sum

/-- The integers as constants, for the field `ℚ`: one row, the constants themselves. -/
instance : RationalRelations ℤ where
  rows cs := [cs.map fun c : ℤ => (c : ℚ)]

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]

/-- The natural number equal to the constant `y`, if there is one. When `y = m` the rows of
`[y, 1]` hold at `(1, −m)`, so a row `r` with `r₁ ≠ 0` gives `m = r₀ / r₁`, which is checked. -/
def natValue [RationalRelations (K R 0)] (y : K R 0) : Option ℕ :=
  match (RationalRelations.rows [y, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let m := (r.getD 0 0 / r.getD 1 0).num.toNat
    if y == (m : K R 0) then some m else none

/-- `Σⱼ cⱼ xʲ`, by Horner's rule. -/
def evalList {α : Type} [Add α] [Mul α] [Zero α] (cs : List α) (x : α) : α :=
  cs.foldr (fun c acc => c + x * acc) 0

/-- A bound on the natural roots of a nonzero `p` over `ℚ`: a root `m ≥ 1` has
`m |lc p| ≤ Σ_{i < deg p} |pᵢ|`. -/
def natRootBound (p : Hex.DensePoly ℚ) : ℕ :=
  let S := ((List.range (p.size - 1)).map fun i => |p.coeff i|).sum / |p.leadingCoeff|
  S.num.toNat / S.den

/-- The natural roots of a nonzero `p` over `ℚ`, below `natRootBound`. -/
def natRootsQ (p : Hex.DensePoly ℚ) : List ℕ :=
  (List.range (natRootBound p + 1)).filter fun m => p.evalImpl (m : ℚ) == 0

/-- The natural roots of `Σⱼ cⱼ zʲ` over `C`, for `c ≠ 0`. A root `m` makes `(mʲ)ⱼ` an integer
relation among the `cⱼ`, so it is a root of every row. A nonzero row bounds the candidates,
which are checked. -/
def natRoots [RationalRelations (K R 0)] (cs : List (K R 0)) : List ℕ :=
  match (RationalRelations.rows cs).find? fun q => q.any (· != 0) with
  | none => []
  | some q =>
    (natRootsQ (Hex.DensePoly.ofCoeffs q.toArray)).filter fun m => evalList cs (m : K R 0) == 0

end SympyProofs.Calculus.RischExpLog
