module

public import Mathlib.Data.Rat.Defs
public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The one data class the constants provide: the rational relations among a list of constants,
as rational linear equations. The programs use it on the computational constants `C = K R nc`,
and a constant that is a natural number is found from its rows. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- Rational relations among constants in `C`. -/
class RationalRelations (C : Type) where
  /-- Rational equations whose solutions are exactly the `q` with `Σ qⱼ cⱼ = 0`. -/
  rows : List C → List (List ℚ)

/-- The value `Σⱼ rⱼ qⱼ` of the row `r` at the vector `q`. -/
def rowValue (r q : List ℚ) : ℚ := (List.zipWith (· * ·) r q).sum

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

/-- The natural number equal to the constant `y`, if there is one. When `y = m` the rows of
`[y, 1]` hold at `(1, −m)`, so a row `r` with `r₁ ≠ 0` gives `m = r₀ / r₁`, which is checked. -/
def natValue [RationalRelations (K R nc)] (y : K R nc) : Option ℕ :=
  match (RationalRelations.rows [y, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let m := (r.getD 0 0 / r.getD 1 0).num.toNat
    if y == (m : K R nc) then some m else none

/-- `Σⱼ cⱼ xʲ`, by Horner's rule. -/
def evalList {α : Type} [Add α] [Mul α] [Zero α] (cs : List α) (x : α) : α :=
  cs.foldr (fun c acc => c + x * acc) 0

/-- A bound on the natural roots of a nonzero `p` over `ℚ`: a root `m ≥ 1` has
`m |lc p| ≤ Σ_{i < deg p} |pᵢ|`. -/
def natRootBound (p : Hex.DensePoly ℚ) : ℕ :=
  let S := ((List.range (p.size - 1)).map fun i => |p.coeff i|).sum / |p.leadingCoeff|
  S.num.toNat / S.den

/-- Whether the leading term of `p` dominates at `B`: `Σ_{i < d} |pᵢ| Bⁱ < |lc p| Bᵈ` for
`d = deg p`. Then no natural number from `B` on is a root. -/
def dominatesAt (p : Hex.DensePoly ℚ) (B : ℕ) : Bool :=
  decide (((List.range (p.size - 1)).map fun i => |p.coeff i| * (B : ℚ) ^ i).sum <
    |p.leadingCoeff| * (B : ℚ) ^ (p.size - 1))

/-- The first of `B, 2B, 4B, …` at which the leading term of `p` dominates, within `fuel`
doublings, and `natRootBound p + 1` after them. Either way every natural root is below it. -/
def doublingBound (p : Hex.DensePoly ℚ) : ℕ → ℕ → ℕ
  | 0, _ => natRootBound p + 1
  | fuel + 1, B => if dominatesAt p B then B else doublingBound p fuel (2 * B)

/-- The natural roots of a nonzero `p` over `ℚ`. A linear `p` has the one root `−p₀ / p₁`.
Otherwise every root is below the bound at which the leading term dominates, found by doubling
from `1`, which `natRootBound` limits to about `log₂ (natRootBound p)` doublings. -/
def natRootsQ (p : Hex.DensePoly ℚ) : List ℕ :=
  if p.size == 2 then
    let r := -p.coeff 0 / p.coeff 1
    if r.den == 1 && decide (0 ≤ r.num) then [r.num.toNat] else []
  else
    (List.range (doublingBound p (Nat.log2 (natRootBound p) + 2) 1)).filter
      fun m => p.evalImpl (m : ℚ) == 0

/-- The natural roots of `Σⱼ cⱼ zʲ` over `C`, for `c ≠ 0`. A root `m` makes `(mʲ)ⱼ` an integer
relation among the `cⱼ`, so it is a root of every row. A nonzero row bounds the candidates,
which are checked. -/
def natRoots [RationalRelations (K R nc)] (cs : List (K R nc)) : List ℕ :=
  match (RationalRelations.rows cs).find? fun q => q.any (· != 0) with
  | none => []
  | some q =>
    (natRootsQ (Hex.DensePoly.ofCoeffs q.toArray)).filter fun m => evalList cs (m : K R nc) == 0

end SympyProofs.Calculus.RischExpLog
