module

public import Mathlib.Data.Rat.Defs
public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! The arithmetic over `ℚ` behind the rational relations of the constants: the value of a row at a
vector, and the natural roots of a polynomial over `ℚ`. `ratRows`, the rows of the constants, and
`natValue` and `natRoots`, which read natural numbers from them, are in `Solve/`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The value `Σⱼ rⱼ qⱼ` of the row `r` at the vector `q`. -/
def rowValue (r q : List ℚ) : ℚ := (List.zipWith (· * ·) r q).sum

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

end SympyProofs.Calculus.RischExpLog
