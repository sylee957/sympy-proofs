module

public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Constants.Proof

/-! The constants `ℚ(γ₁, …, γₘ)`, with their rational relations on the computational constants
`C = K m`: the `γᵢ` are the variables of `C`, the last `m` variables of every field of a tower.
`constRows` writes a rational relation among elements of `K m` as rows over `K 0`, one per
monomial in the `γ`s, read in `ℚ`. `ℚ` is the case `m = 0`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The constants `ℚ(γ₁, …, γₘ)`, with the `γᵢ` the variables of `K ℤ m`: one row per monomial
in the `γ`s, over `ℚ`. -/
instance {m : ℕ} : RationalRelations (K m) where
  rows cs := (constRows (nc := 0) m cs).map (·.map K.toRat)

end SympyProofs.Calculus.RischExpLog
