module

public import SympyProofs.Calculus.RischExpLog.Elementary.Program

/-! The check that a step `F(θ)` adds no constants, by the level below.

* **Primitive `θ′ = w`**, as for `x` and `log a`: `w` is not a derivative below, that is the Risch
  equation `y′ = w` below has no solution.
* **Hyperexponential `θ′ = w θ`**, as for `exp u` with `w = u′`: only `λ = 0` makes `λ w` a
  logarithmic derivative below, that is `logRelations` below answers `[0]` for
  `⟨0, [w], [], [[]]⟩`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

variable {nc n : ℕ}

/-- The step `F(θ)` adds no constants, by the level below: for `θ′ = w`, `y′ = w` has no
solution; for `θ′ = w θ`, the only integer `λ` with `λ w` a logarithmic derivative is `0`. -/
def stepAdmissible (B : Below nc n) (m : Monomial (K n)) : Bool :=
  match m with
  | .prim w => (B.risch 0 w).isNone
  | .hexp w => B.logRelations ⟨0, [w], [], [[]]⟩ == some [0]

end SympyProofs.Calculus.RischExpLog
