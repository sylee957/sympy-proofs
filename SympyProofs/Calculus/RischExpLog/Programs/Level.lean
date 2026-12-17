module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Programs.LogRelations
public import SympyProofs.Calculus.RischExpLog.Programs.Risch
public import SympyProofs.Calculus.RischExpLog.Programs.Tower

/-! The recursion on the height: the check that a step adds no constants, the solvers of a level
from those of the level below, and the solvers of a tower. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! The check that a step `F(θ)` adds no constants, by the level below.

* **Primitive `θ′ = w`**, as for `x` and `log a`: `w` is not a derivative below, that is the Risch
  equation `y′ = w` below has no solution.
* **Hyperexponential `θ′ = w θ`**, as for `exp u` with `w = u′`: only `λ = 0` makes `λ w` a
  logarithmic derivative below, that is `logRelations` below answers `[0]` for
  `⟨0, [w], [], [[]]⟩`. -/

section AdmissiblePart

variable {nc n : ℕ}

/-- The step `F(θ)` adds no constants, by the level below: for `θ′ = w`, `y′ = w` has no
solution; for `θ′ = w θ`, the only integer `λ` with `λ w` a logarithmic derivative is `0`. -/
def stepAdmissible (B : Level nc n) (m : Monomial (K n)) : Bool :=
  match m with
  | .prim w => (B.risch 0 w).isNone
  | .hexp w => B.logRelations ⟨0, [w], [], [[]]⟩ == some [0]

end AdmissiblePart

/-! The recursion on the height. A level holds the solvers at one height, and a step builds the
next level from the one below, used as oracles.

* **Towers.** `x`, then logarithms and exponentials. Each step of a
  tower is one level.
* **Levels.** At the constants, `D = 0`. A step integrates at a primitive or a hyperexponential
  `θ`, and has `solve` and `logRelations` at a step, each with the level below as oracles.
* **The check.** A tower is admissible when no step adds constants, which each step checks from
  the level below. -/

section LevelPart

variable {nc n ng : ℕ}

/-- The level after a step `F(θ)`, with `θ` the monomial `m`, the level below as oracles, and the
logarithm argument `arg` at `log a`. -/
def Level.step (B : Level nc n) (v : Fin ng → K n)
    (m : Monomial (K n)) (arg : Option (K n)) : Level nc (n + 1) where
  integrate := integrateStep B v m
  solve := solveStep B v m
  logRelations := logRelationsStep B v m arg

/-- The level of `x`: the primitive step with `x′ = 1` over the constants. -/
def Level.x : Level nc (nc + 1) :=
  Level.step Level.base Fin.elim0 (.prim 1) none

/-- The level of a tower, each step from the level below as oracles: at `log a` the primitive
step with `θ′ = a′ / a` and the argument `a`, which `logRelations` adds below; at `exp u` the
hyperexponential step with `θ′ = u′ θ`. -/
def Tower.level : {ng : ℕ} → Tower nc ng → Level nc (nc + ng)
  | _, .x => Level.x
  | _, .log (ng := ng) t a =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Level.step t.level v (.prim (K.der v a / a)) (some a)
  | _, .exp (ng := ng) t u =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Level.step t.level v (.hexp (K.der v u)) none

/-- The check that no step of a tower adds constants, each from the level below. -/
def Tower.admissible : {ng : ℕ} → Tower nc ng → Bool
  | _, .x => stepAdmissible (Level.base : Level nc nc) (.prim 1)
  | _, .log (ng := ng) t a =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    t.admissible && stepAdmissible t.level (.prim (K.der v a / a))
  | _, .exp (ng := ng) t u =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    t.admissible && stepAdmissible t.level (.hexp (K.der v u))

/-- Integration in the field of a tower: an elementary integral, checked by differentiating, or
`nonelementary`. -/
def Tower.integrate (t : Tower nc ng) (f : K (nc + ng)) :
    Result (nc + ng) :=
  t.level.integrate f

/-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` in the field of a tower. -/
def Tower.solve (t : Tower nc ng) (f : K (nc + ng))
    (gs : List (K (nc + ng))) : Solution nc (nc + ng) :=
  t.level.solve f gs

end LevelPart

end SympyProofs.Calculus.RischExpLog
