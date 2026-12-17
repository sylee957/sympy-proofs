module

public import SympyProofs.Calculus.RischExpLog.ParamRde.Program
public import SympyProofs.Calculus.RischExpLog.Primitive.Program
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Program
public import SympyProofs.Calculus.RischExpLog.Admissible.Program
public import SympyProofs.Calculus.RischExpLog.Tower.Program

/-! The recursion on the height. A level holds the solvers at one height, and a step builds the
next level from the one below, used as oracles.

* **Towers.** The towers of `Tower/`: `x`, then logarithms and exponentials. Each step of a
  tower is one level.
* **Levels.** At the constants, `D = 0`. A step integrates at a primitive or a hyperexponential
  `θ`, and has `solve` and `logRelations` at a step, each with the level below as oracles. The
  level below sees `limitedIntegrate` and `risch` through `solve`.
* **The check.** A tower is admissible when no step adds constants, which each step checks from
  the level below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

variable {nc n ng : ℕ}

/-- A level: the solvers at one height. -/
structure Level (nc n : ℕ) where
  /-- Integration. -/
  integrate : K n → Result n
  /-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ`: a basis and constraints over `C`. -/
  solve : K n → List (K n) → Solution nc n
  /-- The integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic derivative, when they are
  unique. -/
  logRelations : LogProblem nc n → Option (List ℤ)

/-- A level as the oracles of the next step, with limited integration and the Risch equation
from `solve`. -/
def Level.below (L : Level nc n) : Below nc n :=
  Below.ofSolve L.solve L.integrate L.logRelations

/-- The level of the constants, where `D = 0`. -/
def Level.base : Level nc nc :=
  ⟨Below.base.integrate, solveBase, logRelationsBase⟩

/-- The level after a step `F(θ)`, with `θ` the monomial `m`, the level below as oracles, and the
logarithm argument `arg` at `log a`. -/
def Level.step (B : Below nc n) (v : Fin ng → K n)
    (m : Monomial (K n)) (arg : Option (K n)) : Level nc (n + 1) where
  integrate := match m with
    | .prim w₀ => integratePrim B v w₀
    | .hexp w₀ => integrateHexp B v w₀
  solve := solveStep B v m
  logRelations := logRelationsStep B v m arg

/-- The level of `x`: the primitive step with `x′ = 1` over the constants. -/
def Level.x : Level nc (nc + 1) :=
  Level.step (Level.base : Level nc nc).below Fin.elim0 (.prim 1) none

/-- The level of a tower, each step from the level below as oracles: at `log a` the primitive
step with `θ′ = a′ / a` and the argument `a`, which `logRelations` adds below; at `exp u` the
hyperexponential step with `θ′ = u′ θ`. -/
def Tower.level : {ng : ℕ} → Tower nc ng → Level nc (nc + ng)
  | _, .x => Level.x
  | _, .log (ng := ng) t a =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Level.step t.level.below v (.prim (K.der v a / a)) (some a)
  | _, .exp (ng := ng) t u =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Level.step t.level.below v (.hexp (K.der v u)) none

/-- The check that no step of a tower adds constants, each from the level below. -/
def Tower.admissible : {ng : ℕ} → Tower nc ng → Bool
  | _, .x => stepAdmissible (Level.base : Level nc nc).below (.prim 1)
  | _, .log (ng := ng) t a =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    t.admissible && stepAdmissible t.level.below (.prim (K.der v a / a))
  | _, .exp (ng := ng) t u =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    t.admissible && stepAdmissible t.level.below (.hexp (K.der v u))

/-- Integration in the field of a tower: an elementary integral, checked by differentiating, or
`nonelementary`. -/
def Tower.integrate (t : Tower nc ng) (f : K (nc + ng)) :
    Result (nc + ng) :=
  t.level.integrate f

/-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` in the field of a tower. -/
def Tower.solve (t : Tower nc ng) (f : K (nc + ng))
    (gs : List (K (nc + ng))) : Solution nc (nc + ng) :=
  t.level.solve f gs

end SympyProofs.Calculus.RischExpLog
