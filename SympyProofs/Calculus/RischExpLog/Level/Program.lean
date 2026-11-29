module

public import SympyProofs.Calculus.RischExpLog.ParamRde.Program
public import SympyProofs.Calculus.RischExpLog.Primitive.Program
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Program
public import SympyProofs.Calculus.RischExpLog.Admissible.Program

/-! The recursion on the height. A level holds the solvers at one height, and a step builds the
next level from the one below, used as oracles.

* **Towers.** `x`, with `x′ = 1`, then generators over the field below: `log a`, with
  `θ′ = a′ / a`, and `exp u`, with `θ′ = u′ θ`. The field of `ng` generators is `K (nc + ng)`,
  and their derivatives are its derivation, with `0` on the constants.
* **Levels.** At the constants, `D = 0`. A step integrates at a primitive or a hyperexponential
  `θ`, and has `solve` and `logRelations` at a step, each with the level below as oracles. The
  level below sees `limitedIntegrate` and `risch` through `solve`.
* **The check.** A tower is admissible when no step adds constants, which each step checks from
  the level below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {nc n ng : ℕ}

/-- A generator over the field below. -/
inductive Gen (F : Type)
  /-- `θ = log a`, with `θ′ = a′ / a`. -/
  | log (a : F)
  /-- `θ = exp u`, with `θ′ = u′ θ`. -/
  | exp (u : F)

/-- A generator as a monomial over the field below, for the derivation of `v`. -/
def Gen.monomial (v : Fin ng → K n) : Gen (K n) → Monomial (K n)
  | .log a => .prim (K.der v a / a)
  | .exp u => .hexp (K.der v u)

/-- The logarithm argument of a generator, which `logRelations` adds below. -/
def Gen.arg : Gen (K n) → Option (K n)
  | .log a => some a
  | .exp _ => none

/-- `x`, then generators over the fields below, over the constants `K nc`. A tower with `ng`
generators has the field `K (nc + ng)`, and `nc + (ng + 1)` is `(nc + ng) + 1`, so a step adds
the newest variable `0`. -/
inductive Tower (nc : ℕ) : ℕ → Type
  /-- `x`, with `x′ = 1`. -/
  | x : Tower nc 1
  /-- A generator over the field of a tower. -/
  | step {ng : ℕ} (t : Tower nc (ng + 1)) (g : Gen (K (nc + (ng + 1)))) : Tower nc (ng + 2)

/-- The derivatives of the generators: `x′ = 1`, then `θ′` for each generator. -/
def Tower.der : {ng : ℕ} → Tower nc ng → Fin ng → K (nc + ng)
  | _, .x => (Monomial.prim (1 : K nc)).tower Fin.elim0
  | _, .step t g => (g.monomial t.der).tower t.der

/-- The derivatives of the generators as an array, each computed once from the array below.
`der` is a function, and each use of it computes the derivatives again, so the programs read
this array. -/
def Tower.derArray : {ng : ℕ} → Tower nc ng → Array (K (nc + ng))
  | _, .x => Array.ofFn ((Monomial.prim (1 : K nc)).tower Fin.elim0)
  | _, .step (ng := ng) t g =>
    let a := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => a.getD i 0
    Array.ofFn ((g.monomial v).tower v)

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
def Level.base [RationalRelations (K nc)] : Level nc nc :=
  ⟨Below.base.integrate, solveBase, logRelationsBase⟩

/-- The level after a step `F(θ)`, with `θ` the monomial `m`, the level below as oracles, and the
logarithm argument `arg` at `log a`. -/
def Level.step [RationalRelations (K nc)] (B : Below nc n) (v : Fin ng → K n)
    (m : Monomial (K n)) (arg : Option (K n)) : Level nc (n + 1) where
  integrate := match m with
    | .prim w₀ => integratePrim B v w₀
    | .hexp w₀ => integrateHexp B v w₀
  solve := solveStep B v m
  logRelations := logRelationsStep B v m arg

/-- The level of `x`: the primitive step with `x′ = 1` over the constants. -/
def Level.x [RationalRelations (K nc)] : Level nc (nc + 1) :=
  Level.step (Level.base : Level nc nc).below Fin.elim0 (.prim 1) none

/-- The level after the generator `g` over the tower `t`, from the level `L` of `t`. -/
def stepLevel [RationalRelations (K nc)] (t : Tower nc (ng + 1))
    (g : Gen (K (nc + (ng + 1)))) (L : Level nc (nc + (ng + 1))) :
    Level nc (nc + (ng + 2)) :=
  let a := t.derArray
  let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => a.getD i 0
  Level.step L.below v (g.monomial v) g.arg

/-- The level of a tower. -/
def Tower.level [RationalRelations (K nc)] : {ng : ℕ} → Tower nc ng → Level nc (nc + ng)
  | _, .x => Level.x
  | _, .step t g => stepLevel t g t.level

/-- The check that no step of a tower adds constants, each from the level below. -/
def Tower.admissible [RationalRelations (K nc)] : {ng : ℕ} → Tower nc ng → Bool
  | _, .x => stepAdmissible (Level.base : Level nc nc).below (.prim 1)
  | _, .step (ng := ng) t g =>
    let a := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => a.getD i 0
    t.admissible && stepAdmissible t.level.below (g.monomial v)

/-- Integration in the field of a tower: an elementary integral, checked by differentiating, or
`nonelementary`. -/
def Tower.integrate [RationalRelations (K nc)] (t : Tower nc ng) (f : K (nc + ng)) :
    Result (nc + ng) :=
  t.level.integrate f

/-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` in the field of a tower. -/
def Tower.solve [RationalRelations (K nc)] (t : Tower nc ng) (f : K (nc + ng))
    (gs : List (K (nc + ng))) : Solution nc (nc + ng) :=
  t.level.solve f gs

end SympyProofs.Calculus.RischExpLog
