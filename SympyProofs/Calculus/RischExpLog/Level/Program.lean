module

public import SympyProofs.Calculus.RischExpLog.ParamRde.Program
public import SympyProofs.Calculus.RischExpLog.Primitive.Program
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Program
public import SympyProofs.Calculus.RischExpLog.Admissible.Program

/-! The recursion on the height. A level holds the solvers at one height, and a step builds the
next level from the one below, used as oracles.

* **Towers.** `x`, with `x′ = 1`, then generators over the field below: `log a`, with
  `θ′ = a′ / a`, and `exp u`, with `θ′ = u′ θ`. Their derivatives are the derivation of `K R n`.
* **Levels.** At the constants, `D = 0`. A step integrates at a primitive or a hyperexponential
  `θ`, and has `solve` and `logRelations` at a step, each with the level below as oracles. The
  level below sees `limitedIntegrate` and `risch` through `solve`.
* **The check.** A tower is admissible when no step adds constants, which each step checks from
  the level below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  {n : ℕ}

/-- A generator over the field below. -/
inductive Gen (F : Type)
  /-- `θ = log a`, with `θ′ = a′ / a`. -/
  | log (a : F)
  /-- `θ = exp u`, with `θ′ = u′ θ`. -/
  | exp (u : F)

/-- A generator as a monomial over the field below, for the derivation of `v`. -/
def Gen.monomial (v : Fin n → K R n) : Gen (K R n) → Monomial (K R n)
  | .log a => .prim (K.der v a / a)
  | .exp u => .hexp (K.der v u)

/-- The logarithm argument of a generator, which `logRelations` adds below. -/
def Gen.arg : Gen (K R n) → Option (K R n)
  | .log a => some a
  | .exp _ => none

/-- `x`, then generators over the fields below. The field of a tower of height `n` is `K R n`. -/
inductive Tower (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] : ℕ → Type
  /-- `x`, with `x′ = 1`. -/
  | x : Tower R 1
  /-- A generator over the field of a tower. -/
  | step {n : ℕ} (t : Tower R (n + 1)) (g : Gen (K R (n + 1))) : Tower R (n + 2)

/-- The derivatives of the generators: `x′ = 1`, then `θ′` for each generator. -/
def Tower.der : {n : ℕ} → Tower R n → Fin n → K R n
  | _, .x => (Monomial.prim (1 : K R 0)).tower Fin.elim0
  | _, .step t g => (g.monomial t.der).tower t.der

/-- The derivatives of the generators as an array, each computed once from the array below.
`der` is a function, and each use of it computes the derivatives again, so the programs read
this array. -/
def Tower.derArray : {n : ℕ} → Tower R n → Array (K R n)
  | _, .x => Array.ofFn ((Monomial.prim (1 : K R 0)).tower Fin.elim0)
  | _, .step t g =>
    let a := t.derArray
    let v : Fin _ → K R _ := fun i => a.getD i 0
    Array.ofFn ((g.monomial v).tower v)

/-- A level: the solvers at one height. -/
structure Level (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] (n : ℕ) where
  /-- Integration. -/
  integrate : K R n → Result R n
  /-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ`: a basis and constraints over `C`. -/
  solve : K R n → List (K R n) → Solution R n
  /-- The integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic derivative, when they are
  unique. -/
  logRelations : LogProblem R n → Option (List ℤ)

/-- A level as the oracles of the next step, with limited integration and the Risch equation
from `solve`. -/
def Level.below (L : Level R n) : Below R n :=
  Below.ofSolve L.solve L.integrate L.logRelations

/-- The level of the constants, where `D = 0`. -/
def Level.base [RationalRelations (K R 0)] : Level R 0 :=
  ⟨Below.base.integrate, solveBase, logRelationsBase⟩

/-- The level after a step `F(θ)`, with `θ` the monomial `m`, the level below as oracles, and the
logarithm argument `arg` at `log a`. -/
def Level.step [RationalRelations (K R 0)] (B : Below R n) (v : Fin n → K R n)
    (m : Monomial (K R n)) (arg : Option (K R n)) : Level R (n + 1) where
  integrate := match m with
    | .prim w₀ => integratePrim B v w₀
    | .hexp w₀ => integrateHexp B v w₀
  solve := solveStep B v m
  logRelations := logRelationsStep B v m arg

/-- The level of `x`: the primitive step with `x′ = 1` over the constants. -/
def Level.x [RationalRelations (K R 0)] : Level R 1 :=
  Level.step (Level.base : Level R 0).below Fin.elim0 (.prim 1) none

/-- The level after the generator `g` over the tower `t`, from the level `L` of `t`. -/
def stepLevel [RationalRelations (K R 0)] (t : Tower R (n + 1)) (g : Gen (K R (n + 1)))
    (L : Level R (n + 1)) : Level R (n + 2) :=
  let a := t.derArray
  let v : Fin (n + 1) → K R (n + 1) := fun i => a.getD i 0
  Level.step L.below v (g.monomial v) g.arg

/-- The level of a tower. -/
def Tower.level [RationalRelations (K R 0)] : {n : ℕ} → Tower R n → Level R n
  | _, .x => Level.x
  | _, .step t g => stepLevel t g t.level

/-- The check that no step of a tower adds constants, each from the level below. -/
def Tower.admissible [RationalRelations (K R 0)] : {n : ℕ} → Tower R n → Bool
  | _, .x => stepAdmissible (Level.base : Level R 0).below (.prim 1)
  | _, .step t g =>
    let a := t.derArray
    t.admissible && stepAdmissible t.level.below (g.monomial fun i => a.getD i 0)

/-- Integration in the field of a tower: an elementary integral, checked by differentiating, or
`nonelementary`. -/
def Tower.integrate [RationalRelations (K R 0)] (t : Tower R n) (f : K R n) : Result R n :=
  t.level.integrate f

/-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` in the field of a tower. -/
def Tower.solve [RationalRelations (K R 0)] (t : Tower R n) (f : K R n) (gs : List (K R n)) :
    Solution R n :=
  t.level.solve f gs

end SympyProofs.Calculus.RischExpLog
