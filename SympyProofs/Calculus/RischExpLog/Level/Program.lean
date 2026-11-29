module

public import SympyProofs.Calculus.RischExpLog.ParamRde.Program
public import SympyProofs.Calculus.RischExpLog.Primitive.Program
public import SympyProofs.Calculus.RischExpLog.Hyperexp.Program
public import SympyProofs.Calculus.RischExpLog.LogRecursion.Program
public import SympyProofs.Calculus.RischExpLog.Admissible.Program

/-! The recursion on the height. A level holds the solvers at one height, and a step builds the
next level from the one below, used as oracles.

* **Towers.** `x`, with `x′ = 1`, then generators over the field below: `log a`, with
  `θ′ = a′ / a`, and `exp u`, with `θ′ = u′ θ`. The field of `ng` generators is `K R (nc + ng)`,
  and their derivatives are its derivation, with `0` on the constants.
* **Levels.** At the constants, `D = 0`. A step integrates at a primitive or a hyperexponential
  `θ`, and has `solve` and `logRelations` at a step, each with the level below as oracles. The
  level below sees `limitedIntegrate` and `risch` through `solve`.
* **The check.** A tower is admissible when no step adds constants, which each step checks from
  the level below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- A generator over the field below. -/
inductive Gen (F : Type)
  /-- `θ = log a`, with `θ′ = a′ / a`. -/
  | log (a : F)
  /-- `θ = exp u`, with `θ′ = u′ θ`. -/
  | exp (u : F)

/-- A generator as a monomial over the field below, for the derivation of `v`. -/
def Gen.monomial (v : Fin ng → K R n) : Gen (K R n) → Monomial (K R n)
  | .log a => .prim (K.der v a / a)
  | .exp u => .hexp (K.der v u)

/-- The logarithm argument of a generator, which `logRelations` adds below. -/
def Gen.arg : Gen (K R n) → Option (K R n)
  | .log a => some a
  | .exp _ => none

/-- `x`, then generators over the fields below, over the constants `K R nc`. A tower with `ng`
generators has the field `K R (nc + ng)`, and `nc + (ng + 1)` is `(nc + ng) + 1`, so a step adds
the newest variable `0`. -/
inductive Tower (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc : ℕ) : ℕ → Type
  /-- `x`, with `x′ = 1`. -/
  | x : Tower R nc 1
  /-- A generator over the field of a tower. -/
  | step {ng : ℕ} (t : Tower R nc (ng + 1)) (g : Gen (K R (nc + (ng + 1)))) : Tower R nc (ng + 2)

/-- The derivatives of the generators: `x′ = 1`, then `θ′` for each generator. -/
def Tower.der : {ng : ℕ} → Tower R nc ng → Fin ng → K R (nc + ng)
  | _, .x => (Monomial.prim (1 : K R nc)).tower Fin.elim0
  | _, .step t g => (g.monomial t.der).tower t.der

/-- The derivatives of the generators as an array, each computed once from the array below.
`der` is a function, and each use of it computes the derivatives again, so the programs read
this array. -/
def Tower.derArray : {ng : ℕ} → Tower R nc ng → Array (K R (nc + ng))
  | _, .x => Array.ofFn ((Monomial.prim (1 : K R nc)).tower Fin.elim0)
  | _, .step (ng := ng) t g =>
    let a := t.derArray
    let v : Fin (ng + 1) → K R (nc + (ng + 1)) := fun i => a.getD i 0
    Array.ofFn ((g.monomial v).tower v)

/-- A level: the solvers at one height. -/
structure Level (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- Integration. -/
  integrate : K R n → Result R n
  /-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ`: a basis and constraints over `C`. -/
  solve : K R n → List (K R n) → Solution R nc n
  /-- The integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic derivative, when they are
  unique. -/
  logRelations : LogProblem R nc n → Option (List ℤ)

/-- A level as the oracles of the next step, with limited integration and the Risch equation
from `solve`. -/
def Level.below (L : Level R nc n) : Below R nc n :=
  Below.ofSolve L.solve L.integrate L.logRelations

/-- The level of the constants, where `D = 0`. -/
def Level.base [RationalRelations (K R nc)] : Level R nc nc :=
  ⟨Below.base.integrate, solveBase, logRelationsBase⟩

/-- The level after a step `F(θ)`, with `θ` the monomial `m`, the level below as oracles, and the
logarithm argument `arg` at `log a`. -/
def Level.step [RationalRelations (K R nc)] (B : Below R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) (arg : Option (K R n)) : Level R nc (n + 1) where
  integrate := match m with
    | .prim w₀ => integratePrim B v w₀
    | .hexp w₀ => integrateHexp B v w₀
  solve := solveStep B v m
  logRelations := logRelationsStep B v m arg

/-- The level of `x`: the primitive step with `x′ = 1` over the constants. -/
def Level.x [RationalRelations (K R nc)] : Level R nc (nc + 1) :=
  Level.step (Level.base : Level R nc nc).below Fin.elim0 (.prim 1) none

/-- The level after the generator `g` over the tower `t`, from the level `L` of `t`. -/
def stepLevel [RationalRelations (K R nc)] (t : Tower R nc (ng + 1))
    (g : Gen (K R (nc + (ng + 1)))) (L : Level R nc (nc + (ng + 1))) :
    Level R nc (nc + (ng + 2)) :=
  let a := t.derArray
  let v : Fin (ng + 1) → K R (nc + (ng + 1)) := fun i => a.getD i 0
  Level.step L.below v (g.monomial v) g.arg

/-- The level of a tower. -/
def Tower.level [RationalRelations (K R nc)] : {ng : ℕ} → Tower R nc ng → Level R nc (nc + ng)
  | _, .x => Level.x
  | _, .step t g => stepLevel t g t.level

/-- The check that no step of a tower adds constants, each from the level below. -/
def Tower.admissible [RationalRelations (K R nc)] : {ng : ℕ} → Tower R nc ng → Bool
  | _, .x => stepAdmissible (Level.base : Level R nc nc).below (.prim 1)
  | _, .step (ng := ng) t g =>
    let a := t.derArray
    let v : Fin (ng + 1) → K R (nc + (ng + 1)) := fun i => a.getD i 0
    t.admissible && stepAdmissible t.level.below (g.monomial v)

/-- Integration in the field of a tower: an elementary integral, checked by differentiating, or
`nonelementary`. -/
def Tower.integrate [RationalRelations (K R nc)] (t : Tower R nc ng) (f : K R (nc + ng)) :
    Result R (nc + ng) :=
  t.level.integrate f

/-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` in the field of a tower. -/
def Tower.solve [RationalRelations (K R nc)] (t : Tower R nc ng) (f : K R (nc + ng))
    (gs : List (K R (nc + ng))) : Solution R nc (nc + ng) :=
  t.level.solve f gs

end SympyProofs.Calculus.RischExpLog
