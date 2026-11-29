module

public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Der.Proof

/-! Logarithmic-derivative problems, the elimination of their unknowns by rows over `ℚ`, and
`logRelations` at the constants.

* A `LogProblem` asks for the integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic derivative. Each
  `wⱼ` is meant to be a derivative plus `Σₖ cⱼₖ ℓₖ′/ℓₖ`, with the logarithm arguments `ℓₖ` and the
  constants `cⱼₖ` given.
* `eliminate` solves rows over `ℚ` at `(1, λ)` by Hex's row reduction: every solution is
  `λ₀ + Σₗ μₗ Nₗ`, and `μ` is a part of `λ`. `LogProblem.subst` writes the problem in `μ`, and
  `Elim.back` recovers `λ`, checked to be integral.
* At the constants, `b + Σⱼ λⱼ wⱼ = 0` is a linear system over `C`. Its rows over `ℚ` are solved,
  and the answer is the solution when it is a single point and integral. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- A logarithmic-derivative problem: the integers `λ` for which `b + Σⱼ λⱼ wⱼ` is a logarithmic
derivative, with `wⱼ` a derivative plus `Σₖ cⱼₖ ℓₖ′/ℓₖ`. -/
structure LogProblem (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- The fixed element. -/
  b : K R n
  /-- The elements multiplied by the unknown integers. -/
  ws : List (K R n)
  /-- The logarithm arguments `ℓₖ`. -/
  logs : List (K R n)
  /-- The constants `cⱼₖ`, one row for each unknown. -/
  coeffs : List (List (K R nc))

/-- `Σⱼ qⱼ xⱼ` for rationals `qⱼ`. -/
def ratDot {A : Type} [Field A] (qs : List ℚ) (xs : List A) : A :=
  (List.zipWith (fun (q : ℚ) x => (q : A) * x) qs xs).sum

/-- The solutions `λ = λ₀ + Σₗ μₗ Nₗ` of rows over `ℚ` at `(1, λ)`. -/
structure Elim where
  /-- The particular solution `λ₀`. -/
  point : List ℚ
  /-- The basis `N₁, …` of the solutions of the homogeneous rows. -/
  basis : List (List ℚ)

/-- The rows at `(1, λ)` as the matrix of `A λ = r`: the entries after the first. -/
def elimMatrix (rows : List (List ℚ)) (m : ℕ) : Matrix ℚ rows.length m :=
  Matrix.ofFn fun i j => (rows[i.val]'i.isLt).getD (j.val + 1) 0

/-- The right side `r` of `A λ = r`: the first entries, negated. -/
def elimRhs (rows : List (List ℚ)) : Vector ℚ rows.length :=
  Vector.ofFn fun i => -((rows[i.val]'i.isLt).getD 0 0)

/-- The solutions of rows over `ℚ` at `(1, λ)`, for `λ ∈ ℚᵐ`, by Hex's row reduction. -/
def eliminate (rows : List (List ℚ)) (m : ℕ) : Option Elim :=
  match Matrix.solve (elimMatrix rows m) (elimRhs rows) with
  | .ok s => some ⟨s.1.toList, (List.finRange _).map fun l => (Hex.Matrix.col s.2 l).toList⟩
  | .error _ => none

/-- `λ₀ + Σₗ μₗ Nₗ`. -/
def Elim.combo (e : Elim) (μ : List ℚ) : List ℚ :=
  (List.range e.point.length).map fun j =>
    e.point.getD j 0 + ratDot μ (e.basis.map fun N => N.getD j 0)

/-- The integers `λ = λ₀ + Σₗ μₗ Nₗ`, when they are integers. -/
def Elim.back (e : Elim) (μ : List ℤ) : Option (List ℤ) :=
  let q := e.combo (μ.map fun a : ℤ => (a : ℚ))
  if q.all (·.den == 1) then some (q.map (·.num)) else none

/-- The rows over `ℚ` of linear conditions over `C`. -/
def qRows [RationalRelations (K R nc)] (rows : List (List (K R nc))) : List (List ℚ) :=
  rows.flatMap RationalRelations.rows

/-- The problem in the coordinates `μ` of `λ = λ₀ + Σₗ μₗ Nₗ`: `b + Σⱼ λ₀ⱼ wⱼ`, and for each `Nₗ`
the element `Σⱼ Nₗⱼ wⱼ` with the constants `Σⱼ Nₗⱼ cⱼₖ`. -/
def LogProblem.subst (p : LogProblem R nc n) (e : Elim) : LogProblem R nc n :=
  ⟨p.b + ratDot e.point p.ws, e.basis.map (ratDot · p.ws), p.logs,
    e.basis.map fun N => (List.range p.logs.length).map fun k =>
      ratDot N (p.coeffs.map (·.getD k 0))⟩

/-- `Σₖ cₖ ℓₖ′/ℓₖ`, for constants `cₖ` and the derivation of `v`. -/
def logCombo (v : Fin ng → K R n) (cs : List (K R nc)) (ls : List (K R n)) : K R n :=
  (List.zipWith (fun c ℓ => K.ofBase n c * (K.der v ℓ / ℓ)) cs ls).sum

/-- `logRelations` at the constants, where only `0` is a logarithmic derivative: the unique
integral solution of `b + Σⱼ λⱼ wⱼ = 0`, from its rows over `ℚ`. -/
def logRelationsBase [RationalRelations (K R nc)] (p : LogProblem R nc nc) : Option (List ℤ) :=
  match eliminate (RationalRelations.rows (p.b :: p.ws)) p.ws.length with
  | some e => if e.basis.isEmpty then e.back [] else none
  | none => none

end SympyProofs.Calculus.RischExpLog
