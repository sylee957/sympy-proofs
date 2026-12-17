module

public import SympyProofs.Calculus.RischExpLog.Step.Proof
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import HexRowReduce

/-! The solutions of `y′ + f y = Σⱼ cⱼ gⱼ` and linear algebra over the constants `C = K nc`.

* A `Solution` is a basis `h₁, …, h_r` and rows over `C`: the solutions are `y = Σₗ dₗ hₗ` for
  the constants `(c, d)` that satisfy the rows.
* `solveRows` finds a solution of rows over `C` whose first coordinates are given, by Hex's row
  reduction.
* The Risch equation and limited integration are `solve` with `c₁ = 1`.
* At the constants the derivation is `0`, and `solveBase` solves `f y = Σⱼ cⱼ gⱼ`.
* `constRows` writes `Σⱼ cⱼ aⱼ = 0`, with `aⱼ ∈ K n` and constant `cⱼ`, as rows over `C`: over a
  common denominator in the newest generator, the same equation for every coefficient of the
  numerators, one height down, until the height `nc` of the constants. `constValue` reads a
  constant of `K n` in `C` this way, and `natRootsK` finds the natural roots of a polynomial
  over `K n`.
* `ratRows` writes the rational relations among constants of `C` as rows over `ℚ`: `constRows`
  of `K m` down to `K 0 = ℚ`, or with an algebraic constant down to `K 1 = ℚ(α)`, each row read
  in its `e` coordinates.
  `natValue` reads a natural number from them, and `natRoots` the natural roots of a polynomial
  over `C`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {nc n : ℕ}

/-- The solutions of `y′ + f y = Σⱼ cⱼ gⱼ`: `y = Σₗ dₗ hₗ` for the constants `(c, d)` that satisfy
the rows. -/
structure Solution (nc n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (K n)
  /-- Linear equations over `C` in `(c₁, …, cₘ, d₁, …, d_r)`. -/
  rows : List (List (K nc))

/-- A constant of `C = K nc` in `K n`. The constants are the last `nc` variables, so it is
lifted once for each of the `n − nc` generators. -/
def K.ofBase : (n : ℕ) → K nc → K n
  | 0, x => K.recast x
  | n + 1, x => if n + 1 = nc then K.recast x else K.lift (K.ofBase n x)

/-- `Σₗ dₗ hₗ`. -/
def Solution.value (s : Solution nc n) (ds : List (K nc)) : K n :=
  ((ds.zip s.basis).map fun p => K.ofBase n p.1 * p.2).sum

/-- The system `rows · x = 0` with `xᵢ = preᵢ` for the first coordinates, as a matrix. Entries
beyond the length of a row are `0`. -/
def systemMatrix (rows : List (List (K nc))) (m : ℕ) (pre : List (K nc)) :
    Matrix (K nc) (rows.length + pre.length) m :=
  Matrix.ofFn fun i j =>
    if h : i.val < rows.length then (rows[i.val]'h).getD j.val 0
    else if j.val = i.val - rows.length then 1 else 0

/-- The right side of `systemMatrix`. -/
def systemRhs (rows : List (List (K nc))) (pre : List (K nc)) :
    Vector (K nc) (rows.length + pre.length) :=
  Vector.ofFn fun i => if i.val < rows.length then 0 else pre.getD (i.val - rows.length) 0

/-- A solution `x ∈ Cᵐ` of the rows whose first coordinates are `pre`, by Hex's row reduction. -/
def solveRows (rows : List (List (K nc))) (m : ℕ) (pre : List (K nc)) :
    Option (List (K nc)) :=
  match Matrix.solve (systemMatrix rows m pre) (systemRhs rows pre) with
  | .ok s => some s.1.toList
  | .error _ => none

/-- The Risch equation `y′ + f y = g` from `solve`: a solution of `solve f [g]` with `c₁ = 1`. -/
def rischOf (solve : K n → List (K n) → Solution nc n) (f g : K n) : Option (K n) :=
  let s := solve f [g]
  match solveRows s.rows (1 + s.basis.length) [1] with
  | some x => some (s.value (x.drop 1))
  | none => none

/-- Limited integration `a = b′ + c w` from `solve`: a solution of `b′ = c₁ a + c₂ w` with
`c₁ = 1`, and `c = −c₂`. -/
def limitedIntegrateOf (solve : K n → List (K n) → Solution nc n) (a w : K n) :
    Option (K n × K n) :=
  let s := solve 0 [a, w]
  match solveRows s.rows (2 + s.basis.length) [1] with
  | some x => some (s.value (x.drop 2), K.ofBase n (-(x.getD 1 0)))
  | none => none

/-- The unit row `eₗ` of length `m`. -/
def unitRow (m l : ℕ) : List (K nc) := (List.range m).map fun j => if j = l then 1 else 0

/-- The row `cₗ − dₗ = 0` among `m` parameters `c` and `m` parameters `d`. -/
def matchRow (m l : ℕ) : List (K nc) := unitRow m l ++ (unitRow m l).map (- ·)

/-- Rows over `C` equivalent to `Σⱼ cⱼ aⱼ = 0` for constants `cⱼ`. At the height `nc` of the
constants the `aⱼ` are the row. Above, `aⱼ = Nⱼ / Dⱼ` by `split`, and over `L = Πⱼ Dⱼ` the
equation holds for every coefficient of the numerators `Nⱼ L / Dⱼ`. -/
def constRows : (n : ℕ) → List (K n) → List (List (K nc))
  | 0, as => [as.map K.recast]
  | n + 1, as =>
    if n + 1 = nc then [as.map K.recast] else
    let sp := as.map K.split
    let L := (sp.map (·.2)).foldr (· * ·) 1
    let ps := sp.map fun p => p.1 * (L / p.2)
    (List.range ((ps.map (·.size)).foldr max 0)).flatMap fun i => constRows n (ps.map (·.coeff i))

/-- A constant `c` of `K n` as an element of `C`: the rows of `x₀ c + x₁ = 0` have the solution
`(1, −c)`. -/
def constValue (c : K n) : Option (K nc) :=
  match solveRows (constRows n [c, 1]) 2 [1] with
  | some x => some (-(x.getD 1 0))
  | none => none

/-- The rational relations among the constants `cs` of `C = ℚ(γ₁, …, γₘ)`, or `ℚ(α)(γ₂, …, γₘ)`
with an algebraic constant: rows over `ℚ` whose solutions are exactly the `q` with
`Σⱼ qⱼ cⱼ = 0`. They are `constRows` of `K m` down to `K 0 = ℚ`, read in `ℚ`, one for each
monomial in the `γ`s; with `α`, down to `K 1 = ℚ(α)` instead, one for each monomial and each power
`αᵏ` below `e`, read in the coordinates. -/
def ratRows {m : ℕ} (cs : List (K m)) : List (List ℚ) :=
  if alphaDeg pα = 0 then (constRows (nc := 0) m cs).map (·.map K.toRat)
  else (constRows (nc := 1) m cs).flatMap fun row =>
    let cr := row.map K.coords
    (List.range (alphaDeg pα)).map fun k => cr.map (·.getD k 0)

/-- The natural number equal to the constant `y`, if there is one. When `y = m` the rows of
`[y, 1]` hold at `(1, −m)`, so a row `r` with `r₁ ≠ 0` gives `m = r₀ / r₁`, which is checked. -/
def natValue (y : K nc) : Option ℕ :=
  match (ratRows [y, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let m := (r.getD 0 0 / r.getD 1 0).num.toNat
    if y == (m : K nc) then some m else none

/-- The natural roots of `Σⱼ cⱼ zʲ` over `C`, for `c ≠ 0`. A root `m` makes `(mʲ)ⱼ` an integer
relation among the `cⱼ`, so it is a root of every row. A nonzero row bounds the candidates,
which are checked. -/
def natRoots (cs : List (K nc)) : List ℕ :=
  match (ratRows cs).find? fun q => q.any (· != 0) with
  | none => []
  | some q =>
    (natRootsQ (Hex.DensePoly.ofCoeffs q.toArray)).filter fun m => evalList cs (m : K nc) == 0

/-- The natural roots of a nonzero `r` over `K n`. `r(m) = 0` is the constant system
`Σⱼ mʲ rⱼ = 0` at the constants `mʲ`, so every root is a root of each row over `C`. A nonzero row
gives the candidates, which are checked. -/
def natRootsK (r : DensePoly (K n)) : List ℕ :=
  match (constRows (nc := nc) n ((List.range r.size).map r.coeff)).find?
      fun row => row.any (· != 0) with
  | none => []
  | some row => (natRoots row).filter fun m => r.evalImpl (m : K n) == 0

/-- `solve` at the constants, where `D = 0`: `f y = Σⱼ cⱼ gⱼ`. For `f ≠ 0`, `y = Σⱼ cⱼ gⱼ / f`;
for `f = 0`, every `y` with `Σⱼ cⱼ gⱼ = 0`. -/
def solveBase (f : K nc) (gs : List (K nc)) : Solution nc nc :=
  if f == 0 then ⟨[1], [gs ++ [0]]⟩
  else ⟨gs.map (· / f), (List.range gs.length).map (matchRow gs.length)⟩

end SympyProofs.Calculus.RischExpLog
