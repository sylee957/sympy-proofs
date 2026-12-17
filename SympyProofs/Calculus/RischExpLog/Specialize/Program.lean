module

public import SympyProofs.Calculus.RischExpLog.Eval.Proof
public import SympyProofs.Calculus.RischExpLog.Resultant.Proof
public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Gcd.Program

/-! Every variable above a height at a point, and the natural roots of `res_θ(d, A − z B)` from
its values at two points.

* **Values.** `valueAbove s k x` is `x ∈ K k` with every variable above the height `b` at its
  coordinate of the point `s`, in `K b`: the newest variable first, by `K.valueNewest`, then the
  others in turn.
* **Resultants at a point.** When `d`, `A` and `B` have values in `K b` at a point with the same
  degrees in `θ` (`valuesAt`), every natural root of `res_θ(d, A − z B)` is a root of the
  resultant of the values.
* **Natural roots.** `natRootsAbove b d A B` contains every natural root of `res_θ(d, A − z B)`:
  the natural roots of the gcd of the nonzero resultants at two points, over `K b`, or of the
  resultant itself when a point fails or no variable is above `K b`. A residue that is not a
  constant of `K b` may be a large integer at one point, but rarely the same integer at two.
  When the values at the two points are the same, as for coefficients in `K b`, the resultant at
  the first is taken alone. `resNatRoots` stops at `K 0 = ℚ`, every constant at the point too,
  or, with an algebraic constant `α`, which has no value at a point, at `K 1 = ℚ(α)`.
* **Constant resultants.** `resAbove` sets only the variables above the constants, so a resultant
  with constant coefficients is unchanged: Rothstein–Trager takes it as a candidate. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {nc : ℕ}

/-- The coordinate of the point `s` for the newest variable of `K (k + 1)`. -/
def pointCoord (s k : ℕ) : ℕ := 11 + 7 * k * k + s * (13 + 5 * k)

/-- `P` with each coefficient under `f`, when each has a value. -/
def mapCoeffs? {α β : Type} [Zero α] [DecidableEq α] [Zero β] [DecidableEq β]
    (f : α → Option β) (P : DensePoly α) : Option (DensePoly β) :=
  let os := P.toArray.map f
  if os.all Option.isSome then some (DensePoly.ofCoeffs (os.map (·.getD 0))) else none

/-- `x` with each variable above `K nc` at its coordinate of the point `s`, the newest first; the
variables of `K nc` stay. -/
def valueAbove (s : ℕ) : (k : ℕ) → K k → Option (K nc)
  | 0, x => some (K.recast x)
  | k + 1, x =>
    if k + 1 = nc then some (K.recast x) else
    match K.valueNewest (pointCoord s k) x with
    | some y => valueAbove s k y
    | none => none

/-- The values in `K b` of `d`, `A` and `B` at the point `s`, when every coefficient has one and
the degrees in `θ` are kept. -/
def valuesAt (b s : ℕ) {n : ℕ} (d A B : DensePoly (K n)) :
    Option (DensePoly (K b) × DensePoly (K b) × DensePoly (K b)) :=
  match mapCoeffs? (valueAbove (nc := b) s n) d, mapCoeffs? (valueAbove (nc := b) s n) A,
      mapCoeffs? (valueAbove (nc := b) s n) B with
  | some d', some A', some B' =>
    if d'.size == d.size && max A'.size B'.size == max A.size B.size then some (d', A', B')
    else none
  | _, _, _ => none

/-- `res_θ(d, A − z B)` for the values `(d, A, B)`, when it is not `0`. -/
def resOf {b : ℕ} (v : DensePoly (K b) × DensePoly (K b) × DensePoly (K b)) :
    Option (DensePoly (K b)) :=
  let r := resZ v.1 v.2.1 v.2.2
  if r == 0 then none else some r

/-- A nonzero polynomial over `K b` whose roots include the natural roots of `res_θ(d, A − z B)`:
the gcd of the resultants at the points `0` and `1`, or the resultant at `0` when the values at
the two points are the same. -/
def resAtPoints (b : ℕ) {n : ℕ} (d A B : DensePoly (K n)) : Option (DensePoly (K b)) :=
  match valuesAt b 0 d A B, valuesAt b 1 d A B with
  | some v₀, some v₁ =>
    match resOf v₀ with
    | none => none
    | some r₀ =>
      if v₁ == v₀ then some r₀ else
      match resOf v₁ with
      | none => none
      | some r₁ => some (gcdMonic r₀ r₁)
  | _, _ => none

/-- A constant of `K nc` in `K k`, for `nc ≤ k`. -/
def liftAbove : (k : ℕ) → K nc → K k
  | 0, x => K.recast x
  | k + 1, x => if k + 1 = nc then K.recast x else K.lift (liftAbove k x)

/-- The monic `res_θ(d, A − z B)` with the variables above the constants at the point `s`, read
in `K n`, when the values keep the degrees in `θ` and the resultant is not `0`. Its
coefficients are constants, and when the monic resultant itself has constant coefficients they
are the same. -/
def resAbove (s : ℕ) {n : ℕ} (d A B : DensePoly (K n)) : Option (DensePoly (K n)) :=
  match mapCoeffs? (valueAbove (nc := nc) s n) d, mapCoeffs? (valueAbove (nc := nc) s n) A,
      mapCoeffs? (valueAbove (nc := nc) s n) B with
  | some d', some A', some B' =>
    if d'.size == d.size && max A'.size B'.size == max A.size B.size then
      let r := resZ d' A' B'
      if r == 0 then none else
      let r := DensePoly.scale r.leadingCoeff⁻¹ r
      some (DensePoly.ofCoeffs (r.toArray.map (liftAbove (nc := nc) n)))
    else none
  | _, _, _ => none

/-- Natural numbers among which are the natural roots of `res_θ(d, A − z B)`, with the variables
above `K b` at points: the natural roots of `resAtPoints b`, or of the resultant itself when a
point fails or no variable is above `K b`. -/
def natRootsAbove (b : ℕ) {n : ℕ} (d A B : DensePoly (K n)) : List ℕ :=
  if n ≤ b then natRootsK (nc := nc) (resZ d A B) else
  match resAtPoints b d A B with
  | some g => natRootsK (nc := b) g
  | none => natRootsK (nc := nc) (resZ d A B)

/-- Natural numbers among which are the natural roots of `res_θ(d, A − z B)`: `natRootsAbove`
with the points stopping at `K 0 = ℚ`, or at `K 1 = ℚ(α)` with an algebraic constant, which has
no value at a point. -/
def resNatRoots {n : ℕ} (d A B : DensePoly (K n)) : List ℕ :=
  natRootsAbove (nc := nc) (if alphaDeg pα = 0 then 0 else 1) d A B

end SympyProofs.Calculus.RischExpLog
