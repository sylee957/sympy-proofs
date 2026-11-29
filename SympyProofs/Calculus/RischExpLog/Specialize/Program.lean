module

public import SympyProofs.Calculus.RischExpLog.Eval.Proof
public import SympyProofs.Calculus.RischExpLog.Resultant.Proof
public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Gcd.Program

/-! Every variable at a point, and the natural roots of `res_θ(d, A − z B)` from its values at
two points.

* **Values.** `valueAt s k x` is `x ∈ K R k` with every variable at its coordinate of the point
  `s`, constants included, in `K R 0`: the newest variable first, by `K.valueNewest`, then the
  others in turn.
* **Resultants at a point.** When `d`, `A` and `B` have values at a point with the same degrees
  in `θ` (`valuesAt`), every natural root of `res_θ(d, A − z B)` is a root of the resultant of
  the values.
* **Natural roots.** `resNatRoots d A B` contains every natural root of `res_θ(d, A − z B)`: the
  natural roots of the gcd of the nonzero resultants at two points, read in `K R nc`, or of the
  resultant itself when a point fails or there is no variable. A residue that is not a rational
  number may be a large integer at one point, but rarely the same integer at two. When the
  values at the two points are the same, as for rational coefficients, the resultant at the
  first is taken alone.
* **Constant resultants.** `resAbove` sets only the variables above the constants, so a resultant
  with constant coefficients is unchanged: Rothstein–Trager takes it as a candidate. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

/-- The coordinate of the point `s` for the newest variable of `K R (k + 1)`. -/
def pointCoord (s k : ℕ) : ℕ := 11 + 7 * k * k + s * (13 + 5 * k)

/-- `P` with each coefficient under `f`, when each has a value. -/
def mapCoeffs? {α β : Type} [Zero α] [DecidableEq α] [Zero β] [DecidableEq β]
    (f : α → Option β) (P : DensePoly α) : Option (DensePoly β) :=
  let os := P.toArray.map f
  if os.all Option.isSome then some (DensePoly.ofCoeffs (os.map (·.getD 0))) else none

/-- `x` with every variable at its coordinate of the point `s`, the newest first. -/
def valueAt (s : ℕ) : (k : ℕ) → K R k → Option (K R 0)
  | 0, x => some x
  | k + 1, x =>
    match K.valueNewest (pointCoord s k) x with
    | some y => valueAt s k y
    | none => none

/-- The values of `d`, `A` and `B` at the point `s`, when every coefficient has one and the
degrees in `θ` are kept. -/
def valuesAt (s : ℕ) {n : ℕ} (d A B : DensePoly (K R n)) :
    Option (DensePoly (K R 0) × DensePoly (K R 0) × DensePoly (K R 0)) :=
  match mapCoeffs? (valueAt s n) d, mapCoeffs? (valueAt s n) A, mapCoeffs? (valueAt s n) B with
  | some d', some A', some B' =>
    if d'.size == d.size && max A'.size B'.size == max A.size B.size then some (d', A', B')
    else none
  | _, _, _ => none

/-- `res_θ(d, A − z B)` for the values `(d, A, B)`, when it is not `0`. -/
def resOf (v : DensePoly (K R 0) × DensePoly (K R 0) × DensePoly (K R 0)) :
    Option (DensePoly (K R 0)) :=
  let r := resZ v.1 v.2.1 v.2.2
  if r == 0 then none else some r

/-- A nonzero polynomial whose roots include the natural roots of `res_θ(d, A − z B)`: the gcd of
the resultants at the points `0` and `1`, or the resultant at `0` when the values at the two
points are the same. -/
def resAtPoints {n : ℕ} (d A B : DensePoly (K R n)) : Option (DensePoly (K R 0)) :=
  match valuesAt 0 d A B, valuesAt 1 d A B with
  | some v₀, some v₁ =>
    match resOf v₀ with
    | none => none
    | some r₀ =>
      if v₁ == v₀ then some r₀ else
      match resOf v₁ with
      | none => none
      | some r₁ => some (gcdMonic r₀ r₁)
  | _, _ => none

/-- An element of `K R 0` in `K R k`. -/
def liftConst : (k : ℕ) → K R 0 → K R k
  | 0, x => x
  | k + 1, x => K.lift (liftConst k x)

/-- `x` with each variable above the constants `K R nc` at its coordinate of the point `s`, the
newest first; the constants stay. -/
def valueAbove (s : ℕ) : (k : ℕ) → K R k → Option (K R nc)
  | 0, x => some (K.recast x)
  | k + 1, x =>
    if k + 1 = nc then some (K.recast x) else
    match K.valueNewest (pointCoord s k) x with
    | some y => valueAbove s k y
    | none => none

/-- A constant of `K R nc` in `K R k`, for `nc ≤ k`. -/
def liftAbove : (k : ℕ) → K R nc → K R k
  | 0, x => K.recast x
  | k + 1, x => if k + 1 = nc then K.recast x else K.lift (liftAbove k x)

/-- The monic `res_θ(d, A − z B)` with the variables above the constants at the point `s`, read
in `K R n`, when the values keep the degrees in `θ` and the resultant is not `0`. Its
coefficients are constants, and when the monic resultant itself has constant coefficients they
are the same. -/
def resAbove (s : ℕ) {n : ℕ} (d A B : DensePoly (K R n)) : Option (DensePoly (K R n)) :=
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

/-- Natural numbers among which are the natural roots of `res_θ(d, A − z B)`: the natural roots
of `resAtPoints`, read in `K R nc`, or of the resultant itself when a point fails or there is no
variable. -/
def resNatRoots [RationalRelations (K R nc)] {n : ℕ} (d A B : DensePoly (K R n)) : List ℕ :=
  if n = 0 then natRootsK (nc := nc) (resZ d A B) else
  match resAtPoints d A B with
  | some g => natRootsK (nc := nc) (DensePoly.ofCoeffs (g.toArray.map (liftConst (R := R) nc)))
  | none => natRootsK (nc := nc) (resZ d A B)

end SympyProofs.Calculus.RischExpLog
