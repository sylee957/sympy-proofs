import HexRealRoots.IsolateSturm
import SympyProofs.PIDStability.Inequality
import SympyProofs.RouthHurwitz.Algorithms.Exact.Basic

/-!
# Exact stability regions of PID loops

For a plant `N/D` with integer coefficients and a fixed rational `kp`, the closed loop has the
characteristic polynomial `δ = s D + (ki + kp s + kd s²) N`. The program describes the set of all
real `(ki, kd)` for which `δ` is stable as a finite union of polygons, with no approximation.

Multiply `δ` by a polynomial `C` that makes `N C` even. On the imaginary axis, with `u = ω²`,

`(δ C)(iω) = (p₁(u) + (ki - u kd) p₂(u)) + iω (q₁(u) + kp p₂(u))`.

The imaginary part does not contain `ki` or `kd`, so its roots `u` are fixed algebraic numbers.
Stability depends only on the signs of the real part at these roots, at zero, and at infinity, and
each such sign is a linear condition on `ki` and `kd`.

The result lists these conditions as inequalities with exact coefficients. Everything here is plain
data; the meaning and the correctness theorem are in `SympyProofs.PIDStability.Correctness`.
-/

namespace PIDStability
open Hex

/-- The polynomial whose coefficient at `k` is `f k`, for `k < n`. -/
def tabulate (n : ℕ) (f : ℕ → ℤ) : ZPoly := DensePoly.ofCoeffs (Array.ofFn fun k : Fin n => f k)

/-- `(-1)^k`. -/
def alternate (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- The polynomial `E` in `p(iω) = E(ω²) + iω O(ω²)`. -/
def axisRe (p : ZPoly) : ZPoly := tabulate (p.size + 1) fun k => alternate k * p.coeff (2 * k)

/-- The polynomial `O` in `p(iω) = E(ω²) + iω O(ω²)`. -/
def axisIm (p : ZPoly) : ZPoly := tabulate (p.size + 1) fun k => alternate k * p.coeff (2 * k + 1)

/-- `p(-s)`. -/
def mirror (p : ZPoly) : ZPoly := tabulate p.size fun k => alternate k * p.coeff k

/-- The number of roots in the open right half-plane, by the fraction-free Routh table. -/
def rightRoots (p : ZPoly) : ℕ :=
  (RouthHurwitz.Exact.run p).signChanges

/-- `N(-s)` without the factor it shares with `N(s)`. When `N(0) ≠ 0`, the product with `N` is even
and there are no roots on the imaginary axis. -/
def multiplier (N : ZPoly) : ZPoly :=
  let M := mirror N
  let g := DensePoly.gcd (ZPoly.toRatPoly N) (ZPoly.toRatPoly M)
  ZPoly.ratPolyPrimitivePart (ZPoly.toRatPoly M / g)

/-- A squarefree polynomial with the roots of the squarefree polynomial `core`, and zero. -/
def withZero (core : ZPoly) : ZPoly := if core.coeff 0 = 0 then core else DensePoly.shift 1 core

/-- Isolating intervals `(lower, upper]` for all real roots of a squarefree polynomial, in
increasing order. Neighbours may share an endpoint. -/
def isolate (c : ZPoly) : List DyadicInterval :=
  match ZPoly.isolateSturm? c with
  | some out => out.isolations.toList.map (·.interval)
  | none => []

/-- The sign just to the right of `x`, from at most `n` derivatives: the sign at `x` of the first
derivative that does not vanish there. -/
def signAfter (x : Dyadic) : ℕ → ZPoly → ℤ
  | 0, r => dyadicSign (r.evalDyadic x)
  | n + 1, r =>
    if dyadicSign (r.evalDyadic x) = 0 then signAfter x n (DensePoly.derivative r)
    else dyadicSign (r.evalDyadic x)

/-- Signs of `r` on the gaps that start at zero and are separated by the given roots. -/
def gapSigns (r : ZPoly) : Dyadic → List DyadicInterval → List ℤ
  | last, [] => [dyadicSign (r.evalDyadic (last + Dyadic.ofInt 1))]
  | _, I :: rest => signAfter I.lower r.natDegree r :: gapSigns r I.upper rest

/-- The half-turns made by the argument: each gap adds its sign times the drop of the real sign. -/
def index : List ℤ → List ℤ → ℤ
  | e :: es, a :: b :: rest => e * (a - b) + index es (b :: rest)
  | _, _ => 0

/-- All vectors of `n` signs. -/
def signVectors : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signVectors n).flatMap fun v => [1 :: v, -1 :: v]

/-- Where a sign of the real part is taken: at zero, at a positive root of the imaginary part, or at
infinity. -/
inductive Point where
  | zero
  | root (interval : DyadicInterval)
  | infinity

/-- The points where a sign is taken. There is one at infinity only in even degree. -/
def points (roots : List DyadicInterval) (even : Bool) : List Point :=
  .zero :: roots.map .root ++ if even then [.infinity] else []

/-- The inequality saying that the real part `constant + (ki - u kd) gain` is positive at a point.
At infinity this is its coefficient at `order`. -/
def positiveAt (constant gain core : ZPoly) (order : ℕ) (p : Point) : Inequality :=
  let slope := DensePoly.scale (-1) (DensePoly.shift 1 gain)
  match p with
  | .zero => .rational (constant.coeff 0) (gain.coeff 0) (slope.coeff 0)
  | .root I => atRoot ⟨core, I⟩ constant gain slope
  | .infinity => .rational (constant.coeff order) (gain.coeff order) (slope.coeff order)

/-- All ways to give signs to the inequalities that produce the target index. -/
def admissible (gaps : List ℤ) (positive : List Inequality) (even : Bool) (target : ℤ) :
    List (List Inequality) :=
  let signed := positive.map fun i => (i, i.scale (-1))
  ((signVectors positive.length).filter fun v =>
    index gaps (if even then v else v ++ [0]) == target).map fun v =>
      List.zipWith (fun e i => if e = 1 then i.1 else i.2) v signed

/-- The degree of the characteristic polynomial for generic gains. -/
def order (N D : ZPoly) : ℕ := max (D.natDegree + 1) (N.natDegree + 2)

/-- All `(ki, kd)` for which the loop with plant `N/D` and proportional gain `kp` is stable: those
that satisfy every inequality of at least one of the lists. A list may have no solution. -/
def regions (N D : ZPoly) (kp : ℚ) : List (List Inequality) :=
  let C := multiplier N
  let T := DensePoly.shift 1 (D * C)
  let gain := axisRe (N * C)
  let r := DensePoly.scale (kp.den : ℤ) (axisIm T) + DensePoly.scale kp.num gain
  let degree := order N D + C.natDegree
  if N.coeff 0 = 0 ∨ r.isZero ∨ (degree % 2 = 1 ∧ r.coeff (degree / 2) = 0) then []
  else
    let core := ZPoly.squareFreeCore r
    let roots := (isolate (withZero core)).filter fun I => 0 ≤ I.lower
    let even := degree % 2 == 0
    let positive := (points roots even).map
      (positiveAt (axisRe T) gain core (degree / 2))
    admissible (gapSigns r 0 roots) positive even (degree - 2 * rightRoots C)

end PIDStability
