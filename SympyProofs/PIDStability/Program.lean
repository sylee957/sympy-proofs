import HexRealRootsTheory.Drivers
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

/-- `N(-s)` without the factor it shares with `N(s)`, by a gcd over the rationals. -/
def reducedMirror (N : ZPoly) : ZPoly :=
  let M := mirror N
  let g := DensePoly.gcd (ZPoly.toRatPoly N) (ZPoly.toRatPoly M)
  ZPoly.ratPolyPrimitivePart (ZPoly.toRatPoly M / g)

/-- `N(-s)` without the factor it shares with `N(s)`, and the number of its roots in the open right
half-plane. When `N(0) ≠ 0`, the product with `N` is even and there are no roots on the imaginary
axis.

The Routh table of `N` has a zero row exactly when there is a shared factor, and only then is a gcd
computed. Otherwise the right roots of `N(-s)` are the left roots of `N`, which are all roots that
the table does not count. -/
def multiplier (N : ZPoly) : ZPoly × ℕ :=
  let table := RouthHurwitz.Exact.run N
  if table.degenerate then
    let C := reducedMirror N
    (C, rightRoots C)
  else
    (ZPoly.normalizePrimitiveSign (ZPoly.primitivePart (mirror N)),
      N.natDegree - table.signChanges)

/-- Whether a Sturm chain ends with a constant. Then its first polynomial is squarefree. -/
def endsConstant (chain : Array ZPoly) : Bool :=
  match chain.toList.getLast? with
  | some p => p.size == 1
  | none => false

/-- A squarefree polynomial with the roots of `r`, and its Sturm chain. The chain of `r` itself
shows whether `r` is squarefree; only if it is not, repeated factors are removed. -/
def squareFreePart (r : ZPoly) : ZPoly × Array ZPoly :=
  let p := ZPoly.normalizePrimitiveSign (ZPoly.primitivePart r)
  let chain := ZPoly.sturmChain p
  if endsConstant chain then (p, chain)
  else
    let core := ZPoly.squareFreeCore r
    (core, ZPoly.sturmChain core)

/-- An exponent `k` with `|aᵢ| ≤ |aₙ| * 2 ^ (k * (n - i))` for all coefficients of `c`, from the bit
lengths of the coefficients. -/
def boundExponent (c : ZPoly) : ℕ :=
  (Finset.range c.natDegree).sup fun i =>
    let a := (c.coeff i).natAbs
    if a = 0 then 0 else (a.log2 + 1 - c.leadingCoeff.natAbs.log2) ⌈/⌉ (c.natDegree - i)

/-- An interval `(0, b]` that holds all positive roots of `c`, by Fujiwara's bound. -/
def positiveRange (c : ZPoly) : DyadicInterval where
  lower := 0
  upper := twoPow ((boundExponent c + 1 : ℕ) : ℤ)
  lt := by
    have h : (0 : ℝ) < 2 ^ ((boundExponent c + 1 : ℕ) : ℤ) := by positivity
    rw [← HexRealRootsTheory.toReal_lt_toReal_iff, HexRealRootsTheory.toReal_twoPow]
    simpa using h

/-- The number of halvings after which a part of `positiveRange c` holds at most one root. -/
def searchDepth (c : ZPoly) : ℕ := sepPrec c + (boundExponent c + 1)

/-- Intervals `(lower, upper]` inside `I` that hold one root each, in increasing order, after at
most `n` halvings. The numbers `low` and `high` are the sign variations of the Sturm chain at the
ends of `I`; their difference is the number of roots in `I`. Neighbours may share an endpoint. -/
def bisect (chain : Array ZPoly) : ℕ → DyadicInterval → ℕ → ℕ → List DyadicInterval
  | 0, I, low, high => if low ≤ high then [] else [I]
  | n + 1, I, low, high =>
    if low ≤ high then []
    else if low = high + 1 then [I]
    else
      let mid := variationsAt chain I.midpoint
      bisect chain n ⟨I.lower, I.midpoint, HexRealRootsTheory.lower_lt_midpoint I⟩ low mid ++
        bisect chain n ⟨I.midpoint, I.upper, HexRealRootsTheory.midpoint_lt_upper I⟩ mid high

/-- The sign just to the right of `x`, from at most `n` derivatives: the sign at `x` of the first
derivative that does not vanish there. -/
def signAfter (x : Dyadic) : ℕ → ZPoly → ℤ
  | 0, r => signAt r x.toRat
  | n + 1, r =>
    let s := signAt r x.toRat
    if s = 0 then signAfter x n (DensePoly.derivative r) else s

/-- Signs of `r` on the gaps that start at zero and are separated by the given roots. -/
def gapSigns (r : ZPoly) : Dyadic → List DyadicInterval → List ℤ
  | last, [] => [signAt r (last + Dyadic.ofInt 1).toRat]
  | _, I :: rest => signAfter I.lower r.natDegree r :: gapSigns r I.upper rest

/-- The half-turns made by the argument: each gap adds its sign times the drop of the real sign. -/
def index : List ℤ → List ℤ → ℤ
  | e :: es, a :: b :: rest => e * (a - b) + index es (b :: rest)
  | _, _ => 0

/-- The largest index that `roots` positive roots allow. -/
def maxIndex (roots : ℕ) (even : Bool) : ℤ := 2 * roots + if even then 2 else 1

/-- The coefficients of the `n` signs in `index gaps signs + before * signs[0]`, which is linear in
the signs: each sign is multiplied by the change of the gap sign at its point. -/
def weights : ℤ → List ℤ → ℕ → List ℤ
  | _, _, 0 => []
  | before, _, 1 => [-before]
  | before, [], n + 2 => -before :: weights 0 [] (n + 1)
  | before, e :: es, n + 2 => (e - before) :: weights e es (n + 1)

/-- All vectors of signs whose sum with the given weights is the target. A branch stops when the
weights that are left are too small to reach it. -/
def signSolutions : List ℤ → ℤ → List (List ℤ)
  | [], target => if target = 0 then [[]] else []
  | w :: ws, target =>
    if ws.foldl (fun s w => s + w.natAbs) w.natAbs < target.natAbs then []
    else (signSolutions ws (target - w)).map (1 :: ·) ++
      (signSolutions ws (target + w)).map (-1 :: ·)

/-- All vectors of `n` signs that produce the target index. In odd degree the last sign of the index
is zero and is not part of the vector. -/
def signVectors (gaps : List ℤ) (n : ℕ) (even : Bool) (target : ℤ) : List (List ℤ) :=
  signSolutions ((weights 0 gaps (if even then n else n + 1)).take n) target

/-- Where a sign of the real part is taken: at zero, at a positive root of the imaginary part, or at
infinity. -/
inductive Point where
  | zero
  | root (interval : DyadicInterval)
  | infinity

/-- The points where a sign is taken. There is one at infinity only in even degree. -/
def points (roots : List DyadicInterval) (even : Bool) : List Point :=
  .zero :: roots.map .root ++ if even then [.infinity] else []

/-- The inequality saying that `constant + gain ki + slope kd` is positive at a point. At infinity
this is its coefficient at `order`. The remainders by `core` are `reduced`. -/
def positiveAt (constant gain slope core : ZPoly)
    (reduced : Thunk (DensePoly ℚ × DensePoly ℚ × DensePoly ℚ)) (order : ℕ) : Point → Inequality
  | .zero => .rational (constant.coeff 0) (gain.coeff 0) (slope.coeff 0)
  | .root I => atRoot ⟨core, I⟩ constant gain slope reduced
  | .infinity => .rational (constant.coeff order) (gain.coeff order) (slope.coeff order)

/-- The inequalities saying that the real part `constant + (ki - u kd) gain` is positive at the
points. -/
def positives (constant gain core : ZPoly) (order : ℕ) (points : List Point) : List Inequality :=
  let slope := DensePoly.scale (-1) (DensePoly.shift 1 gain)
  points.map (positiveAt constant gain slope core (remainders core constant gain slope) order)

/-- All ways to give signs to the inequalities that produce the target index. -/
def admissible (gaps : List ℤ) (positive : List Inequality) (even : Bool) (target : ℤ) :
    List (List Inequality) :=
  let signed := positive.map fun i => (i, i.scale (-1))
  (signVectors gaps positive.length even target).map fun v =>
    List.zipWith (fun e i => if e = 1 then i.1 else i.2) v signed

/-- The degree of the characteristic polynomial for generic gains. -/
def order (N D : ZPoly) : ℕ := max (D.natDegree + 1) (N.natDegree + 2)

/-- All `(ki, kd)` for which the loop with plant `N/D` and proportional gain `kp` is stable: those
that satisfy every inequality of at least one of the lists. A list may have no solution.

If `r` has too few positive roots to reach the target index, there is no stable region. This is
tested before the roots are isolated: first with the bound on their number by Descartes' rule of
signs, then with their number, read from the Sturm chain. -/
def regions (N D : ZPoly) (kp : ℚ) : List (List Inequality) :=
  let (C, right) := multiplier N
  let T := DensePoly.shift 1 (D * C)
  let gain := axisRe (N * C)
  let r := DensePoly.scale (kp.den : ℤ) (axisIm T) + DensePoly.scale kp.num gain
  let degree := order N D + C.natDegree
  let even := degree % 2 == 0
  let target : ℤ := degree - 2 * right
  if N.coeff 0 = 0 ∨ r.isZero ∨ (degree % 2 = 1 ∧ r.coeff (degree / 2) = 0) then []
  else if maxIndex (descartesVar r) even < target then []
  else
    let (core, chain) := squareFreePart r
    let range := positiveRange core
    let low := variationsAt chain range.lower
    let high := variationsAt chain range.upper
    if maxIndex (low - high) even < target then []
    else
      let roots := bisect chain (searchDepth core) range low high
      let positive := positives (axisRe T) gain core (degree / 2) (points roots even)
      admissible (gapSigns r 0 roots) positive even target

end PIDStability
