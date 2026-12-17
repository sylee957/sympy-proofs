module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Algebraic
public import SympyProofs.Calculus.RischExpLogDecide.Programs.Rational
public import SympyProofs.Calculus.RischExpLog.Programs.Linear

/-! The algebraic keys of an integrand, `I` and the radicals `exp(q · log a)` of algebraic numbers
`a`, written in one.

* **Radicals of rationals** are written over pairwise coprime bases and `−1`, in one radical
  `n ^ (1/L)` for each base `n` (`ratLaws`), as `√6 · √8 = √3 · (√2)⁴`.
* **One key.** Then all the keys are written in one key `α`, an algebraic integer, with the
  coordinates that Hex finds in the powers of a primitive element (`laws`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

namespace Expr.Keys

/-- The generator of a key: `a ^ (1/n)` for the radical `a ^ (m/n)`, and `I`. -/
def generator : Expr → Expr
  | .exp (.mul (.rat q) (.log a)) => radicalKey a q.den
  | e => e

/-- A bound on the degree of an algebraic number: the product of the indices of its radicals, with
`φ(2n)` for `(−1)^(1/n)`. -/
def degreeBound : Expr → ℕ
  | .I => 2
  | .add a b | .mul a b => degreeBound a * degreeBound b
  | .neg a | .inv a | .pow a _ => degreeBound a
  | .exp (.mul (.rat q) (.log a)) =>
    if a.ratValue = some (-1) then Nat.totient (2 * q.den) else q.den * degreeBound a
  | _ => 1

/-- The primitive element `θ` of `F` as a rational combination of the generators `gs`. -/
def primitive (F : NumField) (gs : List Expr) : Expr :=
  let cs := gs.map fun g => ((F.find g).getD 0).coeffs
  let rows := (List.range F.gen.p.natDegree).map fun i =>
    (F.gen.toQAdjoin.coeffs :: cs).map fun c => c.coeff i
  match solveRows rows (gs.length + 1) [1] with
  | some a => sumE ((gs.zip (a.drop 1)).map fun p => scaleE (-p.2) p.1)
  | none => .rat 0

/-- `Σᵢ cᵢ (a / l)ⁱ`. -/
def polyAt (c : Hex.DensePoly ℚ) (l : ℚ) (a : Expr) : Expr :=
  sumE ((List.range c.size).map fun i => scaleE (c.coeff i / l ^ i) (powE a i))

/-- The laws that write the algebraic keys `ks` in one key `α`. Hex finds a primitive element `θ`
of their field, with their coordinates in the powers of `θ`, and `α = l θ` for the leading
coefficient `l` of the minimal polynomial of `θ`, so that `α` is an algebraic integer, with the
sign that puts `α` in the right half-plane. `α` is a key already, or the key `exp(1 · log(l θ))`. -/
def laws (ks : List Expr) : Option (List (Expr × Expr)) :=
  let gs := (ks.map generator).dedup
  let F := NumField.ofKeys gs.toArray
  let θ := primitive F gs
  if F.gen.isZero || θ.coords F != some F.gen.toQAdjoin then none else
  let l : ℚ := F.gen.p.leadingCoeff
  let l := if (F.gen.approx 64).re.toRat < 0 then -l else l
  if l = 0 then none else
  let α := if l = 1 ∧ θ.isKey then θ else radicalKey (scaleE l θ) 1
  ks.mapM fun k => (k.coords F).map fun c => (k, polyAt c.coeffs l α)

/-- `n` joined to the pairwise coprime numbers `B`, with shared factors split off. -/
def insertBase : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, B => B
  | fuel + 1, n, B =>
    if n ≤ 1 ∨ B.contains n then B else
    match B.find? fun b => Nat.gcd n b ≠ 1 with
    | none => B ++ [n]
    | some b =>
      let g := Nat.gcd n b
      [g, n / g, b / g].foldl (fun B m => insertBase fuel m B) (B.erase b)

/-- The exponent and the base of a radical `r ^ q` of a rational, with `I` as `(−1)^(1/2)`. -/
def ratRadical : Expr → Option (ℚ × ℚ)
  | .I => some (1 / 2, -1)
  | .exp (.mul (.rat q) (.log a)) => a.ratValue.map fun r => (q, r)
  | _ => none

/-- The factors `nᵏ` of `r ^ q` with rational `k`: `−1` for `r < 0`, and the bases `B`. -/
def radicalFactors (B : List ℕ) (q r : ℚ) : Option (List (ℚ × ℚ)) :=
  if r = 0 then none else
  (ratFactors B r).map fun fs =>
    (if r < 0 then [((-1 : ℚ), q)] else []) ++ fs.map fun f => ((f.1 : ℚ), f.2 * q)

/-- `n ^ (1/L)`, as `n` for `L = 1`, and as `I` for `(−1)^(1/2)`. -/
def baseRadical (n : ℚ) (L : ℕ) : Expr :=
  if L = 1 then .rat n else if n = -1 ∧ L = 2 then .I else radicalKey (.rat n) L

/-- The common index of the radicals of `n` among the factors `fs`. -/
def baseIndex (fs : List (ℚ × ℚ)) (n : ℚ) : ℕ := commonDen ((fs.filter fun f => f.1 = n).map (·.2))

/-- The laws that write the radicals of rationals among the keys `ks` in powers of one radical
`n ^ (1/L)` for each base `n`, of pairwise coprime bases and `−1`, as `√6 · √8 = √3 · (√2)⁴`.
Those that are so already have none, and so has a single radical of a negative rational, which
has a smaller degree as it is. -/
def ratLaws (ks : List Expr) : List (Expr × Expr) :=
  let rs := ks.filterMap ratRadical
  if ks.length = 1 ∧ rs.any (fun p => p.2 < 0 ∧ p.2.den = 1) then [] else
  let B := rs.foldl (fun B p => insertBase 64 p.2.den (insertBase 64 p.2.num.natAbs B)) []
  let all := rs.flatMap fun p => (radicalFactors B p.1 p.2).getD []
  (ks.filterMap fun k => do
    let (q, r) ← ratRadical k
    let fs ← radicalFactors B q r
    if fs.any fun f => (f.2 * baseIndex all f.1).den ≠ 1 then none else
    some (k, prodPow (fs.map fun f =>
      (baseRadical f.1 (baseIndex all f.1), (f.2 * baseIndex all f.1 : ℚ).num)))).filter
    fun l => l.2 ≠ l.1

end Expr.Keys

end SympyProofs.Calculus.RischExpLogDecide
