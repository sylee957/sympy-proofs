module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import SympyProofs.Calculus.RischExpLogDecide.Programs.Expr

/-! Rational numbers over pairwise coprime bases, for their logarithms.

* **Bases.** The atoms `log b` for naturals `b ≥ 2` have pairwise coprime bases. A rational is a
  product of powers of them and of the rests of its numerator and its denominator, which are
  coprime to the bases (`ratFactors`).
* **Logarithms.** `log q` is `Σ k log n` over the factors, with `log(−1) = iπ` for `q < 0`
  (`canonLog`). `log n` for a natural `n ≥ 2` coprime to the bases, and `log(−1)`, are atoms.
* **Splitting.** A rest that shares a factor `g` with a base `b` splits the atom:
  `log b = log g + log(b / g)` (`splitBase`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

/-- The common denominator of rational numbers. -/
def commonDen (qs : List ℚ) : ℕ := qs.foldl (fun l q => Nat.lcm l q.den) 1

/-- `n = d^k m` with `d ∤ m`, as `(k, m)`, for `d ≥ 2`. -/
def divideOut (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % d = 0 ∧ n ≠ 0 then
      let (k, m) := divideOut d fuel (n / d)
      (k + 1, m)
    else (0, n)

/-- `n` divided by each base of `B` in turn as far as it goes: the exponents, and the rest. -/
def divideBases : List ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], n => ([], n)
  | b :: B, n =>
    let m := divideOut b n n
    let r := divideBases B m.2
    ((b, m.1) :: r.1, r.2)

/-- The bases of the atoms `log b` for naturals `b ≥ 2`. -/
def ratBases (A : List Expr) : List ℕ :=
  A.filterMap fun a =>
    match a with
    | .log (.rat q) =>
      if (q.num.natAbs : ℚ) = q ∧ 2 ≤ q.num.natAbs then some q.num.natAbs else none
    | _ => none

/-- A base `b` of `B` and a factor `g` of it, `1 < g < b`, that the rest of the numerator or of
the denominator of `q` after the bases shares with it. -/
def splitBase (B : List ℕ) (q : ℚ) : Option (ℕ × ℕ) :=
  let rn := (divideBases B q.num.natAbs).2
  let rd := (divideBases B q.den).2
  B.findSome? fun b =>
    let g := if 1 < Nat.gcd rn b then Nat.gcd rn b else Nat.gcd rd b
    if 1 < g ∧ g < b then some (b, g) else none

/-- The law that splits the atom `log b` at a factor `g`: `log b = log g + log (b / g)`. -/
def splitLaw (b g : ℕ) : Expr × Expr :=
  (.log (.rat b), .add (.log (.rat g)) (.log (.rat (b / g : ℕ))))

/-- The factors `nᵏ` of a rational `q ≠ 0` over the bases `B`, with integer `k`: the bases, and
the rests of the numerator and the denominator. Each `n ≥ 2` is a base or coprime to the bases,
and their product is `|q|`, as checked. -/
def ratFactors (B : List ℕ) (q : ℚ) : Option (List (ℕ × ℤ)) :=
  let n := divideBases B q.num.natAbs
  let d := divideBases B q.den
  let fs : List (ℕ × ℤ) := ((n.1.map fun f : ℕ × ℕ => (f.1, (f.2 : ℤ))) ++
    (d.1.map fun f : ℕ × ℕ => (f.1, -(f.2 : ℤ))) ++ [(n.2, 1), (d.2, -1)]).filter
    fun f => f.1 ≠ 1 ∧ f.2 ≠ 0
  if fs.all (fun f => 2 ≤ f.1 ∧ (f.1 ∈ B ∨ B.all fun b => Nat.gcd f.1 b = 1)) ∧
      (fs.map fun f => (f.1 : ℚ) ^ f.2).prod = |q| then some fs
  else none

/-- The canonical form of `log q` for a rational `q ≠ 0` over the bases `B`: `log(−1)`, and
`log n` for a natural `n ≥ 2` coprime to the bases, which are atoms, and `Σ k log n` over the
factors, with `log(−1)` added for `q < 0`, otherwise. -/
def canonLog (B : List ℕ) (q : ℚ) : Option Expr := do
  if q = -1 then return logNegOne
  let fs ← ratFactors B q
  if 0 < q ∧ fs = [(q.num.natAbs, 1)] then return .log (.rat q)
  let s := Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1)))
  return if q < 0 then Expr.addE s logNegOne else s

end SympyProofs.Calculus.RischExpLogDecide
