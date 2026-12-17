module

public import Mathlib.Data.Rat.Defs

/-! Expressions in one variable `x`.

* `evalBy` evaluates an expression in any field, given the values of its leaves. The rational
  value, the coordinates in a number field, and the elements of the constant field and of a tower
  are all read by it.
* `replace` rewrites an expression from the leaves up. Putting a point in for `x` and rewriting
  by laws are instances. Sums, products and powers are written without trivial parts.
* `subs` and `nodes` list the subexpressions, innermost first. The keys, the candidates for atoms
  and the generators of a tower are filters of these lists.
* `pairIPi` pairs `I · π` as `log(−1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

/-- An expression in `x`. -/
inductive Expr
  /-- The variable. -/
  | x
  /-- A rational number. -/
  | rat (q : ℚ)
  /-- The imaginary unit. -/
  | I
  /-- `π`. -/
  | pi
  /-- A sum. -/
  | add (a b : Expr)
  /-- A product. -/
  | mul (a b : Expr)
  /-- A negation. -/
  | neg (a : Expr)
  /-- An inverse. -/
  | inv (a : Expr)
  /-- A power with an integer exponent. -/
  | pow (a : Expr) (k : ℤ)
  /-- An exponential. -/
  | exp (a : Expr)
  /-- The principal logarithm. -/
  | log (a : Expr)
  deriving DecidableEq, Inhabited

namespace Expr

/-- A difference. -/
def sub (a b : Expr) : Expr := .add a (.neg b)

/-- A quotient. -/
def div (a b : Expr) : Expr := .mul a (.inv b)

/-- Whether the expression depends on `x`. -/
def hasX : Expr → Bool
  | .x => true
  | .add a b | .mul a b => a.hasX || b.hasX
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.hasX
  | _ => false

/-- The operations in which an expression is evaluated. -/
structure Ops (R : Type) where
  /-- A rational number. -/
  rat : ℚ → R
  /-- The sum. -/
  add : R → R → R
  /-- The product. -/
  mul : R → R → R
  /-- The negation. -/
  neg : R → R
  /-- The inverse. -/
  inv : R → R
  /-- An integer power. -/
  pow : R → ℤ → R
  /-- Whether a value is `0`. -/
  isZero : R → Bool

/-- The value of an expression, with the values of `x`, `I`, `π`, the exponentials and the
logarithms from `leaf`; `none` when one has none, and for a division by `0`. -/
def evalBy {R : Type} (o : Ops R) (leaf : Expr → Option R) : Expr → Option R
  | .rat q => some (o.rat q)
  | .add a b => do return o.add (← a.evalBy o leaf) (← b.evalBy o leaf)
  | .mul a b => do return o.mul (← a.evalBy o leaf) (← b.evalBy o leaf)
  | .neg a => do return o.neg (← a.evalBy o leaf)
  | .inv a => do
    let v ← a.evalBy o leaf
    if o.isZero v then none else some (o.inv v)
  | .pow a k => do
    let v ← a.evalBy o leaf
    if o.isZero v && k < 0 then none else some (o.pow v k)
  | e => leaf e

/-- The rational numbers. -/
def ratOps : Ops ℚ := ⟨id, (· + ·), (· * ·), (- ·), (·⁻¹), (· ^ ·), (· == 0)⟩

/-- The value of an expression of rational numbers, `+ - * /` and integer powers. -/
def ratValue : Expr → Option ℚ := evalBy ratOps fun _ => none

/-- A rational number in SymPy's syntax. -/
def ratStr (q : ℚ) : String :=
  if q.den == 1 then (if q < 0 then s!"({q.num})" else toString q.num)
  else s!"({q.num}/{q.den})"

/-- The expression in SymPy's syntax. -/
def toStr : Expr → String
  | .x => "x"
  | .rat q => ratStr q
  | .I => "I"
  | .pi => "pi"
  | .add a (.neg b) => s!"({a.toStr} - {b.toStr})"
  | .add a b => s!"({a.toStr} + {b.toStr})"
  | .mul a (.inv b) => s!"({a.toStr} / {b.toStr})"
  | .mul a b => s!"({a.toStr} * {b.toStr})"
  | .neg a => s!"(-{a.toStr})"
  | .inv a => s!"(1 / {a.toStr})"
  | .pow a k => s!"{a.toStr}**({k})"
  | .exp a => s!"exp({a.toStr})"
  | .log a => s!"log({a.toStr})"

/-- Whether `I` occurs. -/
def hasI : Expr → Bool
  | .I => true
  | .add a b | .mul a b => a.hasI || b.hasI
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.hasI
  | _ => false

/-- Whether `e` is an algebraic number by its form: rationals, `I`, `+ - * /`, integer powers and
radicals `exp(q · log a)`. -/
def isAlg : Expr → Bool
  | .rat _ | .I => true
  | .add a b | .mul a b => a.isAlg && b.isAlg
  | .neg a | .inv a | .pow a _ => a.isAlg
  | .exp (.mul (.rat _) (.log a)) => a.isAlg
  | _ => false

/-- Whether `e` is an algebraic key: `I`, or a radical `exp(q · log a)` of an algebraic `a`. -/
def isKey : Expr → Bool
  | .I => true
  | .exp (.mul (.rat _) (.log a)) => a.isAlg
  | _ => false

/-- `e` and the expressions in it, innermost first. -/
def subs : Expr → List Expr
  | .add a b => a.subs ++ b.subs ++ [.add a b]
  | .mul a b => a.subs ++ b.subs ++ [.mul a b]
  | .neg a => a.subs ++ [.neg a]
  | .inv a => a.subs ++ [.inv a]
  | .pow a k => a.subs ++ [.pow a k]
  | .exp a => a.subs ++ [.exp a]
  | .log a => a.subs ++ [.log a]
  | e => [e]

/-- The expressions in `e` that its constants are read from, innermost first: an algebraic key is
taken whole, and a radical `exp(q · log a)` with what is in `a`, without `log a`. -/
def nodes (e : Expr) : List Expr :=
  if e.isKey then [e] else
  match e with
  | .add a b | .mul a b => a.nodes ++ b.nodes
  | .neg a | .inv a | .pow a _ => a.nodes
  | .exp (.mul (.rat q) (.log a)) => a.nodes ++ [.exp (.mul (.rat q) (.log a))]
  | .exp a => a.nodes ++ [.exp a]
  | .log a => a.nodes ++ [.log a]
  | e => [e]

/-- Whether an expression is an exponential. -/
def isExp : Expr → Bool
  | .exp _ => true
  | _ => false

/-- Whether an expression is an exponential or a logarithm. -/
def isGen : Expr → Bool
  | .exp _ | .log _ => true
  | _ => false

/-- The argument of an exponential or a logarithm. -/
def arg : Expr → Expr
  | .exp a | .log a => a
  | e => e

/-- `e` with every subexpression that `f` replaces put in, outermost first. -/
def replace (f : Expr → Option Expr) (e : Expr) : Expr :=
  match f e with
  | some r => r
  | none =>
    match e with
    | .add a b => .add (replace f a) (replace f b)
    | .mul a b => .mul (replace f a) (replace f b)
    | .neg a => .neg (replace f a)
    | .inv a => .inv (replace f a)
    | .pow a k => .pow (replace f a) k
    | .exp a => .exp (replace f a)
    | .log a => .log (replace f a)
    | e => e

/-- `e` with the rational `q` put in for `x`: a constant with the value of `e` at `q`. -/
def atPoint (q : ℚ) : Expr → Expr := replace fun e => if e = .x then some (.rat q) else none

/-- `e` rewritten by the laws `ls`, in order. -/
def rewrite (ls : List (Expr × Expr)) (e : Expr) : Expr :=
  ls.foldl (fun e l => replace (fun a => if a = l.1 then some l.2 else none) e) e

/-- `e` rewritten by the laws `ls` of its constants, all at once. The algebraic keys without a law
are kept. -/
def rewriteC (ls : List (Expr × Expr)) : Expr → Expr :=
  replace fun e => match ls.find? fun l => l.1 = e with
    | some l => some l.2
    | none => if e.isKey then some e else none

/-- `a + b`, without a summand `0`. -/
def addE (a b : Expr) : Expr :=
  if a = .rat 0 then b else if b = .rat 0 then a else .add a b

/-- `a * b`, without a factor `1`. -/
def mulE (a b : Expr) : Expr :=
  if a = .rat 1 then b else if b = .rat 1 then a else .mul a b

/-- `q · a`, as `0` for `q = 0` and `a` for `q = 1`, with a rational factor of `a` taken in. -/
def scaleE (q : ℚ) (a : Expr) : Expr :=
  if q = 0 then .rat 0 else if q = 1 then a else
  match a with
  | .rat r => .rat (q * r)
  | .mul (.rat r) b => if q * r = 1 then b else .mul (.rat (q * r)) b
  | a => .mul (.rat q) a

/-- `a ^ k`, as `1` for `k = 0` and `a` for `k = 1`. -/
def powE (a : Expr) (k : ℤ) : Expr :=
  if k = 0 then .rat 1 else if k = 1 then a else .pow a k

/-- The sum of a list. -/
def sumE (es : List Expr) : Expr := es.foldr addE (.rat 0)

/-- `Πᵢ fᵢ^{kᵢ}`. -/
def prodPow (fs : List (Expr × ℤ)) : Expr :=
  fs.foldr (fun f acc => mulE (powE f.1 f.2) acc) (.rat 1)

end Expr

/-- `log(−1) = iπ`, the atom of the logarithms of negative numbers. -/
def logNegOne : Expr := .log (.rat (-1))

namespace Expr

/-- `e` as `r · Iᵃ · πᵇ`, collected through products, powers, inverses and negations: `r`, `a`
and `b`. Below a sum, an exponential or a logarithm the factors are paired by `pairIPi`. -/
def collectIPi : Expr → Expr × ℤ × ℤ
  | .I => (.rat 1, 1, 0)
  | .pi => (.rat 1, 0, 1)
  | .mul a b =>
    let A := a.collectIPi
    let B := b.collectIPi
    (mulE A.1 B.1, A.2.1 + B.2.1, A.2.2 + B.2.2)
  | .pow a k =>
    let A := a.collectIPi
    (if A.1 = .rat 1 then .rat 1 else .pow A.1 k, A.2.1 * k, A.2.2 * k)
  | .inv a =>
    let A := a.collectIPi
    (.inv A.1, -A.2.1, -A.2.2)
  | .neg a =>
    let A := a.collectIPi
    (.neg A.1, A.2.1, A.2.2)
  | .add a b => (.add (pairOf a.collectIPi) (pairOf b.collectIPi), 0, 0)
  | .exp a => (.exp (pairOf a.collectIPi), 0, 0)
  | .log a => (.log (pairOf a.collectIPi), 0, 0)
  | e => (e, 0, 0)
where
  /-- `r · Iᵃ · πᵇ` with `iπ = log(−1)`: `±r · log(−1)ᵇ` when `a − b` is even, since
  `I^{2j} = (−1)ʲ`; `r · πᵇ` when `a = 0`; and `r · I^{a − b} · log(−1)ᵇ` otherwise. -/
  pairOf (c : Expr × ℤ × ℤ) : Expr :=
    if (c.2.1 - c.2.2) % 2 = 0 then
      mulE (scaleE (if (c.2.1 - c.2.2) / 2 % 2 = 0 then 1 else -1) c.1) (powE logNegOne c.2.2)
    else if c.2.1 = 0 then mulE c.1 (powE .pi c.2.2)
    else mulE (mulE c.1 (powE .I (c.2.1 - c.2.2))) (powE logNegOne c.2.2)

/-- `I` and `π` paired in every product as `log(−1) = iπ` when `e` has an `I`: `r · Iᵃ · πᵇ`
is `±r · log(−1)ᵇ` when `a − b` is even, so `I · π` and `π²` leave no `I`. Without an `I`, `π`
stays. -/
def pairIPi (e : Expr) : Expr := if e.hasI then collectIPi.pairOf e.collectIPi else e

end Expr

end SympyProofs.Calculus.RischExpLogDecide
