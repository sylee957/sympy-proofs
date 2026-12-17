module

public import SympyProofs.Calculus.RischExpLogDecide.Expr.Program

/-! Constants as expressions: which have the form of an algebraic number, sums, products and powers
without trivial parts, the rewriting of an expression by laws, and `I · π` paired as `log(−1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

namespace Expr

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

/-- `e` with every occurrence of `l` replaced by `r`, outermost first. -/
def subst (l r : Expr) (e : Expr) : Expr :=
  if e = l then r else
  match e with
  | .add a b => .add (subst l r a) (subst l r b)
  | .mul a b => .mul (subst l r a) (subst l r b)
  | .neg a => .neg (subst l r a)
  | .inv a => .inv (subst l r a)
  | .pow a k => .pow (subst l r a) k
  | .exp a => .exp (subst l r a)
  | .log a => .log (subst l r a)
  | e => e

/-- `e` rewritten by the laws `ls`, in order. -/
def rewrite (ls : List (Expr × Expr)) (e : Expr) : Expr :=
  ls.foldl (fun e l => subst l.1 l.2 e) e

/-- `e` rewritten by the laws `ls` of its constants, all at once and outermost first. The algebraic
keys without a law are kept. -/
def rewriteC (ls : List (Expr × Expr)) (e : Expr) : Expr :=
  match ls.find? fun l => l.1 = e with
  | some l => l.2
  | none =>
    if e.isKey then e else
    match e with
    | .add a b => .add (rewriteC ls a) (rewriteC ls b)
    | .mul a b => .mul (rewriteC ls a) (rewriteC ls b)
    | .neg a => .neg (rewriteC ls a)
    | .inv a => .inv (rewriteC ls a)
    | .pow a k => .pow (rewriteC ls a) k
    | .exp a => .exp (rewriteC ls a)
    | .log a => .log (rewriteC ls a)
    | e => e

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
