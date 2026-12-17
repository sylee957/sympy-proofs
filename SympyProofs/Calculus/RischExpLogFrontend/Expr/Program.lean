module

public import Mathlib.Data.Rat.Defs

/-! Integrands in SymPy's syntax: the variable `x`, natural numbers, `I`, `pi` and `E`, the
operations `+ - * /`, `**` with a constant rational exponent, and `exp` and `log` (or `ln`).
A fractional power is the principal power `a ** q = exp(q log a)`, as in SymPy. Other names,
floating-point numbers and other exponents are rejected with a reason.

The constants pass of `Atoms/` replaces the constants other than rational numbers by atoms, and
a rule of `Tower/` rewrites a generator that depends on those below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

/-- An expression in `x`. -/
inductive Expr
  /-- The variable. -/
  | x
  /-- A natural number. -/
  | num (n : ℕ)
  /-- The constant atom `i`, after the constants pass. -/
  | atom (i : ℕ)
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
  /-- A logarithm. -/
  | log (a : Expr)
  /-- The free constant `cₖ` of the `k`-th rewritten logarithm: the difference of the logarithm
  and its rewriting, which is constant on each interval. -/
  | free (k : ℕ)
  deriving DecidableEq, Inhabited

namespace Expr

/-- Whether the expression depends on `x`. -/
def hasX : Expr → Bool
  | .x => true
  | .add a b | .mul a b => a.hasX || b.hasX
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.hasX
  | _ => false

/-- `q ^ k` for an integer `k`. -/
def ratPow (q : ℚ) (k : ℤ) : ℚ := if 0 ≤ k then q ^ k.toNat else (q ^ k.natAbs)⁻¹

/-- The value of an expression of numbers, `+ - * /` and integer powers. -/
def ratValue : Expr → Option ℚ
  | .num n => some n
  | .add a b => do return (← a.ratValue) + (← b.ratValue)
  | .mul a b => do return (← a.ratValue) * (← b.ratValue)
  | .neg a => do return -(← a.ratValue)
  | .inv a => do
    let v ← a.ratValue
    if v == 0 then none else some v⁻¹
  | .pow a k => do
    let v ← a.ratValue
    if v == 0 && k < 0 then none else some (ratPow v k)
  | _ => none

/-- The expression in SymPy's syntax, with atoms as `γᵢ`. -/
def toStr : Expr → String
  | .x => "x"
  | .num n => toString n
  | .atom i => s!"γ{i}"
  | .free k => s!"c{k}"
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

end Expr

/-- A token of SymPy's syntax. -/
inductive Token
  /-- A natural number. -/
  | num (n : ℕ)
  /-- A name. -/
  | ident (s : String)
  /-- One of `+ - * / ** ( )`. -/
  | op (s : String)
  deriving BEq, Inhabited

/-- The value of decimal digits. -/
def digitsValue (ds : List Char) : ℕ := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

/-- The tokens of `cs`, for `fuel` at least its length. -/
def tokenize : ℕ → List Char → Array Token → Except String (Array Token)
  | _, [], acc => .ok acc
  | 0, _ :: _, _ => .error "the input is too long"
  | fuel + 1, c :: cs, acc =>
    if c == ' ' then tokenize fuel cs acc
    else if c.isDigit then
      let rest := (c :: cs).dropWhile Char.isDigit
      if rest.head? == some '.' then .error "a floating-point number"
      else tokenize fuel rest (acc.push (.num (digitsValue ((c :: cs).takeWhile Char.isDigit))))
    else if c.isAlpha || c == '_' then
      let name := (c :: cs).takeWhile fun d => d.isAlphanum || d == '_'
      tokenize fuel ((c :: cs).dropWhile fun d => d.isAlphanum || d == '_')
        (acc.push (.ident (String.ofList name)))
    else if c == '*' && cs.head? == some '*' then tokenize fuel cs.tail (acc.push (.op "**"))
    else if "+-*/()".contains c then tokenize fuel cs (acc.push (.op c.toString))
    else .error s!"the character '{c}'"

/-- The rational number `q` as an expression. -/
def Expr.ofRat (q : ℚ) : Expr :=
  let n : Expr := .num q.num.natAbs
  let n := if q.den == 1 then n else .mul n (.inv (.num q.den))
  if q < 0 then .neg n else n

/-- The power `b ** e`, for a constant rational exponent `e`: an integer power, and otherwise the
principal power `exp(e log b)`, as in SymPy. -/
def mkPow (b e : Expr) : Except String Expr :=
  if e.hasX then .error "a symbolic exponent" else
  match e.ratValue with
  | some q =>
    if q.den == 1 then .ok (.pow b q.num) else .ok (.exp (.mul (Expr.ofRat q) (.log b)))
  | none => .error "a transcendental exponent"

mutual

/-- A sum of products, from position `pos`. -/
def parseSum (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos => do
    let (a, pos) ← parseProduct ts fuel pos
    sumTail ts fuel a pos

/-- The remaining terms of a sum after `a`. -/
def sumTail (ts : Array Token) : ℕ → Expr → ℕ → Except String (Expr × ℕ)
  | 0, _, _ => .error "the expression is too deep"
  | fuel + 1, a, pos =>
    match ts[pos]? with
    | some (.op "+") => do
      let (b, pos) ← parseProduct ts fuel (pos + 1)
      sumTail ts fuel (.add a b) pos
    | some (.op "-") => do
      let (b, pos) ← parseProduct ts fuel (pos + 1)
      sumTail ts fuel (.add a (.neg b)) pos
    | _ => .ok (a, pos)

/-- A product of signed powers, from position `pos`. -/
def parseProduct (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos => do
    let (a, pos) ← parseUnary ts fuel pos
    productTail ts fuel a pos

/-- The remaining factors of a product after `a`. -/
def productTail (ts : Array Token) : ℕ → Expr → ℕ → Except String (Expr × ℕ)
  | 0, _, _ => .error "the expression is too deep"
  | fuel + 1, a, pos =>
    match ts[pos]? with
    | some (.op "*") => do
      let (b, pos) ← parseUnary ts fuel (pos + 1)
      productTail ts fuel (.mul a b) pos
    | some (.op "/") => do
      let (b, pos) ← parseUnary ts fuel (pos + 1)
      productTail ts fuel (.mul a (.inv b)) pos
    | _ => .ok (a, pos)

/-- A signed power, from position `pos`; as in Python, `-a**b` is `-(a**b)`. -/
def parseUnary (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos =>
    match ts[pos]? with
    | some (.op "-") => do
      let (a, pos) ← parseUnary ts fuel (pos + 1)
      return (.neg a, pos)
    | some (.op "+") => parseUnary ts fuel (pos + 1)
    | _ => parsePower ts fuel pos

/-- A primary with an optional exponent, which binds to the right. -/
def parsePower (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos => do
    let (b, pos) ← parsePrimary ts fuel pos
    match ts[pos]? with
    | some (.op "**") => do
      let (e, pos) ← parseUnary ts fuel (pos + 1)
      return (← mkPow b e, pos)
    | _ => return (b, pos)

/-- A number, a name, a function applied to a parenthesized sum, or a parenthesized sum. -/
def parsePrimary (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos =>
    match ts[pos]? with
    | some (.num n) => .ok (.num n, pos + 1)
    | some (.op "(") => do
      let (a, pos) ← parseSum ts fuel (pos + 1)
      if ts[pos]? == some (.op ")") then return (a, pos + 1) else .error "a missing ')'"
    | some (.ident name) =>
      if ts[pos + 1]? == some (.op "(") then do
        let (a, after) ← parseSum ts fuel (pos + 2)
        if ts[after]? != some (.op ")") then .error "a missing ')'" else
        match name with
        | "exp" => return (.exp a, after + 1)
        | "log" | "ln" => return (.log a, after + 1)
        | _ => .error s!"the function {name}"
      else
        match name with
        | "x" => .ok (.x, pos + 1)
        | "I" => .ok (.I, pos + 1)
        | "pi" => .ok (.pi, pos + 1)
        | "E" => .ok (.exp (.num 1), pos + 1)
        | _ => .error s!"the symbol {name}"
    | _ => .error "an unexpected token"

end

/-- One more than the largest index of a free constant in the expression, `0` for none. -/
def Expr.nextFree : Expr → ℕ
  | .free k => k + 1
  | .add a b | .mul a b => max a.nextFree b.nextFree
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.nextFree
  | _ => 0

/-- Whether no atom occurs, as in the parser's expressions. -/
def Expr.atomFree : Expr → Bool
  | .atom _ => false
  | .add a b | .mul a b => a.atomFree && b.atomFree
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.atomFree
  | _ => true

/-- Whether `I` occurs. -/
def Expr.hasI : Expr → Bool
  | .I => true
  | .add a b | .mul a b => a.hasI || b.hasI
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.hasI
  | _ => false

/-- A rule `(kind, argument) ↦ value` that replaces a generator, in the parsed integrand. -/
abbrev Rule := (Bool × Expr) × Expr

/-- The expression with the generator of `r` replaced, inside out. -/
def Expr.rewrite (r : Rule) : Expr → Expr
  | .exp a =>
    let a := a.rewrite r
    if r.1 == (true, a) then r.2 else .exp a
  | .log a =>
    let a := a.rewrite r
    if r.1 == (false, a) then r.2 else .log a
  | .add a b => .add (a.rewrite r) (b.rewrite r)
  | .mul a b => .mul (a.rewrite r) (b.rewrite r)
  | .neg a => .neg (a.rewrite r)
  | .inv a => .inv (a.rewrite r)
  | .pow a k => .pow (a.rewrite r) k
  | e => e

/-- Parse an integrand in SymPy's syntax. -/
def Expr.parse (s : String) : Except String Expr := do
  let ts ← tokenize (s.length + 1) s.toList #[]
  let (e, pos) ← parseSum ts (8 * ts.size + 16) 0
  if pos == ts.size then return e else .error "unexpected trailing input"

end SympyProofs.Calculus.RischExpLogFrontend
