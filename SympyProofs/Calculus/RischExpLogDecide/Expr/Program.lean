module

public import Mathlib.Data.Rat.Defs

/-! Integrands in SymPy's `str` syntax. The parser writes every input in the expressions of
`Expr`: `x`, rational numbers, `I`, `π`, `+`, `*`, `−`, `⁻¹`, integer powers, `exp` and `log`.

* `E` is `exp 1`, and `sqrt(f)` is `f**(1/2)`.
* `f**g` is `f ^ n` when `g` is a rational expression with an integer value `n`, `exp g` when
  `f` is `E`, and `exp(g · log f)` otherwise: the principal power, as in SymPy.
* Each named function is its exp or log form, as SymPy's `rewrite(exp)` and `rewrite(log)` give
  it: `sin`, `cos`, `tan`, `cot`, `sec`, `csc`, their hyperbolic forms, `atan`, `acot`, `atanh`,
  `acoth`, `asin`, `acos`, `asinh` and `acosh`.
* Floating-point numbers, other names and other characters are rejected with a reason. -/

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

/-- `q ^ k` for an integer `k`. -/
def ratPow (q : ℚ) (k : ℤ) : ℚ := if 0 ≤ k then q ^ k.toNat else (q ^ k.natAbs)⁻¹

/-- The value of an expression of rational numbers, `+ - * /` and integer powers. -/
def ratValue : Expr → Option ℚ
  | .rat q => some q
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

/-- `E`, the exponential of `1`. -/
def e1 : Expr := .exp (.rat 1)

/-- The power `b ** g`: `b ^ n` for a rational expression `g` with an integer value `n`,
`exp g` for `b = E`, and the principal power `exp(g · log b)` otherwise, with a rational `g`
written as one rational number. -/
def mkPow (b g : Expr) : Expr :=
  match g.ratValue with
  | some q => if q.den == 1 then .pow b q.num else general (.rat q)
  | none => general g
where
  /-- The power `b ** g` by its exponential. -/
  general (g : Expr) : Expr := if b == e1 then .exp g else .exp (.mul g (.log b))

/-- `sqrt(a)`, the principal square root. -/
def sqrt (a : Expr) : Expr := mkPow a (.rat (1 / 2))

/-- `(exp(I a) − exp(−I a), exp(I a) + exp(−I a))`, from which the trigonometric functions are
written. -/
def trigParts (a : Expr) : Expr × Expr :=
  let p := Expr.exp (.mul .I a)
  let m := Expr.exp (.neg (.mul .I a))
  (sub p m, .add p m)

/-- `(exp a − exp(−a), exp a + exp(−a))`, from which the hyperbolic functions are written. -/
def hypParts (a : Expr) : Expr × Expr :=
  let p := Expr.exp a
  let m := Expr.exp (.neg a)
  (sub p m, .add p m)

/-- `(I/2)(log(1 − I a) − log(1 + I a))`, the logarithmic form of `atan a`. -/
def atanForm (a : Expr) : Expr :=
  .mul (.mul .I (.rat (1 / 2)))
    (sub (.log (sub (.rat 1) (.mul .I a))) (.log (.add (.rat 1) (.mul .I a))))

/-- `(log(1 + a) − log(1 − a)) / 2`, the logarithmic form of `atanh a`. -/
def atanhForm (a : Expr) : Expr :=
  .mul (.rat (1 / 2)) (sub (.log (.add (.rat 1) a)) (.log (sub (.rat 1) a)))

/-- `log(I a + sqrt(1 − a²))`, from which `asin` and `acos` are written. -/
def asinLog (a : Expr) : Expr := .log (.add (.mul .I a) (sqrt (sub (.rat 1) (.pow a 2))))

/-- A named function of one argument in its exp or log form, as SymPy's `rewrite(exp)` and
`rewrite(log)` give it. -/
def ofFunction (name : String) (a : Expr) : Except String Expr :=
  match name with
  | "exp" => .ok (.exp a)
  | "log" | "ln" => .ok (.log a)
  | "sqrt" => .ok (sqrt a)
  | "sin" => .ok (div (trigParts a).1 (.mul (.rat 2) .I))
  | "cos" => .ok (.mul (.rat (1 / 2)) (trigParts a).2)
  | "tan" => .ok (div (trigParts a).1 (.mul .I (trigParts a).2))
  | "cot" => .ok (div (.mul .I (trigParts a).2) (trigParts a).1)
  | "sec" => .ok (div (.rat 2) (trigParts a).2)
  | "csc" => .ok (div (.mul (.rat 2) .I) (trigParts a).1)
  | "sinh" => .ok (.mul (.rat (1 / 2)) (hypParts a).1)
  | "cosh" => .ok (.mul (.rat (1 / 2)) (hypParts a).2)
  | "tanh" => .ok (div (hypParts a).1 (hypParts a).2)
  | "coth" => .ok (div (hypParts a).2 (hypParts a).1)
  | "sech" => .ok (div (.rat 2) (hypParts a).2)
  | "csch" => .ok (div (.rat 2) (hypParts a).1)
  | "atan" => .ok (atanForm a)
  | "acot" => .ok (atanForm (.inv a))
  | "atanh" => .ok (atanhForm a)
  | "acoth" => .ok (atanhForm (.inv a))
  | "asin" => .ok (.mul (.neg .I) (asinLog a))
  | "acos" => .ok (.add (.mul (.rat (1 / 2)) .pi) (.mul .I (asinLog a)))
  | "asinh" => .ok (.log (.add a (sqrt (.add (.pow a 2) (.rat 1)))))
  | "acosh" => .ok (.log (.add a (.mul (sqrt (.add a (.rat 1))) (sqrt (sub a (.rat 1))))))
  | _ => .error s!"the function {name}"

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
      if rest.head? == some '.' || rest.head? == some 'e' then .error "a floating-point number"
      else tokenize fuel rest (acc.push (.num (digitsValue ((c :: cs).takeWhile Char.isDigit))))
    else if c.isAlpha || c == '_' then
      let name := (c :: cs).takeWhile fun d => d.isAlphanum || d == '_'
      tokenize fuel ((c :: cs).dropWhile fun d => d.isAlphanum || d == '_')
        (acc.push (.ident (String.ofList name)))
    else if c == '*' && cs.head? == some '*' then tokenize fuel cs.tail (acc.push (.op "**"))
    else if "+-*/()".contains c then tokenize fuel cs (acc.push (.op c.toString))
    else .error s!"the character '{c}'"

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
      sumTail ts fuel (a.sub b) pos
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
      productTail ts fuel (a.div b) pos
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
      let (g, pos) ← parseUnary ts fuel (pos + 1)
      return (Expr.mkPow b g, pos)
    | _ => return (b, pos)

/-- A number, a name, a function applied to a parenthesized sum, or a parenthesized sum. -/
def parsePrimary (ts : Array Token) : ℕ → ℕ → Except String (Expr × ℕ)
  | 0, _ => .error "the expression is too deep"
  | fuel + 1, pos =>
    match ts[pos]? with
    | some (.num n) => .ok (.rat n, pos + 1)
    | some (.op "(") => do
      let (a, pos) ← parseSum ts fuel (pos + 1)
      if ts[pos]? == some (.op ")") then return (a, pos + 1) else .error "a missing ')'"
    | some (.ident name) =>
      if ts[pos + 1]? == some (.op "(") then do
        let (a, after) ← parseSum ts fuel (pos + 2)
        if ts[after]? != some (.op ")") then .error "a missing ')'" else
        return (← Expr.ofFunction name a, after + 1)
      else
        match name with
        | "x" => .ok (.x, pos + 1)
        | "I" => .ok (.I, pos + 1)
        | "pi" => .ok (.pi, pos + 1)
        | "E" => .ok (Expr.e1, pos + 1)
        | _ => .error s!"the symbol {name}"
    | _ => .error "an unexpected token"

end

/-- Parse an integrand in SymPy's syntax. -/
def Expr.parse (s : String) : Except String Expr := do
  let ts ← tokenize (s.length + 1) s.toList #[]
  let (e, pos) ← parseSum ts (8 * ts.size + 16) 0
  if pos == ts.size then return e else .error "unexpected trailing input"

end SympyProofs.Calculus.RischExpLogDecide
