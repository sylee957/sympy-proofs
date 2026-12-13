module

public import SympyProofs.Calculus.RischExpLogFrontend.Expr.Program

/-! The constants of an integrand as atoms, for the constant field `ℚ(γ₁, …, γₘ)`.

* **Atoms.** The constants beyond `ℚ` become atoms. These are `e^{1/L}` for the exponentials of
  rational numbers, with `L` their common denominator from a first pass, and `exp q` for a
  rational `q` whose denominator does not divide `L`; `log p` for the primes of a rational
  logarithm, and `iπ = log(−1)` for a negative one; in a product, `Iᵃ πᵇ` as `iᵃ⁻ᵇ (iπ)ᵇ`, with
  `π` an atom when `I` does not occur; and `exp c` and `log c` for the other constants `c`. The
  transcendental atoms are taken to be algebraically independent over `ℚ`, as Schanuel's
  conjecture says, and a remaining `I` is algebraic.
* **The constant field.** `ℚ(γ₁, …, γₘ)` for `m` transcendental atoms, which is `ℚ` with no
  atoms. An integrand with `I` is out of scope. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

/-- A constant beyond `ℚ`. -/
inductive Atom
  /-- `e^{1/L}`. -/
  | ePow (L : ℕ)
  /-- `log p`, for a prime `p`. -/
  | logPrime (p : ℕ)
  /-- `iπ = log(−1)`. -/
  | iPi
  /-- `π`, when `I` does not occur. -/
  | pi
  /-- `exp c`, for a constant `c` that is not rational. -/
  | expOf (c : Expr)
  /-- `log c`, for a constant `c` that is not a rational multiple of a power of `e`. -/
  | logOf (c : Expr)
  /-- The imaginary unit, algebraic over `ℚ`. -/
  | I
  /-- The free constant `cₖ` of a rewritten logarithm. -/
  | free (k : ℕ)
  deriving DecidableEq, Inhabited

/-- The atom in SymPy's syntax. -/
def Atom.name : Atom → String
  | .ePow 1 => "E"
  | .ePow L => s!"exp(1/{L})"
  | .logPrime p => s!"log({p})"
  | .iPi => "I*pi"
  | .pi => "pi"
  | .expOf c => s!"exp({c.toStr})"
  | .logOf c => s!"log({c.toStr})"
  | .I => "I"
  | .free k => s!"c{k}"

/-- The atom as an expression in SymPy's syntax. -/
def Atom.toExpr : Atom → Expr
  | .ePow L => .exp (Expr.ofRat (1 / (L : ℚ)))
  | .logPrime p => .log (.num p)
  | .iPi => .log (.neg (.num 1))
  | .pi => .pi
  | .expOf c => .exp c
  | .logOf c => .log c
  | .I => .I
  | .free k => .free k

/-- `e · Iᵃ · πᵇ` as `e · iᵃ⁻ᵇ · (iπ)ᵇ`, with `iπ = log(−1)` and one `I` left when `a − b` is
odd. -/
def finishIPi (e : Expr) (a b : ℤ) : Expr :=
  let base := if b == 0 then e else .mul e (.pow (.log (.neg (.num 1))) b)
  match (a - b) % 4 with
  | 0 => base
  | 1 => .mul base .I
  | 2 => .neg base
  | _ => .neg (.mul base .I)

/-- The factors of a product other than `I` and `π`, with the exponents of `I` and `π`, which
are collected through products, powers, inverses and negations. -/
def collectIPi : Expr → Expr × ℤ × ℤ
  | .I => (.num 1, 1, 0)
  | .pi => (.num 1, 0, 1)
  | .mul a b =>
    let (ea, ia, pa) := collectIPi a
    let (eb, ib, pb) := collectIPi b
    (.mul ea eb, ia + ib, pa + pb)
  | .pow a k =>
    let (ea, ia, pa) := collectIPi a
    (.pow ea k, k * ia, k * pa)
  | .inv a =>
    let (ea, ia, pa) := collectIPi a
    (.inv ea, -ia, -pa)
  | .neg a =>
    let (ea, ia, pa) := collectIPi a
    (.neg ea, ia, pa)
  | .add a b =>
    let (ea, ia, pa) := collectIPi a
    let (eb, ib, pb) := collectIPi b
    (.add (finishIPi ea ia pa) (finishIPi eb ib pb), 0, 0)
  | .exp a =>
    let (ea, ia, pa) := collectIPi a
    (.exp (finishIPi ea ia pa), 0, 0)
  | .log a =>
    let (ea, ia, pa) := collectIPi a
    (.log (finishIPi ea ia pa), 0, 0)
  | e => (e, 0, 0)

/-- `I` and `π` paired in every product as `iᵃ⁻ᵇ (iπ)ᵇ`. -/
def pairIPi (e : Expr) : Expr :=
  let (e, a, b) := collectIPi e
  finishIPi e a b

/-- `q · log b`, as `(q, b)`, for a rational `q`. -/
def logMultiple : Expr → Option (ℚ × Expr)
  | .log b => some (1, b)
  | .neg t => do
    let (q, b) ← logMultiple t
    return (-q, b)
  | .mul s t =>
    match s.ratValue, t.ratValue with
    | some q, _ => do
      let (r, b) ← logMultiple t
      return (q * r, b)
    | _, some q => do
      let (r, b) ← logMultiple s
      return (q * r, b)
    | _, _ => none
  | _ => none

/-- The summands of a sum, with negations distributed. -/
def summands (sign : Bool) : Expr → List Expr
  | .add a b => summands sign a ++ summands sign b
  | .neg a => summands (!sign) a
  | t => [if sign then t else .neg t]

/-- The factors of a product with their integer exponents, inverses and powers distributed. -/
def factors (k : ℤ) : Expr → List (Expr × ℤ)
  | .mul a b => factors k a ++ factors k b
  | .inv a => factors (-k) a
  | .pow a j => factors (k * j) a
  | t => [(t, k)]

/-- The sum of a list, `0` for none. -/
def sumOf : List Expr → Expr
  | [] => .num 0
  | t :: ts => ts.foldl .add t

/-- The product of a list, `1` for none. -/
def prodOf : List Expr → Expr
  | [] => .num 1
  | t :: ts => ts.foldl .mul t

/-- A summand `k log b` of an exponential, for an integer `k`, as `bᵏ`. -/
def logPower (t : Expr) : Option Expr :=
  match logMultiple t with
  | some (q, b) => if q.den == 1 then some (.pow b q.num) else none
  | none => none

/-- `exp a` for a constant `a`, with each summand `k log b`, for an integer `k`, taken out as
`bᵏ`; the other summands stay in one exponential. -/
def expOfSum (a : Expr) : Expr :=
  let ts := summands true a
  let ks := ts.filterMap logPower
  if ks.isEmpty then .exp a else
  let rest := ts.filter fun t => (logPower t).isNone
  prodOf (if rest.isEmpty then ks else ks ++ [.exp (sumOf rest)])

/-- Whether a constant is, by its syntax, a real number, and a positive one; `log n` for a natural
`n > 1` is positive. -/
def Expr.realPos : Expr → Bool × Bool
  | .x => (true, false)
  | .num n => (true, n != 0)
  | .pi => (true, true)
  | .add a b => (a.realPos.1 && b.realPos.1, a.realPos.2 && b.realPos.2)
  | .mul a b => (a.realPos.1 && b.realPos.1, a.realPos.2 && b.realPos.2)
  | .neg a => (a.realPos.1, false)
  | .inv a => a.realPos
  | .pow a _ => a.realPos
  | .exp a => (a.realPos.1, a.realPos.1)
  | .log a => (a.realPos.2, match a with | .num n => decide (1 < n) | _ => false)
  | _ => (false, false)

/-- A factor `(exp b)ᵏ` of a logarithm, for a real `b`, as `k b`, since `log (exp b) = b` needs
`−π < Im b ≤ π`. -/
def expFactor : Expr × ℤ → Option Expr
  | (.exp b, k) => if b.realPos.1 then some (.mul (Expr.ofRat k) b) else none
  | _ => none

/-- `log a` for a constant `a`, with each factor `(exp b)ᵏ` for a real `b` taken out as `k b`;
the other factors stay in one logarithm. -/
def logOfProd (a : Expr) : Expr :=
  let fs := factors 1 a
  let ks := fs.filterMap expFactor
  if ks.isEmpty then .log a else
  let rest := fs.filter fun p => (expFactor p).isNone
  sumOf (if rest.isEmpty then ks else
    ks ++ [.log (prodOf (rest.map fun (t, k) => if k == 1 then t else .pow t k))])

/-- The exponentials and logarithms of constants rewritten by `exp (k log b) = bᵏ`, for an
integer `k`, and `log (exp b) = b`, for a real `b`, inside out, so that an atom is not the
exponential of a multiple of a logarithm or the logarithm of the exponential of a real constant.
Arguments that contain `x`, and constants with nothing to take out, are kept as they are. -/
def simpConst : Expr → Expr
  | .add a b => .add (simpConst a) (simpConst b)
  | .mul a b => .mul (simpConst a) (simpConst b)
  | .neg a => .neg (simpConst a)
  | .inv a => .inv (simpConst a)
  | .pow a k => .pow (simpConst a) k
  | .exp a =>
    let a := simpConst a
    if a.hasX then .exp a else expOfSum a
  | .log a =>
    let a := simpConst a
    if a.hasX then .log a else logOfProd a
  | e => e

/-- `n = d^k m` with `d ∤ m`, as `(k, m)`, for `d ≥ 2`. -/
def divideOut (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % d == 0 && n != 0 then
      let (k, m) := divideOut d fuel (n / d)
      (k + 1, m)
    else (0, n)

/-- The prime factors of `n` with multiplicities, by trial division from `d`; a cofactor beyond
`fuel` divisions is kept whole. -/
def factorNat : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, n => if n ≤ 1 then [] else [(n, 1)]
  | fuel + 1, d, n =>
    if n ≤ 1 then []
    else if n < d * d then [(n, 1)]
    else if n % d == 0 then
      let (k, m) := divideOut d n n
      (d, k) :: factorNat fuel (d + 1) m
    else factorNat fuel (d + 1) n

/-- The state of the constants pass: the atoms, and the denominators of the rational exponents
of `e`. -/
structure ConstState where
  /-- The atoms, by index. -/
  atoms : Array Atom := #[]
  /-- The denominators of the rational exponents of `e`. -/
  dens : List ℕ := []
  /-- Each generator with atoms, `true` for an exponential, and its argument as parsed. -/
  raw : List ((Bool × Expr) × Expr) := []

/-- The constants pass. -/
abbrev ConstM := StateT ConstState (Except String)

/-- The index of an atom, added when it is new. -/
def intern (a : Atom) : ConstM ℕ := do
  let st ← get
  match st.atoms.findIdx? (· == a) with
  | some i => return i
  | none =>
    set { st with atoms := st.atoms.push a }
    return st.atoms.size

/-- `t + Σ ±k log p` over the factors `(p, k)`, with `+` for `sign`. -/
def logFactors (sign : Bool) : List (ℕ × ℕ) → Expr → ConstM Expr
  | [], t => return t
  | (p, k) :: fs, t => do
    let s := Expr.mul (.num k) (.atom (← intern (.logPrime p)))
    logFactors sign fs (.add t (if sign then s else .neg s))

/-- `log q = Σ_p v_p(q) log p`, with `iπ` added for `q < 0`. -/
def logRat (q : ℚ) : ConstM Expr := do
  if q == 0 then throw "the logarithm of 0"
  let t ← logFactors true (factorNat 100000 2 q.num.natAbs) (.num 0)
  let t ← logFactors false (factorNat 100000 2 q.den) t
  if q < 0 then return .add t (.atom (← intern .iPi)) else return t

/-- `c = q · (e^{1/L})ᵏ`, as `(q, k)`, when `c` is a product of rational numbers and powers of
the atom `e^{1/L}`. -/
def ePart (atoms : Array Atom) : Expr → Option (ℚ × ℤ)
  | .mul a b => do
    let (q, k) ← ePart atoms a
    let (r, l) ← ePart atoms b
    return (q * r, k + l)
  | .pow (.atom i) k => match atoms[i]? with
    | some (.ePow _) => some (1, k)
    | _ => none
  | .atom i => match atoms[i]? with
    | some (.ePow _) => some (1, 1)
    | _ => none
  | e => do return (← e.ratValue, 0)

/-- The constants beyond `ℚ` replaced by atoms, with `L` the common denominator of the
rational exponents of `e`. -/
def constants (L : ℕ) : Expr → ConstM Expr
  | .x => return .x
  | .num n => return .num n
  | .atom i => return .atom i
  | .free k => return .atom (← intern (.free k))
  | .I => return .atom (← intern .I)
  | .pi => return .atom (← intern .pi)
  | .add a b => return .add (← constants L a) (← constants L b)
  | .mul a b => return .mul (← constants L a) (← constants L b)
  | .neg a => return .neg (← constants L a)
  | .inv a => return .inv (← constants L a)
  | .pow a k => return .pow (← constants L a) k
  | .exp a => do
    let c ← constants L a
    if c.hasX then
      modify fun st => { st with raw := ((true, c), a) :: st.raw }
      return .exp c
    match c.ratValue with
    | some q =>
      modify fun st => { st with dens := q.den :: st.dens }
      -- a power of `e^{1/L}`, and an atom when `L` is not a multiple of the denominator
      if (q * L).den == 1 then return .pow (.atom (← intern (.ePow L))) (q * L).num
      return .atom (← intern (.expOf a))
    | none =>
      let ts := summands true a
      if !ts.isEmpty && ts.all (fun t => (logMultiple t).isSome) then
        throw "a fractional power of a constant"
      return .atom (← intern (.expOf a))
  | .log a => do
    let c ← constants L a
    if c.hasX then
      modify fun st => { st with raw := ((false, c), a) :: st.raw }
      return .log c
    match ePart (← get).atoms c with
    | some (q, k) => return .add (← logRat q) (Expr.ofRat (k / L))
    | none => return .atom (← intern (.logOf a))

/-- The integrand with its constants as atoms, with the state of the pass: the atoms and the
generators as parsed. `L` is found by a first pass. -/
def withAtoms (e : Expr) : Except String (Expr × ConstState) := do
  let (_, st) ← (constants 1 e).run {}
  let L := st.dens.foldl Nat.lcm 1
  (constants L e).run {}

/-- The number `m` of the atoms, for the constants `ℚ(γ₁, …, γₘ)`; `I` is out of scope. -/
def atomCount (atoms : Array Atom) : Except String ℕ :=
  if atoms.any (· == .I) then .error "I, an algebraic constant" else .ok atoms.size

/-- The constant field of the atoms. -/
def constantField (atoms : Array Atom) : String :=
  if atoms.size == 0 then "QQ" else s!"QQ({", ".intercalate (atoms.toList.map Atom.name)})"

end SympyProofs.Calculus.RischExpLogFrontend
