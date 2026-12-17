module

public import SympyProofs.Calculus.RischExpLogFrontend.Expr.Program
public import SympyProofs.Calculus.RischExpLog.Level.Program
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Alpha

/-! The tower of an integrand over the constants `C = K nc`, with the values `atom` of its
atoms in `C`. A tower with `n + 1` generators, `x` and those after it, has the field
`K (nc + (n + 1))`.

* **Generators.** The exponentials and logarithms in `x`, innermost first. Each is added after
  the check of its step from the level below, so the tower is admissible.
* **Dependent generators.** A generator that fails its check is related to those below by the
  structure theorem: its logarithmic derivative is `Σⱼ cⱼ wⱼ` over theirs, with rational `cⱼ`.
  They are solved over `ℚ`, from the rational rows of the constant system, since the `wⱼ` can
  be dependent over the constants. Then `exp u = e^κ Πⱼ θⱼ^{cⱼ}`, with the constant `κ` read in
  `C` and written in the atoms when it is not rational, so that the case starts again with
  `exp κ` among them; and `log a = Σⱼ cⱼ ηⱼ` up to a constant, which the driver makes a free
  constant. Both are rules that rewrite the integrand.
* **Fractional coefficients.** The exponentials below with fractional exponents are replaced by
  a basis of the lattice that their arguments and `u` generate, from an echelon form over `ℤ`;
  with one of them, it is a root of the generator. A logarithm with one fractional coefficient
  `±1/d`, on a logarithm below, replaces that one, with integer coefficients. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- How a case stops before integrating: the status and the reason, or the rules that rewrite a
dependent generator, after which the case starts again. -/
structure Stop where
  /-- `rejected` for a generator that depends on those below, `out of scope` otherwise. -/
  status : String
  /-- The reason. -/
  reason : String
  /-- The rules for a dependent generator. -/
  rules : List Rule := []
  /-- For the rule of a logarithm, `d` and the constant `λ` with `exp(d c) = λ` for its constant
  `c`, written as a rational or in the atoms. -/
  lam : Option (ℕ × Expr) := none

/-- A generator of a tower: whether it is an exponential, its argument with atoms, and its
argument as parsed. -/
structure GenArg where
  /-- Whether it is an exponential. -/
  isExp : Bool
  /-- The argument, with atoms. -/
  arg : Expr
  /-- The argument as parsed. -/
  raw : Expr

section Run

variable {nc : ℕ}

/-- The value of an expression in the field of a tower with `n + 1` generators, listed newest
first in `gens`, with `atom` the values of the atoms. Generator `j` is variable `j`, so `x` is
variable `n`, and the constants are the variables after it. -/
def evalIn {n : ℕ} (gens : List GenArg) (atom : ℕ → K nc) :
    Expr → Except Stop (K (nc + (n + 1)))
  | .x => return K.gen (Fin.ofNat (nc + n + 1) n)
  | .num k => return (k : K (nc + (n + 1)))
  | .atom i => return K.ofBase (nc + (n + 1)) (atom i)
  | .I | .pi | .free _ => throw ⟨"out of scope", "a constant that is not an atom", [], none⟩
  | .add a b => return (← evalIn gens atom a) + (← evalIn gens atom b)
  | .mul a b => return (← evalIn gens atom a) * (← evalIn gens atom b)
  | .neg a => return -(← evalIn gens atom a)
  | .inv a => do
    let v ← evalIn gens atom a
    if v == 0 then throw ⟨"out of scope", "a division by 0", [], none⟩ else return v⁻¹
  | .pow a k => do
    let v ← evalIn gens atom a
    if v == 0 && k < 0 then throw ⟨"out of scope", "a division by 0", [], none⟩ else return v ^ k
  | .exp a => match gens.findIdx? (fun g => g.isExp && g.arg == a) with
    | some j => return K.gen (Fin.ofNat (nc + n + 1) j)
    | none => throw ⟨"out of scope", s!"a missing generator exp({a.toStr})", [], none⟩
  | .log a => match gens.findIdx? (fun g => !g.isExp && g.arg == a) with
    | some j => return K.gen (Fin.ofNat (nc + n + 1) j)
    | none => throw ⟨"out of scope", s!"a missing generator log({a.toStr})", [], none⟩

/-- The exponentials and logarithms in `e`, innermost first and without repeats, after `acc`;
`true` marks an exponential. -/
def generators : Expr → List (Bool × Expr) → List (Bool × Expr)
  | .exp a, acc =>
    let acc := generators a acc
    if acc.contains (true, a) then acc else acc ++ [(true, a)]
  | .log a, acc =>
    let acc := generators a acc
    if acc.contains (false, a) then acc else acc ++ [(false, a)]
  | .add a b, acc | .mul a b, acc => generators b (generators a acc)
  | .neg a, acc | .inv a, acc | .pow a _, acc => generators a acc
  | _, acc => acc

/-- A tower over the constants `K nc` and its generators, newest first. -/
structure Built (nc : ℕ) where
  /-- The number of generators after `x`. -/
  n : ℕ
  /-- The tower, with `n + 1` generators. -/
  tower : Tower nc (n + 1)
  /-- The generators, newest first. -/
  gens : List GenArg

/-- The rational number equal to a constant, if there is one: when `c = q`, every row `r` of
`[c, 1]` has `r₀ = q r₁`, and some row has `r₁ ≠ 0`. The answer is checked. -/
def ratOfC (c : K nc) : Option ℚ :=
  match (ratRows [c, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let q := r.getD 0 0 / r.getD 1 0
    if c == (q : K nc) then some q else none

/-- Rows `i` and `j` of `m` replaced by `a rᵢ + b rⱼ` and `c rᵢ + d rⱼ`. -/
def combineRows (m : Array (Array ℤ)) (i j : ℕ) (a b c d : ℤ) : Array (Array ℤ) :=
  let ri := m.getD i #[]
  let rj := m.getD j #[]
  ((m.set! i ((ri.zip rj).map fun (x, y) => a * x + b * y)).set! j
    ((ri.zip rj).map fun (x, y) => c * x + d * y))

/-- An echelon form over `ℤ` of the rows of `m`, for its first `k` columns: in column `j`, the
extended gcd of the entries from row `j` down is put in row `j` and `0` below, by unimodular steps,
so the rows span the same lattice. -/
def echelonZ (m : Array (Array ℤ)) (k : ℕ) : Array (Array ℤ) :=
  (List.range k).foldl (fun m j =>
    (List.range m.size).foldl (fun m i =>
      let x := (m.getD j #[]).getD j 0
      let y := (m.getD i #[]).getD j 0
      if i ≤ j || y == 0 then m else
      let g : ℤ := Int.gcd x y
      combineRows m j i (Int.gcdA x y) (Int.gcdB x y) (-(y / g)) (x / g)) m) m

/-- The integer coordinates of `v` in the upper triangular rows `B`, by forward substitution. -/
def coordsZ (B : Array (Array ℤ)) (v : List ℤ) : List ℤ :=
  (List.range B.size).foldl (fun t j =>
    let rest := (t.zipIdx).foldl (fun acc (ti, i) => acc + ti * (B.getD i #[]).getD j 0) 0
    let d := (B.getD j #[]).getD j 0
    t ++ [if d == 0 then 0 else (v.getD j 0 - rest) / d]) []

/-- `Πⱼ fⱼ^{kⱼ}` as an expression. -/
def prodPow (fs : List (Expr × ℤ)) : Expr :=
  fs.foldl (fun acc (f, k) => if k == 0 then acc else .mul acc (.pow f k)) (.num 1)

/-- A term of a relation in a tower with `n + 1` generators: a generator `hⱼ` below, the value
`vⱼ` of its argument, its coefficient `cⱼ`, and its variable `j`. -/
abbrev RelTerm (nc n : ℕ) : Type := (GenArg × K (nc + (n + 1)) × ℚ) × ℕ

/-- `ηⱼ` of a term: the argument of an exponential, and the generator itself, variable `j`, for a
logarithm. -/
def termEta {n : ℕ} (h : GenArg) (v : K (nc + (n + 1))) (j : ℕ) : K (nc + (n + 1)) :=
  if h.isExp then v else K.gen (Fin.ofNat (nc + n + 1) j)

/-- The logarithmic derivative of the generator with argument `v`: `D v` for an exponential and
`D v / v` for a logarithm. -/
def logDer {m : ℕ} (D : K m → K m) (isExp : Bool) (v : K m) : K m :=
  if isExp then D v else D v / v

/-- `ηⱼ` of a generator as parsed: the argument of an exponential, and the logarithm itself. -/
def GenArg.term (h : GenArg) : Expr := if h.isExp then h.raw else .log h.raw

/-- `κ = a − Σⱼ cⱼ ηⱼ` over the terms of a relation. -/
def relKappa {n : ℕ} (a : K (nc + (n + 1))) (terms : List (RelTerm nc n)) :
    K (nc + (n + 1)) :=
  terms.foldl (fun acc ((h, v, c), j) => acc - (c : K (nc + (n + 1))) * termEta h v j) a

/-- `Σⱼ cⱼ wⱼ` over the terms of a relation, with `wⱼ` the logarithmic derivatives. -/
def relSum {n : ℕ} (D : K (nc + (n + 1)) → K (nc + (n + 1))) (terms : List (RelTerm nc n)) :
    K (nc + (n + 1)) :=
  terms.foldl (fun acc ((h, v, c), _) => acc + (c : K (nc + (n + 1))) * logDer D h.isExp v) 0

/-- `e^κ` for a constant `κ`: `1`, the exponential of a rational number, or the exponential of
`κ` written by `cExpr` in the atoms. -/
def expConst (cExpr : K nc → Option Expr) (κc : K nc) : Option Expr :=
  match ratOfC κc with
  | some κq => some (if κq == 0 then .num 1 else .exp (Expr.ofRat κq))
  | none => (cExpr κc).map Expr.exp

/-- The factors `θⱼ^{cⱼ}` of the terms with integer coefficients: `exp uⱼ` for an exponential,
and the argument `aⱼ` for a logarithm, as `exp (cⱼ log aⱼ) = aⱼ^{cⱼ}`. -/
def wholeFactors {n : ℕ} (terms : List (RelTerm nc n)) : List (Expr × ℤ) :=
  (terms.filter fun ((_, _, c), _) => c.den == 1).map fun ((h, _, c), _) =>
    (if h.isExp then .exp h.raw else h.raw, c.num)

/-- `ψ = exp(Σⱼ rowⱼ / L · uⱼ)` for a row of a lattice basis, over the exponentials `frac` with
arguments `uⱼ`. -/
def latticePsi {n : ℕ} (L : ℕ) (frac : List (RelTerm nc n)) (row : Array ℤ) : Expr :=
  .exp ((frac.zipIdx).foldl (fun acc (((h, _, _), _), j) =>
    let r := row.getD j 0
    if r == 0 then acc else .add acc (.mul (Expr.ofRat ((r : ℚ) / L)) h.raw)) (.num 0))

/-- The coordinates `t` of `target` in the basis `B`, checked by multiplying back:
`Σᵢ tᵢ Bᵢⱼ / L = eⱼ` for `j < k`. -/
def latticeCoords (L k : ℕ) (B : Array (Array ℤ)) (target : List ℤ) (e : ℕ → ℚ) :
    Option (List ℤ) :=
  let t := coordsZ B target
  if (List.range k).all fun j =>
      ((((B.toList.zip t).map fun (row, ti) => ti * row.getD j 0).sum : ℤ) : ℚ) / L == e j
  then some t else none

/-- The rules for the exponentials `frac` below with fractional coefficients, and for `g`, with
its constant factor `eκ` and the factors `whole` of the integer coefficients. The exponents of
`frac`, scaled by `L`, and that of `g` generate a lattice, and a basis `B` of it from an echelon
form over `ℤ` gives `ψᵢ = exp(Σⱼ Bᵢⱼ / L · uⱼ)`. Each exponential is a product of powers of the
`ψᵢ`, with coordinates in `B` checked by multiplying back. -/
def latticeRules {n : ℕ} (g : GenArg) (eκ : Expr) (whole : List (Expr × ℤ))
    (frac : List (RelTerm nc n)) : Option (List Rule) := do
  let L : ℕ := frac.foldl (fun l ((_, _, c), _) => Nat.lcm l c.den) 1
  let k := frac.length
  let unit : List (List ℤ) := (List.range k).map fun i =>
    (List.range k).map fun j => if i == j then (L : ℤ) else 0
  let cRow : List ℤ := frac.map fun ((_, _, c), _) => (c * (L : ℚ)).num
  let B := (echelonZ ((unit ++ [cRow]).map List.toArray).toArray k).extract 0 k
  let pows : List ℤ → Expr := fun t => prodPow ((B.toList.map (latticePsi L frac)).zip t)
  let rules ← frac.zipIdx.mapM fun (((h, _, _), _), j) => do
    let t ← latticeCoords L k B (unit.getD j []) fun j' => if j' == j then 1 else 0
    return ((true, h.raw), pows t)
  let t ← latticeCoords L k B cRow fun j => (frac[j]?.map fun ((_, _, c), _) => c).getD 0
  return rules ++ [((true, g.raw), .mul eκ (.mul (pows t) (prodPow whole)))]

/-- The rules for an exponential `g` of argument value `a`, from the terms of its relation:
`u = κ + Σⱼ cⱼ ηⱼ` with `κ` constant, so `exp u = e^κ Πⱼ θⱼ^{cⱼ}`. -/
def expRules {n : ℕ} (cExpr : K nc → Option Expr) (g : GenArg) (a : K (nc + (n + 1)))
    (terms : List (RelTerm nc n)) : Option (List Rule) := do
  let κc ← constValue (nc := nc) (relKappa a terms)
  let eκ ← expConst cExpr κc
  let frac := terms.filter fun ((_, _, c), _) => c.den != 1
  -- a fractional power of the argument of a logarithm is a radical
  if frac.any (fun ((h, _, _), _) => !h.isExp) then none else
  if frac.isEmpty then some [((true, g.raw), .mul eκ (prodPow (wholeFactors terms)))] else
  latticeRules g eκ (wholeFactors terms) frac

/-- The rule for a logarithm `g`, from the terms of its relation: `log a = Σⱼ cⱼ ηⱼ` up to a
constant, which the driver makes a free constant. With one fractional coefficient `±1/d`, on a
logarithm `log aₕ` below, it replaces that one instead, with integer coefficients:
`log aₕ = ±d log a ∓ d Σ_{j ≠ h} cⱼ ηⱼ`. -/
def logRules {n : ℕ} (g : GenArg) (terms : List (RelTerm nc n)) : List Rule :=
  let sum := terms.foldl (fun acc ((h, _, c), _) => if c == 0 then acc else
    .add acc (.mul (Expr.ofRat c) h.term)) (.num 0)
  let general : List Rule := [((false, g.raw), sum)]
  match terms.filter fun ((_, _, c), _) => c.den != 1 with
  | [((h, _, c), j)] =>
    if h.isExp || (c.num != 1 && c.num != -1) then general else
    let sd : ℚ := (c.num : ℚ) * c.den
    let rest := terms.foldl (fun acc ((h', _, c'), j') => if j' == j || c' == 0 then acc else
      .add acc (.mul (Expr.ofRat (-(sd * c'))) h'.term)) (.mul (Expr.ofRat sd) (.log g.raw))
    [((false, h.raw), rest)]
  | _ => general

/-- `e^{ηⱼ}` of a term: the generator itself, variable `j`, for an exponential, and the value of
its argument for a logarithm. -/
def termExp {n : ℕ} (h : GenArg) (v : K (nc + (n + 1))) (j : ℕ) : K (nc + (n + 1)) :=
  if h.isExp then K.gen (Fin.ofNat (nc + n + 1) j) else v

/-- `d` and `λ` of the rule of a logarithm of argument value `a`, from the terms of its relation,
as `logRules` makes the rule: `λ = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}` for `log a = Σⱼ cⱼ ηⱼ + c`, with `d`
the common denominator of the `cⱼ`; and `λ = aₕ a^{−sd} Π_{j ≠ h} (e^{ηⱼ})^{sd cⱼ}` with `d = 1`
for the logarithm `log aₕ` replaced instead. Then `exp(d c) = λ`. -/
def logLamK {n : ℕ} (a : K (nc + (n + 1))) (terms : List (RelTerm nc n)) :
    ℕ × K (nc + (n + 1)) :=
  let d : ℕ := terms.foldl (fun l ((_, _, c), _) => Nat.lcm l c.den) 1
  let general : ℕ × K (nc + (n + 1)) :=
    (d, a ^ d * (terms.map fun ((h, v, c), j) => termExp h v j ^ (-(c * d).num)).prod)
  match terms.filter fun ((_, _, c), _) => c.den != 1 with
  | [((h, v, c), j)] =>
    if h.isExp || (c.num != 1 && c.num != -1) then general else
    let sd : ℚ := (c.num : ℚ) * c.den
    (1, v * a ^ (-sd.num) * ((terms.filter fun t => t.2 != j).map fun ((h', v', c'), j') =>
      termExp h' v' j' ^ (sd * c').num).prod)
  | _ => general

/-- `d` and `λ` of the rule of a logarithm, with `λ` checked constant by `constValue` and written
as a rational or by `cExpr`. -/
def logLam (cExpr : K nc → Option Expr) {n : ℕ} (a : K (nc + (n + 1)))
    (terms : List (RelTerm nc n)) : Option (ℕ × Expr) := do
  let lc ← constValue (nc := nc) (logLamK a terms).2
  match ratOfC lc with
  | some q => some ((logLamK a terms).1, Expr.ofRat q)
  | none => (cExpr lc).map fun E => ((logLamK a terms).1, E)

/-- The rules that replace the generator `g` of argument value `a`, which fails its check over
the tower `b`, by the structure theorem: `w = Σⱼ cⱼ wⱼ` over the constants, for the logarithmic
derivatives `w` of `g` and `wⱼ` of the generators below, with rational `cⱼ`. For an exponential,
`constValue` checks that `κ` is constant; for a logarithm, the relation is checked in `K`, and
`logLam` gives the constant `λ` of its rule. -/
def Built.relation (atom : ℕ → K nc) (cExpr : K nc → Option Expr) (b : Built nc)
    (g : GenArg) (a : K (nc + (b.n + 1))) : Option (List Rule × Option (ℕ × Expr)) := do
  let ders := b.tower.derArray
  let D := K.der fun i : Fin (b.n + 1) => ders.getD i 0
  let vs ← b.gens.mapM fun h => (evalIn (n := b.n) b.gens atom h.arg).toOption
  let ws := (b.gens.zip vs).map fun (h, v) => logDer D h.isExp v
  let w := logDer D g.isExp a
  -- rational coefficients: each row over the constants as rational rows, solved over `ℚ`
  let qrows := (constRows (nc := nc) (nc + (b.n + 1)) (w :: ws)).flatMap ratRows
  let x ← solveRows (nc := 0) (qrows.map (·.map fun q => (q : K 0))) (ws.length + 1) [1]
  let cs := (x.drop 1).map fun s => -K.toRat s
  let terms := (b.gens.zip (vs.zip cs)).zipIdx
  if g.isExp then (expRules cExpr g a terms).map fun rs => (rs, none) else
  -- the relation `w = Σⱼ cⱼ wⱼ`, checked in `K`
  if w != relSum D terms then none else some (logRules g terms, logLam cExpr a terms)

/-- The tower `t` with the generator `exp a`, or `log a`. -/
def stepTower {m : ℕ} (t : Tower nc (m + 1)) (isExp : Bool) (a : K (nc + (m + 1))) :
    Tower nc (m + 2) :=
  if isExp then t.exp a else t.log a

/-- The generator `exp a` or `log a` as a monomial over the derivatives `v` below: `θ′ = a′ θ`
or `θ′ = a′ / a`. -/
def stepMonomial {n ng : ℕ} (v : Fin ng → K n) (isExp : Bool) (a : K n) : Monomial (K n) :=
  if isExp then .hexp (K.der v a) else .prim (K.der v a / a)

/-- The tower with the generator `g` of argument `a`, when the check of its step from the level
below passes. -/
def Built.push (b : Built nc) (a : K (nc + (b.n + 1))) (g : GenArg) : Option (Built nc) :=
  let d := b.tower.derArray
  let v : Fin (b.n + 1) → K (nc + (b.n + 1)) := fun i => d.getD i 0
  if stepAdmissible b.tower.level.below (stepMonomial v g.isExp a) then
    some ⟨b.n + 1, stepTower b.tower g.isExp a, g :: b.gens⟩
  else none

/-- The tower with the generator `g`, when the check of its step from the level below passes;
otherwise the rules that replace it, when the structure theorem relates it to those below. -/
def Built.extend (atom : ℕ → K nc) (cExpr : K nc → Option Expr) (b : Built nc)
    (g : GenArg) : Except Stop (Built nc) :=
  match evalIn (n := b.n) b.gens atom g.arg with
  | .error s => .error s
  | .ok a =>
    if !g.isExp && a == 0 then .error ⟨"out of scope", "the logarithm of 0", [], none⟩ else
    match b.push a g with
    | some b' => .ok b'
    | none =>
      let reason := s!"{if g.isExp then "exp" else "log"}({g.raw.toStr}) depends on the \
        generators below"
      let rel := b.relation atom cExpr g a
      .error ⟨"rejected", reason, (rel.map Prod.fst).getD [], rel.bind Prod.snd⟩

/-- The tower of `e` and the value of `e` in its field, with `raw` the generators as parsed, from
the constants pass, and `cExpr` writing constants in the atoms. -/
def buildIn (atom : ℕ → K nc) (cExpr : K nc → Option Expr) (raw : List ((Bool × Expr) × Expr))
    (e : Expr) :
    Except Stop ((b : Built nc) × K (nc + (b.n + 1))) :=
  match (generators e []).mapM fun g => (raw.lookup g).map fun r => (⟨g.1, g.2, r⟩ : GenArg) with
  | none => .error ⟨"out of scope", "a generator without its parsed argument", [], none⟩
  | some gs =>
    match gs.foldlM (fun b g => b.extend atom cExpr g) (⟨0, .x, []⟩ : Built nc) with
    | .error s => .error s
    | .ok b =>
      match evalIn (n := b.n) b.gens atom e with
      | .error s => .error s
      | .ok f => .ok ⟨b, f⟩

end Run

end SympyProofs.Calculus.RischExpLogFrontend
