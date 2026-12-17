module

public import SympyProofs.Calculus.RischExpLogDecide.Point.Program
public import SympyProofs.Calculus.RischExpLog.Programs.Level
public import SympyProofs.Calculus.RischExpLog.Programs.Fraction

/-! The tower of an integrand over its constants `K m`, the field of its atoms `A`, with
`m = A.length`. A tower with `n + 1` generators, `x` and those after it, has the field
`K (m + (n + 1))`: generator `j` of the list, newest first, is variable `j`, `x` is variable `n`,
and atom `i` is variable `n + 1 + i`.

* **Generators.** The exponentials and logarithms in `x`, innermost first. Each is added after
  the core's check of its step from the level below, so the tower is admissible.
* **Dependent generators.** A generator that fails its check has a logarithmic derivative
  `Σⱼ cⱼ wⱼ` over those below, with rational `cⱼ` by the structure theorem. They are solved
  over `ℚ` from the rational rows of the constant system, since the `wⱼ` can be dependent over
  the constants. The relation gives rules, which rewrite the integrand, after which the case
  starts again:
  * `exp u = e^κ Πⱼ θⱼ^{cⱼ}`, with the constant `κ = u − Σⱼ cⱼ ηⱼ` read in `K m` and written in
    the atoms. `e^κ` is then a constant of the integrand, decided by the constants pass. The
    exponentials below with fractional `cⱼ` are replaced by a basis of the lattice of their
    arguments and `u`, from an echelon form over `ℤ`.
  * A fractional `cⱼ` on a logarithm `log aⱼ` is a radical of `aⱼ`. `aⱼ` is factored in the
    tower as `c Πᵢ fᵢ^{kᵢ} exp(Σⱼ eⱼ uⱼ)`, by squarefree parts in each generator, checked by
    multiplying back, and `log aⱼ = log c′ + Σᵢ kᵢ log(ζᵢ fᵢ) + Σⱼ eⱼ uⱼ + 2πik` rewrites the
    integrand, with `ζᵢ ∈ {1, −1}` putting `ζᵢ fᵢ` in the right half-plane at `x₀`. When that
    changes nothing, `aⱼ` is squarefree and the radical is refused.
  * `log a = Σⱼ cⱼ ηⱼ + κ`, with `d κ = log λ + 2πik` for `λ = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}`, a
    constant read in `K m`, and `k` read from an enclosure at `x₀` (`kappaAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

namespace Expr

/-- Whether an expression is an exponential. -/
def isExp : Expr → Bool
  | .exp _ => true
  | _ => false

/-- The argument of an exponential or a logarithm. -/
def arg : Expr → Expr
  | .exp a => a
  | .log a => a
  | e => e

/-- The exponentials and logarithms in `x` in `e`, innermost first and without repeats, after
`acc`. -/
def generators : Expr → List Expr → List Expr
  | .exp a, acc =>
    let acc := a.generators acc
    if a.hasX && !acc.contains (.exp a) then acc ++ [.exp a] else acc
  | .log a, acc =>
    let acc := a.generators acc
    if a.hasX && !acc.contains (.log a) then acc ++ [.log a] else acc
  | .add a b, acc => b.generators (a.generators acc)
  | .mul a b, acc => b.generators (a.generators acc)
  | .neg a, acc => a.generators acc
  | .inv a, acc => a.generators acc
  | .pow a _, acc => a.generators acc
  | _, acc => acc

end Expr

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- `Σᵢ Pᵢ gⁱ`, with the coefficients written by `coeffE` and the zero ones left out. -/
def polyE {k : ℕ} (coeffE : K k → Expr) (g : Expr) (P : Hex.DensePoly (K k)) : Expr :=
  Expr.sumE ((List.range P.size).filterMap fun i =>
    if P.coeff i = 0 then none else some (Expr.mulE (coeffE (P.coeff i)) (Expr.powE g i)))

/-- The coordinates of a constant of `K 1 = ℚ(α)` in the basis `1, α, …`, as a polynomial over
`K 0 = ℚ`. -/
def alphaCoords (c : K 1) : Hex.DensePoly (K 0) :=
  Hex.DensePoly.ofCoeffs ((List.range (alphaDeg pα)).map fun i =>
    (((K.coords c).getD i 0 : ℚ) : K 0)).toArray

/-- An element of `K (n + 1)` as a numerator and a denominator in the newest variable: coprime with
a monic denominator by `K.split`, and the coordinates in `α` over `1` when that variable is `α`. -/
def splitK : {n : ℕ} → K (n + 1) → Hex.DensePoly (K n) × Hex.DensePoly (K n)
  | 0, c => if 0 < alphaDeg pα then (alphaCoords c, 1) else K.split c
  | _ + 1, c => K.split c

/-- An element of `K n` written in the expressions `as`, variable `i` as `as[i]`: over `ℚ` for
`n = 0`, and as the quotient of polynomials in the newest variable otherwise, by `splitK`. -/
def exprOfK : (n : ℕ) → List Expr → K n → Expr
  | 0, _, c => .rat (K.toRat c)
  | n + 1, as, c =>
    let P := polyE (exprOfK n as.tail) (as.headD (.rat 0)) (splitK c).1
    if (splitK c).2 = 1 then P
    else .mul P (.inv (polyE (exprOfK n as.tail) (as.headD (.rat 0)) (splitK c).2))

/-- How the construction of a tower stops: refused with a reason, or with the rules of a
dependent generator, which rewrite the integrand. -/
inductive Stop where
  /-- Refused, with the reason. -/
  | refused (reason : String)
  /-- The rules `l = r` of a dependent generator. -/
  | rules (ls : List (Expr × Expr))
  deriving Inhabited

section Build

variable {m : ℕ}

/-- The value of an expression in the field of a tower with `n + 1` generators, listed newest
first in `gens`, over the atoms `A`. A subexpression that is a generator is its variable, and
one that is an atom is the atom. -/
def evalIn (A : List Expr) {n : ℕ} (gens : List Expr) :
    Expr → Except String (K (A.length + (n + 1)))
  | .x => return K.gen (Fin.ofNat (A.length + n + 1) n)
  | .rat q => return (q : K (A.length + (n + 1)))
  | .add a b => return (← evalIn A gens a) + (← evalIn A gens b)
  | .mul a b => return (← evalIn A gens a) * (← evalIn A gens b)
  | .neg a => return -(← evalIn A gens a)
  | .inv a => do
    let v ← evalIn A gens a
    if v = 0 then throw "a division by 0" else return v⁻¹
  | .pow a k => do
    let v ← evalIn A gens a
    if v = 0 ∧ k < 0 then throw "a division by 0" else return v ^ k
  | e =>
    match gens.idxOf? e with
    | some j => return K.gen (Fin.ofNat (A.length + n + 1) j)
    | none =>
      match A.finIdxOf? e with
      | some i => return K.ofBase (A.length + (n + 1)) (K.gen i)
      | none => throw s!"a constant that is not an atom, {e.toStr}"

/-- A tower over the constants `K m` and its generators, newest first. -/
structure Built (m : ℕ) where
  /-- The number of generators after `x`. -/
  n : ℕ
  /-- The tower, with `n + 1` generators. -/
  tower : Tower m (n + 1)
  /-- The generators, newest first. -/
  gens : List Expr

/-- A term of a relation in a tower with `n + 1` generators: a generator below, the value of its
argument, its coefficient, and its variable. -/
structure RelTerm (m n : ℕ) where
  /-- The generator, `exp u` or `log a`. -/
  gen : Expr
  /-- The value of its argument. -/
  v : K (m + (n + 1))
  /-- Its coefficient. -/
  c : ℚ
  /-- Its variable. -/
  j : ℕ

namespace RelTerm

variable {n : ℕ}

/-- `η` of a term: the argument of an exponential, and the generator itself for a logarithm. -/
def eta (t : RelTerm m n) : K (m + (n + 1)) :=
  if t.gen.isExp then t.v else K.gen (Fin.ofNat (m + n + 1) t.j)

/-- `e^η` of a term: the generator itself for an exponential, and its argument for a
logarithm. -/
def expEta (t : RelTerm m n) : K (m + (n + 1)) :=
  if t.gen.isExp then K.gen (Fin.ofNat (m + n + 1) t.j) else t.v

/-- `η` of a term as an expression. -/
def etaE (t : RelTerm m n) : Expr := if t.gen.isExp then t.gen.arg else t.gen

/-- `e^η` of a term as an expression. -/
def expEtaE (t : RelTerm m n) : Expr := if t.gen.isExp then t.gen else t.gen.arg

end RelTerm

/-- The logarithmic derivative of a generator with argument `v`: `D v` for an exponential and
`D v / v` for a logarithm. -/
def logDer {k : ℕ} (D : K k → K k) (isExp : Bool) (v : K k) : K k :=
  if isExp then D v else D v / v

/-- `a − Σⱼ cⱼ ηⱼ` over the terms of a relation. -/
def relKappa {n : ℕ} (a : K (m + (n + 1))) (terms : List (RelTerm m n)) : K (m + (n + 1)) :=
  a - (terms.map fun t => (t.c : K (m + (n + 1))) * t.eta).sum

/-- `Σⱼ cⱼ wⱼ` over the terms of a relation, with `wⱼ` the logarithmic derivatives. -/
def relSum {n : ℕ} (D : K (m + (n + 1)) → K (m + (n + 1))) (terms : List (RelTerm m n)) :
    K (m + (n + 1)) :=
  (terms.map fun t => (t.c : K (m + (n + 1))) * logDer D t.gen.isExp t.v).sum

/-- The common denominator of the coefficients. -/
def relDen {n : ℕ} (terms : List (RelTerm m n)) : ℕ :=
  terms.foldl (fun l t => Nat.lcm l t.c.den) 1

/-- The factors `θⱼ^{cⱼ}` of the terms with integer coefficients: `exp uⱼ` for an exponential,
and the argument `aⱼ` for a logarithm, as `exp (cⱼ log aⱼ) = aⱼ^{cⱼ}`. -/
def wholeFactors {n : ℕ} (terms : List (RelTerm m n)) : List (Expr × ℤ) :=
  (terms.filter fun t => t.c.den = 1).map fun t => (t.expEtaE, t.c.num)

/-- Rows `i` and `j` of `M` replaced by `a rᵢ + b rⱼ` and `c rᵢ + d rⱼ`. -/
def combineRows (M : Array (Array ℤ)) (i j : ℕ) (a b c d : ℤ) : Array (Array ℤ) :=
  let ri := M.getD i #[]
  let rj := M.getD j #[]
  ((M.set! i ((ri.zip rj).map fun (x, y) => a * x + b * y)).set! j
    ((ri.zip rj).map fun (x, y) => c * x + d * y))

/-- An echelon form over `ℤ` of the rows of `M`, for its first `k` columns: in column `j`, the
extended gcd of the entries from row `j` down is put in row `j` and `0` below, by unimodular
steps, so the rows span the same lattice. -/
def echelonZ (M : Array (Array ℤ)) (k : ℕ) : Array (Array ℤ) :=
  (List.range k).foldl (fun M j =>
    (List.range M.size).foldl (fun M i =>
      let x := (M.getD j #[]).getD j 0
      let y := (M.getD i #[]).getD j 0
      if i ≤ j || y == 0 then M else
      let g : ℤ := Int.gcd x y
      combineRows M j i (Int.gcdA x y) (Int.gcdB x y) (-(y / g)) (x / g)) M) M

/-- The integer coordinates of `v` in the upper triangular rows `B`, by forward substitution. -/
def coordsZ (B : Array (Array ℤ)) (v : List ℤ) : List ℤ :=
  (List.range B.size).foldl (fun t j =>
    let rest := (t.zipIdx).foldl (fun acc (ti, i) => acc + ti * (B.getD i #[]).getD j 0) 0
    let d := (B.getD j #[]).getD j 0
    t ++ [if d == 0 then 0 else (v.getD j 0 - rest) / d]) []

/-- `ψ = exp(Σⱼ rowⱼ / L · uⱼ)` for a row of a lattice basis, over the exponentials `frac` with
arguments `uⱼ`. -/
def latticePsi {n : ℕ} (L : ℕ) (frac : List (RelTerm m n)) (row : Array ℤ) : Expr :=
  .exp (Expr.sumE ((frac.zipIdx).map fun (t, j) => Expr.scaleE ((row.getD j 0 : ℚ) / L) t.etaE))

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
def latticeRules {n : ℕ} (g eκ : Expr) (whole : List (Expr × ℤ)) (frac : List (RelTerm m n)) :
    Option (List (Expr × Expr)) := do
  let L : ℕ := relDen frac
  let k := frac.length
  let unit : List (List ℤ) := (List.range k).map fun i =>
    (List.range k).map fun j => if i == j then (L : ℤ) else 0
  let cRow : List ℤ := frac.map fun t => (t.c * (L : ℚ)).num
  let B := (echelonZ ((unit ++ [cRow]).map List.toArray).toArray k).extract 0 k
  let pows : List ℤ → Expr := fun t => Expr.prodPow ((B.toList.map (latticePsi L frac)).zip t)
  let rules ← frac.zipIdx.mapM fun (t, j) => do
    let c ← latticeCoords L k B (unit.getD j []) fun j' => if j' == j then 1 else 0
    return (t.gen, pows c)
  let c ← latticeCoords L k B cRow fun j => (frac[j]?.map (·.c)).getD 0
  return rules ++ [(g, Expr.mulE eκ (Expr.mulE (pows c) (Expr.prodPow whole)))]

/-- The order of `P` at `0`: the first index of a nonzero coefficient. -/
def orderAtZero {k : ℕ} (P : Hex.DensePoly (K k)) : ℕ :=
  ((List.range P.size).find? fun i => P.coeff i ≠ 0).getD 0

/-- `P / tᵉ`, dropping the first `e` coefficients. -/
def shiftDown {k : ℕ} (P : Hex.DensePoly (K k)) (e : ℕ) : Hex.DensePoly (K k) :=
  Hex.DensePoly.ofCoeffs ((List.range (P.size - e)).map fun i => P.coeff (i + e)).toArray

/-- `P = r tᵉ Πᵢ dᵢ^i`: the constant `r`, the order `e` at `0`, and the squarefree parts `dᵢ` of
positive degree from Yun's algorithm, checked by multiplying back. -/
def sqfParts {k : ℕ} (P : Hex.DensePoly (K k)) :
    Option (K k × ℕ × List (Hex.DensePoly (K k) × ℕ)) :=
  let e := orderAtZero P
  let P₀ := shiftDown P e
  let ds := ((yun P₀).zipIdx 1).filter fun d => 1 < d.1.size
  let prod := ds.foldl (fun acc d => acc * polyPow d.1 d.2) 1
  let r := P₀ / prod
  if r.size = 1 ∧ r * prod = P₀ then some (r.coeff 0, e, ds) else none

/-- An element of `K (m + d)` factored over its newest `d` variables: `c Πᵢ fᵢ^{kᵢ} exp(Σⱼ eⱼ uⱼ)`,
with `c` a constant of `K m`, the factors `fᵢ` in `logs` and the arguments `uⱼ` of exponential
generators in `exps`. -/
structure Factored (m : ℕ) where
  /-- The constant. -/
  c : K m
  /-- The factors and their exponents. -/
  logs : List (Expr × ℤ)
  /-- The arguments of exponential generators and their exponents. -/
  exps : List (Expr × ℤ)

/-- The factorization of `f ∈ K (m + d)` over its newest `d` variables, named by `vs`: in the
newest generator `θ`, `f = P(θ) / Q(θ)` with `Q` monic, and each of `P` and `Q` is a constant of
the field below times a power of `θ` times its squarefree parts; the constant is factored below.
A power of an exponential generator `exp u` goes to `exps` as `u`. -/
def factorIn {m : ℕ} : (d : ℕ) → List Expr → K (m + d) → Option (Factored m)
  | 0, _, f => some ⟨f, [], []⟩
  | d + 1, vs, f => do
    let g := vs.headD (.rat 0)
    let (rp, ep, dp) ← sqfParts (K.split f).1
    let (rq, eq, dq) ← sqfParts (K.split f).2
    let low ← factorIn d vs.tail (rp / rq)
    let fE := polyE (exprOfK (m + d) vs.tail) g
    let facs := dp.map (fun D => (fE D.1, (D.2 : ℤ))) ++ dq.map fun D => (fE D.1, -(D.2 : ℤ))
    let e : ℤ := (ep : ℤ) - eq
    if g.isExp then
      some ⟨low.c, low.logs ++ facs, low.exps ++ if e = 0 then [] else [(g.arg, e)]⟩
    else some ⟨low.c, low.logs ++ facs ++ if e = 0 then [] else [(g, e)], low.exps⟩

/-- The unit `ζ ∈ {1, −1}` that puts `ζ f` in the right half-plane at `x₀`, by the first box at the
precisions `64`, …, `4096` that fixes the sign of the real part: `ζ f` as an expression and
whether `ζ = −1`. -/
def signAt (x₀ : ℚ) (f : Expr) : Option (Expr × Bool) :=
  (f.refine x₀ (fun B => B.re.pos || B.re.negative) 64 7).map fun B =>
    if B.re.pos then (f, false) else (.neg f, true)

/-- The rule that splits the logarithm `g = log a` of a radical, with `v` the value of `a`:
`a = c Πᵢ fᵢ^{kᵢ} exp(Σⱼ eⱼ uⱼ)` by `factorIn`, checked by multiplying back. With `ζᵢ fᵢ` in the
right half-plane at `x₀`, `log a = Σᵢ kᵢ log(ζᵢ fᵢ) + Σⱼ eⱼ uⱼ + κ`, with `κ = log c′ + 2πik`
for `c′ = c Πᵢ ζᵢ^{kᵢ}`, and `k` read from an enclosure at `x₀`. -/
def radicalRule (A : List Expr) (x₀ : ℚ) {n : ℕ} (gens : List Expr) (g : Expr)
    (v : K (A.length + (n + 1))) : Except String (Expr × Expr) := do
  let some F := factorIn (m := A.length) (n + 1) (gens ++ [.x] ++ A) v
    | .error s!"radical of {g.arg.toStr}"
  let back := Expr.prodPow (F.logs ++ F.exps.map fun p => (.exp p.1, p.2))
  match evalIn A (n := n) gens back with
  | .ok w => if K.ofBase (A.length + (n + 1)) F.c * w = v then pure () else
      .error s!"radical of {g.arg.toStr}"
  | .error _ => .error s!"radical of {g.arg.toStr}"
  let some zs := F.logs.mapM fun p => (signAt x₀ p.1).map fun z => (z, p.2)
    | .error "an undecided sign"
  let neg : ℕ := ((zs.filter fun z => z.1.2 && z.2 % 2 != 0)).length
  let c' : K A.length := F.c * (-1) ^ neg
  let S := Expr.addE (Expr.sumE (zs.map fun z => Expr.scaleE z.2 (.log z.1.1)))
    (Expr.sumE (F.exps.map fun p => Expr.scaleE p.2 p.1))
  let R : Expr := if c' = 1 then .rat 0 else .log (exprOfK A.length A c')
  match kappaAt x₀ 1 (.add g (.neg S)) R with
  | none => .error "an undecided branch"
  | some κ => pure (g, Expr.addE S κ)

/-- The rules for an exponential `g` with argument value `a`, from the terms of its relation:
`u = κ + Σⱼ cⱼ ηⱼ` with `κ` constant, so `exp u = e^κ Πⱼ θⱼ^{cⱼ}`, with `κ` written in the atoms
`A`. Fractional coefficients on logarithms are radicals, split by `radicalRule` first, and
refused when that changes nothing. -/
def expRules (A : List Expr) (x₀ : ℚ) {n : ℕ} (gens : List Expr) (g : Expr)
    (a : K (A.length + (n + 1))) (terms : List (RelTerm A.length n)) :
    Except String (List (Expr × Expr)) :=
  match constValue (nc := A.length) (relKappa a terms) with
  | none => .error s!"no constant of {g.toStr}"
  | some κc =>
    let eκ : Expr := if κc = 0 then .rat 1 else .exp (exprOfK A.length A κc)
    let frac := terms.filter fun t => t.c.den ≠ 1
    match frac.filter fun t => !t.gen.isExp with
    | t :: rest => do
      let rs ← (t :: rest).mapM fun t => radicalRule A x₀ gens t.gen t.v
      match rs.filter fun r => r.1 ≠ r.2 with
      | [] => .error s!"radical of {t.gen.arg.toStr}"
      | rs => .ok rs
    | [] =>
      if frac.isEmpty then .ok [(g, Expr.mulE eκ (Expr.prodPow (wholeFactors terms)))] else
      match latticeRules g eκ (wholeFactors terms) frac with
      | some rs => .ok rs
      | none => .error s!"no lattice basis for {g.toStr}"

/-- `λ = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}` of a logarithm with argument value `a`, with `d` the common
denominator of the `cⱼ`: `exp(d κ) = λ` for `log a = Σⱼ cⱼ ηⱼ + κ`. -/
def logLam {n : ℕ} (a : K (m + (n + 1))) (terms : List (RelTerm m n)) : K (m + (n + 1)) :=
  a ^ relDen terms * (terms.map fun t => t.expEta ^ (-(t.c * (relDen terms : ℚ)).num)).prod

/-- The rule for a logarithm `g` with argument value `a`, from the terms of its relation:
`log a = Σⱼ cⱼ ηⱼ + κ`, with `d κ = log λ + 2πik`, `λ` read in `K m` and written in the atoms `A`,
and `k` read from an enclosure at `x₀`. -/
def logRules (A : List Expr) (x₀ : ℚ) {n : ℕ} (g : Expr) (a : K (A.length + (n + 1)))
    (terms : List (RelTerm A.length n)) : Except String (List (Expr × Expr)) :=
  match constValue (nc := A.length) (logLam a terms) with
  | none => .error s!"no constant of {g.toStr}"
  | some lc =>
    let R : Expr := if lc = 1 then .rat 0 else .log (exprOfK A.length A lc)
    let sum := Expr.sumE (terms.map fun t => Expr.scaleE t.c t.etaE)
    match kappaAt x₀ (relDen terms) (.add g (.neg sum)) R with
    | none => .error "an undecided branch"
    | some κ => .ok [(g, Expr.addE sum κ)]

/-- The generator `exp a` or `log a` as a monomial over the derivatives `v` below: `θ′ = a′ θ`
or `θ′ = a′ / a`. -/
def stepMonomial {k ng : ℕ} (v : Fin ng → K k) (isExp : Bool) (a : K k) : Monomial (K k) :=
  if isExp then .hexp (K.der v a) else .prim (K.der v a / a)

/-- The tower `t` with the generator `exp a`, or `log a`. -/
def stepTower {k : ℕ} (t : Tower m (k + 1)) (isExp : Bool) (a : K (m + (k + 1))) :
    Tower m (k + 2) :=
  if isExp then t.exp a else t.log a

/-- The rules that replace the generator `g` with argument value `a`, which fails its check over
the tower `b`, by the structure theorem: `w = Σⱼ cⱼ wⱼ` over the constants, for the logarithmic
derivatives `w` of `g` and `wⱼ` of the generators below, with rational `cⱼ`. For an exponential,
`constValue` checks that `κ` is constant; for a logarithm, the relation is checked in `K`. -/
def Built.relation (A : List Expr) (x₀ : ℚ) (b : Built A.length) (g : Expr)
    (a : K (A.length + (b.n + 1))) : Except String (List (Expr × Expr)) := do
  let ders := b.tower.derArray
  let D := K.der fun i : Fin (b.n + 1) => ders.getD i 0
  let vs ← b.gens.mapM fun h => evalIn A (n := b.n) b.gens h.arg
  let ws := (b.gens.zip vs).map fun (h, v) => logDer D h.isExp v
  let w := logDer D g.isExp a
  -- rational coefficients: each row over the constants as rational rows, solved over `ℚ`
  let qrows := (constRows (nc := A.length) (A.length + (b.n + 1)) (w :: ws)).flatMap ratRows
  match solveRows (nc := 0) (qrows.map (List.map fun q : ℚ => (q : K 0))) (ws.length + 1) [1]
  with
  | none => .error s!"no relation for {g.toStr}"
  | some x =>
    let cs := (x.drop 1).map fun s => -K.toRat s
    let terms : List (RelTerm A.length b.n) :=
      ((b.gens.zip (vs.zip cs)).zipIdx).map fun ((h, v, c), j) => ⟨h, v, c, j⟩
    if g.isExp then expRules A x₀ b.gens g a terms else
    -- the relation `w = Σⱼ cⱼ wⱼ`, checked in `K`
    if w ≠ relSum D terms then .error s!"no relation for {g.toStr}" else
    logRules A x₀ g a terms

/-- The tower with the generator `g` of argument value `a`, when the check of its step from the
level below passes. -/
def Built.push (b : Built m) (a : K (m + (b.n + 1))) (g : Expr) : Option (Built m) :=
  let d := b.tower.derArray
  let v : Fin (b.n + 1) → K (m + (b.n + 1)) := fun i => d.getD i 0
  if stepAdmissible b.tower.level (stepMonomial v g.isExp a) then
    some ⟨b.n + 1, stepTower b.tower g.isExp a, g :: b.gens⟩
  else none

/-- The tower with the generator `g`, when the check of its step passes; otherwise the rules
that replace it, by the structure theorem. -/
def Built.extend (A : List Expr) (x₀ : ℚ) (b : Built A.length) (g : Expr) :
    Except Stop (Built A.length) :=
  match evalIn A (n := b.n) b.gens g.arg with
  | .error s => .error (.refused s)
  | .ok a =>
    if !g.isExp && a = 0 then .error (.refused "the logarithm of 0") else
    match b.push a g with
    | some b' => .ok b'
    | none =>
      match b.relation A x₀ g a with
      | .ok rs => .error (.rules rs)
      | .error s => .error (.refused s)

/-- The tower of `e` over the atoms `A`, with its generators added one at a time, and the value
of `e` in its field; or how it stops. -/
def build (A : List Expr) (x₀ : ℚ) (e : Expr) :
    Except Stop ((b : Built A.length) × K (A.length + (b.n + 1))) :=
  match (e.generators []).foldlM (fun b g => b.extend A x₀ g) (⟨0, .x, []⟩ : Built A.length) with
  | .error s => .error s
  | .ok b =>
    match evalIn A (n := b.n) b.gens e with
    | .error s => .error (.refused s)
    | .ok f => .ok ⟨b, f⟩

end Build

end SympyProofs.Calculus.RischExpLogDecide
