module

public import SympyProofs.Calculus.RischExpLogFrontend.Atoms.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Tower.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Alpha

/-! The constants as a checked tower. Each atom has a `z` with `e^z` in the field of the earlier
atoms: the argument of an exponential, a logarithm itself, `1/L` for `e^{1/L}`. An atom passes its
check when its `z` is not related to the earlier ones over `ℚ`, in `K m` with the atoms as
variables:

* **Exponentials.** `z = q₀ + Σᵢ qᵢ zᵢ` by rows over `ℚ`. Then
  `exp z = exp(q₀ + Σ qᵢ zᵢ over the logarithms) · Πᵢ (exp zᵢ)^{qᵢ} over the exponentials`, an
  identity, with a lattice basis for fractional `qᵢ` on the exponentials, as for a dependent
  generator.
* **Logarithms.** `log c` with `c^M = r Πᵢ wᵢ^{kᵢ}` over the `wᵢ = e^{zᵢ}` and a rational `r`: by
  rows over `ℚ` of the partial logarithmic derivatives in each atom, which vanish exactly on the
  constants of `K m`, the rationals. Then `log c = (log r + Σᵢ kᵢ zᵢ) / M` when `c`, `r` and every
  `wᵢ` are positive by their syntax, so that no branch is crossed.

Each relation is checked in `K` by multiplying back. A dependent constant gives laws that rewrite
the integrand, after which the case starts again. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

/-- A constant written in the atoms, in `K m` with atom `i` as variable `i`. -/
def constK (m : ℕ) : Expr → Option (K m)
  | .num k => some (k : K m)
  | .atom i => if h : i < m then some (K.gen ⟨i, h⟩) else none
  | .add a b => do return (← constK m a) + (← constK m b)
  | .mul a b => do return (← constK m a) * (← constK m b)
  | .neg a => do return -(← constK m a)
  | .inv a => do
    let v ← constK m a
    if v == 0 then none else return v⁻¹
  | .pow a k => do
    let v ← constK m a
    if v == 0 && k < 0 then none else return v ^ k
  | _ => none

/-- An atom for the check: `z` and `e^z` in `K m`, and as parsed, `Z` with the value of `z` and
`E` with the value of `e^z`. The atom is `e^z` for an exponential and `z` for a logarithm. -/
structure AtomZ (m : ℕ) where
  /-- Whether the atom is `e^z`. -/
  isExp : Bool
  /-- `z` in `K m`. -/
  z : K m
  /-- `e^z` in `K m`. -/
  ez : K m
  /-- `z` as parsed. -/
  zExpr : Expr
  /-- `e^z` as parsed. -/
  ezExpr : Expr

/-- The `L` of an atom `e^{1/L}`. -/
def ePowOf : Atom → Option ℕ
  | .ePow L => some L
  | _ => none

/-- The `L` of the atom `e^{1/L}`, and `1` without one. -/
def ePowL (atoms : Array Atom) : ℕ := (atoms.findSome? ePowOf).getD 1

/-- The argument `a` of an atom written in the atoms of `st`, when it has no atom and that adds
none. -/
def argIn (L : ℕ) (st : ConstState) (a : Expr) : Option Expr :=
  if !a.atomFree then none else
  match (constants L a).run st with
  | .ok (c, st') => if st'.atoms.size == st.atoms.size then some c else none
  | .error _ => none

/-- The atom `i` for the check; `none` for one without a `z`, `π`, `I`, a radical and a free
constant, and for an argument that cannot be written in the atoms. -/
def atomZ (L : ℕ) (st : ConstState) (i : ℕ) (a : Atom) : Option (AtomZ st.atoms.size) := do
  let gi ← constK st.atoms.size (.atom i)
  match a with
  | .ePow L' =>
    some ⟨true, ((1 / (L' : ℚ) : ℚ) : K st.atoms.size), gi, Expr.ofRat (1 / (L' : ℚ)),
      a.toExpr⟩
  | .logPrime p => some ⟨false, gi, (p : K st.atoms.size), a.toExpr, .num p⟩
  | .iPi => some ⟨false, gi, -1, a.toExpr, .neg (.num 1)⟩
  | .expOf b => do
    let z ← constK st.atoms.size (← argIn L st b)
    some ⟨true, z, gi, b, a.toExpr⟩
  | .logOf b => do
    let w ← constK st.atoms.size (← argIn L st b)
    some ⟨false, gi, w, a.toExpr, b⟩
  | _ => none

variable {m : ℕ}

/-- The relation `z = q₀ + Σᵢ qᵢ zᵢ` over `ℚ`, from rows over `ℚ` with the coefficient of `z`
set to `1`, and checked in `K`: `(q₀, [qᵢ])`. -/
def zRelation (z : K m) (zs : List (K m)) : Option (ℚ × List ℚ) := do
  let rows := ratRows (z :: 1 :: zs)
  let x ← solveRows (nc := 0) (rows.map (·.map fun q => (q : K 0))) (zs.length + 2) [1]
  let cs := (x.drop 1).map fun s => -K.toRat s
  let q₀ := cs.headD 0
  let qs := cs.drop 1
  if z == (q₀ : K m) + ((qs.zip zs).map fun t => (t.1 : K m) * t.2).sum then some (q₀, qs)
  else none

/-- `q₀ + Σᵢ qᵢ Zᵢ` over the given atoms, as parsed. -/
def zSum (q₀ : ℚ) (ts : List (AtomZ m × ℚ)) : Expr :=
  ts.foldl (fun acc t => .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) (Expr.ofRat q₀)

/-- A fractional term of a relation of an exponential, with its index, as a term of a lattice. -/
def fracTerm (x : (AtomZ m × ℚ) × ℕ) : RelTerm 0 0 :=
  ((⟨true, x.1.1.zExpr, x.1.1.zExpr⟩, 0, x.1.2), x.2)

/-- The outcome of the check of an exponential `exp b`, with `b` written in the atoms as `c` and
`z` its value, over the earlier atoms `zs` other than `e^{1/L}`: `none` when `z` is not related to
the `zᵢ`; `some none` when it is, with a fractional coefficient on a logarithm, a radical; and
otherwise its laws, `exp b = exp(q₀ + Σ qᵢ Zᵢ) Π (exp zᵢ)^{qᵢ}`, the sum over the logarithms and
the product over the exponentials, by the lattice of the fractional `qᵢ` when there are some. -/
def expLaws (b c : Expr) (z : K m) (zs : List (AtomZ m)) : Option (Option (List Rule)) := do
  let rel ← zRelation z (zs.map (·.z))
  let terms := zs.zip rel.2
  let logPart := terms.filter fun t => !t.1.isExp && t.2 != 0
  if logPart.any fun t => t.2.den != 1 then return none
  let eκ : Expr := if logPart.isEmpty && rel.1 == 0 then .num 1 else .exp (zSum rel.1 logPart)
  let expPart := terms.filter fun t => t.1.isExp && t.2 != 0
  let whole := (expPart.filter fun t => t.2.den == 1).map fun t => (t.1.ezExpr, t.2.num)
  let frac := expPart.filter fun t => t.2.den != 1
  if frac.isEmpty then return some [((true, b), .mul eκ (prodPow whole))]
  return latticeRules (nc := 0) (n := 0) ⟨true, c, b⟩ eκ whole (frac.zipIdx.map fracTerm)

/-- The partial derivative in the atom `t` of `K m`. -/
def partialK (t : Fin m) : K m → K m := K.der (ng := m) fun i => if i = t then 1 else 0

/-- The rows over `ℚ` of `Σⱼ xⱼ ∂ₜ vⱼ / vⱼ = 0` in every atom `t`. -/
def logDerRows (vs : List (K m)) : List (List ℚ) :=
  (List.finRange m).flatMap fun t => ratRows (vs.map fun v => partialK t v / v)

/-- `log b` written as `(log r + Σᵢ kᵢ Zᵢ) / M`, over the factors with `kᵢ ≠ 0`. -/
def logLawRhs (M : ℕ) (r : ℚ) (ts : List (AtomZ m × ℤ)) : Expr :=
  .mul (Expr.ofRat (1 / (M : ℚ))) (ts.foldl (fun acc t =>
    if t.2 == 0 then acc else .add acc (.mul (Expr.ofRat t.2) t.1.zExpr)) (.log (Expr.ofRat r)))

/-- Whether `log(e^z) = z` and `e^z > 0` hold by the syntax of an atom: `z` real for an
exponential, `e^z` positive for a logarithm. -/
def AtomZ.positive (a : AtomZ m) : Bool :=
  if a.isExp then a.zExpr.realPos.1 else a.ezExpr.realPos.2

/-- The outcome of the check of a logarithm `log b` with `b` of value `c`, over the earlier
atoms `ws` whose `e^z` is not rational: `none` when it passes, `some none` when it is related to
them but crosses a branch, and `some (some rules)` with its law. -/
def logLaws (b : Expr) (c : K m) (ws : List (AtomZ m)) : Option (Option (List Rule)) :=
  if c == 0 then none else
  match solveRows (nc := 0) ((logDerRows (c :: ws.map (·.ez))).map (·.map fun q => (q : K 0)))
      (ws.length + 1) [1] with
  | none => none
  | some x =>
    let qs := (x.drop 1).map fun s => -K.toRat s
    let M : ℕ := qs.foldl (fun l q => Nat.lcm l q.den) 1
    let ks : List ℤ := qs.map fun q => (q * (M : ℚ)).num
    let prod := ((ws.zip ks).map fun t => t.1.ez ^ t.2).prod
    match ratOfC (c ^ M / prod) with
    | none => none
    | some r =>
      if c ^ M != (r : K m) * prod then none else
      if b.realPos.2 && decide (0 < r) &&
          (ws.zip ks).all (fun t => t.2 == 0 || t.1.positive) then
        some (some [((false, b), logLawRhs M r (ws.zip ks))])
      else some none

/-- The check of an atom against the earlier ones. -/
inductive AtomCheck
  /-- No check: `e^{1/L}`, `log p`, `iπ`, `π`, `I`, a radical and a free constant. -/
  | base
  /-- It passes its check. -/
  | independent
  /-- It is related to the earlier atoms, with the laws that rewrite it. -/
  | laws (rs : List Rule)
  /-- It is related to the earlier atoms, but the law would cross a branch. -/
  | branch
  /-- It is related to the earlier atoms by a fractional power of a logarithm, a radical. -/
  | radical
  /-- Its argument cannot be written in the atoms. -/
  | undecided

/-- The check of the atom `j` of `st` against the atoms before it. -/
def checkAtom (st : ConstState) (j : ℕ) : AtomCheck :=
  let L := ePowL st.atoms
  let earlier := (st.atoms.toList.zipIdx.take j).filterMap fun (a, i) => atomZ L st i a
  match st.atoms[j]? with
  | some (.expOf b) =>
    match argIn L st b with
    | none => .undecided
    | some c =>
      match constK st.atoms.size c with
      | none => .undecided
      | some z =>
        match expLaws b c z (earlier.filter fun a => a.zExpr.ratValue.isNone) with
        | none => .independent
        | some none => .radical
        | some (some rs) => .laws rs
  | some (.logOf b) =>
    match argIn L st b with
    | none => .undecided
    | some c =>
      match constK st.atoms.size c with
      | none => .undecided
      | some w =>
        match logLaws b w (earlier.filter fun a => a.isExp || a.ezExpr.ratValue.isNone) with
        | none => .independent
        | some none => .branch
        | some (some rs) => .laws rs
  | _ => .base

/-- The checks of the atoms of `st`, in order, computed once for an attempt. -/
def atomChecks (st : ConstState) : List AtomCheck :=
  (List.range st.atoms.size).map (checkAtom st)

/-- The laws of the first dependent atom among the checks `cs`; `none` when no atom has laws. -/
def lawsOf (cs : List AtomCheck) : Option (List Rule) :=
  cs.findSome? fun c => match c with
    | .laws rs => some rs
    | _ => none

/-- The laws of the first dependent atom of `st`, in order; `none` when no atom has laws. -/
def constLaws (st : ConstState) : Option (List Rule) := lawsOf (atomChecks st)

/-- The line that reports an atom and its check. -/
def atomLine (a : Atom) : AtomCheck → String
  | .base => s!"atom: {a.name}"
  | .independent => s!"atom: {a.name}, independent of the atoms before it"
  | .laws _ => s!"atom: {a.name}, dependent"
  | .branch => s!"atom: {a.name}, related to the atoms before it across a branch"
  | .radical => s!"atom: {a.name}, related to the atoms before it by a fractional power"
  | .undecided => s!"atom: {a.name}, undecided"

/-- The lines that report the atoms of `st` with their checks `cs`. -/
def atomLines (st : ConstState) (cs : List AtomCheck) : List String :=
  (st.atoms.toList.zip cs).map fun p => atomLine p.1 p.2

/-- A law of a dependent constant in SymPy's syntax. -/
def lawLine (r : Rule) : String :=
  s!"dependent: {if r.1.1 then "exp" else "log"}({r.1.2.toStr}) = {r.2.toStr}"

/-- The lines that report the generators of a tower, oldest first, each passing its check. -/
def genLines {pα : Hex.DensePoly ℤ} [Alpha pα] {nc : ℕ} (b : Built nc) : List String :=
  b.gens.reverse.map fun g =>
    s!"generator: {if g.isExp then "exp" else "log"}({g.raw.toStr}), independent of those below"

end SympyProofs.Calculus.RischExpLogFrontend
