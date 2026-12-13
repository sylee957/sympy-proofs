module

public import SympyProofs.Calculus.RischExpLogFrontend.Atoms.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Tower.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Grades.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Program

/-! The driver: an integrand in SymPy's syntax, its atoms, its tower, and the verified
integrator over its constant field. A dependent generator rewrites the integrand and the case
starts again. The answer is checked by differentiating it in the tower. `runCase` is the case
as a pure function, and `integralCase` prints it, each phase as it starts.

The rule `log a = r` of a dependent logarithm holds up to a constant, `log a − r`, which with
principal branches can differ between intervals. So the rule is `log a = r + cₖ`, with a free
constant `cₖ`: a new atom, which is a parameter and not an assumption. An answer `F(x, cₖ)` for
every constant `cₖ` is, with `cₖ` put back as `log a − r`, an antiderivative on every interval
where it is defined: on each one, `cₖ` has a value, and `F` can have a pole there. The rule has
`exp(d cₖ) = λ` for a constant `λ`, by which later attempts grade `cₖ` as `log λ`; when `λ` is
`±1` or depends on the other constants, `cₖ` fails its check, and `nonelementary` is rejected. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog


/-- The atom `γᵢ` of `ℚ(γ₁, …, γₘ)`, the variable `i` of the constants `K m`, and `0` past the
atoms, as their values are. -/
def gammaAtom : (m : ℕ) → ℕ → K m
  | 0, _ => 0
  | m + 1, i => if h : i < m + 1 then K.gen ⟨i, h⟩ else 0

/-- `Σᵢ aᵢ γ_offⁱ` for the coefficients `aᵢ` of `P`, each written by `coef`, without the zero
ones. -/
def polyExpr {k : ℕ} (γ : ℕ → Expr) (off : ℕ) (coef : K k → Expr) (P : Hex.DensePoly (K k)) :
    Expr :=
  (List.range P.size).foldl (fun acc i =>
    let a := P.coeff i
    if a == 0 then acc else
    let t := if i == 0 then coef a
      else .mul (coef a) (if i == 1 then γ off else .pow (γ off) (i : ℤ))
    if acc == .num 0 then t else .add acc t) (.num 0)

/-- A constant of `K k` as an expression, with `γ (off + i)` for its variable `i`: the coprime
numerator and monic denominator in variable `0`, by `split`, with their coefficients one variable
down. -/
def constExpr (γ : ℕ → Expr) : (k : ℕ) → ℕ → K k → Expr
  | 0, _, c => Expr.ofRat (K.toRat c)
  | k + 1, off, c =>
    let sp := K.split c
    let poly := polyExpr γ off (constExpr γ k (off + 1))
    if sp.2.size == 1 then poly sp.1 else .mul (poly sp.1) (.inv (poly sp.2))

/-- The constants of `K m`, for the atoms `atoms` with `m` of them, written in their
expressions. -/
def atomConst (atoms : Array Atom) (c : K atoms.size) : Option Expr :=
  some (constExpr ((atoms.map Atom.toExpr).getD · (.num 0)) atoms.size 0 c)

/-- The line that reports the constant field of the atoms. -/
def constantLines (atoms : Array Atom) : List String :=
  [s!"constants: {constantField atoms}"]

/-- How an attempt at an integrand ends. -/
inductive AttemptEnd
  /-- The case stops, `out of scope` or `rejected`, with a reason. -/
  | stop (status reason : String)
  /-- The rules of a dependent generator, to start again, with `d` and `λ` of the rule of a
  logarithm. -/
  | rules (rs : List Rule) (lam : Option (ℕ × Expr))
  /-- The laws of a dependent constant, to start again. -/
  | laws (ls : List Rule)
  /-- The tower over the constants of the atoms, with the integrand in its field, and why the
  atoms have no grade, `none` when they pass their checks. -/
  | tower (atoms : Array Atom) (b : Built atoms.size) (f : K (atoms.size + (b.n + 1)))
      (noGrade : Option String)

/-- One attempt at an integrand `e`, with `lams` the free constants of the rewrites so far: its
constants and their checks, with the lines that report them, and the laws of a dependent
constant, or the grade of its atoms and its tower with the lines of its generators, or the rules
of a dependent generator. -/
def attemptAt (lams : List FreeLam) (e : Expr) : List String × AttemptEnd :=
  if !e.atomFree then ([], .stop "out of scope" "an integrand with atoms") else
  match withAtoms e with
  | .error reason => ([], .stop "out of scope" reason)
  | .ok (e', st) =>
    match atomCount st.atoms with
    | .error reason => ([], .stop "out of scope" reason)
    | .ok _ =>
      let cs := atomChecks st
      let lines := constantLines st.atoms ++ atomLines st cs
      match lawsOf cs with
      | some ls => (lines, .laws ls)
      | none =>
        let ng := noGrade st lams
        let lines := lines ++ gradeLines st.atoms ng
        match buildIn (gammaAtom st.atoms.size) (atomConst st.atoms) st.raw e' with
        | .error stop =>
          (lines, if stop.rules.isEmpty then .stop stop.status stop.reason
            else .rules stop.rules stop.lam)
        | .ok ⟨b, f⟩ => (lines ++ genLines b, .tower st.atoms b f ng)

/-- The rules with a free constant `c_{k + i}` added to the `i`-th when it rewrites a
logarithm. -/
def withFree (k : ℕ) (rules : List Rule) : List Rule :=
  rules.zipIdx.map fun (r, i) => if r.1.1 then r else (r.1, .add r.2 (.free (k + i)))

/-- The first index of a free constant in neither `e` nor `rules`. -/
def freeStart (e : Expr) (rules : List Rule) : ℕ :=
  rules.foldl (fun k r => max k (max r.1.2.nextFree r.2.nextFree)) e.nextFree

/-- The first index of a free constant past those of `λ`. -/
def lamFree (lam : Option (ℕ × Expr)) : ℕ := (lam.map fun p => p.2.nextFree).getD 0

/-- The free constants of the rewrites with the one of `λ`: `cₖ` with `exp(d cₖ) = λ`. -/
def addLam (lams : List FreeLam) (k : ℕ) : Option (ℕ × Expr) → List FreeLam
  | some (d, E) => lams ++ [(k, d, E)]
  | none => lams

/-- The line that reports the free constant `cₖ` of a rewrite with `exp(d cₖ) = λ`. -/
def lamLines (k : ℕ) : Option (ℕ × Expr) → List String
  | some (d, E) => [s!"free constant: exp({d} * c{k}) = {E.toStr}"]
  | none => []

/-- The first index of a free constant past those of the rules, from `k` on. -/
def freeAfter (k : ℕ) (rules : List Rule) : ℕ :=
  rules.foldl (fun n r => max n r.2.nextFree) k

/-- The integrand rewritten by the rules, and its constants simplified. -/
def rewriteWith (e : Expr) (rules : List Rule) : Expr :=
  simpConst (rules.foldl (fun e r => e.rewrite r) e)

/-- A rewrite in SymPy's syntax. -/
def ruleLine (r : Rule) : String :=
  s!"rewrite: {if r.1.1 then "exp" else "log"}({r.1.2.toStr}) = {r.2.toStr}"

/-- The attempts at `e`, at most `fuel` times, with `next` the first index of a free constant
not yet used and `lams` the free constants of the rewrites so far: the lines they report, the
rewrites, each with its free constants, and how they end. The rules of each dependent generator
rewrite the integrand, with a free constant for each rewritten logarithm, in neither the
integrand nor its rules nor its `λ`, and the case starts again. -/
def attemptsFrom : ℕ → ℕ → List FreeLam → Expr → List String × List (List Rule) × AttemptEnd
  | 0, _, _, _ => ([], [], .stop "rejected" "too many dependent generators")
  | fuel + 1, next, lams, e =>
    match attemptAt lams e with
    | (lines, .rules rs lam) =>
      let k := max next (max (freeStart e rs) (lamFree lam))
      let rs' := withFree k rs
      let r := attemptsFrom fuel (freeAfter k rs') (addLam lams k lam) (rewriteWith e rs')
      (lines ++ rs'.map ruleLine ++ lamLines k lam ++ r.1, rs' :: r.2.1, r.2.2)
    | (lines, .laws ls) =>
      let r := attemptsFrom fuel next lams (rewriteWith e ls)
      (lines ++ ls.map lawLine ++ r.1, r.2.1, r.2.2)
    | (lines, a) => (lines, [], a)

/-- The integrand of the first attempt: `I` and `π` paired, and its constants simplified. -/
def startOf (e : Expr) : Expr := simpConst (if e.hasI then pairIPi e else e)

/-- The attempts of the case of `e`: at most 16, from the integrand `startOf e`, with the free
constants of the rewrites past those of `e`. -/
def attemptsOf (e : Expr) : List String × List (List Rule) × AttemptEnd :=
  attemptsFrom 16 e.nextFree [] (startOf e)

/-- The check of an answer `G` by differentiating it in the tower: `G′ = f`. -/
def checkAnswer {nc : ℕ} (b : Built nc) (G : Elementary (nc + (b.n + 1)))
    (f : K (nc + (b.n + 1))) : Bool :=
  let ders := b.tower.derArray
  G.deriv (K.der fun i : Fin (b.n + 1) => ders.getD i 0) == some f

/-- How a case ends. -/
inductive CaseEnd
  /-- The case stops, `out of scope` or `rejected`, with a reason. -/
  | stop (status reason : String)
  /-- No elementary integral, in the last tower, over atoms that pass their checks, so that by
  Schanuel's conjecture their values are algebraically independent. -/
  | nonelementary (atoms : Array Atom) (b : Built atoms.size)
  /-- An answer `G` in the last tower, with the result of its check. -/
  | answer (atoms : Array Atom) (b : Built atoms.size) (G : Elementary (atoms.size + (b.n + 1)))
      (checked : Bool)

/-- A case: the lines it reports, the rewrites, each with its free constants, and its end. -/
structure Case where
  /-- The lines reported before the end. -/
  lines : List String
  /-- The rewrites, each with its free constants. -/
  rewrites : List (List Rule)
  /-- How the case ends. -/
  ending : CaseEnd

/-- The case of the parsed integrand `e`, as a pure function: the attempts, then integration in
the last tower and the check of the answer. `nonelementary` over dependent atoms is rejected.
`integralCase` prints it, phase by phase. -/
def runCase (e : Expr) : Case :=
  let (lines, rws, a) := attemptsOf e
  { lines, rewrites := rws, ending := match a with
    | .stop status reason => .stop status reason
    | .rules _ _ | .laws _ => .stop "rejected" "too many dependent generators"
    | .tower atoms b f ng =>
      match b.tower.integrate f with
      | .nonelementary =>
        match ng with
        | none => .nonelementary atoms b
        | some why => .stop "rejected" s!"nonelementary over constants with no grade, {why}"
      | .elementary G => .answer atoms b G (checkAnswer b G f) }

/-- Parse an integrand, find its constant field, and integrate over it, reporting each phase to
`status` as it starts: `runCase`, phase by phase. -/
def integralCase (src : String) (status : String → IO Unit) : IO Unit := do
  match Expr.parse src with
  | .error reason =>
    status s!"reason: {reason}"
    status "out of scope"
  | .ok e =>
    status "building"
    let (lines, _, a) := attemptsOf e
    lines.forM status
    match a with
    | .stop st reason =>
      status s!"reason: {reason}"
      status st
    | .rules _ _ | .laws _ =>
      status "reason: too many dependent generators"
      status "rejected"
    | .tower atoms b f ng =>
      status s!"tower: height {b.n + 1}"
      status "integrating"
      match b.tower.integrate f with
      | .nonelementary =>
        match ng with
        | none =>
          (verdictLines atoms).forM status
          status "nonelementary"
        | some why =>
          status s!"reason: nonelementary over constants with no grade, {why}"
          status "rejected"
      | .elementary G =>
        status "checking"
        status (if checkAnswer b G f then "verified" else "wrong derivative")

end SympyProofs.Calculus.RischExpLogFrontend
