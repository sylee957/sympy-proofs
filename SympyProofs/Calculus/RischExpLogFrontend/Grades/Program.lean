module

public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Program

/-! The grade of the independence of the atoms. `nonelementary` is decided in a tower whose
constants are indeterminates and at most one algebraic constant `α`, the first algebraic atom, `I`
or a radical, at a root of its minimal polynomial. So it speaks of the actual integrand when the
values of the other atoms are algebraically independent over `ℚ`, and so over the algebraic numbers.
`α` is not graded, and another algebraic atom has no grade. The independence has one grade,
Schanuel's conjecture, for the other atoms when they pass their checks in order, as a generator
passes its check, with the free constants last, each with `z = d cₖ` and `e^z = λ` from
`exp(d cₖ) = λ`, and `π` as `iπ`: the argument of each is written in the graded atoms before it
other than `π`; the `z` of an exponential lies outside the `ℚ`-span of the earlier `z`; no power of
its `e^z`, or of the argument of a logarithm, is a rational times integer powers of the earlier
`e^z`; the primes of the rational `e^z`, `p` for `log p` and a rational `λ`, are coprime; and `iπ`
occurs once. Atoms with one that fails, or that has no `z` in the atoms, have no grade, and the
first such atom is named with its check. Nothing is assumed. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

/-- Whether every atom that `c` mentions is in `l`. -/
def Expr.atomsIn (l : List ℕ) : Expr → Bool
  | .atom i => l.contains i
  | .add a b => a.atomsIn l && b.atomsIn l
  | .mul a b => a.atomsIn l && b.atomsIn l
  | .neg a => a.atomsIn l
  | .inv a => a.atomsIn l
  | .pow a _ => a.atomsIn l
  | .exp a => a.atomsIn l
  | .log a => a.atomsIn l
  | _ => true

/-- A free constant `cₖ` of a rewritten logarithm with `exp(d cₖ) = λ`: `(k, d, λ)`, with `λ`
written as a rational or in the atoms of the attempt that made it. -/
abbrev FreeLam : Type := ℕ × ℕ × Expr

/-- Whether an atom is a free constant. -/
def Atom.isFree : Atom → Bool
  | .free _ => true
  | _ => false

/-- Whether an atom is algebraic over `ℚ`: `I` or a radical. -/
def Atom.isAlgebraic : Atom → Bool
  | .I | .root _ _ => true
  | _ => false

/-- The index of the first algebraic atom, when there is one: the algebraic constant `α`. -/
def alphaIndex (atoms : Array Atom) : Option ℕ := atoms.findIdx? Atom.isAlgebraic

/-- The atoms that the grades cover, in order: those other than the free constants and `α`, then
the free constants. -/
def gradedAtoms (atoms : Array Atom) : List (Fin atoms.size) :=
  (List.finRange atoms.size).filter (fun i => !atoms[i].isFree && alphaIndex atoms != some i.val) ++
    (List.finRange atoms.size).filter fun i => atoms[i].isFree

/-- `(d, λ)` of the free constant `cₖ`, from the rewrites. -/
def lamOf (lams : List FreeLam) (k : ℕ) : Option (ℕ × Expr) :=
  (lams.find? fun q => q.1 == k).map (·.2)

/-- The atom `i` for the check: `atomZ`, with `π` as `iπ`, so `z = iπ` and `e^z = −1`, and for a
free constant `cₖ` with `exp(d cₖ) = λ`, `z = d cₖ` and `e^z = λ`, written in the atoms. -/
def gradedAtomZ (st : ConstState) (lams : List FreeLam) (i : Fin st.atoms.size) :
    Option (AtomZ st.atoms.size) :=
  match st.atoms[i] with
  | .free k => do
    let p ← lamOf lams k
    let c ← argIn (ePowL st.atoms) st p.2
    let w ← constK st.atoms.size c
    let gi ← constK st.atoms.size (.atom i)
    some ⟨false, (p.1 : K st.atoms.size) * gi, w, .mul (.num p.1) (.free k), p.2⟩
  | .pi => atomZ (ePowL st.atoms) st i .iPi
  | a => atomZ (ePowL st.atoms) st i a

/-- The atoms of the check of the atoms `gs`, when each has one. -/
def gradedZ (st : ConstState) (lams : List FreeLam) (gs : List (Fin st.atoms.size)) :
    Option (List (AtomZ st.atoms.size)) :=
  gs.mapM (gradedAtomZ st lams)

variable {m : ℕ}

/-- The support `|a| b` of a rational `a / b`: its primes are those of `a` and `b`. -/
def ratSupp (q : ℚ) : ℕ := q.num.natAbs * q.den

/-- The rational `q` that `e^z` of a free constant is, when it has a prime, so `q ≠ 0, ±1`. -/
def freeRat (az : AtomZ m) : Option ℚ :=
  match ratOfC az.ez with
  | some q => if 2 ≤ ratSupp q then some q else none
  | none => none

/-- Rows over `ℚ` as rows over `K 0`. -/
def rowsK (rows : List (List ℚ)) : List (List (K 0)) := rows.map (List.map Rat.cast)

/-- Whether `z` lies outside the `ℚ`-span of `zs`: the rows of `z = Σᵢ qᵢ zᵢ` have no
solution. -/
def outsideSpan (z : K m) (zs : List (K m)) : Bool :=
  (solveRows (nc := 0) (rowsK (ratRows (z :: zs))) (zs.length + 1) [1]).isNone

/-- Whether no power `c^M` with `M ≥ 1` is a rational times integer powers of `es`: the rows of
`∂c / c = Σᵢ qᵢ ∂eᵢ / eᵢ` in every atom have no solution. -/
def noPowerRelation (c : K m) (es : List (K m)) : Bool :=
  (solveRows (nc := 0) (rowsK (logDerRows (c :: es))) (es.length + 1) [1]).isNone

/-- Whether the argument `b` of an atom, written in the atoms of `st`, mentions only those of
`l`. -/
def argBelow (st : ConstState) (b : Expr) (l : List ℕ) : Bool :=
  match argIn (ePowL st.atoms) st b with
  | some c => c.atomsIn l
  | none => false

/-- The rational `e^z` of the graded atom at position `u`: `p` for `log p`, and `e^z` of a free
constant when it is a rational with a prime. -/
def ratAt (st : ConstState) (gs : List (Fin st.atoms.size)) (azs : List (AtomZ st.atoms.size))
    (u : ℕ) : Option ℚ :=
  match gs[u]?, azs[u]? with
  | some i, some az => match st.atoms[i] with
    | .logPrime p => some p
    | .free _ => freeRat az
    | _ => none
  | _, _ => none

/-- The checks of the graded atom at position `k` of `gs`, with `azs` their atoms for the check,
against the graded atoms before it, each with what its failure finds. An argument is written in
the earlier atoms other than `π`, which enters as `iπ`. -/
def gradeChecks (st : ConstState) (gs : List (Fin st.atoms.size))
    (azs : List (AtomZ st.atoms.size)) (k : ℕ) : List (String × Bool) :=
  match gs[k]?, azs[k]? with
  | some j, some az =>
    let earlier := gs.take k
    let args := (earlier.filter fun i => st.atoms[i] != .pi).map (·.val)
    let zs := (azs.take k).map (·.z)
    let es := (azs.take k).map (·.ez)
    let span := ("z in the span of the earlier z", outsideSpan az.z zs)
    let power := ("a power relation with the earlier e^z", noPowerRelation az.ez es)
    let below (b : Expr) := ("an argument outside the earlier atoms", argBelow st b args)
    let coprime (q : ℚ) := ("a prime of an earlier rational e^z",
      decide (2 ≤ ratSupp q) && (List.range k).all fun u =>
        match ratAt st gs azs u with
        | some q' => Nat.gcd (ratSupp q) (ratSupp q') == 1
        | none => true)
    match st.atoms[j] with
    | .ePow _ => [span, power]
    | .expOf b => [below b, span, power]
    | .logOf b => [below b, power]
    | .logPrime p => [coprime p]
    | .iPi | .pi =>
      [("iπ twice", earlier.all fun i => st.atoms[i] != .iPi && st.atoms[i] != .pi)]
    | .free _ => match freeRat az with
      | some q => [coprime q]
      | none => [below az.ezExpr, power]
    | _ => [("no check", false)]
  | _, _ => [("no atom", false)]

/-- Whether the graded atom at position `k` passes its checks. -/
def gradeCheck (st : ConstState) (gs : List (Fin st.atoms.size))
    (azs : List (AtomZ st.atoms.size)) (k : ℕ) : Bool :=
  (gradeChecks st gs azs k).all (·.2)

/-- The graded atom at position `k` with the first of its checks that fails. -/
def failedCheck (st : ConstState) (gs : List (Fin st.atoms.size))
    (azs : List (AtomZ st.atoms.size)) (k : ℕ) : String :=
  let check := ((gradeChecks st gs azs k).find? fun c => !c.2).elim "" (·.1)
  match gs[k]? with
  | some j => s!"{st.atoms[j].name}: {check}"
  | none => check

/-- Why the atom `i` has no atom for the check: a free constant with no `λ`, or with a `λ` that
is not written in the atoms, `I` or a radical other than `α`, or an argument that is not written
in the atoms. -/
def noZWhy (st : ConstState) (lams : List FreeLam) (i : Fin st.atoms.size) : String :=
  match st.atoms[i] with
  | .free k => if (lamOf lams k).isNone then "no λ" else "a λ not written in the atoms"
  | .I => "I, which is algebraic"
  | .root _ _ => "a radical, which is algebraic"
  | _ => "an argument not written in the atoms"

/-- Why the atoms of `st` have no grade, with `lams` the free constants of the rewrites: the first
graded atom with no atom for the check, or that fails a check, with the check. `none` when each
passes its checks, so that by Schanuel's conjecture the atoms are algebraically independent. -/
def noGrade (st : ConstState) (lams : List FreeLam) : Option String :=
  let gs := gradedAtoms st.atoms
  match gradedZ st lams gs with
  | none => some (match gs.find? fun i => (gradedAtomZ st lams i).isNone with
    | some i => s!"{st.atoms[i].name}: {noZWhy st lams i}"
    | none => "an atom with no z")
  | some azs =>
    match (List.range gs.length).find? fun k => !gradeCheck st gs azs k with
    | none => none
    | some k => some (failedCheck st gs azs k)

/-- The line that reports the grade of the atoms of an attempt, with `ng` why they have none;
none without atoms to grade. -/
def gradeLines (atoms : Array Atom) (ng : Option String) : List String :=
  if (gradedAtoms atoms).isEmpty then [] else
  match ng with
  | none => ["independence: Schanuel"]
  | some why => [s!"independence: none, {why}"]

/-- The grade of a `nonelementary` over `atoms`: Schanuel's conjecture, when there are atoms to
grade. -/
def verdictLines (atoms : Array Atom) : List String :=
  if (gradedAtoms atoms).isEmpty then [] else ["grade: Schanuel"]

end SympyProofs.Calculus.RischExpLogFrontend
