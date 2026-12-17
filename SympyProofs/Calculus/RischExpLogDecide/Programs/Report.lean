module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Decide
public import SympyProofs.Calculus.RischExpLogDecide.Programs.Parser

/-! What the executable prints: the last tower, the answer in SymPy's syntax, with the constants
written by `constE` and the generators by `exprOfK`, and the phases of a case. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

namespace Final

/-- An element of the tower's field as an expression. -/
def exprOf (c : Final) (a : K c.C.Γ (c.b.n + 1)) : Expr :=
  exprOfK (constE c.C) _ (c.b.gens ++ [.x]) a

/-- A polynomial in `_z` over the tower's field, in SymPy's syntax. -/
def polyStr (c : Final) (P : Hex.DensePoly (K c.C.Γ (c.b.n + 1))) : String :=
  let ts := (List.range P.size).filterMap fun i =>
    if P.coeff i = 0 then none else
    let z := if i = 0 then "" else if i = 1 then "_z" else s!"_z**{i}"
    let a := (c.exprOf (P.coeff i)).toStr
    some (if i = 0 then a else if P.coeff i = 1 then z else s!"{a}*{z}")
  if ts.isEmpty then "0" else " + ".intercalate ts

/-- An answer `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` in SymPy's syntax: a root of a linear `Rⱼ` is
put in, and the others are a `RootSum`. -/
def answerStr (c : Final) (G : Elementary c.C.Γ (c.b.n + 1)) : String :=
  let logs := G.logs.map fun (R, S) =>
    if R.size = 2 ∧ R.coeff 1 = 1 then
      let β := c.exprOf (-R.coeff 0)
      (Expr.mulE β (.log (polyE c.exprOf β S))).toStr
    else s!"RootSum(Lambda(_z, {c.polyStr R}), Lambda(_z, _z*log({c.polyStr S})))"
  let v := if G.rational = 0 then [] else [(c.exprOf G.rational).toStr]
  if v ++ logs = [] then "0" else " + ".intercalate (v ++ logs)

/-- The lines that report the last tower. -/
def lines (c : Final) : List String :=
  s!"integrand: {c.e.toStr}" :: s!"tower: height {c.b.n + 1}" ::
    (c.C.A.map fun a => s!"atom: {a.toStr}") ++
      (if c.C.Γ.deg = 1 then [] else [s!"algebraic: {c.C.α.toStr}"]) ++
      (c.b.gens.reverse.map fun g => s!"generator: {g.toStr}")

/-- The check of an answer by differentiating it in the tower. -/
def check (c : Final) (G : Elementary c.C.Γ (c.b.n + 1)) : Bool :=
  let ders := c.b.tower.derArray
  G.deriv (K.der fun i : Fin (c.b.n + 1) => ders.getD i 0) == some c.f

end Final

/-- A case of the executable, reporting each phase to `status` as it starts: `building`, the
lines of the attempts, `integrating`, and `checking` for an elementary answer; then the answer,
and one final status: `elementary`, `nonelementary`, `wrong derivative`, `not regular`, with the
argument that is `0` or on the cut, or `refused`. -/
def decideCase (src : String) (x₀ : ℚ) (status : String → IO Unit) : IO Unit := do
  match Expr.parse src with
  | .error reason =>
    status s!"reason: {reason}"
    status "refused"
  | .ok e =>
    status "building"
    let (lines, a) := attempts e x₀
    lines.forM status
    match a with
    | .refused reason =>
      status s!"reason: {reason}"
      status "refused"
    | .notRegular a cut =>
      status (if cut then s!"cut: {a.toStr}" else s!"zero: {a.toStr}")
      status "not regular"
    | .pointFails =>
      status s!"reason: {x₀} is not decided regular"
      status "refused"
    | .final c =>
      c.lines.forM status
      status "integrating"
      match c.b.tower.integrate c.f with
      | .nonelementary => status "nonelementary"
      | .elementary G =>
        status "checking"
        if c.check G then
          status s!"answer: {c.answerStr G}"
          status "elementary"
        else status "wrong derivative"

end SympyProofs.Calculus.RischExpLogDecide
