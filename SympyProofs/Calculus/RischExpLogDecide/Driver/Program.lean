module

public import SympyProofs.Calculus.RischExpLogDecide.Tower.Program

/-! The driver: `decide` as a pure function, and the lines that the executable prints.

* **The input**, when it has an `I`, has `I` and `π` paired in its products as `log(−1) = iπ`
  (`pairIPi`), which keeps values and regular points, so that `I · π` leaves no `I`.
* **An attempt** at a point `x₀`, for an integrand decided regular at `x₀`, decides its
  constants and builds its tower. The rules of a dependent generator, with their right sides
  decided regular at `x₀`, rewrite the integrand, which is decided regular again, and the attempt
  starts again, at most `16` times. The last attempt keeps the rules, which bound `I₀`.
* **The point** `x₀` is given. Its regularity is decided at each precision of `pointPrecs` until
  one decides the input and its rewrites regular. When a check finds a divisor, base of a
  negative power or argument of a logarithm that is `0` at `x₀`, or a logarithm on the cut, the
  answer is `not regular`; when no precision decides, the case is refused.
* **Real near `x₀`** (`realNear`). An argument `a` of a logarithm that is real and negative at
  `x₀` must be real near `x₀`. That is decided by the attempts from `a − ā`: in the last tower it
  is `0` exactly when it is `0` near `x₀`. Its own checks use the same test, at most
  `realDepth` deep.
* **The answer** is the core's integration in the last tower: `elementary` with the answer, or
  `nonelementary`. The answer is printed in SymPy's syntax, with the constants written by
  `constE` and the generators by `exprOfK`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

/-- The last attempt of a case: the point, the integrand after the rewrites and the constants
pass, the field of its constants, its tower, its value in the tower's field, and the rules of the
rewrites. -/
structure Final where
  /-- The point. -/
  x₀ : ℚ
  /-- The integrand, after the rewrites and the constants pass. -/
  e : Expr
  /-- The field of the constants. -/
  C : ConstField
  /-- The tower. -/
  b : Built C.Γ
  /-- The integrand in the field of the tower. -/
  f : K C.Γ (b.n + 1)
  /-- The rules of the rewrites, in order. -/
  rules : List (Expr × Expr)

/-- How the attempts at a point end. -/
inductive AttemptEnd
  /-- The point is not decided regular after a rewrite. -/
  | pointFails
  /-- The point is not regular, with an argument that is `0` there, or on the cut when `cut`. -/
  | notRegular (a : Expr) (cut : Bool)
  /-- Refused, with the reason. -/
  | refused (reason : String)
  /-- The last tower. -/
  | final (c : Final)

/-- A rule in SymPy's syntax. -/
def ruleLine (l : Expr × Expr) : String := s!"rewrite: {l.1.toStr} = {l.2.toStr}"

/-- The attempts at `x₀` from `e`, decided regular at `x₀`, after the rules `rs`, with boxes at
precision `p` and the oracle `real`, at most `fuel` times: the lines they report and how they
end. Each decides the constants of the integrand and builds its tower; the rules of a dependent
generator, with their right sides decided regular at `x₀`, rewrite the integrand, which is
decided regular at `x₀`, and the next attempt starts. -/
def attemptsAt (real : Expr → Option Bool) (x₀ : ℚ) (p : ℕ) :
    ℕ → List (Expr × Expr) → Expr → List String × AttemptEnd
  | 0, _, _ => ([], .refused "fuel exhausted among the dependent generators")
  | fuel + 1, rs, e =>
    match constants 30 e with
    | .error r => ([], .refused r)
    | .ok (e', C) =>
      match build C x₀ e' with
      | .ok ⟨b, f⟩ => ([], .final ⟨x₀, e', C, b, f, rs⟩)
      | .error (.refused r) => ([], .refused r)
      | .error (.rules ls) =>
        if !ls.all fun l => l.2.regularAt x₀ p real then ([], .pointFails) else
        if !(Expr.rewrite ls e').regularAt x₀ p real then ([], .pointFails) else
        let r := attemptsAt real x₀ p fuel (rs ++ ls) (Expr.rewrite ls e')
        (ls.map ruleLine ++ r.1, r.2)

/-- Whether `a` is real near `x₀`, decided at depth `d` with boxes at precision `p`: `a − ā`, with
the conjugate written by `conjE`, is decided regular at `x₀` with the oracle of depth `d − 1`,
and its attempts end in a tower where it is `0` exactly when it is `0` near `x₀`. -/
def realNear : ℕ → ℚ → ℕ → Expr → Option Bool
  | 0, _, _, _ => none
  | d + 1, x₀, p, a =>
    let g := Expr.add a (.neg (a.conjE (BoxConsts.make p) x₀ p))
    match g.certify (BoxConsts.make p) x₀ p (realNear d x₀ p) with
    | .ok _ =>
      match (attemptsAt (realNear d x₀ p) x₀ p 16 [] g).2 with
      | .final c => some (decide (c.f = 0))
      | _ => none
    | .error _ => none

/-- The depth of the oracle `realNear` of a case. -/
def realDepth : ℕ := 3

/-- The attempts at `x₀` from the input `e` at the precisions `ps` in turn, until one decides
`e` and its rewrites regular, with `reason` for the refusal when none does. A check of `e` that
finds an argument that is `0` at `x₀`, or a logarithm on the cut, ends them as not regular. -/
def attemptsFrom (e : Expr) (x₀ : ℚ) (reason : String) : List ℕ → List String × AttemptEnd
  | [] => ([], .refused reason)
  | p :: ps =>
    match e.certify (BoxConsts.make p) x₀ p (realNear realDepth x₀ p) with
    | .error (.zero a) => ([], .notRegular a false)
    | .error (.cut a) => ([], .notRegular a true)
    | .error (.undecided a) =>
      attemptsFrom e x₀ s!"{x₀} is not decided regular at {a.toStr}" ps
    | .ok _ =>
      match attemptsAt (realNear realDepth x₀ p) x₀ p 16 [] e with
      | (_, .pointFails) =>
        attemptsFrom e x₀ s!"a rewrite is not decided regular at {x₀}" ps
      | (ls, r) => (ls, r)

/-- The attempts of a case at `x₀`, at the precisions of `pointPrecs`, from the input with `I`
and `π` paired as `log(−1)`. -/
def attempts (e : Expr) (x₀ : ℚ) : List String × AttemptEnd :=
  attemptsFrom e.pairIPi x₀ s!"{x₀} is not decided regular" pointPrecs

/-- The answer of a case. -/
inductive Decision
  /-- An elementary integral in the last tower. -/
  | elementary (c : Final) (G : Elementary c.C.Γ (c.b.n + 1))
  /-- No elementary integral in the last tower. -/
  | nonelementary (c : Final)
  /-- The point is not regular, with an argument that is `0` there, or on the cut when `cut`. -/
  | notRegular (a : Expr) (cut : Bool)
  /-- Refused, with the reason. -/
  | refused (reason : String)

/-- **The decision.** For an integrand `e` and a point `x₀`: the attempts, then the core's
integration in the last tower. -/
def decide (e : Expr) (x₀ : ℚ) : Decision :=
  match (attempts e x₀).2 with
  | .final c =>
    match c.b.tower.integrate c.f with
    | .elementary G => .elementary c G
    | .nonelementary => .nonelementary c
  | .notRegular a cut => .notRegular a cut
  | .refused r => .refused r
  | .pointFails => .refused s!"{x₀} is not decided regular"

namespace Final

/-- The names of the variables of the tower's field: the generators, newest first, `x`, and the
constants. -/
def vars (c : Final) : List Expr := c.b.gens ++ [.x] ++ c.C.names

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
