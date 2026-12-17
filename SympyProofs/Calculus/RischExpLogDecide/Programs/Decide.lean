module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Tower

/-! The driver: `decide` as a pure function.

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
  `nonelementary`. -/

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

/-- The names of the variables of the tower's field: the generators, newest first, `x`, and the
constants. -/
def Final.vars (c : Final) : List Expr := c.b.gens ++ [.x] ++ c.C.names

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

end SympyProofs.Calculus.RischExpLogDecide
