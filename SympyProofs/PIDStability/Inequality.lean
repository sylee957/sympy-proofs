import HexPolyZ.IntegerPolynomial
import HexRealRootsTheory.LiteralChain
import SympyProofs.PIDStability.Evaluate

/-!
# Linear inequalities with exact coefficients

The coefficients of an inequality are rational numbers, or rational polynomials evaluated at one
real root of an integer polynomial. The root is named by the polynomial and an interval that holds
no other root of it.

`Holds` reads a list of lists of inequalities as a statement about two real numbers.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

/-- The only root of `poly` in the half-open interval `(lower, upper]`. -/
structure RealRoot where
  poly : ZPoly
  interval : DyadicInterval

/-- A strict linear inequality in the gains `k_i` and `k_d`. -/
inductive Inequality where
  /-- `0 < constant + ki * k_i + kd * k_d`. -/
  | rational (constant ki kd : ℚ)
  /-- `0 < constant(u) + ki(u) * k_i + kd(u) * k_d`, where `u` is the root. -/
  | algebraic (constant ki kd : DensePoly ℚ) (root : RealRoot)

/-! ### Meaning -/

/-- A rational polynomial as a real one. -/
noncomputable def ratToReal (p : DensePoly ℚ) : ℝ[X] :=
  (HexPolyTheory.toPolynomial p).map (algebraMap ℚ ℝ)

/-- The inequality as a statement about the gains. -/
def Inequality.Holds (ki kd : ℝ) : Inequality → Prop
  | .rational c a b => 0 < c + a * ki + b * kd
  | .algebraic c a b root => ∃ u : ℝ,
      Literal.InInterval root.interval u ∧ (toPolyℝ root.poly).eval u = 0 ∧
      0 < (ratToReal c).eval u + (ratToReal a).eval u * ki + (ratToReal b).eval u * kd

/-- The gains satisfy every inequality of at least one of the lists. -/
def Holds (ki kd : ℝ) (regions : List (List Inequality)) : Prop :=
  ∃ region ∈ regions, ∀ i ∈ region, i.Holds ki kd

/-- The interval holds exactly one root of the polynomial. -/
def RealRoot.Named (a : RealRoot) : Prop :=
  ∃! x, (toPolyℝ a.poly).IsRoot x ∧ Literal.InInterval a.interval x

/-- The root in the inequality, if there is one, is the only one in its interval. -/
def Inequality.Named : Inequality → Prop
  | .rational .. => True
  | .algebraic _ _ _ root => root.Named

/-! ### Construction -/

/-- Multiplication of the right-hand side by an integer. -/
def Inequality.scale (e : ℤ) : Inequality → Inequality
  | rational c a b => rational (e * c) (e * a) (e * b)
  | algebraic c a b root =>
    algebraic (DensePoly.scale (e : ℚ) c) (DensePoly.scale (e : ℚ) a) (DensePoly.scale (e : ℚ) b)
      root

/-- Bisection for the first integer in `(lo, hi]` that passes a monotone test. -/
def firstInt (test : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, _, hi => hi
  | n + 1, lo, hi =>
    if hi - lo ≤ 1 then hi
    else if test ((lo + hi) / 2) then firstInt test n lo ((lo + hi) / 2)
    else firstInt test n ((lo + hi) / 2) hi

/-- The only rational number that can be the root. A rational root is a multiple of the inverse of
the leading coefficient, and the polynomial changes sign there. The search is for an integer root of
`monicScale`. -/
def RealRoot.candidate (a : RealRoot) : ℚ :=
  let d := a.poly.leadingCoeff.natAbs
  let scaled := monicScale a.poly
  let upper := a.interval.upper.toRat
  let last := signAt a.poly upper
  if last = 0 then upper else
    let lo := (a.interval.lower.toRat * d).floor
    let hi := (upper * d).floor
    firstInt (fun m => 0 ≤ last * scaled.eval m) ((hi - lo).toNat.log2 + 2) lo hi / d

/-- The root as a rational number, if it is found to be one. -/
def RealRoot.rational? (a : RealRoot) : Option ℚ :=
  let q := a.candidate
  if a.interval.lower.toRat < q ∧ q ≤ a.interval.upper.toRat ∧ signAt a.poly q = 0 then some q
  else none

/-- The three polynomials of an inequality modulo `poly`, which has the same values at its roots.
They are computed at most once, and only if some root is not found to be rational. -/
def remainders (poly constant ki kd : ZPoly) :
    Thunk (DensePoly ℚ × DensePoly ℚ × DensePoly ℚ) :=
  .mk fun _ =>
    let m := ZPoly.toRatPoly poly
    (ZPoly.toRatPoly constant % m, ZPoly.toRatPoly ki % m, ZPoly.toRatPoly kd % m)

/-- The inequality `0 < constant(u) + ki(u) * k_i + kd(u) * k_d` at the root `u`. It is rational if
the root is found to be, or if the polynomials are constant modulo the polynomial of the root. Their
remainders `reduced` are an argument because all roots of one polynomial share them. -/
def atRoot (root : RealRoot) (constant ki kd : ZPoly)
    (reduced : Thunk (DensePoly ℚ × DensePoly ℚ × DensePoly ℚ)) : Inequality :=
  match root.rational? with
  | some q =>
    let value (p : ZPoly) : ℚ := (ZPoly.toRatPoly p).eval q
    .rational (value constant) (value ki) (value kd)
  | none =>
    let (c, a, b) := reduced.get
    if c.size ≤ 1 ∧ a.size ≤ 1 ∧ b.size ≤ 1 then .rational (c.coeff 0) (a.coeff 0) (b.coeff 0)
    else .algebraic c a b root

/-! ### Printing -/

/-- A sum of terms `c * name`, without the zero ones. -/
def showSum (terms : List (ℚ × String)) : String :=
  let term (c : ℚ) (name : String) : String :=
    if name = "" then toString c else if c = 1 then name else s!"{c}*{name}"
  match terms.filter fun t => t.1 ≠ 0 with
  | [] => "0"
  | (c, name) :: rest =>
    rest.foldl (fun s t => s ++ if t.1 < 0 then " - " ++ term (-t.1) t.2 else " + " ++ term t.1 t.2)
      (if c < 0 then "-" ++ term (-c) name else term c name)

/-- A polynomial in `u`. -/
def showPoly (p : DensePoly ℚ) : String :=
  showSum ((List.range p.size).map fun k =>
    (p.coeff k, if k = 0 then "" else if k = 1 then "u" else s!"u^{k}"))

instance : ToString RealRoot where
  toString a := s!"root of {showPoly (ZPoly.toRatPoly a.poly)} in " ++
    s!"({a.interval.lower.toRat}, {a.interval.upper.toRat}]"

instance : ToString Inequality where
  toString
    | .rational c a b => showSum [(c, ""), (a, "ki"), (b, "kd")] ++ " > 0"
    | .algebraic c a b root =>
      s!"({showPoly c}) + ({showPoly a})*ki + ({showPoly b})*kd > 0, u = {root}"

instance : Repr Inequality := ⟨fun i _ => toString i⟩

end PIDStability
