module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Program

/-! The point `x₀` of a case, and the constants fixed there.

* **Regularity.** `Expr.certify` decides, innermost first, that an expression is regular at a
  rational point: every divisor and every base of a negative power is nonzero, and every
  logarithm's argument is in the slit plane, or real and negative near the point.
  * Boxes at a fixed precision settle most checks: a box without `0`, or the form of the
    expression (`nonzeroCert`); a box in the slit plane, or a box of negative numbers when the
    argument is real near the point. Realness near the point is read from the syntax and the
    boxes: `x`, rationals and `π` are real, and so are sums, products, inverses and powers of
    real expressions, the exponential of a real one, and the logarithm of a real one with a
    positive box.
  * A check that the boxes leave open goes to the constants. With `x₀` put in for `x`, the
    argument is a constant, decided in the tower of its constants (`zeroConst?`): `0` there
    makes the point not regular, and anything else is nonzero under Schanuel's conjecture.
  * **The cut.** A logarithm whose argument `a` has a box of negative real parts around the real
    line is on the cut when `a(x₀)` is real: `(a − ā)(x₀)` is `0` in the tower of its constants,
    with the conjugate `ā` written by `conjE`. Then the point is regular exactly when `a` is real
    near it, as `a` is when it is constant, and as `real`, an oracle that the driver gives, may
    decide; otherwise the point is on the cut and not regular (`cutCheck`). A logarithm whose
    argument is off the cut but not boxed is left undecided.
* **`κ` at `x₀`.** A constant `κ` with `d κ = R + 2πik`, for an integer `k`, is the value at `x₀`
  of an expression `u`: then `k` is the value of `(d u − R) / 2πi` at `x₀`, read from an
  enclosure (`kappaAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

namespace Expr

/-- The box of `e` at `t` at precision `p`, with the constants `c`, excludes `0`. -/
def nonzeroAt (e : Expr) (c : Consts) (t : ℚ) (p : ℕ) : Bool := (e.boxWith c t p).nonzero

/-- `e` is nonzero at `t`: by its box at precision `p`, or by its form, as an exponential, or a
product, power, inverse or negation of nonzero ones. A value such as `exp(−exp(exp 20))`, tinier
than any endpoint, has a box that contains `0`. -/
def nonzeroCert (c : Consts) (t : ℚ) (p : ℕ) (e : Expr) : Bool :=
  e.nonzeroAt c t p ||
    match e with
    | .exp _ => true
    | .mul a b => a.nonzeroCert c t p && b.nonzeroCert c t p
    | .neg a => a.nonzeroCert c t p
    | .inv a => a.nonzeroCert c t p
    | .pow a _ => a.nonzeroCert c t p
    | _ => false

/-- `e` with the rational `q` put in for `x`: a constant with the value of `e` at `q`. -/
def atPoint (q : ℚ) : Expr → Expr
  | .x => .rat q
  | .add a b => .add (a.atPoint q) (b.atPoint q)
  | .mul a b => .mul (a.atPoint q) (b.atPoint q)
  | .neg a => .neg (a.atPoint q)
  | .inv a => .inv (a.atPoint q)
  | .pow a k => .pow (a.atPoint q) k
  | .exp a => .exp (a.atPoint q)
  | .log a => .log (a.atPoint q)
  | e => e

end Expr

/-- The constant `c` decided in the tower of its constants: `some true` when it is `0` in `K` of
its atoms after the constants pass, `some false` when it is not, which makes it nonzero under
Schanuel's conjecture, and `none` when the pass refuses `c`. -/
def zeroConst? (c : Expr) : Option Bool :=
  match constants 30 c with
  | .ok (c', C) =>
    have := C.alpha
    (constK (pα := C.pα) C.A c').map fun k => decide (k = 0)
  | .error _ => none

/-- A check of `certify` that fails at the argument `a`. -/
inductive Failure
  /-- `a` is `0` at the point, which is not regular. -/
  | zero (a : Expr)
  /-- `a` is real and negative at the point but not real near it: the logarithm of `a` is on the
  cut, which is not regular. -/
  | cut (a : Expr)
  /-- The check of `a` is not decided. -/
  | undecided (a : Expr)

namespace Expr

/-- The check that `a`, with the result `r` of its own checks, is nonzero at `t`: by its box or
its form, or else in the tower of the constant `a(t)`. -/
def nonzeroCheck (c : Consts) (t : ℚ) (p : ℕ) (a : Expr) (r : Bool) : Except Failure Bool :=
  if a.nonzeroCert c t p then .ok r else
  match zeroConst? (a.atPoint t) with
  | some true => .error (.zero a)
  | some false => .ok r
  | none => .error (.undecided a)

/-- The failure of the check of a logarithm's argument `a` that the boxes leave open at `t`:
`zero a` when `a(t)` is `0`, and undecided otherwise. -/
def logFailure (t : ℚ) (a : Expr) : Failure :=
  if zeroConst? (a.atPoint t) = some true then .zero a else .undecided a

/-- The conjugate of `e` near `t`, read with the boxes at precision `p`: `I` becomes `−I`, the
logarithm of an argument whose box is in the slit plane becomes the logarithm of the conjugate,
and the logarithm of any other argument `a`, which `certify` passes only when `a` is real and
negative near `t`, becomes `log a − 2 log(−1)`. -/
def conjE (c : Consts) (t : ℚ) (p : ℕ) : Expr → Expr
  | .I => .neg .I
  | .add a b => .add (a.conjE c t p) (b.conjE c t p)
  | .mul a b => .mul (a.conjE c t p) (b.conjE c t p)
  | .neg a => .neg (a.conjE c t p)
  | .inv a => .inv (a.conjE c t p)
  | .pow a k => .pow (a.conjE c t p) k
  | .exp a => .exp (a.conjE c t p)
  | .log a =>
    if (a.boxWith c t p).slit then .log (a.conjE c t p)
    else .add (.log a) (.mul (.rat (-2)) logNegOne)
  | e => e

/-- The check of a logarithm whose argument `a`, with the result `r` of its own checks, has a box
of negative real parts around the real line at `t`. `a(t)` is real when `(a − ā)(t)` is `0` in
the tower of its constants; then `a` must be real near `t`, by `r`, by being constant, or by the
oracle `real`, and is on the cut when `real` decides that it is not. -/
def cutCheck (c : Consts) (t : ℚ) (p : ℕ) (real : Expr → Option Bool) (a : Expr) (r : Bool) :
    Except Failure Bool :=
  if r then .ok false else
  match zeroConst? ((Expr.add a (.neg (a.conjE c t p))).atPoint t) with
  | some true =>
    if a.hasX then
      match real a with
      | some true => .ok false
      | some false => .error (.cut a)
      | none => .error (.undecided a)
    else .ok false
  | _ => .error (.undecided a)

/-- `e` is regular at `t`, decided at precision `p`: `ok r`, with `r = true` when `e` is also
real near `t`; `error` with the first failed check, innermost first. The constants `c` are those
of the precision `p`, computed once for all the boxes, and `real` may decide whether an argument
on the cut is real near `t`. -/
def certify (c : Consts) (t : ℚ) (p : ℕ) (real : Expr → Option Bool) :
    Expr → Except Failure Bool
  | .x => .ok true
  | .rat _ => .ok true
  | .pi => .ok true
  | .I => .ok false
  | .add a b => (a.certify c t p real).bind fun r => (b.certify c t p real).map fun s => r && s
  | .mul a b => (a.certify c t p real).bind fun r => (b.certify c t p real).map fun s => r && s
  | .neg a => a.certify c t p real
  | .inv a => (a.certify c t p real).bind fun r => a.nonzeroCheck c t p r
  | .pow a k => (a.certify c t p real).bind fun r =>
    if k < 0 then a.nonzeroCheck c t p r else .ok r
  | .exp a => a.certify c t p real
  | .log a => (a.certify c t p real).bind fun r =>
    let B := a.boxWith c t p
    if B.re.pos then .ok r
    else if B.slit then .ok false
    else if B.re.negative then a.cutCheck c t p real r
    else .error (logFailure t a)

/-- `e` is decided regular at `t` at precision `p`, with the oracle `real`. -/
def regularAt (e : Expr) (t : ℚ) (p : ℕ) (real : Expr → Option Bool) : Bool :=
  (e.certify (Consts.make p) t p real).toBool

end Expr

/-- The precisions of the boxes that certify a point. The larger ones settle a sum whose large
terms cancel, such as `exp 300 + 1 − exp 300`. -/
def pointPrecs : List ℕ := [64, 512, 4096]

/-- `κ = (R + 2πik) / d` for `d κ = R + 2πik` with `κ` the value of `u` at `x₀`: the integer `k`
is the value of `(d u − R) / 2πi` at `x₀`, read from an enclosure. -/
def kappaAt (x₀ : ℚ) (d : ℕ) (u R : Expr) : Option Expr :=
  ((branchExpr d u R).branch x₀).map (logLawRhs d R)

end SympyProofs.Calculus.RischExpLogDecide
