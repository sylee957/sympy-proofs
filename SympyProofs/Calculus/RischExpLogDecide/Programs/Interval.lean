module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Expr
public import SympyProofs.Calculus.RischExpLogDecide.Programs.BigFloat

/-! Certified enclosures. An interval has endpoints in `BigFloat`, or none on a side where it is
unbounded, and a box is a rectangle of intervals in `ℂ`. Every operation rounds outward to `p`
bits and always has an interval: the whole line when nothing better is known, as for the inverse
of an interval around `0`.

* `π` comes from Machin's formula and the series of `arctan`, and `log 2` from the series of
  `log (1 − x)`, each with a bound of its remainder.
* `arctan q` is reduced to `|y| ≤ 1/2` by `arctan q = π/4 + arctan ((q − 1)/(q + 1))` and
  `arctan q = π/2 − arctan (1/q)`, and `log q` by `q = 2ᵏ m` with `m ∈ [1/2, 1)`.
* `exp a` is `2ᵏ exp r` with `r = a − k log 2`. Near `0`, `exp r` is its series. When `a` is so
  large that its last bit is above `1`, `r` is wide, and `exp r` is bounded by powers of `2`:
  `exp(exp(exp(5)))` is then known to a factor, not to `p` bits, but it is positive and large.
  Past `expMax`, `exp a` is unbounded, or tiny.
* `exp (i y)` is its series at `y / 2ʲ`, squared `j` times, and a number of norm `1` otherwise.
* `log z` is `log |z| + i arg z`, with the argument from `arctan` of `im / re` or `re / im`. For a
  box that crosses the cut `(−∞, 0]` the argument is only in `[−π, π]`.

`Expr.box e t p` is the box of the value of `e` at the rational point `t` at precision `p`, and
`Expr.refine` doubles `p` until the box passes a test. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

/-- A closed interval of real numbers, with `none` for an end where it is unbounded. -/
structure Ival where
  /-- The lower endpoint. -/
  lo : Option BigFloat
  /-- The upper endpoint. -/
  hi : Option BigFloat
  deriving DecidableEq, Inhabited, Repr

namespace Ival

/-- The interval of one number. -/
def point (a : BigFloat) : Ival := ⟨some a, some a⟩

/-- The interval of an integer. -/
def ofInt (n : ℤ) : Ival := point (.ofInt n)

/-- The whole line. -/
def whole : Ival := ⟨none, none⟩

/-- The interval `[−2ᵏ, 2ᵏ]`. -/
def ball (k : ℤ) : Ival := ⟨some (BigFloat.twoPow k).neg, some (.twoPow k)⟩

/-- All the numbers of the interval are positive. -/
def pos (I : Ival) : Bool := I.lo.any fun l => decide (0 < l.man)

/-- All the numbers of the interval are negative. -/
def negative (I : Ival) : Bool := I.hi.any fun h => decide (h.man < 0)

/-- All the numbers of the interval are at least `0`. -/
def nonneg (I : Ival) : Bool := I.lo.any fun l => decide (0 ≤ l.man)

/-- All the numbers of the interval are at most `0`. -/
def nonpos (I : Ival) : Bool := I.hi.any fun h => decide (h.man ≤ 0)

/-- The interval is `{0}`. -/
def isZero (I : Ival) : Bool := I.nonneg && I.nonpos

/-- The interval of the negations. -/
def neg (I : Ival) : Ival := ⟨I.hi.map .neg, I.lo.map .neg⟩

/-- The interval from a lower bound of the numbers and a lower bound of their negations. -/
def ofLow (l h : Option BigFloat) : Ival := ⟨l, h.map .neg⟩

/-- A lower bound of the sums, from lower bounds of the summands. -/
def addLow (p : ℕ) (a b : Option BigFloat) : Option BigFloat :=
  a.bind fun a => b.map fun b => a.addDown p b

/-- The interval of the sums. -/
def add (p : ℕ) (I J : Ival) : Ival :=
  ofLow (addLow p I.lo J.lo) (addLow p I.neg.lo J.neg.lo)

/-- The interval of the differences. -/
def sub (p : ℕ) (I J : Ival) : Ival := I.add p J.neg

/-- A lower bound of the products `x y` with `0 ≤ x ≤ u` and `l ≤ y`, for `l ≤ 0`. -/
def corner (p : ℕ) : Option BigFloat → Option BigFloat → Option BigFloat
  | some u, some l => some (u.mulDown p l)
  | some u, none => if u.man = 0 then some u else none
  | none, some l => if l.man = 0 then some l else none
  | none, none => none

/-- A lower bound of the products of the numbers of two intervals, by their signs. -/
def mulLow (p : ℕ) (I J : Ival) : Option BigFloat :=
  if I.nonneg && J.nonneg then I.lo.bind fun a => J.lo.map (a.mulDown p)
  else if I.nonpos && J.nonpos then I.hi.bind fun a => J.hi.map (a.mulDown p)
  else if I.nonneg || J.nonpos then corner p I.hi J.lo
  else if J.nonneg || I.nonpos then corner p J.hi I.lo
  else addLow p (corner p I.hi J.lo) (corner p J.hi I.lo)

/-- The interval of the products. -/
def mul (p : ℕ) (I J : Ival) : Ival := ofLow (mulLow p I J) (mulLow p I J.neg)

/-- The interval of the squares, with lower endpoint at least `0`. -/
def sq (p : ℕ) (I : Ival) : Ival :=
  let J := I.mul p I
  if J.nonneg then J else ⟨some (.ofInt 0), J.hi⟩

/-- The interval of the products with `2ᵏ`. -/
def shift (I : Ival) (k : ℤ) : Ival := ⟨I.lo.map (·.shift k), I.hi.map (·.shift k)⟩

/-- The interval of the quotients by a positive natural number. -/
def divNat (p : ℕ) (I : Ival) (d : ℕ) : Ival :=
  ofLow (I.lo.map (·.divNatDown p d)) (I.neg.lo.map (·.divNatDown p d))

/-- The interval of a rational number. -/
def ofRat (p : ℕ) (q : ℚ) : Ival := (ofInt q.num).divNat p q.den

/-- The interval of the inverses of positive numbers. -/
def invPos (p : ℕ) (I : Ival) : Ival :=
  ofLow (some ((I.hi.map (·.invDown p 1)).getD (.ofInt 0))) (I.lo.map (·.invDown p (-1)))

/-- The interval of the inverses: the whole line, unless the interval is positive or negative. -/
def inv (p : ℕ) (I : Ival) : Ival :=
  if I.pos then I.invPos p else if I.negative then (I.neg.invPos p).neg else whole

/-- The interval of the quotients. -/
def div (p : ℕ) (I J : Ival) : Ival := I.mul p (J.inv p)

/-- The intervals of `yⁿ` and of `Σ_{m<n} yᵐ / d m` for `y` in `X`. -/
def series (p : ℕ) (X : Ival) (d : ℕ → ℕ) : ℕ → Ival × Ival
  | 0 => (ofInt 1, ofInt 0)
  | n + 1 =>
    let PS := series p X d n
    (PS.1.mul p X, PS.2.add p (PS.1.divNat p (d n)))

/-- The series of `n` terms with its remainder, at most `2 |y|ⁿ`. -/
def seriesSum (p : ℕ) (X : Ival) (d : ℕ → ℕ) (n : ℕ) : Ival :=
  let PS := series p X d n
  PS.2.add p (PS.1.mul p (ball 1))

/-- An interval of `log (1 − x)` for `x` in `X` with `|x| ≤ 1/2`: `−x Σ_{m<n} xᵐ/(m + 1)` with
`n = p + 2` terms. -/
def log1m (p : ℕ) (X : Ival) : Ival := (X.mul p (seriesSum p X (· + 1) (p + 2))).neg

/-- An interval of `log 2 = −log (1 − 1/2)`. -/
def ln2 (p : ℕ) : Ival := (log1m p (point (.twoPow (-1)))).neg

/-- An interval of `arctan y` for `y` in `Y` with `|y| ≤ 1/2`: `y Σ_{m<n} (−y²)ᵐ/(2m + 1)` with
`n = p/2 + 2` terms. -/
def arctanSmall (p : ℕ) (Y : Ival) : Ival :=
  Y.mul p (seriesSum p (Y.sq p).neg (2 * · + 1) (p / 2 + 2))

/-- An interval of `π = 16 arctan (1/5) − 4 arctan (1/239)`, Machin's formula. -/
def pi (p : ℕ) : Ival :=
  ((arctanSmall p ((ofInt 1).divNat p 5)).shift 4).sub p
    ((arctanSmall p ((ofInt 1).divNat p 239)).shift 2)

/-- An interval of `arctan q` for `q > 0`, given an interval `pi` of `π`: the series at `q` when
`q < 1/2`, `π/2 − arctan (1/q)` when `q ≥ 2`, and `π/4 + arctan ((q − 1)/(q + 1))` otherwise. -/
def arctanPos (pi : Ival) (p : ℕ) (q : BigFloat) : Ival :=
  if q.top ≤ -1 then arctanSmall p (point q)
  else if 2 ≤ q.top then (pi.shift (-1)).sub p (arctanSmall p ((point q).inv p))
  else (pi.shift (-2)).add p
    (arctanSmall p (((point q).sub p (ofInt 1)).div p ((point q).add p (ofInt 1))))

/-- An interval of `arctan q`, given an interval `pi` of `π`, with `arctan (−q) = −arctan q`. -/
def arctanAt (pi : Ival) (p : ℕ) (q : BigFloat) : Ival :=
  if q.man = 0 then ofInt 0
  else if q.man < 0 then (arctanPos pi p q.neg).neg else arctanPos pi p q

/-- An interval of `arctan y` for `y` in `I`, as `arctan` increases between `−π/2` and `π/2`. -/
def arctan (pi : Ival) (p : ℕ) (I : Ival) : Ival :=
  ⟨(I.lo.map fun l => (arctanAt pi p l).lo).getD (pi.shift (-1)).neg.lo,
    (I.hi.map fun h => (arctanAt pi p h).hi).getD (pi.shift (-1)).hi⟩

/-- An interval of `log q` for `q > 0`, given an interval `ln2` of `log 2`: with `k = q.top` and
`x = 1 − q / 2ᵏ ∈ (0, 1/2]`, `log q = k log 2 + log (1 − x)`. A power `q = 2^{k−1}` has
`(k − 1) log 2`, so that `log 1`, and the real part of `log (−1)`, is exactly `0`: a quotient by
`log (−1)` then reads the imaginary part of a number whose real part is unbounded. -/
def logAt (ln2 : Ival) (p : ℕ) (q : BigFloat) : Ival :=
  if q.man = 2 ^ (q.size - 1) then ln2.mul p (ofInt (q.top - 1))
  else (ln2.mul p (ofInt q.top)).add p (log1m p (point ⟨2 ^ q.size - q.man, -q.size⟩))

/-- An interval of `log y` for `y` in `I`, as `log` increases; the whole line unless `I` is
positive. -/
def log (ln2 : Ival) (p : ℕ) (I : Ival) : Ival :=
  if I.pos then ⟨I.lo.bind fun l => (logAt ln2 p l).lo, I.hi.bind fun h => (logAt ln2 p h).hi⟩
  else whole

end Ival

/-- The intervals of `π` and of `log 2` that the boxes of one precision share. -/
structure BoxConsts where
  /-- An interval of `π`. -/
  pi : Ival
  /-- An interval of `log 2`. -/
  ln2 : Ival

/-- The constants at precision `p`. -/
def BoxConsts.make (p : ℕ) : BoxConsts := ⟨Ival.pi p, Ival.ln2 p⟩

/-- A rectangle `re × im` of complex numbers. -/
structure Box where
  /-- The interval of the real parts. -/
  re : Ival
  /-- The interval of the imaginary parts. -/
  im : Ival
  deriving DecidableEq, Inhabited, Repr

namespace Box

/-- The box of an interval of real numbers. -/
def ofReal (I : Ival) : Box := ⟨I, .ofInt 0⟩

/-- The box of `1`. -/
def one : Box := ofReal (.ofInt 1)

/-- The square `[−2ᵏ, 2ᵏ] × [−2ᵏ, 2ᵏ]`, which contains every number of norm at most `2ᵏ`. -/
def ball (k : ℤ) : Box := ⟨.ball k, .ball k⟩

/-- The box of the sums. -/
def add (p : ℕ) (A B : Box) : Box := ⟨A.re.add p B.re, A.im.add p B.im⟩

/-- The box of the negations. -/
def neg (A : Box) : Box := ⟨A.re.neg, A.im.neg⟩

/-- The box of the products. -/
def mul (p : ℕ) (A B : Box) : Box :=
  ⟨(A.re.mul p B.re).sub p (A.im.mul p B.im), (A.re.mul p B.im).add p (A.im.mul p B.re)⟩

/-- The box of the products with real numbers. -/
def scale (p : ℕ) (I : Ival) (A : Box) : Box := ⟨I.mul p A.re, I.mul p A.im⟩

/-- The box of the squares. -/
def sq (p : ℕ) (A : Box) : Box := ⟨(A.re.sq p).sub p (A.im.sq p), (A.re.mul p A.im).shift 1⟩

/-- The interval of the squared norms `re² + im²`. -/
def normSq (p : ℕ) (A : Box) : Ival := (A.re.sq p).add p (A.im.sq p)

/-- The box of the inverses, `z⁻¹ = (re − i im) / |z|²` off the real line. -/
def inv (p : ℕ) (A : Box) : Box :=
  if A.im.isZero then ofReal (A.re.inv p) else scale p ((A.normSq p).inv p) ⟨A.re, A.im.neg⟩

/-- The box of the `n`-th powers, by repeated squaring. -/
def npow (p : ℕ) (A : Box) (n : ℕ) : Box :=
  if n = 0 then one
  else
    let B := (A.npow p (n / 2)).sq p
    if n % 2 = 0 then B else B.mul p A
termination_by n
decreasing_by omega

/-- The box of the `k`-th powers; for `k < 0`, the inverse of the `|k|`-th powers. -/
def zpow (p : ℕ) (A : Box) (k : ℤ) : Box :=
  if 0 ≤ k then A.npow p k.natAbs else (A.npow p k.natAbs).inv p

/-- The box squared `j` times. -/
def square (p : ℕ) : ℕ → Box → Box
  | 0, A => A
  | j + 1, A => square p j (A.sq p)

/-- The boxes of `zⁿ/n!` and of `Σ_{m<n} zᵐ/m!` for `z` in `Z`. -/
def expSeries (p : ℕ) (Z : Box) : ℕ → Box × Box
  | 0 => (one, ofReal (.ofInt 0))
  | n + 1 =>
    let TS := expSeries p Z n
    let T := TS.1.mul p Z
    (⟨T.re.divNat p (n + 1), T.im.divNat p (n + 1)⟩, TS.2.add p TS.1)

/-- The box of `exp z` for `z` in `Z` with `|z| ≤ 1`: the series of `n = p/5 + 10` terms with its
remainder, at most `2 |z|ⁿ/n!`. -/
def expSmall (p : ℕ) (Z : Box) : Box :=
  let TS := expSeries p Z (p / 5 + 10)
  TS.2.add p (TS.1.mul p (ball 1))

end Box

/-- The bound `2¹⁶` of the bits before the binary point of a number whose exponential is
computed: past it, the exponential is only known to be large, or tiny. -/
def expMax : ℕ := 2 ^ 16

namespace Ival

/-- An interval of `exp r` for `r` in `R`: the series for `R` in `[−1, 1]`, and otherwise the
powers of `2` below `4^min(lo, 0)` and above `4^max(hi, 0)`. -/
def expReduced (p : ℕ) (R : Ival) : Ival :=
  let low : BigFloat → ℤ := fun l => min ((l.shift 1).floorAt 0) 0
  match R.lo, R.hi with
  | some l, some h =>
    if (BigFloat.ofInt (-1)).le l && h.le (.ofInt 1) then (Box.expSmall p (.ofReal R)).re
    else ⟨some (.twoPow (low l)), some (.twoPow (-low h.neg))⟩
  | _, _ => ⟨some (.ofInt 0), none⟩

/-- An interval of `exp a`, given an interval `ln2` of `log 2`: `2ᵏ exp (a − k log 2)` with `k`
near `a / log 2`, for `a` below `2^expMax` in size. -/
def expAt (ln2 : Ival) (p : ℕ) (a : BigFloat) : Ival :=
  if a.man = 0 then ofInt 1
  else if (expMax : ℤ) < a.top then
    if 0 < a.man then ⟨some (.twoPow expMax), none⟩
    else ⟨some (.ofInt 0), some (.twoPow (-expMax))⟩
  else
    let k := ((((point a).div p ln2).lo).map (·.floorAt 0)).getD 0
    (expReduced p ((point a).sub p (ln2.mul p (ofInt k)))).shift k

/-- An interval of `exp y` for `y` in `I`, as `exp` increases. -/
def exp (ln2 : Ival) (p : ℕ) (I : Ival) : Ival :=
  match I.lo, I.hi with
  | some l, some h =>
    let L := expAt ln2 p l
    if l = h then L else ⟨L.lo, (expAt ln2 p h).hi⟩
  | l, h => ⟨(l.map fun l => (expAt ln2 p l).lo).getD (some (.ofInt 0)),
      h.bind fun h => (expAt ln2 p h).hi⟩

end Ival

namespace Box

/-- The box of `exp (i m)`: with `k` such that `|m| ≤ 2ᵏ`, the series at `i m / 2ᵏ`, squared `k`
times at precision `p + k + 4`. -/
def cisAt (p : ℕ) (m : BigFloat) : Box :=
  let k := m.top.toNat
  square (p + k + 4) k (expSmall (p + k + 4) ⟨.ofInt 0, .point (m.shift (-k))⟩)

/-- The box of `exp (i y)` for `y` in `I`: `exp (i m) · exp (i (y − m))` at the lower end `m`,
with `|exp (i (y − m)) − 1| ≤ |y − m|`. It is the square around the unit circle when `I` is wide,
or so far from `0` that it would need more than `p` squarings. -/
def cis (p : ℕ) (I : Ival) : Box :=
  if I.isZero then one else
  match I.lo with
  | some m =>
    let D := I.sub p (.point m)
    if m.top ≤ p && D.hi.any fun w => decide (w.top ≤ 0) then
      (cisAt p m).mul p (one.add p (scale p D (ball 0)))
    else ball 0
  | none => ball 0

/-- The box of `exp z = exp (re z) · exp (i im z)` for `z` in `Z`. -/
def exp (c : BoxConsts) (p : ℕ) (Z : Box) : Box := scale p (Ival.exp c.ln2 p Z.re) (cis p Z.im)

/-- The interval of the principal argument `arg z` for `z` in `Z`: `arctan (im/re)` when `re > 0`,
`±π/2 − arctan (re/im)` when `im > 0` or `im < 0`, `π` on the negative real axis, and `[−π, π]`
for a box that is none of these, such as one that crosses the cut `(−∞, 0]`. -/
def arg (c : BoxConsts) (p : ℕ) (Z : Box) : Ival :=
  if Z.re.pos then Ival.arctan c.pi p (Z.im.div p Z.re)
  else if Z.im.pos then (c.pi.shift (-1)).sub p (Ival.arctan c.pi p (Z.re.div p Z.im))
  else if Z.im.negative then
    (c.pi.shift (-1)).neg.sub p (Ival.arctan c.pi p (Z.re.div p Z.im))
  else if Z.im.isZero && Z.re.negative then c.pi
  else ⟨c.pi.neg.lo, c.pi.hi⟩

/-- The box of the principal logarithm `log z = log |z| + i arg z` for `z` in `Z`, with
`log |z| = log |z|² / 2`. -/
def log (c : BoxConsts) (p : ℕ) (Z : Box) : Box :=
  ⟨(Ival.log c.ln2 p (Z.normSq p)).shift (-1), Z.arg c p⟩

/-- The box does not contain `0`. -/
def nonzero (A : Box) : Bool := A.re.pos || A.re.negative || A.im.pos || A.im.negative

/-- The box does not meet the cut `(−∞, 0]`. -/
def slit (A : Box) : Bool := A.re.pos || A.im.pos || A.im.negative

end Box

namespace Expr

/-- The box of the value at `t` at precision `p`, given the constants `c` of that precision. -/
def boxWith (c : BoxConsts) (t : ℚ) (p : ℕ) : Expr → Box
  | .x => .ofReal (.ofRat p t)
  | .rat q => .ofReal (.ofRat p q)
  | .I => ⟨.ofInt 0, .ofInt 1⟩
  | .pi => .ofReal c.pi
  | .add a b => (a.boxWith c t p).add p (b.boxWith c t p)
  | .mul a b => (a.boxWith c t p).mul p (b.boxWith c t p)
  | .neg a => (a.boxWith c t p).neg
  | .inv a => (a.boxWith c t p).inv p
  | .pow a k => (a.boxWith c t p).zpow p k
  | .exp a => (a.boxWith c t p).exp c p
  | .log a => (a.boxWith c t p).log c p

/-- The box of the value at the rational point `t` at precision `p`. Its body is not
exposed: a proof elsewhere that reduces a test on a box must not compute the box. -/
@[no_expose] def box (e : Expr) (t : ℚ) (p : ℕ) : Box := e.boxWith (BoxConsts.make p) t p

/-- The first box of the value at `t` that passes `good`, at the precisions `p`, `2p`, `4p`, …,
with `fuel` tries. -/
def refine (e : Expr) (t : ℚ) (good : Box → Bool) : ℕ → ℕ → Option Box
  | _, 0 => none
  | p, fuel + 1 =>
    let B := e.box t p
    if good B then some B else e.refine t good (2 * p) fuel

/-- The integer value of `e` at `t`, from the first box of real part narrower than `1` at the
precisions `32`, `64`, …: if the value is an integer, it is the ceiling of the lower end. -/
def branch (e : Expr) (t : ℚ) : Option ℤ :=
  let narrow : Box → Bool := fun B =>
    B.re.lo.any fun l => B.re.hi.any fun h => decide ((l.subDown h).top ≤ 0)
  (e.refine t narrow 32 8).bind fun B => B.re.lo.map fun l => -l.neg.floorAt 0

end Expr

end SympyProofs.Calculus.RischExpLogDecide
