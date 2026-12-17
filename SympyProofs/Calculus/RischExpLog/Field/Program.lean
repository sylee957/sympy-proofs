module

public import SympyProofs.Calculus.RischExpLog.Poly.Program
public import SympyProofs.Calculus.RischExpLog.Field.Alpha
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Init

/-! Fractions of two polynomials as plain data, and their arithmetic. These are the programs
behind the field `K n`; the quotient and the laws are in `Field/Proof`.

A fraction of `K n` has polynomials in its `n` variables. With an algebraic constant `α`, the last
variable is `α` when `n ≥ 1`, and a numerator is kept reduced modulo `p` in it, to degree below
`e`, which takes no division since `p` is monic; a reduced polynomial is `0` only when it is `0`
with `p(α) = 0`. The arithmetic stays correct on any representative: its tests of `0` and of
equality reduce first, which is the identity on a reduced polynomial after one pass over its
terms, and nothing without an algebraic constant. The inverse of a numerator with `α` is
`s / N`, with `s q + t p = N` free of `α` from Hex's extended subresultant chain, checked modulo
`p`, so denominators stay free of `α`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- `p` as a polynomial in the last variable over polynomials in the others. -/
def alphaPoly (pα : DensePoly ℤ) (n : ℕ) : DensePoly (Poly n) :=
  DensePoly.ofCoeffs (pα.toArray.map Poly.C)

/-- `q` reduced modulo `pα` in its last variable, to degree below `e`: `q` itself when its degree
there is already below, and otherwise the remainder of the division by the monic `pα`. -/
def reduceLast (pα : DensePoly ℤ) {n : ℕ} (q : Poly (n + 1)) : Poly (n + 1) :=
  if Poly.degLast q < alphaDeg pα then q
  else Poly.ofLast (DensePoly.pseudoDivMod (Poly.toLast q) (alphaPoly pα n)).2

/-- `q` reduced modulo `pα` in `α`, its last variable: `q` itself without an algebraic constant
or without variables. -/
def reduceAlpha (pα : DensePoly ℤ) : {n : ℕ} → Poly n → Poly n
  | 0, q => q
  | _ + 1, q => if alphaDeg pα = 0 then q else reduceLast pα q

/-- Whether `q` is `0` with `p(α) = 0`, from its reduction. -/
def isZeroAlpha (pα : DensePoly ℤ) {n : ℕ} (q : Poly n) : Bool :=
  (reduceAlpha pα q).termCount == 0

/-- A candidate `(s, N)` for `q⁻¹ = s / N` modulo `p`, with `N` free of `α`, when `q` holds `α`:
from the last entry `(s, t, N)` of Hex's extended subresultant chain of `q` and `p` in `α` over
the other variables, so that `s q + t p = N` and `N = ± res_α(q, p)`. Its scalar divisions are
exact divisions of polynomials. `none` without an algebraic constant or when `q` is free of `α`.
The inverse checks the candidate. -/
def invCofactor (pα : DensePoly ℤ) : {n : ℕ} → Poly n → Option (Poly n × Poly n)
  | 0, _ => none
  | m + 1, q =>
    if alphaDeg pα = 0 || Poly.degLast q == 0 then none else
    letI : Div (Poly m) := ⟨Poly.exactDiv m⟩
    (DensePoly.subresultantChainExt (Poly.toLast q) (alphaPoly pα m)).back?.map
      fun e => (Poly.ofLast e.1, Poly.ofLast e.2.2)

/-- A numerator and a denominator, polynomials in the `n` variables of `K n`, `α` last when there
is an algebraic constant. A denominator that is `0` with `p(α) = 0` stands for zero. -/
structure Frac (n : ℕ) where
  /-- The numerator. -/
  num : Poly n
  /-- The denominator. -/
  den : Poly n

namespace Frac

variable {n : ℕ} (pα : DensePoly ℤ)

/-- The fraction `0 / 1`. -/
def zero : Frac n := ⟨0, Poly.C 1⟩

/-- The fraction `1 / 1`. -/
def one : Frac n := ⟨Poly.C 1, Poly.C 1⟩

/-- A polynomial as a fraction with denominator `1`, reduced. -/
def ofPoly (p : Poly n) : Frac n := ⟨reduceAlpha pα p, Poly.C 1⟩

/-- The same value with a denominator that is not `0`. -/
def norm (a : Frac n) : Frac n := if isZeroAlpha pα a.den then zero else a

/-- Whether a denominator is `1`, so that the fraction is a polynomial. -/
def denOne (a : Frac n) : Bool := a.den == Poly.C 1

/-- Whether two fractions have the same value. A fraction is `0` exactly when its numerator or its
denominator reduces to `0`; two nonzero fractions compare by their reduced numerators when both
denominators are `1`, and otherwise by their reduced cross products. -/
def sameValue (a b : Frac n) : Bool :=
  let za := isZeroAlpha pα a.num || isZeroAlpha pα a.den
  let zb := isZeroAlpha pα b.num || isZeroAlpha pα b.den
  if za || zb then za && zb else
  if a.denOne && b.denOne then reduceAlpha pα a.num == reduceAlpha pα b.num
  else reduceAlpha pα (a.num * b.den) == reduceAlpha pα (b.num * a.den)

/-- The fraction `-a`. -/
def neg (a : Frac n) : Frac n := ⟨-a.num, a.den⟩

/-- The fraction `aᵏ`, with the numerator reduced. -/
def npow (a : Frac n) (k : ℕ) : Frac n := ⟨reduceAlpha pα (a.num ^ k), a.den ^ k⟩

/-- The same fraction with a new variable `0` in front. -/
def lift (a : Frac n) : Frac (n + 1) := ⟨Poly.lift a.num, Poly.lift a.den⟩

/-- The fraction with both parts multiplied by `normUnit` of the leading coefficient of the
denominator. Over a field the denominator becomes monic, so a constant has denominator `1`;
over `ℤ` only the sign changes. -/
def unitNorm (a : Frac n) : Frac n :=
  let u : ℤ := (normUnit (MvPoly.leadingCoeff a.den) : ℤ)
  if u == 1 then a else ⟨a.num * Poly.C u, a.den * Poly.C u⟩

/-- `p / q`, cancelled by `g` when `g` checks as a common divisor by exact division, with the
unit of the denominator normalized. -/
def cancel (p q g : Poly n) : Frac n :=
  unitNorm <| if g == 0 then ⟨p, q⟩ else
    let p' := Poly.exactDiv n p g
    let q' := Poly.exactDiv n q g
    if p' * g == p && q' * g == q then ⟨p', q'⟩ else ⟨p, q⟩

/-- `p / q`, cancelled by a common divisor that is checked by exact division. -/
def reduce (p q : Poly n) : Frac n :=
  if isZeroAlpha pα q || isZeroAlpha pα p then zero else
  if q == Poly.C 1 then ⟨p, q⟩ else cancel p q (Poly.gcd n p q)

/-- The fraction `a⁻¹`: `den s / N`, cancelled, when the numerator holds `α` and `invCofactor`
gives `s` and `N` with `N` not `0` and `s num ≡ N` modulo `p`, so that the denominator is free of
`α`; otherwise `den / num`. -/
def inv (a : Frac n) : Frac n :=
  match invCofactor pα a.num with
  | some (s, N) =>
    if !isZeroAlpha pα N && reduceAlpha pα (s * a.num) == reduceAlpha pα N then
      reduce pα (a.den * s) N
    else ⟨a.den, a.num⟩
  | none => ⟨a.den, a.num⟩

/-- The fraction `aᶻ`. -/
def zpow (a : Frac n) : ℤ → Frac n
  | .ofNat k => a.npow pα k
  | .negSucc k => (a.npow pα (k + 1)).inv pα

/-- A common multiple of `c` and the denominator of `a`: `c` times the denominator divided by
their common divisor when that checks by exact division. -/
def denLcm (c : Poly n) (a : Frac n) : Poly n :=
  if isZeroAlpha pα a.den || a.den == Poly.C 1 then c else
  let g := Poly.gcd n c a.den
  let q := Poly.exactDiv n a.den g
  if q * g == a.den then c * q else c * a.den

/-- `a / d` for a polynomial `d`, cancelled by the common divisor of the numerator and `s` when it
checks by exact division. Nothing else is cancelled. -/
def divPoly (a : Frac n) (d s : Poly n) : Frac n :=
  let q := a.den * d
  if isZeroAlpha pα q then zero else cancel a.num q (Poly.gcd n a.num s)

/-- The fraction `a + b`. With `g` the common divisor of the denominators, the sum is
`(a.num · b.den/g + b.num · a.den/g) / (a.den/g · b.den)`, and only `g` can cancel further. -/
def add (a b : Frac n) : Frac n :=
  let a := a.norm pα
  let b := b.norm pα
  if a.denOne && b.denOne then ⟨a.num + b.num, Poly.C 1⟩ else
  if a.den == b.den then reduce pα (a.num + b.num) a.den else
  let g := Poly.gcd n a.den b.den
  let ad := Poly.exactDiv n a.den g
  let bd := Poly.exactDiv n b.den g
  if ad * g == a.den && bd * g == b.den then
    let num := reduceAlpha pα (a.num * bd + b.num * ad)
    let den := ad * b.den
    if Poly.isUnitConst g then unitNorm ⟨num, den⟩ else cancel num den (Poly.gcd n num g)
  else reduce pα (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- The fraction `a * b`, with each numerator cancelled against the other denominator, and the
product of the numerators reduced. -/
def mul (a b : Frac n) : Frac n :=
  let a := a.norm pα
  let b := b.norm pα
  if a.denOne && b.denOne then ⟨reduceAlpha pα (a.num * b.num), Poly.C 1⟩ else
  let g₁ := Poly.gcd n a.num b.den
  let g₂ := Poly.gcd n b.num a.den
  let an := Poly.exactDiv n a.num g₁
  let bd := Poly.exactDiv n b.den g₁
  let bn := Poly.exactDiv n b.num g₂
  let ad := Poly.exactDiv n a.den g₂
  if an * g₁ == a.num && bd * g₁ == b.den && bn * g₂ == b.num && ad * g₂ == a.den then
    unitNorm ⟨reduceAlpha pα (an * bn), ad * bd⟩
  else reduce pα (reduceAlpha pα (a.num * b.num)) (a.den * b.den)

/-- The fraction `a - b`. -/
def sub (a b : Frac n) : Frac n := add pα a b.neg

/-- The fraction `a / b`. -/
def div (a b : Frac n) : Frac n := mul pα a (b.inv pα)

/-- The integer `k` as a fraction. -/
def ofInt (k : ℤ) : Frac n := ⟨Poly.C k, Poly.C 1⟩

/-- The rational number `q` as a fraction. -/
def ofRat (q : ℚ) : Frac n := reduce pα (Poly.C q.num) (Poly.C (q.den : ℤ))

/-- The nonnegative rational number `q` as a fraction. -/
def ofNNRat (q : ℚ≥0) : Frac n := reduce pα (Poly.C (q.num : ℤ)) (Poly.C (q.den : ℤ))

end Frac

end SympyProofs.Calculus.RischExpLog
