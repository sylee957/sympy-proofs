module

public import SympyProofs.Calculus.RischExpLog.Poly.Program
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Init

/-! Fractions of two polynomials as plain data, and their arithmetic. These are the programs
behind the field `K R n`; the quotient and the laws are in `Field/Proof`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- A numerator and a denominator. A vanishing denominator stands for zero. -/
structure Frac (n : ℕ) (R : Type) [CommRing R] where
  /-- The numerator. -/
  num : Poly n R
  /-- The denominator. -/
  den : Poly n R

namespace Frac

variable {R : Type} [CommRing R] [DecidableEq R] {n : ℕ}

/-- The fraction `0 / 1`. -/
def zero : Frac n R := ⟨0, Poly.C 1⟩

/-- The fraction `1 / 1`. -/
def one : Frac n R := ⟨Poly.C 1, Poly.C 1⟩

/-- A polynomial as a fraction with denominator `1`. -/
def ofPoly (p : Poly n R) : Frac n R := ⟨p, Poly.C 1⟩

/-- The same value with a nonzero denominator. -/
def norm (a : Frac n R) : Frac n R := if a.den == 0 then zero else a

/-- Whether a denominator is `1`, so that the fraction is a polynomial and reduced. -/
def denOne (a : Frac n R) : Bool := a.den == Poly.C 1

/-- Whether two fractions have the same value. A fraction is `0` exactly when its numerator or its
denominator has no term, which the term counts show at once; two nonzero fractions compare by
their numerators when both denominators are `1`, and otherwise by cross multiplication. -/
def sameValue (a b : Frac n R) : Bool :=
  let za := a.num.termCount == 0 || a.den.termCount == 0
  let zb := b.num.termCount == 0 || b.den.termCount == 0
  if za || zb then za && zb else
  if a.denOne && b.denOne then a.num == b.num else a.num * b.den == b.num * a.den

/-- The fraction `-a`. -/
def neg (a : Frac n R) : Frac n R := ⟨-a.num, a.den⟩

/-- The fraction `a⁻¹`. -/
def inv (a : Frac n R) : Frac n R := ⟨a.den, a.num⟩

/-- The fraction `aᵏ`. -/
def npow (a : Frac n R) (k : ℕ) : Frac n R := ⟨a.num ^ k, a.den ^ k⟩

/-- The fraction `aᶻ`. -/
def zpow (a : Frac n R) : ℤ → Frac n R
  | .ofNat k => a.npow k
  | .negSucc k => (a.npow (k + 1)).inv

/-- The same fraction with a new variable `0` in front. -/
def lift (a : Frac n R) : Frac (n + 1) R := ⟨Poly.lift a.num, Poly.lift a.den⟩

variable [Div R] [IsDomain R] [NormalizedGCDMonoid R] [PolyGcd R]

/-- The fraction with both parts multiplied by `normUnit` of the leading coefficient of the
denominator. Over a field the denominator becomes monic, so a constant has denominator `1`;
over `ℤ` only the sign changes. -/
def unitNorm (a : Frac n R) : Frac n R :=
  let u : R := (normUnit (MvPoly.leadingCoeff a.den) : R)
  if u == 1 then a else ⟨a.num * Poly.C u, a.den * Poly.C u⟩

/-- `p / q`, cancelled by `g` when `g` checks as a common divisor by exact division, with the
unit of the denominator normalized. -/
def cancel (p q g : Poly n R) : Frac n R :=
  unitNorm <| if g == 0 then ⟨p, q⟩ else
    let p' := Poly.exactDiv n p g
    let q' := Poly.exactDiv n q g
    if p' * g == p && q' * g == q then ⟨p', q'⟩ else ⟨p, q⟩

/-- `p / q`, cancelled by a common divisor that is checked by exact division. -/
def reduce (p q : Poly n R) : Frac n R :=
  if q == 0 || p == 0 then zero else if q == Poly.C 1 then ⟨p, q⟩ else cancel p q (Poly.gcd n p q)

/-- A common multiple of `c` and the denominator of `a`: `c` times the denominator divided by
their common divisor when that checks by exact division. -/
def denLcm (c : Poly n R) (a : Frac n R) : Poly n R :=
  if a.den == 0 || a.den == Poly.C 1 then c else
  let g := Poly.gcd n c a.den
  let q := Poly.exactDiv n a.den g
  if q * g == a.den then c * q else c * a.den

/-- `a / d` for a polynomial `d`, cancelled by the common divisor of the numerator and `s` when it
checks by exact division. Nothing else is cancelled. -/
def divPoly (a : Frac n R) (d s : Poly n R) : Frac n R :=
  cancel a.num (a.den * d) (Poly.gcd n a.num s)

/-- The fraction `a + b`. With `g` the common divisor of the denominators, the sum is
`(a.num · b.den/g + b.num · a.den/g) / (a.den/g · b.den)`, and only `g` can cancel further. -/
def add (a b : Frac n R) : Frac n R :=
  let a := a.norm
  let b := b.norm
  if a.denOne && b.denOne then ⟨a.num + b.num, Poly.C 1⟩ else
  if a.den == b.den then reduce (a.num + b.num) a.den else
  let g := Poly.gcd n a.den b.den
  let ad := Poly.exactDiv n a.den g
  let bd := Poly.exactDiv n b.den g
  if ad * g == a.den && bd * g == b.den then
    let num := a.num * bd + b.num * ad
    let den := ad * b.den
    if Poly.isUnitConst g then unitNorm ⟨num, den⟩ else cancel num den (Poly.gcd n num g)
  else reduce (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- The fraction `a * b`, with each numerator cancelled against the other denominator. -/
def mul (a b : Frac n R) : Frac n R :=
  let a := a.norm
  let b := b.norm
  if a.denOne && b.denOne then ⟨a.num * b.num, Poly.C 1⟩ else
  let g₁ := Poly.gcd n a.num b.den
  let g₂ := Poly.gcd n b.num a.den
  let an := Poly.exactDiv n a.num g₁
  let bd := Poly.exactDiv n b.den g₁
  let bn := Poly.exactDiv n b.num g₂
  let ad := Poly.exactDiv n a.den g₂
  if an * g₁ == a.num && bd * g₁ == b.den && bn * g₂ == b.num && ad * g₂ == a.den then
    unitNorm ⟨an * bn, ad * bd⟩
  else reduce (a.num * b.num) (a.den * b.den)

/-- The fraction `a - b`. -/
def sub (a b : Frac n R) : Frac n R := add a b.neg

/-- The fraction `a / b`. -/
def div (a b : Frac n R) : Frac n R := mul a b.inv

/-- The integer `k` as a fraction. -/
def ofInt (k : ℤ) : Frac n R := ⟨Poly.C (k : R), Poly.C 1⟩

/-- The rational number `q` as a fraction. -/
def ofRat (q : ℚ) : Frac n R := reduce (Poly.C (q.num : R)) (Poly.C (q.den : R))

/-- The nonnegative rational number `q` as a fraction. -/
def ofNNRat (q : ℚ≥0) : Frac n R := reduce (Poly.C (q.num : R)) (Poly.C (q.den : R))

end Frac

end SympyProofs.Calculus.RischExpLog
