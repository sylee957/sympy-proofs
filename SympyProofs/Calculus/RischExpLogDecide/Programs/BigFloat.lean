module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-! Binary floating-point numbers `man · 2^exp` with integers of any size. Operations round to a
number `p` of bits of the mantissa, so a tiny number such as `exp(−3130)` keeps `p` bits, and the
exponent of `exp(exp(exp(5)))`, an integer of `215` bits, is as cheap as any other.

Each operation that rounds comes as a lower bound, `…Down`; an upper bound is the negation of a
lower bound of the negation. No operation shifts by the difference of two exponents, which may be
huge: `floorAt` drops a number far below the unit, and `addDown` takes its unit `p` bits below
the larger summand. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

/-- The number `man · 2^exp`. -/
structure BigFloat where
  /-- The mantissa. -/
  man : ℤ
  /-- The exponent. -/
  exp : ℤ
  deriving DecidableEq, Inhabited, Repr

namespace BigFloat

/-- An integer. -/
def ofInt (n : ℤ) : BigFloat := ⟨n, 0⟩

/-- The power `2^k`. -/
def twoPow (k : ℤ) : BigFloat := ⟨1, k⟩

/-- The number of bits of the mantissa. -/
def size (a : BigFloat) : ℕ := if a.man = 0 then 0 else a.man.natAbs.log2 + 1

/-- The exponent of the leading bit plus one: `|a| < 2^top`, and `2^(top − 1) ≤ |a|` unless
`a = 0`. -/
def top (a : BigFloat) : ℤ := a.exp + a.size

/-- The negation. -/
def neg (a : BigFloat) : BigFloat := ⟨-a.man, a.exp⟩

/-- The product with `2^k`. -/
def shift (a : BigFloat) (k : ℤ) : BigFloat := ⟨a.man, a.exp + k⟩

/-- The floor of `a / 2^E`. A number of fewer bits than the shift is dropped at once, to `0` or
`−1`. -/
def floorAt (E : ℤ) (a : BigFloat) : ℤ :=
  if E ≤ a.exp then a.man * 2 ^ (a.exp - E).toNat
  else
    let s := (E - a.exp).toNat
    if a.size ≤ s then (if a.man < 0 then -1 else 0) else a.man >>> s

/-- `a` rounded down to `p` bits. -/
def roundDown (p : ℕ) (a : BigFloat) : BigFloat :=
  if a.size ≤ p then a else
  let E := a.exp + (a.size - p : ℕ)
  ⟨floorAt E a, E⟩

/-- A lower bound of `a + b`, with the unit `p` bits below the larger one. -/
def addDown (p : ℕ) (a b : BigFloat) : BigFloat :=
  if a.man = 0 then b else if b.man = 0 then a else
  let E := max (max a.top b.top - p) (min a.exp b.exp)
  ⟨floorAt E a + floorAt E b, E⟩

/-- A lower bound of `a b` with `p` bits. -/
def mulDown (p : ℕ) (a b : BigFloat) : BigFloat :=
  roundDown p ⟨a.man * b.man, a.exp + b.exp⟩

/-- A lower bound of `a / d` with `p` bits, for a natural number `d`. -/
def divNatDown (p : ℕ) (a : BigFloat) (d : ℕ) : BigFloat :=
  let s := p + d.log2 + 1
  roundDown p ⟨a.man * 2 ^ s / d, a.exp - s⟩

/-- A lower bound of `c / a` for an integer `c` and `a > 0`, with `p` bits when `c = ±1`. -/
def invDown (p : ℕ) (c : ℤ) (a : BigFloat) : BigFloat :=
  let s := p + a.size
  roundDown p ⟨c * 2 ^ s / a.man, -a.exp - s⟩

/-- A lower bound of `a − b`, with a unit finer than those of `a` and `b`. -/
def subDown (a b : BigFloat) : BigFloat := addDown (max a.size b.size + 2) a b.neg

/-- A test that implies `a ≤ b`. -/
def le (a b : BigFloat) : Bool := decide (0 ≤ (b.subDown a).man)

end BigFloat

end SympyProofs.Calculus.RischExpLogDecide
