module

public import SympyProofs.Calculus.RischExpLog.Programs.Polynomial
public import HexPoly
public import HexPolyTheory.PolynomialEquivalence
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Init

/-! The algebraic constant `α`, and fractions of two polynomials as plain data with their
arithmetic. The field `K n` is their quotient by equality of value, in `Proofs/Field`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! The algebraic constant `α` of the constants: a root of a monic polynomial `p ∈ ℤ[t]` that is
irreducible, or no algebraic constant, `p = 0` (`Alpha.none`). `Alpha p` is part of the type of
the field `K n` of a tower. With an algebraic constant, `α` is the last variable of `K n` for
`n ≥ 1` (`isAlphaVar`), and `K 0 = ℚ`. A tower with `α` has it among its constants, which needs
at least one constant variable (`AlphaFits`). -/

section AlphaPart

open Hex

/-- `p` is monic and irreducible in `ℤ[t]`: the minimal polynomial of an algebraic integer. -/
class AlphaRoot (p : DensePoly ℤ) : Prop where
  /-- `p` is monic. -/
  monic : (HexPolyTheory.toPolynomial p).Monic
  /-- `p` is irreducible. -/
  irreducible : Irreducible (HexPolyTheory.toPolynomial p)

/-- **The algebraic constant** `α` of the constants: `p = 0` when there is none, and otherwise a
root of `p`, which is monic and irreducible. `p` is an `outParam`, so the field `K n` of a tower
finds it from the instance. -/
class Alpha (p : outParam (DensePoly ℤ)) : Prop where
  /-- No algebraic constant, or `p` is the minimal polynomial of one. -/
  spec : p = 0 ∨ AlphaRoot p

/-- The degree `e` of `p`, the number of coordinates of an element of `ℤ[α]`; `0` without an
algebraic constant. -/
def alphaDeg (pα : DensePoly ℤ) : ℕ := pα.size - 1

/-- No algebraic constant: `p = 0`. -/
theorem Alpha.none : Alpha (0 : DensePoly ℤ) := ⟨Or.inl rfl⟩

/-- Without an algebraic constant, `e = 0`. -/
theorem alphaDeg_none : alphaDeg (0 : DensePoly ℤ) = 0 := by
  decide

/-- Whether variable `i` of `K n` is `α`: the last, when there is an algebraic constant. -/
def isAlphaVar (pα : DensePoly ℤ) {n : ℕ} (i : Fin n) : Bool :=
  decide (0 < alphaDeg pα) && i.val + 1 == n

/-- Without an algebraic constant no variable is `α`. -/
theorem isAlphaVar_none {n : ℕ} (i : Fin n) : isAlphaVar 0 i = false := by
  simp [isAlphaVar, alphaDeg_none]

/-- `K n` has room for `α`: no algebraic constant, or at least one variable. A tower with `α`
over the constants `K nc` needs it at `nc`, so that `α` is a constant variable. -/
class AlphaFits (pα : DensePoly ℤ) (n : ℕ) : Prop where
  /-- No algebraic constant, or a variable for it. -/
  fits : alphaDeg pα = 0 ∨ 0 < n

instance AlphaFits.succ {pα : DensePoly ℤ} {n : ℕ} : AlphaFits pα (n + 1) :=
  ⟨Or.inr (Nat.succ_pos n)⟩

instance AlphaFits.add {pα : DensePoly ℤ} {nc n : ℕ} [h : AlphaFits pα nc] :
    AlphaFits pα (nc + n) :=
  ⟨h.fits.imp_right fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right nc n)⟩

/-- `AlphaFits.add` at `Nat.add nc n`, the height that unifying `nc + (n + 1)` with `?m + 1`
gives. -/
instance AlphaFits.natAdd {pα : DensePoly ℤ} {nc n : ℕ} [AlphaFits pα nc] :
    AlphaFits pα (Nat.add nc n) :=
  AlphaFits.add

/-- Without an algebraic constant, every height has room. -/
instance AlphaFits.none {n : ℕ} : AlphaFits (0 : DensePoly ℤ) n := ⟨Or.inl alphaDeg_none⟩

/-- A variable of `K (nc + n)` after the first `n` is `α` exactly when its place among the last `nc`
is. -/
theorem isAlphaVar_inr {pα : DensePoly ℤ} {nc n : ℕ} (i : Fin (nc + n)) (h : ¬ i.val < n) :
    isAlphaVar pα i = isAlphaVar pα (⟨i - n, by have := i.isLt; omega⟩ : Fin nc) := by
  have e : (i.val + 1 == nc + n) = (i.val - n + 1 == nc) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  simp only [isAlphaVar, e]

/-- One of the first `n` variables of `K (nc + n)`, a generator, is not `α`. -/
theorem isAlphaVar_of_lt {pα : DensePoly ℤ} {nc n : ℕ} [h : AlphaFits pα nc] (i : Fin (nc + n))
    (hi : i.val < n) : isAlphaVar pα i = false := by
  rcases h.fits with h | h
  · simp [isAlphaVar, h]
  · have hj : i.val + 1 ≠ nc + n := by omega
    simp [isAlphaVar, hj]

/-- `isAlphaVar_of_lt` at a generator of `K n`, read in `K (nc + n)`. -/
theorem isAlphaVar_castLE {pα : DensePoly ℤ} {nc n : ℕ} [AlphaFits pα nc] (j : Fin n) :
    isAlphaVar pα (Fin.castLE (Nat.le_add_left n nc) j) = false :=
  isAlphaVar_of_lt _ j.isLt

end AlphaPart

/-! Fractions of two polynomials as plain data, and their arithmetic. These are the programs
behind the field `K n`; the quotient and the laws are in `Proofs/Field`.

A fraction of `K n` has polynomials in its `n` variables. With an algebraic constant `α`, the last
variable is `α` when `n ≥ 1`, and a numerator is kept reduced modulo `p` in it, to degree below
`e`, which takes no division since `p` is monic; a reduced polynomial is `0` only when it is `0`
with `p(α) = 0`. The arithmetic stays correct on any representative: its tests of `0` and of
equality reduce first, which is the identity on a reduced polynomial after one pass over its
terms, and nothing without an algebraic constant. The inverse of a numerator with `α` is
`s / N`, with `s q + t p = N` free of `α` from Hex's extended subresultant chain, checked modulo
`p`, so denominators stay free of `α`. -/

section FieldPart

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
def denOne (a : Frac n) : Bool := Poly.isOne a.den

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
  if Poly.isOne q then ⟨p, q⟩ else cancel p q (Poly.gcd n p q)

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

end FieldPart

end SympyProofs.Calculus.RischExpLog
