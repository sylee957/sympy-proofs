module

public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import HexMvPolyTheory.Recursive
public import HexPoly
public import HexPolyTheory.PolynomialEquivalence
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Init

/-! The constants of a tower, and fractions of two polynomials as plain data with their
arithmetic. The field `K Γ n` of `n` generators over the constants `Γ` is their quotient by
equality of value, in `Proofs/Field`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! The constants of a tower: the field `ℚ(γ₁, …, γₘ)(α)`, for independent `γ₁, …, γₘ` and a root
`α` of a monic irreducible polynomial `p` over `ℤ[γ₁, …, γₘ]`. Every finitely generated field of
characteristic `0` has this form. With no algebraic constant `p = t`, so that `α = 0`.

`K Γ n` has the variables `x₀, …, x_{n−1}, γ₁, …, γₘ, α`: the generators, the newest first, then
the constants, `α` last. -/

section ConstsPart

open Hex

/-- The constants `ℚ(γ₁, …, γₘ)(α)` of a tower, with `α` a root of the monic irreducible `p`. -/
structure Consts where
  /-- The number `m` of independent constants. -/
  m : ℕ
  /-- The minimal polynomial `p` of `α` over `ℤ[γ₁, …, γₘ]`. -/
  p : DensePoly (Poly m)
  /-- `p` is monic. -/
  monic : (HexMvPolyTheory.recursiveMap p).Monic
  /-- `p` is irreducible. -/
  irreducible : Irreducible (HexMvPolyTheory.recursiveMap p)

namespace Consts

variable (Γ : Consts)

/-- The degree `e` of `p`, the number of coordinates of a constant over `ℚ(γ₁, …, γₘ)`. -/
def deg : ℕ := Γ.p.size - 1

/-- The constants `ℚ(γ₁, …, γₘ)`, with `p = t` and so `α = 0`. `free 0` is `ℚ`. -/
@[reducible] def free (m : ℕ) : Consts :=
  have h : HexMvPolyTheory.recursiveMap (DensePoly.monomial 1 1 : DensePoly (Poly m)) =
      Polynomial.X := by
    rw [Bridge.recursiveMap_eq, HexPolyTheory.toPolynomial_monomial, Polynomial.map_monomial,
      map_one, Polynomial.monomial_one_one_eq_X]
  { m := m
    p := DensePoly.monomial 1 1
    monic := h ▸ Polynomial.monic_X
    irreducible := h ▸ Polynomial.irreducible_X }

/-- The number of variables of `K Γ n`: `n` generators, the `γ`s, and `α`. -/
abbrev vars (n : ℕ) : ℕ := Γ.m + n + 1

/-- `p(α)` as a polynomial in the variables of `K Γ n`. -/
def poly : (n : ℕ) → Poly (Γ.vars n)
  | 0 => Poly.ofLast Γ.p
  | n + 1 => Poly.lift (poly n)

end Consts

end ConstsPart

/-! Fractions of two polynomials as plain data, and their arithmetic. These are the programs
behind the field `K Γ n`; the quotient and the laws are in `Proofs/Field`.

A numerator is kept reduced modulo `p` in `α`, its last variable, to degree below `e`, which takes
no division since `p` is monic; a reduced polynomial is `0` only when it is `0` with `p(α) = 0`.
The arithmetic stays correct on any representative: its tests of `0` and of equality reduce first,
which is the identity on a reduced polynomial after one pass over its terms. The inverse of a
numerator with `α` is `s / N`, with `s q + t p = N` free of `α` from Hex's extended subresultant
chain, checked modulo `p`, so denominators stay free of `α`. -/

section FieldPart

open Hex

variable {n : ℕ}

namespace Consts

variable (Γ : Consts)

/-- `q` reduced modulo `p` in `α`, its last variable, to degree below `e`: `q` itself when its
degree there is already below, and otherwise the remainder of the division by the monic `p`. -/
def reduce (q : Poly (Γ.vars n)) : Poly (Γ.vars n) :=
  if Poly.degLast q < Γ.deg then q
  else Poly.ofLast (DensePoly.pseudoDivMod (Poly.toLast q) (Poly.toLast (Γ.poly n))).2

/-- Whether `q` is `0` with `p(α) = 0`, from its reduction. -/
def isZero (q : Poly (Γ.vars n)) : Bool := (Γ.reduce q).termCount == 0

/-- A candidate `(s, N)` for `q⁻¹ = s / N` modulo `p`, with `N` free of `α`, when `q` holds `α`:
from the last entry `(s, t, N)` of Hex's extended subresultant chain of `q` and `p` in `α` over
the other variables, so that `s q + t p = N` and `N = ± res_α(q, p)`. Its scalar divisions are
exact divisions of polynomials. `none` when `q` is free of `α`. The inverse checks the
candidate. -/
def invCofactor (q : Poly (Γ.vars n)) : Option (Poly (Γ.vars n) × Poly (Γ.vars n)) :=
  if Poly.degLast q == 0 then none else
  letI : Div (Poly (Γ.m + n)) := ⟨Poly.exactDiv _⟩
  (DensePoly.subresultantChainExt (Poly.toLast q) (Poly.toLast (Γ.poly n))).back?.map
    fun e => (Poly.ofLast e.1, Poly.ofLast e.2.2)

end Consts

/-- A numerator and a denominator, polynomials in the variables of `K Γ n`. A denominator that is
`0` with `p(α) = 0` stands for zero. -/
structure Frac (Γ : Consts) (n : ℕ) where
  /-- The numerator. -/
  num : Poly (Γ.vars n)
  /-- The denominator. -/
  den : Poly (Γ.vars n)

namespace Frac

variable {Γ : Consts} {n : ℕ}

/-- The fraction `0 / 1`. -/
def zero : Frac Γ n := ⟨0, Poly.C 1⟩

/-- The fraction `1 / 1`. -/
def one : Frac Γ n := ⟨Poly.C 1, Poly.C 1⟩

/-- A polynomial as a fraction with denominator `1`, reduced. -/
def ofPoly (p : Poly (Γ.vars n)) : Frac Γ n := ⟨Γ.reduce p, Poly.C 1⟩

/-- The same value with a denominator that is not `0`. -/
def norm (a : Frac Γ n) : Frac Γ n := if Γ.isZero a.den then zero else a

/-- Whether a denominator is `1`, so that the fraction is a polynomial. -/
def denOne (a : Frac Γ n) : Bool := Poly.isOne a.den

/-- Whether two fractions have the same value. A fraction is `0` exactly when its numerator or its
denominator reduces to `0`; two nonzero fractions compare by their reduced numerators when both
denominators are `1`, and otherwise by their reduced cross products. -/
def sameValue (a b : Frac Γ n) : Bool :=
  let za := Γ.isZero a.num || Γ.isZero a.den
  let zb := Γ.isZero b.num || Γ.isZero b.den
  if za || zb then za && zb else
  if a.denOne && b.denOne then Γ.reduce a.num == Γ.reduce b.num
  else Γ.reduce (a.num * b.den) == Γ.reduce (b.num * a.den)

/-- The fraction `-a`. -/
def neg (a : Frac Γ n) : Frac Γ n := ⟨-a.num, a.den⟩

/-- The fraction `aᵏ`, with the numerator reduced. -/
def npow (a : Frac Γ n) (k : ℕ) : Frac Γ n := ⟨Γ.reduce (a.num ^ k), a.den ^ k⟩

/-- The same fraction with a new variable `0` in front. -/
def lift (a : Frac Γ n) : Frac Γ (n + 1) := ⟨Poly.lift a.num, Poly.lift a.den⟩

/-- The fraction with both parts multiplied by `normUnit` of the leading coefficient of the
denominator. Over a field the denominator becomes monic, so a constant has denominator `1`;
over `ℤ` only the sign changes. -/
def unitNorm (a : Frac Γ n) : Frac Γ n :=
  let u : ℤ := (normUnit (MvPoly.leadingCoeff a.den) : ℤ)
  if u == 1 then a else ⟨a.num * Poly.C u, a.den * Poly.C u⟩

/-- `p / q`, cancelled by `g` when `g` checks as a common divisor by exact division, with the
unit of the denominator normalized. -/
def cancel (p q g : Poly (Γ.vars n)) : Frac Γ n :=
  unitNorm <| if g == 0 then ⟨p, q⟩ else
    let p' := Poly.exactDiv _ p g
    let q' := Poly.exactDiv _ q g
    if p' * g == p && q' * g == q then ⟨p', q'⟩ else ⟨p, q⟩

/-- `p / q`, cancelled by a common divisor that is checked by exact division. -/
def reduce (p q : Poly (Γ.vars n)) : Frac Γ n :=
  if Γ.isZero q || Γ.isZero p then zero else
  if Poly.isOne q then ⟨p, q⟩ else cancel p q (Poly.gcd _ p q)

/-- The fraction `a⁻¹`: `den s / N`, cancelled, when the numerator holds `α` and `invCofactor`
gives `s` and `N` with `N` not `0` and `s num ≡ N` modulo `p`, so that the denominator is free of
`α`; otherwise `den / num`. -/
def inv (a : Frac Γ n) : Frac Γ n :=
  match Γ.invCofactor a.num with
  | some (s, N) =>
    if !Γ.isZero N && Γ.reduce (s * a.num) == Γ.reduce N then
      reduce (a.den * s) N
    else ⟨a.den, a.num⟩
  | none => ⟨a.den, a.num⟩

/-- The fraction `aᶻ`. -/
def zpow (a : Frac Γ n) : ℤ → Frac Γ n
  | .ofNat k => a.npow k
  | .negSucc k => (a.npow (k + 1)).inv

/-- `a / d` for a polynomial `d`, cancelled by the common divisor of the numerator and `s` when it
checks by exact division. Nothing else is cancelled. -/
def divPoly (a : Frac Γ n) (d s : Poly (Γ.vars n)) : Frac Γ n :=
  let q := a.den * d
  if Γ.isZero q then zero else cancel a.num q (Poly.gcd _ a.num s)

/-- The fraction `a + b`. With `g` the common divisor of the denominators, the sum is
`(a.num · b.den/g + b.num · a.den/g) / (a.den/g · b.den)`, and only `g` can cancel further. -/
def add (a b : Frac Γ n) : Frac Γ n :=
  let a := a.norm
  let b := b.norm
  if a.denOne && b.denOne then ⟨a.num + b.num, Poly.C 1⟩ else
  if a.den == b.den then reduce (a.num + b.num) a.den else
  let g := Poly.gcd _ a.den b.den
  let ad := Poly.exactDiv _ a.den g
  let bd := Poly.exactDiv _ b.den g
  if ad * g == a.den && bd * g == b.den then
    let num := Γ.reduce (a.num * bd + b.num * ad)
    let den := ad * b.den
    if Poly.isUnitConst g then unitNorm ⟨num, den⟩ else cancel num den (Poly.gcd _ num g)
  else reduce (a.num * b.den + b.num * a.den) (a.den * b.den)

/-- The fraction `a * b`, with each numerator cancelled against the other denominator, and the
product of the numerators reduced. -/
def mul (a b : Frac Γ n) : Frac Γ n :=
  let a := a.norm
  let b := b.norm
  if a.denOne && b.denOne then ⟨Γ.reduce (a.num * b.num), Poly.C 1⟩ else
  let g₁ := Poly.gcd _ a.num b.den
  let g₂ := Poly.gcd _ b.num a.den
  let an := Poly.exactDiv _ a.num g₁
  let bd := Poly.exactDiv _ b.den g₁
  let bn := Poly.exactDiv _ b.num g₂
  let ad := Poly.exactDiv _ a.den g₂
  if an * g₁ == a.num && bd * g₁ == b.den && bn * g₂ == b.num && ad * g₂ == a.den then
    unitNorm ⟨Γ.reduce (an * bn), ad * bd⟩
  else reduce (Γ.reduce (a.num * b.num)) (a.den * b.den)

/-- The fraction `a - b`. -/
def sub (a b : Frac Γ n) : Frac Γ n := add a b.neg

/-- The fraction `a / b`. -/
def div (a b : Frac Γ n) : Frac Γ n := mul a (b.inv)

/-- The integer `k` as a fraction. -/
def ofInt (k : ℤ) : Frac Γ n := ⟨Poly.C k, Poly.C 1⟩

/-- The rational number `q` as a fraction. -/
def ofRat (q : ℚ) : Frac Γ n := reduce (Poly.C q.num) (Poly.C (q.den : ℤ))

/-- The nonnegative rational number `q` as a fraction. -/
def ofNNRat (q : ℚ≥0) : Frac Γ n := reduce (Poly.C (q.num : ℤ)) (Poly.C (q.den : ℤ))

end Frac

end FieldPart

end SympyProofs.Calculus.RischExpLog
