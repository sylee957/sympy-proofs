module

public import HexMvPoly
public import HexPoly
public import HexResultant
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.GrindInstances

/-! Polynomials in the generators of a tower: Hex's sparse polynomials in the lexicographic
order, with exact division and a common divisor. Variable `0` is the newest generator.

The common divisor in one variable comes from `UniGcd`, a data class with one instance for each
coefficient ring: the subresultant chain in general, and over `ℤ` a test of coprimality by
Euclid's algorithm modulo a prime and the heuristic gcd first. It is untrusted: every use checks
it by exact division. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- Polynomials in `n` variables over `R`, in the lexicographic order. -/
abbrev Poly (n : ℕ) (R : Type) [CommRing R] : Type := MvPoly n R Mono.lex

/-- A common divisor of two polynomials in one variable over `R`, meant to be the greatest.
Nothing relies on it: every use checks it by exact division. Each coefficient ring has one
instance, `Poly.subresultantGcd` in general. -/
class UniGcd (R : Type) [Zero R] [DecidableEq R] where
  /-- The common divisor. -/
  uniGcd : DensePoly R → DensePoly R → DensePoly R

namespace Poly

variable {R : Type} [CommRing R] [DecidableEq R]

/-- The constant polynomial `c`. -/
def C {n : ℕ} (c : R) : Poly n R := MvPoly.C c

/-- The variable `xᵢ`. -/
def X {n : ℕ} (i : Fin n) : Poly n R := MvPoly.X i

/-- The value of a polynomial in no variables. -/
def const (p : Poly 0 R) : R := p.coeff Mono.zero

/-- The polynomial as one in variable `0` over polynomials in the others. -/
def toUni {n : ℕ} (p : Poly (n + 1) R) : DensePoly (Poly n R) :=
  MvPoly.toUnivariate 0 Mono.lex p

/-- Reassemble a polynomial in variable `0` over polynomials in the others. -/
def ofUni {n : ℕ} (p : DensePoly (Poly n R)) : Poly (n + 1) R :=
  MvPoly.ofUnivariate 0 Mono.lex p

/-- The same polynomial with a new variable `0` in front. -/
def lift {n : ℕ} (p : Poly n R) : Poly (n + 1) R := ofUni (DensePoly.C p)

variable [Div R]

/-- Division of `p` by `q`, exact when `q` divides `p`. Callers check the result. -/
def exactDiv : (n : ℕ) → Poly n R → Poly n R → Poly n R
  | 0, p, q => C (const p / const q)
  | n + 1, p, q =>
    letI : Div (Poly n R) := ⟨exactDiv n⟩
    ofUni (DensePoly.divMod (toUni p) (toUni q)).1

variable [IsDomain R] [NormalizedGCDMonoid R]

/-- Whether `g` is a unit constant, so that it divides everything and nothing cancels by it. -/
def isUnitConst {n : ℕ} (g : Poly n R) : Bool :=
  g.termCount == 1 && normalize (g.coeff Mono.zero) == 1

/-- The point at which `coprimeTest` evaluates the variables other than variable `0`. -/
def testPoint {n : ℕ} (i : Fin n) : R := ((11 + 2 * i.val : ℕ) : R)

/-- A test that `P` and `Q`, polynomials in variable `0`, have no common factor of positive
degree: at `testPoint` both leading coefficients survive and the resultant is not zero. A `true`
is always right, since such a factor would survive at the point and make that resultant `0`. -/
def coprimeTest {n : ℕ} (P Q : DensePoly (Poly n R)) : Bool :=
  let P' := DensePoly.ofCoeffs (P.toArray.map (MvPoly.eval testPoint))
  let Q' := DensePoly.ofCoeffs (Q.toArray.map (MvPoly.eval testPoint))
  P'.size == P.size && Q'.size == Q.size && DensePoly.resultant P' Q' != 0

/-- `p` times `normUnit` of its leading coefficient: monic over a field, with its leading
coefficient normalized over `ℤ`. A constant common divisor becomes `1`. -/
def normalizeLc {n : ℕ} (p : Poly n R) : Poly n R :=
  let u : R := (normUnit (MvPoly.leadingCoeff p) : R)
  if u == 1 then p else p * C u

/-- The gcd of two univariate polynomials over `R`: the gcd of the contents times the primitive
part of the last subresultant of the primitive parts, computed over `R` itself. -/
def subresultantGcd (P Q : DensePoly R) : DensePoly R :=
  if P.size == 0 then Q else if Q.size == 0 then P else
  let content : DensePoly R → R := fun a => a.toArray.foldl GCDMonoid.gcd 0
  let prim : DensePoly R → R → DensePoly R := fun a c =>
    if c == 0 || normalize c == 1 then a else DensePoly.ofCoeffs (a.toArray.map (· / c))
  let cP := content P
  let cQ := content Q
  let c := GCDMonoid.gcd cP cQ
  if P.size == 1 || Q.size == 1 then DensePoly.C c else
  let S := (DensePoly.subresultantChain (prim P cP) (prim Q cQ)).back?.getD (DensePoly.C 1)
  if S.size ≤ 1 then DensePoly.C c else
  let G := prim S (content S)
  DensePoly.scale (c * (normUnit G.leadingCoeff : R)) G

variable [UniGcd R]

/-- A common divisor of `p` and `q`, meant to be the greatest, with its leading coefficient
normalized. Nothing relies on it being greatest, or even a divisor: every use checks it by exact
division. A unit argument gives `1` at once. In one variable it is `UniGcd.uniGcd` over `R`. In
more,
when one of them is constant in variable `0`, or `coprimeTest` shows that no factor of positive
degree in variable `0` is common, it is the gcd of all coefficients in that variable; otherwise
the contents are removed, each computed once, before Hex's subresultant chain. -/
def gcd : (n : ℕ) → Poly n R → Poly n R → Poly n R
  | 0, p, q => C (GCDMonoid.gcd (const p) (const q))
  | 1, p, q =>
    if p.termCount == 0 then normalizeLc q else if q.termCount == 0 then normalizeLc p else
    if isUnitConst p || isUnitConst q then C 1 else
    let G := UniGcd.uniGcd (DensePoly.ofCoeffs ((toUni p).toArray.map const))
      (DensePoly.ofCoeffs ((toUni q).toArray.map const))
    ofUni (DensePoly.ofCoeffs (G.toArray.map C))
  | n + 2, p, q =>
    if p.termCount == 0 then normalizeLc q else if q.termCount == 0 then normalizeLc p else
    if isUnitConst p || isUnitConst q then C 1 else
    let P := toUni p
    let Q := toUni q
    if P.size ≤ 1 || Q.size ≤ 1 || coprimeTest P Q then
      lift ((#[P.leadingCoeff, Q.leadingCoeff] ++ P.toArray ++ Q.toArray).foldl (gcd (n + 1)) 0)
    else
    let content : DensePoly (Poly (n + 1) R) → Poly (n + 1) R := fun a =>
      a.toArray.foldl (gcd (n + 1)) 0
    let prim : DensePoly (Poly (n + 1) R) → Poly (n + 1) R → DensePoly (Poly (n + 1) R) :=
      fun a c => if c.termCount == 0 || isUnitConst c then a
        else DensePoly.ofCoeffs (a.toArray.map (exactDiv (n + 1) · c))
    let cP := content P
    let cQ := content Q
    let c := gcd (n + 1) cP cQ
    letI : Div (Poly (n + 1) R) := ⟨exactDiv (n + 1)⟩
    let S := (DensePoly.subresultantChain (prim P cP) (prim Q cQ)).back?.getD (DensePoly.C 1)
    if S.size ≤ 1 then lift c else
    let G := prim S (content S)
    normalizeLc <|
      if isUnitConst c then ofUni G else ofUni (DensePoly.ofCoeffs (G.toArray.map (c * ·)))

/-- A common divisor of `q` and its partial derivatives in the first `m` variables, meant to be
the greatest: the repeated part of `q` in them. Callers check it by exact division. -/
def repeatedPart {n : ℕ} (m : ℕ) (q : Poly n R) : Poly n R :=
  (List.finRange n).foldl (fun g i => if i.val < m then gcd n g (MvPoly.derivative i q) else g) q

end Poly

/-! A faster common divisor over `ℤ`. Two polynomials are coprime over `ℚ` when Euclid's
algorithm modulo a prime that divides neither leading coefficient ends in a nonzero constant,
since a common factor of positive degree survives modulo the prime. -/

namespace ZGcd

/-- Primes below `2³¹`, so that a product of two residues stays small. -/
def primes : List ℕ := [2147483647, 2147483629, 2147483587]

/-- `a` without its leading zeros. -/
def trim (a : Array ℕ) : Array ℕ := a.popWhile (· == 0)

/-- `a ^ e` modulo `p`, by squaring, within `fuel` halvings of `e`. -/
def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, e =>
    if e == 0 then 1 else
    let h := powMod p fuel (a * a % p) (e / 2)
    if e % 2 == 1 then a * h % p else h

/-- The remainder of `a` by `b` modulo `p`, for `b` without leading zeros and `binv` the inverse
of its leading coefficient, within `fuel` steps. -/
def remMod (p : ℕ) (b : Array ℕ) (binv : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, a => a
  | fuel + 1, a =>
    let a := trim a
    if a.size < b.size then a else
    let k := a.size - b.size
    let c := a.back?.getD 0 * binv % p
    let a' := (Array.range a.size).map fun i =>
      if k ≤ i then (a.getD i 0 + p - c * b.getD (i - k) 0 % p) % p else a.getD i 0
    remMod p b binv fuel a'

/-- Whether Euclid's algorithm modulo `p` on `a` and `b` ends in a nonzero constant, within
`fuel` steps. -/
def coprimeEuclid (p : ℕ) : ℕ → Array ℕ → Array ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    let b := trim b
    if b.size == 0 then (trim a).size == 1 else
    let binv := powMod p 64 (b.back?.getD 0) (p - 2)
    coprimeEuclid p fuel b (remMod p b binv (a.size + 1) a)

/-- The residues modulo `p` of the coefficients of `P`. -/
def reduce (p : ℕ) (P : DensePoly ℤ) : Array ℕ :=
  trim (P.toArray.map fun c => (c % (p : ℤ)).toNat)

/-- Whether Euclid's algorithm modulo `p`, which divides neither leading coefficient, shows `P`
and `Q` coprime over `ℚ`. `false` means only that it does not. -/
def coprimeMod (p : ℕ) (P Q : DensePoly ℤ) : Bool :=
  P.leadingCoeff % (p : ℤ) != 0 && Q.leadingCoeff % (p : ℤ) != 0 &&
    coprimeEuclid p (P.size + Q.size + 2) (reduce p P) (reduce p Q)

/-- `a` over `ℤ` without its leading zeros. -/
def trimZ (a : Array ℤ) : Array ℤ := a.popWhile (· == 0)

/-- `a(x)`, by Horner's rule. -/
def evalZ (a : Array ℤ) (x : ℤ) : ℤ := a.foldr (fun c acc => c + x * acc) 0

/-- The balanced base-`ξ` digits of `h`, constant first, within `fuel` digits. -/
def digits (ξ : ℤ) : ℕ → ℤ → Array ℤ → Array ℤ
  | 0, _, acc => acc
  | fuel + 1, h, acc =>
    if h == 0 then acc else
    let g := h % ξ
    let g := if 2 * g > ξ then g - ξ else g
    digits ξ fuel ((h - g) / ξ) (acc.push g)

/-- Whether `b ≠ 0` divides `a` over `ℤ`, by long division within `fuel` steps. -/
def dividesZ (b : Array ℤ) : ℕ → Array ℤ → Bool
  | 0, a => (trimZ a).isEmpty
  | fuel + 1, a =>
    let a := trimZ a
    if a.isEmpty then true else
    if a.size < b.size then false else
    let lb := b.back?.getD 1
    let la := a.back?.getD 0
    if la % lb != 0 then false else
    let q := la / lb
    let k := a.size - b.size
    let a' := (Array.range a.size).map fun i =>
      if k ≤ i then a.getD i 0 - q * b.getD (i - k) 0 else a.getD i 0
    dividesZ b fuel a'

/-- `a` divided by the gcd of its coefficients, with a positive leading coefficient. -/
def primitiveZ (a : Array ℤ) : Array ℤ :=
  let a := trimZ a
  let c : ℤ := (a.foldl (fun g x => Int.gcd g x) 0 : ℕ)
  let c := if a.back?.getD 1 < 0 then -c else c
  if c == 0 then a else a.map (· / c)

/-- A candidate `g`, made primitive, when it divides both `a` and `b`. -/
def checked (a b g : Array ℤ) : Option (Array ℤ) :=
  let g := primitiveZ g
  if !g.isEmpty && dividesZ g (a.size + 1) a && dividesZ g (b.size + 1) b then some g
  else none

/-- The heuristic gcd of primitive `a` and `b` of positive degree: the integer gcd `h` of their
values at a large `ξ`, read back from its balanced base-`ξ` digits, or a gcd read back from a
cofactor `a(ξ) / h` or `b(ξ) / h`, each checked by division. `ξ` starts above twice the smaller
coefficient norm, which reads back every gcd with coefficients no larger than the inputs', and up
to six points are tried. -/
def heuGcd (a b : Array ℤ) : Option (Array ℤ) := Id.run do
  let norm : Array ℤ → ℕ := fun v => v.foldl (fun m c => max m c.natAbs) 0
  let ratio : Array ℤ → ℕ := fun v => norm v / (v.back?.getD 1).natAbs
  let B := 2 * min (norm a) (norm b) + 29
  let mut ξ : ℕ := max B (2 * min (ratio a) (ratio b) + 2)
  let fuel := max a.size b.size + 2
  for _ in [0:6] do
    let va := evalZ a ξ
    let vb := evalZ b ξ
    let h : ℤ := (Int.gcd va vb : ℕ)
    if h != 0 then
      if let some g := checked a b (digits ξ fuel h #[]) then return some g
      for (v, w) in [(va, a), (vb, b)] do
        let cof := primitiveZ (digits ξ fuel (v / h) #[])
        if !cof.isEmpty && dividesZ cof (w.size + 1) w then
          -- `w = cof · g`, so `g` comes from the exact quotient's digits at `ξ`
          if let some g := checked a b (digits ξ fuel (evalZ w ξ / evalZ cof ξ) #[]) then
            return some g
    ξ := 73794 * ξ * Nat.sqrt (Nat.sqrt ξ) / 27011
  return none

/-- The gcd over `ℤ`: the gcd of the contents when Euclid's algorithm modulo a prime shows the
polynomials coprime; otherwise that times the heuristic gcd of the primitive parts, checked by
division; and the subresultant chain when both fail. -/
def fastGcd (P Q : DensePoly ℤ) : DensePoly ℤ :=
  if P.size ≤ 1 || Q.size ≤ 1 then Poly.subresultantGcd P Q else
  let cP := P.toArray.foldl GCDMonoid.gcd 0
  let cQ := Q.toArray.foldl GCDMonoid.gcd 0
  let c := GCDMonoid.gcd cP cQ
  if primes.any (coprimeMod · P Q) then DensePoly.C c else
  match heuGcd (P.toArray.map (· / cP)) (Q.toArray.map (· / cQ)) with
  | some g => DensePoly.ofCoeffs (g.map (c * ·))
  | none => Poly.subresultantGcd P Q

end ZGcd

/-- Over `ℤ`, coprimality modulo a prime, then the heuristic gcd, then the subresultant
chain. -/
instance : UniGcd ℤ := ⟨ZGcd.fastGcd⟩

end SympyProofs.Calculus.RischExpLog
