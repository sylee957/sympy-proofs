module

public import HexMvPoly
public import HexPoly
public import HexResultant
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Ring.GrindInstances

/-! Polynomials in the generators of a tower: Hex's sparse polynomials in the lexicographic
order, with exact division and a common divisor. Variable `0` is the newest generator. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- Polynomials in `n` variables over `R`, in the lexicographic order. -/
abbrev Poly (n : ℕ) (R : Type) [CommRing R] : Type := MvPoly n R Mono.lex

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
def uniGcd (P Q : DensePoly R) : DensePoly R :=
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

/-- A common divisor of `p` and `q`, meant to be the greatest, with its leading coefficient
normalized. Nothing relies on it being greatest, or even a divisor: every use checks it by exact
division. A unit argument gives `1` at once. In one variable it is `uniGcd` over `R`. In more,
when one of them is constant in variable `0`, or `coprimeTest` shows that no factor of positive
degree in variable `0` is common, it is the gcd of all coefficients in that variable; otherwise
the contents are removed, each computed once, before Hex's subresultant chain. -/
def gcd : (n : ℕ) → Poly n R → Poly n R → Poly n R
  | 0, p, q => C (GCDMonoid.gcd (const p) (const q))
  | 1, p, q =>
    if p.termCount == 0 then normalizeLc q else if q.termCount == 0 then normalizeLc p else
    if isUnitConst p || isUnitConst q then C 1 else
    let G := uniGcd (DensePoly.ofCoeffs ((toUni p).toArray.map const))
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

end SympyProofs.Calculus.RischExpLog
