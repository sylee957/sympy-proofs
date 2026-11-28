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

/-- A common divisor of `p` and `q`, meant to be the greatest. Nothing relies on it being
greatest, or even a divisor: every use checks it by exact division. A unit argument gives `1` at
once. Otherwise the contents are removed, each computed once, before Hex's subresultant chain. -/
def gcd : (n : ℕ) → Poly n R → Poly n R → Poly n R
  | 0, p, q => C (GCDMonoid.gcd (const p) (const q))
  | n + 1, p, q =>
    if p.termCount == 0 then q else if q.termCount == 0 then p else
    if isUnitConst p || isUnitConst q then C 1 else
    let content : DensePoly (Poly n R) → Poly n R := fun a => a.toArray.foldl (gcd n) 0
    let prim : DensePoly (Poly n R) → Poly n R → DensePoly (Poly n R) := fun a c =>
      if c.termCount == 0 || isUnitConst c then a
      else DensePoly.ofCoeffs (a.toArray.map (exactDiv n · c))
    let P := toUni p
    let Q := toUni q
    let cP := content P
    let cQ := content Q
    let c := gcd n cP cQ
    letI : Div (Poly n R) := ⟨exactDiv n⟩
    let S := (DensePoly.subresultantChain (prim P cP) (prim Q cQ)).back?.getD (DensePoly.C 1)
    let G := prim S (content S)
    if isUnitConst c then ofUni G else ofUni (DensePoly.ofCoeffs (G.toArray.map (c * ·)))

/-- A common divisor of `q` and its partial derivatives, meant to be the greatest: the repeated
part of `q`. Callers check it by exact division. -/
def repeatedPart {n : ℕ} (q : Poly n R) : Poly n R :=
  (List.finRange n).foldl (fun g i => gcd n g (MvPoly.derivative i q)) q

end Poly

end SympyProofs.Calculus.RischExpLog
