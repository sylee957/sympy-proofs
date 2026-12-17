module

public import HexMvPoly
public import SympyProofs.Calculus.RischExpLog.Lex.Proof
public import HexPoly
public import HexResultant
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.GrindInstances

/-! Polynomials in the generators of a tower: Hex's sparse polynomials over `ℤ` in the
lexicographic order, with exact division and a common divisor. Variable `0` is the newest
generator.

The common divisor takes a monomial directly. Otherwise it is Euclid's algorithm modulo a prime
and the heuristic gcd in one variable, and the heuristic gcd in several, with the subresultant
chain when they give up. It is untrusted: every use checks it by exact division. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-- Mathlib's ring structure on `ℤ` as Lean's `grind` ring, ahead of Lean's own: Hex's programs over
`ℤ` then take the instance that Mathlib's theorems about them derive from `CommRing ℤ`. Lean's
own is not definitionally equal to it. -/
instance (priority := high) intGrindCommRing : Lean.Grind.CommRing ℤ := CommRing.toGrindCommRing ℤ

/-- Polynomials in `n` variables over `ℤ`, in the lexicographic order `lexArray`. -/
abbrev Poly (n : ℕ) : Type := MvPoly n ℤ lexArray

namespace Poly


/-- The constant polynomial `c`. -/
def C {n : ℕ} (c : ℤ) : Poly n := MvPoly.C c

/-- The variable `xᵢ`. -/
def X {n : ℕ} (i : Fin n) : Poly n := MvPoly.X i

/-- The value of a polynomial in no variables. -/
def const (p : Poly 0) : ℤ := p.coeff Mono.zero

/-- The polynomial as one in variable `0` over polynomials in the others. -/
def toUni {n : ℕ} (p : Poly (n + 1)) : DensePoly (Poly n) :=
  MvPoly.toUnivariate 0 lexArray p

/-- Reassemble a polynomial in variable `0` over polynomials in the others. -/
def ofUni {n : ℕ} (p : DensePoly (Poly n)) : Poly (n + 1) :=
  MvPoly.ofUnivariate 0 lexArray p

/-- The same polynomial with a new variable `0` in front. -/
def lift {n : ℕ} (p : Poly n) : Poly (n + 1) := ofUni (DensePoly.C p)

/-- The polynomial as one in its last variable over polynomials in the others. -/
def toLast {n : ℕ} (p : Poly (n + 1)) : DensePoly (Poly n) :=
  MvPoly.toUnivariate (Fin.last n) lexArray p

/-- Reassemble a polynomial in the last variable over polynomials in the others. -/
def ofLast {n : ℕ} (p : DensePoly (Poly n)) : Poly (n + 1) :=
  MvPoly.ofUnivariate (Fin.last n) lexArray p

/-- The same polynomial with a new last variable. -/
def liftLast {n : ℕ} (p : Poly n) : Poly (n + 1) := ofLast (DensePoly.C p)

/-- The coefficient of the last variable to the power `0`. -/
def dropLast {n : ℕ} (p : Poly (n + 1)) : Poly n := (toLast p).coeff 0

/-- The degree in the last variable. -/
def degLast {n : ℕ} (p : Poly (n + 1)) : ℕ := MvPoly.degreeOf (Fin.last n) p


/-- `acc` plus the quotient of `r` by `q`, with `mq` and `cq` the leading term of `q` and `bound`
the degrees of a quotient. A step divides the leading term of `r` by that of `q` and subtracts
that term times `q` from `r`. It stops at `r = 0`, and early when the leading term does not
divide within `bound` or does not cancel, since then `q` does not divide. -/
def sparseDivLoop {n : ℕ} (q : Poly n) (mq : Mono n) (cq : ℤ) (bound : Mono n) :
    ℕ → Poly n → Poly n → Poly n
  | 0, acc, _ => acc
  | fuel + 1, acc, r =>
    match r.maxTerm? with
    | none => acc
    | some (mr, cr) =>
      match Mono.div mq mr with
      | none => acc
      | some m =>
        if !(Mono.dvd m bound) then acc else
        let c := cr / cq
        let r' := q.foldTerms (fun r mt ct => r.addMonomial (Mono.mul m mt) (-(c * ct))) r
        if (r'.coeff? mr).isSome then acc else
        sparseDivLoop q mq cq bound fuel (acc.addMonomial m c) r'

/-- Division of `p` by `q`, exact when `q` divides `p`. Callers check the result. A constant
divides directly, each coefficient, and `1` gives `p`. Otherwise `sparseDivLoop` divides on Hex's
terms in the lexicographic order. When `q` divides `p`, the degree of the quotient in each
variable is that of `p` less that of `q`; `bound` holds these degrees `bᵢ`. The quotient then has
at most `∏ᵢ (bᵢ + 1)` terms, and each step finds one of them, in decreasing order, so
`∏ᵢ (bᵢ + 1) + 1` steps suffice. -/
def exactDiv : (n : ℕ) → Poly n → Poly n → Poly n
  | 0, p, q => C (const p / const q)
  | _ + 1, p, q =>
    match q.maxTerm? with
    | none => 0
    | some (mq, cq) =>
      if q.termCount == 1 && mq == Mono.zero then
        if cq == 1 then p else p.foldTerms (fun acc m c => acc.addMonomial m (c / cq)) 0
      else
      match Mono.div q.degrees p.degrees with
      | none => 0
      | some bound =>
        sparseDivLoop q mq cq bound (bound.toList.foldl (fun a b => a * (b + 1)) 1 + 1) 0 p


/-- Whether `g` is a unit constant, so that it divides everything and nothing cancels by it. -/
def isUnitConst {n : ℕ} (g : Poly n) : Bool :=
  g.termCount == 1 && normalize (g.coeff Mono.zero) == 1

/-- The point at which `coprimeTest` evaluates the variables other than variable `0`. -/
def testPoint {n : ℕ} (i : Fin n) : ℤ := ((11 + 2 * i.val : ℕ) : ℤ)

/-- A test that `P` and `Q`, polynomials in variable `0`, have no common factor of positive
degree: at `testPoint` both leading coefficients survive and the resultant is not zero. A `true`
is always right, since such a factor would survive at the point and make that resultant `0`. -/
def coprimeTest {n : ℕ} (P Q : DensePoly (Poly n)) : Bool :=
  let P' := DensePoly.ofCoeffs (P.toArray.map (MvPoly.eval testPoint))
  let Q' := DensePoly.ofCoeffs (Q.toArray.map (MvPoly.eval testPoint))
  P'.size == P.size && Q'.size == Q.size && DensePoly.resultant P' Q' != 0

/-- `p` times `normUnit` of its leading coefficient: monic over a field, with its leading
coefficient normalized over `ℤ`. A constant common divisor becomes `1`. -/
def normalizeLc {n : ℕ} (p : Poly n) : Poly n :=
  let u : ℤ := (normUnit (MvPoly.leadingCoeff p) : ℤ)
  if u == 1 then p else p * C u

/-- The gcd of `g` and `a`, which stays `1` once it is `1`. -/
def gcdStep (g a : ℤ) : ℤ := if g == 1 then g else GCDMonoid.gcd g a

/-- The gcd of `p` and `q` when one of them is a monomial: the gcd of all coefficients times the
smallest exponent of each variable. -/
def monomialGcd {n : ℕ} (p q : Poly n) : Poly n :=
  let c := q.foldTerms (fun g _ a => gcdStep g a) (p.foldTerms (fun g _ a => gcdStep g a) 0)
  let low : Option (Mono n) → Mono n → ℤ → Option (Mono n) := fun acc m _ =>
    some ((acc.map (Mono.gcd · m)).getD m)
  match q.foldTerms low (p.foldTerms low none) with
  | none => 0
  | some m => MvPoly.monomial m c

/-- The gcd of two univariate polynomials over `ℤ`: the gcd of the contents times the primitive
part of the last subresultant of the primitive parts, computed over `ℤ` itself. -/
def subresultantGcd (P Q : DensePoly ℤ) : DensePoly ℤ :=
  if P.size == 0 then Q else if Q.size == 0 then P else
  let content : DensePoly ℤ → ℤ := fun a => a.toArray.foldl gcdStep 0
  let prim : DensePoly ℤ → ℤ → DensePoly ℤ := fun a c =>
    if c == 0 || normalize c == 1 then a else DensePoly.ofCoeffs (a.toArray.map (· / c))
  let cP := content P
  let cQ := content Q
  let c := GCDMonoid.gcd cP cQ
  if P.size == 1 || Q.size == 1 then DensePoly.C c else
  let S := (DensePoly.subresultantChain (prim P cP) (prim Q cQ)).back?.getD (DensePoly.C 1)
  if S.size ≤ 1 then DensePoly.C c else
  let G := prim S (content S)
  DensePoly.scale (c * (normUnit G.leadingCoeff : ℤ)) G

end Poly

/-! A faster common divisor over `ℤ`. In one variable, Euclid's algorithm modulo a prime that
divides neither leading coefficient gives the degree of the gcd modulo the prime, no smaller than
the degree over `ℚ`, since a common factor survives modulo the prime: degree `0` shows the
polynomials coprime, and the degree of the smaller one says that it likely divides the other. -/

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

/-- The degree of the last nonzero remainder of Euclid's algorithm modulo `p` on `a ≠ 0` and `b`,
which is the degree of their gcd modulo `p`, within `fuel` steps; `a.size + b.size` when they
run out. -/
def euclidDeg (p : ℕ) : ℕ → Array ℕ → Array ℕ → ℕ
  | 0, a, b => a.size + b.size
  | fuel + 1, a, b =>
    let b := trim b
    if b.size == 0 then (trim a).size - 1 else
    let binv := powMod p 64 (b.back?.getD 0) (p - 2)
    euclidDeg p fuel b (remMod p b binv (a.size + 1) a)

/-- The residues modulo `p` of the coefficients of `a`. -/
def reduce (p : ℕ) (a : Array ℤ) : Array ℕ := trim (a.map fun c => (c % (p : ℤ)).toNat)

/-- The degree of the gcd of `a` and `b` modulo the first of `primes` that divides neither
leading coefficient, or `none` when each divides one. -/
def gcdDegMod (a b : Array ℤ) : Option ℕ :=
  (primes.find? fun (p : ℕ) => a.back?.getD 0 % (p : ℤ) != 0 && b.back?.getD 0 % (p : ℤ) != 0).map
    fun p => euclidDeg p (a.size + b.size + 2) (reduce p a) (reduce p b)

/-- `a` over `ℤ` without its leading zeros. -/
def trimZ (a : Array ℤ) : Array ℤ := a.popWhile (· == 0)

/-- `a(x)`, by Horner's rule. -/
def evalZ (a : Array ℤ) (x : ℤ) : ℤ := a.foldr (fun c acc => c + x * acc) 0

/-- The balanced base-`ξ` digits of `h`, in `(-ξ/2, ξ/2]` and constant first, within `fuel`
digits: one division for each. -/
def digits (ξ : ℤ) : ℕ → ℤ → Array ℤ → Array ℤ
  | 0, _, acc => acc
  | fuel + 1, h, acc =>
    if h == 0 then acc else
    let q := h / ξ
    let g := h - q * ξ
    if 2 * g > ξ then digits ξ fuel (q + 1) (acc.push (g - ξ)) else digits ξ fuel q (acc.push g)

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

/-- The gcd of the coefficients of `a`. -/
def contentA (a : Array ℤ) : ℤ := a.foldl Poly.gcdStep 0

/-- `a` divided by the gcd of its coefficients, with a positive leading coefficient. -/
def primitiveZ (a : Array ℤ) : Array ℤ :=
  let a := trimZ a
  let c := contentA a
  let c := if a.back?.getD 1 < 0 then -c else c
  if c == 0 || c == 1 then a else a.map (· / c)

/-- A candidate `g`, made primitive, when it divides both `a` and `b`. -/
def checked (a b g : Array ℤ) : Option (Array ℤ) :=
  let g := primitiveZ g
  if !g.isEmpty && dividesZ g (a.size + 1) a && dividesZ g (b.size + 1) b then some g
  else none

/-- The point after `ξ`, as in SymPy. -/
def grow (ξ : ℕ) : ℕ := 73794 * ξ * Nat.sqrt (Nat.sqrt ξ) / 27011

/-- The heuristic gcd of primitive `a` and `b` of positive degree: the integer gcd `h` of their
values at a large `ξ`, read back from its balanced base-`ξ` digits, or a gcd read back from a
cofactor `a(ξ) / h` or `b(ξ) / h`, each checked by division. `ξ` starts above twice the smaller
coefficient norm, which reads back every gcd with coefficients no larger than the inputs', and up
to six points are tried. -/
def heuGcd (a b : Array ℤ) : Option (Array ℤ) := Id.run do
  let norm : Array ℤ → ℕ := fun v => v.foldl (fun m c => max m c.natAbs) 0
  let mut ξ : ℕ := 2 * min (norm a) (norm b) + 29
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
    ξ := grow ξ
  return none

/-- The gcd over `ℤ`, from the degree `d` of the gcd of the primitive parts modulo a prime: the
gcd of the contents for `d = 0`; when `d` is the degree of the smaller part and it divides the
other, that part; otherwise the heuristic gcd of the primitive parts, checked by division, and
the subresultant chain when it fails. Each but the last is times the gcd of the contents. -/
def fastGcd (P Q : DensePoly ℤ) : DensePoly ℤ :=
  if P.size ≤ 1 || Q.size ≤ 1 then Poly.subresultantGcd P Q else
  let cP := contentA P.toArray
  let cQ := contentA Q.toArray
  let c := Int.gcd cP cQ
  let a := P.toArray.map (· / cP)
  let b := Q.toArray.map (· / cQ)
  let (s, l) := if a.size ≤ b.size then (a, b) else (b, a)
  let d := gcdDegMod a b
  if d == some 0 then DensePoly.C c else
  if d == some (s.size - 1) && dividesZ s (l.size + 1) l then
    DensePoly.ofCoeffs ((primitiveZ s).map (c * ·))
  else
  match heuGcd a b with
  | some g => DensePoly.ofCoeffs (g.map (c * ·))
  | none => Poly.subresultantGcd P Q

/-! The heuristic gcd in several variables, after Char, Geddes and Gonnet: variable `0` is set to
a large integer `ξ`, the gcd of the values is taken in the other variables, and a candidate is
read back from its balanced base-`ξ` digits, accepted when it seems to divide both polynomials.
-/

/-- The gcd of the coefficients of `p`, `0` for `p = 0`. -/
def contentZ {n : ℕ} (p : Poly n) : ℤ := p.foldTerms (fun g _ c => Poly.gcdStep g c) 0

/-- The largest absolute value of a coefficient of `p`. -/
def normZ {n : ℕ} (p : Poly n) : ℕ := p.foldTerms (fun b _ c => max b c.natAbs) 0

/-- `p` divided by `c ≠ 0`, exact when `c` divides every coefficient. -/
def divConst {n : ℕ} (p : Poly n) (c : ℤ) : Poly n :=
  if c == 1 || c == 0 then p else p.mapCoeffs (· / c)

/-- `p` divided by the gcd of its coefficients, with a positive leading coefficient. -/
def primitive {n : ℕ} (p : Poly n) : Poly n :=
  let c := contentZ p
  divConst p (if MvPoly.leadingCoeff p < 0 then -c else c)

/-- `p` with `ξ` for variable `0`. -/
def evalFirst {n : ℕ} (ξ : ℤ) (p : Poly (n + 1)) : Poly n :=
  let d := p.foldTerms (fun d m _ => max d (Mono.degreeOf 0 m)) 0
  let pows : Array ℤ := (List.range d).foldl (fun a _ => a.push (a.back?.getD 1 * ξ)) #[1]
  p.foldTerms (fun acc m c =>
    acc.addMonomial (MvPoly.removeVar 0 m) (c * pows.getD (Mono.degreeOf 0 m) 0)) 0

/-- The polynomial with a new variable `0` whose coefficients in it are the balanced base-`ξ`
digits of the coefficients of `h`. -/
def interpolate {n : ℕ} (ξ : ℤ) (h : Poly n) : Poly (n + 1) :=
  h.foldTerms (fun acc m c =>
    let ds := digits ξ (c.natAbs.log2 + 2) c #[]
    (List.range ds.size).foldl
      (fun acc j => acc.addMonomial (MvPoly.insertVar 0 j m) (ds.getD j 0)) acc) 0

/-- Whether `g ≠ 0` seems to divide `p`. A unit constant does. Otherwise, when the value `a` of
`g` at `Poly.testPoint` has at least 32 bits, whether `a` divides the value of `p`, which a
non-divisor passes only by chance; for a smaller `a`, whether the exact quotient multiplies back
to `p`. -/
def dividesPoly {n : ℕ} (g p : Poly n) : Bool :=
  Poly.isUnitConst g ||
    let a := MvPoly.eval Poly.testPoint g
    if a.natAbs ≥ 2 ^ 32 then MvPoly.eval Poly.testPoint p % a == 0
    else Poly.exactDiv n p g * g == p

/-- The heuristic gcd of primitive `f` and `g` in `n + 2` variables at up to `k` points from `ξ`,
with `inner` the gcd in the other variables: the candidate read back from the gcd of the values
at `ξ`, made primitive, when it seems to divide both. `none` when `inner` gives up, or when no
point gives a divisor. -/
def heuPoints {n : ℕ} (inner : Poly (n + 1) → Poly (n + 1) → Option (Poly (n + 1)))
    (f g : Poly (n + 2)) : ℕ → ℕ → Option (Poly (n + 2))
  | 0, _ => none
  | k + 1, ξ =>
    let ff := evalFirst ξ f
    let gg := evalFirst ξ g
    if ff.termCount == 0 || gg.termCount == 0 then heuPoints inner f g k (grow ξ) else
    match inner ff gg with
    | none => none
    | some h =>
      let H := primitive (interpolate ξ h)
      if dividesPoly H f && dividesPoly H g then some H else heuPoints inner f g k (grow ξ)

/-- `fastGcd` in one variable. -/
def univGcd (p q : Poly 1) : Poly 1 :=
  let G := fastGcd (DensePoly.ofCoeffs ((Poly.toUni p).toArray.map Poly.const))
    (DensePoly.ofCoeffs ((Poly.toUni q).toArray.map Poly.const))
  Poly.ofUni (DensePoly.ofCoeffs (G.toArray.map Poly.C))

/-- A common divisor over `ℤ` in `n` variables, meant to be the greatest, or `none` when the
heuristic gives up: the gcd of the integers in no variable, `fastGcd` in one. In more, the gcd
of the contents times a gcd of the primitive parts: `monomialGcd` for a monomial; one part when
it seems to divide the other; otherwise their heuristic gcd by `heuPoints`, at six points from
twice the smaller norm plus `29`, which reads back every gcd with coefficients no larger than
the inputs'. -/
def mvGcd : (n : ℕ) → Poly n → Poly n → Option (Poly n)
  | 0, p, q => some (Poly.C (Int.gcd (Poly.const p) (Poly.const q) : ℤ))
  | 1, p, q => some (univGcd p q)
  | n + 2, f, g =>
    if f.termCount == 0 then some g else if g.termCount == 0 then some f else
    if f.termCount == 1 || g.termCount == 1 then some (Poly.monomialGcd f g) else
    let cf := contentZ f
    let cg := contentZ g
    let f := divConst f cf
    let g := divConst g cg
    let c : ℤ := Int.gcd cf cg
    let H := if dividesPoly f g then some f else if dividesPoly g f then some g else
      heuPoints (mvGcd (n + 1)) f g 6 (2 * min (normZ f) (normZ g) + 29)
    H.map fun H => if c == 1 then H else H.mapCoeffs (c * ·)

end ZGcd

namespace Poly

/-- A common divisor of `p` and `q`, meant to be the greatest, with its leading coefficient
normalized. Nothing relies on it being greatest, or even a divisor: every use checks it by exact
division. A unit argument gives `1` at once, and a monomial `monomialGcd`. In one variable it is
`ZGcd.univGcd`. In more it is `ZGcd.mvGcd` when that answers. Otherwise, when one of them is
constant in variable `0`, or `coprimeTest` shows that no factor of positive degree in variable
`0` is common, it is the gcd of all coefficients in that variable; else the contents are
removed, each computed once, before Hex's subresultant chain. -/
def gcd : (n : ℕ) → Poly n → Poly n → Poly n
  | 0, p, q => C (GCDMonoid.gcd (const p) (const q))
  | 1, p, q =>
    if p.termCount == 0 then normalizeLc q else if q.termCount == 0 then normalizeLc p else
    if isUnitConst p || isUnitConst q then C 1 else
    if p.termCount == 1 || q.termCount == 1 then monomialGcd p q else
    normalizeLc (ZGcd.univGcd p q)
  | n + 2, p, q =>
    if p.termCount == 0 then normalizeLc q else if q.termCount == 0 then normalizeLc p else
    if isUnitConst p || isUnitConst q then C 1 else
    if p.termCount == 1 || q.termCount == 1 then monomialGcd p q else
    if let some g := ZGcd.mvGcd (n + 2) p q then normalizeLc g else
    let P := toUni p
    let Q := toUni q
    if P.size ≤ 1 || Q.size ≤ 1 || coprimeTest P Q then
      lift ((#[P.leadingCoeff, Q.leadingCoeff] ++ P.toArray ++ Q.toArray).foldl (gcd (n + 1)) 0)
    else
    let content : DensePoly (Poly (n + 1)) → Poly (n + 1) := fun a =>
      a.toArray.foldl (gcd (n + 1)) 0
    let prim : DensePoly (Poly (n + 1)) → Poly (n + 1) → DensePoly (Poly (n + 1)) :=
      fun a c => if c.termCount == 0 || isUnitConst c then a
        else DensePoly.ofCoeffs (a.toArray.map (exactDiv (n + 1) · c))
    let cP := content P
    let cQ := content Q
    let c := gcd (n + 1) cP cQ
    letI : Div (Poly (n + 1)) := ⟨exactDiv (n + 1)⟩
    let S := (DensePoly.subresultantChain (prim P cP) (prim Q cQ)).back?.getD (DensePoly.C 1)
    if S.size ≤ 1 then lift c else
    let G := prim S (content S)
    normalizeLc <|
      if isUnitConst c then ofUni G else ofUni (DensePoly.ofCoeffs (G.toArray.map (c * ·)))

/-- A common divisor of `q` and its partial derivatives in the first `m` variables, meant to be
the greatest: the repeated part of `q` in them. Callers check it by exact division. -/
def repeatedPart {n : ℕ} (m : ℕ) (q : Poly n) : Poly n :=
  (List.finRange n).foldl (fun g i => if i.val < m then gcd n g (MvPoly.derivative i q) else g) q

end Poly

end SympyProofs.Calculus.RischExpLog
