module

public import HexModArith
public import HexMvPoly
public import HexPoly
public import HexResultant
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.GrindInstances

/-! Polynomials over `ℤ` in the variables of a tower, on Hex: their lexicographic order, exact
division, common divisors, and the roots modulo a prime that the coprimality test uses. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! The lexicographic order on exponent vectors, read in place. Hex's `Mono.lex` compares the
lists of the two vectors, which compiled code builds at every comparison; `lexArray` reads the
entries of the arrays, one index at a time from variable `0`. -/

section LexPart

open Hex

/-- The lexicographic comparison of `a` and `b` on the `k` indices from `i`. -/
def lexFrom {n : Nat} (a b : Mono n) : Nat → Nat → Ordering
  | 0, _ => .eq
  | k + 1, i =>
    match compare (a.toArray.getD i 0) (b.toArray.getD i 0) with
    | .eq => lexFrom a b k (i + 1)
    | o => o

/-- The lexicographic order on exponent vectors, variable `0` most significant. -/
def lexArray {n : Nat} (a b : Mono n) : Ordering := lexFrom a b n 0

end LexPart

/-! `lexArray` is Hex's `Mono.lex`, and so a monomial order. -/

section LexLawsPart

open Hex

/-- `lexFrom` on the `k` indices from `i` compares the lists of the entries from `i`. -/
theorem lexFrom_eq {n : Nat} (a b : Mono n) (k i : Nat) (h : i + k = n) :
    lexFrom a b k i = List.compareLex compare (a.toList.drop i) (b.toList.drop i) := by
  induction k generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ k ih =>
    have hi : i < n := by omega
    have ha : i < a.toList.length := by simpa using hi
    have hb : i < b.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    have hga : a.toArray.getD i 0 = a.toList[i] := by simp [Array.getD, hi]
    have hgb : b.toArray.getD i 0 = b.toList[i] := by simp [Array.getD, hi]
    simp only [lexFrom, hga, hgb, List.compareLex]
    cases compare a.toList[i] b.toList[i] with
    | lt => rfl
    | eq => exact ih (i + 1) (by omega)
    | gt => rfl

/-- `lexArray` is Hex's `Mono.lex`. -/
theorem lexArray_eq_lex {n : Nat} : (lexArray : Mono n → Mono n → Ordering) = Mono.lex := by
  funext a b
  rw [lexArray, lexFrom_eq a b n 0 (by omega)]
  rfl

/-- `lexArray` is a monomial order, as `Mono.lex` is. -/
instance {n : Nat} : IsMonomialOrder (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

/-- `lexArray` is transitive, as `Mono.lex` is. -/
instance {n : Nat} : Std.TransCmp (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

/-- `lexArray` says `.eq` exactly for equal vectors, as `Mono.lex` does. -/
instance {n : Nat} : Std.LawfulEqCmp (lexArray : Mono n → Mono n → Ordering) := by
  rw [lexArray_eq_lex]
  infer_instance

end LexLawsPart

/-! Polynomials in the generators of a tower: Hex's sparse polynomials over `ℤ` in the
lexicographic order, with exact division and a common divisor. Variable `0` is the newest
generator.

The common divisor is the heuristic gcd. It is untrusted: every use checks it by exact
division. -/

section PolyPart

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


/-- Whether `p` is `1`: one term, with coefficient `1` and every exponent `0`. -/
def isOne {n : ℕ} (p : Poly n) : Bool :=
  p.termCount == 1 && p.foldTerms (fun _ m c => c == 1 && m.all (· == 0)) true

/-- Whether `g` is a unit constant, so that it divides everything and nothing cancels by it. -/
def isUnitConst {n : ℕ} (g : Poly n) : Bool :=
  g.termCount == 1 && normalize (g.coeff Mono.zero) == 1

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

/-! The heuristic gcd of Char, Geddes and Gonnet: variable `0` is set to a large integer `ξ`, the
gcd of the values is taken in the other variables, and a candidate is read back from its balanced
base-`ξ` digits, accepted when it seems to divide both polynomials. -/

/-- The gcd of the coefficients of `p`, `0` for `p = 0`. -/
def content {n : ℕ} (p : Poly n) : ℤ := p.foldTerms (fun g _ c => gcdStep g c) 0

/-- The largest absolute value of a coefficient of `p`. -/
def norm {n : ℕ} (p : Poly n) : ℕ := p.foldTerms (fun b _ c => max b c.natAbs) 0

/-- `p` divided by `c ≠ 0`, exact when `c` divides every coefficient. -/
def divConst {n : ℕ} (p : Poly n) (c : ℤ) : Poly n :=
  if c == 1 || c == 0 then p else p.mapCoeffs (· / c)

/-- `p` divided by the gcd of its coefficients, with a positive leading coefficient. -/
def primitive {n : ℕ} (p : Poly n) : Poly n :=
  let c := content p
  divConst p (if MvPoly.leadingCoeff p < 0 then -c else c)

/-- `p` with `ξ` for variable `0`. -/
def evalFirst {n : ℕ} (ξ : ℤ) (p : Poly (n + 1)) : Poly n :=
  let d := p.foldTerms (fun d m _ => max d (Mono.degreeOf 0 m)) 0
  let pows : Array ℤ := (List.range d).foldl (fun a _ => a.push (a.back?.getD 1 * ξ)) #[1]
  p.foldTerms (fun acc m c =>
    acc.addMonomial (MvPoly.removeVar 0 m) (c * pows.getD (Mono.degreeOf 0 m) 0)) 0

/-- The balanced base-`ξ` digits of `h`, in `(-ξ/2, ξ/2]` and constant first, within `fuel`
digits: one division for each. -/
def digits (ξ : ℤ) : ℕ → ℤ → Array ℤ → Array ℤ
  | 0, _, acc => acc
  | fuel + 1, h, acc =>
    if h == 0 then acc else
    let q := h / ξ
    let g := h - q * ξ
    if 2 * g > ξ then digits ξ fuel (q + 1) (acc.push (g - ξ)) else digits ξ fuel q (acc.push g)

/-- The polynomial with a new variable `0` whose coefficients in it are the balanced base-`ξ`
digits of the coefficients of `h`. -/
def interpolate {n : ℕ} (ξ : ℤ) (h : Poly n) : Poly (n + 1) :=
  h.foldTerms (fun acc m c =>
    let ds := digits ξ (c.natAbs.log2 + 2) c #[]
    (List.range ds.size).foldl
      (fun acc j => acc.addMonomial (MvPoly.insertVar 0 j m) (ds.getD j 0)) acc) 0

/-- The point at which `seemsToDivide` evaluates. Its coordinates and their differences are large,
so that the value of a small polynomial that is not constant is not small. -/
def testPoint {n : ℕ} (i : Fin n) : ℤ := ((1009 + 97 * i.val ^ 2 : ℕ) : ℤ)

/-- Whether `g ≠ 0` seems to divide `p`: whether it is a unit constant, or its value at
`testPoint` divides that of `p`, which a non-divisor passes only by chance. -/
def seemsToDivide {n : ℕ} (g p : Poly n) : Bool :=
  isUnitConst g || MvPoly.eval testPoint p % MvPoly.eval testPoint g == 0

/-- The heuristic gcd of primitive `f` and `g` at up to `k` points from `ξ`, with `inner` the gcd
in the variables other than variable `0`. `none` when `inner` gives up, or when no point gives a
divisor. -/
def heuPoints {n : ℕ} (inner : Poly n → Poly n → Option (Poly n)) (f g : Poly (n + 1)) :
    ℕ → ℕ → Option (Poly (n + 1))
  | 0, _ => none
  | k + 1, ξ =>
    let next := 73794 * ξ * Nat.sqrt (Nat.sqrt ξ) / 27011
    let ff := evalFirst ξ f
    let gg := evalFirst ξ g
    if ff.termCount == 0 || gg.termCount == 0 then heuPoints inner f g k next else
    match inner ff gg with
    | none => none
    | some h =>
      let H := primitive (interpolate ξ h)
      if seemsToDivide H f && seemsToDivide H g then some H else heuPoints inner f g k next

/-- A common divisor meant to be the greatest, or `none` when the heuristic gives up: the gcd of
the contents times a gcd of the primitive parts. That one is one part when it seems to divide the
other, and otherwise comes from `heuPoints`, at six points from twice the smaller norm plus `29`,
which reads back every gcd with coefficients no larger than the inputs'. -/
def heuGcd : (n : ℕ) → Poly n → Poly n → Option (Poly n)
  | 0, p, q => some (C (Int.gcd (const p) (const q) : ℤ))
  | n + 1, f, g =>
    if f.termCount == 0 then some g else if g.termCount == 0 then some f else
    if f.termCount == 1 || g.termCount == 1 then some (monomialGcd f g) else
    let cf := content f
    let cg := content g
    let f := divConst f cf
    let g := divConst g cg
    let c : ℤ := Int.gcd cf cg
    let H := if seemsToDivide f g then some f else if seemsToDivide g f then some g else
      heuPoints (heuGcd n) f g 6 (2 * min (norm f) (norm g) + 29)
    H.map fun H => if c == 1 then H else H.mapCoeffs (c * ·)

/-- A common divisor of `p` and `q`, meant to be the greatest, with its leading coefficient
normalized; `1` when the heuristic gives up. Nothing relies on it being greatest, or even a
divisor: every use checks it by exact division. -/
def gcd (n : ℕ) (p q : Poly n) : Poly n :=
  if isUnitConst p || isUnitConst q then C 1 else normalizeLc ((heuGcd n p q).getD (C 1))

/-- A common divisor of `q` and its partial derivatives in the first `m` variables, meant to be
the greatest: the repeated part of `q` in them. Callers check it by exact division. -/
def repeatedPart {n : ℕ} (m : ℕ) (q : Poly n) : Poly n :=
  (List.finRange n).foldl (fun g i => if i.val < m then gcd n g (MvPoly.derivative i q) else g) q

end Poly

end PolyPart

/-! The primes of the coprimality test modulo a prime, and roots modulo a prime.

* `modPrime` is `2³¹ − 1`, the largest modulus that Hex's `ZMod64` takes.
* With an algebraic constant `α`, the test sends `α` to a root of its minimal polynomial modulo a
  prime. `rootMod` finds one by Cantor–Zassenhaus: the linear factors of `f` over `𝔽_q` are
  `g = gcd(Xᵠ − X, f)`, and `gcd((X + a)^((q − 1)/2) − 1, g)` for `a = 1, 2, …` splits `g` until
  one factor is linear. The root is checked by evaluation, so nothing about the splitting needs
  a proof. -/

section ModularPart

open Hex

/-- The prime `2³¹ − 1`. -/
def modPrime : Nat := 2147483647

variable {q : Nat} [ZMod64.Bounds q]

/-- `b · acc^k mod f`, by squaring, for `k < 2^fuel`. -/
def powModAux (f : DensePoly (ZMod64 q)) :
    Nat → Nat → DensePoly (ZMod64 q) → DensePoly (ZMod64 q) → DensePoly (ZMod64 q)
  | 0, _, _, acc => acc
  | fuel + 1, k, b, acc =>
    if k == 0 then acc else
    powModAux f fuel (k / 2) (b * b % f) (if k % 2 == 1 then acc * b % f else acc)

/-- `bᵏ mod f`, for `k < 2⁶⁴`. -/
def powMod (f b : DensePoly (ZMod64 q)) (k : Nat) : DensePoly (ZMod64 q) :=
  powModAux f 64 k (b % f) (DensePoly.C 1 % f)

/-- A root of `g` over `𝔽_q`, for `g` a product of distinct linear factors: `−g₀ / g₁` when `g` is
linear, and otherwise the root of a proper factor `gcd((X + a)^((q − 1)/2) − 1, g)` of at most
half the degree, trying `a, a + 1, …` within `fuel` steps. -/
def splitRoot (g : DensePoly (ZMod64 q)) : Nat → Nat → Option (ZMod64 q)
  | 0, _ => none
  | fuel + 1, a =>
    if g.size == 2 then some (-(g.coeff 0) / g.coeff 1) else
    if g.size < 2 then none else
    let h := DensePoly.gcd (powMod g (DensePoly.ofList [(a : ZMod64 q), 1]) ((q - 1) / 2) -
      DensePoly.C 1) g
    if 1 < h.size && h.size < g.size then
      splitRoot (if 2 * h.size ≤ g.size + 1 then h else g / h) fuel (a + 1)
    else splitRoot g fuel (a + 1)

/-- `pα` modulo `q`. -/
def polyMod (q : Nat) [ZMod64.Bounds q] (pα : DensePoly Int) : DensePoly (ZMod64 q) :=
  DensePoly.ofCoeffs (pα.toArray.map fun c : Int => (c : ZMod64 q))

/-- A root `r` of `pα` modulo `q`, as an integer, once `pα(r) ≡ 0` checks: `0` for `pα = 0`, and
otherwise from the linear factors `gcd(Xᵠ − X, pα)` over `𝔽_q`, split by `splitRoot`. `none` when
`pα` has no root modulo `q`, or when the splitting does not find one within 64 steps. -/
def rootMod (q : Nat) [ZMod64.Bounds q] (pα : DensePoly Int) : Option Int :=
  if pα.size == 0 then some 0 else
  let f := polyMod q pα
  let x : DensePoly (ZMod64 q) := DensePoly.ofList [0, 1]
  let g := DensePoly.gcd (powMod f x q - x) f
  match splitRoot g 64 1 with
  | some c =>
    let r : Int := (c.toNat : Int)
    if DensePoly.eval f (r : ZMod64 q) == 0 then some r else none
  | none => none

end ModularPart

end SympyProofs.Calculus.RischExpLog
