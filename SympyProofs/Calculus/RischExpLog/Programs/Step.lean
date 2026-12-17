module

public import SympyProofs.Calculus.RischExpLog.Proofs.Field
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import Mathlib.Data.Rat.Defs

/-! One step from `K n` to `K (n + 1)`: an element as a quotient of polynomials in the newest
generator, the derivation, monic common divisors, the resultant in `z`, and rows over `ℚ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! One step of a tower on representatives. A polynomial in the `n + 1` variables of `K (n + 1)`
is a polynomial in the newest generator, variable `0`, over `K n`. `canonical` makes a quotient
of two such polynomials coprime with a monic denominator, and `join` evaluates one at the newest
generator. -/

section StepPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {n : ℕ}

namespace K

/-- A polynomial in the variables of `K (n + 1)` as a polynomial in variable `0` over `K n`. -/
def polyView (p : Poly (n + 1)) : DensePoly (K n) :=
  DensePoly.ofCoeffs ((Poly.toUni p).toArray.map ofPoly)

/-- The coprime numerator and monic denominator of `P / Q`; `(0, 1)` when `Q = 0`. -/
def canonical (P Q : DensePoly (K n)) : DensePoly (K n) × DensePoly (K n) :=
  if Q == 0 then (0, DensePoly.C 1) else
  let g := DensePoly.gcd P Q
  let P' := (DensePoly.divMod P g).1
  let Q' := (DensePoly.divMod Q g).1
  let c := Q'.leadingCoeff⁻¹
  (DensePoly.scale c P', DensePoly.scale c Q')

/-- The point at which `coprimeAt` evaluates the variables of `K n`: `α` at `r`, and variable
`i` at `11 + 2 i`. -/
def point (r : ℤ) (i : Fin n) : ℤ := if isAlphaVar pα i then r else ((11 + 2 * i.val : ℕ) : ℤ)

/-- A polynomial at `point r`, modulo `q`. -/
def modAt (q : ℕ) [ZMod64.Bounds q] (r : ℤ) (c : Poly n) : ZMod64 q :=
  ((MvPoly.eval (point (pα := pα) r) c : ℤ) : ZMod64 q)

/-- Whether the resultant of `P` and `Q`, with `Q` not `0`, is not `0` at `point r` modulo the
prime `q`, with both degrees kept, for a root `r` of `p` modulo `q` (`rootMod`). A ring map from
the polynomials modulo `p(α)` to `ZMod64 q` sends `α` to `r`, so the resultant over `K n` is not
`0` either. `none` when no root of `p` modulo `q` is found. -/
def coprimeMod (q : ℕ) [ZMod64.Bounds q] (P Q : DensePoly (Poly n)) : Option Bool :=
  (rootMod q pα).map fun r =>
    let A := DensePoly.ofCoeffs (P.toArray.map (modAt (pα := pα) q r))
    let B := DensePoly.ofCoeffs (Q.toArray.map (modAt (pα := pα) q r))
    Q.size != 0 && A.size == P.size && B.size == Q.size && DensePoly.resultant A B != 0

/-- A check that `p` and `q`, as polynomials in variable `0` over `K n`, are coprime, with `q`
not `0`: `coprimeMod` at the first of eight primes modulo which `p(α)` has a root. Without an
algebraic constant that is `modPrime`. -/
def coprimeAt (p q : Poly (n + 1)) : Bool :=
  let P := Poly.toUni p
  let Q := Poly.toUni q
  (coprimeMod (pα := pα) modPrime P Q <|> coprimeMod (pα := pα) 2147483629 P Q <|>
    coprimeMod (pα := pα) 2147483587 P Q <|> coprimeMod (pα := pα) 2147483579 P Q <|>
    coprimeMod (pα := pα) 2147483563 P Q <|> coprimeMod (pα := pα) 2147483549 P Q <|>
    coprimeMod (pα := pα) 2147483543 P Q <|> coprimeMod (pα := pα) 2147483497 P Q).getD false

/-- A fraction in `n + 1` variables as the coprime numerator and monic denominator in the newest
generator over `K n`. When `coprimeAt` shows the two parts coprime, only the leading
coefficient of the denominator is divided out; otherwise `canonical` takes their gcd. -/
def fracSplit (a : Frac (n + 1)) : DensePoly (K n) × DensePoly (K n) :=
  let P := polyView a.num
  let Q := polyView a.den
  if coprimeAt (pα := pα) a.num a.den then
    let c := Q.leadingCoeff⁻¹
    (DensePoly.scale c P, DensePoly.scale c Q)
  else canonical P Q

/-- `P` evaluated at the newest generator. Its body is visible only to `Proofs/Step`,
which gives its laws. -/
@[elab_without_expected_type, no_expose]
def evalGen (P : DensePoly (K n)) : K (n + 1) :=
  ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i

/-- `N / D`, evaluated at the newest generator. -/
@[elab_without_expected_type]
def join (N D : DensePoly (K n)) : K (n + 1) := evalGen N / evalGen D

end K

end StepPart

/-! The derivation of a tower on representatives: `D p = Σᵢ ∂p/∂xᵢ · vᵢ` on a polynomial, where
`vᵢ` is the derivative of generator `i`, and the quotient rule on a fraction, with the repeated
part of the denominator cancelled first. It is one formula at every height. The derivatives `v`
are those of the first `ng` variables, the generators; the later variables are constants, with
derivative `0`, and so is `α`, wherever it stands. -/

section DerPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {n ng : ℕ}

namespace K

/-- The derivative of variable `i`: `vᵢ` for the first `ng` variables, `0` for `α` and for the
constants after them. -/
def varDer (v : Fin ng → K n) (i : Fin n) : K n :=
  if isAlphaVar pα i then 0 else (List.ofFn v).getD i 0

/-- `Σᵢ ∂p/∂xᵢ · vᵢ` over the first `ng` variables: the derivation of polynomials that sends `xᵢ`
to `vᵢ`, and `α` and the later variables to `0`. -/
def polyDer (v : Fin ng → K n) (p : Poly n) : K n :=
  ∑ i : Fin n, if i.val < ng then ofPoly (MvPoly.derivative i p) * varDer v i else 0

/-- The quotient rule on one fraction `p / q`. Let `g` be the repeated part of `q` and
`q̄ = q / g`. Then `D q = g · w` with `w = Σᵢ (∂q/∂xᵢ / g) · vᵢ`, and
`D (p / q) = (D p · q̄ - p · w) / (q · q̄)`. Only special factors of `q` could still cancel: those
that divide their own derivative, such as `t = eᵘ`, and those of the denominators of the `vᵢ`.
Each is a factor of `q̄`, so a gcd of the numerator with `q̄` cancels them, and the numerator meets
no other gcd. If an exact division by `g` fails its check, the quotient rule is used as it
stands. -/
def fracDer (v : Fin ng → K n) (a : Frac n) : K n :=
  let p := a.num
  let q := a.den
  let g := Poly.repeatedPart ng q
  let qbar := Poly.exactDiv n q g
  let dq : Fin n → Poly n := fun i => Poly.exactDiv n (MvPoly.derivative i q) g
  if g != 0 && qbar * g == q &&
      (List.finRange n).all fun i => decide (ng ≤ i.val) || dq i * g == MvPoly.derivative i q then
    divPoly (polyDer v p * ofPoly qbar - ofPoly p *
      ∑ i : Fin n, (if i.val < ng then ofPoly (dq i) * varDer v i else 0)) (q * qbar) qbar
  else
    (polyDer v p * ofPoly q - ofPoly p * polyDer v q) / ofPoly q ^ 2

end K

end DerPart

/-! The gcd of two polynomials over a field, by Euclid's algorithm with monic remainders: each
remainder is divided by its leading coefficient before it divides. The gcd is then monic unless
the second polynomial is `0`, and so are the squarefree parts, factors and denominators taken
with it. Hex's `DensePoly.gcd` returns the last remainder as it comes; over fractions its leading
coefficient is a large fraction, which every later product carries. -/

section GcdPart

open Hex

variable {F : Type} [Field F] [DecidableEq F]

/-- `p` divided by its leading coefficient, unless that is `0` or `1`. -/
def toMonic (p : DensePoly F) : DensePoly F :=
  let c := p.leadingCoeff
  if c == 0 || c == 1 then p else DensePoly.scale c⁻¹ p

/-- Euclid's algorithm from `r₀` and `r₁`, with each remainder made monic before it divides. -/
def gcdMonicAux : ℕ → DensePoly F → DensePoly F → DensePoly F
  | 0, r₀, _ => r₀
  | fuel + 1, r₀, r₁ =>
    if r₁.size == 0 then r₀ else
    let r := toMonic r₁
    gcdMonicAux fuel r (r₀ % r)

/-- The gcd of `p` and `q`, by Euclid's algorithm with monic remainders. -/
def gcdMonic (p q : DensePoly F) : DensePoly F := gcdMonicAux (q.size + 1) p q

/-- The inverse of `a` modulo `p`, when they are coprime: the first Bézout coefficient of Hex's
extended Euclidean algorithm with monic remainders, divided by the constant gcd. -/
def invMod (a p : DensePoly F) : Option (DensePoly F) :=
  let e := DensePoly.xgcdLeftMonic a p
  if e.gcd.size == 1 then some (DensePoly.scale (e.gcd.coeff 0)⁻¹ e.left % p) else none

end GcdPart

/-! `res_θ(d, A − z B)` for polynomials `d`, `A` and `B` in `θ` over `F = K n`, as a polynomial
in `z` over `F`.

`constZ d` and `subZMul A B` are `d` and `A − z B` with coefficients in `F[z]`. -/

section ResultantPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

variable {n : ℕ}

/-- `a − z b` as a polynomial in `θ` with coefficients in `F[z]`. -/
def subZMul (a b : DensePoly (K n)) : DensePoly (DensePoly (K n)) :=
  DensePoly.ofCoeffs ((List.range (max a.size b.size)).toArray.map fun j =>
    DensePoly.C (a.coeff j) - DensePoly.monomial 1 (b.coeff j))

/-- A polynomial in `θ` over `F` as one with coefficients in `F[z]` that are constant in `z`. -/
def constZ (d : DensePoly (K n)) : DensePoly (DensePoly (K n)) :=
  DensePoly.ofCoeffs (d.toArray.map DensePoly.C)

/-- `res_θ(d, A − z B)`, by subresultants over `F[z]`. -/
def resZ (d A B : DensePoly (K n)) : DensePoly (K n) :=
  DensePoly.resultant (constZ d) (subZMul A B)

/-- The monic `res_θ(d, A − z B)`. Its roots are the `A(β) / B(β)` at the roots `β` of `d`, when
`B` vanishes at none of them. -/
def monicRes (d A B : DensePoly (K n)) : DensePoly (K n) := toMonic (resZ d A B)

end ResultantPart

/-! The arithmetic over `ℚ` behind the rational relations of the constants: the coordinates of a
constant of `K 1 = ℚ(α)` in the basis `1, α, …, α^{e−1}`, the value of a row at a vector, and the
natural roots of a polynomial over `ℚ`. `ratRows`, the rows of the constants, and `natValue` and
`natRoots`, which read natural numbers from them, are in `Programs/Linear`. -/

section ConstantsPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

/-- A polynomial in `α` alone as a polynomial over `ℚ`. -/
def ratPoly (p : Poly 1) : DensePoly ℚ :=
  DensePoly.ofCoeffs ((Poly.toUni p).toArray.map fun c => ((Poly.const c : ℤ) : ℚ))

/-- `pα` over `ℚ`. -/
def alphaRat (pα : DensePoly ℤ) : DensePoly ℚ :=
  DensePoly.ofCoeffs (pα.toArray.map fun c : ℤ => (c : ℚ))

/-- The polynomial `R` over `ℚ` of degree below `e` with `R(α) = a`: `num · u / c` reduced modulo
`pα`, where `u · den + v · pα = c` comes from the extended gcd over `ℚ`, whose gcd `c` is a
nonzero constant when `den(α) ≠ 0`, since `pα` is irreducible. `0` when `den(α) = 0`. -/
def Frac.coordPoly (pα : DensePoly ℤ) (a : Frac 1) : DensePoly ℚ :=
  if isZeroAlpha pα a.den then 0 else
  let r := DensePoly.xgcd (ratPoly a.den) (alphaRat pα)
  DensePoly.scale (r.gcd.coeff 0)⁻¹
    (DensePoly.pseudoDivMod (ratPoly a.num * r.left) (alphaRat pα)).2

/-- The value `Σⱼ rⱼ qⱼ` of the row `r` at the vector `q`. -/
def rowValue (r q : List ℚ) : ℚ := (List.zipWith (· * ·) r q).sum

/-- `Σⱼ cⱼ xʲ`, by Horner's rule. -/
def evalList {α : Type} [Add α] [Mul α] [Zero α] (cs : List α) (x : α) : α :=
  cs.foldr (fun c acc => c + x * acc) 0

/-- A bound on the natural roots of a nonzero `p` over `ℚ`: a root `m ≥ 1` has
`m |lc p| ≤ Σ_{i < deg p} |pᵢ|`. -/
def natRootBound (p : Hex.DensePoly ℚ) : ℕ :=
  let S := ((List.range (p.size - 1)).map fun i => |p.coeff i|).sum / |p.leadingCoeff|
  S.num.toNat / S.den

/-- The natural roots of a nonzero `p` over `ℚ`: the root `−p₀ / p₁` of a linear `p`, and otherwise
those up to `natRootBound p`. -/
def natRootsQ (p : Hex.DensePoly ℚ) : List ℕ :=
  if p.size == 2 then
    let r := -p.coeff 0 / p.coeff 1
    if r.den == 1 && decide (0 ≤ r.num) then [r.num.toNat] else []
  else
    (List.range (natRootBound p + 1)).filter
      fun m => p.evalImpl (m : ℚ) == 0

end ConstantsPart

end SympyProofs.Calculus.RischExpLog
