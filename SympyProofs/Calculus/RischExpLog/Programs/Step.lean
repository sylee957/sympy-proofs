module

public import SympyProofs.Calculus.RischExpLog.Proofs.Field
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import Mathlib.Data.Rat.Defs

/-! One step from `K Γ n` to `K Γ (n + 1)`: an element as a quotient of polynomials in the newest
generator, the derivation, monic common divisors, the resultant in `z`, and rows over `ℚ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! One step of a tower on representatives. A polynomial in the `n + 1` variables of `K Γ (n + 1)`
is a polynomial in the newest generator, variable `0`, over `K Γ n`. `canonical` makes a quotient
of two such polynomials coprime with a monic denominator, and `join` evaluates one at the newest
generator. -/

section StepPart

variable {Γ : Consts}

open Hex

variable {n : ℕ}

namespace K

/-- A polynomial in the variables of `K Γ (n + 1)` as a polynomial in variable `0` over `K Γ n`. -/
def polyView (p : Poly (Γ.vars (n + 1))) : DensePoly (K Γ n) :=
  DensePoly.ofCoeffs ((Poly.toUni p).toArray.map fun c : Poly (Γ.vars n) => ofPoly c)

/-- The coprime numerator and monic denominator of `P / Q`; `(0, 1)` when `Q = 0`. -/
def canonical (P Q : DensePoly (K Γ n)) : DensePoly (K Γ n) × DensePoly (K Γ n) :=
  if Q == 0 then (0, DensePoly.C 1) else
  let g := DensePoly.gcd P Q
  let P' := (DensePoly.divMod P g).1
  let Q' := (DensePoly.divMod Q g).1
  let c := Q'.leadingCoeff⁻¹
  (DensePoly.scale c P', DensePoly.scale c Q')

/-- A polynomial modulo `q` at a point: the last variable at `r`, and variable `i` at
`11 + 2 i`. -/
def modAt {k : ℕ} (q : ℕ) [ZMod64.Bounds q] (r : ℤ) (c : Poly (k + 1)) : ZMod64 q :=
  ((MvPoly.eval (Fin.lastCases r fun i => 11 + 2 * (i.val : ℤ)) c : ℤ) : ZMod64 q)

/-- `p` with the variables of `K Γ n` other than `α` at the point of `modAt`. -/
def constsAt (Γ : Consts) (n : ℕ) : DensePoly ℤ :=
  DensePoly.ofCoeffs ((Poly.toLast (Γ.poly n)).toArray.map
    (MvPoly.eval fun i => 11 + 2 * (i.val : ℤ)))

/-- Whether the resultant of `P` and `Q`, with `Q` not `0`, is not `0` at the point of `modAt`
modulo the prime `q`, with both degrees kept, for `α` at a root `r` of `p` there (`rootMod`). A
ring map from the polynomials modulo `p(α)` to `ZMod64 q` takes these values, so the resultant
over `K Γ n` is not `0` either. `none` when no root is found. -/
def coprimeMod (q : ℕ) [ZMod64.Bounds q] (P Q : DensePoly (Poly (Γ.vars n))) : Option Bool :=
  (rootMod q (constsAt Γ n)).map fun r =>
    let A := DensePoly.ofCoeffs (P.toArray.map (modAt q r))
    let B := DensePoly.ofCoeffs (Q.toArray.map (modAt q r))
    Q.size != 0 && A.size == P.size && B.size == Q.size && DensePoly.resultant A B != 0

/-- A check that `p` and `q`, as polynomials in variable `0` over `K Γ n`, are coprime, with `q`
not `0`: `coprimeMod` at the first of eight primes modulo which `p` has a root. -/
def coprimeAt (p q : Poly (Γ.vars (n + 1))) : Bool :=
  let P := Poly.toUni p
  let Q := Poly.toUni q
  let test (q : ℕ) [ZMod64.Bounds q] := coprimeMod (Γ := Γ) (n := n) q P Q
  (test modPrime <|> test 2147483629 <|> test 2147483587 <|> test 2147483579 <|>
    test 2147483563 <|> test 2147483549 <|> test 2147483543 <|> test 2147483497).getD false

/-- A fraction in `n + 1` variables as the coprime numerator and monic denominator in the newest
generator over `K Γ n`. When `coprimeAt` shows the two parts coprime, only the leading
coefficient of the denominator is divided out; otherwise `canonical` takes their gcd. -/
def fracSplit (a : Frac Γ (n + 1)) : DensePoly (K Γ n) × DensePoly (K Γ n) :=
  let P := polyView a.num
  let Q := polyView a.den
  if coprimeAt (Γ := Γ) (n := n) a.num a.den then
    let c := Q.leadingCoeff⁻¹
    (DensePoly.scale c P, DensePoly.scale c Q)
  else canonical P Q

/-- `P` evaluated at the newest generator. Its body is visible only to `Proofs/Step`,
which gives its laws. -/
@[elab_without_expected_type, no_expose]
def evalGen (P : DensePoly (K Γ n)) : K Γ (n + 1) :=
  ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i

/-- `N / D`, evaluated at the newest generator. -/
@[elab_without_expected_type]
def join (N D : DensePoly (K Γ n)) : K Γ (n + 1) := evalGen N / evalGen D

end K

end StepPart

/-! The derivation of a tower on representatives: `D p = Σᵢ ∂p/∂xᵢ · vᵢ` on a polynomial, where
`vᵢ` is the derivative of generator `i`, and the quotient rule on a fraction, with the repeated
part of the denominator cancelled first. It is one formula at every height. The constants are not
among the `xᵢ`, so their derivative is `0`. -/

section DerPart

open Hex

variable {Γ : Consts} {n : ℕ}

/-- Generator `i` as a variable of `K Γ n`. -/
def Consts.genVar (Γ : Consts) {n : ℕ} (i : Fin n) : Fin (Γ.vars n) :=
  ⟨i, by unfold Consts.vars; omega⟩

namespace K

/-- `Σᵢ ∂p/∂xᵢ · vᵢ` over the generators: the derivation of polynomials that sends `xᵢ` to `vᵢ`
and the constants to `0`. -/
def polyDer (v : Fin n → K Γ n) (p : Poly (Γ.vars n)) : K Γ n :=
  ∑ i, ofPoly (MvPoly.derivative (Γ.genVar i) p) * v i

/-- The quotient rule on one fraction `p / q`. Let `g` be the repeated part of `q` and
`q̄ = q / g`. Then `D q = g · w` with `w = Σᵢ (∂q/∂xᵢ / g) · vᵢ`, and
`D (p / q) = (D p · q̄ - p · w) / (q · q̄)`. Only special factors of `q` could still cancel: those
that divide their own derivative, such as `t = eᵘ`, and those of the denominators of the `vᵢ`.
Each is a factor of `q̄`, so a gcd of the numerator with `q̄` cancels them, and the numerator meets
no other gcd. If an exact division by `g` fails its check, the quotient rule is used as it
stands. -/
def fracDer (v : Fin n → K Γ n) (a : Frac Γ n) : K Γ n :=
  let p := a.num
  let q := a.den
  let g := Poly.repeatedPart n q
  let qbar := Poly.exactDiv _ q g
  let dq : Fin n → Poly (Γ.vars n) := fun i =>
    Poly.exactDiv _ (MvPoly.derivative (Γ.genVar i) q) g
  if g != 0 && qbar * g == q &&
      (List.finRange n).all fun i => dq i * g == MvPoly.derivative (Γ.genVar i) q then
    divPoly (polyDer v p * ofPoly qbar - ofPoly p * ∑ i, ofPoly (dq i) * v i) (q * qbar) qbar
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

/-! `res_θ(d, A − z B)` for polynomials `d`, `A` and `B` in `θ` over `F = K Γ n`, as a polynomial
in `z` over `F`.

`constZ d` and `subZMul A B` are `d` and `A − z B` with coefficients in `F[z]`. -/

section ResultantPart

variable {Γ : Consts}

open Hex

variable {n : ℕ}

/-- `a − z b` as a polynomial in `θ` with coefficients in `F[z]`. -/
def subZMul (a b : DensePoly (K Γ n)) : DensePoly (DensePoly (K Γ n)) :=
  DensePoly.ofCoeffs ((List.range (max a.size b.size)).toArray.map fun j =>
    DensePoly.C (a.coeff j) - DensePoly.monomial 1 (b.coeff j))

/-- A polynomial in `θ` over `F` as one with coefficients in `F[z]` that are constant in `z`. -/
def constZ (d : DensePoly (K Γ n)) : DensePoly (DensePoly (K Γ n)) :=
  DensePoly.ofCoeffs (d.toArray.map DensePoly.C)

/-- `res_θ(d, A − z B)`, by subresultants over `F[z]`. -/
def resZ (d A B : DensePoly (K Γ n)) : DensePoly (K Γ n) :=
  DensePoly.resultant (constZ d) (subZMul A B)

/-- The monic `res_θ(d, A − z B)`. Its roots are the `A(β) / B(β)` at the roots `β` of `d`, when
`B` vanishes at none of them. -/
def monicRes (d A B : DensePoly (K Γ n)) : DensePoly (K Γ n) := toMonic (resZ d A B)

end ResultantPart

/-! The arithmetic behind the rational relations of the constants: the coordinates of a constant
in the basis `1, α, …, α^{e−1}` over `ℚ(γ₁, …, γₘ)`, which is the field of a tower with the `γ`s
as generators over `ℚ`; the value of a row at a vector; and the natural roots of a polynomial over
`ℚ`. `ratRows`, the rows of the constants, and `natValue` and `natRoots`, which read natural
numbers from them, are in `Programs/Linear`. -/

section ConstantsPart

open Hex

variable {Γ : Consts}

/-- A polynomial in `γ₁, …, γₘ` as an element of `ℚ(γ₁, …, γₘ)`. -/
def ofGamma {m : ℕ} (p : Poly m) : K (.free 0) m :=
  K.ofPoly (Poly.ofLast (DensePoly.C (p.cast (Nat.zero_add m).symm)) : Poly (0 + m + 1))

/-- The coefficients in `α` of a polynomial in the constants. -/
def alphaPoly {m : ℕ} (P : DensePoly (Poly m)) : DensePoly (K (.free 0) m) :=
  DensePoly.ofCoeffs (P.toArray.map ofGamma)

/-- The polynomial `R` over `ℚ(γ₁, …, γₘ)` of degree below `e` with `R(α) = a`: `num · u / c`
reduced modulo `p`, where `u · den + v · p = c` comes from the extended gcd, whose gcd `c` is a
nonzero constant when `den ≠ 0`, since `p` is irreducible. `0` when `den = 0`. -/
def Frac.coords (a : Frac Γ 0) : DensePoly (K (.free 0) Γ.m) :=
  if Γ.isZero a.den then 0 else
  let p := alphaPoly Γ.p
  let r := DensePoly.xgcd (alphaPoly (Poly.toLast a.den)) p
  DensePoly.scale (r.gcd.coeff 0)⁻¹
    (DensePoly.pseudoDivMod (alphaPoly (Poly.toLast a.num) * r.left) p).2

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
