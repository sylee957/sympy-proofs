module

public import SympyProofs.Calculus.RischExpLog.Monomial.Program
public import SympyProofs.Calculus.RischExpLog.Step.Proof
public import SympyProofs.Calculus.RischExpLog.Gcd.Program

/-! Hermite reduction at one step. An element `f` of `F(θ)`, read through `split` as `N / D`, is
written `f = D g + h + r`:

* `h = a / d` is simple: `d` is squarefree and normal, and `deg a < deg d`;
* `r = p + s / θᵏ` is reduced: a polynomial, and for a hyperexponential `θ` a special part.

`canonicalRep` splits `N / D` into its polynomial, special and normal parts. `hermite` reduces
the normal part, with Yun's squarefree factorization. Each exact division and the final
simplicity of `d` are checked; a failed check gives `none`. A Bézout step needs no check: once the
gcd of Hex's extended Euclidean algorithm, with monic remainders, is a constant, the reduced
solution exists. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {n ng : ℕ}

/-- `vⁱ`, by repeated multiplication. -/
def polyPow (v : DensePoly (K R n)) : ℕ → DensePoly (K R n)
  | 0 => 1
  | i + 1 => polyPow v i * v

/-- Whether `p` and `q` are coprime: their gcd is a nonzero constant. -/
def coprime (p q : DensePoly (K R n)) : Bool :=
  (gcdMonic p q).size == 1

/-- `(b, c)` with `b p + c q = r` and `b` reduced modulo `q`, when `p` and `q` are coprime. Hex's
extended Euclidean algorithm with monic remainders gives `u p ≡ g` modulo `q`. When the gcd `g` is
a constant, `b = u r / g mod q`, `q` divides `r − b p`, and `c = (r − b p) / q`. -/
def solveBezout (p q r : DensePoly (K R n)) : Option (DensePoly (K R n) × DensePoly (K R n)) :=
  let e := DensePoly.xgcdLeftMonic p q
  if e.gcd.size == 1 then
    let b := DensePoly.scale (e.gcd.coeff 0)⁻¹ (e.left * r) % q
    some (b, (r - b * p) / q)
  else none

/-- The loop of Yun's algorithm: from `b` and `d = c - b′`, the next factor `gcd b d`. -/
def yunLoop : ℕ → DensePoly (K R n) → DensePoly (K R n) → List (DensePoly (K R n))
  | 0, _, _ => []
  | fuel + 1, b, d =>
    if b.size ≤ 1 then [] else
    let g := gcdMonic b d
    let b' := b / g
    g :: yunLoop fuel b' (d / g - b'.derivative)

/-- Yun's squarefree factorization `[d₁, d₂, …]` of `f`: `f` is `∏ dᵢ^i` up to a constant. Its
uses check what they need. -/
def yun (f : DensePoly (K R n)) : List (DensePoly (K R n)) :=
  let a := gcdMonic f f.derivative
  let b := f / a
  yunLoop f.size b (f.derivative / a - b.derivative)

/-- One Hermite step on `a / (u vʲ⁺¹)`: `b / vʲ` is integrated, leaving `a' / (u vʲ)`. -/
def hermiteStep (w : Fin ng → K R n) (m : Monomial (K R n)) (u v a : DensePoly (K R n))
    (j : ℕ) : Option (DensePoly (K R n) × DensePoly (K R n)) :=
  match solveBezout (u * polyD w m v) v (DensePoly.scale (-(j : K R n))⁻¹ a) with
  | none => none
  | some (b, c) => some (b, -DensePoly.scale (j : K R n) c - u * polyD w m b)

/-- The Hermite steps that bring the multiplicity of `v` in `u vʲ⁺¹` down to `1`, adding the
integrated parts to `g`. -/
def hermiteInner (w : Fin ng → K R n) (m : Monomial (K R n)) (u v : DensePoly (K R n)) :
    ℕ → K R (n + 1) → DensePoly (K R n) → Option (K R (n + 1) × DensePoly (K R n))
  | 0, g, a => some (g, a)
  | j + 1, g, a =>
    match hermiteStep w m u v a (j + 1) with
    | none => none
    | some (b, a') => hermiteInner w m u v j (g + K.join b (polyPow v (j + 1))) a'

/-- Hermite reduction over the squarefree factors `vs`, the first of multiplicity `i`: each factor
of multiplicity at least `2` is brought down to `1`. -/
def hermiteOuter (w : Fin ng → K R n) (m : Monomial (K R n)) :
    List (DensePoly (K R n)) → ℕ → K R (n + 1) → DensePoly (K R n) → DensePoly (K R n) →
      Option (K R (n + 1) × DensePoly (K R n) × DensePoly (K R n))
  | [], _, g, a, d => some (g, a, d)
  | v :: vs, i, g, a, d =>
    if i ≤ 1 || v.size ≤ 1 then hermiteOuter w m vs (i + 1) g a d else
    let u := d / polyPow v i
    if u * polyPow v i != d then none else
    match hermiteInner w m u v (i - 1) g a with
    | none => none
    | some (g', a') => hermiteOuter w m vs (i + 1) g' a' (u * v)

/-- Hermite reduction of `a / d`, for `d` normal: `(g, a', d')` with `a / d = D g + a' / d'`. -/
def hermite (w : Fin ng → K R n) (m : Monomial (K R n)) (a d : DensePoly (K R n)) :
    Option (K R (n + 1) × DensePoly (K R n) × DensePoly (K R n)) :=
  hermiteOuter w m (yun d) 1 0 a d

/-- The order of `θ` in `d`: the number of its lowest coefficients that vanish. -/
def ordTheta (d : DensePoly (K R n)) : ℕ :=
  ((List.range d.size).find? fun i => d.coeff i != 0).getD 0

/-- `d / θᵏ`, by dropping the lowest `k` coefficients. -/
def divTheta (k : ℕ) (d : DensePoly (K R n)) : DensePoly (K R n) :=
  DensePoly.ofCoeffs (d.toArray.extract k d.size)

/-- The order `k` of the special part `θᵏ` of `D`: `0` for a primitive `θ`. -/
def specialOrder (m : Monomial (K R n)) (D : DensePoly (K R n)) : ℕ :=
  match m with
  | .prim _ => 0
  | .hexp _ => ordTheta D

/-- The canonical representation `N / D = p + s / θᵏ + c / e`: `p` the polynomial part, `θᵏ`
the special part of `D`, which is `1` for a primitive `θ`, and `e` its normal part. -/
structure Canonical (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ) where
  /-- The polynomial part. -/
  poly : DensePoly (K R n)
  /-- The numerator of the special part. -/
  special : DensePoly (K R n)
  /-- The order of `θ` in the denominator. -/
  k : ℕ
  /-- The numerator of the normal part. -/
  num : DensePoly (K R n)
  /-- The normal part of the denominator. -/
  den : DensePoly (K R n)

/-- The canonical representation of `N / D`, checked. -/
def canonicalRep (m : Monomial (K R n)) (N D : DensePoly (K R n)) : Option (Canonical R n) :=
  let k := specialOrder m D
  let e := divTheta k D
  let qr := DensePoly.divMod N D
  if D == 0 || e * DensePoly.monomial k 1 != D || qr.1 * D + qr.2 != N then none else
  if k == 0 then some ⟨qr.1, 0, 0, qr.2, e⟩ else
  match solveBezout e (DensePoly.monomial k 1) qr.2 with
  | none => none
  | some (b, c) => some ⟨qr.1, b, k, c, e⟩

/-- The result of Hermite reduction: `f = D g + num / den + poly + special / θᵏ`. -/
structure HermiteResult (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ) where
  /-- The rational part of the integral. -/
  g : K R (n + 1)
  /-- The numerator of the simple part. -/
  num : DensePoly (K R n)
  /-- The denominator of the simple part: squarefree and normal. -/
  den : DensePoly (K R n)
  /-- The polynomial part of the reduced part. -/
  poly : DensePoly (K R n)
  /-- The numerator of the special part of the reduced part. -/
  special : DensePoly (K R n)
  /-- The order of `θ` in the denominator of the special part. -/
  k : ℕ

/-- Whether `d` is squarefree and normal for `polyD w m`. -/
def isSimple (w : Fin ng → K R n) (m : Monomial (K R n)) (d : DensePoly (K R n)) : Bool :=
  coprime d d.derivative && coprime d (polyD w m d)

/-- Hermite reduction of `f ∈ F(θ)`: `f = D g + num / den + poly + special / θᵏ`, with
`num / den` simple. -/
def hermiteReduce (w : Fin ng → K R n) (m : Monomial (K R n)) (f : K R (n + 1)) :
    Option (HermiteResult R n) :=
  let s := K.split f
  match canonicalRep m s.1 s.2 with
  | none => none
  | some c =>
    match hermite w m c.num c.den with
    | none => none
    | some (g, a, d) =>
      let qr := DensePoly.divMod a d
      if d != 0 && qr.1 * d + qr.2 == a && isSimple w m d then
        some ⟨g, qr.2, d, c.poly + qr.1, c.special, c.k⟩
      else none

end SympyProofs.Calculus.RischExpLog
