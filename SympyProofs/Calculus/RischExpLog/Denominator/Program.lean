module

public import SympyProofs.Calculus.RischExpLog.LogPart.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Specialize.Program

/-! Weak normalization and the normal denominator of `y′ + f y = Σⱼ cⱼ gⱼ` at a step `F(θ)`.

* **Weak normalization.** Let `f = a / d`, let `d₁` be the product of the factors of `d` of
  multiplicity one, and let `d = d₁ d₂`, `A = a mod d₁` and `B = d₂ D d₁ mod d₁`. At a factor `P`
  of `d₁`, the residue of `f` is `c` exactly when `P ∣ A − c B`. So the positive integer residues
  are the natural roots of `r(z) = res_θ(d₁, A − z B)`.
  * The weak normalizer is `q = ∏ₙ gcd(A − n B, d₁)ⁿ` over the positive candidates of
    `resNatRoots`, which include those roots. At any other `n` the gcd is a constant.
  * `f − q′/q` has no positive integer residue at a simple normal pole.
  * A solution `y` becomes `q y`, of `(q y)′ + (f − q′/q) q y = Σⱼ cⱼ q gⱼ`.
* **Normal denominator.** Let `d` and `e` be the normal parts of the denominators of `f` and of the
  `gⱼ`, `p = gcd(d, e)` and `h = gcd(e, ∂e) / gcd(p, ∂p)`, where `∂` is the derivative in `θ`.
  * For a weakly normalized `f`, every solution `y` has `h y` with no normal pole.
  * `z = h y` solves `a z′ + b z = Σⱼ cⱼ Gⱼ` with `a = d h`, `b = d h f − d h′` and
    `Gⱼ = d h² gⱼ`. For the denominator `d θᵏ` of `f = a₁ / (d θᵏ)`,
    `b = (h a₁ − θᵏ d h′) / θᵏ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The product of the factors of multiplicity one of `d`: with `g = gcd(d, ∂d)`, the squarefree
part `d / g` divided by its common factors with `g`. -/
def simplePart (d : DensePoly (K R n)) : DensePoly (K R n) :=
  let g := DensePoly.gcd d d.derivative
  let s := d / g
  s / DensePoly.gcd s g

/-- `∏ₙ gcd(A − n B, d₁)ⁿ` over the natural numbers `ns`. -/
def normalizerProd (A B d₁ : DensePoly (K R n)) (ns : List ℕ) : DensePoly (K R n) :=
  ns.foldr (fun (c : ℕ) acc =>
    polyPow (DensePoly.gcd (A - DensePoly.scale (c : K R n) B) d₁) c * acc) 1

/-- The weak normalizer `q` of `f`: the product of `gcd(A − c B, d₁)ᶜ` over the positive
candidates `c` of `resNatRoots`, among which are the positive integer residues at the simple
poles. -/
def weakNormalizer [RationalRelations (K R nc)] (v : Fin ng → K R n) (m : Monomial (K R n))
    (f : K R (n + 1)) : DensePoly (K R n) :=
  let s := K.split f
  let d₁ := simplePart s.2
  let A := s.1 % d₁
  let B := (s.2 / d₁ * polyD v m d₁) % d₁
  normalizerProd A B d₁ ((resNatRoots (nc := nc) d₁ A B).filter (0 < ·))

/-- The normal part of `d`: `d` without its factor `θᵏ`, for a hyperexponential `θ`. -/
def normalPart (m : Monomial (K R n)) (d : DensePoly (K R n)) : DensePoly (K R n) :=
  divTheta (specialOrder m d) d

/-- A common denominator of the `gⱼ`: the lcm of their denominators. -/
def commonDen (gs : List (K R (n + 1))) : DensePoly (K R n) :=
  gs.foldr (fun g e => e * ((K.split g).2 / DensePoly.gcd e (K.split g).2)) 1

/-- The normal denominator `h = gcd(e, ∂e) / gcd(p, ∂p)`, with `d` and `e` the normal parts of the
denominators of `f` and of the `gⱼ`, and `p = gcd(d, e)`. -/
def normalDen (m : Monomial (K R n)) (f : K R (n + 1)) (gs : List (K R (n + 1))) :
    DensePoly (K R n) :=
  let d := normalPart m (K.split f).2
  let e := normalPart m (commonDen gs)
  let p := DensePoly.gcd d e
  DensePoly.gcd e e.derivative / DensePoly.gcd p p.derivative

/-- `y′ + f y = Σⱼ cⱼ gⱼ` after weak normalization and the normal denominator. Every solution is
`y = z / (h q)`, where `z` solves `a z′ + b z = Σⱼ cⱼ Gⱼ` and has no normal pole. -/
structure NormalReduction (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ) where
  /-- The weak normalizer. -/
  q : DensePoly (K R n)
  /-- The normal denominator. -/
  h : DensePoly (K R n)
  /-- `a = d h`, for the normal part `d` of the denominator `d θᵏ` of `f₁ = f − q′/q`. -/
  a : DensePoly (K R n)
  /-- The numerator of `b = d h f₁ − d h′ = bNum / θᵏ`. -/
  bNum : DensePoly (K R n)
  /-- The power `k` of `θ` in the denominator of `f₁`. -/
  bExp : ℕ
  /-- `Gⱼ = d h² q gⱼ`. -/
  Gs : List (K R (n + 1))

/-- Weak normalization, then the normal denominator. -/
def normalReduce [RationalRelations (K R nc)] (v : Fin ng → K R n) (m : Monomial (K R n))
    (f : K R (n + 1)) (gs : List (K R (n + 1))) : NormalReduction R n :=
  let q := weakNormalizer (nc := nc) v m f
  let Q := K.evalGen q
  let f₁ := f - K.evalGen (polyD v m q) / Q
  let gs₁ := gs.map (Q * ·)
  let h := normalDen m f₁ gs₁
  let s₁ := K.split f₁
  let k := specialOrder m s₁.2
  let d := normalPart m s₁.2
  let H := K.evalGen h
  let E := K.evalGen d
  ⟨q, h, d * h, h * s₁.1 - DensePoly.monomial k 1 * (d * polyD v m h), k,
    gs₁.map (E * H * H * ·)⟩

end SympyProofs.Calculus.RischExpLog
