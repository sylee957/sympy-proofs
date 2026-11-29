module

public import SympyProofs.Calculus.RischExpLog.Bound.Program
public import SympyProofs.Calculus.RischExpLog.Denominator.Program

/-! The special denominator and the polynomial right side of `a z′ + b z = Σⱼ cⱼ Gⱼ` at a step
`F(θ)`, after weak normalization and the normal denominator: `a ∈ F[θ]`, `b = bₙ / θᵏ`, and `z`
with no normal pole.

* **Polynomial right side.** The canonical representation splits each `Gⱼ` into a Laurent part
  `Qⱼ / θ^{kⱼ}` and a proper fraction `Fⱼ` with a normal denominator. Since `a z′ + b z` has no
  normal pole, the `Fⱼ` cancel: `Σⱼ cⱼ Fⱼ = 0`, a constant system.
* **Special denominator**, for `θ = exp u`. Let `b = bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`, and
  let `e` be the largest order of a pole of a Laurent part at `θ`. A pole of `z` of order `t` makes
  `t + k_b ≤ e`, unless `k_b = 0`, `bₙ(0) ≠ 0` and `−bₙ(0) / a(0) + t u′` is a logarithmic
  derivative; then `t` comes from `logRelations` below. So `r = θˢ z` is a polynomial, for `s`
  the larger of `e − k_b` and that integer.
* `r` solves `A r′ + B r = Σⱼ cⱼ Hⱼ` with `A = θ^{k_b} a`, `B = bₙ − s u′ θ^{k_b} a` and
  `Hⱼ = θ^{s + k_b} Qⱼ / θ^{kⱼ}`, all polynomials. For a primitive `θ`, `s = 0`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- The Laurent part `Q / θᵏ` of `G`, as `(Q, k)`, and its proper fraction with a normal
denominator, from the canonical representation `G = p + s / θᵏ + c / e`. -/
def laurentPart (m : Monomial (K R n)) (G : K R (n + 1)) :
    DensePoly (K R n) × ℕ × K R (n + 1) :=
  match canonicalRep m (K.split G).1 (K.split G).2 with
  | some c => (c.poly * DensePoly.monomial c.k 1 + c.special, c.k, K.join c.num c.den)
  | none => (0, 0, G)

/-- The order of the pole of `Q / θᵏ` at `θ`. -/
def poleOrder (Q : DensePoly (K R n)) (k : ℕ) : ℕ :=
  if Q.size == 0 then 0 else k - ordTheta Q

/-- `θ′ / θ` for a hyperexponential `θ`, and `0` for a primitive one. -/
def Monomial.logDer : Monomial (K R n) → K R n
  | .prim _ => 0
  | .hexp w => w

/-- The integer `t` that makes `α + t w` a logarithmic derivative, from `logRelations` below,
or `0`. -/
def specialDegree (B : Below R nc n) (α w : K R n) : ℕ := logDegree B α (-w)

/-- The equation after the special denominator: every solution is `z = r / θˢ`, with `r` a
polynomial solving `A r′ + B r = Σⱼ cⱼ Hⱼ` and the `cⱼ` satisfying the rows. -/
structure SpecialReduction (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- The power of `θ` in the special denominator. -/
  s : ℕ
  /-- `A = θ^{k_b} a`. -/
  A : DensePoly (K R n)
  /-- `B = bₙ − s u′ θ^{k_b} a`. -/
  B : DensePoly (K R n)
  /-- `Hⱼ = θ^{s + k_b} Qⱼ / θ^{kⱼ}`. -/
  Hs : List (DensePoly (K R n))
  /-- `Σⱼ cⱼ Fⱼ = 0` for the proper fractions `Fⱼ` of the `Gⱼ`, as rows over `C`. -/
  rows : List (List (K R nc))

/-- `b = bNum / θ^bExp` as `bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`. -/
def reduceLaurent (bNum : DensePoly (K R n)) (bExp : ℕ) : DensePoly (K R n) × ℕ :=
  let t₀ := if bNum.size == 0 then bExp else min (ordTheta bNum) bExp
  (divTheta t₀ bNum, bExp - t₀)

/-- The largest order of a pole at `θ` among the Laurent parts. -/
def maxPole (parts : List (DensePoly (K R n) × ℕ × K R (n + 1))) : ℕ :=
  (parts.map fun p => poleOrder p.1 p.2.1).foldr max 0

/-- The power `s` of the special denominator, for `b = bₙ / θ^{k_b}` and the largest pole order
`e` of the right sides: `e − k_b`, and for `θ = exp u` with `k_b = 0` and `bₙ(0) ≠ 0` also the
integer `t` that makes `−bₙ(0) / a(0) + t u′` a logarithmic derivative below. -/
def specialExp (B : Below R nc n) (m : Monomial (K R n)) (a bn : DensePoly (K R n)) (kb e : ℕ) :
    ℕ :=
  match m with
  | .prim _ => e - kb
  | .hexp w =>
    if kb == 0 && bn.coeff 0 != 0 then
      max (e - kb) (specialDegree B (-(bn.coeff 0 / a.coeff 0)) w)
    else e - kb

/-- The special denominator and the polynomial right side of `a z′ + b z = Σⱼ cⱼ Gⱼ`, for
`b = bNum / θ^bExp`. -/
def specialReduce (B : Below R nc n) (m : Monomial (K R n)) (a bNum : DensePoly (K R n))
    (bExp : ℕ) (Gs : List (K R (n + 1))) : SpecialReduction R nc n :=
  let bk := reduceLaurent bNum bExp
  let parts := Gs.map (laurentPart m)
  let s := specialExp B m a bk.1 bk.2 (maxPole parts)
  let A := DensePoly.monomial bk.2 1 * a
  ⟨s, A, bk.1 - DensePoly.scale ((s : K R n) * m.logDer) A,
    parts.map fun p => divTheta p.2.1 (DensePoly.monomial (s + bk.2) 1 * p.1),
    constRows (n + 1) (parts.map (·.2.2))⟩

end SympyProofs.Calculus.RischExpLog
