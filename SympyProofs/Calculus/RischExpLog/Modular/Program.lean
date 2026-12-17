module

public import HexModArith
public import HexPoly

/-! The primes of the coprimality test modulo a prime, and roots modulo a prime.

* `modPrime` is `2³¹ − 1`, the largest modulus that Hex's `ZMod64` takes.
* With an algebraic constant `α`, the test sends `α` to a root of its minimal polynomial modulo a
  prime. `rootMod` finds one by Cantor–Zassenhaus: the linear factors of `f` over `𝔽_q` are
  `g = gcd(Xᵠ − X, f)`, and `gcd((X + a)^((q − 1)/2) − 1, g)` for `a = 1, 2, …` splits `g` until
  one factor is linear. The root is checked by evaluation, so nothing about the splitting needs
  a proof. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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

/-- A root `r` of `pα` modulo `q`, as an integer, once `pα(r) ≡ 0` checks: from the linear
factors `gcd(Xᵠ − X, pα)` over `𝔽_q`, split by `splitRoot`. `none` when `pα` has no root modulo
`q`, or when the splitting does not find one within 64 steps. -/
def rootMod (q : Nat) [ZMod64.Bounds q] (pα : DensePoly Int) : Option Int :=
  let f := polyMod q pα
  let x : DensePoly (ZMod64 q) := DensePoly.ofList [0, 1]
  let g := DensePoly.gcd (powMod f x q - x) f
  match splitRoot g 64 1 with
  | some c =>
    let r : Int := (c.toNat : Int)
    if DensePoly.eval f (r : ZMod64 q) == 0 then some r else none
  | none => none

end SympyProofs.Calculus.RischExpLog
