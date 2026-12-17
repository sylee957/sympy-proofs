module

public import SympyProofs.Calculus.RischExpLog.Monomial.Program

/-! Towers: `x`, with `x′ = 1`, then logarithms `log a`, with `θ′ = a′ / a`, and exponentials
`exp u`, with `θ′ = u′ θ`, over the constants `K nc`. The field of `ng` generators is
`K (nc + ng)`, and the derivatives of the generators, `Tower.der`, give its derivation, with `0`
on the constants. `Tower.derArray` computes each of them once. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

variable {nc : ℕ}

/-- `x`, then logarithms and exponentials over the fields below, over the constants `K nc`. A
tower with `ng` generators has the field `K (nc + ng)`, and `nc + (ng + 1)` is `(nc + ng) + 1`,
so each generator is the newest variable `0`. -/
inductive Tower (nc : ℕ) : ℕ → Type
  /-- `x`, with `x′ = 1`. -/
  | x : Tower nc 1
  /-- `θ = log a` over the field of `t`, with `θ′ = a′ / a`. -/
  | log {ng : ℕ} (t : Tower nc (ng + 1)) (a : K (nc + (ng + 1))) : Tower nc (ng + 2)
  /-- `θ = exp u` over the field of `t`, with `θ′ = u′ θ`. -/
  | exp {ng : ℕ} (t : Tower nc (ng + 1)) (u : K (nc + (ng + 1))) : Tower nc (ng + 2)

/-- The derivatives of the generators: `x′ = 1`, then `θ′` for each generator. Its body is
visible only to the proofs of `Tower/`; other components use its interface in
`Tower/Proof.lean`. -/
@[no_expose]
def Tower.der : {ng : ℕ} → Tower nc ng → Fin ng → K (nc + ng)
  | _, .x => (Monomial.prim (1 : K nc)).tower Fin.elim0
  | _, .log t a => (Monomial.prim (K.der t.der a / a)).tower t.der
  | _, .exp t u => (Monomial.hexp (K.der t.der u)).tower t.der

/-- The derivatives of the generators as an array, each computed once from the array below.
`der` is a function, and each use of it computes the derivatives again, so the programs read
this array. -/
def Tower.derArray : {ng : ℕ} → Tower nc ng → Array (K (nc + ng))
  | _, .x => Array.ofFn ((Monomial.prim (1 : K nc)).tower Fin.elim0)
  | _, .log (ng := ng) t a =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Array.ofFn ((Monomial.prim (K.der v a / a)).tower v)
  | _, .exp (ng := ng) t u =>
    let d := t.derArray
    let v : Fin (ng + 1) → K (nc + (ng + 1)) := fun i => d.getD i 0
    Array.ofFn ((Monomial.hexp (K.der v u)).tower v)

end SympyProofs.Calculus.RischExpLog
