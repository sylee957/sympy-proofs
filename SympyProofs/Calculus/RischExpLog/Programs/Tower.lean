module

public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Proofs.Derivation

/-! The newest generator as a monomial over the field below, and towers of logarithms and
exponentials with the derivatives of their generators. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! The newest generator of a step as a monomial over the field below, `F = K n`, and the
derivation of `F[θ]`. -/

section MonomialPart

open Hex

/-- The newest generator `θ` over a field `F`: primitive, with `θ′ = w`, as for `x` and `log a`;
or hyperexponential, with `θ′ = w θ`, as for `exp u`. -/
inductive Monomial (F : Type)
  | prim (w : F)
  | hexp (w : F)

variable {n ng : ℕ}

namespace Monomial

/-- `θ′` as a polynomial in `θ`. -/
def deriv : Monomial (K n) → DensePoly (K n)
  | prim w => DensePoly.C w
  | hexp w => DensePoly.monomial 1 w

/-- The derivatives of the generators of height `n + 1`: `θ′` for the newest one, and `v` for
those below. Its body is visible only to `Proofs/Model`, which gives its laws. -/
@[elab_without_expected_type, no_expose]
def tower (v : Fin ng → K n) (m : Monomial (K n)) : Fin (ng + 1) → K (n + 1) :=
  Fin.cons (K.evalGen m.deriv) fun i => K.lift (v i)

end Monomial

/-- The derivation of `F[θ]`: `der v` on the coefficients, with `θ′` for `θ`. -/
def polyD (v : Fin ng → K n) (m : Monomial (K n)) (p : DensePoly (K n)) :
    DensePoly (K n) :=
  DensePoly.ofCoeffs (p.toArray.map (K.der v)) + p.derivative * m.deriv

end MonomialPart

/-! Towers: `x`, with `x′ = 1`, then logarithms `log a`, with `θ′ = a′ / a`, and exponentials
`exp u`, with `θ′ = u′ θ`, over the constants `K nc`. The field of `ng` generators is
`K (nc + ng)`, and the derivatives of the generators, `Tower.der`, give its derivation, with `0`
on the constants. `Tower.derArray` computes each of them once. -/

section TowerPart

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
visible only to `Proofs/Model`, which gives its laws. -/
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

end TowerPart

end SympyProofs.Calculus.RischExpLog
