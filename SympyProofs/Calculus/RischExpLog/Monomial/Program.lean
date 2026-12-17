module

public import SympyProofs.Calculus.RischExpLog.Der.Proof
public import SympyProofs.Calculus.RischExpLog.Step.Program

/-! The newest generator of a step as a monomial over the field below, `F = K n`, and the
derivation of `F[θ]`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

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
those below. Its body is visible only to the proofs of `Monomial/`; other components use its
interface in `Monomial/Tower.lean`. -/
@[elab_without_expected_type, no_expose]
def tower (v : Fin ng → K n) (m : Monomial (K n)) : Fin (ng + 1) → K (n + 1) :=
  Fin.cons (K.evalGen m.deriv) fun i => K.lift (v i)

end Monomial

/-- The derivation of `F[θ]`: `der v` on the coefficients, with `θ′` for `θ`. -/
def polyD (v : Fin ng → K n) (m : Monomial (K n)) (p : DensePoly (K n)) :
    DensePoly (K n) :=
  DensePoly.ofCoeffs (p.toArray.map (K.der v)) + p.derivative * m.deriv

end SympyProofs.Calculus.RischExpLog
