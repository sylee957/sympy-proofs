module

public import SympyProofs.Calculus.RischExpLog.Elementary.Program

/-! Integration at a primitive step, `θ′ = w₀ ∈ F`, as for `x` and `log a`. The level below is
used through two oracles: limited integration, `a = D b + c w₀` with `c` a constant, and
integration. Their answers are only candidates. The answer of the step is checked when it is
differentiated, so soundness needs nothing from below. Their specifications are needed for
completeness.

* Hermite reduction and the logarithmic part leave a polynomial `p` in `θ`.
* From the top coefficient down, `a θᵐ` is integrated as `(c / (m + 1)) θᵐ⁺¹ + b θᵐ`, with
  `a = D b + c w₀` from limited integration.
* The constant left is integrated by limited integration, which covers `x` over the constants,
  or else below, which covers `log a`, where `c w₀ = c a′ / a` is a logarithm. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The polynomial part `p` for a primitive `θ` with `θ′ = w₀`, from degree `j` down, adding the
integrated terms to `q`. The constant left is integrated by limited integration or below. -/
def primPoly (B : Below R nc n) (v : Fin ng → K R n) (w₀ : K R n) :
    ℕ → DensePoly (K R n) → DensePoly (K R n) → Option (DensePoly (K R n) × Elementary R n)
  | 0, p, q =>
    match B.limitedIntegrate (p.coeff 0) w₀ with
    | some (b, c) => some (q + DensePoly.C b + DensePoly.monomial 1 c, ⟨0, []⟩)
    | none =>
      match B.integrate (p.coeff 0) with
      | .elementary e => some (q, e)
      | .nonelementary => none
  | j + 1, p, q =>
    match B.limitedIntegrate (p.coeff (j + 1)) w₀ with
    | none => none
    | some (b, c) =>
      let q₀ := DensePoly.monomial (j + 2) (c / ((j + 2 : ℕ) : K R n)) +
        DensePoly.monomial (j + 1) b
      primPoly B v w₀ j (p - polyD v (.prim w₀) q₀) (q + q₀)

/-- Integration at a primitive step: Hermite reduction, the logarithmic part, the polynomial part
and the constant left. The answer is checked by differentiating. -/
def integratePrim (B : Below R nc n) (v : Fin ng → K R n) (w₀ : K R n) (f : K R (n + 1)) :
    Result R (n + 1) :=
  match hermiteReduce v (.prim w₀) f with
  | none => .nonelementary
  | some hr =>
    match logPart (nc := nc) v (.prim w₀) hr.num hr.den with
    | .nonconstant => .nonelementary
    | .failed => .nonelementary
    | .found lp =>
      let p := hr.poly + lp.poly
      match primPoly B v w₀ (p.size - 1) p 0 with
      | none => .nonelementary
      | some (q, e₀) =>
        let e : Elementary R (n + 1) :=
          ⟨hr.g + K.evalGen q + K.lift e₀.rational,
            lp.terms.map (fun t => (liftZ t.1, t.2)) ++ e₀.lift.logs⟩
        if e.deriv (K.der ((Monomial.prim w₀).tower v)) == some f then .elementary e
        else .nonelementary

end SympyProofs.Calculus.RischExpLog
