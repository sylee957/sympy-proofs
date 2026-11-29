module

public import SympyProofs.Calculus.RischExpLog.Elementary.Program

/-! Integration at a hyperexponential step, `θ′ = w₀ θ`, as for `exp u` with `w₀ = u′`. The
level below is used through the Risch equation and integration; their answers are candidates,
and the answer of the step is checked when it is differentiated.

* Hermite reduction and the logarithmic part leave a Laurent polynomial `Σᵢ pᵢ θⁱ`: the
  polynomial part, and the special part `s / θᵏ` for the negative powers.
* For `i ≠ 0`, `pᵢ θⁱ` is integrated as `yᵢ θⁱ`, with `y′ + i w₀ y = pᵢ` from the Risch equation.
* The coefficient `p₀` is integrated below. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The powers `i ≠ 0` of a Laurent polynomial with their coefficients: `p` for the positive
powers, and `s / θᵏ` for the negative ones. Zero coefficients are left out. -/
def laurentTerms (p s : DensePoly (K R n)) (k : ℕ) : List (ℤ × K R n) :=
  ((((List.range p.size).filter (· ≠ 0)).map fun i : ℕ => ((i : ℤ), p.coeff i)) ++
    ((List.range k).map fun j : ℕ => ((j : ℤ) - k, s.coeff j))).filter (·.2 != 0)

/-- `Σ yᵢ θⁱ`, with `y′ + i w₀ y = pᵢ` for each term `(i, pᵢ)` from the Risch equation below. -/
def laurentIntegrate (B : Below R nc n) (w₀ : K R n) :
    List (ℤ × K R n) → Option (K R (n + 1))
  | [] => some 0
  | (i, a) :: ts =>
    match B.risch ((i : K R n) * w₀) a, laurentIntegrate B w₀ ts with
    | some y, some Y => some (K.lift y * (K.gen 0 : K R (n + 1)) ^ i + Y)
    | _, _ => none

/-- Integration at a hyperexponential step: Hermite reduction, the logarithmic part, the Laurent
part by the Risch equation below, and the coefficient of `θ⁰` integrated below. The answer is
checked by differentiating. -/
def integrateHexp (B : Below R nc n) (v : Fin ng → K R n) (w₀ : K R n) (f : K R (n + 1)) :
    Result R (n + 1) :=
  match hermiteReduce v (.hexp w₀) f with
  | none => .nonelementary
  | some hr =>
    match logPart (nc := nc) v (.hexp w₀) hr.num hr.den with
    | .nonconstant => .nonelementary
    | .failed => .nonelementary
    | .found lp =>
      let p := hr.poly + lp.poly
      match laurentIntegrate B w₀ (laurentTerms p hr.special hr.k), B.integrate (p.coeff 0) with
      | some y, .elementary e₀ =>
        let e : Elementary R (n + 1) :=
          ⟨hr.g + y + K.lift e₀.rational,
            lp.terms.map (fun t => (liftZ t.1, t.2)) ++ e₀.lift.logs⟩
        if e.deriv (K.der ((Monomial.hexp w₀).tower v)) == some f then .elementary e
        else .nonelementary
      | _, _ => .nonelementary

end SympyProofs.Calculus.RischExpLog
