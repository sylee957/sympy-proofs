module

public import SympyProofs.Calculus.RischExpLog.LogResidue.Program
public import SympyProofs.Calculus.RischExpLog.Elementary.Program

/-! `logRelations` at a step `F(θ)`, for `x(λ) = b + Σⱼ λⱼ wⱼ`: the shape rows and the residue
rows are eliminated in turn, and the polynomial part is a problem one level down.

* **Residue unknowns.** The residue rows are at `(1, e, λ)`. The unknowns `e` are placed first in
  the problem, each with `w = 0`, and the rows are eliminated.
* **Polynomial parts.** After the eliminations `b` and the `wⱼ` are `Q / d` with `deg Q ≤ deg d`,
  with polynomial parts `κ = Q_{deg d} / lc d`. The leading coefficients of the `ℓₖ` are the
  logarithm arguments below.
* **The generator.** At `exp u` a new unknown joins, with `u′`. At `log a`, `a` joins the logarithm
  arguments, with the multiple `c` in `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ = y′ + c a′/a` from limited
  integration below. At `x` the problem is at the constants.
* **Back substitution.** An answer below, without the new unknown, gives the free coordinates of
  the second elimination, then those of the first, each checked to be integral. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The polynomial part `Q_{deg d} / lc d` of `Q / d`, for `deg Q ≤ deg d`. -/
def polyPartQ (d Q : DensePoly (K R n)) : K R n := Q.coeff (d.size - 1) / d.leadingCoeff

/-- The leading coefficient of `ℓ` in `θ`: that of its numerator, since its denominator is
monic. -/
def leadCoeffK (ℓ : K R (n + 1)) : K R n := (K.split ℓ).1.leadingCoeff

/-- The problem with `E` new unknowns placed first, each with `w = 0` and no logarithm
multiple. -/
def LogProblem.extend (p : LogProblem R nc n) (E : ℕ) : LogProblem R nc n :=
  ⟨p.b, List.replicate E 0 ++ p.ws, p.logs,
    List.replicate E (List.replicate p.logs.length 0) ++ p.coeffs⟩

/-- The quotients `Q_b :: Q₁ :: …` of the extended problem: `E` zeros after `Q_b`. -/
def extendQuots (E : ℕ) (qs : List (DensePoly (K R n))) : List (DensePoly (K R n)) :=
  qs.headD 0 :: (List.replicate E 0 ++ qs.tail)

/-- A problem at a step reduced to the level below. -/
structure LogDown (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- The elimination of the shape rows. -/
  shape : Elim
  /-- The elimination of the residue rows, at `(1, e, μ)`. -/
  residue : Elim
  /-- The number of residue unknowns `e`. -/
  nres : ℕ
  /-- The polynomial parts, with the leading coefficients of the `ℓₖ` as logarithm arguments. -/
  below : LogProblem R nc n

/-- The reduction of a problem at a step to the level below: the shape rows are eliminated, the
logarithm arguments checked, the residue rows eliminated with their unknowns placed first, and
the polynomial parts taken. -/
def logDown [RationalRelations (K R nc)] (v : Fin ng → K R n) (m : Monomial (K R n))
    (p : LogProblem R nc (n + 1)) : Option (LogDown R nc n) :=
  match shapeElim m p with
  | none => none
  | some e₁ =>
    let sh := stepShape m (p.b :: p.ws)
    let p₁ := p.subst e₁
    let qs₁ := substQuots e₁ sh.quots
    if !logArgsOk v m p₁ then none else
    match residueRows (nc := nc) v m sh.d qs₁ p₁.logs with
    | none => none
    | some rows =>
      match eliminate (qRows rows) (rows.length + p₁.ws.length) with
      | none => none
      | some e₂ =>
        let qs₂ := substQuots e₂ (extendQuots rows.length qs₁)
        some ⟨e₁, e₂, rows.length, ⟨polyPartQ sh.d (qs₂.headD 0),
          qs₂.tail.map (polyPartQ sh.d), p₁.logs.map leadCoeffK,
          ((p₁.extend rows.length).subst e₂).coeffs⟩⟩

/-- The unknowns of the problem from the free coordinates of the second elimination. -/
def LogDown.back (dn : LogDown R nc n) (μ : List ℤ) : Option (List ℤ) :=
  match dn.residue.back μ with
  | none => none
  | some eμ => dn.shape.back (eμ.drop dn.nres)

/-- The multiple `c` of `w` in `y − Σₖ cₖ ℓₖ′/ℓₖ = z′ + c w`, from limited integration below. -/
def logMultiple (B : Below R nc n) (v : Fin ng → K R n) (w y : K R n) (cs : List (K R nc))
    (ls : List (K R n)) : Option (K R nc) :=
  match B.limitedIntegrate (y - logCombo v cs ls) w with
  | some (_, c) => constValue c
  | none => none

/-- The problem below with the part of the generator: at `exp u`, a new unknown with `u′`; at
`log a`, for `arg = some a`, the argument `a` with the multiples of `a′/a` from limited
integration; at `x`, for `arg = none`, nothing. -/
def withGen (B : Below R nc n) (v : Fin ng → K R n) (m : Monomial (K R n)) (arg : Option (K R n))
    (q : LogProblem R nc n) : Option (LogProblem R nc n) :=
  match m, arg with
  | .hexp w, _ => some ⟨q.b, q.ws ++ [w], q.logs, q.coeffs ++ [List.replicate q.logs.length 0]⟩
  | .prim _, none => some q
  | .prim w, some a =>
    match (List.range q.ws.length).mapM fun j =>
        logMultiple B v w (q.ws.getD j 0) (q.coeffs.getD j []) q.logs with
    | none => none
    | some cs => some ⟨q.b, q.ws, q.logs ++ [a],
        (List.range q.ws.length).map fun j => q.coeffs.getD j [] ++ [cs.getD j 0]⟩

/-- `logRelations` at the step `F(θ)`, with the level below as oracles: the problem reduced to the
level below, solved there, and the answer substituted back. -/
def logRelationsStep [RationalRelations (K R nc)] (B : Below R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) (arg : Option (K R n)) (p : LogProblem R nc (n + 1)) :
    Option (List ℤ) :=
  match logDown v m p with
  | none => none
  | some dn =>
    match withGen B v m arg dn.below with
    | none => none
    | some q =>
      match B.logRelations q with
      | none => none
      | some μ => dn.back (μ.take dn.below.ws.length)

end SympyProofs.Calculus.RischExpLog
