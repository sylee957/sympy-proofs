module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Programs.Risch

/-! `logRelations` at one step: the integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic
derivative, from its shape, its residues, and the same problem one level down. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

open Hex

/-! `logRelations` at a step `F(θ)`, for `x(λ) = b + Σⱼ λⱼ wⱼ` with `b` and the `wⱼ` in `F(θ)`.

* **Shape.** Over the common denominator `M` of `b` and the `wⱼ`, let `d` be the squarefree part
  of the normal part of `M`, and `S = M / d`. With `gᵢ = Pᵢ / M` and `Pᵢ = S Qᵢ + Rᵢ`, the element
  `d Σᵢ cᵢ gᵢ` is a polynomial of degree at most `deg d` exactly when `Σᵢ cᵢ Rᵢ = 0` and `Σᵢ cᵢ Qᵢ`
  has no coefficient above `deg d`. These are rows over `C` at `(1, λ)`, and every logarithmic
  derivative meets them. After their elimination, `b` and the `wⱼ` are `Q / d` with
  `deg Q ≤ deg d`, and the quotients `Q` combine like the elements.
* **Logarithm arguments.** Each `ℓₖ` is checked to be nonzero, and each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` to
  have no normal pole: the normal part of its denominator is a constant. -/

section LogStepPart

variable {n : ℕ}

/-- The shape of `g₁, …, gₘ ∈ F(θ)`: over the common denominator `M`, `d` is the squarefree part of
the normal part of `M`, `S = M / d`, and `gᵢ = Pᵢ / M` with `Pᵢ = S Qᵢ + Rᵢ`. -/
structure Shape (Γ : Consts) (n : ℕ) where
  /-- The squarefree part of the normal part of the common denominator. -/
  d : DensePoly (K Γ n)
  /-- The quotients `Qᵢ`. -/
  quots : List (DensePoly (K Γ n))
  /-- The remainders `Rᵢ`. -/
  rems : List (DensePoly (K Γ n))

/-- The shape of `g₁, …, gₘ`. -/
def stepShape (m : Monomial (K Γ n)) (gs : List (K Γ (n + 1))) : Shape Γ n :=
  let M := commonDen gs
  let d := sqfPart (normalPart m M)
  let S := M / d
  let ps := gs.map fun g => (K.split g).1 * (M / (K.split g).2)
  ⟨d, ps.map (· / S), ps.map (· % S)⟩

/-- The rows over `C` at `c`: `Σᵢ cᵢ Rᵢ = 0`, and `Σᵢ cᵢ Qᵢ` has no coefficient above `deg d`. -/
def Shape.rows (sh : Shape Γ n) : List (List (K Γ 0)) :=
  polyRows sh.rems ++ topRows sh.quots (sh.d.size - 1)

/-- `Σⱼ qⱼ pⱼ` for rationals `qⱼ` and polynomials `pⱼ`. -/
def ratComb (qs : List ℚ) (ps : List (DensePoly (K Γ n))) : DensePoly (K Γ n) :=
  (List.zipWith (fun (q : ℚ) p => DensePoly.scale (q : K Γ n) p) qs ps).foldr (· + ·) 0

/-- The quotients `Q_b, Q₁, …` after `λ = λ₀ + Σₗ μₗ Nₗ`: `Q_b + Σⱼ λ₀ⱼ Qⱼ`, and `Σⱼ Nₗⱼ Qⱼ` for
each `Nₗ`. -/
def substQuots (e : Elim) : List (DensePoly (K Γ n)) → List (DensePoly (K Γ n))
  | [] => []
  | qb :: qs => (qb + ratComb e.point qs) :: e.basis.map (ratComb · qs)

/-- The elimination of the shape rows of a problem at a step. -/
def shapeElim (m : Monomial (K Γ n)) (p : LogProblem Γ (n + 1)) :
    Option Elim :=
  eliminate (qRows (stepShape m (p.b :: p.ws)).rows) p.ws.length

/-- The logarithm arguments are nonzero, and each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` has no normal pole: the
normal part of its denominator is a constant. -/
def logArgsOk (v : Fin n → K Γ n) (m : Monomial (K Γ n)) (p : LogProblem Γ (n + 1)) : Bool :=
  p.logs.all (· != 0) && (List.range p.ws.length).all fun j =>
    (normalPart m (K.split (p.ws.getD j 0 -
      logCombo (m.tower v) (p.coeffs.getD j []) p.logs)).2).size == 1

end LogStepPart

/-! The integer residues of `x(λ) = b + Σⱼ λⱼ wⱼ` at a step `F(θ)`, after the shape rows: with
`b = Q_b / d` and `wⱼ = Qⱼ / d`, the residue at a root `β` of `d` is `ρ_β + Σⱼ λⱼ γⱼ(β)`, with
`ρ_β = Q_b(β) / (D d)(β)` and `γⱼ(β) = Qⱼ(β) / (D d)(β)`.

* **Pieces.** `d` is refined by `gcd`s with the numerators and denominators of the `ℓₖ` and their
  chains `p, gcd(p, ∂p), …`, so that every `ℓₖ` has a single order on each piece `Q`.
* **Residues on a piece.** `D d` is inverted modulo `Q`, and each `γⱼ(Q) = Qⱼ / D d mod Q` is
  checked to be a constant of `C`. The `ρ_β` are the roots of the monic `S = res_θ(Q, Q_b − z D d)`,
  checked to have coefficients in `C`.
* **A representative.** With `N = deg S`, the roots of `T = N^N S((z − s_{N−1}) / N)` are
  `N ρ_β + s_{N−1}`. They are found as natural roots at `z` and at `−z`, and `T ∣ ∏ (z − t)^N` over
  those congruent to the first one `t₀` modulo `N` is checked. Then every `ρ_β` is
  `ρ_Q = (t₀ − s_{N−1}) / N` plus an integer.
* **Rows.** The piece gives `ρ_Q − e_Q + Σⱼ λⱼ γⱼ(Q) = 0` at `(1, e, λ)`, with a new integer
  unknown `e_Q`, placed first. -/

section LogResiduePart

variable {n : ℕ}

/-- Each piece `Q` split by `a` into `gcd(Q, a)` and `Q / gcd(Q, a)`, keeping the pieces that are
not constant. -/
def refineBy (a : DensePoly (K Γ n)) (pieces : List (DensePoly (K Γ n))) :
    List (DensePoly (K Γ n)) :=
  pieces.flatMap fun Q =>
    let g := gcdMonic Q a
    [g, Q / g].filter fun P => 1 < P.size

/-- `p, gcd(p, ∂p), …` while not constant: the roots of the `i`th are the roots of `p` of
multiplicity above `i`. -/
def multChain : ℕ → DensePoly (K Γ n) → List (DensePoly (K Γ n))
  | 0, _ => []
  | fuel + 1, p => if p.size ≤ 1 then [] else p :: multChain fuel (gcdMonic p p.derivative)

/-- The chains of the numerators and denominators of the `ℓₖ`. -/
def refiners (logs : List (K Γ (n + 1))) : List (DensePoly (K Γ n)) :=
  logs.flatMap fun ℓ => multChain (K.split ℓ).1.size (K.split ℓ).1 ++
    multChain (K.split ℓ).2.size (K.split ℓ).2

/-- The pieces of `d`: factors of `d` on which every `ℓₖ` has a single order. -/
def pieces (d : DensePoly (K Γ n)) (logs : List (K Γ (n + 1))) : List (DensePoly (K Γ n)) :=
  (refiners logs).foldr refineBy ([d].filter fun P => 1 < P.size)

/-- The constant of `C` that a polynomial of size at most `1` is, if any. -/
def constOf (p : DensePoly (K Γ n)) : Option (K Γ 0) :=
  if p.size ≤ 1 then constValue (p.coeff 0) else none

/-- `z − c` over `C`. -/
def linFactor (c : K Γ 0) : DensePoly (K Γ 0) := DensePoly.monomial 1 1 - DensePoly.C c

/-- `Σᵢ sᵢ N^{N−i} (z − s_{N−1})ⁱ = N^N S((z − s_{N−1}) / N)` for `S = Σᵢ sᵢ zⁱ` of degree `N`, by
Horner's rule: its roots are `N σ + s_{N−1}` for the roots `σ` of `S`. -/
def shiftRoots (ss : List (K Γ 0)) : DensePoly (K Γ 0) :=
  let N := ss.length - 1
  ((List.range ss.length).zip ss).foldr (fun ic acc =>
    acc * linFactor (ss.getD (N - 1) 0) + DensePoly.C (ic.2 * (N : K Γ 0) ^ (N - ic.1))) 0

/-- The integer roots of a nonzero `Σᵢ cᵢ zⁱ` over `C`: the natural roots at `z` and at `−z`. -/
def intRoots (cs : List (K Γ 0)) : List ℤ :=
  (natRoots cs).map (fun m : ℕ => (m : ℤ)) ++
    (natRoots ((List.range cs.length).map fun i => (-1) ^ i * cs.getD i 0)).map
      fun m : ℕ => -(m : ℤ)

/-- `ρ_Q`, for a monic `S = Σᵢ sᵢ zⁱ` over `C` of degree `N ≥ 1` whose roots are congruent modulo
`ℤ`: the roots `t` of `T = N^N S((z − s_{N−1}) / N)` are integers congruent modulo `N`, and
`ρ_Q = (t₀ − s_{N−1}) / N` for the first. `T ∣ ∏ (z − t)^N` is checked, over the integer roots `t`
congruent to `t₀`. -/
def rhoRep (ss : List (K Γ 0)) : Option (K Γ 0) :=
  let N := ss.length - 1
  if N == 0 || ss.getLast? != some 1 then none else
  let T := shiftRoots ss
  match intRoots ((List.range T.size).map T.coeff) with
  | [] => none
  | t₀ :: ts =>
    let rs := (t₀ :: ts).filter fun t => (t - t₀) % (N : ℤ) == 0
    let P := (rs.map fun t => polyPow (linFactor ((t : ℤ) : K Γ 0)) N).foldr (· * ·) 1
    if P % T != 0 then none else
    some (((t₀ : ℤ) - ss.getD (N - 1) 0) / (N : K Γ 0))

/-- The residues at the roots of a piece `Q` of `d`, for `x(λ) = (Q_b + Σⱼ λⱼ Qⱼ) / d`: `ρ_Q`, with
every residue of `b` on `Q` equal to `ρ_Q` plus an integer, and the residues `γⱼ(Q)` of the `wⱼ`,
constants of `C`. -/
def pieceResidues (v : Fin n → K Γ n) (m : Monomial (K Γ n))
    (d Qb : DensePoly (K Γ n)) (Qs : List (DensePoly (K Γ n))) (Q : DensePoly (K Γ n)) :
    Option (K Γ 0 × List (K Γ 0)) :=
  let Dd := polyD v m d
  match invMod Dd Q with
  | none => none
  | some inv =>
  match Qs.mapM fun Qj => constOf ((Qj * inv) % Q) with
  | none => none
  | some γs =>
    let S := monicRes Q Qb Dd
    match ((List.range S.size).map S.coeff).mapM constValue with
    | none => none
    | some ss => (rhoRep ss).map fun ρ => (ρ, γs)

/-- The rows of integer residues at `(1, e, λ)`: for the `i`th piece, `ρ_Q − e_i + Σⱼ λⱼ γⱼ(Q) = 0`,
with the residues of `quots = Q_b :: Q₁ :: …`. -/
def residueRows (v : Fin n → K Γ n) (m : Monomial (K Γ n))
    (d : DensePoly (K Γ n)) (quots : List (DensePoly (K Γ n))) (logs : List (K Γ (n + 1))) :
    Option (List (List (K Γ 0))) :=
  let Ps := pieces d logs
  match (Ps.mapM (pieceResidues v m d (quots.headD 0) quots.tail)) with
  | none => none
  | some rs => some ((List.range rs.length).zip rs |>.map fun irs =>
      irs.2.1 :: (unitRow rs.length irs.1).map (- ·) ++ irs.2.2)

end LogResiduePart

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

section LogRecursionPart

variable {n : ℕ}

/-- The polynomial part `Q_{deg d} / lc d` of `Q / d`, for `deg Q ≤ deg d`. -/
def polyPartQ (d Q : DensePoly (K Γ n)) : K Γ n := Q.coeff (d.size - 1) / d.leadingCoeff

/-- The leading coefficient of `ℓ` in `θ`: that of its numerator, since its denominator is
monic. -/
def leadCoeffK (ℓ : K Γ (n + 1)) : K Γ n := (K.split ℓ).1.leadingCoeff

/-- The problem with `E` new unknowns placed first, each with `w = 0` and no logarithm
multiple. -/
def LogProblem.extend (p : LogProblem Γ n) (E : ℕ) : LogProblem Γ n :=
  ⟨p.b, List.replicate E 0 ++ p.ws, p.logs,
    List.replicate E (List.replicate p.logs.length 0) ++ p.coeffs⟩

/-- The quotients `Q_b :: Q₁ :: …` of the extended problem: `E` zeros after `Q_b`. -/
def extendQuots (E : ℕ) (qs : List (DensePoly (K Γ n))) : List (DensePoly (K Γ n)) :=
  qs.headD 0 :: (List.replicate E 0 ++ qs.tail)

/-- A problem at a step reduced to the level below. -/
structure LogDown (Γ : Consts) (n : ℕ) where
  /-- The elimination of the shape rows. -/
  shape : Elim
  /-- The elimination of the residue rows, at `(1, e, μ)`. -/
  residue : Elim
  /-- The number of residue unknowns `e`. -/
  nres : ℕ
  /-- The polynomial parts, with the leading coefficients of the `ℓₖ` as logarithm arguments. -/
  below : LogProblem Γ n

/-- The reduction of a problem at a step to the level below: the shape rows are eliminated, the
logarithm arguments checked, the residue rows eliminated with their unknowns placed first, and
the polynomial parts taken. -/
def logDown (v : Fin n → K Γ n) (m : Monomial (K Γ n))
    (p : LogProblem Γ (n + 1)) : Option (LogDown Γ n) :=
  match shapeElim m p with
  | none => none
  | some e₁ =>
    let sh := stepShape m (p.b :: p.ws)
    let p₁ := p.subst e₁
    let qs₁ := substQuots e₁ sh.quots
    if !logArgsOk v m p₁ then none else
    match residueRows v m sh.d qs₁ p₁.logs with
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
def LogDown.back (dn : LogDown Γ n) (μ : List ℤ) : Option (List ℤ) :=
  match dn.residue.back μ with
  | none => none
  | some eμ => dn.shape.back (eμ.drop dn.nres)

/-- The multiple `c` of `w` in `y − Σₖ cₖ ℓₖ′/ℓₖ = z′ + c w`, from limited integration below. -/
def logMultiple (B : Level Γ n) (v : Fin n → K Γ n) (w y : K Γ n) (cs : List (K Γ 0))
    (ls : List (K Γ n)) : Option (K Γ 0) :=
  match B.limitedIntegrate (y - logCombo v cs ls) w with
  | some (_, c) => constValue c
  | none => none

/-- The problem below with the part of the generator: at `exp u`, a new unknown with `u′`; at
`log a`, for `arg = some a`, the argument `a` with the multiples of `a′/a` from limited
integration; at `x`, for `arg = none`, nothing. -/
def withGen (B : Level Γ n) (v : Fin n → K Γ n) (m : Monomial (K Γ n)) (arg : Option (K Γ n))
    (q : LogProblem Γ n) : Option (LogProblem Γ n) :=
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
def logRelationsStep (B : Level Γ n) (v : Fin n → K Γ n)
    (m : Monomial (K Γ n)) (arg : Option (K Γ n)) (p : LogProblem Γ (n + 1)) :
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

end LogRecursionPart

end SympyProofs.Calculus.RischExpLog
