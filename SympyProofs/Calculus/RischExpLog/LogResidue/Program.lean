module

public import SympyProofs.Calculus.RischExpLog.LogStep.Program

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

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- Each piece `Q` split by `a` into `gcd(Q, a)` and `Q / gcd(Q, a)`, keeping the pieces that are
not constant. -/
def refineBy (a : DensePoly (K R n)) (pieces : List (DensePoly (K R n))) :
    List (DensePoly (K R n)) :=
  pieces.flatMap fun Q =>
    let g := DensePoly.gcd Q a
    [g, Q / g].filter fun P => 1 < P.size

/-- `p, gcd(p, ∂p), …` while not constant: the roots of the `i`th are the roots of `p` of
multiplicity above `i`. -/
def multChain : ℕ → DensePoly (K R n) → List (DensePoly (K R n))
  | 0, _ => []
  | fuel + 1, p => if p.size ≤ 1 then [] else p :: multChain fuel (DensePoly.gcd p p.derivative)

/-- The chains of the numerators and denominators of the `ℓₖ`. -/
def refiners (logs : List (K R (n + 1))) : List (DensePoly (K R n)) :=
  logs.flatMap fun ℓ => multChain (K.split ℓ).1.size (K.split ℓ).1 ++
    multChain (K.split ℓ).2.size (K.split ℓ).2

/-- The pieces of `d`: factors of `d` on which every `ℓₖ` has a single order. -/
def pieces (d : DensePoly (K R n)) (logs : List (K R (n + 1))) : List (DensePoly (K R n)) :=
  (refiners logs).foldr refineBy ([d].filter fun P => 1 < P.size)

/-- The constant of `C` that a polynomial of size at most `1` is, if any. -/
def constOf (p : DensePoly (K R n)) : Option (K R nc) :=
  if p.size ≤ 1 then constValue (p.coeff 0) else none

/-- The monic `res_θ(Q, Q_b − z D d)`, whose roots are the `Q_b(β) / (D d)(β)` at the roots `β` of
`Q`. -/
def monicRes (Q Qb Dd : DensePoly (K R n)) : DensePoly (K R n) :=
  let r := DensePoly.resultant (constZ Q) (subZMul Qb Dd)
  DensePoly.scale r.leadingCoeff⁻¹ r

/-- `z − c` over `C`. -/
def linFactor (c : K R nc) : DensePoly (K R nc) := DensePoly.monomial 1 1 - DensePoly.C c

/-- `Σᵢ sᵢ N^{N−i} (z − s_{N−1})ⁱ = N^N S((z − s_{N−1}) / N)` for `S = Σᵢ sᵢ zⁱ` of degree `N`, by
Horner's rule: its roots are `N σ + s_{N−1}` for the roots `σ` of `S`. -/
def shiftRoots (ss : List (K R nc)) : DensePoly (K R nc) :=
  let N := ss.length - 1
  ((List.range ss.length).zip ss).foldr (fun ic acc =>
    acc * linFactor (ss.getD (N - 1) 0) + DensePoly.C (ic.2 * (N : K R nc) ^ (N - ic.1))) 0

/-- The integer roots of a nonzero `Σᵢ cᵢ zⁱ` over `C`: the natural roots at `z` and at `−z`. -/
def intRoots [RationalRelations (K R nc)] (cs : List (K R nc)) : List ℤ :=
  (natRoots cs).map (fun m : ℕ => (m : ℤ)) ++
    (natRoots ((List.range cs.length).map fun i => (-1) ^ i * cs.getD i 0)).map
      fun m : ℕ => -(m : ℤ)

/-- `ρ_Q`, for a monic `S = Σᵢ sᵢ zⁱ` over `C` of degree `N ≥ 1` whose roots are congruent modulo
`ℤ`: the roots `t` of `T = N^N S((z − s_{N−1}) / N)` are integers congruent modulo `N`, and
`ρ_Q = (t₀ − s_{N−1}) / N` for the first. `T ∣ ∏ (z − t)^N` is checked, over the integer roots `t`
congruent to `t₀`. -/
def rhoRep [RationalRelations (K R nc)] (ss : List (K R nc)) : Option (K R nc) :=
  let N := ss.length - 1
  if N == 0 || ss.getLast? != some 1 then none else
  let T := shiftRoots ss
  match intRoots ((List.range T.size).map T.coeff) with
  | [] => none
  | t₀ :: ts =>
    let rs := (t₀ :: ts).filter fun t => (t - t₀) % (N : ℤ) == 0
    let P := (rs.map fun t => polyPow (linFactor ((t : ℤ) : K R nc)) N).foldr (· * ·) 1
    if P % T != 0 then none else
    some (((t₀ : ℤ) - ss.getD (N - 1) 0) / (N : K R nc))

/-- The residues at the roots of a piece `Q` of `d`, for `x(λ) = (Q_b + Σⱼ λⱼ Qⱼ) / d`: `ρ_Q`, with
every residue of `b` on `Q` equal to `ρ_Q` plus an integer, and the residues `γⱼ(Q)` of the `wⱼ`,
constants of `C`. -/
def pieceResidues [RationalRelations (K R nc)] (v : Fin ng → K R n) (m : Monomial (K R n))
    (d Qb : DensePoly (K R n)) (Qs : List (DensePoly (K R n))) (Q : DensePoly (K R n)) :
    Option (K R nc × List (K R nc)) :=
  let Dd := polyD v m d
  let e := DensePoly.xgcd Dd Q
  if e.gcd.size != 1 then none else
  let inv := DensePoly.scale (e.gcd.coeff 0)⁻¹ e.left
  if (Dd * inv) % Q != 1 then none else
  match Qs.mapM fun Qj => constOf ((Qj * inv) % Q) with
  | none => none
  | some γs =>
    let S := monicRes Q Qb Dd
    match ((List.range S.size).map S.coeff).mapM constValue with
    | none => none
    | some ss => (rhoRep ss).map fun ρ => (ρ, γs)

/-- The rows of integer residues at `(1, e, λ)`: for the `i`th piece, `ρ_Q − e_i + Σⱼ λⱼ γⱼ(Q) = 0`,
with the residues of `quots = Q_b :: Q₁ :: …`. -/
def residueRows [RationalRelations (K R nc)] (v : Fin ng → K R n) (m : Monomial (K R n))
    (d : DensePoly (K R n)) (quots : List (DensePoly (K R n))) (logs : List (K R (n + 1))) :
    Option (List (List (K R nc))) :=
  let Ps := pieces d logs
  match (Ps.mapM (pieceResidues v m d (quots.headD 0) quots.tail)) with
  | none => none
  | some rs => some ((List.range rs.length).zip rs |>.map fun irs =>
      irs.2.1 :: (unitRow rs.length irs.1).map (- ·) ++ irs.2.2)

end SympyProofs.Calculus.RischExpLog
