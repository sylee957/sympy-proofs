module

public import SympyProofs.Calculus.RischExpLog.Hermite.Program

/-! The logarithmic part at one step, for a simple `h = a / d`, by Rothstein–Trager.

* `r(z) = res_θ(d, a − z D d)`. When the monic `r` has a coefficient that is not a constant, some
  residue of `h` is not a constant.
* Otherwise Euclid's algorithm for `d` and `a − z D d` runs over `F[z]/(Q)`, for the squarefree part
  `Q` of `r`, and `Q` is split where a leading coefficient is a zero divisor. It gives pairs
  `(P, S)`, the `P` splitting `Q`, with `S(α, θ)` a gcd of `d` and `a − α D d` at each root `α` of
  `P`. The logarithmic part is `Σ Σ_{P(α) = 0} α log S(α, θ)`.
* Its derivative `L = Σ Σ_{P(α) = 0} α S(α)′ / S(α)` is computed without the roots, as the
  coefficient of `z^{m−1}` in `z S′ S⁻¹ P′ mod P`, and `h − L` is checked to be a polynomial in
  `θ`.

Polynomials in `θ` with coefficients in `F[z]` are `DensePoly (DensePoly (K R n))`. The steps of
Euclid's algorithm on them work coefficient by coefficient. A log argument `S` is kept as a
polynomial in `z` over `F(θ) = K R (n + 1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {n ng : ℕ}

/-- `a − z b` as a polynomial in `θ` with coefficients in `F[z]`. -/
def subZMul (a b : DensePoly (K R n)) : DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs ((List.range (max a.size b.size)).toArray.map fun j =>
    DensePoly.C (a.coeff j) - DensePoly.monomial 1 (b.coeff j))

/-- A polynomial in `θ` over `F` as one with coefficients in `F[z]` that are constant in `z`. -/
def constZ (d : DensePoly (K R n)) : DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs (d.toArray.map DensePoly.C)

/-- The coefficient of `zˡ` in a polynomial in `θ` over `F[z]`, as an element of `F(θ)`. -/
def coeffZ (S : DensePoly (DensePoly (K R n))) (l : ℕ) : K R (n + 1) :=
  K.evalGen (DensePoly.ofCoeffs (S.toArray.map fun c => c.coeff l))

/-- A polynomial in `θ` over `F[z]` as a polynomial in `z` over `F(θ)`, up to `z^{m−1}`. -/
@[elab_without_expected_type]
def toZPoly (S : DensePoly (DensePoly (K R n))) (m : ℕ) : DensePoly (K R (n + 1)) :=
  DensePoly.ofCoeffs ((List.range m).toArray.map (coeffZ S))

/-- A polynomial in `z` over `F` as one over `F(θ)`. -/
@[elab_without_expected_type]
def liftZ (P : DensePoly (K R n)) : DensePoly (K R (n + 1)) :=
  DensePoly.ofCoeffs (P.toArray.map K.lift)

/-- `Σ_{R(α) = 0} α S(α)′ / S(α)`, for `R` monic over `F` and `S` over `F(θ)`, computed as the
coefficient of `z^{m−1}` in `z S′ S⁻¹ R′ mod R`; the inverse of `S` modulo `R` is checked. -/
def logDeriv (w : Fin ng → K R n) (m : Monomial (K R n)) (P : DensePoly (K R n))
    (S : DensePoly (K R (n + 1))) : Option (K R (n + 1)) :=
  let Pz := liftZ P
  let e := DensePoly.xgcd S Pz
  if e.gcd.size != 1 then none else
  let Sinv := DensePoly.scale (e.gcd.coeff 0)⁻¹ e.left
  if (S * Sinv) % Pz != 1 then none else
  let DS := DensePoly.ofCoeffs (S.toArray.map (K.der (m.tower w)))
  let T := (DensePoly.monomial 1 1 * DS * Sinv * Pz.derivative) % Pz
  some (T.coeff (P.size - 2))

/-- `p` with its coefficients reduced modulo `P`. -/
def reduceMod (P : DensePoly (K R n)) (p : DensePoly (DensePoly (K R n))) :
    DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs (p.toArray.map (· % P))

/-- `p` with its coefficients multiplied by `c` modulo `P`. -/
def scaleMod (P c : DensePoly (K R n)) (p : DensePoly (DensePoly (K R n))) :
    DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs (p.toArray.map fun x => (c * x) % P)

/-- `p − c θʲ q` modulo `P`. -/
def subShiftMod (P c : DensePoly (K R n)) (j : ℕ) (p q : DensePoly (DensePoly (K R n))) :
    DensePoly (DensePoly (K R n)) :=
  DensePoly.ofCoeffs ((List.range (max p.size (q.size + j))).toArray.map fun i =>
    (p.coeff i - if j ≤ i then c * q.coeff (i - j) else 0) % P)

/-- The remainder of `p` by a `q` whose leading coefficient is `1`, over `F[z]/(P)`. -/
def remMod (P : DensePoly (K R n)) (q : DensePoly (DensePoly (K R n))) :
    ℕ → DensePoly (DensePoly (K R n)) → DensePoly (DensePoly (K R n))
  | 0, p => p
  | fuel + 1, p =>
    if p.size < q.size then p else
    remMod P q fuel (subShiftMod P p.leadingCoeff (p.size - q.size) p q)

/-- Euclid's algorithm for `p` and `q` over `F[z]/(P)`. Where the leading coefficient `c` of `q` is
a zero divisor, `P` is split into `gcd(c, P)` and its cofactor. The result is a list of pairs
`(P', G)`, the `P'` splitting `P` and `G` the last nonzero remainder modulo `P'`. -/
def gcdMod : ℕ → DensePoly (K R n) → DensePoly (DensePoly (K R n)) →
    DensePoly (DensePoly (K R n)) → List (DensePoly (K R n) × DensePoly (DensePoly (K R n)))
  | 0, _, _, _ => []
  | fuel + 1, P, p, q =>
    if P.size ≤ 1 then [] else
    let q := reduceMod P q
    if q.size == 0 then [(P, reduceMod P p)] else
    let g := DensePoly.gcd q.leadingCoeff P
    if g.size ≤ 1 then
      let e := DensePoly.xgcd q.leadingCoeff P
      let q' := scaleMod P (DensePoly.scale (e.gcd.coeff 0)⁻¹ e.left % P) q
      gcdMod fuel P q' (remMod P q' p.size (reduceMod P p))
    else
      let g := DensePoly.scale g.leadingCoeff⁻¹ g
      gcdMod fuel g p q ++ gcdMod fuel (P / g) p q

/-- The logarithmic part: the pairs `(P, S)`, the derivative `L` of `Σ α log S(α)`, and the
polynomial `h − L`. -/
structure LogPart (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ) where
  /-- The monic factors `P`, with constant coefficients, and the log arguments `S`. -/
  terms : List (DensePoly (K R n) × DensePoly (K R (n + 1)))
  /-- `L = Σ Σ_{P(α) = 0} α S(α)′ / S(α)`. -/
  deriv : K R (n + 1)
  /-- `h − L`, a polynomial in `θ`. -/
  poly : DensePoly (K R n)

/-- The outcome of the residue criterion. -/
inductive LogOutcome (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (n : ℕ)
  /-- Some residue of `h` is not a constant. -/
  | nonconstant
  /-- The logarithmic part. -/
  | found (p : LogPart R n)
  /-- A check failed. -/
  | failed

/-- The log terms and their derivatives for the pairs `(P, G)` of `gcdMod`: each `P` made monic,
with constant coefficients, and `S = G` as a polynomial in `z` over `F(θ)`. -/
def logTerms (w : Fin ng → K R n) (m : Monomial (K R n)) :
    List (DensePoly (K R n) × DensePoly (DensePoly (K R n))) →
      Option (List (DensePoly (K R n) × DensePoly (K R (n + 1))) × K R (n + 1))
  | [] => some ([], 0)
  | (P, G) :: ps =>
    match logTerms w m ps with
    | none => none
    | some (ts, L) =>
      let P := DensePoly.scale P.leadingCoeff⁻¹ P
      if P.size ≤ 1 then some (ts, L) else
      if P.leadingCoeff != 1 || !(P.toArray.all fun c => K.der w c == 0) then none else
      let Sz := toZPoly G (P.size - 1)
      match logDeriv w m P Sz with
      | none => none
      | some Li => some ((P, Sz) :: ts, L + Li)

/-- The residue criterion and the logarithmic part of `h = a / d`, for `d` squarefree and
normal. -/
def logPart (w : Fin ng → K R n) (m : Monomial (K R n)) (a d : DensePoly (K R n)) :
    LogOutcome R n :=
  if a == 0 then .found ⟨[], 0, 0⟩ else
  let dθ := constZ d
  let gθ := subZMul a (polyD w m d)
  let r := DensePoly.resultant dθ gθ
  if r == 0 then .failed else
  let r := DensePoly.scale r.leadingCoeff⁻¹ r
  if !(r.toArray.all fun c => K.der w c == 0) then .nonconstant else
  let Q := r / DensePoly.gcd r r.derivative
  match logTerms w m (gcdMod (Q.size + gθ.size + 1) Q dθ gθ) with
  | none => .failed
  | some (ts, L) =>
    let s := K.split (K.join a d - L)
    if s.2 == 1 then .found ⟨ts, L, s.1⟩ else .failed

end SympyProofs.Calculus.RischExpLog
