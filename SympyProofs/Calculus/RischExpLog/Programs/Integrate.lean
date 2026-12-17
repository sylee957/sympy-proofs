module

public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Programs.Step
public import SympyProofs.Calculus.RischExpLog.Programs.Tower
public import SympyProofs.Calculus.RischExpLog.Proofs.Step

/-! Integration at one step, with the level below as oracles: Hermite reduction, the logarithmic
part, the answer and its check, and the polynomial part for each kind of generator. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex

/-! Hermite reduction at one step. An element `f` of `F(θ)`, read through `split` as `N / D`, is
written `f = D g + h + r`:

* `h = a / d` is simple: `d` is squarefree and normal, and `deg a < deg d`;
* `r = p + s / θᵏ` is reduced: a polynomial, and for a hyperexponential `θ` a special part.

`canonicalRep` splits `N / D` into its polynomial, special and normal parts. `hermite` reduces
the normal part, with Yun's squarefree factorization. Each exact division and the final
simplicity of `d` are checked; a failed check gives `none`. A Bézout step needs no check: once the
gcd of Hex's extended Euclidean algorithm, with monic remainders, is a constant, the reduced
solution exists. -/

section HermitePart

variable {n ng : ℕ}

/-- `vⁱ`, by repeated multiplication. -/
def polyPow (v : DensePoly (K n)) : ℕ → DensePoly (K n)
  | 0 => 1
  | i + 1 => polyPow v i * v

/-- Whether `p` and `q` are coprime: their gcd is a nonzero constant. -/
def coprime (p q : DensePoly (K n)) : Bool :=
  (gcdMonic p q).size == 1

/-- The squarefree part of `f`. -/
def sqfPart (f : DensePoly (K n)) : DensePoly (K n) :=
  f / gcdMonic f f.derivative

/-- `(b, c)` with `b p + c q = r` and `b` reduced modulo `q`, when `p` and `q` are coprime. -/
def solveBezout (p q r : DensePoly (K n)) : Option (DensePoly (K n) × DensePoly (K n)) :=
  (invMod p q).map fun u =>
    let b := (u * r) % q
    (b, (r - b * p) / q)

/-- The loop of Yun's algorithm: from `b` and `d = c - b′`, the next factor `gcd b d`. -/
def yunLoop : ℕ → DensePoly (K n) → DensePoly (K n) → List (DensePoly (K n))
  | 0, _, _ => []
  | fuel + 1, b, d =>
    if b.size ≤ 1 then [] else
    let g := gcdMonic b d
    let b' := b / g
    g :: yunLoop fuel b' (d / g - b'.derivative)

/-- Yun's squarefree factorization `[d₁, d₂, …]` of `f`: `f` is `∏ dᵢ^i` up to a constant. Its
uses check what they need. -/
def yun (f : DensePoly (K n)) : List (DensePoly (K n)) :=
  let a := gcdMonic f f.derivative
  let b := f / a
  yunLoop f.size b (f.derivative / a - b.derivative)

/-- One Hermite step on `a / (u vʲ⁺¹)`: `b / vʲ` is integrated, leaving `a' / (u vʲ)`. -/
def hermiteStep (w : Fin ng → K n) (m : Monomial (K n)) (u v a : DensePoly (K n))
    (j : ℕ) : Option (DensePoly (K n) × DensePoly (K n)) :=
  match solveBezout (u * polyD w m v) v (DensePoly.scale (-(j : K n))⁻¹ a) with
  | none => none
  | some (b, c) => some (b, -DensePoly.scale (j : K n) c - u * polyD w m b)

/-- The Hermite steps that bring the multiplicity of `v` in `u vʲ⁺¹` down to `1`, adding the
integrated parts to `g`. -/
def hermiteInner (w : Fin ng → K n) (m : Monomial (K n)) (u v : DensePoly (K n)) :
    ℕ → K (n + 1) → DensePoly (K n) → Option (K (n + 1) × DensePoly (K n))
  | 0, g, a => some (g, a)
  | j + 1, g, a =>
    match hermiteStep w m u v a (j + 1) with
    | none => none
    | some (b, a') => hermiteInner w m u v j (g + K.join b (polyPow v (j + 1))) a'

/-- Hermite reduction over the squarefree factors `vs`, the first of multiplicity `i`: each factor
of multiplicity at least `2` is brought down to `1`. -/
def hermiteOuter (w : Fin ng → K n) (m : Monomial (K n)) :
    List (DensePoly (K n)) → ℕ → K (n + 1) → DensePoly (K n) → DensePoly (K n) →
      Option (K (n + 1) × DensePoly (K n) × DensePoly (K n))
  | [], _, g, a, d => some (g, a, d)
  | v :: vs, i, g, a, d =>
    if i ≤ 1 || v.size ≤ 1 then hermiteOuter w m vs (i + 1) g a d else
    let u := d / polyPow v i
    if u * polyPow v i != d then none else
    match hermiteInner w m u v (i - 1) g a with
    | none => none
    | some (g', a') => hermiteOuter w m vs (i + 1) g' a' (u * v)

/-- Hermite reduction of `a / d`, for `d` normal: `(g, a', d')` with `a / d = D g + a' / d'`. -/
def hermite (w : Fin ng → K n) (m : Monomial (K n)) (a d : DensePoly (K n)) :
    Option (K (n + 1) × DensePoly (K n) × DensePoly (K n)) :=
  hermiteOuter w m (yun d) 1 0 a d

/-- The order of `θ` in `d`: the number of its lowest coefficients that vanish. -/
def ordTheta (d : DensePoly (K n)) : ℕ :=
  ((List.range d.size).find? fun i => d.coeff i != 0).getD 0

/-- `d / θᵏ`, by dropping the lowest `k` coefficients. -/
def divTheta (k : ℕ) (d : DensePoly (K n)) : DensePoly (K n) :=
  DensePoly.ofCoeffs (d.toArray.extract k d.size)

/-- The order `k` of the special part `θᵏ` of `D`: `0` for a primitive `θ`. -/
def specialOrder (m : Monomial (K n)) (D : DensePoly (K n)) : ℕ :=
  match m with
  | .prim _ => 0
  | .hexp _ => ordTheta D

/-- The canonical representation `N / D = p + s / θᵏ + c / e`: `p` the polynomial part, `θᵏ`
the special part of `D`, which is `1` for a primitive `θ`, and `e` its normal part. -/
structure Canonical (n : ℕ) where
  /-- The polynomial part. -/
  poly : DensePoly (K n)
  /-- The numerator of the special part. -/
  special : DensePoly (K n)
  /-- The order of `θ` in the denominator. -/
  k : ℕ
  /-- The numerator of the normal part. -/
  num : DensePoly (K n)
  /-- The normal part of the denominator. -/
  den : DensePoly (K n)

/-- The canonical representation of `N / D`, checked. -/
def canonicalRep (m : Monomial (K n)) (N D : DensePoly (K n)) : Option (Canonical n) :=
  let k := specialOrder m D
  let e := divTheta k D
  let qr := DensePoly.divMod N D
  if D == 0 || e * DensePoly.monomial k 1 != D || qr.1 * D + qr.2 != N then none else
  if k == 0 then some ⟨qr.1, 0, 0, qr.2, e⟩ else
  match solveBezout e (DensePoly.monomial k 1) qr.2 with
  | none => none
  | some (b, c) => some ⟨qr.1, b, k, c, e⟩

/-- The result of Hermite reduction: `f = D g + num / den + poly + special / θᵏ`. -/
structure HermiteResult (n : ℕ) where
  /-- The rational part of the integral. -/
  g : K (n + 1)
  /-- The numerator of the simple part. -/
  num : DensePoly (K n)
  /-- The denominator of the simple part: squarefree and normal. -/
  den : DensePoly (K n)
  /-- The polynomial part of the reduced part. -/
  poly : DensePoly (K n)
  /-- The numerator of the special part of the reduced part. -/
  special : DensePoly (K n)
  /-- The order of `θ` in the denominator of the special part. -/
  k : ℕ

/-- Whether `d` is squarefree and normal for `polyD w m`. -/
def isSimple (w : Fin ng → K n) (m : Monomial (K n)) (d : DensePoly (K n)) : Bool :=
  coprime d d.derivative && coprime d (polyD w m d)

/-- Hermite reduction of `f ∈ F(θ)`: `f = D g + num / den + poly + special / θᵏ`, with
`num / den` simple. -/
def hermiteReduce (w : Fin ng → K n) (m : Monomial (K n)) (f : K (n + 1)) :
    Option (HermiteResult n) :=
  let s := K.split f
  match canonicalRep m s.1 s.2 with
  | none => none
  | some c =>
    match hermite w m c.num c.den with
    | none => none
    | some (g, a, d) =>
      let qr := DensePoly.divMod a d
      if d != 0 && qr.1 * d + qr.2 == a && isSimple w m d then
        some ⟨g, qr.2, d, c.poly + qr.1, c.special, c.k⟩
      else none

end HermitePart

/-! Elementary integrals and the derivative of their log terms. An answer over `K n` is
`v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)`, with each `Rⱼ` a monic polynomial in `z` with constant
coefficients and `Sⱼ` a polynomial in `z`. Its derivative is computed without the roots: for a
monic `R` of degree `m`, `Σ_{R(α) = 0} c(α)` is the coefficient of `z^{m−1}` in `c R′ mod R`. So
every answer can be checked by differentiating. -/

section ElementaryPart

variable {n : ℕ}

/-- `Σ_{P(α) = 0} α S(α)′ / S(α)` for a derivation `D`, `P` monic with constant coefficients and
`S` a polynomial in `z`: the coefficient of `z^{m−1}` in `z S′ S⁻¹ P′ mod P`, when `P` is as it
should be and `S` has an inverse modulo `P`. -/
def logDerivAt (D : K n → K n) (P S : DensePoly (K n)) : Option (K n) :=
  if P.size ≤ 1 || P.leadingCoeff != 1 || !(P.toArray.all fun c => D c == 0) then none else
  (invMod S P).map fun Sinv =>
    let DS := DensePoly.ofCoeffs (S.toArray.map D)
    ((DensePoly.monomial 1 1 * DS * Sinv * P.derivative) % P).coeff (P.size - 2)

/-- The sum of the derivatives of a list of log terms. -/
def logsDeriv (D : K n → K n) : List (DensePoly (K n) × DensePoly (K n)) → Option (K n)
  | [] => some 0
  | (P, S) :: ts =>
    match logDerivAt D P S, logsDeriv D ts with
    | some x, some y => some (x + y)
    | _, _ => none

/-- An elementary integral `rational + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` over `K n`. -/
structure Elementary (n : ℕ) where
  /-- The rational part `v`. -/
  rational : K n
  /-- The pairs `(Rⱼ, Sⱼ)` of polynomials in `z`. -/
  logs : List (DensePoly (K n) × DensePoly (K n))

/-- The answer to an integration problem. -/
inductive Result (n : ℕ)
  /-- An elementary integral, checked by differentiating. -/
  | elementary (e : Elementary n)
  /-- No elementary integral. -/
  | nonelementary

/-- The derivative of an elementary integral for the derivation `D`. -/
def Elementary.deriv (D : K n → K n) (e : Elementary n) : Option (K n) :=
  (logsDeriv D e.logs).map (D e.rational + ·)

/-- A polynomial in `z` over `F` as one over `F(θ)`. -/
@[elab_without_expected_type]
def liftZ (P : DensePoly (K n)) : DensePoly (K (n + 1)) :=
  DensePoly.ofCoeffs (P.toArray.map K.lift)

/-- An elementary integral over `K n` as one over `K (n + 1)`. -/
def Elementary.lift (e : Elementary n) : Elementary (n + 1) :=
  ⟨K.lift e.rational, e.logs.map fun (R, S) => (liftZ R, liftZ S)⟩

end ElementaryPart

/-! The logarithmic part at one step, for a simple `h = a / d`, by Rothstein–Trager.

* The roots of `r(z) = res_θ(d, a − z D d)` are the residues of `h`. When the monic `r` has a
  coefficient that is not a constant, `h` has no elementary integral.
* Otherwise Euclid's algorithm for `d` and `a − z D d` runs over `F[z]/(Q)`, for the squarefree
  part `Q` of `r`, and `Q` is split where a leading coefficient is a zero divisor. It gives pairs
  `(P, S)`, the `P` splitting `Q`, with `S(α, θ)` a gcd of `d` and `a − α D d` at each root `α` of
  `P`. The logarithmic part is `Σ Σ_{P(α) = 0} α log S(α, θ)`, and `h` minus its derivative is
  checked to be a polynomial in `θ`.
* When `r` has constant coefficients, it is the resultant at almost every point of the variables
  above the constants, which is quicker to compute. So the resultant at a point is tried first
  (`resAbove`), and the exact `r` decides when its logarithmic part fails a check.

Polynomials in `θ` with coefficients in `F[z]` are `DensePoly (DensePoly (K n))`. The steps of
Euclid's algorithm on them work coefficient by coefficient. -/

section LogPartPart

variable {n ng : ℕ}

/-- The coefficient of `zˡ` in a polynomial in `θ` over `F[z]`, as an element of `F(θ)`. -/
def coeffZ (S : DensePoly (DensePoly (K n))) (l : ℕ) : K (n + 1) :=
  K.evalGen (DensePoly.ofCoeffs (S.toArray.map fun c => c.coeff l))

/-- A polynomial in `θ` over `F[z]` as a polynomial in `z` over `F(θ)`, up to `z^{m−1}`. -/
@[elab_without_expected_type]
def toZPoly (S : DensePoly (DensePoly (K n))) (m : ℕ) : DensePoly (K (n + 1)) :=
  DensePoly.ofCoeffs ((List.range m).toArray.map (coeffZ S))

/-- `p` with its coefficients reduced modulo `P`. -/
def reduceMod (P : DensePoly (K n)) (p : DensePoly (DensePoly (K n))) :
    DensePoly (DensePoly (K n)) :=
  DensePoly.ofCoeffs (p.toArray.map (· % P))

/-- `p` with its coefficients multiplied by `c` modulo `P`. -/
def scaleMod (P c : DensePoly (K n)) (p : DensePoly (DensePoly (K n))) :
    DensePoly (DensePoly (K n)) :=
  DensePoly.ofCoeffs (p.toArray.map fun x => (c * x) % P)

/-- `p − c θʲ q` modulo `P`. -/
def subShiftMod (P c : DensePoly (K n)) (j : ℕ) (p q : DensePoly (DensePoly (K n))) :
    DensePoly (DensePoly (K n)) :=
  DensePoly.ofCoeffs ((List.range (max p.size (q.size + j))).toArray.map fun i =>
    (p.coeff i - if j ≤ i then c * q.coeff (i - j) else 0) % P)

/-- The remainder of `p` by a `q` whose leading coefficient is `1`, over `F[z]/(P)`. -/
def remMod (P : DensePoly (K n)) (q : DensePoly (DensePoly (K n))) :
    ℕ → DensePoly (DensePoly (K n)) → DensePoly (DensePoly (K n))
  | 0, p => p
  | fuel + 1, p =>
    if p.size < q.size then p else
    remMod P q fuel (subShiftMod P p.leadingCoeff (p.size - q.size) p q)

/-- Euclid's algorithm for `p` and `q` over `F[z]/(P)`. Where the leading coefficient `c` of `q` is
a zero divisor, `P` is split into `gcd(c, P)` and its cofactor. The result is a list of pairs
`(P', G)`, the `P'` splitting `P` and `G` the last nonzero remainder modulo `P'`. -/
def gcdMod : ℕ → DensePoly (K n) → DensePoly (DensePoly (K n)) →
    DensePoly (DensePoly (K n)) → List (DensePoly (K n) × DensePoly (DensePoly (K n)))
  | 0, _, _, _ => []
  | fuel + 1, P, p, q =>
    if P.size ≤ 1 then [] else
    let q := reduceMod P q
    if q.size == 0 then [(P, reduceMod P p)] else
    match invMod q.leadingCoeff P with
    | some c =>
      let q' := scaleMod P c q
      gcdMod fuel P q' (remMod P q' p.size (reduceMod P p))
    | none =>
      let g := toMonic (gcdMonic q.leadingCoeff P)
      gcdMod fuel g p q ++ gcdMod fuel (P / g) p q

/-- The logarithmic part of `h`. -/
structure LogPart (n : ℕ) where
  /-- The pairs `(P, S)` over `F(θ)`, each `P` monic with constant coefficients. -/
  terms : List (DensePoly (K (n + 1)) × DensePoly (K (n + 1)))
  /-- `L = Σ Σ_{P(α) = 0} α S(α)′ / S(α)`. -/
  deriv : K (n + 1)
  /-- `h − L`, a polynomial in `θ`. -/
  poly : DensePoly (K n)

/-- The logarithmic part of `h = a / d` from a monic `r`, when `r` has constant coefficients and
`h − L` is a polynomial. -/
def logPartWith (w : Fin ng → K n) (m : Monomial (K n)) (a d r : DensePoly (K n)) :
    Option (LogPart n) :=
  if !(r.toArray.all fun c => K.der w c == 0) then none else
  let g := subZMul a (polyD w m d)
  let Q := sqfPart r
  let ts := (gcdMod (Q.size + g.size + 1) Q (constZ d) g).map fun (P, G) =>
    (liftZ (toMonic P), toZPoly G (P.size - 1))
  match logsDeriv (K.der (m.tower w)) ts with
  | none => none
  | some L =>
    let s := K.split (K.join a d - L)
    if s.2 == 1 then some ⟨ts, L, s.1⟩ else none

/-- `x` at `t` in the newest variable: `N(t) / D(t)` for `(N, D) = split x`, when `D(t) ≠ 0`. -/
def K.valueNewest (t : ℕ) (x : K (n + 1)) : Option (K n) :=
  let p := K.split x
  let d := p.2.evalImpl (t : K n)
  if d == 0 then none else some (p.1.evalImpl (t : K n) / d)

/-- `x` with each variable above the constants `K nc` at a fixed natural number, the newest
first. -/
def valueAbove {nc : ℕ} : (k : ℕ) → K k → Option (K nc)
  | 0, x => some (K.recast x)
  | k + 1, x =>
    if k + 1 = nc then some (K.recast x) else
    match K.valueNewest (11 + 7 * k * k) x with
    | some y => valueAbove k y
    | none => none

/-- `P` with each coefficient under `f`, when each has a value. -/
def mapCoeffs? {α β : Type} [Zero α] [DecidableEq α] [Zero β] [DecidableEq β]
    (f : α → Option β) (P : DensePoly α) : Option (DensePoly β) :=
  let os := P.toArray.map f
  if os.all Option.isSome then some (DensePoly.ofCoeffs (os.map (·.getD 0))) else none

/-- The monic `res_θ(d, a − z b)` with the variables above the constants, if there are any, at a
point. -/
def resAbove {nc : ℕ} (d a b : DensePoly (K n)) : Option (DensePoly (K n)) :=
  if n ≤ nc then none else
  let value := mapCoeffs? (valueAbove (nc := nc) n)
  match value d, value a, value b with
  | some d', some a', some b' =>
    some (DensePoly.ofCoeffs ((monicRes d' a' b').toArray.map (K.ofBase n)))
  | _, _, _ => none

/-- The logarithmic part of `h = a / d`, for `d` squarefree and normal, when every residue is a
constant. -/
def logPart {nc : ℕ} (w : Fin ng → K n) (m : Monomial (K n)) (a d : DensePoly (K n)) :
    Option (LogPart n) :=
  if a == 0 then some ⟨[], 0, 0⟩ else
  match (resAbove (nc := nc) d a (polyD w m d)).bind (logPartWith w m a d) with
  | some p => some p
  | none => logPartWith w m a d (monicRes d a (polyD w m d))

end LogPartPart

/-! A level of the tower, as the next step uses it: integration, the parametric Risch equation and
the structure theorem over `K n`. Limited integration and the Risch equation are the parametric one
with `c₁ = 1`. At the constants `D = 0`, and each problem is linear algebra. -/

section LevelPart

variable {nc n : ℕ}

/-- The solvers at one height. -/
structure Level (nc n : ℕ) where
  /-- Integration. -/
  integrate : K n → Result n
  /-- The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ`: a basis and constraints over `C`. -/
  solve : K n → List (K n) → Solution nc n
  /-- The structure theorem: the integers `λ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic
  derivative, when they are unique. -/
  logRelations : LogProblem nc n → Option (List ℤ)

/-- Limited integration: `(b, c)` with `a = D b + c w` and `c` a constant. -/
def Level.limitedIntegrate (B : Level nc n) : K n → K n → Option (K n × K n) :=
  limitedIntegrateOf B.solve

/-- The Risch equation: `y` with `D y + f y = g`. -/
def Level.risch (B : Level nc n) : K n → K n → Option (K n) :=
  rischOf B.solve

/-- The level of the constants, where `D = 0`: only `0` has an elementary integral, and only `0`
is a logarithmic derivative. -/
def Level.base : Level nc nc where
  integrate f := if f == 0 then .elementary ⟨0, []⟩ else .nonelementary
  solve := solveBase
  logRelations := logRelationsBase

end LevelPart

/-! Integration at one step. Hermite reduction and the logarithmic part leave a polynomial `p` in
`θ`, and for `θ = exp u` also a part `s / θᵏ`. They are integrated by the level below.

**Primitive `θ′ = w₀`**, as for `x` and `log a`.

* From the top coefficient down, `a θᵐ` is integrated as `(c / (m + 1)) θᵐ⁺¹ + b θᵐ`, with
  `a = D b + c w₀` from limited integration.
* The constant left is integrated by limited integration, which covers `x` over the constants,
  or else below, which covers `log a`, where `c w₀ = c a′ / a` is a logarithm.

**Hyperexponential `θ′ = w₀ θ`**, as for `exp u` with `w₀ = u′`. What is left is a Laurent
polynomial `Σᵢ pᵢ θⁱ`.

* For `i ≠ 0`, `pᵢ θⁱ` is integrated as `yᵢ θⁱ`, with `y′ + i w₀ y = pᵢ` from the Risch equation.
* The coefficient `p₀` is integrated below.

The answer is checked by differentiating, so its soundness needs nothing from below. -/

section StepPart

variable {nc n ng : ℕ}

/-- The polynomial part `p` for a primitive `θ` with `θ′ = w₀`, from degree `j` down, adding the
integrated terms to `q`. The constant left is integrated by limited integration or below. -/
def primPoly (B : Level nc n) (v : Fin ng → K n) (w₀ : K n) :
    ℕ → DensePoly (K n) → DensePoly (K n) → Option (DensePoly (K n) × Elementary n)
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
      let q₀ := DensePoly.monomial (j + 2) (c / ((j + 2 : ℕ) : K n)) +
        DensePoly.monomial (j + 1) b
      primPoly B v w₀ j (p - polyD v (.prim w₀) q₀) (q + q₀)

/-- The powers `i ≠ 0` of a Laurent polynomial with their coefficients: `p` for the positive
powers, and `s / θᵏ` for the negative ones. Zero coefficients are left out. -/
def laurentTerms (p s : DensePoly (K n)) (k : ℕ) : List (ℤ × K n) :=
  ((((List.range p.size).filter (· ≠ 0)).map fun i : ℕ => ((i : ℤ), p.coeff i)) ++
    ((List.range k).map fun j : ℕ => ((j : ℤ) - k, s.coeff j))).filter (·.2 != 0)

/-- `Σ yᵢ θⁱ`, with `y′ + i w₀ y = pᵢ` for each term `(i, pᵢ)` from the Risch equation below. -/
def laurentIntegrate (B : Level nc n) (w₀ : K n) :
    List (ℤ × K n) → Option (K (n + 1))
  | [] => some 0
  | (i, a) :: ts =>
    match B.risch ((i : K n) * w₀) a, laurentIntegrate B w₀ ts with
    | some y, some Y => some (K.lift y * (K.gen 0 : K (n + 1)) ^ i + Y)
    | _, _ => none

/-- The integral of `p + s / θᵏ`: a part in `F(θ)`, and an elementary integral below. -/
def integratePoly (B : Level nc n) (v : Fin ng → K n) (m : Monomial (K n))
    (p s : DensePoly (K n)) (k : ℕ) : Option (K (n + 1) × Elementary n) :=
  match m with
  | .prim w₀ => (primPoly B v w₀ (p.size - 1) p 0).map fun (q, e) => (K.evalGen q, e)
  | .hexp w₀ =>
    match laurentIntegrate B w₀ (laurentTerms p s k), B.integrate (p.coeff 0) with
    | some y, .elementary e => some (y, e)
    | _, _ => none

/-- Integration at a step `F(θ)`: Hermite reduction, the logarithmic part and the polynomial part,
and the check of the answer. -/
def integrateStep (B : Level nc n) (v : Fin ng → K n) (m : Monomial (K n)) (f : K (n + 1)) :
    Result (n + 1) :=
  match hermiteReduce v m f with
  | none => .nonelementary
  | some hr =>
    match logPart (nc := nc) v m hr.num hr.den with
    | none => .nonelementary
    | some lp =>
      match integratePoly B v m (hr.poly + lp.poly) hr.special hr.k with
      | none => .nonelementary
      | some (y, e₀) =>
        let e : Elementary (n + 1) :=
          ⟨hr.g + y + K.lift e₀.rational, lp.terms ++ e₀.lift.logs⟩
        if e.deriv (K.der (m.tower v)) == some f then .elementary e else .nonelementary

end StepPart

end SympyProofs.Calculus.RischExpLog
