module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Programs.Step

/-! The parametric Risch equation `y′ + f y = Σⱼ cⱼ gⱼ` at one step: denominators, the degree
bound, polynomial solutions, and `solveStep`, which puts them together. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

open Hex

/-! The polynomial equation `q′ + b q = Σⱼ cⱼ Gⱼ` at a step `F(θ)`, for `q` in `F[θ]` with
`deg q ≤ N` and constants `cⱼ`.

* **No cancellation**, `deg b ≥ 1`: `deg (q′ + b q) = deg q + deg b`, so the coefficients of `q`
  follow from the top by division. Each `Gⱼ` gives `Qⱼ` and a remainder `rⱼ`, and the solutions
  are `q = Σⱼ cⱼ Qⱼ` with `Σⱼ cⱼ rⱼ = 0`, a constant system.
* **Cancellation**, `b ∈ F`: from the top, each coefficient `qᵢ` solves an equation over `F`, by
  `solve` below. For a primitive `θ` it is `qᵢ′ + b qᵢ = Gᵢ − (i + 1) θ′ qᵢ₊₁`, and for `θ′ = w θ`
  it is `qᵢ′ + (b + i w) qᵢ = Gᵢ`. Every parameter found so far is passed to `solve` with its
  coefficient in the right side, so the rows of every call are over the parameters in order.
* **Rothstein's SPDE** reduces `a q′ + b q = Σⱼ cⱼ Gⱼ` to `a = 1`. First `g = gcd(a, b)` must
  divide the right side, a constant system, and is divided out. For `deg a ≥ 1`, with
  `b rⱼ + a sⱼ = Gⱼ` and `deg rⱼ < deg a`, every solution is `q = a h + Σⱼ cⱼ rⱼ` with
  `a h′ + (b + a′) h = Σⱼ cⱼ (sⱼ − rⱼ′)` and `deg h ≤ N − deg a`. -/

section PolyRdePart

variable {n : ℕ}

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ`: `q = Σₗ dₗ hₗ` for the constants `(c, d)`
that satisfy the rows. -/
structure PolySolution (Γ : Consts) (n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (DensePoly (K Γ n))
  /-- Linear equations over `C` in `(c₁, …, cₘ, d₁, …, d_r)`. -/
  rows : List (List (K Γ 0))

/-- `q′ + b q` for `q` in `F[θ]`. -/
def polyL (v : Fin n → K Γ n) (m : Monomial (K Γ n)) (b q : DensePoly (K Γ n)) :
    DensePoly (K Γ n) :=
  polyD v m q + b * q

/-- The largest size in a list of polynomials. -/
def maxSize (ps : List (DensePoly (K Γ n))) : ℕ := (ps.map (·.size)).foldr max 0

/-- `Σⱼ cⱼ pⱼ = 0` in `F[θ]`, as a constant system for every coefficient. -/
def polyRows (ps : List (DensePoly (K Γ n))) : List (List (K Γ 0)) :=
  (List.range (maxSize ps)).flatMap fun i => constRows n (ps.map (·.coeff i))

/-- Division from the top for `deg b ≥ 1`: the coefficients `i − 1, …, 0` of `q`, each cancelling
the coefficient `i + deg b` of the remainder `r`. -/
def noCancelLoop (v : Fin n → K Γ n) (m : Monomial (K Γ n)) (b : DensePoly (K Γ n)) :
    ℕ → DensePoly (K Γ n) → DensePoly (K Γ n) → DensePoly (K Γ n) × DensePoly (K Γ n)
  | 0, q, r => (q, r)
  | i + 1, q, r =>
    let t := DensePoly.monomial i (r.coeff (i + (b.size - 1)) / b.leadingCoeff)
    noCancelLoop v m b i (q + t) (r - polyL v m b t)

/-- No cancellation, `deg b ≥ 1`: `q = Σⱼ cⱼ Qⱼ` with `Σⱼ cⱼ rⱼ = 0`. -/
def noCancelSolution (v : Fin n → K Γ n) (m : Monomial (K Γ n)) (b : DensePoly (K Γ n))
    (Gs : List (DensePoly (K Γ n))) (N : ℕ) : PolySolution Γ n :=
  let qr := Gs.map fun G => noCancelLoop v m b (N + 1) 0 G
  ⟨qr.map (·.1), (List.range Gs.length).map (matchRow Gs.length) ++ polyRows (qr.map (·.2))⟩

/-- The coefficients above `N` of `Σⱼ cⱼ Gⱼ` vanish, as a constant system. -/
def topRows (Gs : List (DensePoly (K Γ n))) (N : ℕ) : List (List (K Γ 0)) :=
  ((List.range (maxSize Gs)).filter (N < ·)).flatMap fun i => constRows n (Gs.map (·.coeff i))

/-- The row `cₗ − dₗ = 0` for the last `m` of the parameters `d`, past `off` others. -/
def shiftMatchRow (m off l : ℕ) : List (K Γ 0) :=
  unitRow m l ++ List.replicate off 0 ++ (unitRow m l).map (- ·)

/-- `Σⱼ cⱼ uⱼ` added to every solution: the `uⱼ` join the basis, with parameters equal to `c`. -/
def PolySolution.addC (s : PolySolution Γ n) (m : ℕ) (us : List (DensePoly (K Γ n))) :
    PolySolution Γ n :=
  ⟨s.basis ++ us, s.rows.map (·.take (m + s.basis.length)) ++
    (List.range m).map (shiftMatchRow m s.basis.length)⟩

/-- The solutions `Σₗ dₗ hₗ + Σⱼ cⱼ uⱼ` for the `(c, d)` that satisfy the rows, while the
coefficients `d` are eliminated: `m` parameters `c`, the coefficients `d` of the basis, and rows
over `C` in `(c, d)`. -/
structure PolyElim (Γ : Consts) (n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (DensePoly (K Γ n))
  /-- The offsets `u₁, …, uₘ`. -/
  offsets : List (DensePoly (K Γ n))
  /-- Linear equations over `C` in `(c, d)`. -/
  rows : List (List (K Γ 0))

/-- `h − c u`, for a constant `c`; `h` itself for `c = 0`. -/
def subScale (h u : DensePoly (K Γ n)) (c : K Γ 0) : DensePoly (K Γ n) :=
  if c == 0 then h else h - DensePoly.scale (K.ofBase n c) u

/-- A row after coordinate `a` is eliminated by `σ`, with `σₐ = 1`: `τ − τₐ σ` without coordinate
`a`, over the first `L` coordinates; `τ` without it when `τₐ = 0`. -/
def rowStep (L a : ℕ) (σ τ : List (K Γ 0)) : List (K Γ 0) :=
  if τ.getD a 0 == 0 then τ.eraseIdx a
  else ((List.range L).map fun t => τ.getD t 0 - τ.getD a 0 * σ.getD t 0).eraseIdx a

/-- A row with a nonzero coefficient at a coordinate `a` of `d`, with `m ≤ a < L`, and `a`. -/
def findPivot (m L : ℕ) (rows : List (List (K Γ 0))) : Option (List (K Γ 0) × ℕ) :=
  rows.findSome? fun ρ =>
    ((List.range L).find? fun j => m ≤ j && ρ.getD j 0 != 0).map (ρ, ·)

/-- The coordinate `a` of `d` eliminated by the row `ρ`, with `ρₐ ≠ 0`. For `σ = ρ / ρₐ`, the
solutions have `x_a = −Σ_{j ≠ a} σⱼ xⱼ`: the basis element `h` of `x_a` leaves the basis, every
other `hₗ` becomes `hₗ − σ_{m+l} h`, every offset `uⱼ` becomes `uⱼ − σⱼ h`, and every row `τ`
becomes `τ − τₐ σ` without coordinate `a`. Rows that become `0` are dropped. -/
def PolyElim.step (m : ℕ) (e : PolyElim Γ n) (ρ : List (K Γ 0)) (a : ℕ) : PolyElim Γ n :=
  let σ := ρ.map (· / ρ.getD a 0)
  let h := e.basis.getD (a - m) 0
  let L := m + e.basis.length
  ⟨((List.range e.basis.length).map fun l =>
      subScale (e.basis.getD l 0) h (σ.getD (m + l) 0)).eraseIdx (a - m),
    (List.range m).map fun j => subScale (e.offsets.getD j 0) h (σ.getD j 0),
    (e.rows.map (rowStep L a σ)).filter fun τ => τ.any (· != 0)⟩

/-- Elimination while a row has a nonzero coefficient at a coordinate of `d`, at most `fuel`
times. -/
def PolyElim.run (m : ℕ) : ℕ → PolyElim Γ n → PolyElim Γ n
  | 0, e => e
  | fuel + 1, e =>
    match findPivot m (m + e.basis.length) e.rows with
    | none => e
    | some (ρ, a) => PolyElim.run m fuel (e.step m ρ a)

/-- The solutions of `s` for `m` parameters, with the coefficients of its basis eliminated by its
rows: the basis that remains, the rows other than `0`, and the offsets joined to the basis with
parameters equal to `c`. The basis then has at most `m` elements more than the solutions have
free directions. -/
def PolySolution.reduce (m : ℕ) (s : PolySolution Γ n) : PolySolution Γ n :=
  let e := PolyElim.run m s.basis.length ⟨s.basis, List.replicate m 0, s.rows⟩
  PolySolution.addC ⟨e.basis, e.rows.filter fun ρ => ρ.any (· != 0)⟩ m e.offsets

/-- One coefficient `i` in the cancellation cases: `qᵢ′ + βᵢ qᵢ = Σⱼ cⱼ Gⱼ,ᵢ + Σₗ dₗ ρᵢ(hₗ)` by
`solve` below, with the parameters `d` and the basis `h` found so far. -/
def cancelStepRaw (solve : K Γ n → List (K Γ n) → Solution Γ n) (beta : ℕ → K Γ n)
    (rho : ℕ → DensePoly (K Γ n) → K Γ n) (Gs : List (DensePoly (K Γ n))) (i : ℕ)
    (acc : PolySolution Γ n) : PolySolution Γ n :=
  let s := solve (beta i) (Gs.map (·.coeff i) ++ acc.basis.map (rho i))
  ⟨acc.basis ++ s.basis.map (DensePoly.monomial i),
    acc.rows ++ s.rows.map (·.take (Gs.length + acc.basis.length + s.basis.length))⟩

/-- One coefficient `i` in the cancellation cases, reduced: the basis found so far is passed
below as parameters, so without the reduction it would double with every coefficient. -/
def cancelStep (solve : K Γ n → List (K Γ n) → Solution Γ n) (beta : ℕ → K Γ n)
    (rho : ℕ → DensePoly (K Γ n) → K Γ n) (Gs : List (DensePoly (K Γ n))) (i : ℕ)
    (acc : PolySolution Γ n) : PolySolution Γ n :=
  (cancelStepRaw solve beta rho Gs i acc).reduce Gs.length

/-- The coefficients `i − 1, …, 0` in the cancellation cases. -/
def cancelLoop (solve : K Γ n → List (K Γ n) → Solution Γ n) (beta : ℕ → K Γ n)
    (rho : ℕ → DensePoly (K Γ n) → K Γ n) (Gs : List (DensePoly (K Γ n))) :
    ℕ → PolySolution Γ n → PolySolution Γ n
  | 0, acc => acc
  | i + 1, acc => cancelLoop solve beta rho Gs i (cancelStep solve beta rho Gs i acc)

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`, with `solve` below for
the cancellation cases. -/
def polyRde (solve : K Γ n → List (K Γ n) → Solution Γ n) (v : Fin n → K Γ n)
    (m : Monomial (K Γ n)) (b : DensePoly (K Γ n)) (Gs : List (DensePoly (K Γ n))) (N : ℕ) :
    PolySolution Γ n :=
  if 2 ≤ b.size then noCancelSolution v m b Gs N else
  match m with
  | .prim w₀ =>
    cancelLoop solve (fun _ => b.coeff 0)
      (fun i h => -(((i + 1 : ℕ) : K Γ n) * w₀ * h.coeff (i + 1))) Gs (N + 1)
      ⟨[], topRows Gs N⟩
  | .hexp w₀ =>
    cancelLoop solve (fun i => b.coeff 0 + (i : K Γ n) * w₀) (fun _ _ => 0) Gs (N + 1)
      ⟨[], topRows Gs N⟩

/-- Every solution multiplied by `a`. -/
def PolySolution.mulBasis (s : PolySolution Γ n) (a : DensePoly (K Γ n)) : PolySolution Γ n :=
  ⟨s.basis.map (a * ·), s.rows⟩

/-- Bézout for every `Gⱼ`: `b rⱼ + a sⱼ = Gⱼ` with `rⱼ` reduced modulo `a`. -/
def bezoutAll (b a : DensePoly (K Γ n)) :
    List (DensePoly (K Γ n)) → Option (List (DensePoly (K Γ n) × DensePoly (K Γ n)))
  | [] => some []
  | G :: Gs =>
    match solveBezout b a G, bezoutAll b a Gs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Rothstein's SPDE: the polynomial solutions of `a q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`, by
reduction to `a = 1` and `polyRde`. The fuel bounds the number of steps. -/
def spde (solve : K Γ n → List (K Γ n) → Solution Γ n) (v : Fin n → K Γ n)
    (m : Monomial (K Γ n)) :
    ℕ → DensePoly (K Γ n) → DensePoly (K Γ n) → List (DensePoly (K Γ n)) → ℕ → PolySolution Γ n
  | 0, _, _, _, _ => ⟨[], []⟩
  | fuel + 1, a, b, Gs, N =>
    let g := gcdMonic a b
    let a := a / g
    let b := b / g
    let Hs := Gs.map fun G => (G - G % g) / g
    let X : PolySolution Γ n :=
      if a.size ≤ 1 then
        let c := (a.coeff 0)⁻¹
        polyRde solve v m (DensePoly.scale c b) (Hs.map (DensePoly.scale c)) N
      else
        match bezoutAll b a Hs with
        | none => ⟨[], [[1]]⟩
        | some ps =>
          let rs := ps.map (·.1)
          let ss := ps.map fun p => p.2 - polyD v m p.1
          if N < a.size - 1 then
            PolySolution.addC ⟨[], polyRows ss ++ topRows rs N⟩ Hs.length rs
          else
            (PolySolution.mulBasis
              (spde solve v m fuel a (b + polyD v m a) ss (N - (a.size - 1))) a).addC
              Hs.length rs
    ⟨X.basis, polyRows (Gs.map (· % g)) ++ X.rows⟩

/-- The polynomial solutions of `a q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`. -/
def polyRdeA (solve : K Γ n → List (K Γ n) → Solution Γ n) (v : Fin n → K Γ n)
    (m : Monomial (K Γ n)) (a b : DensePoly (K Γ n)) (Gs : List (DensePoly (K Γ n))) (N : ℕ) :
    PolySolution Γ n :=
  spde solve v m (N + 1) a b Gs N

end PolyRdePart

/-! Weak normalization and the normal denominator of `y′ + f y = Σⱼ cⱼ gⱼ` at a step `F(θ)`.

* **Weak normalization.** Let `f = a / d`, let `d₁` be the product of the factors of `d` of
  multiplicity one, and let `d = d₁ d₂`, `A = a mod d₁` and `B = d₂ D d₁ mod d₁`. At a factor `P`
  of `d₁`, the residue of `f` is `c` exactly when `P ∣ A − c B`. So the positive integer residues
  are the natural roots of `r(z) = res_θ(d₁, A − z B)`.
  * The weak normalizer is `q = ∏ₙ gcd(A − n B, d₁)ⁿ` over these roots.
  * `f − q′/q` has no positive integer residue at a simple normal pole.
  * A solution `y` becomes `q y`, of `(q y)′ + (f − q′/q) q y = Σⱼ cⱼ q gⱼ`.
* **Normal denominator.** Let `d` and `e` be the normal parts of the denominators of `f` and of the
  `gⱼ`, `p = gcd(d, e)` and `h = gcd(e, ∂e) / gcd(p, ∂p)`, where `∂` is the derivative in `θ`.
  * For a weakly normalized `f`, every solution `y` has `h y` with no normal pole.
  * `z = h y` solves `a z′ + b z = Σⱼ cⱼ Gⱼ` with `a = d h`, `b = d h f − d h′` and
    `Gⱼ = d h² gⱼ`. For the denominator `d θᵏ` of `f = a₁ / (d θᵏ)`,
    `b = (h a₁ − θᵏ d h′) / θᵏ`. -/

section DenominatorPart

variable {n : ℕ}

/-- The product of the factors of multiplicity one of `d`: with `g = gcd(d, ∂d)`, the squarefree
part `d / g` divided by its common factors with `g`. -/
def simplePart (d : DensePoly (K Γ n)) : DensePoly (K Γ n) :=
  let g := gcdMonic d d.derivative
  let s := d / g
  s / gcdMonic s g

/-- `∏ₙ gcd(A − n B, d₁)ⁿ` over the natural numbers `ns`. -/
def normalizerProd (A B d₁ : DensePoly (K Γ n)) (ns : List ℕ) : DensePoly (K Γ n) :=
  ns.foldr (fun (c : ℕ) acc =>
    polyPow (gcdMonic (A - DensePoly.scale (c : K Γ n) B) d₁) c * acc) 1

/-- The weak normalizer `q` of `f`: the product of `gcd(A − c B, d₁)ᶜ` over the positive integer
residues `c` at the simple poles. -/
def weakNormalizer (v : Fin n → K Γ n) (m : Monomial (K Γ n))
    (f : K Γ (n + 1)) : DensePoly (K Γ n) :=
  let s := K.split f
  let d₁ := simplePart s.2
  let A := s.1 % d₁
  let B := (s.2 / d₁ * polyD v m d₁) % d₁
  normalizerProd A B d₁ ((natRootsK (resZ d₁ A B)).filter (0 < ·))

/-- The normal part of `d`: `d` without its factor `θᵏ`, for a hyperexponential `θ`. -/
def normalPart (m : Monomial (K Γ n)) (d : DensePoly (K Γ n)) : DensePoly (K Γ n) :=
  divTheta (specialOrder m d) d

/-- A common denominator of the `gⱼ`: the lcm of their denominators. -/
def commonDen (gs : List (K Γ (n + 1))) : DensePoly (K Γ n) :=
  gs.foldr (fun g e => e * ((K.split g).2 / gcdMonic e (K.split g).2)) 1

/-- The normal denominator `h = gcd(e, ∂e) / gcd(p, ∂p)`, with `d` and `e` the normal parts of the
denominators of `f` and of the `gⱼ`, and `p = gcd(d, e)`. -/
def normalDen (m : Monomial (K Γ n)) (f : K Γ (n + 1)) (gs : List (K Γ (n + 1))) :
    DensePoly (K Γ n) :=
  let d := normalPart m (K.split f).2
  let e := normalPart m (commonDen gs)
  let p := gcdMonic d e
  gcdMonic e e.derivative / gcdMonic p p.derivative

/-- `y′ + f y = Σⱼ cⱼ gⱼ` after weak normalization and the normal denominator. Every solution is
`y = z / (h q)`, where `z` solves `a z′ + b z = Σⱼ cⱼ Gⱼ` and has no normal pole. -/
structure NormalReduction (Γ : Consts) (n : ℕ) where
  /-- The weak normalizer. -/
  q : DensePoly (K Γ n)
  /-- The normal denominator. -/
  h : DensePoly (K Γ n)
  /-- `a = d h`, for the normal part `d` of the denominator `d θᵏ` of `f₁ = f − q′/q`. -/
  a : DensePoly (K Γ n)
  /-- The numerator of `b = d h f₁ − d h′ = bNum / θᵏ`. -/
  bNum : DensePoly (K Γ n)
  /-- The power `k` of `θ` in the denominator of `f₁`. -/
  bExp : ℕ
  /-- `Gⱼ = d h² q gⱼ`. -/
  Gs : List (K Γ (n + 1))

/-- Weak normalization, then the normal denominator. -/
def normalReduce (v : Fin n → K Γ n) (m : Monomial (K Γ n))
    (f : K Γ (n + 1)) (gs : List (K Γ (n + 1))) : NormalReduction Γ n :=
  let q := weakNormalizer v m f
  let Q := K.evalGen q
  let f₁ := f - K.evalGen (polyD v m q) / Q
  let gs₁ := gs.map (Q * ·)
  let h := normalDen m f₁ gs₁
  let s₁ := K.split f₁
  let k := specialOrder m s₁.2
  let d := normalPart m s₁.2
  let H := K.evalGen h
  let E := K.evalGen d
  ⟨q, h, d * h, h * s₁.1 - DensePoly.monomial k 1 * (d * polyD v m h), k,
    gs₁.map (E * H * H * ·)⟩

end DenominatorPart

/-! A bound on the degree of every polynomial solution `q ∈ F[θ]` of `a q′ + b q = Σⱼ cⱼ Gⱼ`, with
`A = deg a`, `B = deg b`, `c = maxⱼ deg Gⱼ` and `α = −lc b / lc a`. It comes from the coefficients
of degree `A + deg q` and `A + deg q − 1`, which vanish above `c`.

* `B > A`: `c − B`.
* Primitive `θ`, `B < A − 1` or `b = 0`: `c + 1 − A`. For `B = A − 1` also the natural number `m`
  with `α = z′ + m θ′`, and for `B = A` the one with `β = z′ + m θ′`, where
  `β = (a_{A−1} lc b / lc a − b_{A−1}) / lc a`; both come from limited integration below.
* `θ = exp u`, `B < A` or `b = 0`: `c − A`. For `B = A` also `−λ` for the integer `λ` that makes
  `α + λ u′` a logarithmic derivative, from `logRelations` below.

A natural number that is a constant of `K Γ n` is read in `C` by `constValue` and `natValue`. -/

section BoundPart

variable {n : ℕ}

/-- The natural number equal to a constant of `K Γ n`, if there is one. -/
def natOfConst (c : K Γ n) : Option ℕ :=
  (constValue c).bind (natValue)

/-- The natural number `m` with `γ = z′ + m w`, from limited integration below, or `0`. -/
def limitedDegree (B : Level Γ n) (γ w : K Γ n) : ℕ :=
  match B.limitedIntegrate γ w with
  | some (_, c) => (natOfConst c).getD 0
  | none => 0

/-- `−λ` for the integer `λ` that makes `α + λ w` a logarithmic derivative, from `logRelations`
below, or `0`. -/
def logDegree (B : Level Γ n) (α w : K Γ n) : ℕ :=
  match B.logRelations ⟨α, [w], [], [[]]⟩ with
  | some [l] => (-l).toNat
  | _ => 0

/-- The coefficient below the top, `0` for a constant. -/
def prevCoeff (p : DensePoly (K Γ n)) : K Γ n :=
  if p.size ≤ 1 then 0 else p.coeff (p.size - 2)

/-- A bound on `deg q` for the polynomial solutions `q` of `a q′ + b q = Σⱼ cⱼ Gⱼ`. -/
def degreeBound (B : Level Γ n) (m : Monomial (K Γ n))
    (a b : DensePoly (K Γ n)) (Gs : List (DensePoly (K Γ n))) : ℕ :=
  let dA := a.size - 1
  let c := maxSize Gs - 1
  if b.size == 0 then
    match m with
    | .prim _ => c + 1 - dA
    | .hexp _ => c - dA
  else
    let dB := b.size - 1
    let α := -(b.leadingCoeff / a.leadingCoeff)
    match m with
    | .prim w =>
      if dA < dB then c - dB
      else if dB + 1 < dA then c + 1 - dA
      else if dB + 1 = dA then max (c + 1 - dA) (limitedDegree B α w)
      else
        max (c + 1 - dA) (limitedDegree B
          ((prevCoeff a * b.leadingCoeff / a.leadingCoeff - prevCoeff b) / a.leadingCoeff) w)
    | .hexp w =>
      if dA < dB then c - dB
      else if dB < dA then c - dA
      else max (c - dA) (logDegree B α w)

end BoundPart

/-! The special denominator and the polynomial right side of `a z′ + b z = Σⱼ cⱼ Gⱼ` at a step
`F(θ)`, after weak normalization and the normal denominator: `a ∈ F[θ]`, `b = bₙ / θᵏ`, and `z`
with no normal pole.

* **Polynomial right side.** The canonical representation splits each `Gⱼ` into a Laurent part
  `Qⱼ / θ^{kⱼ}` and a proper fraction `Fⱼ` with a normal denominator. Since `a z′ + b z` has no
  normal pole, the `Fⱼ` cancel: `Σⱼ cⱼ Fⱼ = 0`, a constant system.
* **Special denominator**, for `θ = exp u`. Let `b = bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`, and
  let `e` be the largest order of a pole of a Laurent part at `θ`. A pole of `z` of order `t` makes
  `t + k_b ≤ e`, unless `k_b = 0`, `bₙ(0) ≠ 0` and `−bₙ(0) / a(0) + t u′` is a logarithmic
  derivative; then `t` comes from `logRelations` below. So `r = θˢ z` is a polynomial, for `s`
  the larger of `e − k_b` and that integer.
* `r` solves `A r′ + B r = Σⱼ cⱼ Hⱼ` with `A = θ^{k_b} a`, `B = bₙ − s u′ θ^{k_b} a` and
  `Hⱼ = θ^{s + k_b} Qⱼ / θ^{kⱼ}`, all polynomials. For a primitive `θ`, `s = 0`. -/

section SpecialPart

variable {n : ℕ}

/-- The Laurent part `Q / θᵏ` of `G`, as `(Q, k)`, and its proper fraction with a normal
denominator, from the canonical representation `G = p + s / θᵏ + c / e`. -/
def laurentPart (m : Monomial (K Γ n)) (G : K Γ (n + 1)) :
    DensePoly (K Γ n) × ℕ × K Γ (n + 1) :=
  match canonicalRep m (K.split G).1 (K.split G).2 with
  | some c => (c.poly * DensePoly.monomial c.k 1 + c.special, c.k, K.join c.num c.den)
  | none => (0, 0, G)

/-- The order of the pole of `Q / θᵏ` at `θ`. -/
def poleOrder (Q : DensePoly (K Γ n)) (k : ℕ) : ℕ :=
  if Q.size == 0 then 0 else k - ordTheta Q

/-- `θ′ / θ` for a hyperexponential `θ`, and `0` for a primitive one. -/
def Monomial.logDer : Monomial (K Γ n) → K Γ n
  | .prim _ => 0
  | .hexp w => w

/-- The equation after the special denominator: every solution is `z = r / θˢ`, with `r` a
polynomial solving `A r′ + B r = Σⱼ cⱼ Hⱼ` and the `cⱼ` satisfying the rows. -/
structure SpecialReduction (Γ : Consts) (n : ℕ) where
  /-- The power of `θ` in the special denominator. -/
  s : ℕ
  /-- `A = θ^{k_b} a`. -/
  A : DensePoly (K Γ n)
  /-- `B = bₙ − s u′ θ^{k_b} a`. -/
  B : DensePoly (K Γ n)
  /-- `Hⱼ = θ^{s + k_b} Qⱼ / θ^{kⱼ}`. -/
  Hs : List (DensePoly (K Γ n))
  /-- `Σⱼ cⱼ Fⱼ = 0` for the proper fractions `Fⱼ` of the `Gⱼ`, as rows over `C`. -/
  rows : List (List (K Γ 0))

/-- `b = bNum / θ^bExp` as `bₙ / θ^{k_b}` with `θ ∤ bₙ` or `k_b = 0`. -/
def reduceLaurent (bNum : DensePoly (K Γ n)) (bExp : ℕ) : DensePoly (K Γ n) × ℕ :=
  let t₀ := if bNum.size == 0 then bExp else min (ordTheta bNum) bExp
  (divTheta t₀ bNum, bExp - t₀)

/-- The largest order of a pole at `θ` among the Laurent parts. -/
def maxPole (parts : List (DensePoly (K Γ n) × ℕ × K Γ (n + 1))) : ℕ :=
  (parts.map fun p => poleOrder p.1 p.2.1).foldr max 0

/-- The power `s` of the special denominator, for `b = bₙ / θ^{k_b}` and the largest pole order
`e` of the right sides: `e − k_b`, and for `θ = exp u` with `k_b = 0` and `bₙ(0) ≠ 0` also the
integer `t` that makes `−bₙ(0) / a(0) + t u′` a logarithmic derivative below. -/
def specialExp (B : Level Γ n) (m : Monomial (K Γ n)) (a bn : DensePoly (K Γ n)) (kb e : ℕ) :
    ℕ :=
  match m with
  | .prim _ => e - kb
  | .hexp w =>
    if kb == 0 && bn.coeff 0 != 0 then
      max (e - kb) (logDegree B (-(bn.coeff 0 / a.coeff 0)) (-w))
    else e - kb

/-- The special denominator and the polynomial right side of `a z′ + b z = Σⱼ cⱼ Gⱼ`, for
`b = bNum / θ^bExp`. -/
def specialReduce (B : Level Γ n) (m : Monomial (K Γ n)) (a bNum : DensePoly (K Γ n))
    (bExp : ℕ) (Gs : List (K Γ (n + 1))) : SpecialReduction Γ n :=
  let bk := reduceLaurent bNum bExp
  let parts := Gs.map (laurentPart m)
  let s := specialExp B m a bk.1 bk.2 (maxPole parts)
  let A := DensePoly.monomial bk.2 1 * a
  ⟨s, A, bk.1 - DensePoly.scale ((s : K Γ n) * m.logDer) A,
    parts.map fun p => divTheta p.2.1 (DensePoly.monomial (s + bk.2) 1 * p.1),
    constRows (n + 1) (parts.map (·.2.2))⟩

end SpecialPart

/-! `solve` at a step `F(θ)`: the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in `F(θ)` with constants
`cⱼ`, by Bronstein's parametric Risch algorithm, with `solve` of the level below for the
coefficient equations.

1. Weak normalization and the normal denominator give `z = h q y`, with `a z′ + b z = Σⱼ cⱼ Gⱼ`
   (`normalReduce`).
2. The special denominator and the polynomial right side give `r = θˢ z`, with
   `A r′ + B r = Σⱼ cⱼ Hⱼ` in polynomials, and rows for the proper fractions (`specialReduce`).
3. The degree bound `N` (`degreeBound`) and Rothstein's SPDE (`polyRdeA`) give the polynomial
   solutions `r = Σₗ dₗ rₗ` of degree at most `N`. Rows make the coefficients of `Σₗ dₗ rₗ` above
   `N` vanish.
4. The basis is `rₗ / (θˢ h q)`, and the rows are those of the three steps, over `(c, d)`. -/

section ParamRdePart

variable {n : ℕ}

/-- `solve` at the step `F(θ)`, with the level below as oracles. -/
def solveStep (B : Level Γ n) (v : Fin n → K Γ n)
    (m : Monomial (K Γ n)) (f : K Γ (n + 1)) (gs : List (K Γ (n + 1))) : Solution Γ (n + 1) :=
  let nr := normalReduce v m f gs
  let sr := specialReduce B m nr.a nr.bNum nr.bExp nr.Gs
  let N := degreeBound B m sr.A sr.B sr.Hs
  let ps := polyRdeA B.solve v m sr.A sr.B sr.Hs N
  let den := DensePoly.monomial sr.s 1 * (nr.h * nr.q)
  ⟨ps.basis.map (K.join · den),
    sr.rows ++ ps.rows ++ (topRows ps.basis N).map (List.replicate gs.length 0 ++ ·)⟩

end ParamRdePart

end SympyProofs.Calculus.RischExpLog
