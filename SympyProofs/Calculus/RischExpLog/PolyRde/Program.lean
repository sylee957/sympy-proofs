module

public import SympyProofs.Calculus.RischExpLog.Elementary.Program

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

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ`: `q = Σₗ dₗ hₗ` for the constants `(c, d)`
that satisfy the rows. -/
structure PolySolution (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (DensePoly (K R n))
  /-- Linear equations over `C` in `(c₁, …, cₘ, d₁, …, d_r)`. -/
  rows : List (List (K R nc))

/-- `q′ + b q` for `q` in `F[θ]`. -/
def polyL (v : Fin ng → K R n) (m : Monomial (K R n)) (b q : DensePoly (K R n)) :
    DensePoly (K R n) :=
  polyD v m q + b * q

/-- The largest size in a list of polynomials. -/
def maxSize (ps : List (DensePoly (K R n))) : ℕ := (ps.map (·.size)).foldr max 0

/-- Division from the top for `deg b ≥ 1`: the coefficients `i − 1, …, 0` of `q`, each cancelling
the coefficient `i + deg b` of the remainder `r`. -/
def noCancelLoop (v : Fin ng → K R n) (m : Monomial (K R n)) (b : DensePoly (K R n)) :
    ℕ → DensePoly (K R n) → DensePoly (K R n) → DensePoly (K R n) × DensePoly (K R n)
  | 0, q, r => (q, r)
  | i + 1, q, r =>
    let t := DensePoly.monomial i (r.coeff (i + (b.size - 1)) / b.leadingCoeff)
    noCancelLoop v m b i (q + t) (r - polyL v m b t)

/-- No cancellation, `deg b ≥ 1`: `q = Σⱼ cⱼ Qⱼ` with `Σⱼ cⱼ rⱼ = 0`. -/
def noCancelSolution (v : Fin ng → K R n) (m : Monomial (K R n)) (b : DensePoly (K R n))
    (Gs : List (DensePoly (K R n))) (N : ℕ) : PolySolution R nc n :=
  let qr := Gs.map fun G => noCancelLoop v m b (N + 1) 0 G
  let rs := qr.map (·.2)
  ⟨qr.map (·.1), (List.range Gs.length).map (matchRow Gs.length) ++
    (List.range (maxSize rs)).flatMap fun i => constRows n (rs.map (·.coeff i))⟩

/-- The coefficients above `N` of `Σⱼ cⱼ Gⱼ` vanish, as a constant system. -/
def topRows (Gs : List (DensePoly (K R n))) (N : ℕ) : List (List (K R nc)) :=
  ((List.range (maxSize Gs)).filter (N < ·)).flatMap fun i => constRows n (Gs.map (·.coeff i))

/-- The row `cₗ − dₗ = 0` for the last `m` of the parameters `d`, past `off` others. -/
def shiftMatchRow (m off l : ℕ) : List (K R nc) :=
  unitRow m l ++ List.replicate off 0 ++ (unitRow m l).map (- ·)

/-- `Σⱼ cⱼ uⱼ` added to every solution: the `uⱼ` join the basis, with parameters equal to `c`. -/
def PolySolution.addC (s : PolySolution R nc n) (m : ℕ) (us : List (DensePoly (K R n))) :
    PolySolution R nc n :=
  ⟨s.basis ++ us, s.rows.map (·.take (m + s.basis.length)) ++
    (List.range m).map (shiftMatchRow m s.basis.length)⟩

/-- The solutions `Σₗ dₗ hₗ + Σⱼ cⱼ uⱼ` for the `(c, d)` that satisfy the rows, while the
coefficients `d` are eliminated: `m` parameters `c`, the coefficients `d` of the basis, and rows
over `C` in `(c, d)`. -/
structure PolyElim (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] [PolyGcd R] (nc n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (DensePoly (K R n))
  /-- The offsets `u₁, …, uₘ`. -/
  offsets : List (DensePoly (K R n))
  /-- Linear equations over `C` in `(c, d)`. -/
  rows : List (List (K R nc))

/-- `h − c u`, for a constant `c`; `h` itself for `c = 0`. -/
def subScale (h u : DensePoly (K R n)) (c : K R nc) : DensePoly (K R n) :=
  if c == 0 then h else h - DensePoly.scale (K.ofBase n c) u

/-- A row after coordinate `a` is eliminated by `σ`, with `σₐ = 1`: `τ − τₐ σ` without coordinate
`a`, over the first `L` coordinates; `τ` without it when `τₐ = 0`. -/
def rowStep (L a : ℕ) (σ τ : List (K R nc)) : List (K R nc) :=
  if τ.getD a 0 == 0 then τ.eraseIdx a
  else ((List.range L).map fun t => τ.getD t 0 - τ.getD a 0 * σ.getD t 0).eraseIdx a

/-- A row with a nonzero coefficient at a coordinate `a` of `d`, with `m ≤ a < L`, and `a`. -/
def findPivot (m L : ℕ) (rows : List (List (K R nc))) : Option (List (K R nc) × ℕ) :=
  rows.findSome? fun ρ =>
    ((List.range L).find? fun j => m ≤ j && ρ.getD j 0 != 0).map (ρ, ·)

/-- The coordinate `a` of `d` eliminated by the row `ρ`, with `ρₐ ≠ 0`. For `σ = ρ / ρₐ`, the
solutions have `x_a = −Σ_{j ≠ a} σⱼ xⱼ`: the basis element `h` of `x_a` leaves the basis, every
other `hₗ` becomes `hₗ − σ_{m+l} h`, every offset `uⱼ` becomes `uⱼ − σⱼ h`, and every row `τ`
becomes `τ − τₐ σ` without coordinate `a`. Rows that become `0` are dropped. -/
def PolyElim.step (m : ℕ) (e : PolyElim R nc n) (ρ : List (K R nc)) (a : ℕ) : PolyElim R nc n :=
  let σ := ρ.map (· / ρ.getD a 0)
  let h := e.basis.getD (a - m) 0
  let L := m + e.basis.length
  ⟨((List.range e.basis.length).map fun l =>
      subScale (e.basis.getD l 0) h (σ.getD (m + l) 0)).eraseIdx (a - m),
    (List.range m).map fun j => subScale (e.offsets.getD j 0) h (σ.getD j 0),
    (e.rows.map (rowStep L a σ)).filter fun τ => τ.any (· != 0)⟩

/-- Elimination while a row has a nonzero coefficient at a coordinate of `d`, at most `fuel`
times. -/
def PolyElim.run (m : ℕ) : ℕ → PolyElim R nc n → PolyElim R nc n
  | 0, e => e
  | fuel + 1, e =>
    match findPivot m (m + e.basis.length) e.rows with
    | none => e
    | some (ρ, a) => PolyElim.run m fuel (e.step m ρ a)

/-- The solutions of `s` for `m` parameters, with the coefficients of its basis eliminated by its
rows: the basis that remains, the rows other than `0`, and the offsets joined to the basis with
parameters equal to `c`. The basis then has at most `m` elements more than the solutions have
free directions. -/
def PolySolution.reduce (m : ℕ) (s : PolySolution R nc n) : PolySolution R nc n :=
  let e := PolyElim.run m s.basis.length ⟨s.basis, List.replicate m 0, s.rows⟩
  PolySolution.addC ⟨e.basis, e.rows.filter fun ρ => ρ.any (· != 0)⟩ m e.offsets

/-- One coefficient `i` in the cancellation cases: `qᵢ′ + βᵢ qᵢ = Σⱼ cⱼ Gⱼ,ᵢ + Σₗ dₗ ρᵢ(hₗ)` by
`solve` below, with the parameters `d` and the basis `h` found so far. -/
def cancelStepRaw (solve : K R n → List (K R n) → Solution R nc n) (beta : ℕ → K R n)
    (rho : ℕ → DensePoly (K R n) → K R n) (Gs : List (DensePoly (K R n))) (i : ℕ)
    (acc : PolySolution R nc n) : PolySolution R nc n :=
  let s := solve (beta i) (Gs.map (·.coeff i) ++ acc.basis.map (rho i))
  ⟨acc.basis ++ s.basis.map (DensePoly.monomial i),
    acc.rows ++ s.rows.map (·.take (Gs.length + acc.basis.length + s.basis.length))⟩

/-- One coefficient `i` in the cancellation cases, reduced: the basis found so far is passed
below as parameters, so without the reduction it would double with every coefficient. -/
def cancelStep (solve : K R n → List (K R n) → Solution R nc n) (beta : ℕ → K R n)
    (rho : ℕ → DensePoly (K R n) → K R n) (Gs : List (DensePoly (K R n))) (i : ℕ)
    (acc : PolySolution R nc n) : PolySolution R nc n :=
  (cancelStepRaw solve beta rho Gs i acc).reduce Gs.length

/-- The coefficients `i − 1, …, 0` in the cancellation cases. -/
def cancelLoop (solve : K R n → List (K R n) → Solution R nc n) (beta : ℕ → K R n)
    (rho : ℕ → DensePoly (K R n) → K R n) (Gs : List (DensePoly (K R n))) :
    ℕ → PolySolution R nc n → PolySolution R nc n
  | 0, acc => acc
  | i + 1, acc => cancelLoop solve beta rho Gs i (cancelStep solve beta rho Gs i acc)

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`, with `solve` below for
the cancellation cases. -/
def polyRde (solve : K R n → List (K R n) → Solution R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) (b : DensePoly (K R n)) (Gs : List (DensePoly (K R n))) (N : ℕ) :
    PolySolution R nc n :=
  if 2 ≤ b.size then noCancelSolution v m b Gs N else
  match m with
  | .prim w₀ =>
    cancelLoop solve (fun _ => b.coeff 0)
      (fun i h => -(((i + 1 : ℕ) : K R n) * w₀ * h.coeff (i + 1))) Gs (N + 1)
      ⟨[], topRows Gs N⟩
  | .hexp w₀ =>
    cancelLoop solve (fun i => b.coeff 0 + (i : K R n) * w₀) (fun _ _ => 0) Gs (N + 1)
      ⟨[], topRows Gs N⟩

/-- Every solution multiplied by `a`. -/
def PolySolution.mulBasis (s : PolySolution R nc n) (a : DensePoly (K R n)) : PolySolution R nc n :=
  ⟨s.basis.map (a * ·), s.rows⟩

/-- `Σⱼ cⱼ pⱼ = 0` in `F[θ]`, as a constant system for every coefficient. -/
def polyRows (ps : List (DensePoly (K R n))) : List (List (K R nc)) :=
  (List.range (maxSize ps)).flatMap fun i => constRows n (ps.map (·.coeff i))

/-- Bézout for every `Gⱼ`: `b rⱼ + a sⱼ = Gⱼ` with `rⱼ` reduced modulo `a`. -/
def bezoutAll (b a : DensePoly (K R n)) :
    List (DensePoly (K R n)) → Option (List (DensePoly (K R n) × DensePoly (K R n)))
  | [] => some []
  | G :: Gs =>
    match solveBezout b a G, bezoutAll b a Gs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Rothstein's SPDE: the polynomial solutions of `a q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`, by
reduction to `a = 1` and `polyRde`. The fuel bounds the number of steps. -/
def spde (solve : K R n → List (K R n) → Solution R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) :
    ℕ → DensePoly (K R n) → DensePoly (K R n) → List (DensePoly (K R n)) → ℕ → PolySolution R nc n
  | 0, _, _, _, _ => ⟨[], []⟩
  | fuel + 1, a, b, Gs, N =>
    let g := DensePoly.gcd a b
    let a := a / g
    let b := b / g
    let Hs := Gs.map fun G => (G - G % g) / g
    let X : PolySolution R nc n :=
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
def polyRdeA (solve : K R n → List (K R n) → Solution R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) (a b : DensePoly (K R n)) (Gs : List (DensePoly (K R n))) (N : ℕ) :
    PolySolution R nc n :=
  spde solve v m (N + 1) a b Gs N

end SympyProofs.Calculus.RischExpLog
