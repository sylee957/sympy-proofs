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
  {n : ℕ}

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ`: `q = Σₗ dₗ hₗ` for the constants `(c, d)`
that satisfy the rows. -/
structure PolySolution (R : Type) [CommRing R] [DecidableEq R] [IsDomain R] [Div R]
    [NormalizedGCDMonoid R] (n : ℕ) where
  /-- The basis `h₁, …, h_r`. -/
  basis : List (DensePoly (K R n))
  /-- Linear equations over `C` in `(c₁, …, cₘ, d₁, …, d_r)`. -/
  rows : List (List (K R 0))

/-- `q′ + b q` for `q` in `F[θ]`. -/
def polyL (v : Fin n → K R n) (m : Monomial (K R n)) (b q : DensePoly (K R n)) :
    DensePoly (K R n) :=
  polyD v m q + b * q

/-- The largest size in a list of polynomials. -/
def maxSize (ps : List (DensePoly (K R n))) : ℕ := (ps.map (·.size)).foldr max 0

/-- Division from the top for `deg b ≥ 1`: the coefficients `i − 1, …, 0` of `q`, each cancelling
the coefficient `i + deg b` of the remainder `r`. -/
def noCancelLoop (v : Fin n → K R n) (m : Monomial (K R n)) (b : DensePoly (K R n)) :
    ℕ → DensePoly (K R n) → DensePoly (K R n) → DensePoly (K R n) × DensePoly (K R n)
  | 0, q, r => (q, r)
  | i + 1, q, r =>
    let t := DensePoly.monomial i (r.coeff (i + (b.size - 1)) / b.leadingCoeff)
    noCancelLoop v m b i (q + t) (r - polyL v m b t)

/-- No cancellation, `deg b ≥ 1`: `q = Σⱼ cⱼ Qⱼ` with `Σⱼ cⱼ rⱼ = 0`. -/
def noCancelSolution (v : Fin n → K R n) (m : Monomial (K R n)) (b : DensePoly (K R n))
    (Gs : List (DensePoly (K R n))) (N : ℕ) : PolySolution R n :=
  let qr := Gs.map fun G => noCancelLoop v m b (N + 1) 0 G
  let rs := qr.map (·.2)
  ⟨qr.map (·.1), (List.range Gs.length).map (matchRow Gs.length) ++
    (List.range (maxSize rs)).flatMap fun i => constRows n (rs.map (·.coeff i))⟩

/-- The coefficients above `N` of `Σⱼ cⱼ Gⱼ` vanish, as a constant system. -/
def topRows (Gs : List (DensePoly (K R n))) (N : ℕ) : List (List (K R 0)) :=
  ((List.range (maxSize Gs)).filter (N < ·)).flatMap fun i => constRows n (Gs.map (·.coeff i))

/-- One coefficient `i` in the cancellation cases: `qᵢ′ + βᵢ qᵢ = Σⱼ cⱼ Gⱼ,ᵢ + Σₗ dₗ ρᵢ(hₗ)` by
`solve` below, with the parameters `d` and the basis `h` found so far. -/
def cancelStep (solve : K R n → List (K R n) → Solution R n) (beta : ℕ → K R n)
    (rho : ℕ → DensePoly (K R n) → K R n) (Gs : List (DensePoly (K R n))) (i : ℕ)
    (acc : PolySolution R n) : PolySolution R n :=
  let s := solve (beta i) (Gs.map (·.coeff i) ++ acc.basis.map (rho i))
  ⟨acc.basis ++ s.basis.map (DensePoly.monomial i),
    acc.rows ++ s.rows.map (·.take (Gs.length + acc.basis.length + s.basis.length))⟩

/-- The coefficients `i − 1, …, 0` in the cancellation cases. -/
def cancelLoop (solve : K R n → List (K R n) → Solution R n) (beta : ℕ → K R n)
    (rho : ℕ → DensePoly (K R n) → K R n) (Gs : List (DensePoly (K R n))) :
    ℕ → PolySolution R n → PolySolution R n
  | 0, acc => acc
  | i + 1, acc => cancelLoop solve beta rho Gs i (cancelStep solve beta rho Gs i acc)

/-- The polynomial solutions of `q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`, with `solve` below for
the cancellation cases. -/
def polyRde (solve : K R n → List (K R n) → Solution R n) (v : Fin n → K R n)
    (m : Monomial (K R n)) (b : DensePoly (K R n)) (Gs : List (DensePoly (K R n))) (N : ℕ) :
    PolySolution R n :=
  if 2 ≤ b.size then noCancelSolution v m b Gs N else
  match m with
  | .prim w₀ =>
    cancelLoop solve (fun _ => b.coeff 0)
      (fun i h => -(((i + 1 : ℕ) : K R n) * w₀ * h.coeff (i + 1))) Gs (N + 1)
      ⟨[], topRows Gs N⟩
  | .hexp w₀ =>
    cancelLoop solve (fun i => b.coeff 0 + (i : K R n) * w₀) (fun _ _ => 0) Gs (N + 1)
      ⟨[], topRows Gs N⟩

/-- The row `cₗ − dₗ = 0` for the last `m` of the parameters `d`, past `off` others. -/
def shiftMatchRow (m off l : ℕ) : List (K R 0) :=
  unitRow m l ++ List.replicate off 0 ++ (unitRow m l).map (- ·)

/-- `Σⱼ cⱼ uⱼ` added to every solution: the `uⱼ` join the basis, with parameters equal to `c`. -/
def PolySolution.addC (s : PolySolution R n) (m : ℕ) (us : List (DensePoly (K R n))) :
    PolySolution R n :=
  ⟨s.basis ++ us, s.rows.map (·.take (m + s.basis.length)) ++
    (List.range m).map (shiftMatchRow m s.basis.length)⟩

/-- Every solution multiplied by `a`. -/
def PolySolution.mulBasis (s : PolySolution R n) (a : DensePoly (K R n)) : PolySolution R n :=
  ⟨s.basis.map (a * ·), s.rows⟩

/-- `Σⱼ cⱼ pⱼ = 0` in `F[θ]`, as a constant system for every coefficient. -/
def polyRows (ps : List (DensePoly (K R n))) : List (List (K R 0)) :=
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
def spde (solve : K R n → List (K R n) → Solution R n) (v : Fin n → K R n)
    (m : Monomial (K R n)) :
    ℕ → DensePoly (K R n) → DensePoly (K R n) → List (DensePoly (K R n)) → ℕ → PolySolution R n
  | 0, _, _, _, _ => ⟨[], []⟩
  | fuel + 1, a, b, Gs, N =>
    let g := DensePoly.gcd a b
    let a := a / g
    let b := b / g
    let Hs := Gs.map fun G => (G - G % g) / g
    let X : PolySolution R n :=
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
def polyRdeA (solve : K R n → List (K R n) → Solution R n) (v : Fin n → K R n)
    (m : Monomial (K R n)) (a b : DensePoly (K R n)) (Gs : List (DensePoly (K R n))) (N : ℕ) :
    PolySolution R n :=
  spde solve v m (N + 1) a b Gs N

end SympyProofs.Calculus.RischExpLog
