module

public import SympyProofs.Calculus.RischExpLogDecide.Field.Program

/-! The constants of an integrand as a field `ℚ(γ₁, …, γₘ)(α)` (`ConstField`), by a check of each
constant against the ones before it. The atoms `γᵢ` are expressions: `exp c` and `log c` for
constants `c`, and `π`.

* **Candidates.** `π`, the exponentials and logarithms of constants, and the radicals
  `a ^ (1/n)` of constants, innermost first. Each is checked against the atoms before it, in the
  field so far, and joins it when it passes: a radical as a key, and any other as an atom.
* **Algebraic keys.** `I`, and the radicals `exp(q · log a)` of algebraic numbers `a`, are left
  out of the candidates. The radicals of rationals are written over pairwise coprime bases, and
  then all the keys in one, with the coordinates that Hex finds in the powers of a primitive
  element, an algebraic integer. The field starts with it as `α`. A product of the indices of
  the radicals above `maxDegree` is refused.
* **`z` and `e^z`.** An exponential `exp c` has `z = c` and `e^z` itself; a logarithm `log c` has
  `z` itself and `e^z = c`. `π` has `z = iπ`, which is not in the field without `i`.
* **Exponentials.** `z = Σᵢ qᵢ zᵢ` over the earlier atoms, by rows over `ℚ`. Then
  `exp c = Πᵢ (e^{zᵢ})^{qᵢ}`. A fractional `qᵢ` on an exponential `exp cᵢ` writes it as
  `exp(cᵢ / L)^L`, with `L` the common denominator; a fractional `qᵢ` on a logarithm is a radical.
* **Logarithms of rationals.** The atoms `log b` for naturals `b ≥ 2` have pairwise coprime
  bases. `log q` of a rational `q` is `Σ k_b log b` over the bases, with the rests of the
  numerator and the denominator, which are coprime to the bases, and `log(−1) = iπ` for `q < 0`.
  A rest that shares a factor `g` with a base `b` splits the atom: `log b = log g + log(b / g)`.
  `log n` for a natural `n ≥ 2` coprime to the bases, and `log(−1)`, are atoms.
* **Other logarithms.** `c^M = r Πᵢ (e^{zᵢ})^{kᵢ}` with a rational `r`, by rows over `ℚ` of the
  logarithmic derivatives in the atoms, gives `log c = (log r + Σᵢ kᵢ zᵢ + 2πik) / M`, with the
  integer `k` read from an enclosure. When the first power gives an algebraic number `u` for `r`,
  the least `N` with `u^N` rational is taken in, as `(1 + I)⁸ = 16`; when there is none, the
  logarithm of an algebraic number is refused.
* **Radicals.** The radicals of one constant `a` are written in one, `a ^ (1/L)` with the common
  denominator `L` of their exponents. When `log a` is related to the atoms, its law rewrites the
  radical `exp(log a / n)`. Otherwise the radical is a new key, when it is independent of the
  others.
* **Dependent radicals.** When a radical is not, a law writes `log a` by the logarithms of
  squarefree and pairwise coprime polynomials that the radicands are products of, for each `a` in
  `ℚ(γ₁, …, γₘ)` that is not one of them up to sign: `√(π² + π) = √π √(π + 1)` and `√(π²) = π`.
  When there is none, a multiplicative relation of `a` with the radicands of the other radicals
  gives its law, as for a logarithm. With neither, the radical is refused.
* **`π` beside `i`.** `π` stays an atom beside constants that are real by their form. Beside any
  other it is `−I log(−1)`.
* **The pass.** A failed check gives laws, which rewrite the integrand, after which the case
  starts again. Every relation is checked in the field by multiplying back. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

namespace Expr

/-- The algebraic keys of `e`, after `acc`, outermost and without repeats. -/
def keys (e : Expr) (acc : List Expr) : List Expr :=
  if e.isKey then if acc.contains e then acc else acc ++ [e] else
  match e with
  | .add a b | .mul a b => b.keys (a.keys acc)
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.keys acc
  | _ => acc

/-- The candidates in `e`, after `acc`: `π`, `exp c` and `log c` for constants `c`, and the radical
`a ^ (1/n)` for a power `exp(q · log a)` of a constant `a`, innermost first and without repeats.
The algebraic keys are left out, with all in them. -/
def candidates : Expr → List Expr → List Expr
  | .pi, acc => if acc.contains .pi then acc else acc ++ [.pi]
  | .exp (.mul (.rat q) (.log a)), acc =>
    if a.isAlg then acc else
    let acc := a.candidates acc
    if a.hasX || acc.contains (radicalKey a q.den) then acc else acc ++ [radicalKey a q.den]
  | .exp a, acc =>
    let acc := a.candidates acc
    if a.hasX || acc.contains (.exp a) then acc else acc ++ [.exp a]
  | .log a, acc =>
    let acc := a.candidates acc
    if a.hasX || acc.contains (.log a) then acc else acc ++ [.log a]
  | .add a b, acc | .mul a b, acc => b.candidates (a.candidates acc)
  | .neg a, acc | .inv a, acc | .pow a _, acc => a.candidates acc
  | _, acc => acc

/-- `e` and all the expressions in it. -/
def subs : Expr → List Expr
  | .add a b => .add a b :: (a.subs ++ b.subs)
  | .mul a b => .mul a b :: (a.subs ++ b.subs)
  | .neg a => .neg a :: a.subs
  | .inv a => .inv a :: a.subs
  | .pow a k => .pow a k :: a.subs
  | .exp a => .exp a :: a.subs
  | .log a => .log a :: a.subs
  | e => [e]

/-- The exponent `q` and the base `a` of a radical `exp(q · log a)` of a constant `a` that is not an
algebraic number by its form. -/
def radical : Expr → Option (Expr × ℚ)
  | .exp (.mul (.rat q) (.log a)) => if a.hasX || a.isAlg then none else some (a, q)
  | _ => none

/-! The algebraic constant of the algebraic keys. -/

namespace Keys

/-- The generator of a key: `a ^ (1/n)` for the radical `a ^ (m/n)`, and `I`. -/
def generator : Expr → Expr
  | .exp (.mul (.rat q) (.log a)) => radicalKey a q.den
  | e => e

/-- A bound on the degree of an algebraic number: the product of the indices of its radicals, with
`φ(2n)` for `(−1)^(1/n)`. -/
def degreeBound : Expr → ℕ
  | .I => 2
  | .add a b | .mul a b => degreeBound a * degreeBound b
  | .neg a | .inv a | .pow a _ => degreeBound a
  | .exp (.mul (.rat q) (.log a)) =>
    if a.ratValue = some (-1) then Nat.totient (2 * q.den) else q.den * degreeBound a
  | _ => 1

/-- The primitive element `θ` of `F` as a rational combination of the generators `gs`. -/
def primitive (F : NumField) (gs : List Expr) : Expr :=
  let cs := gs.map fun g => ((F.find g).getD 0).coeffs
  let rows := (List.range F.gen.p.natDegree).map fun i =>
    (F.gen.toQAdjoin.coeffs :: cs).map fun c => c.coeff i
  match solveRows rows (gs.length + 1) [1] with
  | some a => sumE ((gs.zip (a.drop 1)).map fun p => scaleE (-p.2) p.1)
  | none => .rat 0

/-- `Σᵢ cᵢ (a / l)ⁱ`. -/
def polyAt (c : Hex.DensePoly ℚ) (l : ℚ) (a : Expr) : Expr :=
  sumE ((List.range c.size).map fun i => scaleE (c.coeff i / l ^ i) (powE a i))

/-- The laws that write the algebraic keys `ks` in one key `α`. Hex finds a primitive element `θ`
of their field, with their coordinates in the powers of `θ`, and `α = l θ` for the leading
coefficient `l` of the minimal polynomial of `θ`, so that `α` is an algebraic integer, with the
sign that puts `α` in the right half-plane. `α` is a key already, or the key `exp(1 · log(l θ))`. -/
def laws (ks : List Expr) : Option (List (Expr × Expr)) :=
  let gs := (ks.map generator).dedup
  let F := NumField.ofKeys gs.toArray
  let θ := primitive F gs
  if F.gen.isZero || θ.coords F != some F.gen.toQAdjoin then none else
  let l : ℚ := F.gen.p.leadingCoeff
  let l := if (F.gen.approx 64).re.toRat < 0 then -l else l
  if l = 0 then none else
  let α := if l = 1 ∧ θ.isKey then θ else radicalKey (scaleE l θ) 1
  ks.mapM fun k => (k.coords F).map fun c => (k, polyAt c.coeffs l α)

end Keys

end Expr

variable {Γ : Consts}

/-- The rational number equal to a constant, if there is one: when `c = q`, every row `r` of
`[c, 1]` has `r₀ = q r₁`, and some row has `r₁ ≠ 0`. The answer is checked. -/
def ratOfC (c : K Γ 0) : Option ℚ :=
  match (ratRows [c, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let q := r.getD 0 0 / r.getD 1 0
    if c = (q : K Γ 0) then some q else none

/-- `z` and `e^z` of an atom: the argument of an exponential and the exponential, and a
logarithm and its argument. `π` has none in `K`. -/
def zw : Expr → Option (Expr × Expr)
  | .exp c => some (c, .exp c)
  | .log c => some (.log c, c)
  | _ => none

/-- Whether an atom is an exponential. -/
def isExpAtom : Expr → Bool
  | .exp _ => true
  | _ => false

/-- An earlier atom in a check: the atom, its `z` and `e^z`, and their values in the field. -/
structure Term (Γ : Consts) where
  /-- The atom. -/
  atom : Expr
  /-- Its `z`. -/
  z : Expr
  /-- Its `e^z`. -/
  w : Expr
  /-- `z` in the field. -/
  zK : K Γ 0
  /-- `e^z` as a fraction. -/
  wF : Frac Γ 0

/-- `e^z` of a term in the field. -/
def Term.wK (t : Term Γ) : K Γ 0 := K.mk t.wF

/-- The atoms of `B` other than `π` as terms over the field `C`; `none` when a `z` or `e^z` is not
in it. -/
def terms (C : ConstField) : List Expr → Option (List (Term C.Γ))
  | [] => some []
  | a :: B =>
    match zw a with
    | none => terms C B
    | some (z, w) => do
      let zK ← C.constK z
      let wF ← C.constF w
      return ⟨a, z, w, zK, wF⟩ :: (← terms C B)

/-- The outcome of the check of a candidate. -/
inductive Check
  /-- It is independent of the atoms. -/
  | atom
  /-- It is related to the atoms, with the laws that rewrite it. -/
  | laws (ls : List (Expr × Expr))
  /-- It is refused, with the reason. -/
  | refused (reason : String)

section Checks

/-- `Σᵢ qᵢ vᵢ` in `K`. -/
def ratComb (ps : List (Term Γ × ℚ)) : K Γ 0 := (ps.map fun p => (p.2 : K Γ 0) * p.1.zK).sum

/-- The relation `z = Σᵢ qᵢ zᵢ` over `ℚ`, from rows over `ℚ` with the coefficient of `z` set to
`1`: `none` when there is none. -/
def ratRelation (z : K Γ 0) (zs : List (K Γ 0)) : Option (List ℚ) :=
  (solveRows (ratRows (z :: zs)) (zs.length + 1) [1]).map fun x => (x.drop 1).map (- ·)

/-- The common denominator of the coefficients. -/
def commonDen {α : Type} (ps : List (α × ℚ)) : ℕ := ps.foldl (fun l p => Nat.lcm l p.2.den) 1

/-- The factor `(e^z)^q` of a term with coefficient `q`: `e^z` itself for an integer `q`, and
otherwise `exp(z / L)` to the power `q L` for an exponential, and `exp(z / d)` to the power `q d`
for a logarithm, with `d` the denominator of `q`. -/
def expFactor (L : ℕ) (p : Term Γ × ℚ) : Expr × ℤ :=
  if p.2.den = 1 then (p.1.w, p.2.num) else
  let d := if isExpAtom p.1.atom then L else p.2.den
  (.exp (Expr.scaleE (1 / d) p.1.z), (p.2 * d).num)

/-- The laws of an exponential `exp c` with `z = Σᵢ qᵢ zᵢ` over the terms `ps`:
`exp c = Πᵢ (e^{zᵢ})^{qᵢ}`, and `exp cᵢ = exp(cᵢ / L)^L` for each exponential with a fractional
`qᵢ`. A fractional `qᵢ` on a logarithm gives a radical. -/
def expLaws (c : Expr) (ps : List (Term Γ × ℚ)) : List (Expr × Expr) :=
  let L := commonDen ps
  (.exp c, Expr.prodPow (ps.map (expFactor L))) ::
    (ps.filter fun p => isExpAtom p.1.atom && p.2.den != 1).map fun p =>
      (p.1.atom, .pow (.exp (Expr.scaleE (1 / L) p.1.z)) L)

/-- An exponential atom `t` of coefficient `q ≠ 0` that divides the coefficient of every
logarithm, for solving the relation for `t` instead. -/
def swapTerm (ps : List (Term Γ × ℚ)) : Option (Term Γ × ℚ) :=
  ps.find? fun p => isExpAtom p.1.atom && p.2 != 0 &&
    ps.all fun p' => isExpAtom p'.1.atom || (p'.2 / p.2).den == 1

/-- The relation `z = Σᵢ qᵢ zᵢ` solved for the atom `t` of coefficient `q`:
`z_t = z / q − Σ_{i ≠ t} (qᵢ / q) zᵢ`, with the candidate `cand` first. -/
def swapTerms (cand : Term Γ) (ps : List (Term Γ × ℚ)) (t : Term Γ × ℚ) :
    List (Term Γ × ℚ) :=
  (cand, 1 / t.2) :: (ps.filter fun p => p.1.atom != t.1.atom).map fun p => (p.1, -p.2 / t.2)

/-- The laws of the relation `z = Σᵢ qᵢ zᵢ` of `exp c` solved for an earlier exponential, when that
has integer coefficients on the logarithms. -/
def swapLaws (c : Expr) (z : K Γ 0) (ps : List (Term Γ × ℚ)) : Option (List (Expr × Expr)) := do
  let t ← swapTerm ps
  let ps' := swapTerms ⟨.exp c, c, .exp c, z, Frac.zero⟩ ps t
  if t.1.zK ≠ ratComb ps' ∨ ps'.any (fun p => (p.2 * commonDen ps').den != 1) then none
  else some (expLaws t.1.z ps')

/-- The check of an exponential `exp c`, with `z` the value of `c`. A fractional coefficient on a
logarithm is a radical, unless the relation solved for an earlier exponential has integer
coefficients on the logarithms: then the law rewrites that exponential, as
`exp(2 log 2 + 3) = exp(4)^{3/4} · 2²` when `exp(4)` comes after it. -/
def expCheck (C : ConstField) (c : Expr) (z : K C.Γ 0) : Check :=
  match terms C C.A with
  | none => .refused "an atom outside the constants"
  | some ts =>
    match ratRelation z (ts.map (·.zK)) with
    | none => .atom
    | some qs =>
      let ps := ts.zip qs
      if z ≠ ratComb ps ∨ ps.any (fun p => (p.2 * commonDen ps).den != 1) then
        .refused "an unchecked relation of the constants"
      else if ps.any (fun p => !isExpAtom p.1.atom && p.2.den != 1) then
        .laws ((swapLaws c z ps).getD (expLaws c ps))
      else .laws (expLaws c ps)

/-- The rows over `ℚ` of `Σⱼ xⱼ ∂ₜ vⱼ / vⱼ = 0` in every atom `t`. -/
def logDerRows (vs : List (Frac Γ 0)) : List (List ℚ) :=
  (List.finRange Γ.m).flatMap fun t => ratRows (vs.map (gammaLogDer t))

/-- The rational solution of the rows of the logarithmic derivatives of `w` and the `wᵢ`, with
the coefficient of `w` set to `1`: `w Πᵢ wᵢ^{xᵢ}` is constant. -/
def logRelation (w : Frac Γ 0) (ws : List (Frac Γ 0)) : Option (List ℚ) :=
  (solveRows (logDerRows (w :: ws)) (ws.length + 1) [1]).map fun x => (x.drop 1).map (- ·)

/-- `Πᵢ wᵢ^{kᵢ}` in the field. -/
def powProd (ps : List (Term Γ × ℤ)) : K Γ 0 := (ps.map fun p => p.1.wK ^ p.2).prod

end Checks

/-- `log r` for a rational `r`, as `0` for `r = 1`. -/
def logR (r : ℚ) : Expr := if r = 1 then .rat 0 else .log (.rat r)

/-- `log r + Σᵢ kᵢ zᵢ`. -/
def logSum (r : ℚ) (ps : List (Term Γ × ℤ)) : Expr :=
  Expr.addE (logR r) (Expr.sumE (ps.map fun p => Expr.scaleE p.2 p.1.z))

/-- `(M log c − R) / (2πi)`, an integer when `exp(M log c) = exp R`. -/
def branchExpr (M : ℕ) (a R : Expr) : Expr :=
  .mul (.add (.mul (.rat M) a) (.neg R)) (.inv (.mul (.rat 2) logNegOne))

/-- The law of a logarithm `a` with `M log c = R + 2πik`: `a = (R + 2k log(−1)) / M`. -/
def logLawRhs (M : ℕ) (R : Expr) (k : ℤ) : Expr :=
  Expr.scaleE (1 / M) (Expr.addE R (Expr.scaleE (2 * k) logNegOne))

/-- The least `N` from `n` on, among `fuel` of them, for which `u ^ N` is rational, with that
rational, where `acc = u ^ n`. -/
def rootPow (u : K Γ 0) : ℕ → ℕ → K Γ 0 → Option (ℕ × ℚ)
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    match ratOfC acc with
    | some r => some (n, r)
    | none => rootPow u fuel (n + 1) (acc * u)

variable (Γ) in
/-- How many powers of an element of `ℚ(α)` are tried in `rootPow`. When a power of `u` is
rational, for `α` of degree `d`, `u^d` is a rational times a root of unity of `ℚ(α)`, of order
`m` with `φ(m) ≤ d`, so `m ≤ 2d² + 2`. -/
def rootFuel : ℕ :=
  let d := Γ.deg
  if d ≤ 1 then 1 else min 240 (d * (2 * d * d + 2))

/-- The check of a logarithm `a = log c`, with `w ≠ 0` the value of `c` and not rational, over
the terms `ts` whose `e^z` is not rational: `c^M = u Πᵢ wᵢ^{kᵢ}` with `u^N = r` rational gives the
law `log c = (log r + Σᵢ N kᵢ zᵢ + 2πik) / (M N)`. -/
def logCheckOver (ts : List (Term Γ)) (a : Expr) (w : Frac Γ 0) : Check :=
  let ts := ts.filter fun t => (ratOfC t.wK).isNone
  match logRelation w (ts.map (·.wF)) with
  | none => .atom
  | some qs =>
    let M := commonDen (ts.zip qs)
    let ps := ts.zip (qs.map fun q : ℚ => (q * (M : ℚ)).num)
    let wM := K.mk w ^ M
    let P := powProd ps
    let u := wM / P
    match rootPow u (rootFuel Γ) 1 u with
    | none => .refused "the logarithm of an algebraic number"
    | some (N, r) =>
      let R := logSum r (ps.map fun p => (p.1, p.2 * N))
      if r = 0 ∨ M = 0 ∨ wM ≠ u * P then
        .refused "an unchecked relation of the constants"
      else
        match (branchExpr (M * N) a R).branch 0 with
        | none => .refused "an undecided branch"
        | some k => .laws [(a, logLawRhs (M * N) R k)]

/-- The check of a logarithm over the atoms. -/
def logCheck (C : ConstField) (a : Expr) (w : Frac C.Γ 0) : Check :=
  match terms C C.A with
  | none => .refused "an atom outside the constants"
  | some ts => logCheckOver ts a w

/-- `n = d^k m` with `d ∤ m`, as `(k, m)`, for `d ≥ 2`. -/
def divideOut (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % d = 0 ∧ n ≠ 0 then
      let (k, m) := divideOut d fuel (n / d)
      (k + 1, m)
    else (0, n)

/-- `n` divided by each base of `B` in turn as far as it goes: the exponents, and the rest. -/
def divideBases : List ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], n => ([], n)
  | b :: B, n =>
    let m := divideOut b n n
    let r := divideBases B m.2
    ((b, m.1) :: r.1, r.2)

/-- The bases of the atoms `log b` for naturals `b ≥ 2`. -/
def ratBases (A : List Expr) : List ℕ :=
  A.filterMap fun a =>
    match a with
    | .log (.rat q) =>
      if (q.num.natAbs : ℚ) = q ∧ 2 ≤ q.num.natAbs then some q.num.natAbs else none
    | _ => none

/-- A base `b` of `B` and a factor `g` of it, `1 < g < b`, that the rest of the numerator or of
the denominator of `q` after the bases shares with it. -/
def splitBase (B : List ℕ) (q : ℚ) : Option (ℕ × ℕ) :=
  let rn := (divideBases B q.num.natAbs).2
  let rd := (divideBases B q.den).2
  B.findSome? fun b =>
    let g := if 1 < Nat.gcd rn b then Nat.gcd rn b else Nat.gcd rd b
    if 1 < g ∧ g < b then some (b, g) else none

/-- The law that splits the atom `log b` at a factor `g`: `log b = log g + log (b / g)`. -/
def splitLaw (b g : ℕ) : Expr × Expr :=
  (.log (.rat b), .add (.log (.rat g)) (.log (.rat (b / g : ℕ))))

/-- The factors `nᵏ` of a rational `q ≠ 0` over the bases `B`, with integer `k`: the bases, and
the rests of the numerator and the denominator. Each `n ≥ 2` is a base or coprime to the bases,
and their product is `|q|`, as checked. -/
def ratFactors (B : List ℕ) (q : ℚ) : Option (List (ℕ × ℤ)) :=
  let n := divideBases B q.num.natAbs
  let d := divideBases B q.den
  let fs : List (ℕ × ℤ) := ((n.1.map fun f : ℕ × ℕ => (f.1, (f.2 : ℤ))) ++
    (d.1.map fun f : ℕ × ℕ => (f.1, -(f.2 : ℤ))) ++ [(n.2, 1), (d.2, -1)]).filter
    fun f => f.1 ≠ 1 ∧ f.2 ≠ 0
  if fs.all (fun f => 2 ≤ f.1 ∧ (f.1 ∈ B ∨ B.all fun b => Nat.gcd f.1 b = 1)) ∧
      (fs.map fun f => (f.1 : ℚ) ^ f.2).prod = |q| then some fs
  else none

/-- The canonical form of `log q` for a rational `q ≠ 0` over the bases `B`: `log(−1)`, and
`log n` for a natural `n ≥ 2` coprime to the bases, which are atoms, and `Σ k log n` over the
factors, with `log(−1)` added for `q < 0`, otherwise. -/
def canonLog (B : List ℕ) (q : ℚ) : Option Expr := do
  if q = -1 then return logNegOne
  let fs ← ratFactors B q
  if 0 < q ∧ fs = [(q.num.natAbs, 1)] then return .log (.rat q)
  let s := Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1)))
  return if q < 0 then Expr.addE s logNegOne else s

/-- `π = −I log(−1)`, the law of `π` beside a constant that is not real by its form. -/
def piLaw : Expr × Expr := (.pi, .neg (.mul .I logNegOne))

namespace Expr.Keys

/-- `n` joined to the pairwise coprime numbers `B`, with shared factors split off. -/
def insertBase : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, B => B
  | fuel + 1, n, B =>
    if n ≤ 1 ∨ B.contains n then B else
    match B.find? fun b => Nat.gcd n b ≠ 1 with
    | none => B ++ [n]
    | some b =>
      let g := Nat.gcd n b
      [g, n / g, b / g].foldl (fun B m => insertBase fuel m B) (B.erase b)

/-- The exponent and the base of a radical `r ^ q` of a rational, with `I` as `(−1)^(1/2)`. -/
def ratRadical : Expr → Option (ℚ × ℚ)
  | .I => some (1 / 2, -1)
  | .exp (.mul (.rat q) (.log a)) => a.ratValue.map fun r => (q, r)
  | _ => none

/-- The factors `nᵏ` of `r ^ q` with rational `k`: `−1` for `r < 0`, and the bases `B`. -/
def radicalFactors (B : List ℕ) (q r : ℚ) : Option (List (ℚ × ℚ)) :=
  if r = 0 then none else
  (ratFactors B r).map fun fs =>
    (if r < 0 then [((-1 : ℚ), q)] else []) ++ fs.map fun f => ((f.1 : ℚ), f.2 * q)

/-- `n ^ (1/L)`, as `n` for `L = 1`, and as `I` for `(−1)^(1/2)`. -/
def baseRadical (n : ℚ) (L : ℕ) : Expr :=
  if L = 1 then .rat n else if n = -1 ∧ L = 2 then .I else radicalKey (.rat n) L

/-- The common index of the radicals of `n` among the factors `fs`. -/
def baseIndex (fs : List (ℚ × ℚ)) (n : ℚ) : ℕ := commonDen (fs.filter fun f => f.1 = n)

/-- The laws that write the radicals of rationals among the keys `ks` in powers of one radical
`n ^ (1/L)` for each base `n`, of pairwise coprime bases and `−1`, as `√6 · √8 = √3 · (√2)⁴`.
Those that are so already have none, and so has a single radical of a negative rational, which
has a smaller degree as it is. -/
def ratLaws (ks : List Expr) : List (Expr × Expr) :=
  let rs := ks.filterMap ratRadical
  if ks.length = 1 ∧ rs.any (fun p => p.2 < 0 ∧ p.2.den = 1) then [] else
  let B := rs.foldl (fun B p => insertBase 64 p.2.den (insertBase 64 p.2.num.natAbs B)) []
  let all := rs.flatMap fun p => (radicalFactors B p.1 p.2).getD []
  (ks.filterMap fun k => do
    let (q, r) ← ratRadical k
    let fs ← radicalFactors B q r
    if fs.any fun f => (f.2 * baseIndex all f.1).den ≠ 1 then none else
    some (k, prodPow (fs.map fun f =>
      (baseRadical f.1 (baseIndex all f.1), (f.2 * baseIndex all f.1 : ℚ).num)))).filter
    fun l => l.2 ≠ l.1

end Expr.Keys

/-- The check of a logarithm `a = log c`, with `w` the value of `c`. -/
def checkLog (C : ConstField) (a : Expr) (w : Frac C.Γ 0) : Check :=
  if K.mk w = 0 then .refused "the logarithm of 0" else
  match ratOfC (K.mk w) with
  | some q =>
    match splitBase (ratBases C.A) q with
    | some (b, g) => .laws [splitLaw b g]
    | none =>
      match canonLog (ratBases C.A) q with
      | none => .refused "a rational number that is not factored"
      | some r => if r = a then .atom else .laws [(a, r)]
  | none => logCheck C a w

/-- The outcome of a pass over the constants, and of one candidate. -/
inductive Pass
  /-- Every candidate passed: the field of the constants. -/
  | field (C : ConstField)
  /-- A candidate failed its check, with the laws that rewrite it. -/
  | laws (ls : List (Expr × Expr))
  /-- The case is refused, with the reason. -/
  | refused (reason : String)

/-- The field with the atom `a` when its check passed. -/
def Check.toPass (C : ConstField) (a : Expr) : Check → Pass
  | .atom => .field (C.addAtom a)
  | .laws ls => .laws ls
  | .refused r => .refused r

/-- The laws of a check, none when it passed or was refused. -/
def Check.toLaws : Check → List (Expr × Expr)
  | .laws ls => ls
  | _ => []

/-! Radicals that are not independent of the others. -/

section Radicals

/-- The term of `log a`, for `f` the value of `a`. Its `z` is not in the field. -/
def logTerm (a : Expr) (f : Frac Γ 0) : Term Γ := ⟨.log a, .log a, a, 0, f⟩

/-- The terms of the radicands of the keys. -/
def radicands (C : ConstField) : List (Term C.Γ) :=
  C.keys.filterMap fun k =>
    match k.1 with
    | .exp (.mul (.rat _) (.log a)) => (C.constF a).map (logTerm a)
    | _ => none

/-- `p` joined to the pairwise coprime polynomials `B`, with common factors split off. -/
def insertPoly {n : ℕ} : ℕ → Poly n → List (Poly n) → List (Poly n)
  | 0, _, B => B
  | fuel + 1, p, B =>
    let p := Poly.primitive p
    if Poly.isUnitConst p then B else
    match B.find? fun b => !Poly.isUnitConst (Poly.gcd n p b) with
    | none => B ++ [p]
    | some b =>
      let g := Poly.gcd n p b
      [g, Poly.exactDiv n p g, Poly.exactDiv n b g].foldl (fun B m => insertPoly fuel m B)
        (B.erase b)

/-- The terms of squarefree and pairwise coprime polynomials in the independent constants that the
numerators and denominators `ps` are products of, up to rational factors. -/
def baseTerms (C : ConstField) (ps : List (Poly C.Γ.m)) : List (Term C.Γ) :=
  let B := ps.foldl (fun B p => insertPoly 64 (Poly.repeatedPart C.Γ.m p) (insertPoly 64 p B)) []
  (B.filter (polyNonzero C.A)).map fun b => logTerm (polyExpr C.A b) (.ofPoly (embed b))

/-- The laws of a radical of `c` that is not independent of the others, for `f` the value of `c`:
each radicand in the independent constants that is not a base, up to sign, is split over the bases,
and when there is none, `c` is related to the other radicands. -/
def radicalLaws (C : ConstField) (c : Expr) (f : Frac C.Γ 0) : List (Expr × Expr) :=
  let ts := (logTerm c f :: radicands C).filter fun t =>
    Poly.degLast t.wF.num = 0 && Poly.degLast t.wF.den = 0 && (ratOfC t.wK).isNone
  let bs := baseTerms C (ts.flatMap fun t =>
    [(Poly.toLast t.wF.num).coeff 0, (Poly.toLast t.wF.den).coeff 0])
  let split := (ts.filter fun t => bs.all fun b => t.wK ≠ b.wK ∧ t.wK ≠ -b.wK).flatMap fun t =>
    (logCheckOver bs (.log t.w) t.wF).toLaws
  if split ≠ [] then split else (logCheckOver (radicands C) (.log c) f).toLaws

end Radicals

/-- The check of the candidate `a` against the field `C`, with the new field when it passes. A
radical `exp(log c / n)` of a constant `c` with an independent logarithm is a new key, or has laws
when it is not independent of the others. -/
def checkAtom (C : ConstField) (a : Expr) : Pass :=
  match a with
  | .pi => .field (C.addAtom a)
  | .exp (.mul (.rat q) (.log c)) =>
    match C.constF c with
    | none => .refused "a division by 0 among the constants"
    | some f =>
      if K.mk f = 0 then .refused "the logarithm of 0" else
      match checkLog C (.log c) f with
      | .laws ls => .laws ls
      | _ =>
        match C.addRadical c q.den f with
        | some C' => .field C'
        | none =>
          match radicalLaws C c f with
          | [] => .refused "a radical that is not independent of the others"
          | ls => .laws ls
  | .exp c =>
    match C.constK c with
    | none => .refused "a division by 0 among the constants"
    | some z => (expCheck C c z).toPass C a
  | .log c =>
    match C.constF c with
    | none => .refused "a division by 0 among the constants"
    | some w => (checkLog C a w).toPass C a
  | _ => .refused "a candidate that is not a constant"

/-- Whether `π`, when it is an atom, has only real constants beside it, so that `i` is not in the
field. -/
def piCheck (C : ConstField) : Bool := !C.A.contains .pi || C.names.all Expr.isReal

/-- The checks of the candidates `cs` after the field `C`. -/
def passFrom : ConstField → List Expr → Pass
  | C, [] => .field C
  | C, a :: cs =>
    if C.A.contains a || (C.find a).isSome then passFrom C cs else
    match checkAtom C a with
    | .field C' => if piCheck C' then passFrom C' cs else .laws [piLaw]
    | .laws ls => .laws ls
    | .refused r => .refused r

/-- The largest degree bound of the algebraic keys of a case. -/
def maxDegree : ℕ := 16

/-- The laws of the algebraic keys `ks`, which write them in one. -/
def passKeys (ks : List Expr) : Pass :=
  match Expr.Keys.laws ks with
  | some ls => .laws ls
  | none => .refused "an algebraic constant"

/-- The laws that write the radicals `exp(q · log a)` in `e` of one constant `a`, which is not an
algebraic number by its form, in powers of one: `a ^ (1/L)` for the common denominator `L` of the
exponents `q`. -/
def indexLaws (e : Expr) : List (Expr × Expr) :=
  let rs := e.subs.filterMap fun r => r.radical.map fun p => (r, p)
  rs.filterMap fun p =>
    let L := commonDen ((rs.map (·.2)).filter fun s => s.1 = p.2.1)
    if p.2.2.den = L ∨ (p.2.2 * L : ℚ).den ≠ 1 then none else
    some (p.1, .powE (.radicalKey p.2.1 L) (p.2.2 * L : ℚ).num)

/-- A pass over the constants of `e`. The radicals of each constant are written in one. Then the
algebraic keys of `e`, after the laws of the radicals of rationals, are written in one, and one key,
when it is an algebraic integer and not rational, is the first algebraic constant. -/
def pass (e : Expr) : Pass :=
  let ls := indexLaws e
  if ls ≠ [] then .laws ls else
  match e.keys [] with
  | [] => passFrom .rat (e.candidates [])
  | k :: ks =>
    let rs := Expr.Keys.ratLaws (k :: ks)
    if rs ≠ [] then .laws rs else
    if maxDegree < (((k :: ks).map Expr.Keys.generator).dedup.map Expr.Keys.degreeBound).prod then
      .refused "an algebraic constant of high degree" else
    if ks ≠ [] then passKeys (k :: ks) else
    match k.algebraic with
    | none => .refused "the logarithm of 0"
    | some v =>
      let p := Hex.DensePoly.ofCoeffs (v.p.toArray.map Poly.C)
      if h : 1 < v.p.natDegree ∧ Consts.irreducibleCheck p = true then
        passFrom (.ofAlgebraic k p h.2) (e.candidates [])
      else passKeys [k]

/-- The constants of `e` as a checked tower: the integrand rewritten by the laws of its
constants, and the field of its constants, with `fuel` passes. -/
def constants : ℕ → Expr → Except String (Expr × ConstField)
  | 0, _ => .error "fuel exhausted among the constants"
  | fuel + 1, e =>
    match pass e with
    | .field C => .ok (e, C)
    | .laws ls => constants fuel (Expr.rewriteC ls e)
    | .refused r => .error r

end SympyProofs.Calculus.RischExpLogDecide
