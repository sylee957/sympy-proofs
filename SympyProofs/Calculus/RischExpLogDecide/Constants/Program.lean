module

public import SympyProofs.Calculus.RischExpLogDecide.Interval.Program
public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.Derivation
public import SympyProofs.Calculus.RischExpLogDecide.Algebraic.Program
public import SympyProofs.Calculus.RischExpLog.Programs.Fraction
public import HexBerlekampZassenhausTheory.FactorSoundness

/-! The constants of an integrand as a checked tower `ℚ(γ₁, …, γₘ)`, the core's `K m` with atom
`i` as variable `i`. The atoms are expressions: `exp c` and `log c` for constants `c`, and `π`.

* **Candidates.** `π`, and the exponentials and logarithms of constants, innermost first. Each is
  checked against the atoms before it, in `K` of those atoms, and becomes an atom when it passes.
* **Algebraic keys.** `I`, and the radicals `exp(q · log a)` of algebraic numbers `a`, are left
  out of the candidates. The radicals of rationals are written over pairwise coprime bases, and
  then all the keys in one, `α`, with the coordinates that Hex finds in the powers of a primitive
  element. `α` is an algebraic integer, and the last variable of `K`. A product of the indices of
  the radicals above `maxDegree` is refused.
* **`z` and `e^z`.** An exponential `exp c` has `z = c` and `e^z` itself; a logarithm `log c` has
  `z` itself and `e^z = c`. `π` has `z = iπ`, which is not in `K` without `I`.
* **Exponentials.** `z = Σᵢ qᵢ zᵢ` over the earlier atoms, by rows over `ℚ`. Then
  `exp c = Πᵢ (e^{zᵢ})^{qᵢ}`. A fractional `qᵢ` on an exponential `exp cᵢ` writes it as
  `exp(cᵢ / L)^L`, with `L` the common denominator; a fractional `qᵢ` on a logarithm is a radical,
  an algebraic key when the argument of the logarithm is algebraic, and refused otherwise.
* **Logarithms of rationals.** The atoms `log b` for naturals `b ≥ 2` have pairwise coprime
  bases. `log q` of a rational `q` is `Σ k_b log b` over the bases, with the rests of the
  numerator and the denominator, which are coprime to the bases, and `log(−1) = iπ` for `q < 0`.
  A rest that shares a factor `g` with a base `b` splits the atom: `log b = log g + log(b / g)`.
  `log n` for a natural `n ≥ 2` coprime to the bases, and `log(−1)`, are atoms.
* **Other logarithms.** `c^M = r Πᵢ (e^{zᵢ})^{kᵢ}` with a rational `r`, by rows over `ℚ` of the
  partial logarithmic derivatives, gives `log c = (log r + Σᵢ kᵢ zᵢ + 2πik) / M`, with the integer
  `k` read from an enclosure. When the first power gives an algebraic number `u` for `r`, the
  least `N` with `u^N` rational is taken in, as `(1 + I)⁸ = 16`; when there is none, the logarithm
  of an algebraic number is refused.
* **The pass.** A failed check gives laws, which rewrite the integrand, after which the case
  starts again. Every relation is checked in `K` by multiplying back. `π`
  beside `α` or beside `log(−1)` is `−I log(−1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

namespace Expr

/-- Whether `I` occurs. -/
def hasI : Expr → Bool
  | .I => true
  | .add a b | .mul a b => a.hasI || b.hasI
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.hasI
  | _ => false

/-- Whether `e` is an algebraic number by its form: rationals, `I`, `+ - * /`, integer powers and
radicals `exp(q · log a)`. -/
def isAlg : Expr → Bool
  | .rat _ | .I => true
  | .add a b | .mul a b => a.isAlg && b.isAlg
  | .neg a | .inv a | .pow a _ => a.isAlg
  | .exp (.mul (.rat _) (.log a)) => a.isAlg
  | _ => false

/-- Whether `e` is an algebraic key: `I`, or a radical `exp(q · log a)` of an algebraic `a`. -/
def isKey : Expr → Bool
  | .I => true
  | .exp (.mul (.rat _) (.log a)) => a.isAlg
  | _ => false

/-- The algebraic keys of `e`, after `acc`, outermost and without repeats. -/
def keys (e : Expr) (acc : List Expr) : List Expr :=
  if e.isKey then if acc.contains e then acc else acc ++ [e] else
  match e with
  | .add a b | .mul a b => b.keys (a.keys acc)
  | .neg a | .inv a | .pow a _ | .exp a | .log a => a.keys acc
  | _ => acc

/-- The candidates for atoms in `e`, after `acc`: `π`, and `exp c` and `log c` for constants `c`,
innermost first and without repeats. The algebraic keys are left out, with all in them. -/
def candidates : Expr → List Expr → List Expr
  | .pi, acc => if acc.contains .pi then acc else acc ++ [.pi]
  | .exp a, acc =>
    if (Expr.exp a).isKey then acc else
    let acc := a.candidates acc
    if a.hasX || acc.contains (.exp a) then acc else acc ++ [.exp a]
  | .log a, acc =>
    let acc := a.candidates acc
    if a.hasX || acc.contains (.log a) then acc else acc ++ [.log a]
  | .add a b, acc | .mul a b, acc => b.candidates (a.candidates acc)
  | .neg a, acc | .inv a, acc | .pow a _, acc => a.candidates acc
  | _, acc => acc

/-- `e` with every occurrence of `l` replaced by `r`, outermost first. -/
def subst (l r : Expr) (e : Expr) : Expr :=
  if e = l then r else
  match e with
  | .add a b => .add (subst l r a) (subst l r b)
  | .mul a b => .mul (subst l r a) (subst l r b)
  | .neg a => .neg (subst l r a)
  | .inv a => .inv (subst l r a)
  | .pow a k => .pow (subst l r a) k
  | .exp a => .exp (subst l r a)
  | .log a => .log (subst l r a)
  | e => e

/-- `e` rewritten by the laws `ls`, in order. -/
def rewrite (ls : List (Expr × Expr)) (e : Expr) : Expr :=
  ls.foldl (fun e l => subst l.1 l.2 e) e

/-- `e` rewritten by the laws `ls` of its constants, all at once and outermost first. The algebraic
keys without a law are kept. -/
def rewriteC (ls : List (Expr × Expr)) (e : Expr) : Expr :=
  match ls.find? fun l => l.1 = e with
  | some l => l.2
  | none =>
    if e.isKey then e else
    match e with
    | .add a b => .add (rewriteC ls a) (rewriteC ls b)
    | .mul a b => .mul (rewriteC ls a) (rewriteC ls b)
    | .neg a => .neg (rewriteC ls a)
    | .inv a => .inv (rewriteC ls a)
    | .pow a k => .pow (rewriteC ls a) k
    | .exp a => .exp (rewriteC ls a)
    | .log a => .log (rewriteC ls a)
    | e => e

/-- `a + b`, without a summand `0`. -/
def addE (a b : Expr) : Expr :=
  if a = .rat 0 then b else if b = .rat 0 then a else .add a b

/-- `a * b`, without a factor `1`. -/
def mulE (a b : Expr) : Expr :=
  if a = .rat 1 then b else if b = .rat 1 then a else .mul a b

/-- `q · a`, as `0` for `q = 0` and `a` for `q = 1`, with a rational factor of `a` taken in. -/
def scaleE (q : ℚ) (a : Expr) : Expr :=
  if q = 0 then .rat 0 else if q = 1 then a else
  match a with
  | .rat r => .rat (q * r)
  | .mul (.rat r) b => if q * r = 1 then b else .mul (.rat (q * r)) b
  | a => .mul (.rat q) a

/-- `a ^ k`, as `1` for `k = 0` and `a` for `k = 1`. -/
def powE (a : Expr) (k : ℤ) : Expr :=
  if k = 0 then .rat 1 else if k = 1 then a else .pow a k

/-- The sum of a list. -/
def sumE (es : List Expr) : Expr := es.foldr addE (.rat 0)

/-- `Πᵢ fᵢ^{kᵢ}`. -/
def prodPow (fs : List (Expr × ℤ)) : Expr :=
  fs.foldr (fun f acc => mulE (powE f.1 f.2) acc) (.rat 1)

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
  have := Alpha.none
  let cs := gs.map fun g => ((F.find g).getD 0).coeffs
  let rows := (List.range F.gen.p.natDegree).map fun i =>
    (F.gen.toQAdjoin.coeffs :: cs).map fun c => ((c.coeff i : ℚ) : K 0)
  match solveRows (nc := 0) rows (gs.length + 1) [1] with
  | some a => sumE ((gs.zip (a.drop 1)).map fun p => scaleE (-K.toRat p.2) p.1)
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

/-- `log(−1) = iπ`, the atom of the logarithms of negative numbers. -/
def logNegOne : Expr := .log (.rat (-1))

namespace Expr

/-- `e` as `r · Iᵃ · πᵇ`, collected through products, powers, inverses and negations: `r`, `a`
and `b`. Below a sum, an exponential or a logarithm the factors are paired by `pairIPi`. -/
def collectIPi : Expr → Expr × ℤ × ℤ
  | .I => (.rat 1, 1, 0)
  | .pi => (.rat 1, 0, 1)
  | .mul a b =>
    let A := a.collectIPi
    let B := b.collectIPi
    (mulE A.1 B.1, A.2.1 + B.2.1, A.2.2 + B.2.2)
  | .pow a k =>
    let A := a.collectIPi
    (if A.1 = .rat 1 then .rat 1 else .pow A.1 k, A.2.1 * k, A.2.2 * k)
  | .inv a =>
    let A := a.collectIPi
    (.inv A.1, -A.2.1, -A.2.2)
  | .neg a =>
    let A := a.collectIPi
    (.neg A.1, A.2.1, A.2.2)
  | .add a b => (.add (pairOf a.collectIPi) (pairOf b.collectIPi), 0, 0)
  | .exp a => (.exp (pairOf a.collectIPi), 0, 0)
  | .log a => (.log (pairOf a.collectIPi), 0, 0)
  | e => (e, 0, 0)
where
  /-- `r · Iᵃ · πᵇ` with `iπ = log(−1)`: `±r · log(−1)ᵇ` when `a − b` is even, since
  `I^{2j} = (−1)ʲ`; `r · πᵇ` when `a = 0`; and `r · I^{a − b} · log(−1)ᵇ` otherwise. -/
  pairOf (c : Expr × ℤ × ℤ) : Expr :=
    if (c.2.1 - c.2.2) % 2 = 0 then
      mulE (scaleE (if (c.2.1 - c.2.2) / 2 % 2 = 0 then 1 else -1) c.1) (powE logNegOne c.2.2)
    else if c.2.1 = 0 then mulE c.1 (powE .pi c.2.2)
    else mulE (mulE c.1 (powE .I (c.2.1 - c.2.2))) (powE logNegOne c.2.2)

/-- `I` and `π` paired in every product as `log(−1) = iπ` when `e` has an `I`: `r · Iᵃ · πᵇ`
is `±r · log(−1)ᵇ` when `a − b` is even, so `I · π` and `π²` leave no `I`. Without an `I`, `π`
stays. -/
def pairIPi (e : Expr) : Expr := if e.hasI then collectIPi.pairOf e.collectIPi else e

end Expr

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- A constant written in the atoms `A`, in `K A.length` with atom `i` as variable `i`; `none`
for an inverse of `0`, and for `x`, `I` and an exponential, logarithm or `π` that is not an
atom. -/
def constK (A : List Expr) : Expr → Option (K A.length)
  | .rat q => some (q : K A.length)
  | .add a b => do return (← constK A a) + (← constK A b)
  | .mul a b => do return (← constK A a) * (← constK A b)
  | .neg a => do return -(← constK A a)
  | .inv a => do
    let v ← constK A a
    if v = 0 then none else some v⁻¹
  | .pow a k => do
    let v ← constK A a
    if v = 0 ∧ k < 0 then none else some (v ^ k)
  | e => (A.finIdxOf? e).map K.gen

/-- The rational number equal to a constant, if there is one: when `c = q`, every row `r` of
`[c, 1]` has `r₀ = q r₁`, and some row has `r₁ ≠ 0`. The answer is checked. -/
def ratOfC {m : ℕ} (c : K m) : Option ℚ :=
  match (ratRows [c, 1]).find? fun r => r.getD 1 0 != 0 with
  | none => none
  | some r =>
    let q := r.getD 0 0 / r.getD 1 0
    if c = (q : K m) then some q else none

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

/-- An earlier atom in a check: the atom, its `z` and `e^z`, and their values in `K`. -/
structure Term (m : ℕ) where
  /-- The atom. -/
  atom : Expr
  /-- Its `z`. -/
  z : Expr
  /-- Its `e^z`. -/
  w : Expr
  /-- `z` in `K`. -/
  zK : K m
  /-- `e^z` in `K`. -/
  wK : K m

/-- The atoms of `B` other than `π` as terms over the atoms `A`; `none` when a `z` or `e^z` is not
in `K`. -/
def terms (A : List Expr) : List Expr → Option (List (Term A.length))
  | [] => some []
  | a :: B =>
    match zw a with
    | none => terms A B
    | some (z, w) => do
      let zK ← constK A z
      let wK ← constK A w
      return ⟨a, z, w, zK, wK⟩ :: (← terms A B)

/-- The outcome of the check of a candidate. -/
inductive Check
  /-- It passes and becomes an atom. -/
  | atom
  /-- It is related to the atoms before it, with the laws that rewrite it. -/
  | laws (ls : List (Expr × Expr))
  /-- It is refused, with the reason. -/
  | refused (reason : String)

section Checks

variable {m : ℕ}

/-- `Σᵢ qᵢ vᵢ` in `K`. -/
def ratComb (ps : List (Term m × ℚ)) : K m := (ps.map fun p => (p.2 : K m) * p.1.zK).sum

/-- The relation `z = Σᵢ qᵢ zᵢ` over `ℚ`, from rows over `ℚ` with the coefficient of `z` set to
`1`: `none` when there is none. -/
def ratRelation (z : K m) (zs : List (K m)) : Option (List ℚ) :=
  (solveRows (nc := 0) ((ratRows (z :: zs)).map (List.map fun q : ℚ => (q : K 0)))
    (zs.length + 1) [1]).map fun x => (x.drop 1).map fun s => -K.toRat s

/-- The common denominator of the coefficients. -/
def commonDen {α : Type} (ps : List (α × ℚ)) : ℕ := ps.foldl (fun l p => Nat.lcm l p.2.den) 1

/-- The factor `(e^z)^q` of a term with coefficient `q`: `e^z` itself for an integer `q`, and
otherwise `exp(z / L)` to the power `q L` for an exponential, and `exp(z / d)` to the power `q d`
for a logarithm, with `d` the denominator of `q`. -/
def expFactor (L : ℕ) (p : Term m × ℚ) : Expr × ℤ :=
  if p.2.den = 1 then (p.1.w, p.2.num) else
  let d := if isExpAtom p.1.atom then L else p.2.den
  (.exp (Expr.scaleE (1 / d) p.1.z), (p.2 * d).num)

/-- The laws of an exponential `exp c` with `z = Σᵢ qᵢ zᵢ` over the terms `ps`:
`exp c = Πᵢ (e^{zᵢ})^{qᵢ}`, and `exp cᵢ = exp(cᵢ / L)^L` for each exponential with a fractional
`qᵢ`. A fractional `qᵢ` on a logarithm gives a radical. -/
def expLaws (c : Expr) (ps : List (Term m × ℚ)) : List (Expr × Expr) :=
  let L := commonDen ps
  (.exp c, Expr.prodPow (ps.map (expFactor L))) ::
    (ps.filter fun p => isExpAtom p.1.atom && p.2.den != 1).map fun p =>
      (p.1.atom, .pow (.exp (Expr.scaleE (1 / L) p.1.z)) L)

/-- An exponential atom `t` of coefficient `q ≠ 0` that divides the coefficient of every
logarithm, for solving the relation for `t` instead. -/
def swapTerm (ps : List (Term m × ℚ)) : Option (Term m × ℚ) :=
  ps.find? fun p => isExpAtom p.1.atom && p.2 != 0 &&
    ps.all fun p' => isExpAtom p'.1.atom || (p'.2 / p.2).den == 1

/-- The relation `z = Σᵢ qᵢ zᵢ` solved for the atom `t` of coefficient `q`:
`z_t = z / q − Σ_{i ≠ t} (qᵢ / q) zᵢ`, with the candidate `cand` first. -/
def swapTerms (cand : Term m) (ps : List (Term m × ℚ)) (t : Term m × ℚ) :
    List (Term m × ℚ) :=
  (cand, 1 / t.2) :: (ps.filter fun p => p.1.atom != t.1.atom).map fun p => (p.1, -p.2 / t.2)

/-- Whether a term with coefficient `q` gives a radical of a constant that is not an algebraic
number: `q` is fractional, on the logarithm of one. -/
def badRadical (p : Term m × ℚ) : Bool :=
  !isExpAtom p.1.atom && p.2.den != 1 && !p.1.w.isAlg

/-- The laws of the relation `z = Σᵢ qᵢ zᵢ` of `exp c` solved for an earlier exponential, when that
has integer coefficients on the logarithms. -/
def swapLaws (c : Expr) (z : K m) (ps : List (Term m × ℚ)) : Option (List (Expr × Expr)) := do
  let t ← swapTerm ps
  let ps' := swapTerms ⟨.exp c, c, .exp c, z, 0⟩ ps t
  if t.1.zK ≠ ratComb ps' ∨ ps'.any (fun p => (p.2 * commonDen ps').den != 1) then none
  else some (expLaws t.1.z ps')

/-- The check of an exponential `exp c`, with `z` the value of `c`, over the atoms `B` among `A`,
where `A` also has the algebraic constant. A fractional coefficient on a logarithm is a radical,
unless the relation solved for an earlier exponential has integer coefficients on the logarithms:
then the law rewrites that exponential, as `exp(2 log 2 + 3) = exp(4)^{3/4} · 2²` when `exp(4)`
comes after it. A radical of an algebraic number is an algebraic key, and any other is refused. -/
def expCheck (A B : List Expr) (c : Expr) (z : K A.length) : Check :=
  match terms A B with
  | none => .refused "an atom outside the constants"
  | some ts =>
    match ratRelation z (ts.map (·.zK)) with
    | none => .atom
    | some qs =>
      let ps := ts.zip qs
      if z ≠ ratComb ps then .refused "an unchecked relation of the constants"
      else if ps.any (fun p => (p.2 * commonDen ps).den != 1) then
        .refused "an unchecked relation of the constants"
      else if ps.any (fun p => !isExpAtom p.1.atom && p.2.den != 1) then
        match swapLaws c z ps with
        | some ls => .laws ls
        | none =>
          if ps.any badRadical then .refused "a radical of a constant" else .laws (expLaws c ps)
      else .laws (expLaws c ps)

/-- The partial derivative in the atom `t` of `K m`. -/
def partialK (t : Fin m) : K m → K m := K.der (ng := m) fun i => if i = t then 1 else 0

/-- The rows over `ℚ` of `Σⱼ xⱼ ∂ₜ vⱼ / vⱼ = 0` in every atom `t`. -/
def logDerRows (vs : List (K m)) : List (List ℚ) :=
  (List.finRange m).flatMap fun t => ratRows (vs.map fun v => partialK t v / v)

/-- The rational solution of the rows of the logarithmic derivatives of `w` and the `wᵢ`, with
the coefficient of `w` set to `1`: `w Πᵢ wᵢ^{xᵢ}` is constant. -/
def logRelation (w : K m) (ws : List (K m)) : Option (List ℚ) :=
  (solveRows (nc := 0) ((logDerRows (w :: ws)).map (List.map fun q : ℚ => (q : K 0)))
    (ws.length + 1) [1]).map fun x => (x.drop 1).map fun s => -K.toRat s

/-- `Πᵢ wᵢ^{kᵢ}` in `K`. -/
def powProd (ps : List (Term m × ℤ)) : K m := (ps.map fun p => p.1.wK ^ p.2).prod

end Checks

/-- `log r` for a rational `r`, as `0` for `r = 1`. -/
def logR (r : ℚ) : Expr := if r = 1 then .rat 0 else .log (.rat r)

/-- `log r + Σᵢ kᵢ zᵢ`. -/
def logSum {m : ℕ} (r : ℚ) (ps : List (Term m × ℤ)) : Expr :=
  Expr.addE (logR r) (Expr.sumE (ps.map fun p => Expr.scaleE p.2 p.1.z))

/-- `(M log c − R) / (2πi)`, an integer when `exp(M log c) = exp R`. -/
def branchExpr (M : ℕ) (a R : Expr) : Expr :=
  .mul (.add (.mul (.rat M) a) (.neg R)) (.inv (.mul (.rat 2) logNegOne))

/-- The law of a logarithm `a` with `M log c = R + 2πik`: `a = (R + 2k log(−1)) / M`. -/
def logLawRhs (M : ℕ) (R : Expr) (k : ℤ) : Expr :=
  Expr.scaleE (1 / M) (Expr.addE R (Expr.scaleE (2 * k) logNegOne))

/-- The least `N` from `n` on, among `fuel` of them, for which `u ^ N` is rational, with that
rational, where `acc = u ^ n`. -/
def rootPow {m : ℕ} (u : K m) : ℕ → ℕ → K m → Option (ℕ × ℚ)
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    match ratOfC acc with
    | some r => some (n, r)
    | none => rootPow u fuel (n + 1) (acc * u)

variable (pα) in
/-- How many powers of an element of `ℚ(α)` are tried in `rootPow`. When a power of `u` is
rational, for `α` of degree `d`, `u^d` is a rational times a root of unity of `ℚ(α)`, of order
`m` with `φ(m) ≤ d`, so `m ≤ 2d² + 2`. -/
def rootFuel : ℕ :=
  let d := alphaDeg pα
  if d ≤ 1 then 1 else min 240 (d * (2 * d * d + 2))

/-- The check of a logarithm `a = log c`, with `w ≠ 0` the value of `c` and not rational, over
the atoms `B` among `A` whose `e^z` is not rational: `c^M = u Πᵢ wᵢ^{kᵢ}` with `u^N = r` rational
gives the law `log c = (log r + Σᵢ N kᵢ zᵢ + 2πik) / (M N)`. -/
def logCheck (A B : List Expr) (a : Expr) (w : K A.length) : Check :=
  match terms A B with
  | none => .refused "an atom outside the constants"
  | some ts =>
    let ts := ts.filter fun t => (ratOfC t.wK).isNone
    match logRelation w (ts.map (·.wK)) with
    | none => .atom
    | some qs =>
      let M := commonDen (ts.zip qs)
      let ps := ts.zip (qs.map fun q : ℚ => (q * (M : ℚ)).num)
      let u := w ^ M / powProd ps
      match rootPow u (rootFuel pα) 1 u with
      | none => .refused "the logarithm of an algebraic number"
      | some (N, r) =>
        let R := logSum r (ps.map fun p => (p.1, p.2 * N))
        if r = 0 ∨ M = 0 ∨ w ^ M ≠ u * powProd ps then
          .refused "an unchecked relation of the constants"
        else
          match (branchExpr (M * N) a R).branch 0 with
          | none => .refused "an undecided branch"
          | some k => .laws [(a, logLawRhs (M * N) R k)]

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

/-- `π = −I log(−1)`, the law of `π` beside `log(−1)` or the algebraic constant. -/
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

variable (pα) in
/-- The check of the candidate `a` against the atoms `A` before it and the algebraic constant `αs`,
none or one. -/
def checkAtom (αs A : List Expr) (a : Expr) : Check :=
  match a with
  | .pi =>
    if A.contains logNegOne ∨ αs ≠ [] then .laws [piLaw] else .atom
  | .exp c =>
    match constK (pα := pα) (A ++ αs) c with
    | none => .refused "a division by 0 among the constants"
    | some z => expCheck (A ++ αs) A c z
  | .log c =>
    match constK (pα := pα) (A ++ αs) c with
    | none => .refused "a division by 0 among the constants"
    | some w =>
      if w = 0 then .refused "the logarithm of 0" else
      match ratOfC w with
      | some q =>
        match splitBase (ratBases A) q with
        | some (b, g) => .laws [splitLaw b g]
        | none =>
          match canonLog (ratBases A) q with
          | none => .refused "a rational number that is not factored"
          | some r =>
            if r = a then
              if q = -1 ∧ A.contains .pi then .laws [piLaw] else .atom
            else .laws [(a, r)]
      | none => logCheck (A ++ αs) A a w
  | _ => .refused "a candidate that is not a constant"

/-- The field of the constants: the atoms, and the algebraic constant `α`, the last atom when there
is one. -/
structure ConstField where
  /-- The atoms. -/
  A : List Expr
  /-- The minimal polynomial of `α` over `ℤ`, and `0` without `α`. -/
  pα : Hex.DensePoly ℤ
  /-- It is monic and irreducible, or `0`. -/
  [alpha : Alpha pα]
  /-- `α` has its atom. -/
  [fits : AlphaFits pα A.length]

/-- The outcome of a pass over the constants. -/
inductive Pass
  /-- Every candidate passed: the field of the constants. -/
  | field (C : ConstField)
  /-- A candidate failed its check, with the laws that rewrite it. -/
  | laws (ls : List (Expr × Expr))
  /-- The case is refused, with the reason. -/
  | refused (reason : String)

/-- The checks of the candidates `cs` after the atoms `A`, with the algebraic constant `αs`, none
or one, as the last atom. -/
def passFrom (αs : List Expr) (hα : ∀ A : List Expr, AlphaFits pα (A ++ αs).length) :
    List Expr → List Expr → Pass
  | A, [] => .field (@ConstField.mk (A ++ αs) pα _ (hα A))
  | A, a :: cs =>
    match checkAtom pα αs A a with
    | .atom => passFrom αs hα (A ++ [a]) cs
    | .laws ls => .laws ls
    | .refused r => .refused r

/-- The largest degree bound of the algebraic keys of a case. -/
def maxDegree : ℕ := 16

/-- The laws of the algebraic keys `ks`, which write them in one. -/
def passKeys (ks : List Expr) : Pass :=
  match Expr.Keys.laws ks with
  | some ls => .laws ls
  | none => .refused "an algebraic constant"

/-- The minimal polynomial of an algebraic integer is monic and irreducible. -/
theorem alphaRoot_of_monic (v : Hex.AlgebraicNumber) (h : v.p.leadingCoeff = 1) :
    AlphaRoot v.p := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, HexPolyTheory.leadingCoeff_toPolynomial, h]
  · exact (Hex.ZPoly.Irreducible_iff_polynomialIrreducible v.p).mp
      ((Hex.ZPoly.isIrreducible_iff v.p).mp v.checked.is_true)

/-- A pass over the constants of `e`. The algebraic keys of `e`, after the laws of the radicals of
rationals, are written in one, and one key, when it is an algebraic integer and not rational, is
the algebraic constant. -/
def pass (e : Expr) : Pass :=
  match e.keys [] with
  | [] => @passFrom 0 Alpha.none [] (fun _ => AlphaFits.none) [] (e.candidates [])
  | k :: ks =>
    let rs := Expr.Keys.ratLaws (k :: ks)
    if rs ≠ [] then .laws rs else
    if maxDegree < (((k :: ks).map Expr.Keys.generator).dedup.map Expr.Keys.degreeBound).prod then
      .refused "an algebraic constant of high degree" else
    if ks ≠ [] then passKeys (k :: ks) else
    match k.algebraic with
    | none => .refused "the logarithm of 0"
    | some v =>
      if h : v.p.leadingCoeff = 1 ∧ 1 < v.p.natDegree then
        @passFrom v.p ⟨.inr (alphaRoot_of_monic v h.1)⟩ [k]
          (fun A => by rw [List.length_append]; exact AlphaFits.succ) [] (e.candidates [])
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
