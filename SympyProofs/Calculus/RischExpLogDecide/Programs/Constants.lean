module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Field
public import SympyProofs.Calculus.RischExpLogDecide.Programs.Keys

/-! The constants of an integrand as a field `ℚ(γ₁, …, γₘ)(α)` (`ConstField`), by a check of each
constant against the ones before it. The atoms `γᵢ` are expressions: `exp c` and `log c` for
constants `c`, and `π`.

* **Candidates.** `π`, the exponentials and logarithms of constants, and the radicals
  `a ^ (1/n)` of constants, innermost first. Each is checked against the atoms before it, in the
  field so far, and joins it when it passes: a radical as a key, and any other as an atom.
* **Algebraic keys.** `I` and the radicals of algebraic numbers are not candidates. They are
  written in one key first (`Keys`), and the field starts with it as `α`. A product of the
  indices of the radicals above `maxDegree` is refused.
* **`z` and `e^z`.** An exponential `exp c` has `z = c` and `e^z` itself; a logarithm `log c` has
  `z` itself and `e^z = c`. `π` has `z = iπ`, which is not in the field without `i`.
* **Exponentials.** `z = Σᵢ qᵢ zᵢ` over the earlier atoms, by rows over `ℚ`. Then
  `exp c = Πᵢ (e^{zᵢ})^{qᵢ}`. A fractional `qᵢ` on an exponential `exp cᵢ` writes it as
  `exp(cᵢ / L)^L`, with `L` the common denominator; a fractional `qᵢ` on a logarithm is a radical.
* **Logarithms.** `log q` of a rational `q` is written over the bases of the earlier atoms
  (`Rational`). For any other `c`, `c^M = r Πᵢ (e^{zᵢ})^{kᵢ}` with a rational `r`, by rows over
  `ℚ` of the logarithmic derivatives in the atoms, gives
  `log c = (log r + Σᵢ kᵢ zᵢ + 2πik) / M`, with the integer `k` read from an enclosure. When the
  first power gives an algebraic number `u` for `r`, the least `N` with `u^N` rational is taken
  in, as `(1 + I)⁸ = 16`; when there is none, the logarithm of an algebraic number is refused.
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

/-- The algebraic keys of `e`, outermost and without repeats. -/
def keys (e : Expr) : List Expr := (e.nodes.filter isKey).eraseDups

/-- The candidate of a node: `π`, `exp c` and `log c` for constants `c`, and the radical
`a ^ (1/n)` for a power `exp(q · log a)` of a constant `a`. An algebraic key has none. -/
def candidate : Expr → Option Expr
  | .pi => some .pi
  | .exp (.mul (.rat q) (.log a)) => if a.hasX || a.isAlg then none else some (radicalKey a q.den)
  | .exp a => if a.hasX then none else some (.exp a)
  | .log a => if a.hasX then none else some (.log a)
  | _ => none

/-- The candidates in `e`, innermost first and without repeats. -/
def candidates (e : Expr) : List Expr := (e.nodes.filterMap candidate).eraseDups

/-- The exponent `q` and the base `a` of a radical `exp(q · log a)` of a constant `a` that is not an
algebraic number by its form. -/
def radical : Expr → Option (Expr × ℚ)
  | .exp (.mul (.rat q) (.log a)) => if a.hasX || a.isAlg then none else some (a, q)
  | _ => none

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

/-- The factor `(e^z)^q` of a term with coefficient `q`: `e^z` itself for an integer `q`, and
otherwise `exp(z / L)` to the power `q L` for an exponential, and `exp(z / d)` to the power `q d`
for a logarithm, with `d` the denominator of `q`. -/
def expFactor (L : ℕ) (p : Term Γ × ℚ) : Expr × ℤ :=
  if p.2.den = 1 then (p.1.w, p.2.num) else
  let d := if p.1.atom.isExp then L else p.2.den
  (.exp (Expr.scaleE (1 / d) p.1.z), (p.2 * d).num)

/-- The laws of an exponential `exp c` with `z = Σᵢ qᵢ zᵢ` over the terms `ps`:
`exp c = Πᵢ (e^{zᵢ})^{qᵢ}`, and `exp cᵢ = exp(cᵢ / L)^L` for each exponential with a fractional
`qᵢ`. A fractional `qᵢ` on a logarithm gives a radical. -/
def expLaws (c : Expr) (ps : List (Term Γ × ℚ)) : List (Expr × Expr) :=
  let L := commonDen (ps.map (·.2))
  (.exp c, Expr.prodPow (ps.map (expFactor L))) ::
    (ps.filter fun p => p.1.atom.isExp && p.2.den != 1).map fun p =>
      (p.1.atom, .pow (.exp (Expr.scaleE (1 / L) p.1.z)) L)

/-- An exponential atom `t` of coefficient `q ≠ 0` that divides the coefficient of every
logarithm, for solving the relation for `t` instead. -/
def swapTerm (ps : List (Term Γ × ℚ)) : Option (Term Γ × ℚ) :=
  ps.find? fun p => p.1.atom.isExp && p.2 != 0 &&
    ps.all fun p' => p'.1.atom.isExp || (p'.2 / p.2).den == 1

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
  if t.1.zK ≠ ratComb ps' ∨ ps'.any (fun p => (p.2 * commonDen (ps'.map (·.2))).den != 1) then none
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
      if z ≠ ratComb ps ∨ ps.any (fun p => (p.2 * commonDen (ps.map (·.2))).den != 1) then
        .refused "an unchecked relation of the constants"
      else if ps.any (fun p => !p.1.atom.isExp && p.2.den != 1) then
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
    let M := commonDen ((ts.zip qs).map (·.2))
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

/-- `π = −I log(−1)`, the law of `π` beside a constant that is not real by its form. -/
def piLaw : Expr × Expr := (.pi, .neg (.mul .I logNegOne))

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
  let rs := e.nodes.filterMap fun r => r.radical.map fun p => (r, p)
  rs.filterMap fun p =>
    let L := commonDen ((rs.filter fun s => s.2.1 = p.2.1).map (·.2.2))
    if p.2.2.den = L ∨ (p.2.2 * L : ℚ).den ≠ 1 then none else
    some (p.1, .powE (.radicalKey p.2.1 L) (p.2.2 * L : ℚ).num)

/-- A pass over the constants of `e`. The radicals of each constant are written in one. Then the
algebraic keys of `e`, after the laws of the radicals of rationals, are written in one, and one key,
when it is an algebraic integer and not rational, is the first algebraic constant. -/
def pass (e : Expr) : Pass :=
  let ls := indexLaws e
  if ls ≠ [] then .laws ls else
  match e.keys with
  | [] => passFrom .rat e.candidates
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
        passFrom (.ofAlgebraic k p h.2) e.candidates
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
