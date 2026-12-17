module

public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.Step
public import SympyProofs.Calculus.RischExpLogDecide.Algebraic.Program
public import SympyProofs.Calculus.RischExpLogDecide.Interval.Program
public import SympyProofs.Calculus.RischExpLogDecide.Rewrite.Program
public import HexBerlekampZassenhausTheory.FactorSoundness
public import HexResultant

/-! The field of the constants of an integrand, `ℚ(γ₁, …, γₘ)(α)`, with each constant of the
integrand as a fraction.

* **Atoms.** The independent constants `γ₁, …, γₘ`, the newest first. A new atom is a new variable
  `0` (`ConstField.addAtom`).
* **The algebraic constant.** `α` is a root of a monic irreducible polynomial over
  `ℤ[γ₁, …, γₘ]`. Irreducibility is checked at integers for the `γ`s, over `ℤ`, where it implies
  irreducibility before (`Consts.ofCheck`).
* **Keys.** `I` and the radicals `a ^ (1/n)`, each with its value as a fraction in the `γ`s and
  `α`.
* **A new radical** `β = a ^ (1/n)` with `βⁿ = f` (`ConstField.addRadical`). With `b` the
  denominator of `f`, `b β` is integral, and `θ = b β + k α` for a small integer `k` is the new
  algebraic constant. Hex's subresultants of `p(s)` and `(t − k s)ⁿ − bⁿ f(s)` in `s` give the
  minimal polynomial of `θ` and `α` as a fraction in `θ`. Both are checked modulo `tⁿ − bⁿ f`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

/-! Consts from a polynomial: with a new independent constant, and from a check of
irreducibility. -/

namespace Consts

/-- Coefficients mapped by a function that is a ring homomorphism on Mathlib's polynomials. -/
theorem recursiveMap_map {m k : ℕ} (g : Poly m → Poly k)
    (φ : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin k) ℤ)
    (h : ∀ c, HexMvPolyTheory.toMvPolynomial (g c) = φ (HexMvPolyTheory.toMvPolynomial c))
    (p : DensePoly (Poly m)) :
    HexMvPolyTheory.recursiveMap (DensePoly.ofCoeffs (p.toArray.map g)) =
      (HexMvPolyTheory.recursiveMap p).map φ := by
  have h0 : g 0 = 0 := HexMvPolyTheory.toMvPolynomial_injective (by simp [h])
  ext i : 2
  rw [Bridge.recursiveMap_eq, Bridge.recursiveMap_eq, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, Bridge.coeff_toPolynomial_ofCoeffs_map _ h0]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply]
  rw [h]

/-- The constants with a new independent constant, the variable `0`. -/
def push (Γ : Consts) : Consts :=
  have h : HexMvPolyTheory.recursiveMap (DensePoly.ofCoeffs (Γ.p.toArray.map Poly.lift)) =
      (HexMvPolyTheory.recursiveMap Γ.p).map Poly.mvLift :=
    recursiveMap_map _ _ Poly.toMvPolynomial_lift _
  have hm : ((HexMvPolyTheory.recursiveMap Γ.p).map (Poly.mvLift (R := ℤ))).Monic := Γ.monic.map _
  { m := Γ.m + 1
    p := DensePoly.ofCoeffs (Γ.p.toArray.map Poly.lift)
    monic := h ▸ hm
    irreducible := h ▸ hm.irreducible_of_irreducible_map
      ((Polynomial.constantCoeff (R := MvPolynomial (Fin Γ.m) ℤ)).comp
        (MvPolynomial.finSuccEquiv ℤ Γ.m).toRingHom) _ (by
      rw [Polynomial.map_map, show ((Polynomial.constantCoeff).comp
          (MvPolynomial.finSuccEquiv ℤ Γ.m).toRingHom).comp Poly.mvLift = RingHom.id _ from
        RingHom.ext fun P => by
          change Polynomial.constantCoeff (MvPolynomial.finSuccEquiv ℤ Γ.m (Poly.mvLift P)) = P
          rw [Poly.finSuccEquiv_mvLift]
          simp, Polynomial.map_id]
      exact Γ.irreducible) }

/-- The integer at which `specialize` sets the variable `i`, at try `k`. -/
def specialPoint (k i : ℕ) : ℤ := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].getD (k + i) 41 : ℕ)

/-- A polynomial over `ℤ[γ₁, …, γₘ]` with integers for the `γ`s. -/
def specialize {m : ℕ} (k : ℕ) (p : DensePoly (Poly m)) : ZPoly :=
  DensePoly.ofCoeffs (p.toArray.map (MvPoly.eval fun i => specialPoint k i.val))

/-- Whether `p` is monic and irreducible at integers for the `γ`s, at one of a few tries. -/
def irreducibleCheck {m : ℕ} (p : DensePoly (Poly m)) : Bool :=
  p.leadingCoeff == 1 &&
    (List.range (if m = 0 then 1 else 6)).any fun k => (specialize k p).isIrreducible

theorem irreducibleCheck_spec {m : ℕ} {p : DensePoly (Poly m)} (h : irreducibleCheck p = true) :
    (HexMvPolyTheory.recursiveMap p).Monic ∧ Irreducible (HexMvPolyTheory.recursiveMap p) := by
  simp only [irreducibleCheck, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨hlc, k, -, hk⟩ := h
  have hm : (HexMvPolyTheory.recursiveMap p).Monic := by
    rw [Bridge.recursiveMap_eq, Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective
      (HexMvPolyTheory.equiv (cmp := lexArray)).injective, HexPolyTheory.leadingCoeff_toPolynomial,
      hlc, map_one]
  refine ⟨hm, hm.irreducible_of_irreducible_map
    (MvPolynomial.eval₂Hom (RingHom.id ℤ) fun i : Fin m => specialPoint k i.val) _ ?_⟩
  convert (ZPoly.Irreducible_iff_polynomialIrreducible _).mp ((ZPoly.isIrreducible_iff _).mp hk)
  ext i : 2
  rw [Bridge.recursiveMap_eq, Polynomial.coeff_map, Polynomial.coeff_map,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, HexMvPolyTheory.equiv_apply, ← K.eval_eq]
  exact (Bridge.coeff_toPolynomial_ofCoeffs_map _ (by rw [K.eval_eq]; simp) _ _).symm

/-- The constants of a polynomial that passes `irreducibleCheck`. -/
def ofCheck {m : ℕ} (p : DensePoly (Poly m)) (h : irreducibleCheck p = true) : Consts :=
  ⟨m, p, (irreducibleCheck_spec h).1, (irreducibleCheck_spec h).2⟩

end Consts

/-! The minimal polynomial of a radical over the constants. -/

/-- A polynomial in the independent constants among those in all the constants. -/
def embed {Γ : Consts} (c : Poly Γ.m) : Poly (Γ.vars 0) := Poly.ofLast (DensePoly.C c)

/-- `q(θ)` modulo `M`, for a polynomial `q` in the independent constants and a last variable. -/
def evalMod {Γ : Consts} (M θ : DensePoly (K Γ 0)) (q : Poly (Γ.m + 1)) : DensePoly (K Γ 0) :=
  (Poly.toLast q).toArray.foldr (fun c r => (r * θ + DensePoly.C (K.ofPoly (embed c))) % M) 0

/-- A fraction with `g` for `α`. -/
def substAlpha {Γ Γ' : Consts} (h : Γ.m = Γ'.m) (g : Frac Γ' 0) (a : Frac Γ 0) : Frac Γ' 0 :=
  let at' := fun q : Poly (Γ.vars 0) =>
    (Poly.toLast q).toArray.foldr
      (fun c r => (r.mul g).add ⟨embed (Γ := Γ') (Poly.cast h c), Poly.C 1⟩) Frac.zero
  (at' a.num).div (at' a.den)

/-- The minimal polynomial of `θ = β + k α`, for `βⁿ = G`, with two polynomials `u` and `v` in `θ`
for which `u(θ) α + v(θ) = 0`, from the subresultants of `p(s)` and `(t − k s)ⁿ − G(s)` in `s`.
When there is no algebraic constant, `α = 0`, it is `tⁿ − G`. -/
def radicalPoly (Γ : Consts) (n : ℕ) (k : ℤ) (G : Poly (Γ.vars 0)) :
    Option (DensePoly (Poly Γ.m) × Poly (Γ.m + 1) × Poly (Γ.m + 1)) :=
  if Γ.deg = 1 then
    some (DensePoly.monomial n 1 - DensePoly.C ((Poly.toLast G).coeff 0), Poly.C 1, 0)
  else
    letI : Div (Poly (Γ.m + 1)) := ⟨Poly.exactDiv _⟩
    let up := fun q : DensePoly (Poly Γ.m) =>
      (DensePoly.ofCoeffs (q.toArray.map fun c => Poly.ofLast (DensePoly.C c)) :
        DensePoly (Poly (Γ.m + 1)))
    let t : DensePoly (Poly (Γ.m + 1)) :=
      DensePoly.ofCoeffs #[Poly.X (Fin.last _), Poly.C (-k)]
    let S := DensePoly.subresultantChain (t ^ n - up (Poly.toLast G)) (up Γ.p)
    match S.find? fun e => e.size = 2, S.back? with
    | some e, some r =>
      let p := Poly.toLast (r.coeff 0)
      some (if p.leadingCoeff = 1 then p else -p, e.coeff 1, e.coeff 0)
    | _, _ => none

/-! Logarithmic derivatives of constants. -/

/-- `∂p/∂α · ∂q/∂γₜ − ∂p/∂γₜ · ∂q/∂α`: the derivative of `q` in `γₜ`, with `p(α) = 0`, times
`∂p/∂α`. It sends `p(α)` to `0`. -/
def jacobian {Γ : Consts} (t : Fin Γ.m) (q : Poly (Γ.vars 0)) : Poly (Γ.vars 0) :=
  MvPoly.derivative (Fin.last _) (Γ.poly 0) * MvPoly.derivative t.castSucc q -
    MvPoly.derivative t.castSucc (Γ.poly 0) * MvPoly.derivative (Fin.last _) q

/-- The logarithmic derivative of a constant in `γₜ`, times `∂p/∂α`. -/
def gammaLogDer {Γ : Consts} (t : Fin Γ.m) (a : Frac Γ 0) : K Γ 0 :=
  K.ofPoly (jacobian t a.num) / K.ofPoly a.num - K.ofPoly (jacobian t a.den) / K.ofPoly a.den

end SympyProofs.Calculus.RischExpLog

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

/-- A polynomial in the constants `es`, one for each variable, as an expression. -/
def polyExpr : {n : ℕ} → List Expr → Poly n → Expr
  | 0, _, p => .rat (p.const : ℤ)
  | _ + 1, es, p =>
    let q := p.toUni
    Expr.sumE ((List.range q.size).map fun i =>
      Expr.mulE (polyExpr es.tail (q.coeff i)) (Expr.powE (es.getD 0 (.rat 0)) i))

/-- Whether a polynomial in the constants `es` has an enclosure that does not hold `0`. -/
def polyNonzero {n : ℕ} (es : List Expr) (p : Poly n) : Bool :=
  Poly.isOne p || ((polyExpr es p).refine 0 Box.nonzero 64 7).isSome

/-- Whether a constant is a real number by its form: rationals, `π`, `+ - * /`, integer powers,
exponentials, and logarithms of numbers with an enclosure in the right half-plane. -/
def Expr.isReal : Expr → Bool
  | .rat _ | .pi => true
  | .add a b | .mul a b => a.isReal && b.isReal
  | .neg a | .inv a | .pow a _ | .exp a => a.isReal
  | .log a => a.isReal &&
    (a.refine 0 (fun B => B.re.pos || B.re.negative) 64 7).any fun B => B.re.pos
  | _ => false

/-- The field of the constants: the independent constants and the algebraic one as expressions, and
the values of the keys. -/
structure ConstField where
  /-- The field. -/
  Γ : Consts
  /-- The atoms, which are the independent constants, the newest first. -/
  A : List Expr
  /-- The algebraic constant, `0` when there is none. -/
  α : Expr
  /-- `I` and the radicals, with their values. -/
  keys : List (Expr × Frac Γ 0)

namespace ConstField

/-- The constants of the variables of the field, in order. -/
def names (C : ConstField) : List Expr := C.A ++ [C.α]

/-- `ℚ`. -/
def rat : ConstField := ⟨.free 0, [], .rat 0, []⟩

/-- `ℚ(α)` for one algebraic key `k`, a root of the monic irreducible `p`. -/
def ofAlgebraic (k : Expr) (p : Hex.DensePoly (Poly 0)) (h : Consts.irreducibleCheck p = true) :
    ConstField :=
  ⟨.ofCheck p h, [], k, [(k, ⟨Poly.X (Fin.last 0), Poly.C 1⟩)]⟩

/-- The field with the new atom `a`. -/
def addAtom (C : ConstField) (a : Expr) : ConstField :=
  ⟨C.Γ.push, a :: C.A, C.α, C.keys.map fun k => (k.1, ⟨Poly.lift k.2.num, Poly.lift k.2.den⟩)⟩

/-- The value of a key. -/
def find (C : ConstField) (e : Expr) : Option (Frac C.Γ 0) :=
  (C.keys.find? fun k => k.1 = e).map (·.2)

/-- The value of a constant that is not a sum, a product or a power: a key, a power of one, or an
atom. -/
def leaf (C : ConstField) (e : Expr) : Option (Frac C.Γ 0) :=
  match C.find e with
  | some v => some v
  | none =>
    let atom := (C.A.idxOf? e).map fun i => ⟨Poly.X (Fin.ofNat _ i), Poly.C 1⟩
    match e with
    | .exp (.mul (.rat q) (.log a)) =>
      match C.find (Expr.radicalKey a q.den) with
      | some v => some (v.zpow q.num)
      | none => atom
    | _ => atom

/-- A constant as a fraction in the constants of the field; `none` for an inverse of `0`, and for
`x` and an `I`, exponential, logarithm or `π` that is neither an atom nor a key. -/
def constF (C : ConstField) : Expr → Option (Frac C.Γ 0)
  | .rat q => some (.ofRat q)
  | .add a b => do return (← C.constF a).add (← C.constF b)
  | .mul a b => do return (← C.constF a).mul (← C.constF b)
  | .neg a => do return (← C.constF a).neg
  | .inv a => do
    let v ← C.constF a
    if K.mk v = 0 then none else some v.inv
  | .pow a k => do
    let v ← C.constF a
    if K.mk v = 0 ∧ k < 0 then none else some (v.zpow k)
  | e => C.leaf e

/-- A constant as an element of the field. -/
def constK (C : ConstField) (e : Expr) : Option (K C.Γ 0) := (C.constF e).map K.mk

/-! A new radical. -/

section Radical

open Hex

/-- The field `C` with the radical `key = a ^ (1/n)`, where `f` is the value of `a` and `b`
its denominator, for the algebraic constant `θ = b · key + k α`. The minimal polynomial of `θ` and
the value of `α` are checked modulo `tⁿ − bⁿ f`, and all the denominators by enclosures. -/
def withRadical (C : ConstField) (key : Expr) (n : ℕ) (f : Frac C.Γ 0)
    (b : RischExpLog.Poly C.Γ.m) (k : ℤ) : Option ConstField :=
  let G := C.Γ.reduce (f.num * embed b ^ (n - 1))
  match radicalPoly C.Γ n k G with
  | none => none
  | some (p, u, v) =>
    if h : Consts.irreducibleCheck p = true then
      let Γ' := Consts.ofCheck p h
      let g : Frac Γ' 0 :=
        (Frac.ofPoly (Γ := Γ') (n := 0) (-v)).div (Frac.ofPoly (Γ := Γ') (n := 0) u)
      let M : DensePoly (K C.Γ 0) := DensePoly.monomial n 1 - DensePoly.C (K.ofPoly G)
      let θ : DensePoly (K C.Γ 0) := DensePoly.ofCoeffs #[(k : K C.Γ 0) * K.alpha, 1]
      let β : Frac Γ' 0 := ((Frac.ofPoly (Poly.X (Fin.last _))).sub ((Frac.ofInt k).mul g)).div
        (Frac.ofPoly (embed b))
      let C' : ConstField := ⟨Γ', C.A,
        Expr.addE (Expr.mulE (polyExpr C.A b) key) (Expr.scaleE k C.α),
        (key, β) :: C.keys.map fun q => (q.1, substAlpha (Γ := C.Γ) rfl g q.2)⟩
      let num : DensePoly (K C.Γ 0) := evalMod M θ g.num
      let den : DensePoly (K C.Γ 0) := evalMod M θ g.den
      let root : DensePoly (K C.Γ 0) := evalMod M θ (Poly.ofLast p)
      let value : DensePoly (K C.Γ 0) := (num - DensePoly.C K.alpha * den) % M
      if root.size = 0 ∧ value.size = 0 ∧ polyNonzero C.A b = true ∧
          polyNonzero C'.names g.den = true ∧
          (C'.keys.all fun q => polyNonzero C'.names q.2.den) = true then some C' else none
    else none

/-- The field with the radical `a ^ (1/n)`, for `f` the value of `a`; `none` when it is not
independent of the others. -/
def addRadical (C : ConstField) (a : Expr) (n : ℕ) (f : Frac C.Γ 0) : Option ConstField :=
  let key := Expr.radicalKey a n
  if n = 1 then
    if polyNonzero C.names f.den then some ⟨C.Γ, C.A, C.α, (key, f) :: C.keys⟩ else none else
  if Poly.degLast f.den ≠ 0 then none else
  (if C.Γ.deg = 1 then [0] else [1, -1, 2, -2, 3]).findSome?
    (C.withRadical key n f ((Poly.toLast f.den).coeff 0))

end Radical

end ConstField

end SympyProofs.Calculus.RischExpLogDecide
