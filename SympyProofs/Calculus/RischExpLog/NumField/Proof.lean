module

public import SympyProofs.Calculus.RischExpLog.NumField.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The number field `ℚ[t]/(p)`: the quotient of Hex's polynomials over `ℚ` by equal remainders
modulo `p`, valued in Mathlib's `AdjoinRoot`. Its operations are those of the representatives,
and its laws those of `AdjoinRoot`, a field when `p` is irreducible, which is given as a `Fact`.
The inverse is computed from the remainder, so it does not depend on the representative.

A constant of a number field has one coordinate per power `1, t, …, t^{d−1}`: the coefficients of
the remainder (`canon`). A combination vanishes exactly when every coordinate does. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

namespace NumField

/-- `p` as a polynomial of Mathlib. -/
noncomputable def poly (p : DensePoly ℚ) : ℚ[X] := Bridge.toPolynomial p

/-- The class of a representative in `ℚ[X]/(p)`. -/
noncomputable def val (p r : DensePoly ℚ) : AdjoinRoot (poly p) :=
  AdjoinRoot.mk (poly p) (Bridge.toPolynomial r)

variable {p : DensePoly ℚ}

theorem val_add (r s : DensePoly ℚ) : val p (r + s) = val p r + val p s := by
  simp only [val, Bridge.toPolynomial_add, map_add]

theorem val_neg (r : DensePoly ℚ) : val p (-r) = -val p r := by
  simp only [val, Bridge.toPolynomial_neg, map_neg]

theorem val_sub (r s : DensePoly ℚ) : val p (r - s) = val p r - val p s := by
  simp only [val, Bridge.toPolynomial_sub, map_sub]

theorem val_mul (r s : DensePoly ℚ) : val p (r * s) = val p r * val p s := by
  simp only [val, Bridge.toPolynomial_mul, map_mul]

theorem val_C (c : ℚ) : val p (DensePoly.C c) = AdjoinRoot.of (poly p) c := by
  rw [val, Bridge.toPolynomial_C, AdjoinRoot.mk_C]

theorem val_zero : val p 0 = 0 := by
  rw [val, Bridge.toPolynomial_zero, map_zero]

theorem val_one : val p 1 = 1 := by
  rw [val, Bridge.toPolynomial_one, map_one]

theorem val_self : val p p = 0 := AdjoinRoot.mk_self

theorem val_mod (r : DensePoly ℚ) : val p (r % p) = val p r := by
  rw [val, val, Bridge.toPolynomial_mod, AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-(Bridge.toPolynomial r / Bridge.toPolynomial p), by unfold poly; ring⟩

theorem val_mulRep (r s : DensePoly ℚ) : val p (mulRep p r s) = val p r * val p s := by
  rw [mulRep, val_mod, val_mul]

theorem val_powRep (r : DensePoly ℚ) : ∀ k, val p (powRep p r k) = val p r ^ k
  | 0 => by rw [powRep, val_one, pow_zero]
  | k + 1 => by rw [powRep, val_mulRep, val_powRep r k, pow_succ]

/-- Two representatives stand for the same element exactly when their classes agree. -/
theorem sameValue_iff (r s : DensePoly ℚ) : sameValue p r s = true ↔ val p r = val p s := by
  rw [sameValue, beq_iff_eq]
  refine ⟨fun h => by rw [← val_mod r, h, val_mod], fun h => Bridge.toPolynomial_injective ?_⟩
  rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_mod]
  exact Polynomial.mod_eq_of_dvd_sub (AdjoinRoot.mk_eq_mk.mp h)

/-- A polynomial with one coefficient is the constant `c₀`, and `c₀ ≠ 0`. -/
theorem eq_C_of_size_eq_one {g : DensePoly ℚ} (h : g.size = 1) :
    g = DensePoly.C (g.coeff 0) ∧ g.coeff 0 ≠ 0 := by
  have hdeg : (Bridge.toPolynomial g).natDegree = 0 := by
    rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one, h]
  have hg : g = DensePoly.C (g.coeff 0) := Bridge.toPolynomial_injective (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Bridge.toPolynomial_C,
      Bridge.coeff_toPolynomial])
  refine ⟨hg, fun h0 => ?_⟩
  have h1 : g.size = 0 := by rw [hg, h0, DensePoly.size_C_zero]
  omega

/-- When the extended gcd of the remainder is a nonzero constant, `invRep` is an inverse. -/
theorem val_invRep_mul (r : DensePoly ℚ) (h : (DensePoly.xgcd (r % p) p).gcd.size = 1) :
    val p (invRep p r) * val p r = 1 := by
  obtain ⟨hg, hc⟩ := eq_C_of_size_eq_one h
  have hb := congrArg (AdjoinRoot.mk (poly p)) (Bridge.toPolynomial_xgcd_bezout_raw (r % p) p)
  simp only [map_add, map_mul] at hb
  change val p _ * val p (r % p) + val p _ * val p p = val p _ at hb
  rw [val_self, mul_zero, add_zero, val_mod, hg, val_C] at hb
  have hs : ((DensePoly.xgcd (r % p) p).gcd.size == 1) = true := beq_iff_eq.mpr h
  simp only [invRep, hs, ↓reduceIte]
  rw [val_mod, val_mul, val_C, mul_right_comm, hb, ← map_mul, mul_inv_cancel₀ hc, map_one]

/-- In the field `ℚ[X]/(p)`, a nonzero class has a constant extended gcd. -/
theorem xgcd_size [Fact (Irreducible (poly p))] (r : DensePoly ℚ) (hr : val p r ≠ 0) :
    (DensePoly.xgcd (r % p) p).gcd.size = 1 := by
  set g := (DensePoly.xgcd (r % p) p).gcd with hgdef
  have hassoc := Bridge.toPolynomial_xgcd_gcd_associated (r % p) p
  have hcop : IsCoprime (poly p) (Bridge.toPolynomial (r % p)) :=
    (Irreducible.coprime_iff_not_dvd Fact.out).mpr fun hd => hr (by
      rw [← val_mod]
      exact AdjoinRoot.mk_eq_zero.mpr hd)
  have hunit : IsUnit (EuclideanDomain.gcd (Bridge.toPolynomial (r % p))
      (Bridge.toPolynomial p)) := by
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_of_dvd_one ?_
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
  have hg : IsUnit (Bridge.toPolynomial g) := hassoc.symm.isUnit hunit
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hg
  rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at hdeg
  have hne : g.size ≠ 0 := fun h0 => by
    rw [(DensePoly.size_eq_zero_iff g).mp h0, Bridge.toPolynomial_zero] at hg
    exact not_isUnit_zero hg
  omega

/-- In the field `ℚ[X]/(p)`, `invRep` gives the inverse, and `0` at `0`. -/
theorem val_invRep [Fact (Irreducible (poly p))] (r : DensePoly ℚ) :
    val p (invRep p r) = (val p r)⁻¹ := by
  by_cases hr : val p r = 0
  · rw [hr, inv_zero]
    by_cases hs : (DensePoly.xgcd (r % p) p).gcd.size = 1
    · have h1 := val_invRep_mul r hs
      rw [hr, mul_zero] at h1
      exact absurd h1.symm one_ne_zero
    · have hs' : ((DensePoly.xgcd (r % p) p).gcd.size == 1) = false := by simpa using hs
      simp only [invRep, hs', Bool.false_eq_true, ↓reduceIte]
      exact val_zero
  · exact eq_inv_of_mul_eq_one_left (val_invRep_mul r (xgcd_size r hr))

/-- Equal remainders modulo `p`. -/
def setoid (p : DensePoly ℚ) : Setoid (DensePoly ℚ) where
  r r s := sameValue p r s = true
  iseqv := by
    refine ⟨fun r => (sameValue_iff r r).mpr rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · exact (sameValue_iff _ _).mpr ((sameValue_iff _ _).mp h).symm
    · exact (sameValue_iff _ _).mpr
        (((sameValue_iff _ _).mp h₁).trans ((sameValue_iff _ _).mp h₂))

end NumField

/-- The number field `ℚ[t]/(p)`, for an irreducible `p`: polynomials over `ℚ` modulo `p`. -/
def NumField (p : DensePoly ℚ) : Type := Quotient (NumField.setoid p)

namespace NumField

variable {p : DensePoly ℚ}

/-- The element a representative stands for. -/
def mk (r : DensePoly ℚ) : NumField p := Quotient.mk _ r

/-- Two representatives stand for the same element exactly when their classes agree. -/
theorem mk_eq_mk {r s : DensePoly ℚ} : (mk r : NumField p) = mk s ↔ val p r = val p s :=
  Quotient.eq.trans (sameValue_iff r s)

/-- The value in `ℚ[X]/(p)`. -/
noncomputable def toModel : NumField p → AdjoinRoot (poly p) :=
  Quotient.lift (val p) fun r s h => (sameValue_iff r s).mp h

@[simp] theorem toModel_mk (r : DensePoly ℚ) : toModel (mk r : NumField p) = val p r := rfl

theorem ind {motive : NumField p → Prop} (h : ∀ r, motive (mk r)) (x : NumField p) :
    motive x :=
  Quotient.inductionOn x h

theorem toModel_injective : Function.Injective (toModel (p := p)) := by
  intro x y h
  induction x using ind
  induction y using ind
  exact mk_eq_mk.mpr h

theorem toModel_surjective : Function.Surjective (toModel (p := p)) := by
  intro z
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  exact ⟨mk (Bridge.ofPolynomial f), by rw [toModel_mk, val, Bridge.toPolynomial_ofPolynomial]⟩

/-- Equality is decided by the remainders. -/
instance instDecidableEq : DecidableEq (NumField p) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun r s =>
    decidable_of_iff (sameValue p r s = true) ⟨fun h => Quotient.sound h, Quotient.exact⟩

theorem respects₁ {f : DensePoly ℚ → DensePoly ℚ}
    {g : AdjoinRoot (poly p) → AdjoinRoot (poly p)} (hf : ∀ r, val p (f r) = g (val p r)) :
    ∀ r r' : DensePoly ℚ, sameValue p r r' = true → sameValue p (f r) (f r') = true :=
  fun r r' h => (sameValue_iff _ _).mpr (by rw [hf, hf, (sameValue_iff r r').mp h])

theorem respects₂ {f : DensePoly ℚ → DensePoly ℚ → DensePoly ℚ}
    {g : AdjoinRoot (poly p) → AdjoinRoot (poly p) → AdjoinRoot (poly p)}
    (hf : ∀ r s, val p (f r s) = g (val p r) (val p s)) :
    ∀ r r' : DensePoly ℚ, sameValue p r r' = true → ∀ s s' : DensePoly ℚ,
      sameValue p s s' = true → sameValue p (f r s) (f r' s') = true := fun r r' hr s s' hs =>
  (sameValue_iff _ _).mpr (by rw [hf, hf, (sameValue_iff r r').mp hr, (sameValue_iff s s').mp hs])

/-- The sum. -/
def add : NumField p → NumField p → NumField p := Quotient.map₂ (· + ·) (respects₂ val_add)

/-- The product, reduced modulo `p`. -/
def mul : NumField p → NumField p → NumField p := Quotient.map₂ (mulRep p) (respects₂ val_mulRep)

/-- The negation. -/
def neg : NumField p → NumField p := Quotient.map (- ·) (respects₁ val_neg)

/-- The difference. -/
def sub : NumField p → NumField p → NumField p := Quotient.map₂ (· - ·) (respects₂ val_sub)

/-- The inverse, from the remainder of a representative; `0` is its own inverse. -/
def inv : NumField p → NumField p :=
  Quotient.map (invRep p) fun r s h => by
    have hrs : r % p = s % p := beq_iff_eq.mp h
    change sameValue p (invRep p r) (invRep p s) = true
    unfold invRep
    rw [hrs]
    exact (sameValue_iff _ _).mpr rfl

/-- The quotient; division by `0` gives `0`. -/
def div (x y : NumField p) : NumField p := mul x (inv y)

/-- The power with a natural exponent. -/
def npow (x : NumField p) (k : ℕ) : NumField p :=
  Quotient.map (powRep p · k)
    (respects₁ (g := fun y : AdjoinRoot (poly p) => y ^ k) fun r => val_powRep r k) x

/-- The power with an integer exponent. -/
def zpow (x : NumField p) : ℤ → NumField p
  | .ofNat k => npow x k
  | .negSucc k => npow (inv x) (k + 1)

/-- The rational number `q`. -/
def ofRat (q : ℚ) : NumField p := mk (DensePoly.C q)

/-- The integer `k`. -/
def ofInt (k : ℤ) : NumField p := ofRat k

/-- The nonnegative rational number `q`. -/
def ofNNRat (q : ℚ≥0) : NumField p := ofRat q

/-- The root `t` of `p`. -/
def root : NumField p := mk (DensePoly.monomial 1 1)

/-- The remainder modulo `p` of a representative: the coordinates in `1, t, …, t^{d−1}`. -/
def canon : NumField p → DensePoly ℚ := Quotient.lift (· % p) fun _ _ h => beq_iff_eq.mp h

@[simp] theorem toModel_addFn (x y : NumField p) : (add x y).toModel = x.toModel + y.toModel := by
  induction x using ind
  induction y using ind
  exact val_add _ _

@[simp] theorem toModel_mulFn (x y : NumField p) : (mul x y).toModel = x.toModel * y.toModel := by
  induction x using ind
  induction y using ind
  exact val_mulRep _ _

@[simp] theorem toModel_negFn (x : NumField p) : (neg x).toModel = -x.toModel := by
  induction x using ind
  exact val_neg _

@[simp] theorem toModel_subFn (x y : NumField p) : (sub x y).toModel = x.toModel - y.toModel := by
  induction x using ind
  induction y using ind
  exact val_sub _ _

@[simp] theorem toModel_npowFn (x : NumField p) (k : ℕ) : (npow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact val_powRep _ _

theorem toModel_ofRatFn (q : ℚ) : (ofRat q : NumField p).toModel = AdjoinRoot.of (poly p) q :=
  val_C q

@[simp] theorem toModel_ofIntFn (k : ℤ) : (ofInt k : NumField p).toModel = k := by
  rw [ofInt, toModel_ofRatFn, map_intCast]

theorem toModel_eq_val_canon (x : NumField p) : x.toModel = val p (canon x) := by
  induction x using ind with
  | h r => exact (val_mod r).symm

@[simp] theorem toModel_root : (root : NumField p).toModel = AdjoinRoot.root (poly p) := by
  rw [root, toModel_mk, val, Bridge.toPolynomial_monomial, Polynomial.monomial_one_one_eq_X,
    AdjoinRoot.mk_X]

section Field

variable [Fact (Irreducible (poly p))]

@[simp] theorem toModel_invFn (x : NumField p) : (inv x).toModel = x.toModel⁻¹ := by
  induction x using ind
  exact val_invRep _

@[simp] theorem toModel_divFn (x y : NumField p) : (div x y).toModel = x.toModel / y.toModel := by
  rw [div, toModel_mulFn, toModel_invFn, div_eq_mul_inv]

@[simp] theorem toModel_zpowFn (x : NumField p) (k : ℤ) : (zpow x k).toModel = x.toModel ^ k := by
  cases k with
  | ofNat k => exact (toModel_npowFn x k).trans (zpow_natCast _ _).symm
  | negSucc k => rw [zpow, toModel_npowFn, toModel_invFn, zpow_negSucc, inv_pow]

@[simp] theorem toModel_ofRatFn' (q : ℚ) : (ofRat q : NumField p).toModel = q := by
  rw [toModel_ofRatFn]
  simp

@[simp] theorem toModel_ofNNRatFn (q : ℚ≥0) : (ofNNRat q : NumField p).toModel = q := by
  rw [ofNNRat, toModel_ofRatFn]
  simp

/-- The field laws, transported from `ℚ[X]/(p)`. The instance below takes its operations from
the representatives and only its proofs from here. -/
@[instance_reducible] noncomputable def fieldLaws : Field (NumField p) :=
  letI : Zero (NumField p) := ⟨mk 0⟩
  letI : One (NumField p) := ⟨mk 1⟩
  letI : Add (NumField p) := ⟨add⟩
  letI : Mul (NumField p) := ⟨mul⟩
  letI : Neg (NumField p) := ⟨neg⟩
  letI : Sub (NumField p) := ⟨sub⟩
  letI : Inv (NumField p) := ⟨inv⟩
  letI : Div (NumField p) := ⟨div⟩
  letI : NatCast (NumField p) := ⟨fun k => ofInt k⟩
  letI : IntCast (NumField p) := ⟨ofInt⟩
  letI : NNRatCast (NumField p) := ⟨ofNNRat⟩
  letI : RatCast (NumField p) := ⟨ofRat⟩
  letI : SMul ℕ (NumField p) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℤ (NumField p) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℚ≥0 (NumField p) := ⟨fun q x => mul (ofNNRat q) x⟩
  letI : SMul ℚ (NumField p) := ⟨fun q x => mul (ofRat q) x⟩
  letI : Pow (NumField p) ℕ := ⟨npow⟩
  letI : Pow (NumField p) ℤ := ⟨zpow⟩
  Function.Injective.field toModel toModel_injective
    val_zero val_one toModel_addFn toModel_mulFn toModel_negFn toModel_subFn
    toModel_invFn toModel_divFn
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, nsmul_eq_mul, Int.cast_natCast])
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, zsmul_eq_mul])
    (fun q x => by
      change (mul (ofNNRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofNNRatFn, NNRat.smul_def])
    (fun q x => by
      change (mul (ofRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofRatFn', Rat.smul_def])
    toModel_npowFn toModel_zpowFn
    (fun k => by
      change (ofInt k).toModel = _
      rw [toModel_ofIntFn, Int.cast_natCast])
    toModel_ofIntFn toModel_ofNNRatFn toModel_ofRatFn'

/-- The number field: the arithmetic of the representatives, with the laws of `fieldLaws`. -/
instance instField : Field (NumField p) where
  zero := mk 0
  one := mk 1
  add := add
  mul := mul
  neg := neg
  sub := sub
  inv := inv
  div := div
  nsmul := fun k x => mul (ofInt k) x
  zsmul := fun k x => mul (ofInt k) x
  nnqsmul := fun q x => mul (ofNNRat q) x
  qsmul := fun q x => mul (ofRat q) x
  npow := fun k x => npow x k
  zpow := fun k x => zpow x k
  natCast := fun k => ofInt k
  intCast := ofInt
  nnratCast := ofNNRat
  ratCast := ofRat
  add_assoc := by let _ := fieldLaws (p := p); exact add_assoc
  zero_add := by let _ := fieldLaws (p := p); exact zero_add
  add_zero := by let _ := fieldLaws (p := p); exact add_zero
  nsmul_zero := by let _ := fieldLaws (p := p); exact AddMonoid.nsmul_zero
  nsmul_succ := by let _ := fieldLaws (p := p); exact AddMonoid.nsmul_succ
  add_comm := by let _ := fieldLaws (p := p); exact add_comm
  mul_assoc := by let _ := fieldLaws (p := p); exact mul_assoc
  one_mul := by let _ := fieldLaws (p := p); exact one_mul
  mul_one := by let _ := fieldLaws (p := p); exact mul_one
  npow_zero := by let _ := fieldLaws (p := p); exact Monoid.npow_zero
  npow_succ := by let _ := fieldLaws (p := p); exact Monoid.npow_succ
  zero_mul := by let _ := fieldLaws (p := p); exact zero_mul
  mul_zero := by let _ := fieldLaws (p := p); exact mul_zero
  left_distrib := by let _ := fieldLaws (p := p); exact left_distrib
  right_distrib := by let _ := fieldLaws (p := p); exact right_distrib
  natCast_zero := by let _ := fieldLaws (p := p); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by let _ := fieldLaws (p := p); exact AddMonoidWithOne.natCast_succ
  sub_eq_add_neg := by let _ := fieldLaws (p := p); exact SubNegMonoid.sub_eq_add_neg
  zsmul_zero' := by let _ := fieldLaws (p := p); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by let _ := fieldLaws (p := p); exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by let _ := fieldLaws (p := p); exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by let _ := fieldLaws (p := p); exact neg_add_cancel
  intCast_ofNat := by let _ := fieldLaws (p := p); exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by let _ := fieldLaws (p := p); exact AddGroupWithOne.intCast_negSucc
  mul_comm := by let _ := fieldLaws (p := p); exact mul_comm
  div_eq_mul_inv := by let _ := fieldLaws (p := p); exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by let _ := fieldLaws (p := p); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by let _ := fieldLaws (p := p); exact DivInvMonoid.zpow_succ'
  zpow_neg' := by let _ := fieldLaws (p := p); exact DivInvMonoid.zpow_neg'
  exists_pair_ne := by let _ := fieldLaws (p := p); exact exists_pair_ne _
  mul_inv_cancel := by let _ := fieldLaws (p := p); exact DivisionRing.mul_inv_cancel
  inv_zero := by let _ := fieldLaws (p := p); exact DivisionRing.inv_zero
  nnratCast_def := by let _ := fieldLaws (p := p); exact DivisionRing.nnratCast_def
  nnqsmul_def := by let _ := fieldLaws (p := p); exact DivisionRing.nnqsmul_def
  ratCast_def := by let _ := fieldLaws (p := p); exact DivisionRing.ratCast_def
  qsmul_def := by let _ := fieldLaws (p := p); exact DivisionRing.qsmul_def

/-- The value in `ℚ[X]/(p)` as a ring homomorphism. -/
noncomputable def toModelHom : NumField p →+* AdjoinRoot (poly p) where
  toFun := toModel
  map_zero' := val_zero
  map_one' := val_one
  map_add' := toModel_addFn
  map_mul' := toModel_mulFn

@[simp] theorem toModelHom_apply (x : NumField p) : toModelHom x = x.toModel := rfl

/-- The number field is `ℚ[X]/(p)`. -/
noncomputable def equiv : NumField p ≃+* AdjoinRoot (poly p) :=
  RingEquiv.ofBijective toModelHom ⟨toModel_injective, toModel_surjective⟩

instance : CharZero (NumField p) where
  cast_injective m n h := by
    have h' := congrArg toModel h
    change (ofRat ((m : ℤ) : ℚ)).toModel = (ofRat ((n : ℤ) : ℚ)).toModel at h'
    rw [toModel_ofRatFn, toModel_ofRatFn] at h'
    exact_mod_cast AdjoinRoot.coe_injective' h'

/-- The coefficients of the remainder at and above `deg p` are `0`. -/
theorem coeff_canon (x : NumField p) {i : ℕ} (hi : p.size - 1 ≤ i) : (canon x).coeff i = 0 := by
  induction x using ind with
  | h r =>
    change (r % p).coeff i = 0
    have hP : poly p ≠ 0 := (Fact.out : Irreducible (poly p)).ne_zero
    have hd : (poly p).natDegree = p.size - 1 := by
      rw [poly, Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    rw [← Bridge.coeff_toPolynomial, Bridge.toPolynomial_mod]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (Polynomial.degree_mod_lt _ hP) ?_
    rw [← poly, Polynomial.degree_eq_natDegree hP, hd]
    exact_mod_cast hi

/-- An integer combination of elements of the number field vanishes exactly when each of its
coordinates `0, …, d − 1` does. -/
theorem sum_eq_zero_iff (z : List ℤ) (as : List (NumField p)) :
    (List.zipWith (fun (a : ℤ) (c : NumField p) => (a : NumField p) * c) z as).sum = 0 ↔
      ∀ i < p.size - 1,
        (List.zipWith (fun (a : ℤ) (c : NumField p) => (a : ℚ) * (canon c).coeff i) z as).sum =
          0 := by
  set S := (List.zipWith (fun (a : ℤ) (c : NumField p) =>
    Polynomial.C (a : ℚ) * Bridge.toPolynomial (canon c)) z as).sum with hS
  have hval : toModelHom (List.zipWith (fun (a : ℤ) (c : NumField p) => (a : NumField p) * c)
      z as).sum = AdjoinRoot.mk (poly p) S := by
    rw [hS, map_list_sum, map_list_sum, List.map_zipWith, List.map_zipWith]
    congr 2
    funext a c
    rw [map_mul, map_mul, map_intCast, AdjoinRoot.mk_C, toModelHom_apply, toModel_eq_val_canon,
      val, ← map_intCast (AdjoinRoot.of (poly p))]
  have hcoeff : ∀ i, S.coeff i =
      (List.zipWith (fun (a : ℤ) (c : NumField p) => (a : ℚ) * (canon c).coeff i) z as).sum := by
    intro i
    rw [hS, ← Polynomial.lcoeff_apply, map_list_sum, List.map_zipWith]
    congr 2
    funext a c
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Bridge.coeff_toPolynomial]
  have hhigh : ∀ i, p.size - 1 ≤ i → S.coeff i = 0 := fun i hi => by
    rw [hcoeff]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_zipWith, coeff_canon _ hi, mul_zero]
  have hP : poly p ≠ 0 := (Fact.out : Irreducible (poly p)).ne_zero
  have hd : (poly p).natDegree = p.size - 1 := by
    rw [poly, Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
  rw [← map_eq_zero_iff toModelHom toModel_injective, hval, AdjoinRoot.mk_eq_zero]
  constructor
  · intro hdvd i hi
    rw [← hcoeff]
    by_contra hne
    have hS0 : S ≠ 0 := fun h0 => hne (by rw [h0, Polynomial.coeff_zero])
    have hlt : S.degree < (poly p).degree := by
      rw [Polynomial.degree_eq_natDegree hP, hd]
      exact (Polynomial.degree_lt_iff_coeff_zero S _).mpr hhigh
    exact absurd (Polynomial.degree_le_of_dvd hdvd hS0) (not_le.mpr hlt)
  · intro h
    have hS0 : S = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < p.size - 1
      · rw [hcoeff]
        exact h i hi
      · exact hhigh i (not_lt.mp hi)
    rw [hS0]
    exact dvd_zero _

end Field

theorem poly_gaussian : poly gaussian = X ^ 2 + 1 := by
  rw [poly, gaussian, Bridge.toPolynomial_ofCoeffs]
  simp [Finset.sum_range_succ]
  ring

/-- `t² + 1` is irreducible over `ℚ`, since `r² + 1 > 0`. -/
instance : Fact (Irreducible (poly gaussian)) := ⟨by
  rw [poly_gaussian]
  have hm : (X ^ 2 + 1 : ℚ[X]).Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [← C_1, Polynomial.natDegree_X_pow_add_C]
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega)
    (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  nlinarith [sq_nonneg r]⟩

end NumField

end SympyProofs.Calculus.RischExpLog
