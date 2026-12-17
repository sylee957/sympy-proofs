module

public import SympyProofs.Calculus.RischExpLog.Proofs.Derivation
public import SympyProofs.Calculus.RischExpLog.Proofs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.Step
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The values of the elements of `K Γ n` at complex numbers for its variables.

* **`HasValue v x z`**: `x` is a fraction of polynomials with the value `z` at `v`, where the
  denominator is not `0` and `v` sends `α` to a root of its polynomial. The value is unique and
  keeps the arithmetic, with no independence of the numbers `v`.
* **Independent values** (`IndepAt`). When only the polynomials that are `0` in `K Γ n` are `0` at
  `v`, evaluation is an embedding `K Γ n → ℂ` that gives every element its value (`K.evalAt`,
  `HasValue.evalAt`). Algebraically independent numbers for the `γ`s and a root for `α` are
  independent values (`indepAt_of_algebraicIndependent`): a polynomial with the root `α` over
  `ℤ[γ]` is a multiple of the minimal polynomial.
* **Polynomials.** `mvK` sends Mathlib's polynomials over `ℤ` into `K`, with `Xᵢ` the generator
  `i`, and `K.ofPoly p` is `mvK` of `p` in Mathlib's terms (`mvK_toMv`).
* **Constants.** `K.ofBase` keeps values, at a point whose last variables are the point below
  (`HasValue.ofBase`).
* **Derivatives** (`HasValue.hasDerivAt`). Along a path `γ` of points, with derivative `γ'`, let
  the derivative `K.der v (gen i)` of each generator have the value `γ' i` at `γ t`. If `y` has
  the value `φ s` at `γ s` for every `s` near `t`, then `K.der v y` has the value `φ' t`: the
  chain rule on polynomials, and the quotient rule. An element with a value at `γ t` has values
  near `t`, so its value `valueAt` along the path has the value of `K.der v y` as its derivative
  (`HasValue.hasDerivAt_valueAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

section Polynomials

variable {m : ℕ}

/-- The value of a polynomial at a point `v`, through Mathlib's polynomials. -/
noncomputable def polyAt (v : Fin m → ℂ) (p : RischExpLog.Poly m) : ℂ :=
  MvPolynomial.aeval v (HexMvPolyTheory.toMvPolynomial p)

variable {v : Fin m → ℂ}

@[simp] theorem polyAt_zero : polyAt v 0 = 0 := by simp [polyAt]

@[simp] theorem polyAt_add (p q : RischExpLog.Poly m) :
    polyAt v (p + q) = polyAt v p + polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_mul (p q : RischExpLog.Poly m) :
    polyAt v (p * q) = polyAt v p * polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_C (k : ℤ) : polyAt v (Poly.C k) = k := by simp [polyAt, Poly.C]

@[simp] theorem polyAt_X (i : Fin m) : polyAt v (Poly.X i) = v i := by simp [polyAt, Poly.X]

theorem polyAt_intCast (k : ℤ) : polyAt v (k : RischExpLog.Poly m) = k := by simp [polyAt]

variable (v) in
/-- `polyAt` as a ring homomorphism. -/
noncomputable def polyAtHom : RischExpLog.Poly m →+* ℂ where
  toFun := polyAt v
  map_one' := by simpa using polyAt_intCast (v := v) 1
  map_mul' := polyAt_mul
  map_zero' := polyAt_zero
  map_add' := polyAt_add

@[simp] theorem polyAtHom_apply (p : RischExpLog.Poly m) : polyAtHom v p = polyAt v p := rfl

@[simp] theorem polyAt_pow (p : RischExpLog.Poly m) (k : ℕ) :
    polyAt v (p ^ k) = polyAt v p ^ k :=
  map_pow (polyAtHom v) p k

theorem aeval_mvLift (v : Fin (m + 1) → ℂ) (q : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v (Poly.mvLift q) = MvPolynomial.aeval (Fin.tail v) q := by
  have h : (MvPolynomial.aeval v).toRingHom.comp (Poly.mvLift (R := ℤ) (n := m)) =
      (MvPolynomial.aeval (Fin.tail v)).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (fun i => ?_)
    simp [Poly.mvLift_X, Fin.tail]
  exact RingHom.congr_fun h q

/-- A lifted polynomial has, at a point, the value of the polynomial at the point without its
first coordinate. -/
theorem polyAt_lift (v : Fin (m + 1) → ℂ) (p : RischExpLog.Poly m) :
    polyAt v (Poly.lift p) = polyAt (Fin.tail v) p := by
  rw [polyAt, Poly.toMvPolynomial_lift, aeval_mvLift, polyAt]

/-- The value of a polynomial by its last variable. -/
theorem polyAt_last (v : Fin (m + 1) → ℂ) (p : RischExpLog.Poly (m + 1)) :
    polyAt v p = (toPolynomial (Poly.toLast p)).eval₂ (polyAtHom fun i => v i.castSucc)
      (v (Fin.last m)) := by
  have hv : v = Fin.lastCases (v (Fin.last m)) fun i => v i.castSucc := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [polyAt, MvPolynomial.aeval_def, algebraMap_int_eq, ← MvPolynomial.coe_eval₂Hom]
  conv_lhs => rw [hv]
  rw [K.eval₂_lastCases, Poly.lastEquiv_toMvPolynomial, Bridge.recursiveMap_eq,
    Polynomial.eval₂_map]
  congr 1
  ext q
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, polyAtHom_apply, polyAt, MvPolynomial.aeval_def,
    algebraMap_int_eq, MvPolynomial.coe_eval₂Hom]

theorem aeval_mem_adjoin (P : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v P ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

/-- The value of a polynomial at real numbers is real. -/
theorem polyAt_im (hv : ∀ i, (v i).im = 0) (p : RischExpLog.Poly m) : (polyAt v p).im = 0 := by
  unfold polyAt
  induction HexMvPolyTheory.toMvPolynomial p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Complex.add_im, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, Complex.mul_im, hp, hv i]; simp

end Polynomials

section Values

variable {Γ : Consts} {n : ℕ}

/-- `v` sends `α` to a root of its polynomial over the values of the `γ`s. -/
def AlphaAt (Γ : Consts) {n : ℕ} (v : Fin (Γ.vars n) → ℂ) : Prop := polyAt v (Γ.poly n) = 0

/-- A new generator does not change what a point does with `α`. -/
theorem alphaAt_succ {v : Fin (Γ.vars (n + 1)) → ℂ} :
    AlphaAt Γ (n := n + 1) v ↔ AlphaAt Γ (n := n) (Fin.tail v) := by
  rw [AlphaAt, AlphaAt, ← polyAt_lift]
  rfl

/-- At the constants, `v` sends `α` to a root of `p` over the values of the `γ`s. -/
theorem alphaAt_zero_iff {v : Fin (Γ.vars 0) → ℂ} : AlphaAt Γ (n := 0) v ↔
    (toPolynomial Γ.p).eval₂ (polyAtHom fun i : Fin Γ.m => v i.castSucc)
      (v (Fin.last Γ.m)) = 0 := by
  rw [AlphaAt, polyAt_last]
  exact (congrArg (fun q => Polynomial.eval₂ _ _ (toPolynomial q) = 0)
    (Poly.toLast_ofLast Γ.p)).to_iff

variable {v : Fin (Γ.vars n) → ℂ}

/-- Evaluation at `v` on the representatives. -/
noncomputable def evalRep (hv : AlphaAt Γ v) : RepRing Γ n →+* ℂ :=
  RepRing.eval (MvPolynomial.aeval v).toRingHom hv

theorem evalRep_val (hv : AlphaAt Γ v) (p : RischExpLog.Poly (Γ.vars n)) :
    evalRep hv (p.val Γ) = polyAt v p :=
  RepRing.eval_mk _ _ _

/-- At a point that sends `α` to a root, two polynomials with the same value in `RepRing` have
the same value. -/
theorem polyAt_eq_of_val_eq (hv : AlphaAt Γ v) {p q : RischExpLog.Poly (Γ.vars n)}
    (h : p.val Γ = q.val Γ) : polyAt v p = polyAt v q := by
  rw [← evalRep_val hv, ← evalRep_val hv, h]

theorem ofPoly_ne_zero (hv : AlphaAt Γ v) {q : RischExpLog.Poly (Γ.vars n)}
    (h : polyAt v q ≠ 0) : K.ofPoly (Γ := Γ) q ≠ 0 := by
  intro h0
  rw [K.ofPoly_eq_zero] at h0
  exact h (by rw [polyAt_eq_of_val_eq hv (h0.trans (Poly.val_zero (Γ := Γ)).symm), polyAt_zero])

variable (v) in
/-- `x` has the value `z` at `v`, a point that sends `α` to a root: it is a fraction `p / q` of
polynomials with `q(v) ≠ 0`, and `z = p(v) / q(v)`. -/
def HasValue (x : K Γ n) (z : ℂ) : Prop :=
  AlphaAt Γ v ∧ ∃ p q : RischExpLog.Poly (Γ.vars n),
    polyAt v q ≠ 0 ∧ x = K.ofPoly p / K.ofPoly q ∧ z = polyAt v p / polyAt v q

variable (v) in
open Classical in
/-- The value of `x` at `v`, when it has one, and `0` otherwise. -/
noncomputable def valueAt (x : K Γ n) : ℂ := if h : ∃ z, HasValue v x z then h.choose else 0

variable {x y : K Γ n} {z w : ℂ}

/-- A point at which an element has a value sends `α` to a root. -/
theorem HasValue.alphaAt (h : HasValue v x z) : AlphaAt Γ v := h.1

/-- **The value of an element of `K`.** Any two fractions with denominators that are nonzero at
`v` give the same value, since `v` sends `α` to a root. -/
theorem HasValue.unique (hz : HasValue v x z) (hw : HasValue v x w) : z = w := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := hz
  obtain ⟨-, p', q', hq', he, rfl⟩ := hw
  rw [div_eq_div_iff (ofPoly_ne_zero hv hq) (ofPoly_ne_zero hv hq'), ← K.ofPoly_mul,
    ← K.ofPoly_mul, K.ofPoly_eq_ofPoly] at he
  have h := polyAt_eq_of_val_eq hv he
  rw [polyAt_mul, polyAt_mul] at h
  rw [div_eq_div_iff hq hq', h]

theorem HasValue.valueAt_eq (h : HasValue v x z) : valueAt v x = z := by
  unfold valueAt
  split
  next h' => exact h'.choose_spec.unique h
  next h' => exact absurd ⟨z, h⟩ h'

theorem HasValue.congr (h : HasValue v x z) (hz : z = w) : HasValue v x w := hz ▸ h

theorem hasValue_ofPoly (hv : AlphaAt Γ v) (p : RischExpLog.Poly (Γ.vars n)) :
    HasValue v (K.ofPoly p) (polyAt v p) :=
  ⟨hv, p, Poly.C 1, by simp, by rw [K.ofPoly_C_one, div_one], by simp⟩

/-- A fraction has the value of its parts where its denominator is not `0`. -/
theorem hasValue_mk (hv : AlphaAt Γ v) {a : Frac Γ n} (ha : polyAt v a.den ≠ 0) :
    HasValue v (K.mk a) (polyAt v a.num / polyAt v a.den) :=
  ⟨hv, a.num, a.den, ha, K.mk_eq_div a, rfl⟩

theorem hasValue_gen (hv : AlphaAt Γ v) (i : Fin (Γ.vars n)) : HasValue v (K.gen i) (v i) := by
  rw [K.gen_eq_ofPoly]
  exact (hasValue_ofPoly hv (Poly.X i)).congr (polyAt_X i)

theorem hasValue_intCast (hv : AlphaAt Γ v) (k : ℤ) : HasValue v (k : K Γ n) k := by
  have h := hasValue_ofPoly hv (k : RischExpLog.Poly (Γ.vars n))
  rwa [polyAt_intCast, ← K.ofPolyHom_apply, map_intCast] at h

theorem hasValue_natCast (hv : AlphaAt Γ v) (k : ℕ) : HasValue v (k : K Γ n) k := by
  simpa using hasValue_intCast hv (k : ℤ)

theorem hasValue_zero (hv : AlphaAt Γ v) : HasValue v (0 : K Γ n) 0 := by
  simpa using hasValue_intCast hv 0

theorem hasValue_one (hv : AlphaAt Γ v) : HasValue v (1 : K Γ n) 1 := by
  simpa using hasValue_intCast hv 1

variable (v) in
/-- The value of `0` is `0`, also at a point that does not send `α` to a root. -/
theorem valueAt_zero : valueAt v (0 : K Γ n) = 0 := by
  by_cases hv : AlphaAt Γ v
  · exact (hasValue_zero hv).valueAt_eq
  · unfold valueAt
    split
    next h => exact absurd h.choose_spec.alphaAt hv
    next => rfl

theorem HasValue.add (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x + y) (z + w) := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨-, p', q', hq', rfl, rfl⟩ := hy
  refine ⟨hv, p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', ?_, ?_⟩
  · rw [K.ofPoly_add, K.ofPoly_mul, K.ofPoly_mul, K.ofPoly_mul,
      div_add_div _ _ (ofPoly_ne_zero hv hq) (ofPoly_ne_zero hv hq')]
  · rw [polyAt_add, polyAt_mul, polyAt_mul, polyAt_mul, div_add_div _ _ hq hq']

theorem HasValue.mul (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x * y) (z * w) := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨-, p', q', hq', rfl, rfl⟩ := hy
  refine ⟨hv, p * p', q * q', by simpa using mul_ne_zero hq hq', ?_, ?_⟩
  · rw [K.ofPoly_mul, K.ofPoly_mul, div_mul_div_comm]
  · rw [polyAt_mul, polyAt_mul, div_mul_div_comm]

theorem HasValue.neg (hx : HasValue v x z) : HasValue v (-x) (-z) := by
  simpa using (hasValue_intCast hx.alphaAt (-1)).mul hx

theorem HasValue.sub (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x - y) (z - w) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem HasValue.inv (hx : HasValue v x z) (hz : z ≠ 0) : HasValue v x⁻¹ z⁻¹ := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := hx
  have hp : polyAt v p ≠ 0 := fun h => hz (by rw [h, zero_div])
  exact ⟨hv, q, p, hp, inv_div _ _, inv_div _ _⟩

theorem HasValue.div (hx : HasValue v x z) (hy : HasValue v y w) (hw : w ≠ 0) :
    HasValue v (x / y) (z / w) := by
  simpa [div_eq_mul_inv] using hx.mul (hy.inv hw)

theorem HasValue.pow (hx : HasValue v x z) : ∀ k : ℕ, HasValue v (x ^ k) (z ^ k)
  | 0 => by simpa using hasValue_one hx.alphaAt
  | k + 1 => by simpa [pow_succ] using (hx.pow k).mul hx

theorem HasValue.zpow (hx : HasValue v x z) (k : ℤ) (hk : k < 0 → z ≠ 0) :
    HasValue v (x ^ k) (z ^ k) := by
  cases k with
  | ofNat k => simpa using hx.pow k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact (hx.pow (k + 1)).inv (pow_ne_zero _ (hk (Int.negSucc_lt_zero k)))

theorem hasValue_ratCast (hv : AlphaAt Γ v) (q : ℚ) : HasValue v (q : K Γ n) (q : ℂ) := by
  have h := (hasValue_intCast hv q.num).div (hasValue_natCast hv q.den)
    (by exact_mod_cast q.den_ne_zero)
  rw [← Rat.cast_def, ← Rat.cast_def] at h
  exact h

theorem HasValue.list_sum (hv : AlphaAt Γ v) {ι : Type} {l : List ι} {f : ι → K Γ n}
    {g : ι → ℂ} (h : ∀ i ∈ l, HasValue v (f i) (g i)) :
    HasValue v (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using hasValue_zero hv
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem HasValue.list_prod (hv : AlphaAt Γ v) {ι : Type} {l : List ι} {f : ι → K Γ n}
    {g : ι → ℂ} (h : ∀ i ∈ l, HasValue v (f i) (g i)) :
    HasValue v (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using hasValue_one hv
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- An element below a new generator keeps its value. -/
theorem HasValue.lift {v : Fin (Γ.vars (n + 1)) → ℂ} (h : HasValue (Fin.tail v) x z) :
    HasValue (n := n + 1) v (K.lift x) z := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := h
  have hl : ∀ r : RischExpLog.Poly (Γ.vars n),
      K.lift (K.ofPoly r : K Γ n) = K.ofPoly (n := n + 1) (Poly.lift r) := fun r =>
    K.toModel_injective (by
      rw [K.toModel_lift, K.toModel_ofPoly, K.toModel_ofPoly]; exact (Poly.toModel_lift r).symm)
  refine ⟨alphaAt_succ.2 hv, Poly.lift p, Poly.lift q,
    (polyAt_lift (m := Γ.vars n) v q).symm ▸ hq, ?_, ?_⟩
  · rw [← K.liftHom_apply, map_div₀, K.liftHom_apply, K.liftHom_apply, hl, hl]
  · exact congrArg₂ _ (polyAt_lift (m := Γ.vars n) v p).symm
      (polyAt_lift (m := Γ.vars n) v q).symm

/-- A value at `v` lies in `ℚ(v)`. -/
theorem HasValue.mem_adjoin (h : HasValue v x z) :
    z ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  obtain ⟨-, p, q, -, -, rfl⟩ := h
  exact div_mem (aeval_mem_adjoin _) (aeval_mem_adjoin _)

end Values

section Independent

variable {Γ : Consts} {n : ℕ} {v : Fin (Γ.vars n) → ℂ}

variable (Γ v) in
/-- `v` sends `α` to a root, and only the polynomials that are `0` in `K` have the value `0` at
`v`. -/
structure IndepAt : Prop where
  alpha : AlphaAt Γ v
  inj : ∀ p : RischExpLog.Poly (Γ.vars n), polyAt v p = 0 → p.val Γ = 0

theorem IndepAt.eval_injective (h : IndepAt Γ v) : Function.Injective (evalRep h.alpha) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨p, rfl⟩ := Poly.val_surjective x
  exact h.inj p ((evalRep_val h.alpha p).symm.trans hx)

/-- **Evaluation on `K Γ n`** at independent values: `K Γ n` is the field of fractions of its
representatives, on which evaluation at `v` is injective. -/
noncomputable def K.evalAt (hv : IndepAt Γ v) : K Γ n →+* ℂ :=
  (IsFractionRing.lift (A := RepRing Γ n) (K := KModel Γ n) hv.eval_injective).comp
    K.equiv.toRingHom

theorem K.evalAt_ofPoly (hv : IndepAt Γ v) (p : RischExpLog.Poly (Γ.vars n)) :
    K.evalAt hv (K.ofPoly p) = polyAt v p := by
  rw [K.evalAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    K.equiv_apply, K.toModel_ofPoly, Poly.toModel, ← evalRep_val hv.alpha]
  exact IsFractionRing.lift_algebraMap _ _

/-- An element with a value at `v` evaluates to it. -/
theorem HasValue.evalAt (hv : IndepAt Γ v) {x : K Γ n} {z : ℂ} (h : HasValue v x z) :
    K.evalAt hv x = z := by
  obtain ⟨-, p, q, -, rfl, rfl⟩ := h
  rw [map_div₀, K.evalAt_ofPoly, K.evalAt_ofPoly]

theorem K.evalAt_gen (hv : IndepAt Γ v) (i : Fin (Γ.vars n)) :
    K.evalAt hv (K.gen i) = v i :=
  (hasValue_gen hv.alpha i).evalAt hv

/-- At independent real numbers, evaluation is real, so it never gives `i`. -/
theorem K.evalAt_ne_I_of_real (hv : IndepAt Γ v) (hr : ∀ i, (v i).im = 0) (x : K Γ n) :
    K.evalAt hv x ≠ Complex.I := by
  induction x using K.ind with | h a =>
  intro h
  rw [K.mk_eq_div, map_div₀, K.evalAt_ofPoly, K.evalAt_ofPoly] at h
  have := congrArg Complex.im h
  rw [Complex.div_im, polyAt_im hr, polyAt_im hr] at this
  simp at this

/-- **Independent values.** Algebraically independent numbers for `γ₁, …, γₘ` and a root of `p`
over them for `α`: a polynomial over `ℤ[γ]` with the root `α` is a multiple of `p`, the minimal
polynomial of `α`. -/
theorem indepAt_of_algebraicIndependent {v : Fin (Γ.vars 0) → ℂ} (ha : AlphaAt Γ (n := 0) v)
    (hi : AlgebraicIndependent ℚ fun i : Fin Γ.m => v i.castSucc) :
    IndepAt Γ (n := 0) v where
  alpha := ha
  inj p hp := by
    set w : Fin Γ.m → ℂ := fun i => v i.castSucc
    have hinj : Function.Injective (MvPolynomial.aeval (R := ℤ) w) :=
      hi.restrictScalars (R := ℤ) Int.cast_injective
    let _ : Algebra (MvPolynomial (Fin Γ.m) ℤ) ℂ := (MvPolynomial.aeval (R := ℤ) w).toAlgebra
    have halg : algebraMap (MvPolynomial (Fin Γ.m) ℤ) ℂ = (MvPolynomial.aeval (R := ℤ) w) := rfl
    have : FaithfulSMul (MvPolynomial (Fin Γ.m) ℤ) ℂ :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    have key : ∀ q : RischExpLog.Poly (Γ.m + 1), polyAt v q = Polynomial.aeval (v (Fin.last Γ.m))
        (HexMvPolyTheory.recursiveMap (Poly.toLast q)) := fun q => by
      rw [polyAt_last, Bridge.recursiveMap_eq, Polynomial.aeval_def, Polynomial.eval₂_map, halg]
      congr 1
      ext c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        HexMvPolyTheory.equiv_apply, polyAtHom_apply]
      rfl
    have hroot : Polynomial.aeval (v (Fin.last Γ.m)) (HexMvPolyTheory.recursiveMap Γ.p) = 0 := by
      rw [← ha, key]
      exact congrArg (fun q => Polynomial.aeval _ (HexMvPolyTheory.recursiveMap q))
        (Poly.toLast_ofLast Γ.p).symm
    have hint : IsIntegral (MvPolynomial (Fin Γ.m) ℤ) (v (Fin.last Γ.m)) :=
      ⟨_, Γ.monic, hroot⟩
    have hmin : minpoly (MvPolynomial (Fin Γ.m) ℤ) (v (Fin.last Γ.m)) =
        HexMvPolyTheory.recursiveMap Γ.p :=
      Polynomial.eq_of_monic_of_associated (minpoly.monic hint) Γ.monic
        ((minpoly.irreducible hint).associated_of_dvd Γ.irreducible
          (minpoly.isIntegrallyClosed_dvd hint hroot))
    rw [key] at hp
    have hdvd := minpoly.isIntegrallyClosed_dvd hint hp
    rw [hmin, ← Poly.lastEquiv_toMvPolynomial, ← Γ.lastEquiv_mv_zero] at hdvd
    exact RepRing.mk_eq_zero.2 ((map_dvd_iff (lastEquiv ℤ)).1 hdvd)

end Independent

section Derivatives

open Filter Topology

variable {Γ : Consts}

section Maps

variable {n : ℕ}

/-- Mathlib's polynomials over `ℤ` in `K Γ n`, with `Xᵢ` the generator `i`. -/
noncomputable def mvK : MvPolynomial (Fin (Γ.vars n)) ℤ →+* K Γ n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (K Γ n)) K.gen

theorem mvK_X (i : Fin (Γ.vars n)) : mvK (MvPolynomial.X i) = (K.gen i : K Γ n) := by
  simp [mvK]

/-- `K.ofPoly p` is `mvK` of `p` in Mathlib's terms. -/
theorem mvK_toMv (p : RischExpLog.Poly (Γ.vars n)) :
    mvK (HexMvPolyTheory.toMvPolynomial p) = K.ofPoly p := by
  suffices h : ∀ P : MvPolynomial (Fin (Γ.vars n)) ℤ, ∀ p : RischExpLog.Poly (Γ.vars n),
      HexMvPolyTheory.toMvPolynomial p = P → mvK P = K.ofPoly p from h _ p rfl
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro p hp
    have : p = (c : RischExpLog.Poly (Γ.vars n)) :=
      HexMvPolyTheory.toMvPolynomial_injective (by simp [hp])
    subst this
    rw [← K.ofPolyHom_apply, map_intCast]
    simp [mvK]
  | add P Q hP hQ =>
    intro p hp
    obtain ⟨p₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
    obtain ⟨q₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) Q
    have : p = p₁ + q₁ := HexMvPolyTheory.toMvPolynomial_injective (by simp [hp])
    subst this
    rw [map_add, hP p₁ rfl, hQ q₁ rfl, K.ofPoly_add]
  | mul_X P i hP =>
    intro p hp
    obtain ⟨p₁, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
    have : p = p₁ * Poly.X i := HexMvPolyTheory.toMvPolynomial_injective (by simp [hp, Poly.X])
    subst this
    rw [map_mul, hP p₁ rfl, K.ofPoly_mul, mvK_X]
    rw [K.gen_eq_ofPoly]

/-- The variable of a constant, `n` places after its own in the field of the constants. -/
def constVar (n : ℕ) (i : Fin (Γ.vars 0)) : Fin (Γ.vars n) :=
  ⟨i + n, by have := i.isLt; unfold Consts.vars at *; omega⟩

/-- A point sends `α` to a root when its last variables are a point that does. -/
theorem AlphaAt.ofBase {v : Fin (Γ.vars 0) → ℂ} (h : AlphaAt Γ (n := 0) v) : ∀ {n : ℕ}
    {v' : Fin (Γ.vars n) → ℂ}, (∀ i, v' (constVar n i) = v i) → AlphaAt Γ v'
  | 0, v', hv => by rwa [show v' = v from funext hv]
  | n + 1, v', hv => alphaAt_succ.2 (h.ofBase hv)

/-- `ofBase` keeps values, at a point whose last variables are the point below. -/
theorem HasValue.ofBase {v : Fin (Γ.vars 0) → ℂ} {x : K Γ 0} {z : ℂ}
    (h : HasValue (n := 0) v x z) : ∀ {n : ℕ} {v' : Fin (Γ.vars n) → ℂ},
      (∀ i, v' (constVar n i) = v i) → HasValue v' (K.ofBase n x) z
  | 0, v', hv => by rwa [show v' = v from funext hv]
  | n + 1, v', hv => (h.ofBase (v' := Fin.tail v') hv).lift

/-- An element below a new generator keeps its value, at a point whose other variables are the
point below. -/
theorem HasValue.lift_of {w : Fin (Γ.vars n) → ℂ} {x : K Γ n} {z : ℂ} (h : HasValue w x z)
    {v : Fin (Γ.vars (n + 1)) → ℂ} (hv : ∀ i : Fin (Γ.vars n), v i.succ = w i) :
    HasValue (n := n + 1) v (K.lift x) z :=
  HasValue.lift (show HasValue (Fin.tail v) x z by rwa [show Fin.tail v = w from funext hv])

end Maps

section ValueAt

variable {n : ℕ} {v : Fin (Γ.vars n) → ℂ} {x : K Γ n} {z : ℂ}

theorem HasValue.hasValue_valueAt (h : HasValue v x z) : HasValue v x (valueAt v x) :=
  h.congr h.valueAt_eq.symm

end ValueAt

section Deriv

variable {n : ℕ} {γ : ℝ → Fin (Γ.vars n) → ℂ} {γ' : Fin (Γ.vars n) → ℂ} {t : ℝ}
  {v : Fin n → K Γ n}

/-- The quotient rule of `K.der`. -/
theorem K.der_div (x y : K Γ n) (hy : y ≠ 0) :
    K.der v (x / y) = (K.der v x * y - x * K.der v y) / y ^ 2 := by
  have h := K.der_mul v (x / y) y
  have hxy : x / y * y = x := div_mul_cancel₀ x hy
  rw [hxy] at h
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination (-y) * h + (-K.der v y) * hxy

/-- The chain rule on polynomials: along a path whose generators have derivatives with the
values of `K.der v` on them, `K.der v` of a polynomial has the value of the derivative. -/
theorem hasDerivAt_mvK (hα : AlphaAt Γ (γ t)) (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) (P : MvPolynomial (Fin (Γ.vars n)) ℤ) :
    ∃ z, HasValue (γ t) (K.der v (mvK P)) z ∧
      HasDerivAt (fun s => MvPolynomial.aeval (γ s) P) z t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · have : mvK (MvPolynomial.C c : MvPolynomial (Fin (Γ.vars n)) ℤ) = K.ofInt c := by
        simp [mvK]
        rfl
      rw [this, K.der_ofInt]
      exact hasValue_zero hα
    · simpa using hasDerivAt_const t ((c : ℤ) : ℂ)
  | add P Q hP hQ =>
    obtain ⟨z, hz, hd⟩ := hP
    obtain ⟨w, hw, he⟩ := hQ
    refine ⟨z + w, ?_, ?_⟩
    · rw [map_add, K.der_add]
      exact hz.add hw
    · simp only [map_add]
      exact hd.fun_add he
  | mul_X P i hP =>
    obtain ⟨z, hz, hd⟩ := hP
    refine ⟨z * γ t i + MvPolynomial.aeval (γ t) P * γ' i, ?_, ?_⟩
    · rw [map_mul, K.der_mul, mvK_X]
      refine (hz.mul (hasValue_gen hα i)).add ((?_ : HasValue _ _ _).mul (hv i))
      obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
      rw [mvK_toMv]
      exact hasValue_ofPoly hα p
    · simp only [map_mul, MvPolynomial.aeval_X]
      exact hd.fun_mul (hγ i)

/-- **Derivatives of values.** Along a path `γ` whose generators have derivatives with the values
of `K.der v` on them: if `y` has the value `φ s` at `γ s` for `s` near `t`, then `K.der v y` has
the value of the derivative of `φ` at `t`. -/
theorem HasValue.hasDerivAt (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K Γ n} {φ : ℝ → ℂ}
    (hy : ∀ᶠ s in 𝓝 t, HasValue (γ s) y (φ s)) :
    ∃ z, HasValue (γ t) (K.der v y) z ∧ HasDerivAt φ z t := by
  obtain ⟨hα, p, q, hq, rfl, -⟩ := hy.self_of_nhds
  obtain ⟨zp, hzp, hdp⟩ := hasDerivAt_mvK hα hγ hv (HexMvPolyTheory.toMvPolynomial p)
  obtain ⟨zq, hzq, hdq⟩ := hasDerivAt_mvK hα hγ hv (HexMvPolyTheory.toMvPolynomial q)
  rw [mvK_toMv] at hzp hzq
  have hq_near : ∀ᶠ s in 𝓝 t, polyAt (γ s) q ≠ 0 := hdq.continuousAt.eventually_ne hq
  have heq : (fun s => polyAt (γ s) p / polyAt (γ s) q) =ᶠ[𝓝 t] φ := by
    filter_upwards [hy, hq_near] with s hs hqs
    exact (HasValue.unique ⟨hs.alphaAt, p, q, hqs, rfl, rfl⟩ hs)
  refine ⟨(zp * polyAt (γ t) q - polyAt (γ t) p * zq) / polyAt (γ t) q ^ 2, ?_, ?_⟩
  · rw [K.der_div _ _ (ofPoly_ne_zero hα hq)]
    exact ((hzp.mul (hasValue_ofPoly hα q)).sub ((hasValue_ofPoly hα p).mul hzq)).div
      ((hasValue_ofPoly hα q).pow 2) (pow_ne_zero 2 hq)
  · exact (hdp.div hdq hq).congr_of_eventuallyEq heq.symm

/-- **Derivatives of values**, at one point. Along a path `γ` whose generators have derivatives
with the values of `K.der v` on them: if `y` has a value at `γ t`, it has one at `γ s` for `s`
near `t`, and `K.der v y` has the value at `γ t` of the derivative of the value of `y`. -/
theorem HasValue.hasDerivAt_valueAt (hα : ∀ᶠ s in 𝓝 t, AlphaAt Γ (γ s))
    (hγ : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) t)
    (hv : ∀ i, HasValue (γ t) (K.der v (K.gen i)) (γ' i)) {y : K Γ n} {z : ℂ}
    (hy : HasValue (γ t) y z) :
    HasValue (γ t) (K.der v y) (valueAt (γ t) (K.der v y)) ∧
      HasDerivAt (fun s => valueAt (γ s) y) (valueAt (γ t) (K.der v y)) t := by
  have hev : ∀ᶠ s in 𝓝 t, HasValue (γ s) y (valueAt (γ s) y) := by
    obtain ⟨hα₀, p, q, hq, rfl, -⟩ := hy
    obtain ⟨_, -, hdq⟩ := hasDerivAt_mvK hα₀ hγ hv (HexMvPolyTheory.toMvPolynomial q)
    filter_upwards [hdq.continuousAt.eventually_ne hq, hα] with s hs hαs
    exact HasValue.hasValue_valueAt ⟨hαs, p, q, hs, rfl, rfl⟩
  obtain ⟨w, hw, hd⟩ := HasValue.hasDerivAt hγ hv hev
  rw [hw.valueAt_eq]
  exact ⟨hw, hd⟩

end Deriv

end Derivatives

end SympyProofs.Calculus.RischExpLogDecide
