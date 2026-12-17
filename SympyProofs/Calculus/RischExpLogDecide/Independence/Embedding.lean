module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.MvPolynomial.Funext

/-! The field of the constants embeds in `ℂ` at independent values.

* **Independent values** (`IndepAt`). A point `v` sends `α` to a root of `pα`, and a polynomial
  over `ℤ` with the value `0` at `v` is `0` in `K`. So evaluation extends to the field of
  fractions `K m`: an embedding of fields into `ℂ` that sends each generator `i` to `v i`, and
  each element with a value at `v` to that value (`K.evalAt`, `HasValue.evalAt`).
* **From algebraic independence** (`IsAlpha.indepAt`). When the values of the atoms are
  algebraically independent over `ℚ`, they stay independent over `ℤ[α]`, which is algebraic over
  `ℤ`. So the atoms with the algebraic constant have independent values.
* **No square root of `−1`** (`K.evalAt_ne_I`). Without an algebraic constant, `i` is not the
  value of an element of `K m`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

variable {pα : Hex.DensePoly ℤ} {m : ℕ} {v : Fin m → ℂ}

variable (pα v) in
/-- `v` sends `α` to a root of `pα`, and only the polynomials that are `0` in `K` have the value
`0` at `v`. -/
structure IndepAt : Prop where
  alpha : AlphaAt pα v
  inj : ∀ p : Poly m, polyAt v p = 0 → p.val pα = 0

/-- Evaluation at `v` on the representatives. -/
noncomputable def IndepAt.eval (h : IndepAt pα v) : RepRing pα m →+* ℂ :=
  RepRing.evalAt h.alpha.choose h.alpha.choose_spec.1 v h.alpha.choose_spec.2

theorem IndepAt.eval_val (h : IndepAt pα v) (p : Poly m) : h.eval (p.val pα) = polyAt v p := by
  rw [eval, Poly.val, RepRing.evalAt_mk, polyAt, MvPolynomial.aeval_def, algebraMap_int_eq,
    MvPolynomial.coe_eval₂Hom]

theorem IndepAt.eval_injective (h : IndepAt pα v) : Function.Injective h.eval := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Poly.val_surjective (pα := pα) x
  exact h.inj p (by rwa [h.eval_val] at hx)

section Embedding

variable [Alpha pα]

/-- **Evaluation on `K m`** at independent values: `K m` is the field of fractions of its
representatives, on which evaluation at `v` is injective. -/
noncomputable def K.evalAt (hv : IndepAt pα v) : K m →+* ℂ :=
  (IsFractionRing.lift (A := RepRing pα m) (K := KModel pα m) hv.eval_injective).comp
    K.equiv.toRingHom

theorem K.evalAt_ofPoly (hv : IndepAt pα v) (p : Poly m) :
    K.evalAt hv (K.ofPoly p) = polyAt v p := by
  rw [K.evalAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    K.equiv_apply, K.toModel_ofPoly, Poly.toModel, ← hv.eval_val]
  exact IsFractionRing.lift_algebraMap _ _

/-- An element with a value at `v` evaluates to it. -/
theorem HasValue.evalAt (hv : IndepAt pα v) {x : K m} {z : ℂ} (h : HasValue v x z) :
    K.evalAt hv x = z := by
  obtain ⟨-, p, q, -, rfl, rfl⟩ := h
  rw [map_div₀, K.evalAt_ofPoly, K.evalAt_ofPoly]

theorem K.evalAt_gen (hv : IndepAt pα v) (i : Fin m) : K.evalAt hv (K.gen i) = v i :=
  (hasValue_gen hv.alpha i).evalAt hv

end Embedding

section Independent

/-- Without an algebraic constant, algebraically independent values are independent. -/
theorem indepAt_none (hv : AlgebraicIndependent ℚ v) : IndepAt 0 v where
  alpha := alphaAt_none v
  inj p hp := by
    have hi : AlgebraicIndependent ℤ v := hv.restrictScalars (R := ℤ) Int.cast_injective
    have h0 : HexMvPolyTheory.toMvPolynomial p = 0 := hi (by rw [map_zero]; exact hp)
    rw [Poly.val, h0, map_zero]

/-- `ℤ[α]` is integral over `ℤ`, as `pα` is monic. -/
theorem isIntegral_zAlpha [AlphaRoot pα] : Algebra.IsIntegral ℤ (ZAlpha pα) := by
  have hC : algebraMap ℤ (ZAlpha pα) = ZAlpha.ofInt := RingHom.ext_int _ _
  have hroot : IsIntegral ℤ (ZAlpha.root (pα := pα)) :=
    ⟨toPolynomial pα, AlphaRoot.monic, hC ▸ ZAlpha.eval₂_root_self⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := toPolynomial pα) x
  change IsIntegral ℤ (AdjoinRoot.mk (toPolynomial pα) g : ZAlpha pα)
  rw [← ZAlpha.eval₂_root, ← hC, ← Polynomial.aeval_def]
  exact .of_mem_of_fg _ hroot.fg_adjoin_singleton _ (Polynomial.aeval_mem_adjoin_singleton _ _)

/-- Algebraically independent values followed by a root of `pα` are independent, as they are
algebraically independent over `ℤ[α]`, which is algebraic over `ℤ`. -/
theorem indepAt_alpha [AlphaRoot pα] {n : ℕ} (hm : m = n + 1) {a : ℂ}
    (ha : Polynomial.eval₂ (Int.castRingHom ℂ) a (toPolynomial pα) = 0)
    (hlast : v ⟨n, by omega⟩ = a)
    (hind : AlgebraicIndependent ℚ fun i : Fin n => v ⟨i, by omega⟩) : IndepAt pα v := by
  subst hm
  have hx : ∀ i : Fin (n + 1), isAlphaVar pα i = true → v i = a := fun i hi => by
    simp only [isAlphaVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    rw [← hlast]
    exact congrArg v (Fin.ext (by simp only; omega))
  refine ⟨⟨a, ha, hx⟩, fun p hp => ?_⟩
  let _ : Algebra (ZAlpha pα) ℂ := (ZAlpha.lift a ha).toAlgebra
  have := isIntegral_zAlpha (pα := pα)
  have hi := (hind.restrictScalars (R := ℤ) Int.cast_injective).extendScalars_of_isIntegral
    (ZAlpha pα)
  have hcomp : (MvPolynomial.aeval (R := ℤ) v).toRingHom =
      (MvPolynomial.aeval (R := ZAlpha pα) fun i : Fin n => v ⟨i, by omega⟩).toRingHom.comp
        (alphaEval pα n) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        RingHom.comp_apply, alphaEval_X_last, MvPolynomial.aeval_C,
        RingHom.algebraMap_toAlgebra, ZAlpha.lift_root]
      exact hlast
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        RingHom.comp_apply, alphaEval_X_castSucc]
      rfl
  have h0 : alphaEval pα n (HexMvPolyTheory.toMvPolynomial p) = 0 := by
    refine hi ?_
    rw [map_zero, ← hp]
    exact (RingHom.congr_fun hcomp _).symm
  rw [Poly.val, RepRing.mk_eq_zero, repEval_succ ZAlpha.alphaDeg_pos, h0, map_zero]

/-- **The atoms with the algebraic constant have independent values** when the values of the atoms
are algebraically independent over `ℚ`. -/
theorem IsAlpha.indepAt {αs : List Expr} (h : IsAlpha pα αs) {P : List Expr}
    (hv : AlgebraicIndependent ℚ (atomVal P 0)) : IndepAt pα (atomVal (P ++ αs) 0) := by
  cases h with
  | none h =>
    subst h
    rw [List.append_nil]
    exact indepAt_none hv
  | @one a hp hx hr h0 =>
    refine indepAt_alpha (n := P.length) (by simp) h0 (by simp [atomVal]) ?_
    convert hv using 2 with i
    simp [atomVal]

end Independent

section NoRoot

/-- **No square root of `−1` in `K m`** without an algebraic constant. From `(p / q)² + 1 = 0`,
`p² + q² = 0` over `ℤ`, which fails at a point where `q ≠ 0`. -/
theorem K.evalAt_ne_I [Alpha pα] (h0 : pα = 0) (hv : IndepAt pα v) (x : K m) :
    K.evalAt hv x ≠ Complex.I := by
  induction x using K.ind with | h a =>
  intro h
  rw [K.mk_eq_div, map_div₀, K.evalAt_ofPoly, K.evalAt_ofPoly] at h
  have hq : polyAt v a.den ≠ 0 := fun hq => by
    rw [hq, div_zero] at h
    exact Complex.I_ne_zero h.symm
  rw [div_eq_iff hq] at h
  have h1 : polyAt v (a.num * a.num + a.den * a.den) = 0 := by
    rw [polyAt_add, polyAt_mul, polyAt_mul, h]
    linear_combination (polyAt v a.den) ^ 2 * Complex.I_sq
  have h2 : HexMvPolyTheory.toMvPolynomial (a.num * a.num + a.den * a.den) = 0 := by
    refine repEval_injective_of_alphaDeg (pα := pα) (h0 ▸ alphaDeg_none) ?_
    rw [map_zero]
    exact RepRing.mk_eq_zero.1 (hv.inj _ h1)
  have hd : HexMvPolyTheory.toMvPolynomial a.den ≠ 0 := fun hd => hq (by
    rw [polyAt, hd, map_zero])
  obtain ⟨b, hb⟩ : ∃ b : Fin m → ℤ, MvPolynomial.eval b (HexMvPolyTheory.toMvPolynomial a.den) ≠
      0 := by
    by_contra hall
    push Not at hall
    exact hd (MvPolynomial.funext fun b => by simp [hall b])
  have h3 := congrArg (MvPolynomial.eval b) h2
  simp only [HexMvPolyTheory.toMvPolynomial_add, HexMvPolyTheory.toMvPolynomial_mul, map_add,
    map_mul, map_zero] at h3
  have := mul_self_pos.2 hb
  nlinarith [mul_self_nonneg (MvPolynomial.eval b (HexMvPolyTheory.toMvPolynomial a.num))]

end NoRoot

theorem aeval_mem_adjoin (P : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v P ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

/-- A value at `v` lies in `ℚ(v)`. -/
theorem HasValue.mem_adjoin [Alpha pα] {x : K m} {z : ℂ} (h : HasValue v x z) :
    z ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  obtain ⟨-, p, q, -, -, rfl⟩ := h
  exact div_mem (aeval_mem_adjoin _) (aeval_mem_adjoin _)

end SympyProofs.Calculus.RischExpLogDecide
