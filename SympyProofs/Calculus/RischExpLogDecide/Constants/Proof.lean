module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Program
public import SympyProofs.Calculus.RischExpLogDecide.Interval.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Algebraic.Proof
public import SympyProofs.Calculus.RischExpLog.Proofs.Linear
public import SympyProofs.Calculus.RischExpLog.Programs.Fraction
public import SympyProofs.Calculus.RischExpLog.Proofs.Field

/-! The laws of the constants hold at the values, with the principal logarithm.

* **Values in `K`.** An element of `K m` has a value at a point `v` of `ℂᵐ` when it is a
  fraction `p / q` with `q(v) ≠ 0`, and any two such fractions give the same value. With the
  atoms at their values, `constK` of a regular constant has its value (`constK_hasValue`).
* **Laws.** A relation checked in `K` holds at the values. So an exponential is the product of
  powers of the earlier `e^z`, and `M log c` differs from `log r + Σᵢ kᵢ zᵢ` by `2πi n`, an
  integer that the enclosure fixes. Every law has the value of its left side and a regular right
  side, at every point (`pass_laws`).
* **Rewriting.** So a rewritten integrand has the values of the input, and is regular where the
  input is (`constants_spec`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory Filter Topology

variable {pα : Hex.DensePoly ℤ}

section Values

variable {m : ℕ}

/-- The value of a polynomial at a point `v`, through Mathlib's polynomials. -/
noncomputable def polyAt (v : Fin m → ℂ) (p : Poly m) : ℂ :=
  MvPolynomial.aeval v (HexMvPolyTheory.toMvPolynomial p)

variable {v : Fin m → ℂ}

@[simp] theorem polyAt_zero : polyAt v 0 = 0 := by simp [polyAt]

@[simp] theorem polyAt_add (p q : Poly m) : polyAt v (p + q) = polyAt v p + polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_mul (p q : Poly m) : polyAt v (p * q) = polyAt v p * polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_neg (p : Poly m) : polyAt v (-p) = -polyAt v p := by simp [polyAt]

@[simp] theorem polyAt_C (k : ℤ) : polyAt v (Poly.C k) = k := by simp [polyAt, Poly.C]

@[simp] theorem polyAt_X (i : Fin m) : polyAt v (Poly.X i) = v i := by simp [polyAt, Poly.X]

theorem polyAt_intCast (k : ℤ) : polyAt v (k : Poly m) = k := by simp [polyAt]

theorem aeval_mvLift (v : Fin (m + 1) → ℂ) (q : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v (Poly.mvLift q) = MvPolynomial.aeval (Fin.tail v) q := by
  have h : (MvPolynomial.aeval v).toRingHom.comp (Poly.mvLift (R := ℤ) (n := m)) =
      (MvPolynomial.aeval (Fin.tail v)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((MvPolynomial.aeval v).toRingHom.comp
        (Poly.mvLift (R := ℤ) (n := m))).comp MvPolynomial.C)
        ((MvPolynomial.aeval (Fin.tail v)).toRingHom.comp MvPolynomial.C)) r
    · have hX : Poly.mvLift (R := ℤ) (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) =
          MvPolynomial.X i.succ := by
        rw [Poly.mvLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          ← MvPolynomial.finSuccEquiv_X_succ]
        exact (MvPolynomial.finSuccEquiv ℤ m).symm_apply_apply _
      simp [hX, Fin.tail]
  exact RingHom.congr_fun h q

/-- A lifted polynomial has, at a point, the value of the polynomial at the point without its
first coordinate. -/
theorem polyAt_lift (v : Fin (m + 1) → ℂ) (p : Poly m) :
    polyAt v (Poly.lift p) = polyAt (Fin.tail v) p := by
  rw [polyAt, Poly.toMvPolynomial_lift, aeval_mvLift, polyAt]

variable (pα) in
/-- `v` sends `α`, when there is one, to a root `a` of `p`. -/
def AlphaAt (v : Fin m → ℂ) : Prop :=
  ∃ a : ℂ, Polynomial.eval₂ (Int.castRingHom ℂ) a (toPolynomial pα) = 0 ∧
    ∀ i, isAlphaVar pα i = true → v i = a

/-- Without an algebraic constant, every point sends `α` to a root. -/
theorem alphaAt_none (v : Fin m → ℂ) : AlphaAt 0 v :=
  ⟨0, by rw [HexPolyTheory.toPolynomial_zero, Polynomial.eval₂_zero], fun i h => by
    rw [isAlphaVar_none] at h
    exact absurd h Bool.false_ne_true⟩

/-- The point without its first coordinate still sends `α` to a root. -/
theorem AlphaAt.tail {v : Fin (m + 1) → ℂ} (h : AlphaAt pα v) : AlphaAt pα (Fin.tail v) := by
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨a, ha, fun i hi => hx i.succ (by rw [isAlphaVar_succ]; exact hi)⟩

/-- When the first variable is not `α`, a point sends `α` to a root when the point without its
first coordinate does. -/
theorem AlphaAt.of_tail [AlphaFits pα m] {v : Fin (m + 1) → ℂ} (h : AlphaAt pα (Fin.tail v)) :
    AlphaAt pα v := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨a, ha, fun i hi => ?_⟩
  cases i using Fin.cases with
  | zero =>
    rw [isAlphaVar_zero] at hi
    exact absurd hi Bool.false_ne_true
  | succ j => exact hx j (by rwa [isAlphaVar_succ] at hi)

/-- At a point that sends `α` to a root, two polynomials with the same value in `RepRing` have
the same value: evaluation factors through `RepRing.evalAt`. -/
theorem polyAt_eq_of_val_eq (hv : AlphaAt pα v) {p q : Poly m} (h : p.val pα = q.val pα) :
    polyAt v p = polyAt v q := by
  obtain ⟨a, ha, hx⟩ := hv
  have e : ∀ r : Poly m, polyAt v r = RepRing.evalAt a ha v hx (r.val pα) := fun r => by
    rw [polyAt, MvPolynomial.aeval_def, algebraMap_int_eq, Poly.val, RepRing.evalAt_mk,
      MvPolynomial.coe_eval₂Hom]
  rw [e, e, h]

variable [Alpha pα]

theorem ofPoly_ne_zero (hv : AlphaAt pα v) {q : Poly m} (h : polyAt v q ≠ 0) :
    K.ofPoly (pα := pα) q ≠ 0 := by
  intro h0
  rw [K.ofPoly_eq_zero] at h0
  exact h (by rw [polyAt_eq_of_val_eq hv (h0.trans (Poly.val_zero (pα := pα)).symm), polyAt_zero])

variable (v) in
/-- `x` has the value `z` at `v`, a point that sends `α` to a root: it is a fraction `p / q` of
polynomials with `q(v) ≠ 0`, and `z = p(v) / q(v)`. -/
def HasValue (x : K m) (z : ℂ) : Prop :=
  AlphaAt pα v ∧
    ∃ p q : Poly m, polyAt v q ≠ 0 ∧ x = K.ofPoly p / K.ofPoly q ∧ z = polyAt v p / polyAt v q

variable (v) in
open Classical in
/-- The value of `x` at `v`, when it has one, and `0` otherwise. -/
noncomputable def valueAt (x : K m) : ℂ := if h : ∃ z, HasValue v x z then h.choose else 0

variable {x y : K m} {z w : ℂ}

/-- A point at which an element has a value sends `α` to a root. -/
theorem HasValue.alphaAt (h : HasValue v x z) : AlphaAt pα v := h.1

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

theorem hasValue_ofPoly (hv : AlphaAt pα v) (p : Poly m) :
    HasValue v (K.ofPoly p) (polyAt v p) :=
  ⟨hv, p, Poly.C 1, by simp, by rw [K.ofPoly_C_one, div_one], by simp⟩

theorem hasValue_gen (hv : AlphaAt pα v) (i : Fin m) : HasValue v (K.gen i) (v i) := by
  rw [K.gen_eq_ofPoly]
  exact (hasValue_ofPoly hv (Poly.X i)).congr (polyAt_X i)

theorem hasValue_intCast (hv : AlphaAt pα v) (k : ℤ) : HasValue v (k : K m) k := by
  have h := hasValue_ofPoly hv (k : Poly m)
  rwa [polyAt_intCast, ← K.ofPolyHom_apply, map_intCast] at h

theorem hasValue_natCast (hv : AlphaAt pα v) (k : ℕ) : HasValue v (k : K m) k := by
  simpa using hasValue_intCast hv (k : ℤ)

theorem hasValue_zero (hv : AlphaAt pα v) : HasValue v (0 : K m) 0 := by
  simpa using hasValue_intCast hv 0

theorem hasValue_one (hv : AlphaAt pα v) : HasValue v (1 : K m) 1 := by
  simpa using hasValue_intCast hv 1

variable (v) in
/-- The value of `0` is `0`, also at a point that does not send `α` to a root. -/
theorem valueAt_zero : valueAt v (0 : K m) = 0 := by
  by_cases hv : AlphaAt pα v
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
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := hx
  refine ⟨hv, -p, q, hq, ?_, by rw [polyAt_neg, neg_div]⟩
  rw [← neg_div]
  exact congrArg (· / K.ofPoly q) (map_neg K.ofPolyHom p).symm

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

theorem hasValue_ratCast (hv : AlphaAt pα v) (q : ℚ) : HasValue v (q : K m) (q : ℂ) := by
  have h := (hasValue_intCast hv q.num).div (hasValue_natCast hv q.den)
    (by exact_mod_cast q.den_ne_zero)
  rw [← Rat.cast_def, ← Rat.cast_def] at h
  exact h

theorem HasValue.list_sum (hv : AlphaAt pα v) {ι : Type} {l : List ι} {f : ι → K m} {g : ι → ℂ}
    (h : ∀ i ∈ l, HasValue v (f i) (g i)) : HasValue v (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using hasValue_zero hv
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem HasValue.list_prod (hv : AlphaAt pα v) {ι : Type} {l : List ι} {f : ι → K m} {g : ι → ℂ}
    (h : ∀ i ∈ l, HasValue v (f i) (g i)) : HasValue v (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using hasValue_one hv
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem i hj))

end Values

/-- A function `ℝ → ℂ` with nonzero values where its principal logarithm is regular. -/
theorem LogRegularAt.ne_zero {f : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t) : f t ≠ 0 := by
  rcases h with h | h
  · exact Complex.slitPlane_ne_zero h
  · intro h0
    have := h.self_of_nhds.2
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this

/-- The principal logarithm of a constant function is regular everywhere if it is somewhere. -/
theorem LogRegularAt.of_const {f : ℝ → ℂ} {t s : ℝ} (hf : ∀ a b, f a = f b)
    (h : LogRegularAt f t) : LogRegularAt f s := by
  rcases h with h | h
  · exact Or.inl (hf s t ▸ h)
  · exact Or.inr (Eventually.of_forall fun u => hf u t ▸ h.self_of_nhds)

/-- The principal logarithm of a nonzero rational constant is regular. -/
theorem logRegularAt_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : LogRegularAt (fun _ => (q : ℂ)) s := by
  rcases lt_or_gt_of_ne hq with h | h
  · refine Or.inr (Eventually.of_forall fun _ => ⟨?_, ?_⟩)
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_im]
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_re]; exact_mod_cast h
  · refine Or.inl ?_
    rw [← Complex.ofReal_ratCast]
    exact Complex.ofReal_mem_slitPlane.2 (by exact_mod_cast h)

namespace Expr

/-- A constant is regular everywhere if it is somewhere. -/
theorem Regular.of_hasX : ∀ (e : Expr), e.hasX = false → ∀ {t s : ℝ}, e.Regular t → e.Regular s
  | .x, h, _, _, _ => by simp [hasX] at h
  | .rat _, _, _, _, _ => trivial
  | .I, _, _, _, _ => trivial
  | .pi, _, _, _, _ => trivial
  | .add a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .mul a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .neg a, h, _, _, hr => Regular.of_hasX a h hr
  | .inv a, h, t, s, hr => ⟨Regular.of_hasX a h hr.1, val_eq_of_hasX a h s t ▸ hr.2⟩
  | .pow a _, h, t, s, hr =>
    ⟨Regular.of_hasX a h hr.1, fun hk => val_eq_of_hasX a h s t ▸ hr.2 hk⟩
  | .exp a, h, _, _, hr => Regular.of_hasX a h hr
  | .log a, h, _, _, hr =>
    ⟨Regular.of_hasX a h hr.1, hr.2.of_const (val_eq_of_hasX a h)⟩

theorem regular_log_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : (Expr.log (.rat q)).Regular s :=
  ⟨trivial, logRegularAt_rat hq s⟩

theorem regular_logNegOne (s : ℝ) : logNegOne.Regular s := regular_log_rat (by norm_num) s

@[simp] theorem val_logNegOne (s : ℝ) : logNegOne.val s = Real.pi * Complex.I := by
  simp [logNegOne, val, Complex.log_neg_one]

theorem val_addE (a b : Expr) (s : ℝ) : (addE a b).val s = a.val s + b.val s := by
  unfold addE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_addE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (addE a b).Regular s := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem hasX_addE {a b : Expr} (ha : a.hasX = false) (hb : b.hasX = false) :
    (addE a b).hasX = false := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · simp [hasX, ha, hb]

theorem val_mulE (a b : Expr) (s : ℝ) : (mulE a b).val s = a.val s * b.val s := by
  unfold mulE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_mulE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (mulE a b).Regular s := by
  unfold mulE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem val_scaleE (q : ℚ) (a : Expr) (s : ℝ) : (scaleE q a).val s = q * a.val s := by
  unfold scaleE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · split
    · simp [val]
    · split_ifs with h
      · simp only [val, ← mul_assoc]
        rw [← Rat.cast_mul, h, Rat.cast_one, one_mul]
      · simp [val, mul_assoc]
    · rfl

theorem regular_scaleE {q : ℚ} {a : Expr} {s : ℝ} (ha : a.Regular s) : (scaleE q a).Regular s := by
  unfold scaleE
  split_ifs
  · trivial
  · exact ha
  · split
    · trivial
    · split_ifs
      · exact ha.2
      · exact ⟨trivial, ha.2⟩
    · exact ⟨trivial, ha⟩

theorem hasX_scaleE {q : ℚ} {a : Expr} (ha : a.hasX = false) : (scaleE q a).hasX = false := by
  unfold scaleE
  split_ifs
  · rfl
  · exact ha
  · split
    · rfl
    · split_ifs
      · simpa [hasX] using ha
      · simpa [hasX] using ha
    · simp [hasX, ha]

theorem val_powE (a : Expr) (k : ℤ) (s : ℝ) : (powE a k).val s = a.val s ^ k := by
  unfold powE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · rfl

theorem regular_powE {a : Expr} {k : ℤ} {s : ℝ} (ha : a.Regular s) (h0 : a.val s ≠ 0) :
    (powE a k).Regular s := by
  unfold powE
  split_ifs
  · trivial
  · exact ha
  · exact ⟨ha, fun _ => h0⟩

theorem val_sumE (es : List Expr) (s : ℝ) : (sumE es).val s = (es.map fun e => e.val s).sum := by
  induction es with
  | nil => simp [sumE, val]
  | cons e es ih =>
    simp only [sumE, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [val_addE, ih]

theorem regular_sumE {es : List Expr} {s : ℝ} (h : ∀ e ∈ es, e.Regular s) :
    (sumE es).Regular s := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact regular_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem hasX_sumE {es : List Expr} (h : ∀ e ∈ es, e.hasX = false) : (sumE es).hasX = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact hasX_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem val_prodPow (fs : List (Expr × ℤ)) (s : ℝ) :
    (prodPow fs).val s = (fs.map fun f => f.1.val s ^ f.2).prod := by
  induction fs with
  | nil => simp [prodPow, val]
  | cons f fs ih =>
    simp only [prodPow, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [val_mulE, val_powE, ih]

theorem regular_prodPow {fs : List (Expr × ℤ)} {s : ℝ}
    (h : ∀ f ∈ fs, f.1.Regular s ∧ f.1.val s ≠ 0) : (prodPow fs).Regular s := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    exact regular_mulE (regular_powE hf.1 hf.2)
      (ih fun f' hf' => h f' (List.mem_cons_of_mem f hf'))

/-- Replacing a constant by one of equal value keeps the value. -/
theorem val_subst {l r : Expr} (h : ∀ s, l.val s = r.val s) :
    ∀ (e : Expr) (s : ℝ), (subst l r e).val s = e.val s := by
  intro e s
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs with he <;> [rw [he, h]; rfl]
  | add a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | mul a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, ih]

/-- Replacing a constant by one of equal value that is regular keeps regular points. -/
theorem regular_subst {l r : Expr} (h : ∀ s, l.val s = r.val s) (hr : ∀ s, r.Regular s) :
    ∀ (e : Expr) {s : ℝ}, e.Regular s → (subst l r e).Regular s := by
  intro e s he
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs <;> [exact hr s; exact he]
  | add a b iha ihb =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨iha he.1, ihb he.2⟩
  | mul a b iha ihb =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ih he
  | inv a ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨ih he.1, by rw [val_subst h]; exact he.2⟩
  | pow a k ih =>
    unfold subst; split_ifs
    · exact hr s
    · exact ⟨ih he.1, by rw [val_subst h]; exact he.2⟩
  | log a ih =>
    unfold subst; split_ifs
    · exact hr s
    · refine ⟨ih he.1, ?_⟩
      have hv : (subst l r a).val = a.val := funext (val_subst h a)
      rw [hv]
      exact he.2

/-- `I^{2j} = (−1)ʲ`, as a sign. -/
theorem I_zpow_even {d : ℤ} (h : d % 2 = 0) :
    Complex.I ^ d = (((if d / 2 % 2 = 0 then 1 else -1 : ℚ)) : ℂ) := by
  have hd : d = 2 * (d / 2) := by omega
  rw [hd, zpow_mul, zpow_two, Complex.I_mul_I, Int.mul_ediv_cancel_left _ two_ne_zero]
  split_ifs with h2
  · simpa using (Int.even_iff.2 h2).neg_one_zpow
  · simpa using (Int.odd_iff.2 (by omega)).neg_one_zpow

theorem val_pairOf (c : Expr × ℤ × ℤ) (s : ℝ) :
    (collectIPi.pairOf c).val s = c.1.val s * Complex.I ^ c.2.1 * (Real.pi : ℂ) ^ c.2.2 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsplit : Complex.I ^ c.2.1 = Complex.I ^ (c.2.1 - c.2.2) * Complex.I ^ c.2.2 := by
    rw [← zpow_add₀ hI, sub_add_cancel]
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    simp only [val_mulE, val_scaleE, val_powE, val_logNegOne, hsplit, I_zpow_even h1, mul_zpow]
    ring
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    simp only [val_mulE, val_powE, val, h2, zpow_zero, mul_one]
  rw [ite_eq_right h2]
  simp only [val_mulE, val_powE, val_logNegOne, val, hsplit, mul_zpow]
  ring

theorem regular_pairOf {c : Expr × ℤ × ℤ} {t : ℝ} (h : c.1.Regular t) :
    (collectIPi.pairOf c).Regular t := by
  have hl := regular_powE (k := c.2.2) (regular_logNegOne t)
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    exact regular_mulE (regular_scaleE h) hl
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    exact regular_mulE h (regular_powE trivial (by simp [val, Real.pi_ne_zero]))
  rw [ite_eq_right h2]
  exact regular_mulE (regular_mulE h (regular_powE trivial Complex.I_ne_zero)) hl

/-- `e = r · Iᵃ · πᵇ` for `(r, a, b) = collectIPi e`. -/
theorem val_collectIPi : ∀ (e : Expr) (s : ℝ),
    e.collectIPi.1.val s * Complex.I ^ e.collectIPi.2.1 * (Real.pi : ℂ) ^ e.collectIPi.2.2 =
      e.val s
  | .x, _ => by simp [collectIPi]
  | .rat _, _ => by simp [collectIPi]
  | .I, _ => by simp [collectIPi, val]
  | .pi, _ => by simp [collectIPi, val]
  | .mul a b, s => by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [collectIPi, val, val_mulE, ← val_collectIPi a s, ← val_collectIPi b s,
      zpow_add₀ hI, zpow_add₀ hpi]
    ring
  | .pow a k, s => by
    simp only [collectIPi]
    split_ifs with h1
    · simp [val, ← val_collectIPi a s, h1, zpow_mul, mul_zpow]
    · simp only [val, ← val_collectIPi a s, zpow_mul, mul_zpow]
  | .inv a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s, zpow_neg, mul_inv]
  | .neg a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s]
    ring
  | .add a b, s => by
    simp [collectIPi, val, val_pairOf, val_collectIPi a s, val_collectIPi b s]
  | .exp a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]
  | .log a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]

/-- `pairIPi` keeps the value. -/
theorem val_pairIPi (e : Expr) (s : ℝ) : e.pairIPi.val s = e.val s := by
  unfold pairIPi
  split_ifs
  · rw [val_pairOf, val_collectIPi]
  · rfl

/-- The rest of `collectIPi` is regular where `e` is. -/
theorem regular_collectIPi : ∀ (e : Expr) {t : ℝ}, e.Regular t → e.collectIPi.1.Regular t
  | .x, _, h => h
  | .rat _, _, h => h
  | .I, _, _ => trivial
  | .pi, _, _ => trivial
  | .mul a b, _, h => regular_mulE (regular_collectIPi a h.1) (regular_collectIPi b h.2)
  | .pow a k, t, h => by
    simp only [collectIPi]
    split_ifs
    · trivial
    · exact ⟨regular_collectIPi a h.1, fun hk hz => h.2 hk (by
        rw [← val_collectIPi a t]; simp [hz])⟩
  | .inv a, t, h => ⟨regular_collectIPi a h.1, fun hz => h.2 (by
      rw [← val_collectIPi a t]; simp [hz])⟩
  | .neg a, _, h => regular_collectIPi a h
  | .add a b, _, h =>
    ⟨regular_pairOf (regular_collectIPi a h.1), regular_pairOf (regular_collectIPi b h.2)⟩
  | .exp a, _, h => regular_pairOf (regular_collectIPi a h)
  | .log a, _, h => ⟨regular_pairOf (regular_collectIPi a h.1), h.2.congr
      (Filter.Eventually.of_forall fun s => by
        simp only [val_pairOf, val_collectIPi])⟩

/-- `pairIPi` keeps regular points. -/
theorem regular_pairIPi {e : Expr} {t : ℝ} (h : e.Regular t) : e.pairIPi.Regular t := by
  unfold pairIPi
  split_ifs
  · exact regular_pairOf (regular_collectIPi e h)
  · exact h

end Expr

/-- A law `l = r` between constants: at every point, the sides have equal values and `r` is
regular. -/
def LawHolds (l : Expr × Expr) : Prop := ∀ s, l.1.val s = l.2.val s ∧ l.2.Regular s

namespace Expr

theorem val_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (e : Expr) (s : ℝ) :
    (rewriteC ls e).val s = e.val s := by
  have key : ∀ {e : Expr} {l : Expr × Expr}, (ls.find? fun l => l.1 = e) = some l →
      l.2.val s = e.val s := fun {e l} h => by
    have h1 := List.find?_some h
    rw [← (hl l (List.mem_of_find?_eq_some h) s).1, of_decide_eq_true h1]
  induction e with
  | x | rat | I | pi =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs <;> rfl
  | add a b iha ihb | mul a b iha ihb =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · rfl
      · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · rfl
      · simp only [val, ih]

theorem regular_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) {e : Expr} {s : ℝ}
    (he : e.Regular s) : (rewriteC ls e).Regular s := by
  have key : ∀ {e : Expr} {l : Expr × Expr}, (ls.find? fun l => l.1 = e) = some l →
      l.2.Regular s := fun {e l} h => (hl l (List.mem_of_find?_eq_some h) s).2
  induction e with
  | x | rat | I | pi =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs <;> exact he
  | add a b iha ihb | mul a b iha ihb =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ih he
  | inv a ih | pow a k ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · exact ⟨ih he.1, by rw [val_rewriteC hl]; exact he.2⟩
  | log a ih =>
    unfold rewriteC
    split
    · exact key ‹_›
    · split_ifs
      · exact he
      · refine ⟨ih he.1, ?_⟩
        have hv : (rewriteC ls a).val = a.val := funext (val_rewriteC hl a)
        rw [hv]
        exact he.2

/-- An algebraic number by its form is a constant. -/
theorem hasX_of_isAlg (e : Expr) (h : e.isAlg = true) : e.hasX = false := by
  fun_induction Expr.isAlg e with
  | case1 | case2 => rfl
  | case3 a b iha ihb | case4 a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    simp [hasX, iha h.1, ihb h.2]
  | case5 a ih | case6 a ih | case7 a k ih => simpa [hasX] using ih h
  | case8 q a ih => simpa [hasX] using ih h
  | case9 => cases h

theorem isAlg_of_isKey {e : Expr} (h : e.isKey = true) : e.isAlg = true := by
  unfold isKey at h
  split at h
  · rfl
  · exact h
  · cases h

/-- A key is a constant, regular where `e` is. -/
theorem mem_keys : ∀ (e : Expr) {acc : List Expr} {a : Expr}, a ∈ e.keys acc →
    a ∈ acc ∨ (a.isKey = true ∧ ∀ t, e.Regular t → a.Regular t) := by
  intro e
  have key : ∀ {e : Expr} {acc : List Expr} {a : Expr}, e.isKey = true →
      a ∈ (if acc.contains e then acc else acc ++ [e]) →
        a ∈ acc ∨ (a.isKey = true ∧ ∀ t, e.Regular t → a.Regular t) := by
    intro e acc a hk h
    split_ifs at h
    · exact Or.inl h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton.1 h]
        exact Or.inr ⟨hk, fun _ ht => ht⟩
  induction e with
  | x | rat | I | pi =>
    intro acc a h
    unfold keys at h
    split at h
    · exact key ‹_› h
    · exact Or.inl h
  | add b c ihb ihc | mul b c ihb ihc =>
    intro acc a h
    unfold keys at h
    split at h
    · exact key ‹_› h
    · rcases ihc h with h | h
      · exact (ihb h).imp_right fun h => ⟨h.1, fun t ht => h.2 t ht.1⟩
      · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.2⟩
  | neg b ih | exp b ih =>
    intro acc a h
    unfold keys at h
    split at h
    · exact key ‹_› h
    · exact ih h
  | inv b ih | pow b k ih | log b ih =>
    intro acc a h
    unfold keys at h
    split at h
    · exact key ‹_› h
    · exact (ih h).imp_right fun h => ⟨h.1, fun t ht => h.2 t ht.1⟩

theorem val_rewrite {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (e : Expr) (s : ℝ) :
    (rewrite ls e).val s = e.val s := by
  induction ls generalizing e with
  | nil => rfl
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    rw [ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl')),
      val_subst (fun s => (hl l List.mem_cons_self s).1)]

theorem regular_rewrite {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) {e : Expr} {s : ℝ}
    (he : e.Regular s) : (rewrite ls e).Regular s := by
  induction ls generalizing e with
  | nil => exact he
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    exact ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl'))
      (regular_subst (fun s => (hl l List.mem_cons_self s).1)
        (fun s => (hl l List.mem_cons_self s).2) e he)

/-- A candidate is a constant, regular where `e` is. -/
theorem mem_candidates : ∀ (e : Expr) {acc : List Expr} {a : Expr}, a ∈ e.candidates acc →
    a ∈ acc ∨ (a.hasX = false ∧ ∀ t, e.Regular t → a.Regular t)
  | .x, _, _, h => Or.inl h
  | .rat _, _, _, h => Or.inl h
  | .I, _, _, h => Or.inl h
  | .pi, acc, a, h => by
    simp only [candidates] at h
    split_ifs at h
    · exact Or.inl h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton.1 h]; exact Or.inr ⟨rfl, fun _ _ => trivial⟩
  | .add b c, acc, a, h => by
    rcases mem_candidates c h with h | h
    · rcases mem_candidates b h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.2⟩
  | .mul b c, acc, a, h => by
    rcases mem_candidates c h with h | h
    · rcases mem_candidates b h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.2⟩
  | .neg b, acc, a, h => mem_candidates b h
  | .inv b, acc, a, h => by
    rcases mem_candidates b h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
  | .pow b _, acc, a, h => by
    rcases mem_candidates b h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
  | .exp b, acc, a, h => by
    simp only [candidates] at h
    have hb : a ∈ b.candidates acc → a ∈ acc ∨ (a.hasX = false ∧ ∀ t, (exp b).Regular t →
        a.Regular t) := fun h => (mem_candidates b h).imp_right fun h => ⟨h.1, h.2⟩
    split_ifs at h with hk hc
    · exact Or.inl h
    · exact hb h
    · rcases List.mem_append.1 h with h | h
      · exact hb h
      · rw [List.mem_singleton.1 h]
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact Or.inr ⟨by simpa [hasX] using hc.1, fun _ ht => ht⟩
  | .log b, acc, a, h => by
    simp only [candidates] at h
    have hb : a ∈ b.candidates acc → a ∈ acc ∨ (a.hasX = false ∧ ∀ t, (log b).Regular t →
        a.Regular t) := fun h =>
      (mem_candidates b h).imp_right fun h => ⟨h.1, fun t ht => h.2 t ht.1⟩
    split_ifs at h with hc
    · exact hb h
    · rcases List.mem_append.1 h with h | h
      · exact hb h
      · rw [List.mem_singleton.1 h]
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact Or.inr ⟨by simpa [hasX] using hc.1, fun _ ht => ht⟩

end Expr

variable [Alpha pα]

/-- The values of the atoms `A` at `s`. -/
noncomputable def atomVal (A : List Expr) (s : ℝ) : Fin A.length → ℂ := fun i => A[i].val s

/-- **Constants in `K`.** With the atoms at their values, `constK` of a constant regular at `s`
has its value there. -/
theorem constK_hasValue (A : List Expr) {s : ℝ} (hv : AlphaAt pα (atomVal A s)) :
    ∀ (e : Expr) {k : K A.length}, constK A e = some k → e.Regular s →
      HasValue (atomVal A s) k (e.val s) := by
  have hatom : ∀ (e : Expr) {k : K A.length}, (A.finIdxOf? e).map K.gen = some k →
      HasValue (atomVal A s) k (e.val s) := by
    intro e k h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    have hie := (List.finIdxOf?_eq_some_iff.1 hi).1
    exact (hasValue_gen hv i).congr (by rw [atomVal, hie])
  intro e
  induction e with
  | x => intro k h _; exact hatom _ h
  | I => intro k h _; exact hatom _ h
  | pi => intro k h _; exact hatom _ h
  | exp a _ => intro k h _; exact hatom _ h
  | log a _ => intro k h _; exact hatom _ h
  | rat q =>
    intro k h _
    simp only [constK, Option.some.injEq] at h
    subst h
    exact hasValue_ratCast hv q
  | add a b iha ihb =>
    intro k h hr
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact (iha hx hr.1).add (ihb hy hr.2)
  | mul a b iha ihb =>
    intro k h hr
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact (iha hx hr.1).mul (ihb hy hr.2)
  | neg a ih =>
    intro k h hr
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact (ih hx hr).neg
  | inv a ih =>
    intro k h hr
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h
    cases h
    exact (ih hx hr.1).inv hr.2
  | pow a j ih =>
    intro k h hr
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h
    cases h
    exact (ih hx hr.1).zpow j hr.2

variable (pα) in
omit [Alpha pα] in
/-- The atoms are constants, regular everywhere, and their values send `α` to a root of `pα`. -/
structure AtomsOK (A : List Expr) : Prop where
  const : ∀ b ∈ A, b.hasX = false ∧ ∀ s, b.Regular s
  alpha : ∀ s, AlphaAt pα (atomVal A s)

variable (pα) in
omit [Alpha pα] in
/-- The algebraic constant of a tower: none, with `pα = 0`, or one constant, regular everywhere,
with a root of `pα` as its value. -/
inductive IsAlpha : List Expr → Prop
  | none (h : pα = 0) : IsAlpha []
  | one {a : Expr} (hp : AlphaRoot pα) (hx : a.hasX = false) (hr : ∀ s, a.Regular s)
      (h0 : Polynomial.eval₂ (Int.castRingHom ℂ) (a.val 0) (toPolynomial pα) = 0) : IsAlpha [a]

omit [Alpha pα] in
/-- Constants followed by the algebraic constant. -/
theorem IsAlpha.atomsOK {αs : List Expr} (h : IsAlpha pα αs) {A : List Expr}
    (hA : ∀ b ∈ A, b.hasX = false ∧ ∀ s, b.Regular s) : AtomsOK pα (A ++ αs) := by
  cases h with
  | none h =>
    subst h
    exact ⟨by simpa using hA, fun s => alphaAt_none _⟩
  | @one a _ hx hr h0 =>
    refine ⟨fun b hb => ?_, fun s => ⟨a.val 0, h0, fun i hi => ?_⟩⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hA b hb
      · rw [List.mem_singleton.1 hb]
        exact ⟨hx, hr⟩
    · simp only [isAlphaVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.length_append, List.length_singleton] at hi
      have hi' : (i : ℕ) = A.length := by omega
      simp only [atomVal, Fin.getElem_fin, hi', List.getElem_concat_length]
      exact Expr.val_eq_of_hasX a hx s 0

/-- The atoms are constants: no atom has `x`. -/
def AtomsConst (A : List Expr) : Prop := ∀ b ∈ A, b.hasX = false

theorem zw_spec {a z w : Expr} (h : zw a = some (z, w)) :
    (a = .exp z ∧ w = .exp z) ∨ (a = .log w ∧ z = .log w) := by
  cases a <;> simp only [zw, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  · exact Or.inl ⟨by rw [h.1], by rw [← h.2, h.1]⟩
  · exact Or.inr ⟨by rw [h.2], by rw [← h.1, h.2]⟩

theorem mem_terms {A : List Expr} : ∀ {B : List Expr} {ts : List (Term A.length)},
    terms A B = some ts → ∀ t ∈ ts, t.atom ∈ B ∧ zw t.atom = some (t.z, t.w) ∧
      constK A t.z = some t.zK ∧ constK A t.w = some t.wK
  | [], ts, h, t, ht => by
    simp only [terms, Option.some.injEq] at h
    subst h
    simp at ht
  | a :: B, ts, h, t, ht => by
    unfold terms at h
    split at h
    · obtain ⟨h1, h2⟩ := mem_terms h t ht
      exact ⟨List.mem_cons_of_mem a h1, h2⟩
    · rename_i z w hzw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨zK, hz, wK, hw, l, hl, rfl⟩ := h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨List.mem_cons_self, hzw, hz, hw⟩
      · obtain ⟨h1, h2⟩ := mem_terms hl t ht
        exact ⟨List.mem_cons_of_mem a h1, h2⟩

/-- The facts of a term at the values: constant and regular `z` and `e^z`, with
`exp z = e^z ≠ 0`. -/
structure Term.Good {m : ℕ} (t : Term m) : Prop where
  z_hasX : t.z.hasX = false
  w_hasX : t.w.hasX = false
  z_reg : ∀ s, t.z.Regular s
  w_reg : ∀ s, t.w.Regular s
  exp_z : ∀ s, Complex.exp (t.z.val s) = t.w.val s
  w_ne : ∀ s, t.w.val s ≠ 0
  atom_exp : isExpAtom t.atom = true → t.atom = .exp t.z

theorem good_of_zw {m : ℕ} {t : Term m} (h : zw t.atom = some (t.z, t.w))
    (hx : t.atom.hasX = false) (hr : ∀ s, t.atom.Regular s) : t.Good := by
  rcases zw_spec h with ⟨ha, hw⟩ | ⟨ha, hz⟩
  · rw [ha] at hx hr
    refine ⟨hx, by rw [hw]; exact hx, hr, by rw [hw]; exact hr, fun s => by rw [hw]; rfl,
      fun s => by rw [hw]; exact Complex.exp_ne_zero _, fun _ => ha⟩
  · rw [ha] at hx hr
    refine ⟨by rw [hz]; exact hx, hx, by rw [hz]; exact hr, fun s => (hr s).1, fun s => ?_,
      fun s => (hr s).2.ne_zero, fun he => by rw [ha] at he; simp [isExpAtom] at he⟩
    rw [hz]
    exact Complex.exp_log (hr s).2.ne_zero

theorem terms_good {A B : List Expr} (hA : AtomsOK pα A) (hB : B ⊆ A)
    {ts : List (Term A.length)} (h : terms A B = some ts) {t : Term A.length} (ht : t ∈ ts) :
    t.Good ∧ ∀ s, HasValue (atomVal A s) t.zK (t.z.val s) ∧
      HasValue (atomVal A s) t.wK (t.w.val s) := by
  obtain ⟨hmem, hzw, hz, hw⟩ := mem_terms h t ht
  have hg := good_of_zw hzw (hA.const _ (hB hmem)).1 (hA.const _ (hB hmem)).2
  exact ⟨hg, fun s => ⟨constK_hasValue A (hA.alpha s) _ hz (hg.z_reg s),
    constK_hasValue A (hA.alpha s) _ hw (hg.w_reg s)⟩⟩

theorem ratOfC_spec {m : ℕ} {c : K m} {q : ℚ} (h : ratOfC c = some q) : c = (q : K m) := by
  unfold ratOfC at h
  split at h
  · cases h
  · dsimp only at h
    split_ifs at h with hc
    cases h
    exact hc

theorem commonDen_pos {α : Type} (ps : List (α × ℚ)) : 0 < commonDen ps := by
  have key : ∀ (l : ℕ), 0 < l → 0 < ps.foldl (fun l p => Nat.lcm l p.2.den) l := by
    induction ps with
    | nil => exact fun l hl => hl
    | cons p ps ih => exact fun l hl => ih _ (Nat.lcm_pos hl p.2.den_pos)
  exact key 1 Nat.one_pos

/-- The factor of a term of an exponential's relation is `exp(q z)`. -/
theorem expFactor_val {m L : ℕ} (hL : L ≠ 0) {p : Term m × ℚ} (hg : p.1.Good)
    (hq : (p.2 * L).den = 1) (s : ℝ) :
    (expFactor L p).1.val s ^ (expFactor L p).2 = Complex.exp (p.2 * p.1.z.val s) := by
  have key : ∀ d : ℕ, d ≠ 0 → (p.2 * d).den = 1 →
      (Expr.exp (Expr.scaleE (1 / d) p.1.z)).val s ^ (p.2 * d).num =
        Complex.exp (p.2 * p.1.z.val s) := by
    intro d hd hq
    simp only [Expr.val, Expr.val_scaleE]
    rw [← Complex.exp_int_mul]
    congr 1
    have hn : ((p.2 * d).num : ℂ) = (p.2 : ℂ) * d := by
      exact_mod_cast Rat.intCast_num_of_den_eq_one hq
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [hn]
    push_cast
    field_simp
  unfold expFactor
  split_ifs with hd
  · rw [← hg.exp_z s, ← Complex.exp_int_mul]
    congr 2
    exact_mod_cast Rat.intCast_num_of_den_eq_one hd
  · exact key L hL hq
  · exact key _ p.2.den_nz (by rw [Rat.mul_den_eq_num]; rfl)

theorem expFactor_regular {m L : ℕ} {p : Term m × ℚ} (hg : p.1.Good) (s : ℝ) :
    (expFactor L p).1.Regular s ∧ (expFactor L p).1.val s ≠ 0 := by
  unfold expFactor
  split_ifs
  · exact ⟨hg.w_reg s, hg.w_ne s⟩
  all_goals exact ⟨Expr.regular_scaleE (hg.z_reg s), Complex.exp_ne_zero _⟩

/-- **The laws of an exponential relation** `c = Σᵢ qᵢ zᵢ` hold, over terms that are good and
have their values in `K`. -/
theorem expLaws_holds {A : List Expr} {c : Expr} {zc : K A.length}
    {ps : List (Term A.length × ℚ)}
    (hgood : ∀ p ∈ ps, p.1.Good ∧ ∀ s, HasValue (atomVal A s) p.1.zK (p.1.z.val s))
    (hc : ∀ s, HasValue (atomVal A s) zc (c.val s)) (h1 : zc = ratComb ps)
    (h3 : ¬ ps.any (fun p => (p.2 * commonDen ps).den != 1)) :
    ∀ l ∈ expLaws c ps, LawHolds l := by
  have hL := (commonDen_pos ps).ne'
  have hint : ∀ p ∈ ps, (p.2 * commonDen ps).den = 1 := by
    intro p hp
    by_contra hne
    exact h3 (List.any_eq_true.2 ⟨p, hp, by simpa using hne⟩)
  -- the relation at the values
  have hrel : ∀ s, c.val s = (ps.map fun p => (p.2 : ℂ) * p.1.z.val s).sum := by
    intro s
    have hv := hc s
    rw [h1, ratComb] at hv
    exact hv.unique (HasValue.list_sum hv.alphaAt fun p hp =>
      (hasValue_ratCast hv.alphaAt p.2).mul
      ((hgood p hp).2 s))
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · intro s
    refine ⟨?_, Expr.regular_prodPow fun f hf => ?_⟩
    · simp only [Expr.val]
      rw [hrel s, Complex.exp_list_sum, Expr.val_prodPow, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact (expFactor_val hL (hgood p hp).1 (hint p hp) s).symm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
      exact expFactor_regular (hgood p hp).1 s
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hp, hd⟩ := List.mem_filter.1 hp
    have hg := (hgood p hp).1
    have hexp : isExpAtom p.1.atom = true := (Bool.and_eq_true _ _ ▸ hd).1
    intro s
    refine ⟨?_, ⟨Expr.regular_scaleE (hg.z_reg s), fun _ => Complex.exp_ne_zero _⟩⟩
    simp only
    rw [hg.atom_exp hexp]
    simp only [Expr.val, Expr.val_scaleE, zpow_natCast, ← Complex.exp_nat_mul]
    congr 1
    have hL' : (commonDen ps : ℂ) ≠ 0 := by exact_mod_cast hL
    push_cast
    field_simp

/-- **The laws of an exponential.** When `z = Σᵢ qᵢ zᵢ`, or the relation solved for an earlier
exponential, is checked in `K`, the laws of `expCheck` hold. -/
theorem expCheck_laws {A B : List Expr} (hA : AtomsOK pα A) (hB : B ⊆ A) {c : Expr}
    {z : K A.length}
    (hz : constK A c = some z) (hcx : c.hasX = false) (hcr : ∀ s, c.Regular s)
    {ls : List (Expr × Expr)} (h : expCheck A B c z = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  unfold expCheck at h
  split at h
  · cases h
  rename_i ts hts
  split at h
  · cases h
  rename_i qs _
  dsimp only at h
  have hgood : ∀ p ∈ ts.zip qs, p.1.Good ∧ ∀ s, HasValue (atomVal A s) p.1.zK (p.1.z.val s) :=
    fun p hp => ⟨(terms_good hA hB hts (List.of_mem_zip hp).1).1,
      fun s => ((terms_good hA hB hts (List.of_mem_zip hp).1).2 s).1⟩
  have hc : ∀ s, HasValue (atomVal A s) z (c.val s) := fun s =>
    constK_hasValue A (hA.alpha s) c hz (hcr s)
  have hswap : ∀ {ls'}, swapLaws c z (ts.zip qs) = some ls' → ∀ l ∈ ls', LawHolds l := by
    -- the relation solved for an earlier exponential
    intro ls' hls
    unfold swapLaws at hls
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨t, ht, hls⟩ := hls
    split_ifs at hls with h4
    cases hls
    simp only [not_or, not_not] at h4
    obtain ⟨h4, h6⟩ := h4
    have htm : t ∈ ts.zip qs := List.mem_of_find?_eq_some ht
    refine expLaws_holds (fun p hp => ?_) (hgood t htm).2 h4 h6
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨good_of_zw rfl (by simpa [Expr.hasX] using hcx) (fun s => hcr s), hc⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact hgood p' (List.mem_filter.1 hp').1
  split_ifs at h with h1 h3 h2 h4
  · split at h <;> cases h
    exact hswap ‹_›
  · split at h <;> cases h
    · exact hswap ‹_›
    · exact expLaws_holds hgood hc (not_not.1 h1) h3
  · cases h
    exact expLaws_holds hgood hc (not_not.1 h1) h3

/-- The integer of an enclosure at `0` of a constant: a box narrower than `1` around an integer
value. -/
theorem branch_spec_of_hasX {e : Expr} (he : e.hasX = false) {k : ℤ} (h : e.branch 0 = some k)
    (n : ℤ) (s : ℝ) (hn : e.val s = n) : n = k :=
  Expr.branch_spec h n (by rw [Expr.val_eq_of_hasX e he _ s, hn])

theorem val_logR (r : ℚ) (s : ℝ) : (logR r).val s = Complex.log r := by
  unfold logR
  split_ifs with h
  · simp [Expr.val, h]
  · rfl

theorem regular_logR {r : ℚ} (hr : r ≠ 0) (s : ℝ) : (logR r).Regular s := by
  unfold logR
  split_ifs
  · trivial
  · exact Expr.regular_log_rat hr s

theorem hasX_logR (r : ℚ) : (logR r).hasX = false := by
  unfold logR
  split_ifs <;> rfl

theorem rootPow_spec {m : ℕ} {u : K m} : ∀ {fuel n : ℕ} {acc : K m} {N : ℕ} {r : ℚ},
    acc = u ^ n → rootPow u fuel n acc = some (N, r) → n ≤ N ∧ u ^ N = (r : K m)
  | 0, _, _, _, _, _, h => by simp [rootPow] at h
  | fuel + 1, n, acc, N, r, ha, h => by
    unfold rootPow at h
    split at h
    · rename_i r' hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, ha ▸ ratOfC_spec hr⟩
    · obtain ⟨h1, h2⟩ := rootPow_spec (by rw [ha, pow_succ]) h
      exact ⟨by omega, h2⟩

theorem powProd_pow {m : ℕ} (ps : List (Term m × ℤ)) (N : ℕ) :
    powProd (ps.map fun p => (p.1, p.2 * N)) = powProd ps ^ N := by
  induction ps with
  | nil => simp [powProd]
  | cons p ps ih =>
    simp only [powProd, List.map_cons, List.prod_cons, mul_pow] at ih ⊢
    rw [ih, zpow_mul, zpow_natCast]

/-- **The law of a logarithm.** When `c^M = r Πᵢ wᵢ^{kᵢ}` is checked in `K`, the law of
`logCheck` holds, with its integer fixed by the enclosure. -/
theorem logCheck_laws {A B : List Expr} (hA : AtomsOK pα A) (hB : B ⊆ A) {c : Expr}
    {w : K A.length}
    (hw : constK A c = some w) (hc : c.hasX = false) (hcr : ∀ s, (Expr.log c).Regular s)
    {ls : List (Expr × Expr)} (h : logCheck A B (.log c) w = .laws ls) :
    ∀ l ∈ ls, LawHolds l := by
  unfold logCheck at h
  split at h
  · cases h
  rename_i ts0 hts
  dsimp only at h
  split at h
  · cases h
  rename_i qs _
  split at h
  · cases h
  rename_i N r hN
  split_ifs at h with h1
  split at h
  · cases h
  rename_i k hk
  cases h
  simp only [not_or, not_not] at h1
  obtain ⟨hr0, hM0, hrel⟩ := h1
  set M₀ := commonDen ((ts0.filter fun t => (ratOfC t.wK).isNone).zip qs) with hMdef
  set ps₀ := (ts0.filter fun t => (ratOfC t.wK).isNone).zip
    (qs.map fun q : ℚ => (q * (M₀ : ℚ)).num) with hps
  obtain ⟨hN1, hN⟩ := rootPow_spec (pow_one _).symm hN
  replace hM0 : M₀ * N ≠ 0 := Nat.mul_ne_zero hM0 (by omega)
  replace hrel : w ^ (M₀ * N) = (r : K A.length) * powProd (ps₀.map fun p => (p.1, p.2 * N)) := by
    rw [pow_mul, hrel, mul_pow, hN, powProd_pow]
  set M := M₀ * N
  set ps := ps₀.map fun p => (p.1, p.2 * (N : ℤ)) with hps'
  set R := logSum r ps with hR
  have hgood : ∀ p ∈ ps, p.1.Good ∧ ∀ s, HasValue (atomVal A s) p.1.zK (p.1.z.val s) ∧
      HasValue (atomVal A s) p.1.wK (p.1.w.val s) :=
    fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact terms_good hA hB hts (List.mem_filter.1 (List.of_mem_zip hp').1).1
  clear_value ps M
  have hc0 : ∀ s, c.val s ≠ 0 := fun s => (hcr s).2.ne_zero
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  -- the relation at the values
  have hrelv : ∀ s, c.val s ^ M = r * (ps.map fun p => p.1.w.val s ^ p.2).prod := by
    intro s
    have hv := (constK_hasValue A (hA.alpha s) c hw (hcr s).1).pow M
    rw [hrel, powProd] at hv
    exact hv.unique ((hasValue_ratCast hv.alphaAt r).mul (HasValue.list_prod hv.alphaAt fun p hp =>
      ((hgood p hp).2 s).2.zpow p.2 fun _ => (hgood p hp).1.w_ne s))
  have hRval : ∀ s, R.val s = Complex.log r + (ps.map fun p => (p.2 : ℂ) * p.1.z.val s).sum := by
    intro s
    rw [hR, logSum, Expr.val_addE, val_logR, Expr.val_sumE, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp, Expr.val_scaleE, Rat.cast_intCast]
  have hexp : ∀ s, Complex.exp (M * Complex.log (c.val s)) = Complex.exp (R.val s) := by
    intro s
    rw [Complex.exp_nat_mul, Complex.exp_log (hc0 s), hrelv s, hRval s, Complex.exp_add,
      Complex.exp_log hr0', Complex.exp_list_sum, List.map_map]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp, Complex.exp_int_mul, (hgood p hp).1.exp_z s]
  have hRx : R.hasX = false := Expr.hasX_addE (hasX_logR r) (Expr.hasX_sumE fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact Expr.hasX_scaleE (hgood p hp).1.z_hasX)
  have hbx : (branchExpr M (.log c) R).hasX = false := by
    simp [branchExpr, Expr.hasX, hc, hRx, logNegOne]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have hpi : (2 : ℂ) * (Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  intro l hl
  rw [List.mem_singleton.1 hl]
  intro s
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp s)
  have hbv : (branchExpr M (.log c) R).val s = n := by
    simp only [branchExpr, Expr.val, Expr.val_logNegOne, Rat.cast_natCast, Rat.cast_ofNat]
    rw [hn]
    field_simp
    ring
  have hnk := branch_spec_of_hasX hbx hk n s hbv
  subst hnk
  refine ⟨?_, ?_⟩
  · have hR' : R.val s = M * Complex.log (c.val s) - n * (2 * Real.pi * Complex.I) :=
      eq_sub_of_add_eq hn.symm
    simp only [logLawRhs, Expr.val_scaleE, Expr.val_addE, Expr.val_logNegOne, Expr.val, hR']
    push_cast
    field_simp
    ring
  · exact Expr.regular_scaleE (Expr.regular_addE
      (Expr.regular_addE (regular_logR hr0 s) (Expr.regular_sumE fun e he => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        exact Expr.regular_scaleE ((hgood p hp).1.z_reg s)))
      (Expr.regular_scaleE (Expr.regular_logNegOne s)))

/-- The factors of a rational over the bases: each `n ≥ 2` is a base or coprime to the bases,
and their product is `|q|`. -/
theorem ratFactors_spec {B : List ℕ} {q : ℚ} {fs : List (ℕ × ℤ)} (h : ratFactors B q = some fs) :
    (∀ f ∈ fs, 2 ≤ f.1 ∧ (f.1 ∈ B ∨ ∀ b ∈ B, Nat.gcd f.1 b = 1)) ∧
      (fs.map fun f => (f.1 : ℚ) ^ f.2).prod = |q| := by
  unfold ratFactors at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hc
  exact ⟨fun f hf => by simpa using List.all_eq_true.1 h1 f hf, h2⟩

/-- A split of a base is at a proper factor. -/
theorem splitBase_spec {B : List ℕ} {q : ℚ} {b g : ℕ} (h : splitBase B q = some (b, g)) :
    g ∣ b ∧ 1 < g ∧ g < b := by
  unfold splitBase at h
  obtain ⟨b', -, hb'⟩ := List.exists_of_findSome?_eq_some h
  simp only at hb'
  split_ifs at hb' with h1 h2 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨Nat.gcd_dvd_right _ _, h2⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨Nat.gcd_dvd_right _ _, h2⟩

/-- **The split of a base** holds: `log b = log g + log (b / g)` for a proper factor `g`. -/
theorem splitLaw_holds {b g : ℕ} (h : g ∣ b ∧ 1 < g ∧ g < b) : LawHolds (splitLaw b g) := by
  obtain ⟨⟨c, rfl⟩, hg, hb⟩ := h
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  rw [splitLaw, Nat.mul_div_cancel_left c (by omega)]
  intro s
  refine ⟨?_, ⟨Expr.regular_log_rat (by exact_mod_cast (by omega : g ≠ 0)) s,
    Expr.regular_log_rat (by exact_mod_cast hc.ne') s⟩⟩
  have hg' : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hn : ∀ n : ℕ, (((n : ℚ)) : ℂ) = ((n : ℝ) : ℂ) := fun n => by simp
  simp only [Expr.val]
  rw [hn, hn, hn, Nat.cast_mul, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hg'.le,
    ← Complex.ofReal_log hc'.le, Real.log_mul hg'.ne' hc'.ne', Complex.ofReal_add]

/-- `Σ kᵢ log pᵢ = log Π pᵢ^{kᵢ}` for positive `pᵢ`. -/
theorem sum_log_eq {fs : List (ℕ × ℤ)} (h : ∀ f ∈ fs, f.1 ≠ 0) :
    (fs.map fun f => (f.2 : ℂ) * Complex.log ((f.1 : ℚ) : ℂ)).sum =
      (Real.log (fs.map fun f => (f.1 : ℝ) ^ f.2).prod : ℂ) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hf : (f.1 : ℝ) ≠ 0 := by exact_mod_cast h f List.mem_cons_self
    have hrest : (fs.map fun f => (f.1 : ℝ) ^ f.2).prod ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨g, hg, hg0⟩ := List.mem_map.1 h0
      have hg' : (g.1 : ℝ) ≠ 0 := by exact_mod_cast h g (List.mem_cons_of_mem f hg)
      exact zpow_ne_zero g.2 hg' hg0
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [ih fun g hg => h g (List.mem_cons_of_mem f hg), Real.log_mul (zpow_ne_zero _ hf) hrest,
      Real.log_zpow]
    have hc : (((f.1 : ℚ)) : ℂ) = ((f.1 : ℝ) : ℂ) := by simp
    rw [hc, ← Complex.ofReal_log (Nat.cast_nonneg _)]
    push_cast
    ring

/-- `Σₚ vₚ log p` over the factors of `q` has the value `log |q|` and is regular. -/
theorem sumLog_spec {B : List ℕ} {q : ℚ} {fs : List (ℕ × ℤ)} (hfs : ratFactors B q = some fs)
    (s : ℝ) :
    (Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1)))).val s =
      (Real.log |(q : ℝ)| : ℂ) ∧
    (Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1)))).Regular s := by
  obtain ⟨hf2, hprod⟩ := ratFactors_spec hfs
  have hf0 : ∀ f ∈ fs, f.1 ≠ 0 := fun f hf => by have := (hf2 f hf).1; omega
  refine ⟨?_, Expr.regular_sumE fun e he => ?_⟩
  · rw [Expr.val_sumE, List.map_map]
    have hl : (fs.map ((fun e => e.val s) ∘ fun f => Expr.scaleE f.2 (.log (.rat f.1)))) =
        fs.map fun f => (f.2 : ℂ) * Complex.log ((f.1 : ℚ) : ℂ) :=
      List.map_congr_left fun f _ => by simp [Expr.val_scaleE, Expr.val]
    rw [hl, sum_log_eq hf0]
    congr 2
    have := congrArg (Rat.castHom ℝ) hprod
    rw [map_list_prod, List.map_map] at this
    rw [← Rat.cast_abs, ← Rat.coe_castHom, ← this]
    congr 1
    exact List.map_congr_left fun f _ => by simp
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact Expr.regular_scaleE (Expr.regular_log_rat (by exact_mod_cast hf0 f hf) s)

/-- The canonical form of `log q` has the value `log q` and is regular. -/
theorem canonLog_spec {B : List ℕ} {q : ℚ} {r : Expr} (h : canonLog B q = some r) (hq : q ≠ 0)
    (s : ℝ) :
    r.val s = Complex.log q ∧ r.Regular s := by
  unfold canonLog at h
  split_ifs at h with h1 hneg
  · cases h
    subst h1
    exact ⟨by simp [Complex.log_neg_one], Expr.regular_logNegOne s⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fs, hfs, h⟩ := h
    obtain ⟨hSv, hSr⟩ := sumLog_spec hfs s
    split_ifs at h <;> cases h
    · exact ⟨rfl, Expr.regular_log_rat hq s⟩
    · refine ⟨?_, Expr.regular_addE hSr (Expr.regular_logNegOne s)⟩
      rw [Expr.val_addE, hSv, Expr.val_logNegOne]
      have hq' : ((q : ℂ)).re < 0 := by simpa using (Rat.cast_lt_zero (K := ℝ)).2 hneg
      rw [log_of_re_neg (by simp) hq']
      congr 3
      rw [abs_of_neg (by exact_mod_cast hneg)]
      simp
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fs, hfs, h⟩ := h
    obtain ⟨hSv, hSr⟩ := sumLog_spec hfs s
    split_ifs at h <;> cases h
    · exact ⟨rfl, Expr.regular_log_rat hq s⟩
    · refine ⟨?_, hSr⟩
      have hpos : (0 : ℝ) ≤ q := by exact_mod_cast le_of_not_gt hneg
      rw [hSv, abs_of_nonneg hpos, Complex.ofReal_log hpos]
      simp

namespace Expr

theorem ratValue_val : ∀ {a : Expr} {r : ℚ}, a.ratValue = some r → ∀ t, a.val t = r := by
  intro a r h t
  fun_induction Expr.ratValue a generalizing r with
  | case1 q => cases h; rfl
  | case2 a b iha ihb =>
    cases ha : a.ratValue <;> cases hb : b.ratValue <;> simp [ha, hb] at h
    subst h
    simp only [val, iha ha, ihb hb, Rat.cast_add]
  | case3 a b iha ihb =>
    cases ha : a.ratValue <;> cases hb : b.ratValue <;> simp [ha, hb] at h
    subst h
    simp only [val, iha ha, ihb hb, Rat.cast_mul]
  | case4 a ih =>
    cases ha : a.ratValue <;> simp [ha] at h
    subst h
    simp only [val, ih ha, Rat.cast_neg]
  | case5 a ih =>
    cases ha : a.ratValue <;> simp [ha] at h
    obtain ⟨-, rfl⟩ := h
    simp only [val, ih ha, Rat.cast_inv]
  | case6 a k ih =>
    cases ha : a.ratValue <;> simp [ha] at h
    obtain ⟨-, rfl⟩ := h
    simp only [val, ih ha, ratPow]
    split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hk)
      subst hn
      simp
  | case7 => cases h

namespace Keys

theorem mem_of_mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, f a = some b
  | [], _, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hb
  | a :: l, l', h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b', hb', bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hb'⟩
    · obtain ⟨a', ha', h⟩ := mem_of_mapM_some hbs hb
      exact ⟨a', List.mem_cons_of_mem a ha', h⟩

theorem ratRadical_spec {k : Expr} {q r : ℚ} (h : ratRadical k = some (q, r)) (s : ℝ) :
    k.val s = Complex.exp (q * Complex.log r) := by
  unfold ratRadical at h
  split at h
  · cases h
    simp only [val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg, Complex.log_neg_one]
    rw [show (1 / 2 : ℂ) * (Real.pi * Complex.I) = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  · rename_i q' a
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r', hr, rfl, rfl⟩ := h
    simp only [val, ratValue_val hr]
  · cases h

/-- The factors of a radical of a rational: `q · log r = Σ k log n` over them, with `n ≠ 0`. -/
theorem radicalFactors_spec {B : List ℕ} {q r : ℚ} {fs : List (ℚ × ℚ)}
    (h : radicalFactors B q r = some fs) : (∀ f ∈ fs, f.1 ≠ 0) ∧
      (fs.map fun f => (f.2 : ℂ) * Complex.log (f.1 : ℂ)).sum = q * Complex.log r := by
  unfold radicalFactors at h
  split_ifs at h with hr0 hneg
  all_goals
    obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, hprod⟩ := ratFactors_spec hgs
    have h0 : ∀ f ∈ gs, f.1 ≠ 0 := fun f hf => by have := (h2 f hf).1; omega
    have hsum : (gs.map fun f : ℕ × ℤ => (((f.2 * q : ℚ)) : ℂ) *
        Complex.log (((f.1 : ℚ)) : ℂ)).sum = q * (Real.log |(r : ℝ)| : ℂ) := by
      have hp := congrArg (Rat.castHom ℝ) hprod
      rw [map_list_prod, List.map_map] at hp
      rw [show |(r : ℝ)| = (Rat.castHom ℝ) |r| by simp, ← hp]
      have := sum_log_eq h0
      rw [show (gs.map ((Rat.castHom ℝ) ∘ fun f => (f.1 : ℚ) ^ f.2)) =
        gs.map fun f => (f.1 : ℝ) ^ f.2 from List.map_congr_left fun f _ => by simp, ← this,
        ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun f _ => by push_cast; ring)
  · refine ⟨fun f hf => ?_, ?_⟩
    · rcases List.mem_append.1 hf with hf | hf
      · rw [List.mem_singleton.1 hf]
        norm_num
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        simpa using h0 g hg
    · have hr' : ((r : ℂ)).re < 0 := by simpa using (Rat.cast_lt_zero (K := ℝ)).2 hneg
      rw [List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def] at hsum ⊢
      rw [hsum, log_of_re_neg (by simp) hr', abs_of_neg (by exact_mod_cast hneg)]
      simp [Complex.log_neg_one]
      ring
  · refine ⟨fun f hf => ?_, ?_⟩
    · simp only [List.nil_append] at hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      simpa using h0 g hg
    · have hpos : (0 : ℝ) ≤ r := by exact_mod_cast le_of_not_gt hneg
      rw [List.nil_append, List.map_map]
      simp only [Function.comp_def] at hsum ⊢
      rw [hsum, abs_of_nonneg hpos, Complex.ofReal_log hpos]
      simp

theorem baseRadical_spec {n : ℚ} (hn : n ≠ 0) {L : ℕ} (hL : L ≠ 0) (s : ℝ) :
    (baseRadical n L).val s = Complex.exp ((1 / L : ℚ) * Complex.log n) ∧
      (baseRadical n L).Regular s := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold baseRadical
  split_ifs with h1 h2
  · exact ⟨by simp [h1, val, Complex.exp_log hn'], trivial⟩
  · obtain ⟨rfl, rfl⟩ := h2
    exact ⟨ratRadical_spec (k := .I) (by simp [ratRadical]) s, trivial⟩
  · exact ⟨rfl, trivial, regular_log_rat hn s⟩

/-- **The laws of the radicals of rationals** hold. -/
theorem ratLaws_holds {ks : List Expr} : ∀ l ∈ ratLaws ks, LawHolds l := by
  intro l hl
  unfold ratLaws at hl
  dsimp only at hl
  split_ifs at hl
  · simp at hl
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 (List.mem_filter.1 hl).1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨⟨q, r⟩, hqr, fs, hfs, hk⟩ := hk
  split_ifs at hk with hd
  cases hk
  obtain ⟨h0, hsum⟩ := radicalFactors_spec hfs
  intro s
  have hspec := fun f hf (gs : List (ℚ × ℚ)) =>
    baseRadical_spec (h0 f hf) (L := baseIndex gs f.1) (commonDen_pos _).ne' s
  refine ⟨?_, regular_prodPow fun p hp => ?_⟩
  · rw [ratRadical_spec hqr, ← hsum, Complex.exp_list_sum, val_prodPow, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
    simp only [Function.comp]
    rw [(hspec f hf _).1, ← Complex.exp_int_mul]
    generalize hLe : baseIndex _ f.1 = L
    have hL : L ≠ 0 := hLe ▸ (commonDen_pos _).ne'
    have hd' : ((f.2 * L : ℚ)).den = 1 := by
      by_contra hne
      exact hd (List.any_eq_true.2 ⟨f, hf, by rw [hLe]; simpa using hne⟩)
    congr 1
    have hn := Rat.intCast_num_of_den_eq_one hd'
    have hn' := congrArg (Rat.cast (K := ℂ)) hn
    push_cast at hn' ⊢
    rw [hn']
    have hL' := (Nat.cast_ne_zero (R := ℂ)).2 hL
    field_simp
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := hspec f hf _
    exact ⟨h2, by rw [h1]; exact Complex.exp_ne_zero _⟩

/-- The logarithm of a constant that is not `0` is regular. -/
theorem regular_log_const {a : Expr} (hx : a.hasX = false) (h0 : ∀ s, a.val s ≠ 0)
    (hr : ∀ s, a.Regular s) (s : ℝ) : (Expr.log a).Regular s := by
  refine ⟨hr s, ?_⟩
  by_cases h : a.val s ∈ Complex.slitPlane
  · exact Or.inl h
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine Or.inr (Filter.Eventually.of_forall fun t => ?_)
    rw [val_eq_of_hasX a hx t s]
    refine ⟨h.2, lt_of_le_of_ne h.1 fun hre => h0 s (Complex.ext hre h.2)⟩

theorem generator_spec {k : Expr} (hk : k.isKey = true) (hr : ∀ s, k.Regular s) :
    (generator k).hasX = false ∧ ∀ s, (generator k).Regular s := by
  unfold isKey at hk
  split at hk
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨by simpa [generator, radicalKey, hasX] using hasX_of_isAlg _ hk, fun s => hr s⟩
  · cases hk

theorem primitive_spec (F : NumField) {gs : List Expr}
    (hg : ∀ g ∈ gs, g.hasX = false ∧ ∀ s, g.Regular s) :
    (primitive F gs).hasX = false ∧ ∀ s, (primitive F gs).Regular s := by
  unfold primitive
  dsimp only
  split
  · refine ⟨hasX_sumE fun e he => ?_, fun s => regular_sumE fun e he => ?_⟩
    all_goals
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      have := hg _ (List.of_mem_zip hp).1
    · exact hasX_scaleE this.1
    · exact regular_scaleE (this.2 s)
  · exact ⟨rfl, fun _ => trivial⟩

/-- `Σᵢ cᵢ (a / l)ⁱ` has the value of the coordinates `c` when `a = l θ`. -/
theorem polyAt_spec {θ : Hex.AlgebraicNumber} (c : Hex.QAdjoin θ) {l : ℚ} (hl : l ≠ 0) {a : Expr}
    {s : ℝ} (ha : a.val s = l * θ.toComplex) (h0 : a.val s ≠ 0) (hr : a.Regular s) :
    (polyAt c.coeffs l a).val s = coordVal c ∧ (polyAt c.coeffs l a).Regular s := by
  unfold polyAt
  refine ⟨?_, regular_sumE fun e he => ?_⟩
  · have hsum : ∀ (n : ℕ) (f : ℕ → ℂ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
      fun _ _ => rfl
    rw [val_sumE, List.map_map, coordVal_eq_sum, ← hsum]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
    simp only [Function.comp, val_scaleE, val_powE, ha, zpow_natCast, mul_pow]
    push_cast
    field_simp
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact regular_scaleE (regular_powE hr h0)

/-- **The laws of the algebraic keys** hold. -/
theorem laws_holds {ks : List Expr} (hks : ∀ k ∈ ks, k.isKey = true ∧ ∀ s, k.Regular s)
    {ls : List (Expr × Expr)} (h : laws ks = some ls) : ∀ l ∈ ls, LawHolds l := by
  unfold laws at h
  dsimp only at h
  set gs := (ks.map generator).dedup
  set F := NumField.ofKeys gs.toArray
  have hF : F.Valid := NumField.ofKeys_valid _
  set θ := primitive F gs
  obtain ⟨hx, hr⟩ := primitive_spec F (gs := gs) fun g hg => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hg)
    exact generator_spec (hks k hk).1 (hks k hk).2
  generalize (if (F.gen.approx 64).re.toRat < 0 then -(F.gen.p.leadingCoeff : ℚ)
    else (F.gen.p.leadingCoeff : ℚ)) = l at h
  by_cases h1 : (F.gen.isZero || θ.coords F != some F.gen.toQAdjoin) = true
  · simp [h1] at h
  by_cases h2 : l = 0
  · simp [h2] at h
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at h1
  obtain ⟨hz, hθ⟩ := h1
  have hv : ∀ s, θ.val s = F.gen.toComplex := fun s =>
    (coords_val hF hθ s).symm.trans (Hex.AlgebraicNumber.toQAdjoin_toComplex _)
  have hz0 : F.gen.toComplex ≠ 0 := fun h0 => by
    rw [(Hex.AlgebraicNumber.isZero_iff _).2 h0] at hz
    cases hz
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast h2
  have hα : ∀ s, (if l = 1 ∧ θ.isKey then θ else radicalKey (scaleE l θ) 1).val s =
      l * F.gen.toComplex ∧
      (if l = 1 ∧ θ.isKey then θ else radicalKey (scaleE l θ) 1).Regular s := by
    intro s
    have hv0 : ∀ s, (scaleE l θ).val s ≠ 0 := fun s => by
      rw [val_scaleE, hv]
      exact mul_ne_zero hl' hz0
    split_ifs with h3
    · exact ⟨by rw [hv, h3.1]; simp, hr s⟩
    · refine ⟨?_, trivial, regular_log_const (hasX_scaleE hx) hv0
        (fun s => regular_scaleE (hr s)) s⟩
      simp only [radicalKey, val, Nat.cast_one, div_one, Rat.cast_one, one_mul]
      rw [Complex.exp_log (hv0 s), val_scaleE, hv]
  intro p hp
  obtain ⟨k, hk, hkp⟩ := mem_of_mapM_some h hp
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hkp
  intro s
  obtain ⟨h3, h4⟩ := polyAt_spec c h2 (hα s).1
    (by rw [(hα s).1]; exact mul_ne_zero hl' hz0) (hα s).2
  exact ⟨(coords_val hF hc s).symm.trans h3.symm, h4⟩

end Keys

end Expr

/-- `π = −I log(−1)`. -/
theorem piLaw_holds : LawHolds piLaw := fun s => by
  refine ⟨?_, trivial, Expr.regular_logNegOne s⟩
  simp only [piLaw, Expr.val, Expr.val_logNegOne]
  linear_combination (Real.pi : ℂ) * Complex.I_mul_I

/-- **The laws of a candidate** hold, when the atoms before it and the candidate are constants,
regular everywhere. -/
theorem checkAtom_laws {αs A : List Expr} (hA : AtomsOK pα (A ++ αs)) {a : Expr}
    (ha : a.hasX = false) (har : ∀ s, a.Regular s) {ls : List (Expr × Expr)}
    (h : checkAtom pα αs A a = .laws ls) :
    ∀ l ∈ ls, LawHolds l := by
  unfold checkAtom at h
  split at h
  · split_ifs at h
    cases h
    simpa using piLaw_holds
  · split at h
    · cases h
    · rename_i z hz
      exact expCheck_laws hA (List.subset_append_left A αs) hz (by simpa [Expr.hasX] using ha) har h
  · rename_i c
    split at h
    · cases h
    rename_i w hw
    split_ifs at h with hw0
    split at h
    · rename_i q hq
      split at h
      · rename_i b g hbg
        cases h
        intro l hl
        rw [List.mem_singleton.1 hl]
        exact splitLaw_holds (splitBase_spec hbg)
      split at h
      · cases h
      rename_i r hr
      split_ifs at h with hra hq1
      · cases h
        simpa using piLaw_holds
      cases h
      have hwq := ratOfC_spec hq
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hw0 (by rw [hwq, Rat.cast_zero])
      intro l hl
      rw [List.mem_singleton.1 hl]
      intro s
      have hcv : c.val s = q :=
        (constK_hasValue _ (hA.alpha s) c hw (har s).1).unique
          (by rw [hwq]; exact hasValue_ratCast (hA.alpha s) q)
      obtain ⟨h1, h2⟩ := canonLog_spec hr hq0 s
      exact ⟨by simp only [Expr.val, hcv, h1], h2⟩
    · exact logCheck_laws hA (List.subset_append_left A αs) hw (by simpa [Expr.hasX] using ha) har h
  · cases h

/-- A constant joins a list of constants. -/
theorem const_append {A : List Expr} (hA : ∀ b ∈ A, b.hasX = false ∧ ∀ s, b.Regular s) {a : Expr}
    (ha : a.hasX = false ∧ ∀ s, a.Regular s) :
    ∀ b ∈ A ++ [a], b.hasX = false ∧ ∀ s, b.Regular s := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact hA b hb
  · rw [List.mem_singleton.1 hb]
    exact ha

/-- The laws of the first candidate that fails its check hold. -/
theorem passFrom_laws {αs : List Expr} {hα : ∀ A : List Expr, AlphaFits pα (A ++ αs).length}
    (h0 : IsAlpha pα αs) : ∀ {A cs : List Expr} {ls : List (Expr × Expr)},
    (∀ b ∈ A, b.hasX = false ∧ ∀ s, b.Regular s) →
    (∀ a ∈ cs, a.hasX = false ∧ ∀ s, a.Regular s) → passFrom αs hα A cs = .laws ls →
      ∀ l ∈ ls, LawHolds l
  | _, [], _, _, _, h => by simp [passFrom] at h
  | A, a :: cs, ls, hA, hcs, h => by
    unfold passFrom at h
    have ha := hcs a List.mem_cons_self
    split at h
    · exact passFrom_laws h0 (const_append hA ha)
        (fun b hb => hcs b (List.mem_cons_of_mem a hb)) h
    · rename_i hc
      cases h
      exact checkAtom_laws (h0.atomsOK hA) ha.1 ha.2 hc
    · cases h

/-- The atoms of a pass are the earlier ones, candidates, and the algebraic constant. -/
theorem passFrom_field {αs : List Expr} {hα : ∀ A : List Expr, AlphaFits pα (A ++ αs).length} :
    ∀ {A cs : List Expr} {C : ConstField}, passFrom αs hα A cs = .field C →
      ∃ A', C = @ConstField.mk (A' ++ αs) pα _ (hα A') ∧ ∀ b ∈ A', b ∈ A ∨ b ∈ cs
  | A, [], C, h => by
    simp only [passFrom, Pass.field.injEq] at h
    exact ⟨A, h.symm, fun b hb => Or.inl hb⟩
  | A, a :: cs, C, h => by
    unfold passFrom at h
    split at h
    · obtain ⟨A', hC, hA'⟩ := passFrom_field h
      refine ⟨A', hC, fun b hb => ?_⟩
      rcases hA' b hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.2 (Or.inl (List.mem_singleton.1 h)))
      · exact Or.inr (List.mem_cons_of_mem a h)
    · cases h
    · cases h

theorem candidates_ok {e : Expr} {t : ℝ} (he : e.Regular t) :
    ∀ a ∈ e.candidates [], a.hasX = false ∧ ∀ s, a.Regular s := by
  intro a ha
  rcases Expr.mem_candidates e ha with h | h
  · simp at h
  · exact ⟨h.1, fun s => Expr.Regular.of_hasX a h.1 (h.2 t he)⟩

/-- The keys of an integrand are constants, regular everywhere. -/
theorem keys_ok {e : Expr} {t : ℝ} (he : e.Regular t) :
    ∀ k ∈ e.keys [], k.isKey = true ∧ ∀ s, k.Regular s := by
  intro k hk
  obtain ⟨h1, h2⟩ := (Expr.mem_keys e hk).resolve_left (by simp)
  exact ⟨h1, fun s => Expr.Regular.of_hasX k (Expr.hasX_of_isAlg k (Expr.isAlg_of_isKey h1))
    (h2 t he)⟩

/-- Hex's number is a root of its polynomial. -/
theorem eval_p (v : Hex.AlgebraicNumber) :
    (toPolynomial v.p).eval₂ (Int.castRingHom ℂ) v.toComplex = 0 := by
  have h := HexRootsTheory.RefinedIsolation.isRoot v.rep
  rw [← Polynomial.eval_map]
  exact h

/-- A key whose minimal polynomial is monic is an algebraic constant of the constants. -/
theorem isAlpha_key {k : Expr} (hk : k.isKey = true) (hr : ∀ s, k.Regular s)
    {v : Hex.AlgebraicNumber} (hv : k.algebraic = some v) (h : v.p.leadingCoeff = 1) :
    IsAlpha v.p [k] :=
  .one (alphaRoot_of_monic v h) (Expr.hasX_of_isAlg k (Expr.isAlg_of_isKey hk)) hr
    (by rw [← Expr.algebraic_val hv 0]; exact eval_p v)

/-- **The outcomes of a pass**: the laws of the keys, or the checks of the candidates with an
algebraic constant, none or a key. -/
theorem pass_cases {e : Expr} {r : Pass} (h : pass e = r) :
    (∃ ls, r = .laws ls ∧ (ls = Expr.Keys.ratLaws (e.keys []) ∨
      Expr.Keys.laws (e.keys []) = some ls)) ∨ (∃ s, r = .refused s) ∨
    (∃ (αs : List Expr) (pα : Hex.DensePoly ℤ) (_ : Alpha pα)
      (hα : ∀ A : List Expr, AlphaFits pα (A ++ αs).length),
      passFrom αs hα [] (e.candidates []) = r ∧ (∀ a ∈ αs, a.hasX = false) ∧
        ∀ t, e.Regular t → IsAlpha pα αs) := by
  have hkeys : ∀ {ks}, e.keys [] = ks → passKeys ks = r →
      (∃ ls, r = .laws ls ∧ (ls = Expr.Keys.ratLaws (e.keys []) ∨
        Expr.Keys.laws (e.keys []) = some ls)) ∨ (∃ s, r = .refused s) := by
    intro ks hks h
    unfold passKeys at h
    split at h
    · rename_i ls hls
      exact Or.inl ⟨ls, h.symm, Or.inr (hks ▸ hls)⟩
    · exact Or.inr ⟨_, h.symm⟩
  unfold pass at h
  split at h
  · exact Or.inr (Or.inr ⟨[], 0, Alpha.none, fun _ => AlphaFits.none, h, by simp,
      fun _ _ => .none rfl⟩)
  · rename_i k ks hks
    dsimp only at h
    split_ifs at h with h1 h2 h3
    · exact Or.inl ⟨_, h.symm, Or.inl (by rw [hks])⟩
    · exact Or.inr (Or.inl ⟨_, h.symm⟩)
    · exact (hkeys hks h).imp_right Or.inl
    · have hks' : ks = [] := not_not.1 h3
      subst hks'
      split at h
      · exact Or.inr (Or.inl ⟨_, h.symm⟩)
      rename_i v hv
      split_ifs at h with h4
      · have hmem : k ∈ e.keys [] := by simp [hks]
        refine Or.inr (Or.inr ⟨[k], v.p, ⟨.inr (alphaRoot_of_monic v h4.1)⟩, _, h, ?_,
          fun t ht => isAlpha_key (keys_ok ht k hmem).1 (keys_ok ht k hmem).2 hv h4.1⟩)
        intro a ha
        rw [List.mem_singleton.1 ha]
        have := ((Expr.mem_keys e hmem).resolve_left (by simp)).1
        exact Expr.hasX_of_isAlg k (Expr.isAlg_of_isKey this)
      · exact (hkeys hks h).imp_right Or.inl

/-- **The laws of a pass** hold, for an integrand regular somewhere. -/
theorem pass_laws {e : Expr} {t : ℝ} (he : e.Regular t) {ls : List (Expr × Expr)}
    (h : pass e = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  rcases pass_cases h with ⟨ls', h, rfl | hls⟩ | ⟨s, h⟩ | ⟨αs, pα, _, hα, h, -, h0⟩
  · cases h
    exact Expr.Keys.ratLaws_holds
  · cases h
    exact Expr.Keys.laws_holds (keys_ok he) hls
  · cases h
  · exact passFrom_laws (h0 t he) (fun b hb => by simp at hb) (candidates_ok he) h

/-- The atoms of a pass are constants, regular everywhere, with a root of `pα` for `α`. -/
theorem pass_atoms {e : Expr} {t : ℝ} (he : e.Regular t) {C : ConstField}
    (h : pass e = .field C) : AtomsOK C.pα C.A := by
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨αs, pα, _, hα, h, -, h0⟩
  · cases h
  · cases h
  · obtain ⟨A', rfl, hA'⟩ := passFrom_field h
    exact (h0 t he).atomsOK fun b hb =>
      candidates_ok he b ((hA' b hb).resolve_left (by simp))

/-- The atoms of a pass are constants, for any integrand. -/
theorem pass_atomsConst {e : Expr} {C : ConstField} (h : pass e = .field C) :
    AtomsConst C.A := by
  have hc : ∀ b ∈ e.candidates [], b.hasX = false := fun b hb =>
    ((Expr.mem_candidates e hb).resolve_left (by simp)).1
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨αs, pα, _, hα, h, hαs, -⟩
  · cases h
  · cases h
  · obtain ⟨A', rfl, hA'⟩ := passFrom_field h
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hc b ((hA' b hb).resolve_left (by simp))
    · exact hαs b hb

/-- **The constants.** The integrand rewritten by the laws of its constants has the values of
the input and is regular where the input is, and its last pass gives the field. -/
theorem constants_spec : ∀ {fuel : ℕ} {e e' : Expr} {C : ConstField} {t : ℝ},
    constants fuel e = .ok (e', C) → e.Regular t →
      (∀ s, e'.val s = e.val s) ∧ (∀ s, e.Regular s → e'.Regular s) ∧ pass e' = .field C
  | 0, _, _, _, _, h, _ => by simp [constants] at h
  | fuel + 1, e, e', C, t, h, he => by
    unfold constants at h
    split at h
    · rename_i C' hp
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => rfl, fun _ hs => hs, hp⟩
    · rename_i ls hp
      have hl := pass_laws he hp
      obtain ⟨h1, h2, h3⟩ := constants_spec h (Expr.regular_rewriteC hl he)
      exact ⟨fun s => (h1 s).trans (Expr.val_rewriteC hl e s),
        fun s hs => h2 s (Expr.regular_rewriteC hl hs), h3⟩
    · cases h

section Complete

variable {m : ℕ}

/-- When `solveRows` finds no solution of rational rows with first coordinate `1`, every
rational vector with first coordinate `1` fails some row. -/
theorem solveRows_rat_none {rows : List (List ℚ)} {n : ℕ}
    (h : solveRows (nc := 0) (rows.map (List.map fun q : ℚ => (q : K 0))) (n + 1) [1] = none)
    (a : List ℚ) (ha : a.length = n + 1) (ha1 : a.head? = some 1) :
    ∃ r ∈ rows, rowValue r a ≠ 0 := by
  obtain ⟨row, hrow, hne⟩ := solveRows_none (K 0) h (by simp) (a.map fun q : ℚ => (q : K 0))
    (by simp [ha]) (fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      cases a with
      | nil => simp at ha1
      | cons b a =>
        simp only [List.head?_cons, Option.some.injEq] at ha1
        simp [ha1])
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
  refine ⟨r, hr, fun h0 => hne ?_⟩
  have hid : ∀ l : List (K 0), l.map (algebraMap (K 0) (K 0)) = l := fun l => by simp
  rw [hid]
  have := listDot_map (Rat.castHom (K 0)) r a
  simp only [Rat.coe_castHom] at this
  change listDot (r.map Rat.cast) (a.map Rat.cast) = (0 : K 0)
  rw [this]
  change ((rowValue r a : ℚ) : K 0) = 0
  rw [h0, Rat.cast_zero]

/-- A product of integer powers of nonzero elements is nonzero. -/
theorem prod_zpow_ne_zero : ∀ (xs : List (K m)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
    (List.zipWith (fun x k => x ^ k) xs ks).prod ≠ 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, k :: ks, h => by
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact mul_ne_zero (zpow_ne_zero k (h x List.mem_cons_self))
      (prod_zpow_ne_zero xs ks fun y hy => h y (List.mem_cons_of_mem x hy))

theorem zipWith_neg_sum (qs : List ℚ) (zs : List (K m)) :
    (List.zipWith (fun (a : ℚ) (c : K m) => (a : K m) * c) (qs.map fun q => -q) zs).sum =
      -(List.zipWith (fun (q : ℚ) (v : K m) => (q : K m) * v) qs zs).sum := by
  induction qs generalizing zs with
  | nil => simp
  | cons q qs ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, Rat.cast_neg]
      ring

/-- **No rational relation.** When `ratRelation` finds none, `z` is outside the `ℚ`-span of the
`zᵢ` in `K`. -/
theorem ratRelation_none [AlphaFits pα m] {z : K m} {zs : List (K m)} (h : ratRelation z zs = none)
    (qs : List ℚ) (hq : qs.length = zs.length) :
    z ≠ (List.zipWith (fun (q : ℚ) (v : K m) => (q : K m) * v) qs zs).sum := by
  intro hz
  unfold ratRelation at h
  obtain ⟨r, hr, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h)
    (1 :: qs.map fun q => -q) (by simp [hq]) rfl
  have hall := (ratRows_iff_field (RingHom.id (K m)) Function.injective_id (z :: zs)
    (1 :: qs.map fun q => -q) (by simp [hq])).2 (by
      simp only [List.zipWith_cons_cons, List.sum_cons, Rat.cast_one, one_mul, RingHom.id_apply]
      rw [zipWith_neg_sum, ← hz, add_neg_cancel])
  exact hne (hall r hr)

/-- The logarithmic derivative of `x^k`. -/
theorem logDer_zpow (D : Derivation ℤ (K m) (K m)) {x : K m} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rw [Derivation.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ hx]
  field_simp

/-- The logarithmic derivative of `Πᵢ xᵢ^{kᵢ}`. -/
theorem logDer_prod (D : Derivation ℤ (K m) (K m)) :
    ∀ (xs : List (K m)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
      D (List.zipWith (fun x k => x ^ k) xs ks).prod /
          (List.zipWith (fun x k => x ^ k) xs ks).prod =
        (List.zipWith (fun x (k : ℤ) => (k : K m) * (D x / x)) xs ks).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, k :: ks, h => by
    have hx := h x List.mem_cons_self
    have hrest := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hp := prod_zpow_ne_zero xs ks hrest
    simp only [List.zipWith_cons_cons, List.prod_cons, List.sum_cons]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← logDer_prod D xs ks hrest,
      ← logDer_zpow D hx k]
    field_simp
    ring

/-- A rational constant has derivative `0`. -/
theorem der_ratCast (D : Derivation ℤ (K m) (K m)) (q : ℚ) : D (q : K m) = 0 := by
  have hq : ((q.den : ℤ) : K m) * (q : K m) = (q.num : K m) := by
    rw [Int.cast_natCast]
    exact_mod_cast Rat.den_mul_eq_num q
  have h := congrArg D hq
  rw [Derivation.leibniz, Derivation.map_intCast, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast q.den_ne_zero)

/-- `Σᵢ (−kᵢ / M) uᵢ = −(Σᵢ kᵢ uᵢ) / M`, for the logarithmic derivatives `uᵢ = D wᵢ / wᵢ`. -/
theorem zipWith_logCoeffs_sum (D : K m → K m) {M : ℕ} (hM : (M : K m) ≠ 0) :
    ∀ (ks : List ℤ) (ws : List (K m)),
      (List.zipWith (fun (a : ℚ) (c : K m) => (a : K m) * c)
          (ks.map fun k : ℤ => -((k : ℚ) / M)) (ws.map fun v => D v / v)).sum =
        -(List.zipWith (fun x (k : ℤ) => (k : K m) * (D x / x)) ws ks).sum / M
  | [], _ => by simp
  | _ :: _, [] => by simp
  | k :: ks, v :: ws => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [zipWith_logCoeffs_sum D hM ks ws]
    push_cast
    field_simp
    ring

/-- **No multiplicative relation.** When `logRelation` finds none, no power `w^M` is a rational
times a product of integer powers of the `wᵢ` in `K`. -/
theorem logRelation_none [AlphaFits pα m] {w : K m} {ws : List (K m)} (h : logRelation w ws = none)
    (hw : w ≠ 0) (hws : ∀ v ∈ ws, v ≠ 0) {M : ℕ} (hM : M ≠ 0) (r : ℚ) (ks : List ℤ)
    (hks : ks.length = ws.length) :
    w ^ M ≠ (r : K m) * (List.zipWith (fun x k => x ^ k) ws ks).prod := by
  intro he
  unfold logRelation at h
  set a : List ℚ := 1 :: ks.map fun k : ℤ => -((k : ℚ) / M) with ha
  obtain ⟨row, hrow, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h) a
    (by simp [ha, hks]) rfl
  obtain ⟨t, -, hrow⟩ := List.mem_flatMap.1 hrow
  have hM' : (M : K m) ≠ 0 := by exact_mod_cast hM
  let D := K.derivation (n := m) (ng := m) fun i => if i = t then (1 : K m) else 0
  have hD : ∀ x, partialK t x = D x := fun x => rfl
  have hr0 : (r : K m) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact pow_ne_zero M hw he
  -- the logarithmic derivatives of the two sides
  have hlog : (M : K m) * (D w / w) =
      (List.zipWith (fun x (k : ℤ) => (k : K m) * (D x / x)) ws ks).sum := by
    have h1 := logDer_zpow D hw (M : ℤ)
    rw [zpow_natCast, he, Derivation.leibniz, der_ratCast, smul_zero, add_zero, smul_eq_mul,
      mul_div_mul_left _ _ hr0, logDer_prod D ws ks hws] at h1
    rw [h1, Int.cast_natCast]
  have hall := (ratRows_iff_field (RingHom.id (K m)) Function.injective_id
    ((w :: ws).map fun v => partialK t v / v) a (by simp [ha, hks])).2 (by
      simp only [ha, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Rat.cast_one,
        one_mul, RingHom.id_apply, hD]
      have hz := zipWith_logCoeffs_sum (fun v => D v) hM' ks ws
      rw [hz, ← hlog]
      field_simp
      ring)
  exact hne (hall row hrow)

/-- **A passing exponential.** Its `z` is outside the `ℚ`-span of the `z` of the earlier atoms
in `K`. -/
theorem expCheck_atom {A B : List Expr} [AlphaFits pα A.length] {c : Expr} {z : K A.length}
    (h : expCheck A B c z = .atom) :
    ∃ ts, terms A B = some ts ∧ ∀ qs : List ℚ, qs.length = ts.length →
      z ≠ (List.zipWith (fun (q : ℚ) (v : K A.length) => (q : K A.length) * v) qs
        (ts.map (·.zK))).sum := by
  unfold expCheck at h
  split at h
  · cases h
  rename_i ts hts
  split at h
  · rename_i hrel
    exact ⟨ts, hts, fun qs hq => ratRelation_none hrel qs (by simp [hq])⟩
  · dsimp only at h
    split_ifs at h
    all_goals split at h <;> cases h

/-- **A passing logarithm.** No power of its argument is a rational times a product of integer
powers of the `e^z` of the earlier atoms that are not rational, in `K`. -/
theorem logCheck_atom {A B : List Expr} [AlphaFits pα A.length] (hA : AtomsOK pα A) (hB : B ⊆ A)
    {a : Expr} {w : K A.length} (hw : w ≠ 0) (h : logCheck A B a w = .atom) :
    ∃ ts, terms A B = some ts ∧ ∀ {M : ℕ}, M ≠ 0 → ∀ (r : ℚ) (ks : List ℤ),
      ks.length = (ts.filter fun t => (ratOfC t.wK).isNone).length →
      w ^ M ≠ (r : K A.length) * (List.zipWith (fun x k => x ^ k)
        ((ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)) ks).prod := by
  unfold logCheck at h
  split at h
  · cases h
  rename_i ts hts
  dsimp only at h
  split at h
  · rename_i hrel
    refine ⟨ts, hts, fun hM r ks hks => logRelation_none hrel hw (fun v hv => ?_) hM r ks
      (by simpa using hks)⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hg, hval⟩ := terms_good hA hB hts (List.mem_filter.1 ht).1
    intro h0
    have h1 := (hval 0).2
    rw [h0] at h1
    exact hg.w_ne 0 (h1.unique (hasValue_zero h1.alphaAt))
  · split at h
    · cases h
    · split_ifs at h
      split at h <;> cases h

end Complete

end SympyProofs.Calculus.RischExpLogDecide
