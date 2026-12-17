module

public import SympyProofs.Calculus.RischExpLogDecide.Independence.Pass
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Relations
public import SympyProofs.Calculus.RischExpLog.Field.Lift
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Algebra.Hom.Rat
public import SympyProofs.Calculus.RischExpLogDecide.Constants.Alpha

/-! The constants at independent values, and the checks of the atoms there.

* **The embedding** (`K.evalAt`). At algebraically independent `v`, evaluation is injective on
  the polynomials over `ℤ`, so it extends to their field of fractions `K m`: an embedding of
  fields into `ℂ` that sends each generator `i` to `v i`, and each element with a value at `v`
  to that value (`HasValue.evalAt`). Its image is in `ℚ(v)` and misses `i`, as `K m` has no
  square root of `−1` (`K.sq_add_one_ne_zero`).
* **The `z` of an atom** (`atomZ`), with `e^z` its value or argument: `log(−1) = iπ` for `π`, the
  argument of an exponential, and a logarithm itself.
* **The checks at the values.** With the atoms before it independent, the checks of a new atom
  hold at the values, as `K` embeds:
  * `expCheck_val`: the argument of an exponential is outside the `ℚ`-span of the earlier `z`.
    A multiple of `iπ` in a relation would put `i` in the image of `K`.
  * `logCheck_val`: no power of the argument of a logarithm is a relation over the earlier
    `e^z`. The rational `e^z` drop out. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

section Embedding

variable {m : ℕ} {v : Fin m → ℂ}

/-- Without an algebraic constant the representatives are the polynomials over `ℤ`. -/
noncomputable def RepRing.noneEquiv : RepRing (0 : Hex.DensePoly ℤ) m ≃+* MvPolynomial (Fin m) ℤ :=
  (Ideal.quotEquivOfEq ((RingHom.injective_iff_ker_eq_bot _).mp
    (repEval_injective_of_alphaDeg alphaDeg_none))).trans (RingEquiv.quotientBot _)

/-- `K m` as the field of fractions of the polynomials over `ℤ`. -/
noncomputable def K.intEquiv : K m ≃+* Model ℤ m :=
  K.equiv.trans (IsFractionRing.ringEquivOfRingEquiv (RepRing.noneEquiv (m := m)))

theorem K.intEquiv_ofPoly (p : Poly m) :
    K.intEquiv (K.ofPoly p) =
      algebraMap (MvPolynomial (Fin m) ℤ) (Model ℤ m) (HexMvPolyTheory.toMvPolynomial p) := by
  rw [K.intEquiv, RingEquiv.trans_apply, K.equiv_apply, K.toModel_ofPoly, Poly.toModel,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- **Evaluation on `K m`** at algebraically independent `v`: `K m` is the field of fractions of
the polynomials over `ℤ`, on which evaluation at `v` is injective. -/
noncomputable def K.evalAt (hv : AlgebraicIndependent ℚ v) : K m →+* ℂ :=
  (IsFractionRing.lift (A := MvPolynomial (Fin m) ℤ) (K := Model ℤ m)
    (g := (MvPolynomial.aeval v).toRingHom)
    (hv.restrictScalars (R := ℤ) Int.cast_injective)).comp K.intEquiv.toRingHom

theorem K.evalAt_ofPoly (hv : AlgebraicIndependent ℚ v) (p : Poly m) :
    K.evalAt hv (K.ofPoly p) = polyAt v p := by
  simp only [K.evalAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    K.intEquiv_ofPoly]
  exact IsFractionRing.lift_algebraMap _ _

/-- An element with a value at `v` evaluates to it. -/
theorem HasValue.evalAt (hv : AlgebraicIndependent ℚ v) {x : K m} {z : ℂ} (h : HasValue v x z) :
    K.evalAt hv x = z := by
  obtain ⟨p, q, -, rfl, rfl⟩ := h
  rw [map_div₀, K.evalAt_ofPoly, K.evalAt_ofPoly]

theorem K.evalAt_gen (hv : AlgebraicIndependent ℚ v) (i : Fin m) : K.evalAt hv (K.gen i) = v i :=
  (hasValue_gen i).evalAt hv

/-- **No square root of `−1` in `K m`.** From `(p / q)² + 1 = 0`, `p² + q² = 0` over `ℤ`, which
fails at a point where `q ≠ 0`. -/
theorem K.sq_add_one_ne_zero (x : K m) : x ^ 2 + 1 ≠ 0 := by
  intro h
  obtain ⟨p, q, hq, hx⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℤ) (K.intEquiv x)
  have hq0 : algebraMap (MvPolynomial (Fin m) ℤ) (Model ℤ m) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have h1 : (K.intEquiv x) ^ 2 + 1 = 0 := by
    rw [← map_pow, ← map_one K.intEquiv, ← map_add, h, map_zero]
  rw [← hx, div_pow, div_add_one (pow_ne_zero 2 hq0), div_eq_zero_iff] at h1
  have h2 : p ^ 2 + q ^ 2 = 0 := by
    refine IsFractionRing.injective (MvPolynomial (Fin m) ℤ) (Model ℤ m) ?_
    rw [map_add, map_pow, map_pow, map_zero]
    exact h1.resolve_right (pow_ne_zero 2 hq0)
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℤ, MvPolynomial.eval a q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact nonZeroDivisors.ne_zero hq (MvPolynomial.funext fun a => by simp [hall a])
  have h3 := congrArg (MvPolynomial.eval a) h2
  rw [map_add, map_pow, map_pow, map_zero] at h3
  have : 0 < MvPolynomial.eval a q ^ 2 := by positivity
  nlinarith [sq_nonneg (MvPolynomial.eval a p)]

/-- `i` is not the value of an element of `K m`. -/
theorem K.evalAt_ne_I (hv : AlgebraicIndependent ℚ v) (x : K m) : K.evalAt hv x ≠ Complex.I := by
  intro h
  apply K.sq_add_one_ne_zero x
  apply (K.evalAt hv).injective
  rw [map_add, map_pow, map_one, h, Complex.I_sq, map_zero]
  ring

theorem aeval_mem_adjoin (P : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v P ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)

/-- A value at `v` lies in `ℚ(v)`. -/
theorem HasValue.mem_adjoin {x : K m} {z : ℂ} (h : HasValue v x z) :
    z ∈ IntermediateField.adjoin ℚ (Set.range v) := by
  obtain ⟨p, q, -, -, rfl⟩ := h
  exact div_mem (aeval_mem_adjoin _) (aeval_mem_adjoin _)

end Embedding

/-- The `z` of an atom at the values, with `e^z` its value or its argument: `log(−1) = iπ` for
`π`, the argument of an exponential, and a logarithm itself. -/
noncomputable def atomZ : Expr → ℂ
  | .pi => Complex.log (-1)
  | .exp c => c.val 0
  | .log c => Complex.log (c.val 0)
  | _ => 0

theorem atomZ_of_zw {a z w : Expr} (h : zw a = some (z, w)) : atomZ a = z.val 0 := by
  rcases zw_spec h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl

section Checks

variable {P : List Expr}

/-- The atoms are `π`, exponentials and logarithms. -/
def AtomForms (P : List Expr) : Prop := ∀ b ∈ P, b = .pi ∨ ∃ z w, zw b = some (z, w)

theorem atomZ_subset (hP : AtomsOK P) (hform : AtomForms P) {ts : List (Term P.length)}
    (hts : terms P P = some ts) (hv : AlgebraicIndependent ℚ (atomVal P 0)) :
    atomZ '' {b | b ∈ P} ⊆ K.evalAt hv '' {y | y ∈ ts.map (·.zK)} ∪
      {z | Expr.pi ∈ P ∧ z = Complex.log (-1)} := by
  rintro _ ⟨b, hb, rfl⟩
  rcases hform b hb with rfl | ⟨z, w, hzw⟩
  · exact Or.inr ⟨hb, rfl⟩
  · obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    refine Or.inl ⟨t.zK, List.mem_map_of_mem ht, ?_⟩
    rw [atomZ_of_zw hzw]
    exact ((terms_good hP hts ht).2 0).1.evalAt hv

/-- **The check of an exponential at the values.** With the atoms before it independent, the
argument of a new exponential is outside the `ℚ`-span of their `z`. -/
theorem expCheck_val (hP : AtomsOK P) (hform : AtomForms P)
    (hv : AlgebraicIndependent ℚ (atomVal P 0)) {c : Expr} {z : K P.length}
    (hz : constK P c = some z) (hc : c.Regular 0) (h : expCheck P c z = .atom) :
    c.val 0 ∉ Submodule.span ℚ (atomZ '' {b | b ∈ P}) := by
  obtain ⟨ts, hts, hne⟩ := expCheck_atom h
  set ev := K.evalAt hv
  have hzv : ev z = c.val 0 := (constK_hasValue P c hz hc).evalAt hv
  have key : ∀ u ∈ Submodule.span ℚ {y | y ∈ ts.map (·.zK)}, c.val 0 ≠ ev u := by
    intro u hu he
    obtain ⟨qs, hqs, rfl⟩ := exists_list_of_mem_span hu
    exact hne qs (by simpa using hqs) (ev.injective (hzv.trans he))
  intro hmem
  have hmem := Submodule.span_mono (atomZ_subset hP hform hts hv) hmem
  rw [Submodule.span_union, Submodule.mem_sup] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have himg : ev '' {y | y ∈ ts.map (·.zK)} =
      ev.toRatAlgHom.toLinearMap '' {y | y ∈ ts.map (·.zK)} := rfl
  rw [himg, Submodule.span_image] at ha
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 ha
  by_cases hπ : Expr.pi ∈ P
  · have hs : {z | Expr.pi ∈ P ∧ z = Complex.log (-1)} = {Complex.log (-1)} := by
      ext; simp [hπ]
    rw [hs, Submodule.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    by_cases hq : q = 0
    · subst hq
      exact key u hu (by rw [← hab]; simp)
    obtain ⟨j, hj, hjπ⟩ := List.getElem_of_mem hπ
    have hg : ev (K.gen ⟨j, hj⟩) = Real.pi := by
      rw [K.evalAt_gen]
      simp [atomVal, hjπ, Expr.val]
    apply K.evalAt_ne_I hv ((z - u) / (q * K.gen ⟨j, hj⟩))
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [map_div₀, map_sub, map_mul, map_ratCast, hg, hzv, ← hab, Complex.log_neg_one,
      Rat.smul_def]
    simp only [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply]
    field_simp
    ring
  · have hs : {z | Expr.pi ∈ P ∧ z = Complex.log (-1)} = ∅ := by
      ext; simp [hπ]
    rw [hs, Submodule.span_empty, Submodule.mem_bot] at hb
    subst hb
    exact key u hu (by rw [← hab]; simp)

/-- **The check of a logarithm at the values.** With the atoms before it independent, no power
`M ≥ 1` of the argument of a new logarithm is a relation over their `e^z`. -/
theorem logCheck_val (hP : AtomsOK P) (hform : AtomForms P)
    (hv : AlgebraicIndependent ℚ (atomVal P 0)) {c : Expr} {w : K P.length}
    (hw : constK P c = some w) (hw0 : w ≠ 0) (hc : c.Regular 0)
    (h : logCheck P (.log c) w = .atom) {M : ℕ} (hM : M ≠ 0) :
    ¬ MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ P}) (c.val 0 ^ M) := by
  obtain ⟨ts, hts, hne⟩ := logCheck_atom hP hw0 h
  set ev := K.evalAt hv
  set L := (ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)
  have hwv : ev w = c.val 0 := (constK_hasValue P c hw hc).evalAt hv
  have hwK : ∀ t ∈ ts, ev t.wK = t.w.val 0 ∧ t.w.val 0 ≠ 0 := fun t ht =>
    ⟨((terms_good hP hts ht).2 0).2.evalAt hv, (terms_good hP hts ht).1.w_ne 0⟩
  have hsub : (fun b => Complex.exp (atomZ b)) '' {b | b ∈ P} ⊆
      ev '' {y | y ∈ L} ∪ {y | ∃ q : ℚ, q ≠ 0 ∧ y = q} := by
    rintro _ ⟨b, hb, rfl⟩
    rcases hform b hb with rfl | ⟨z, w', hzw⟩
    · exact Or.inr ⟨-1, by norm_num, by simp [atomZ, Complex.exp_log]⟩
    obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    have hexp : Complex.exp (atomZ t.atom) = ev t.wK := by
      rw [atomZ_of_zw hzw, (terms_good hP hts ht).1.exp_z, (hwK t ht).1]
    simp only [hexp]
    cases hq : ratOfC t.wK with
    | none => exact Or.inl ⟨t.wK, List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hq]⟩), rfl⟩
    | some q =>
      have := ratOfC_spec hq
      refine Or.inr ⟨q, fun h0 => (hwK t ht).2 ?_, by rw [this, map_ratCast]⟩
      rw [← (hwK t ht).1, this, h0, Rat.cast_zero, map_zero]
  intro hrel
  have hrel := (hrel.mono hsub).absorb fun y hy => hy
  rw [← hwv, ← map_pow] at hrel
  have hL : ∀ y ∈ L, y ≠ 0 := by
    intro y hy h0
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact (hwK t (List.mem_filter.1 ht).1).2 (by rw [← (hwK t (List.mem_filter.1 ht).1).1, h0,
      map_zero])
  obtain ⟨r, -, ks, hks, he⟩ := (hrel.of_map ev).exists_list hL
  exact hne hM r ks (by simpa [L] using hks) he

end Checks

end SympyProofs.Calculus.RischExpLogDecide
