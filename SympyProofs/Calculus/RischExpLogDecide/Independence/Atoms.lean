module

public import SympyProofs.Calculus.RischExpLogDecide.Independence.Pass
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Relations
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Embedding
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! The checks of the atoms at independent values.

* **The `z` of an atom** (`atomZ`), with `e^z` its value or argument: `log(−1) = iπ` for `π`, the
  argument of an exponential, and a logarithm itself.
* **The checks at the values.** With the atoms before it independent, the checks of a new atom
  hold at the values, as `K` embeds in `ℂ` (`K.evalAt`):
  * `expCheck_val`: the argument of an exponential is outside the `ℚ`-span of the earlier `z`.
    A multiple of `iπ` in a relation would put `i` in the image of `K`.
  * `logCheck_val`: no power of the argument of a logarithm is a relation over the earlier
    `e^z`. The rational `e^z` drop out. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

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

variable {pα : Hex.DensePoly ℤ} [Alpha pα] {αs P : List Expr}

/-- The atoms are `π`, exponentials and logarithms. -/
def AtomForms (P : List Expr) : Prop := ∀ b ∈ P, b = .pi ∨ ∃ z w, zw b = some (z, w)

theorem atomZ_subset (hP : AtomsOK pα (P ++ αs)) (hform : AtomForms P)
    {ts : List (Term (P ++ αs).length)} (hts : terms (P ++ αs) P = some ts)
    (hv : IndepAt pα (atomVal (P ++ αs) 0)) :
    atomZ '' {b | b ∈ P} ⊆ K.evalAt hv '' {y | y ∈ ts.map (·.zK)} ∪
      {z | Expr.pi ∈ P ∧ z = Complex.log (-1)} := by
  rintro _ ⟨b, hb, rfl⟩
  rcases hform b hb with rfl | ⟨z, w, hzw⟩
  · exact Or.inr ⟨hb, rfl⟩
  · obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    refine Or.inl ⟨t.zK, List.mem_map_of_mem ht, ?_⟩
    rw [atomZ_of_zw hzw]
    exact ((terms_good hP (List.subset_append_left P αs) hts ht).2 0).1.evalAt hv

/-- **The check of an exponential at the values.** With the atoms before it independent, the
argument of a new exponential is outside the `ℚ`-span of their `z`. -/
theorem expCheck_val [AlphaFits pα (P ++ αs).length] (hP : AtomsOK pα (P ++ αs))
    (hform : AtomForms P) (hπα : Expr.pi ∈ P → pα = 0)
    (hv : IndepAt pα (atomVal (P ++ αs) 0)) {c : Expr} {z : K (P ++ αs).length}
    (hz : constK (P ++ αs) c = some z) (hc : c.Regular 0)
    (h : expCheck (P ++ αs) P c z = .atom) :
    c.val 0 ∉ Submodule.span ℚ (atomZ '' {b | b ∈ P}) := by
  obtain ⟨ts, hts, hne⟩ := expCheck_atom h
  set ev := K.evalAt hv
  have hzv : ev z = c.val 0 := (constK_hasValue _ (hP.alpha 0) c hz hc).evalAt hv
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
    obtain ⟨j, hj, hjπ⟩ := List.getElem_of_mem (List.mem_append_left αs hπ)
    have hg : ev (K.gen ⟨j, hj⟩) = Real.pi := by
      rw [K.evalAt_gen]
      simp [atomVal, hjπ, Expr.val]
    apply K.evalAt_ne_I (hπα hπ) hv ((z - u) / (q * K.gen ⟨j, hj⟩))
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
theorem logCheck_val [AlphaFits pα (P ++ αs).length] (hP : AtomsOK pα (P ++ αs))
    (hform : AtomForms P) (hv : IndepAt pα (atomVal (P ++ αs) 0)) {c : Expr}
    {w : K (P ++ αs).length} (hw : constK (P ++ αs) c = some w) (hw0 : w ≠ 0)
    (hc : c.Regular 0) (h : logCheck (P ++ αs) P (.log c) w = .atom) {M : ℕ} (hM : M ≠ 0) :
    ¬ MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ P}) (c.val 0 ^ M) := by
  obtain ⟨ts, hts, hne⟩ := logCheck_atom hP (List.subset_append_left P αs) hw0 h
  set ev := K.evalAt hv
  set L := (ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)
  have hwv : ev w = c.val 0 := (constK_hasValue _ (hP.alpha 0) c hw hc).evalAt hv
  have hwK : ∀ t ∈ ts, ev t.wK = t.w.val 0 ∧ t.w.val 0 ≠ 0 := fun t ht =>
    ⟨((terms_good hP (List.subset_append_left P αs) hts ht).2 0).2.evalAt hv,
      (terms_good hP (List.subset_append_left P αs) hts ht).1.w_ne 0⟩
  have hsub : (fun b => Complex.exp (atomZ b)) '' {b | b ∈ P} ⊆
      ev '' {y | y ∈ L} ∪ {y | ∃ q : ℚ, q ≠ 0 ∧ y = q} := by
    rintro _ ⟨b, hb, rfl⟩
    rcases hform b hb with rfl | ⟨z, w', hzw⟩
    · exact Or.inr ⟨-1, by norm_num, by simp [atomZ, Complex.exp_log]⟩
    obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    have hexp : Complex.exp (atomZ t.atom) = ev t.wK := by
      rw [atomZ_of_zw hzw, (terms_good hP (List.subset_append_left P αs) hts ht).1.exp_z,
        (hwK t ht).1]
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
