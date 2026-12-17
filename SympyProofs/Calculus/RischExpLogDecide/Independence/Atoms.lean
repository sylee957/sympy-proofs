module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Relations
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! The checks of the atoms at independent values.

* **The `z` of an atom** (`atomZ`), with `e^z` its value or argument: `log(−1) = iπ` for `π`, the
  argument of an exponential, and a logarithm itself.
* **The logarithms** that pass (`checkLog_atom`) passed `logCheck`, or are `log(−1)`, or `log n`
  for a natural `n ≥ 2` that is a base before it or coprime to those bases (`mem_ratBases`).
* **The checks at the values.** With the atoms so far independent, the checks of a new atom
  hold at the values, as the field embeds in `ℂ` (`K.evalAt`):
  * `expCheck_val`: the argument of an exponential is outside the `ℚ`-span of the earlier `z`.
    A multiple of `iπ` in a relation would put `i` in the image of the field, which is real when
    `π` is an atom.
  * `logCheck_val`: no power of the argument of a logarithm is a relation over the earlier
    `e^z`. The rational `e^z` drop out. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog ConstField

variable {C : ConstField}

section Bases

/-- **The bases** of the atoms: `n` is one when `log n` is an atom and `n ≥ 2` a natural. -/
theorem mem_ratBases {P : List Expr} {n : ℕ} : n ∈ ratBases P ↔ 2 ≤ n ∧ .log (.rat n) ∈ P := by
  unfold ratBases
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hf⟩
    split at hf
    · rename_i q
      split_ifs at hf with hq
      cases hf
      exact ⟨hq.2, by rw [hq.1]; exact ha⟩
    · cases hf
  · rintro ⟨hn, ha⟩
    exact ⟨_, ha, by simp [hn]⟩

end Bases

section Canon

theorem scaleE_log_ne_rat_zero {e : ℤ} {a : Expr} (he : e ≠ 0) :
    Expr.scaleE e (.log a) ≠ .rat 0 := by
  unfold Expr.scaleE
  split_ifs <;> simp_all

theorem scaleE_log_eq_log {e : ℤ} {a c : Expr} (h : Expr.scaleE e (.log a) = .log c) :
    e = 1 ∧ a = c := by
  unfold Expr.scaleE at h
  split_ifs at h with h1 h2
  · exact ⟨by exact_mod_cast h2, by simpa using h⟩

theorem prod_of_sumE_zero : ∀ {fs : List (ℕ × ℤ)},
    Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1))) = .rat 0 →
      (fs.map fun f => (f.1 : ℚ) ^ f.2).prod = 1
  | [], _ => by simp
  | f :: fs, h => by
    simp only [List.map_cons, Expr.sumE, List.foldr_cons, Expr.addE] at h
    simp only [List.map_cons, List.prod_cons]
    split_ifs at h with h1 h2
    · have : f.2 = 0 := by by_contra hf; exact scaleE_log_ne_rat_zero hf h1
      rw [this, zpow_zero, one_mul]
      exact prod_of_sumE_zero h
    · exact absurd h h1

theorem prod_of_sumE_log : ∀ {fs : List (ℕ × ℤ)} {c : Expr},
    Expr.sumE (fs.map fun f => Expr.scaleE f.2 (.log (.rat f.1))) = .log c →
      ∃ f ∈ fs, c = .rat f.1 ∧ (fs.map fun f => (f.1 : ℚ) ^ f.2).prod = f.1
  | [], c, h => by simp [Expr.sumE] at h
  | f :: fs, c, h => by
    simp only [List.map_cons, Expr.sumE, List.foldr_cons, Expr.addE] at h
    simp only [List.map_cons, List.prod_cons]
    split_ifs at h with h1 h2
    · have hf : f.2 = 0 := by by_contra hf; exact scaleE_log_ne_rat_zero hf h1
      obtain ⟨g, hg, hc, hp⟩ := prod_of_sumE_log h
      exact ⟨g, List.mem_cons_of_mem f hg, hc, by rw [hf, zpow_zero, one_mul, hp]⟩
    · obtain ⟨he, ha⟩ := scaleE_log_eq_log h
      refine ⟨f, List.mem_cons_self, ha.symm, ?_⟩
      rw [prod_of_sumE_zero h2, he, zpow_one, mul_one]

/-- **A canonical logarithm that is an atom** is `log(−1)`, or `log n` for a natural `n ≥ 2` that
is a base or coprime to the bases. -/
theorem canonLog_log {B : List ℕ} {q : ℚ} {c : Expr} (h : canonLog B q = some (.log c)) :
    (q = -1 ∧ c = .rat (-1)) ∨
      ∃ n : ℕ, 2 ≤ n ∧ q = n ∧ c = .rat n ∧ (n ∈ B ∨ ∀ b ∈ B, Nat.gcd n b = 1) := by
  unfold canonLog at h
  by_cases hq : q = -1
  · simp only [hq, ↓reduceIte, Option.pure_def, Option.some.injEq, logNegOne,
      Expr.log.injEq] at h
    exact Or.inl ⟨hq, h.symm⟩
  simp only [hq, ↓reduceIte, Option.pure_def, Option.bind_eq_bind] at h
  cases hfs : ratFactors B q with
  | none => simp [hfs] at h
  | some fs =>
    simp only [hfs, Option.bind_some] at h
    have hpr := (ratFactors_spec hfs).1
    have hprod := (ratFactors_spec hfs).2
    by_cases h1 : 0 < q ∧ fs = [(q.num.natAbs, 1)]
    · simp only [h1, and_self, ↓reduceIte, Option.some.injEq, Expr.log.injEq] at h
      obtain ⟨h1, rfl⟩ := h1
      have hp := hpr _ List.mem_cons_self
      have hq' : q = (q.num.natAbs : ℚ) := by
        simp only [List.map_cons, zpow_one, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one] at hprod
        rw [hprod, abs_of_pos h1]
      exact Or.inr ⟨_, hp.1, hq', by rw [← h, ← hq'], hp.2⟩
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      by_cases h2 : q < 0
      · simp only [h2, ↓reduceIte, Expr.addE, logNegOne] at h
        split_ifs at h with h3
        · rw [prod_of_sumE_zero h3, abs_of_neg h2] at hprod
          exact absurd (by linarith) hq
        · contradiction
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨f, hf, hc, hp⟩ := prod_of_sumE_log h
        rw [hp, abs_of_nonneg (le_of_not_gt h2)] at hprod
        exact Or.inr ⟨f.1, (hpr f hf).1, hprod.symm, hc, (hpr f hf).2⟩

end Canon

/-- **The check of a logarithm.** A logarithm passes by `logCheck`, as `log(−1)`, or as `log n` for
a natural `n ≥ 2` that is a base or coprime to the bases. -/
theorem checkLog_atom {c : Expr} {w : Frac C.Γ 0} (h : checkLog C (.log c) w = .atom) :
    K.mk w ≠ 0 ∧ (logCheck C (.log c) w = .atom ∨ .log c = logNegOne ∨
      ∃ n : ℕ, 2 ≤ n ∧ c = .rat n ∧
        (n ∈ ratBases C.A ∨ ∀ b ∈ ratBases C.A, Nat.gcd n b = 1)) := by
  unfold checkLog at h
  split_ifs at h with hw0
  refine ⟨hw0, ?_⟩
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i r hr
    split_ifs at h with hra
    subst hra
    rcases canonLog_log hr with ⟨-, rfl⟩ | ⟨n, hn, -, rfl, hB⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨n, hn, rfl, hB⟩)
  · exact Or.inl h

/-- Every atom of the terms: an atom of `B` with a `z` and an `e^z` gives a term. -/
theorem mem_terms_of_mem : ∀ {B : List Expr} {ts : List (Term C.Γ)},
    terms C B = some ts → ∀ {a z w : Expr}, a ∈ B → zw a = some (z, w) →
      ∃ t ∈ ts, t.atom = a ∧ t.z = z ∧ t.w = w
  | [], _, _, _, _, _, ha, _ => absurd ha List.not_mem_nil
  | b :: B, ts, h, a, z, w, ha, hzw => by
    unfold terms at h
    split at h
    · rename_i hb
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hb] at hzw; cases hzw
      · exact mem_terms_of_mem h ha hzw
    · rename_i z' w' hzw'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨zK, -, wF, -, l, hl, rfl⟩ := h
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hzw'] at hzw
        simp only [Option.some.injEq, Prod.mk.injEq] at hzw
        exact ⟨_, List.mem_cons_self, rfl, hzw.1, hzw.2⟩
      · obtain ⟨t, ht, h1⟩ := mem_terms_of_mem hl ha hzw
        exact ⟨t, List.mem_cons_of_mem _ ht, h1⟩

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

/-- The atoms are `π`, exponentials and logarithms. -/
def AtomForms (P : List Expr) : Prop := ∀ b ∈ P, b = .pi ∨ ∃ z w, zw b = some (z, w)

theorem atomZ_subset (hC : C.Valid) (hform : AtomForms C.A) {ts : List (Term C.Γ)}
    (hts : terms C C.A = some ts) (hv : IndepAt C.Γ (n := 0) (C.point 0)) :
    atomZ '' {b | b ∈ C.A} ⊆ K.evalAt hv '' {y | y ∈ ts.map (·.zK)} ∪
      {z | Expr.pi ∈ C.A ∧ z = Complex.log (-1)} := by
  rintro _ ⟨b, hb, rfl⟩
  rcases hform b hb with rfl | ⟨z, w, hzw⟩
  · exact Or.inr ⟨hb, rfl⟩
  · obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    refine Or.inl ⟨t.zK, List.mem_map_of_mem ht, ?_⟩
    rw [atomZ_of_zw hzw]
    exact ((terms_good hC hts ht).2 0).1.evalAt hv

/-- **The check of an exponential at the values.** With the atoms so far independent, the
argument of a new exponential is outside the `ℚ`-span of their `z`. -/
theorem expCheck_val (hC : C.Valid) (hform : AtomForms C.A)
    (hreal : Expr.pi ∈ C.A → ∀ i, (C.point 0 i).im = 0)
    (hv : IndepAt C.Γ (n := 0) (C.point 0)) {c : Expr} {z : K C.Γ 0}
    (hz : C.constK c = some z) (hc : c.Regular 0) (h : expCheck C c z = .atom) :
    c.val 0 ∉ Submodule.span ℚ (atomZ '' {b | b ∈ C.A}) := by
  obtain ⟨ts, hts, hne⟩ := expCheck_atom h
  set ev := K.evalAt hv
  have hzv : ev z = c.val 0 := (constK_hasValue hC c hz hc).evalAt hv
  have key : ∀ u ∈ Submodule.span ℚ {y | y ∈ ts.map (·.zK)}, c.val 0 ≠ ev u := by
    intro u hu he
    obtain ⟨qs, hqs, rfl⟩ := exists_list_of_mem_span hu
    exact hne qs (by simpa using hqs) (ev.injective (hzv.trans he))
  intro hmem
  have hmem := Submodule.span_mono (atomZ_subset hC hform hts hv) hmem
  rw [Submodule.span_union, Submodule.mem_sup] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have himg : ev '' {y | y ∈ ts.map (·.zK)} =
      ev.toRatAlgHom.toLinearMap '' {y | y ∈ ts.map (·.zK)} := rfl
  rw [himg, Submodule.span_image] at ha
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 ha
  by_cases hπ : Expr.pi ∈ C.A
  · have hs : {z | Expr.pi ∈ C.A ∧ z = Complex.log (-1)} = {Complex.log (-1)} := by
      ext; simp [hπ]
    rw [hs, Submodule.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    by_cases hq : q = 0
    · subst hq
      exact key u hu (by rw [← hab]; simp)
    obtain ⟨j, hj, hjπ⟩ := List.getElem_of_mem hπ
    have hj' : j < C.Γ.vars 0 := by have := hC.length; simp only [Consts.vars]; omega
    have hg : ev (K.gen ⟨j, hj'⟩) = Real.pi := by
      rw [K.evalAt_gen, point_of_names hj' (by rw [names, List.getElem?_append_left hj,
        List.getElem?_eq_getElem hj, hjπ])]
      rfl
    apply K.evalAt_ne_I_of_real hv (hreal hπ) ((z - u) / (q * K.gen ⟨j, hj'⟩))
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [map_div₀, map_sub, map_mul, map_ratCast, hg, hzv, ← hab, Complex.log_neg_one,
      Rat.smul_def]
    simp only [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply]
    field_simp
    ring
  · have hs : {z | Expr.pi ∈ C.A ∧ z = Complex.log (-1)} = ∅ := by
      ext; simp [hπ]
    rw [hs, Submodule.span_empty, Submodule.mem_bot] at hb
    subst hb
    exact key u hu (by rw [← hab]; simp)

/-- **The check of a logarithm at the values.** With the atoms so far independent, no power
`M ≥ 1` of the argument of a new logarithm is a relation over their `e^z`. -/
theorem logCheck_val (hC : C.Valid) (hform : AtomForms C.A)
    (hv : IndepAt C.Γ (n := 0) (C.point 0)) {c : Expr} {w : Frac C.Γ 0}
    (hw : C.constF c = some w) (hw0 : K.mk w ≠ 0) (hc : c.Regular 0)
    (h : logCheck C (.log c) w = .atom) {M : ℕ} (hM : M ≠ 0) :
    ¬ MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ C.A}) (c.val 0 ^ M) := by
  obtain ⟨ts, hts, hne⟩ := logCheck_atom hC hw0 h
  set ev := K.evalAt hv
  set L := (ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)
  have hwv : ev (K.mk w) = c.val 0 := (constF_hasValue hC c hw hc).evalAt hv
  have hwK : ∀ t ∈ ts, ev t.wK = t.w.val 0 ∧ t.w.val 0 ≠ 0 := fun t ht =>
    ⟨((terms_good hC hts ht).2 0).2.evalAt hv, (terms_good hC hts ht).1.w_ne 0⟩
  have hsub : (fun b => Complex.exp (atomZ b)) '' {b | b ∈ C.A} ⊆
      ev '' {y | y ∈ L} ∪ {y | ∃ q : ℚ, q ≠ 0 ∧ y = q} := by
    rintro _ ⟨b, hb, rfl⟩
    rcases hform b hb with rfl | ⟨z, w', hzw⟩
    · exact Or.inr ⟨-1, by norm_num, by simp [atomZ, Complex.exp_log]⟩
    obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    have hexp : Complex.exp (atomZ t.atom) = ev t.wK := by
      rw [atomZ_of_zw hzw, (terms_good hC hts ht).1.exp_z,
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
