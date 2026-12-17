module

public import SympyProofs.Calculus.RischExpLogDecide.Independence.Atoms
public import Mathlib.Analysis.Complex.IsIntegral

/-! The atoms are independent, with Schanuel's conjecture.

The atom `γₖ` has `zₖ` (`atomZ`) and `e^{zₖ}` in `ℚ(i, γ₁, …, γₖ)`, so
`algebraicIndependent_of_checks` applies once each `zₖ` is outside the `ℚ`-span of the earlier
`z`, with the earlier atoms independent (`atomZ_not_mem_span`).

* **Rational atoms** (`Expr.IsRatAtom`) are `π`, `log(−1)` and `log n` for naturals `n ≥ 2`,
  each coprime to those before it. Their `z` are logarithms of rationals: `log(−1)` for `π` and
  `log(−1)`, `log n` for `log n`.
* **The other atoms** are exponentials and logarithms of non-rational constants. The `ℚ`-span of
  their `z` meets that of the logarithms of rationals only in `0` (`span_inf_ratLogs`), by
  induction: a new `z` in the sum of the two would make a power of its `e^z` a relation over
  the earlier `e^z`. For an exponential that puts `γₖ` in `ℚ(γ₁, …, γₖ₋₁)`, and for a logarithm
  `logCheck` excludes it.
* **The check of a new atom.** An exponential passed `expCheck`, and a logarithm `logCheck`. A
  rational atom in the span of the earlier `z` is in the span of the rational ones, by the
  above: `log(−1)` then in the span of real logarithms, and `log n` in that of `iπ` and the
  `log n'` for naturals `n'` coprime to `n`, which a prime factor of `n` excludes. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ}

/-- The rational atoms: `π`, and logarithms of rationals. -/
def Expr.IsRatAtom (b : Expr) : Prop := b = .pi ∨ ∃ q : ℚ, b = .log (.rat q)

section Prefix

theorem range_atomVal (P : List Expr) :
    Set.range (atomVal P 0) = (fun b : Expr => b.val 0) '' {b | b ∈ P} := by
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, atomVal, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem indep_take {A : List Expr} {j k : ℕ} (hjk : j ≤ k)
    (h : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) :
    AlgebraicIndependent ℚ (atomVal (A.take j) 0) := by
  have hle : (A.take j).length ≤ (A.take k).length := by simp only [List.length_take]; omega
  convert h.comp (Fin.castLE hle) (Fin.castLE_injective hle) using 1
  funext i
  simp [atomVal, List.getElem_take]

theorem AtomForms.take {A : List Expr} (h : AtomForms A) (k : ℕ) : AtomForms (A.take k) :=
  fun b hb => h b (List.mem_of_mem_take hb)

theorem getElem_not_mem_take {A : List Expr} (hnd : A.Nodup) {k : ℕ} (hk : k < A.length) :
    A[k] ∉ A.take k := by
  intro h
  obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.1 h
  have := (hnd.getElem_inj_iff (hi := by omega) (hj := hk)).1 he
  omega

/-- The field of numbers `S` and algebraic numbers `N` is algebraic over `ℚ(S)`. -/
theorem isAlgebraic_of_mem_adjoin_union {S N : Set ℂ} (hN : ∀ a ∈ N, IsAlgebraic ℚ a) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ (S ∪ N)) :
    IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  rw [← IntermediateField.adjoin_adjoin_left, IntermediateField.mem_restrictScalars] at hx
  have h : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ S)
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ S) N) :=
    IntermediateField.isAlgebraic_adjoin fun b hb => ((hN b hb).tower_top _).isIntegral
  exact (isAlgebraic_algHom_iff (IntermediateField.adjoin _ N).val Subtype.val_injective).2
    (h.isAlgebraic ⟨x, hx⟩)

/-- `γₖ^M` is not in `ℚ(γ₁, …, γₖ₋₁, N)`, with algebraic numbers `N`, when `γ₁, …, γₖ` are
independent. -/
theorem pow_not_mem_adjoin {A : List Expr} {N : Set ℂ} (hN : ∀ a ∈ N, IsAlgebraic ℚ a) {k : ℕ}
    (hk : k < A.length) (hv : AlgebraicIndependent ℚ (atomVal (A.take (k + 1)) 0)) {M : ℕ}
    (hM : M ≠ 0) : A[k].val 0 ^ M ∉
      IntermediateField.adjoin ℚ (Set.range (atomVal (A.take k) 0) ∪ N) := by
  intro hmem
  have hlen : k < (A.take (k + 1)).length := by simp only [List.length_take]; omega
  have hs : Set.range (atomVal (A.take k) 0) =
      atomVal (A.take (k + 1)) 0 '' {i | i.val < k} := by
    rw [range_atomVal]
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
      exact ⟨⟨j, by simp only [List.length_take]; omega⟩, by simp only; omega,
        by simp [atomVal, List.getElem_take]⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨A[i.val]'(by have := i.isLt; simp only [List.length_take] at this; omega),
        List.mem_take_iff_getElem.2 ⟨i, by simp only [lt_min_iff]; omega, rfl⟩, ?_⟩
      simp [atomVal, List.getElem_take]
  have ht := hv.transcendental_adjoin (s := {i | i.val < k}) (i := ⟨k, hlen⟩) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff, ← hs] at ht
  apply ht
  have hval : atomVal (A.take (k + 1)) 0 ⟨k, hlen⟩ = A[k].val 0 := by
    simp [atomVal, List.getElem_take]
  rw [hval]
  exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero hM) (isAlgebraic_of_mem_adjoin_union hN hmem)

/-- The values of atoms followed by the algebraic constant. -/
theorem range_atomVal_append (P αs : List Expr) :
    Set.range (atomVal (P ++ αs) 0) =
      Set.range (atomVal P 0) ∪ (fun b : Expr => b.val 0) '' {b | b ∈ αs} := by
  rw [range_atomVal, range_atomVal, ← Set.image_union]
  congr 1
  ext b
  simp

/-- The algebraic constant is algebraic. -/
theorem IsAlpha.isAlgebraic {αs : List Expr} (h : IsAlpha pα αs) :
    ∀ a ∈ (fun b : Expr => b.val 0) '' {b | b ∈ αs}, IsAlgebraic ℚ a := by
  rintro _ ⟨b, hb, rfl⟩
  cases h with
  | none => simp at hb
  | one hp hx hr h0 =>
    rw [Set.mem_ofPred_eq, List.mem_singleton] at hb
    subst hb
    have hi : IsIntegral ℤ (b.val 0) := ⟨_, hp.monic, h0⟩
    exact hi.tower_top.isAlgebraic

/-- There is an atom for the algebraic constant. -/
theorem IsAlpha.fits {αs : List Expr} (h : IsAlpha pα αs) (P : List Expr) :
    AlphaFits pα (P ++ αs).length := by
  cases h with
  | none h => exact h ▸ AlphaFits.none
  | one => exact ⟨Or.inr (by simp)⟩

/-- Without an atom for it there is no algebraic constant. -/
theorem IsAlpha.eq_zero (h : IsAlpha pα []) : pα = 0 := by
  cases h
  assumption

end Prefix

section Pass

variable [Alpha pα] {αs A : List Expr}

variable (pα αs A) in
/-- The atoms `A` of a pass with the algebraic constant `αs`: constants, regular everywhere, each
of which passed its check against those before it. -/
structure Checked : Prop where
  alpha : IsAlpha pα αs
  const : ∀ b ∈ A, b.hasX = false ∧ ∀ s, b.Regular s
  checks : ∀ (i : ℕ) (hi : i < A.length), checkAtom pα αs (A.take i) A[i] = .atom

theorem Checked.atomsOK (hC : Checked pα αs A) (k : ℕ) : AtomsOK pα (A.take k ++ αs) :=
  hC.alpha.atomsOK fun b hb => hC.const b (List.mem_of_mem_take hb)

theorem Checked.atomForms (hC : Checked pα αs A) : AtomForms A := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rcases checkAtom_atom (hC.checks i hi) with ⟨h, -⟩ | ⟨c, z, h, -⟩ | ⟨c, w, h, -⟩ | ⟨h, -⟩ |
    ⟨p, -, h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, .exp c, by rw [h]; rfl⟩
  · exact Or.inr ⟨.log c, c, by rw [h]; rfl⟩
  · exact Or.inr ⟨logNegOne, .rat (-1), by rw [h]; rfl⟩
  · exact Or.inr ⟨.log (.rat p), .rat p, by rw [h]; rfl⟩

/-- With `π` among the atoms there is no algebraic constant. -/
theorem Checked.pi_mem (hC : Checked pα αs A) (h : Expr.pi ∈ A) : pα = 0 := by
  obtain ⟨i, hi, hπ⟩ := List.getElem_of_mem h
  rcases checkAtom_atom (hC.checks i hi) with ⟨-, -, h⟩ | ⟨c, z, h, -⟩ | ⟨c, w, h, -⟩ | ⟨h, -⟩ |
    ⟨p, -, h, -⟩
  · exact (h ▸ hC.alpha).eq_zero
  all_goals rw [hπ] at h; cases h

/-- **The atoms at independent values.** With the atoms before it independent, an atom is `π`,
an exponential, the logarithm of a non-rational constant, `log(−1)`, or `log n` for a natural
`n ≥ 2` that is a base before it or coprime to those bases. -/
theorem atom_cases (hC : Checked pα αs A)
    {k : ℕ} (hk : k < A.length) (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) :
    (A[k] = .pi ∧ logNegOne ∉ A.take k ∧ αs = []) ∨
    (∃ c z, A[k] = .exp c ∧ constK (pα := pα) (A.take k ++ αs) c = some z ∧
      expCheck (A.take k ++ αs) (A.take k) c z = .atom) ∨
    (∃ c w, A[k] = .log c ∧ constK (pα := pα) (A.take k ++ αs) c = some w ∧ w ≠ 0 ∧
      logCheck (A.take k ++ αs) (A.take k) (.log c) w = .atom ∧ ¬ A[k].IsRatAtom) ∨
    (A[k] = logNegOne ∧ Expr.pi ∉ A.take k) ∨
    (∃ n : ℕ, 2 ≤ n ∧ A[k] = .log (.rat n) ∧
      (n ∈ ratBases (A.take k) ∨ ∀ b ∈ ratBases (A.take k), Nat.gcd n b = 1)) := by
  rcases checkAtom_atom (hC.checks k hk) with h | h | ⟨c, w, h, hw, hw0, hl⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [h] at hl
    refine Or.inr (Or.inr (Or.inl ⟨c, w, h, hw, hw0, hl, ?_⟩))
    rintro (hp | ⟨q, hq⟩)
    · rw [h] at hp; cases hp
    rw [h, Expr.log.injEq] at hq
    subst hq
    have hreg : (Expr.rat q).Regular 0 := by
      have := (hC.const _ (List.getElem_mem hk)).2 0
      rw [h] at this
      exact this.1
    simp only [constK, Option.some.injEq] at hw
    subst hw
    have hq0 : q ≠ 0 := by rintro rfl; exact hw0 (by rw [Rat.cast_zero])
    have hr : MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ A.take k})
        ((Expr.rat q).val 0 ^ 1) := by
      simpa [Expr.val] using MulRel.ratCast hq0
    have := hC.alpha.fits (A.take k)
    exact logCheck_val (hC.atomsOK k) (hC.atomForms.take k) (hC.alpha.indepAt hv) rfl hw0 hreg hl
      one_ne_zero hr
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The `e^z` of the atoms lie in `ℚ` of their values, when the terms are defined. -/
theorem exp_atomZ_mem_adjoin {P : List Expr} (hP : AtomsOK pα (P ++ αs)) (hform : AtomForms P)
    {ts : List (Term (P ++ αs).length)} (hts : terms (P ++ αs) P = some ts) {b : Expr}
    (hb : b ∈ P) : Complex.exp (atomZ b) ∈
      IntermediateField.adjoin ℚ (Set.range (atomVal (P ++ αs) 0)) := by
  rcases hform b hb with rfl | ⟨z, w, hzw⟩
  · rw [atomZ, Complex.exp_log (by norm_num)]
    exact neg_mem (one_mem _)
  · obtain ⟨t, ht, rfl, rfl, rfl⟩ := mem_terms_of_mem hts hb hzw
    rw [atomZ_of_zw hzw, (terms_good hP (List.subset_append_left P αs) hts ht).1.exp_z]
    exact ((terms_good hP (List.subset_append_left P αs) hts ht).2 0).2.mem_adjoin

theorem regular_arg_of_log {c : Expr} (h : ∀ s, (Expr.log c).Regular s) :
    c.Regular 0 ∧ c.val 0 ≠ 0 :=
  ⟨(h 0).1, (h 0).2.ne_zero⟩

/-- **The other atoms against logarithms of rationals.** With the atoms independent, the
`ℚ`-span of the `z` of the atoms that are not rational meets that of the logarithms of
rationals only in `0`. -/
theorem span_inf_ratLogs (hC : Checked pα αs A) :
    ∀ (k : ℕ), k ≤ A.length → AlgebraicIndependent ℚ (atomVal (A.take k) 0) →
      ∀ u ∈ Submodule.span ℚ (atomZ '' {b | b ∈ A.take k ∧ ¬ b.IsRatAtom}),
        u ∈ Submodule.span ℚ ratLogs → u = 0
  | 0, _, _, u, hu, _ => by simpa using hu
  | k + 1, hk, hv, u, hu, hl => by
    have hk' : k < A.length := by omega
    have hvk := indep_take (Nat.le_succ k) hv
    have := hC.alpha.fits (A.take k)
    have ih := span_inf_ratLogs hC k hk'.le hvk
    have htake : A.take (k + 1) = A.take k ++ [A[k]] := List.take_succ_eq_append_getElem hk'
    by_cases hR : A[k].IsRatAtom
    · have hs : {b | b ∈ A.take (k + 1) ∧ ¬ b.IsRatAtom} =
          {b | b ∈ A.take k ∧ ¬ b.IsRatAtom} := by
        ext b
        simp only [htake, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hb | rfl, hn⟩
          · exact ⟨hb, hn⟩
          · exact absurd hR hn
        · rintro ⟨hb, hn⟩
          exact ⟨Or.inl hb, hn⟩
      rw [hs] at hu
      exact ih u hu hl
    have hs : atomZ '' {b | b ∈ A.take (k + 1) ∧ ¬ b.IsRatAtom} =
        insert (atomZ A[k]) (atomZ '' {b | b ∈ A.take k ∧ ¬ b.IsRatAtom}) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext b
      simp only [htake, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro ⟨hb | rfl, hn⟩
        · exact Or.inr ⟨hb, hn⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hb, hn⟩)
        · exact ⟨Or.inr rfl, hR⟩
        · exact ⟨Or.inl hb, hn⟩
    rw [hs, Submodule.mem_span_insert] at hu
    obtain ⟨c, u', hu', rfl⟩ := hu
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_add] at hl ⊢
      exact ih u' hu' hl
    exfalso
    have hz : atomZ A[k] ∈
        Submodule.span ℚ (atomZ '' {b | b ∈ A.take k ∧ ¬ b.IsRatAtom} ∪ ratLogs) := by
      have he : atomZ A[k] = c⁻¹ • ((c • atomZ A[k] + u') - u') := by
        rw [add_sub_cancel_right, inv_smul_smul₀ hc]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.span_mono Set.subset_union_right hl)
        (Submodule.span_mono Set.subset_union_left hu'))
    obtain ⟨M, hM, hrel⟩ := MulRel.exp_of_mem_span_ratLogs hz
    have hrel : MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ A.take k})
        (Complex.exp (M * atomZ A[k])) :=
      hrel.mono (by
        rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb.1, rfl⟩)
    have hregk := (hC.const _ (List.getElem_mem hk')).2
    rcases atom_cases hC hk' hvk with ⟨h, -⟩ | ⟨c', z, h, -, he⟩ |
        ⟨c', w, h, hw, hw0, hl', -⟩ | ⟨h, -⟩ | ⟨p, -, h, -⟩
    · exact hR (Or.inl h)
    · obtain ⟨ts, hts, -⟩ := expCheck_atom he
      have hmem := hrel.mem_intermediateField
        (L := IntermediateField.adjoin ℚ (Set.range (atomVal (A.take k ++ αs) 0))) (by
          rintro _ ⟨b, hb, rfl⟩
          exact exp_atomZ_mem_adjoin (hC.atomsOK k) (hC.atomForms.take k) hts hb)
      rw [Complex.exp_nat_mul] at hmem
      rw [h, range_atomVal_append] at hmem
      exact pow_not_mem_adjoin hC.alpha.isAlgebraic hk' hv hM (by rw [h]; exact hmem)
    · rw [h] at hregk
      obtain ⟨hreg, hne⟩ := regular_arg_of_log hregk
      apply logCheck_val (hC.atomsOK k) (hC.atomForms.take k) (hC.alpha.indepAt hvk) hw hw0 hreg
        hl' hM
      rwa [h, Complex.exp_nat_mul, atomZ, Complex.exp_log hne] at hrel
    · exact hR (Or.inr ⟨-1, h⟩)
    · exact hR (Or.inr ⟨p, h⟩)

/-- The rational atoms are `π`, `log(−1)` and `log n` for naturals `n ≥ 2`. -/
theorem ratAtom_cases (hC : Checked pα αs A)
    {k : ℕ} (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) {b : Expr}
    (hb : b ∈ A.take k) (hR : b.IsRatAtom) :
    b = .pi ∨ b = logNegOne ∨ ∃ n : ℕ, 2 ≤ n ∧ b = .log (.rat n) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
  rw [lt_min_iff] at hj
  rcases atom_cases hC hj.2 (indep_take hj.1.le hv) with ⟨h, -⟩ | ⟨c, z, h, -⟩ |
      ⟨c, w, -, -, -, -, hn⟩ | ⟨h, -⟩ | ⟨p, hp, h, -⟩
  · exact Or.inl h
  · rcases hR with h' | ⟨q, h'⟩ <;> rw [h] at h' <;> cases h'
  · exact absurd hR hn
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, hp, h⟩)

theorem atomZ_mem_ratLogs (hC : Checked pα αs A)
    {k : ℕ} (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) {b : Expr}
    (hb : b ∈ A.take k) (hR : b.IsRatAtom) : atomZ b ∈ ratLogs := by
  rcases ratAtom_cases hC hv hb hR with rfl | rfl | ⟨p, hp, rfl⟩
  · exact ⟨-1, by norm_num, by simp [atomZ]⟩
  · exact ⟨-1, by norm_num, by simp [atomZ, logNegOne, Expr.val]⟩
  · exact ⟨p, by exact_mod_cast (by omega : p ≠ 0), by simp [atomZ, Expr.val]⟩

/-- **A logarithm of a rational in the span of the earlier `z`** is in the span of the `z` of the
earlier rational atoms. -/
theorem mem_span_ratAtoms (hC : Checked pα αs A)
    {k : ℕ} (hk : k ≤ A.length) (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ ratLogs)
    (hmem : x ∈ Submodule.span ℚ (atomZ '' {b | b ∈ A.take k})) :
    x ∈ Submodule.span ℚ (atomZ '' {b | b ∈ A.take k ∧ b.IsRatAtom}) := by
  have hsplit : atomZ '' {b | b ∈ A.take k} =
      atomZ '' {b | b ∈ A.take k ∧ ¬ b.IsRatAtom} ∪ atomZ '' {b | b ∈ A.take k ∧ b.IsRatAtom} := by
    rw [← Set.image_union]
    congr 1
    ext b
    by_cases hR : b.IsRatAtom <;> simp [hR]
  rw [hsplit, Submodule.span_union, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, v, hv', rfl⟩ := hmem
  have hvr : v ∈ Submodule.span ℚ ratLogs := Submodule.span_le.2 (by
    rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
    exact Submodule.subset_span (atomZ_mem_ratLogs hC hv hb hR)) hv'
  have hu' : u = (u + v) - v := by ring
  rw [span_inf_ratLogs hC k hk hv u hu (hu' ▸ Submodule.sub_mem _ hx hvr), zero_add]
  exact hv'

theorem log_neg_one_not_mem (hC : Checked pα αs A)
    {k : ℕ} (hk : k ≤ A.length) (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0))
    (hπ : Expr.pi ∉ A.take k) (hl : logNegOne ∉ A.take k) :
    Complex.log (-1) ∉ Submodule.span ℚ (atomZ '' {b | b ∈ A.take k}) := by
  intro hmem
  have hx : Complex.log (-1) ∈ Submodule.span ℚ ratLogs :=
    Submodule.subset_span ⟨-1, by norm_num, by simp⟩
  apply log_neg_one_not_mem_span
  refine Submodule.span_mono ?_ (mem_span_ratAtoms hC hk hv hx hmem)
  rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
  rcases ratAtom_cases hC hv hb hR with rfl | rfl | ⟨p, hp, rfl⟩
  · exact absurd hb hπ
  · exact absurd hb hl
  · exact ⟨p, hp, by simp [atomZ, Expr.val]⟩

/-- **The check of an atom at the values.** With the atoms before it independent, the `z` of an
atom is outside the `ℚ`-span of their `z`. -/
theorem atomZ_not_mem_span (hC : Checked pα αs A) (hnd : A.Nodup)
    {k : ℕ} (hk : k < A.length) (hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0)) :
    atomZ A[k] ∉ Submodule.span ℚ (atomZ '' {b | b ∈ A.take k}) := by
  have hform := hC.atomForms.take k
  have := hC.alpha.fits (A.take k)
  have hregk := (hC.const _ (List.getElem_mem hk)).2
  have hnot := getElem_not_mem_take hnd hk
  rcases atom_cases hC hk hv with ⟨h, hn⟩ | ⟨c, z, h, hz, he⟩ |
      ⟨c, w, h, hw, hw0, hl, -⟩ | ⟨h, hn⟩ | ⟨p, hp, h, hB⟩
  · rw [h] at hnot ⊢
    exact log_neg_one_not_mem hC hk.le hv hnot hn.1
  · rw [h] at hregk ⊢
    exact expCheck_val (hC.atomsOK k) hform (fun h => hC.pi_mem (List.mem_of_mem_take h))
      (hC.alpha.indepAt hv) hz (hregk 0) he
  · rw [h] at hregk ⊢
    obtain ⟨hreg, hne⟩ := regular_arg_of_log hregk
    intro hmem
    obtain ⟨M, hM, hrel⟩ := MulRel.exp_of_mem_span hmem
    rw [Set.image_image] at hrel
    apply logCheck_val (hC.atomsOK k) hform (hC.alpha.indepAt hv) hw hw0 hreg hl hM
    rwa [Complex.exp_nat_mul, atomZ, Complex.exp_log hne] at hrel
  · rw [h] at hnot ⊢
    have : atomZ logNegOne = Complex.log (-1) := by simp [atomZ, logNegOne, Expr.val]
    rw [this]
    exact log_neg_one_not_mem hC hk.le hv hn hnot
  · rw [h] at hnot ⊢
    have hB' : ∀ b ∈ ratBases (A.take k), Nat.gcd p b = 1 :=
      hB.resolve_left fun hm => hnot (mem_ratBases.1 hm).2
    intro hmem
    have hp' : atomZ (.log (.rat p)) = Complex.log p := by simp [atomZ, Expr.val]
    have hx : atomZ (.log (.rat p)) ∈ Submodule.span ℚ ratLogs :=
      Submodule.subset_span ⟨p, by exact_mod_cast (by omega : p ≠ 0), by simp [atomZ, Expr.val]⟩
    apply log_nat_not_mem_span hp
    rw [← hp']
    refine Submodule.span_mono ?_ (mem_span_ratAtoms hC hk.le hv hx hmem)
    rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
    rcases ratAtom_cases hC hv hb hR with rfl | rfl | ⟨p', hp'', rfl⟩
    · exact Or.inr (by simp [atomZ])
    · exact Or.inr (by simp [atomZ, logNegOne, Expr.val])
    · refine Or.inl ⟨p', hp'', ?_, by simp [atomZ, Expr.val]⟩
      rw [Nat.gcd_comm]
      exact hB' p' (mem_ratBases.2 ⟨hp'', hb⟩)

/-- **The checked atoms are independent**, with Schanuel's conjecture: they are algebraically
independent over `ℚ` at their values. -/
theorem Checked.algebraicIndependent (hS : SchanuelConjecture) (hC : Checked pα αs A)
    (hnd : A.Nodup) : AlgebraicIndependent ℚ (atomVal A 0) := by
  set N : Set ℂ := {Complex.I} ∪ (fun b : Expr => b.val 0) '' {b | b ∈ αs} with hNdef
  have hN : ∀ a ∈ N, IsAlgebraic ℚ a := by
    rintro a (rfl | ha)
    · exact (Complex.isIntegral_I ℚ).isAlgebraic
    · exact hC.alpha.isAlgebraic a ha
  set G := fun i : Fin A.length =>
    IntermediateField.adjoin ℚ (N ∪ atomVal A 0 '' Set.Iic i)
  have hγ : ∀ i : Fin A.length, A[i].val 0 ∈ G i := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, Set.mem_Iic.2 le_rfl, rfl⟩)
  have hprev : ∀ i : Fin A.length,
      IntermediateField.adjoin ℚ (Set.range (atomVal (A.take i ++ αs) 0)) ≤ G i := by
    intro i
    refine IntermediateField.adjoin_le_iff.2 ?_
    rw [range_atomVal_append, range_atomVal]
    rintro _ (⟨b, hb, rfl⟩ | hb)
    swap
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hb))
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
    rw [lt_min_iff] at hj
    exact IntermediateField.subset_adjoin _ _
      (Or.inr ⟨⟨j, hj.2⟩, Fin.mk_le_mk.2 hj.1.le, rfl⟩)
  have hrat : ∀ (i : Fin A.length) (q : ℚ), (q : ℂ) ∈ G i := fun i q => by simp
  have hlog : ∀ (i : Fin A.length) (c : Expr), A[i] = .log c → atomZ A[i] = A[i].val 0 := by
    intro i c h
    rw [h]
    rfl
  refine algebraicIndependent_of_checks hS hN (atomVal A 0) (fun i => atomZ A[i])
    (fun i => ?_) (fun i => ?_) (fun k hk hind => ?_)
  · have hck' := hC.checks i i.isLt
    rw [← Fin.getElem_fin] at hck'
    rcases checkAtom_atom hck' with ⟨h, -⟩ | ⟨c, z, h, hz, -⟩ | ⟨c, w, h, -⟩ | ⟨h, -⟩ |
        ⟨p, -, h, -⟩
    · have hπ := hγ i
      simp only [h, Expr.val] at hπ ⊢
      rw [atomZ, Complex.log_neg_one]
      exact mul_mem hπ (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl rfl)))
    · have hreg := (hC.const _ (List.getElem_mem i.isLt)).2 0
      simp only [← Fin.getElem_fin, h] at hreg ⊢
      exact hprev i ((constK_hasValue _ ((hC.atomsOK i).alpha 0) c hz hreg).mem_adjoin)
    · exact (hlog i c h).symm ▸ hγ i
    · exact (hlog i _ h).symm ▸ hγ i
    · exact (hlog i _ h).symm ▸ hγ i
  · have hck' := hC.checks i i.isLt
    rw [← Fin.getElem_fin] at hck'
    have hreg := (hC.const _ (List.getElem_mem i.isLt)).2
    simp only [← Fin.getElem_fin] at hreg
    rcases checkAtom_atom hck' with ⟨h, -⟩ | ⟨c, z, h, hz, -⟩ | ⟨c, w, h, hw, -⟩ | ⟨h, -⟩ |
        ⟨p, hp, h, -⟩
    · simp only [h, atomZ]
      rw [Complex.exp_log (by norm_num)]
      simp
    · have := hγ i
      simp only [h, Expr.val] at this ⊢
      exact this
    · rw [h] at hreg
      obtain ⟨hreg, hne⟩ := regular_arg_of_log hreg
      simp only [h, atomZ]
      rw [Complex.exp_log hne]
      exact hprev i ((constK_hasValue _ ((hC.atomsOK i).alpha 0) c hw hreg).mem_adjoin)
    · simp only [h, atomZ, logNegOne, Expr.val]
      rw [Complex.exp_log (by norm_num)]
      exact hrat i (-1)
    · simp only [h, atomZ, Expr.val]
      rw [Complex.exp_log (by exact_mod_cast (by omega : p ≠ 0))]
      exact hrat i p
  · have hlen : (A.take k).length = k := by simp only [List.length_take]; omega
    have hv : AlgebraicIndependent ℚ (atomVal (A.take k) 0) := by
      convert hind.comp (Fin.cast hlen) (Fin.cast_injective hlen) using 1
      funext j
      simp [atomVal, List.getElem_take]
    have hr : Set.range ((fun i : Fin A.length => atomZ A[i]) ∘ Fin.castLE hk.le) =
        atomZ '' {b | b ∈ A.take k} := by
      ext x
      simp only [Set.mem_range, Function.comp, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨A[j.val], List.mem_take_iff_getElem.2 ⟨j, by simp; omega, rfl⟩, by simp⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
        rw [lt_min_iff] at hj
        exact ⟨⟨j, hj.1⟩, by simp⟩
    rw [hr]
    simpa using atomZ_not_mem_span hC hnd hk hv

end Pass

/-- The atoms of a pass over an integrand regular somewhere, as checked. -/
theorem pass_checked {e : Expr} {t : ℝ} (he : e.Regular t) {C : ConstField}
    (h : pass e = .field C) : ∃ (A αs : List Expr) (pα : Hex.DensePoly ℤ) (_ : Alpha pα)
      (_ : AlphaFits pα (A ++ αs).length),
        C = ⟨A ++ αs, pα⟩ ∧ Checked pα αs A ∧ A.Nodup := by
  obtain ⟨A, αs, pα, h1, h2, rfl, hα, hnd, hmem, hck⟩ := pass_eq_field he h
  exact ⟨A, αs, pα, h1, h2, rfl, ⟨hα, fun b hb => candidates_ok he b (hmem b hb), hck⟩, hnd⟩

/-- **The atoms are independent**, with Schanuel's conjecture: the atoms of a pass over an
integrand regular somewhere, with the algebraic constant, have independent values. -/
theorem atoms_independent (hS : SchanuelConjecture) {e : Expr} {t : ℝ} (he : e.Regular t)
    {C : ConstField} (h : pass e = .field C) : IndepAt C.pα (atomVal C.A 0) := by
  obtain ⟨A, αs, pα, _, _, rfl, hC, hnd⟩ := pass_checked he h
  exact hC.alpha.indepAt (hC.algebraicIndependent hS hnd)

end SympyProofs.Calculus.RischExpLogDecide
