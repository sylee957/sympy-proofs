module

public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Atoms
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Schanuel
public import Mathlib.Analysis.Complex.IsIntegral

/-! The constants of a pass are independent, with Schanuel's conjecture.

`Independent C` is what every candidate that passes keeps:

* the atoms `γ` are algebraically independent over `ℚ`, and their `z` (`atomZ`) are linearly
  independent;
* every `z` and `e^z` is algebraic over `ℚ(γ)`;
* the `ℚ`-span of the `z` of the atoms that are not rational meets that of the logarithms of
  rationals only in `0`. Rational atoms (`Expr.IsRatAtom`) are `π`, `log(−1)` and `log n` for
  naturals `n ≥ 2`.

**A new atom** (`Independent.addAtom`) has its `z` outside the `ℚ`-span of the others
(`atomZ_not_mem_span`), so Schanuel's conjecture applies to the `z` so far. An exponential passed
`expCheck`, and a logarithm `logCheck`. A rational atom in the span of the others is in the span
of the rational ones: `log(−1)` then in the span of real logarithms, and `log n` in that of `iπ`
and the `log n'` for naturals `n'` coprime to `n`, which a prime factor of `n` excludes. And when a
new `z` is in the sum of the other span and the logarithms of rationals, a power of its `e^z` is a
relation over the other `e^z`. For an exponential that makes the new atom algebraic over the
others, and for a logarithm `logCheck` excludes it.

**A new radical** (`Independent.addRadical`) keeps the atoms. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog ConstField HexPolyTheory

/-- The rational atoms: `π`, and logarithms of rationals. -/
def Expr.IsRatAtom (b : Expr) : Prop := b = .pi ∨ ∃ q : ℚ, b = .log (.rat q)

/-- The values of the atoms. -/
noncomputable def atomVal (A : List Expr) : Fin A.length → ℂ := fun i => A[i].val 0

theorem range_atomVal (A : List Expr) :
    Set.range (atomVal A) = (fun b : Expr => b.val 0) '' {b | b ∈ A} := by
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, atomVal, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem atomVal_mem {A : List Expr} {b : Expr} (hb : b ∈ A) : b.val 0 ∈ Set.range (atomVal A) := by
  rw [range_atomVal]
  exact ⟨b, hb, rfl⟩

theorem image_cons {M : Type} (f : Expr → M) (a : Expr) (A : List Expr) :
    f '' {b | b ∈ a :: A} = insert (f a) (f '' {b | b ∈ A}) := by
  rw [← Set.image_insert_eq]
  congr 1
  ext b
  simp

theorem range_atomVal_cons (a : Expr) (A : List Expr) :
    Set.range (atomVal A) ⊆ Set.range (atomVal (a :: A)) := by
  rw [range_atomVal, range_atomVal, image_cons]
  exact Set.subset_insert _ _

variable {C : ConstField}

/-- **The constants are independent**: what every candidate that passes keeps. -/
structure Independent (C : ConstField) : Prop where
  valid : C.Valid
  forms : AtomForms C.A
  real : Expr.pi ∈ C.A → ∀ i, (C.point 0 i).im = 0
  ratl : ∀ b ∈ C.A, b.IsRatAtom → b = .pi ∨ b = logNegOne ∨ ∃ n : ℕ, 2 ≤ n ∧ b = .log (.rat n)
  alg : ∀ b ∈ C.A, atomZ b ∈ algField (Set.range (atomVal C.A)) ∧
    Complex.exp (atomZ b) ∈ algField (Set.range (atomVal C.A))
  indep : AlgebraicIndependent ℚ (atomVal C.A)
  lin : LinearIndependent ℚ fun i : Fin C.A.length => atomZ C.A[i]
  inf : ∀ u ∈ Submodule.span ℚ (atomZ '' {b | b ∈ C.A ∧ ¬ b.IsRatAtom}),
    u ∈ Submodule.span ℚ ratLogs → u = 0

section Values

theorem atomVal_eq (hC : C.Valid) :
    (fun i : Fin C.Γ.m => C.point 0 i.castSucc) = atomVal C.A ∘ Fin.cast hC.length.symm := by
  rw [hC.point_castSucc]
  funext i
  simp [pointOf, atomVal, List.getD_eq_getElem?_getD, hC.length]

/-- **The constants have independent values** in the field. -/
theorem Independent.indepAt (hC : Independent C) : IndepAt C.Γ (n := 0) (C.point 0) := by
  refine indepAt_of_algebraicIndependent (hC.valid.alpha 0) ?_
  rw [atomVal_eq hC.valid]
  exact hC.indep.comp _ (Fin.cast_injective _)

/-- The algebraic constant is algebraic over the atoms. -/
theorem alpha_mem_algField (hC : C.Valid) : C.α.val 0 ∈ algField (Set.range (atomVal C.A)) := by
  set w : Fin C.Γ.m → ℂ := fun i => C.point 0 i.castSucc
  have hw : Set.range w ⊆ Set.range (atomVal C.A) := by
    change Set.range (fun i : Fin C.Γ.m => C.point 0 i.castSucc) ⊆ _
    rw [atomVal_eq hC]
    exact Set.range_comp_subset_range _ _
  let φ : RischExpLog.Poly C.Γ.m →+* IntermediateField.adjoin ℚ (Set.range w) :=
    (polyAtHom w).codRestrict _ fun p => aeval_mem_adjoin _
  have hm : (toPolynomial C.Γ.p).Monic := by
    have h2 := (HexMvPolyTheory.equiv (cmp := lexArray) (n := C.Γ.m) (R := ℤ)).injective
    have := C.Γ.monic
    rw [Bridge.recursiveMap_eq] at this
    exact (Function.Injective.monic_map_iff h2).2 this
  refine algField_mono hw (mem_algField.2 ⟨(toPolynomial C.Γ.p).map φ, (hm.map φ).ne_zero, ?_⟩)
  have h := (alphaAt_zero_iff (Γ := C.Γ)).1 (hC.alpha 0)
  rw [hC.point_last] at h
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h

/-- A value of an element of the field is algebraic over the atoms. -/
theorem HasValue.mem_algField (hC : C.Valid) {x : K C.Γ 0} {z : ℂ}
    (h : HasValue (n := 0) (C.point 0) x z) : z ∈ algField (Set.range (atomVal C.A)) := by
  refine (IntermediateField.adjoin_le_iff.2 ?_) h.mem_adjoin
  rintro _ ⟨i, rfl⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [hC.point_last]
    exact alpha_mem_algField hC
  · exact subset_algField _ (congrFun (atomVal_eq hC) i ▸ ⟨_, rfl⟩)

end Values

section Cases

/-- **The new atoms at independent values**: `π`, an exponential, the logarithm of a constant that
is not rational, `log(−1)`, or `log n` for a natural `n ≥ 2` that is a base or coprime to the
bases. -/
theorem atom_cases (hC : Independent C) {a : Expr} (har : ∀ s, a.Regular s)
    (h : a = .pi ∨ (∃ c z, a = .exp c ∧ C.constK c = some z ∧ expCheck C c z = .atom) ∨
      ∃ c w, a = .log c ∧ C.constF c = some w ∧ checkLog C a w = .atom) :
    a = .pi ∨
    (∃ c z, a = .exp c ∧ C.constK c = some z ∧ expCheck C c z = .atom) ∨
    (∃ c w, a = .log c ∧ C.constF c = some w ∧ K.mk w ≠ 0 ∧ logCheck C (.log c) w = .atom ∧
      ¬ a.IsRatAtom) ∨
    a = logNegOne ∨
    ∃ n : ℕ, 2 ≤ n ∧ a = .log (.rat n) ∧
      (n ∈ ratBases C.A ∨ ∀ b ∈ ratBases C.A, Nat.gcd n b = 1) := by
  rcases h with h | h | ⟨c, w, rfl, hw, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨hw0, hl | h | ⟨n, hn, rfl, hB⟩⟩ := checkLog_atom h
  · refine .inr (.inr (.inl ⟨c, w, rfl, hw, hw0, hl, ?_⟩))
    rintro (hp | ⟨q, hq⟩)
    · cases hp
    cases hq
    simp only [constF, Expr.evalBy, Option.some.injEq] at hw
    subst hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (har 0).2.ne_zero (by simp [Expr.val])
    have hr : MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ C.A})
        ((Expr.rat q).val 0 ^ 1) := by
      simpa [Expr.val] using MulRel.ratCast hq0
    exact logCheck_val hC.valid hC.forms hC.indepAt rfl hw0 (har 0).1 hl one_ne_zero hr
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨n, hn, rfl, hB⟩)))

end Cases

section Span

theorem atomZ_mem_ratLogs (hC : Independent C) {b : Expr} (hb : b ∈ C.A) (hR : b.IsRatAtom) :
    atomZ b ∈ ratLogs := by
  rcases hC.ratl b hb hR with rfl | rfl | ⟨p, hp, rfl⟩
  · exact ⟨-1, by norm_num, by simp [atomZ]⟩
  · exact ⟨-1, by norm_num, by simp [atomZ, logNegOne, Expr.val]⟩
  · exact ⟨p, by exact_mod_cast (by omega : p ≠ 0), by simp [atomZ, Expr.val]⟩

/-- **A logarithm of a rational in the span of the `z`** is in the span of the `z` of the rational
atoms. -/
theorem mem_span_ratAtoms (hC : Independent C) {x : ℂ} (hx : x ∈ Submodule.span ℚ ratLogs)
    (hmem : x ∈ Submodule.span ℚ (atomZ '' {b | b ∈ C.A})) :
    x ∈ Submodule.span ℚ (atomZ '' {b | b ∈ C.A ∧ b.IsRatAtom}) := by
  have hsplit : atomZ '' {b | b ∈ C.A} =
      atomZ '' {b | b ∈ C.A ∧ ¬ b.IsRatAtom} ∪ atomZ '' {b | b ∈ C.A ∧ b.IsRatAtom} := by
    rw [← Set.image_union]
    congr 1
    ext b
    by_cases hR : b.IsRatAtom <;> simp [hR]
  rw [hsplit, Submodule.span_union, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, v, hv', rfl⟩ := hmem
  have hvr : v ∈ Submodule.span ℚ ratLogs := Submodule.span_le.2 (by
    rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
    exact Submodule.subset_span (atomZ_mem_ratLogs hC hb hR)) hv'
  have hu' : u = (u + v) - v := by ring
  rw [hC.inf u hu (hu' ▸ Submodule.sub_mem _ hx hvr), zero_add]
  exact hv'

theorem log_neg_one_not_mem (hC : Independent C) (hπ : Expr.pi ∉ C.A) (hl : logNegOne ∉ C.A) :
    Complex.log (-1) ∉ Submodule.span ℚ (atomZ '' {b | b ∈ C.A}) := by
  intro hmem
  have hx : Complex.log (-1) ∈ Submodule.span ℚ ratLogs :=
    Submodule.subset_span ⟨-1, by norm_num, by simp⟩
  apply log_neg_one_not_mem_span
  refine Submodule.span_mono ?_ (mem_span_ratAtoms hC hx hmem)
  rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
  rcases hC.ratl b hb hR with rfl | rfl | ⟨p, hp, rfl⟩
  · exact absurd hb hπ
  · exact absurd hb hl
  · exact ⟨p, hp, by simp [atomZ, Expr.val]⟩

theorem atomZ_logNegOne : atomZ logNegOne = Complex.log (-1) := by
  simp [atomZ, logNegOne, Expr.val]

theorem atomZ_log_nat (n : ℕ) : atomZ (.log (.rat n)) = Complex.log n := by simp [atomZ, Expr.val]

/-- **`π` and `log(−1)`** are not both atoms. -/
theorem not_pi_and_logNegOne {P : List Expr}
    (h : Expr.pi ∈ P → ∀ b ∈ P, (b.val 0).im = 0) : ¬ (Expr.pi ∈ P ∧ logNegOne ∈ P) := by
  rintro ⟨h1, h2⟩
  have := h h1 _ h2
  rw [Expr.val_logNegOne] at this
  simp [Real.pi_ne_zero] at this

/-- **The check of an atom at the values.** The `z` of a new atom is outside the `ℚ`-span of the
others. -/
theorem atomZ_not_mem_span (hC : Independent C) {a : Expr} (har : ∀ s, a.Regular s)
    (hnot : a ∉ C.A) (hπ : Expr.pi ∈ a :: C.A → ∀ b ∈ a :: C.A, (b.val 0).im = 0)
    (h : a = .pi ∨ (∃ c z, a = .exp c ∧ C.constK c = some z ∧ expCheck C c z = .atom) ∨
      ∃ c w, a = .log c ∧ C.constF c = some w ∧ checkLog C a w = .atom) :
    atomZ a ∉ Submodule.span ℚ (atomZ '' {b | b ∈ C.A}) := by
  have hne := not_pi_and_logNegOne hπ
  rcases atom_cases hC har h with rfl | ⟨c, z, rfl, hz, he⟩ | ⟨c, w, rfl, hw, hw0, hl, -⟩ | rfl |
    ⟨n, hn, rfl, hB⟩
  · exact log_neg_one_not_mem hC hnot fun h =>
      hne ⟨List.mem_cons_self, List.mem_cons_of_mem _ h⟩
  · exact expCheck_val hC.valid hC.forms hC.real hC.indepAt hz (har 0) he
  · intro hmem
    obtain ⟨M, hM, hrel⟩ := MulRel.exp_of_mem_span hmem
    rw [Set.image_image] at hrel
    apply logCheck_val hC.valid hC.forms hC.indepAt hw hw0 (har 0).1 hl hM
    rwa [Complex.exp_nat_mul, atomZ, Complex.exp_log (har 0).2.ne_zero] at hrel
  · rw [atomZ_logNegOne]
    exact log_neg_one_not_mem hC
      (fun h => hne ⟨List.mem_cons_of_mem _ h, List.mem_cons_self⟩) hnot
  · have hB' : ∀ b ∈ ratBases C.A, Nat.gcd n b = 1 :=
      hB.resolve_left fun hm => hnot (mem_ratBases.1 hm).2
    intro hmem
    have hx : atomZ (.log (.rat n)) ∈ Submodule.span ℚ ratLogs :=
      Submodule.subset_span ⟨n, by exact_mod_cast (by omega : n ≠ 0), by simp [atomZ_log_nat]⟩
    apply log_nat_not_mem_span hn
    rw [← atomZ_log_nat]
    refine Submodule.span_mono ?_ (mem_span_ratAtoms hC hx hmem)
    rintro _ ⟨b, ⟨hb, hR⟩, rfl⟩
    rcases hC.ratl b hb hR with rfl | rfl | ⟨p, hp, rfl⟩
    · exact Or.inr (by simp [atomZ])
    · exact Or.inr (by simp [atomZ_logNegOne])
    · refine Or.inl ⟨p, hp, ?_, atomZ_log_nat p⟩
      rw [Nat.gcd_comm]
      exact hB' p (mem_ratBases.2 ⟨hp, hb⟩)

end Span

section Add

/-- The check of `π` at the values: beside it every constant is real. -/
theorem piCheck_spec {C : ConstField} (hC : ∀ b ∈ C.names, b.hasX = false)
    (h : piCheck C = true) (hπ : Expr.pi ∈ C.A) : ∀ b ∈ C.names, (b.val 0).im = 0 := by
  unfold piCheck at h
  have h : C.names.all Expr.isReal = true := by simpa [hπ] using h
  exact fun b hb => Expr.isReal_spec b (List.all_eq_true.1 h b hb) (hC b hb) 0

theorem point_im {C : ConstField} (h : ∀ b ∈ C.names, (b.val 0).im = 0)
    (i : Fin (C.Γ.vars 0)) : (C.point 0 i).im = 0 :=
  getD_prop (P := fun e => (e.val 0).im = 0) (by simp [Expr.val]) h i

/-- **A new atom** keeps the constants independent, with Schanuel's conjecture. -/
theorem Independent.addAtom (hS : SchanuelConjecture) (hC : Independent C) {a : Expr}
    (ha : a.hasX = false) (har : ∀ s, a.Regular s) (hnot : a ∉ C.A)
    (h : a = .pi ∨ (∃ c z, a = .exp c ∧ C.constK c = some z ∧ expCheck C c z = .atom) ∨
      ∃ c w, a = .log c ∧ C.constF c = some w ∧ checkLog C a w = .atom)
    (hπ : piCheck (C.addAtom a) = true) : Independent (C.addAtom a) := by
  have hv' := hC.valid.addAtom ⟨ha, har⟩
  have hreal := piCheck_spec (fun b hb => (hv'.const b hb).1) hπ
  have hz := atomZ_not_mem_span hC har hnot
    (fun h b hb => hreal h b (List.mem_append_left _ hb)) h
  have hcases := atom_cases hC har h
  have hsub := algField_mono (range_atomVal_cons a C.A)
  set T := Set.range (atomVal (a :: C.A))
  have haT : a.val 0 ∈ algField T := subset_algField _ (atomVal_mem List.mem_cons_self)
  -- the `z` and the `e^z` of the new atom are algebraic over the atoms
  have halg : atomZ a ∈ algField T ∧ Complex.exp (atomZ a) ∈ algField T := by
    rcases hcases with rfl | ⟨c, z, rfl, hz, -⟩ | ⟨c, w, rfl, hw, -⟩ | rfl | ⟨n, hn, rfl, -⟩
    · rw [atomZ, Complex.exp_log (by norm_num), Complex.log_neg_one]
      exact ⟨mul_mem haT (isAlgebraic_mem_algField (Complex.isIntegral_I ℚ).isAlgebraic),
        neg_mem (one_mem _)⟩
    · exact ⟨hsub ((constK_hasValue hC.valid c hz (har 0)).mem_algField hC.valid), haT⟩
    · refine ⟨haT, ?_⟩
      rw [atomZ, Complex.exp_log (har 0).2.ne_zero]
      exact hsub ((constF_hasValue hC.valid c hw (har 0).1).mem_algField hC.valid)
    · refine ⟨haT, ?_⟩
      rw [atomZ_logNegOne, Complex.exp_log (by norm_num)]
      exact neg_mem (one_mem _)
    · refine ⟨haT, ?_⟩
      rw [atomZ_log_nat, Complex.exp_log (by exact_mod_cast (by omega : n ≠ 0))]
      exact natCast_mem _ n
  have halg' : ∀ b ∈ a :: C.A, atomZ b ∈ algField T ∧ Complex.exp (atomZ b) ∈ algField T := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact halg
    · exact ⟨hsub (hC.alg b hb).1, hsub (hC.alg b hb).2⟩
  have hlin : LinearIndependent ℚ fun i : Fin (a :: C.A).length => atomZ (a :: C.A)[i] := by
    have he : (fun i : Fin (a :: C.A).length => atomZ (a :: C.A)[i]) =
        (Fin.cons (atomZ a) fun i : Fin C.A.length => atomZ C.A[i] :
          Fin (C.A.length + 1) → ℂ) := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rw [he]
    refine linearIndependent_finCons.2 ⟨hC.lin, ?_⟩
    convert hz using 3
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, i.isLt, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hind : AlgebraicIndependent ℚ (atomVal (a :: C.A)) :=
    algebraicIndependent_of_schanuel hS _ _ hlin (fun i => (halg' _ (List.getElem_mem _)).1)
      fun i => (halg' _ (List.getElem_mem _)).2
  -- the new atom is transcendental over the others
  have htr : a.val 0 ∉ algField (Set.range (atomVal C.A)) := by
    have h1 := hind.transcendental_adjoin (s := Set.range (Fin.succ (n := C.A.length)))
      (i := (0 : Fin (C.A.length + 1))) (by simp)
    rw [← IntermediateField.transcendental_adjoin_iff, ← Set.range_comp] at h1
    exact fun h2 => h1 (mem_algField.1 h2)
  refine ⟨hv', fun b hb => ?_, fun h => point_im (hreal h), fun b hb hR => ?_, halg', hind,
    hlin, ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · rcases hcases with h | ⟨c, z, h, -⟩ | ⟨c, w, h, -⟩ | h | ⟨n, -, h, -⟩
      · exact .inl h
      · exact .inr ⟨c, .exp c, by rw [h]; rfl⟩
      · exact .inr ⟨.log c, c, by rw [h]; rfl⟩
      · exact .inr ⟨logNegOne, .rat (-1), by rw [h]; rfl⟩
      · exact .inr ⟨.log (.rat n), .rat n, by rw [h]; rfl⟩
    · exact hC.forms b hb
  · rcases List.mem_cons.1 hb with rfl | hb
    · rcases hcases with h | ⟨c, z, rfl, -⟩ | ⟨c, w, -, -, -, -, hn⟩ | h | ⟨n, hn, h, -⟩
      · exact .inl h
      · rcases hR with h | ⟨q, h⟩ <;> cases h
      · exact absurd hR hn
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨n, hn, h⟩)
    · exact hC.ratl b hb hR
  · change ∀ u ∈ Submodule.span ℚ (atomZ '' {b | b ∈ a :: C.A ∧ ¬ b.IsRatAtom}), _
    intro u hu hl
    by_cases hR : a.IsRatAtom
    · have hs : {b | b ∈ a :: C.A ∧ ¬ b.IsRatAtom} = {b | b ∈ C.A ∧ ¬ b.IsRatAtom} := by
        ext b
        simp only [Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ⟨rfl | hb, hn⟩
          · exact absurd hR hn
          · exact ⟨hb, hn⟩
        · rintro ⟨hb, hn⟩
          exact ⟨Or.inr hb, hn⟩
      rw [hs] at hu
      exact hC.inf u hu hl
    have hs : atomZ '' {b | b ∈ a :: C.A ∧ ¬ b.IsRatAtom} =
        insert (atomZ a) (atomZ '' {b | b ∈ C.A ∧ ¬ b.IsRatAtom}) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext b
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨rfl | hb, hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, hn⟩
      · rintro (rfl | ⟨hb, hn⟩)
        · exact ⟨Or.inl rfl, hR⟩
        · exact ⟨Or.inr hb, hn⟩
    rw [hs, Submodule.mem_span_insert] at hu
    obtain ⟨c, u', hu', rfl⟩ := hu
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, zero_add] at hl ⊢
      exact hC.inf u' hu' hl
    exfalso
    have hza : atomZ a ∈
        Submodule.span ℚ (atomZ '' {b | b ∈ C.A ∧ ¬ b.IsRatAtom} ∪ ratLogs) := by
      have he : atomZ a = c⁻¹ • ((c • atomZ a + u') - u') := by
        rw [add_sub_cancel_right, inv_smul_smul₀ hc]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.span_mono Set.subset_union_right hl)
        (Submodule.span_mono Set.subset_union_left hu'))
    obtain ⟨M, hM, hrel⟩ := MulRel.exp_of_mem_span_ratLogs hza
    have hrel : MulRel ((fun b => Complex.exp (atomZ b)) '' {b | b ∈ C.A})
        (Complex.exp (M * atomZ a)) :=
      hrel.mono (by
        rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb.1, rfl⟩)
    rw [Complex.exp_nat_mul] at hrel
    rcases hcases with h | ⟨c', z, rfl, -⟩ | ⟨c', w, rfl, hw, hw0, hl', -⟩ | h | ⟨p, -, h, -⟩
    · exact hR (.inl h)
    · have hmem := hrel.mem_intermediateField (L := algField (Set.range (atomVal C.A))) (by
        rintro _ ⟨b, hb, rfl⟩
        exact (hC.alg b hb).2)
      refine htr (mem_algField_of_isAlgebraic le_rfl ?_)
      exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero hM)
        (isAlgebraic_algebraMap (⟨_, hmem⟩ : algField (Set.range (atomVal C.A))))
    · apply logCheck_val hC.valid hC.forms hC.indepAt hw hw0 (har 0).1 hl' hM
      rwa [atomZ, Complex.exp_log (har 0).2.ne_zero] at hrel
    · exact hR (.inr ⟨-1, h⟩)
    · exact hR (.inr ⟨p, h⟩)

/-- **A field with the same atoms** keeps them independent. -/
theorem Independent.of_atoms (hC : Independent C) {C' : ConstField} (hv : C'.Valid)
    (hA : C'.A = C.A) (hπ : piCheck C' = true) : Independent C' := by
  have hreal := piCheck_spec (fun b hb => (hv.const b hb).1) hπ
  obtain ⟨Γ', A', α', keys'⟩ := C'
  subst hA
  exact ⟨hv, hC.forms, fun h => point_im (hreal h), hC.ratl, hC.alg, hC.indep, hC.lin, hC.inf⟩

end Add

/-- **The constants of a pass are independent**, with Schanuel's conjecture, for an integrand
regular somewhere. -/
theorem pass_independent (hS : SchanuelConjecture) {e : Expr} {t : ℝ} (he : e.Regular t)
    (h : pass e = .field C) : Independent C := by
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨C₀, h, hA, -, h0⟩
  · cases h
  · cases h
  refine passFrom_field (P := Independent) (fun C C' a ha hnot hc hπ hC => ?_) h ?_
  · obtain ⟨hax, har⟩ := candidates_ok he a ha
    rcases checkAtom_field hc with ⟨rfl, hk⟩ | ⟨q, c, f, rfl, hf, hc⟩
    · exact hC.addAtom hS hax har hnot hk hπ
    · obtain ⟨hv, hA⟩ := hC.valid.addRadical q.den_ne_zero
        ⟨by simpa [Expr.hasX] using hax, fun s => (har s).2⟩ hf hc
      exact hC.of_atoms hv hA hπ
  · have : IsEmpty (Fin C₀.A.length) := by rw [hA]; exact Fin.isEmpty'
    refine ⟨h0 t he, ?_, ?_, ?_, ?_, algebraicIndependent_empty_type, linearIndependent_empty_type,
      ?_⟩
    all_goals simp [hA, AtomForms]

/-- **The constants have independent values**, with Schanuel's conjecture. -/
theorem pass_indepAt (hS : SchanuelConjecture) {e : Expr} {t : ℝ} (he : e.Regular t)
    (h : pass e = .field C) : IndepAt C.Γ (n := 0) (C.point 0) :=
  (pass_independent hS he h).indepAt

end SympyProofs.Calculus.RischExpLogDecide
