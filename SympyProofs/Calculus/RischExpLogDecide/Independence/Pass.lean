module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof

/-! The atoms of a pass, as checked.

* **The atoms** (`pass_eq_field`). When a pass gives a field, its atoms are the candidates and the
  algebraic constant. Every candidate passed against those before it, and no two are equal.
* **Each atom** (`checkAtom_atom`) is `π` with no `log(−1)` before it, an exponential that passed
  `expCheck`, a logarithm that passed `logCheck`, `log(−1)` with no `π` before it, or `log n` for
  a natural `n ≥ 2` that is a base before it or coprime to those bases (`mem_ratBases`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Atoms

/-- The candidates have no repetition. -/
theorem Expr.nodup_candidates : ∀ (e : Expr) {acc : List Expr}, acc.Nodup →
    (e.candidates acc).Nodup
  | .x, _, h | .rat _, _, h | .I, _, h => h
  | .pi, acc, h => by
    simp only [Expr.candidates]
    split_ifs with hc
    · exact h
    · exact h.append (List.nodup_singleton _) (by simpa using hc)
  | .add b c, _, h | .mul b c, _, h =>
    Expr.nodup_candidates c (Expr.nodup_candidates b h)
  | .neg b, _, h | .inv b, _, h | .pow b _, _, h => Expr.nodup_candidates b h
  | .exp b, acc, h => by
    simp only [Expr.candidates]
    split_ifs with hk hc
    · exact h
    · exact Expr.nodup_candidates b h
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact (Expr.nodup_candidates b h).append (List.nodup_singleton _) (by simpa using hc.2)
  | .log b, acc, h => by
    simp only [Expr.candidates]
    split_ifs with hc
    · exact Expr.nodup_candidates b h
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact (Expr.nodup_candidates b h).append (List.nodup_singleton _) (by simpa using hc.2)

/-- The atoms of a pass from `A` are `A`, the candidates and the algebraic constant, and each
candidate passed its check. -/
theorem passFrom_eq_field {αs : List Expr} {hα : ∀ A : List Expr, AlphaFits pα (A ++ αs).length} :
    ∀ {A cs : List Expr} {C : ConstField}, passFrom αs hα A cs = .field C →
      C = @ConstField.mk (A ++ cs ++ αs) pα _ (hα _) ∧
        ∀ (i : ℕ) (hi : i < cs.length), checkAtom pα αs (A ++ cs.take i) cs[i] = .atom
  | A, [], C, h => by
    simp only [passFrom, Pass.field.injEq] at h
    subst h
    exact ⟨by simp, fun i hi => absurd hi (by simp)⟩
  | A, a :: cs, C, h => by
    unfold passFrom at h
    split at h
    · rename_i hc
      obtain ⟨rfl, h2⟩ := passFrom_eq_field h
      refine ⟨by simp, fun i hi => ?_⟩
      cases i with
      | zero => simpa using hc
      | succ i =>
        have := h2 i (by simpa using hi)
        simpa using this
    · cases h
    · cases h

/-- **The field of a pass** has the candidates as its atoms, with no repetition, and the algebraic
constant, for an integrand regular somewhere, and each atom passed its check against the atoms
before it. -/
theorem pass_eq_field {e : Expr} {t : ℝ} (he : e.Regular t) {C : ConstField}
    (h : pass e = .field C) :
    ∃ (A αs : List Expr) (pα : Hex.DensePoly ℤ) (_ : Alpha pα)
      (_ : AlphaFits pα (A ++ αs).length), C = ⟨A ++ αs, pα⟩ ∧ IsAlpha pα αs ∧ A.Nodup ∧
        (∀ b ∈ A, b ∈ e.candidates []) ∧
        ∀ (i : ℕ) (hi : i < A.length), checkAtom pα αs (A.take i) A[i] = .atom := by
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨αs, pα, hpα, hα, h, -, h0⟩
  · cases h
  · cases h
  · obtain ⟨h1, h2⟩ := passFrom_eq_field h
    simp only [List.nil_append] at h2
    exact ⟨e.candidates [], αs, pα, hpα, hα _, h1, h0 t he,
      Expr.nodup_candidates e List.nodup_nil, fun _ hb => hb, h2⟩

end Atoms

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

/-- **The check of an atom.** A candidate passes as `π` with no `log(−1)` before it, as an
exponential that passed `expCheck`, as a logarithm that passed `logCheck`, as `log(−1)` with no
`π` before it, or as `log n` for a natural `n ≥ 2` that is a base before it or coprime to those
bases. -/
theorem checkAtom_atom {αs P : List Expr} {a : Expr} (h : checkAtom pα αs P a = .atom) :
    (a = .pi ∧ logNegOne ∉ P ∧ αs = []) ∨
    (∃ c z, a = .exp c ∧ constK (pα := pα) (P ++ αs) c = some z ∧
      expCheck (P ++ αs) P c z = .atom) ∨
    (∃ c w, a = .log c ∧ constK (pα := pα) (P ++ αs) c = some w ∧ w ≠ 0 ∧
      logCheck (P ++ αs) P a w = .atom) ∨
    (a = logNegOne ∧ Expr.pi ∉ P) ∨
    (∃ n : ℕ, 2 ≤ n ∧ a = .log (.rat n) ∧
      (n ∈ ratBases P ∨ ∀ b ∈ ratBases P, Nat.gcd n b = 1)) := by
  unfold checkAtom at h
  split at h
  · split_ifs at h with hc
    rw [not_or, not_not] at hc
    exact Or.inl ⟨rfl, by simpa using hc.1, hc.2⟩
  · split at h
    · cases h
    · rename_i c _ z hz
      exact Or.inr (Or.inl ⟨c, z, rfl, hz, h⟩)
  · rename_i c
    split at h
    · cases h
    rename_i w hw
    split_ifs at h with hw0
    split at h
    · rename_i q hq
      split at h
      · cases h
      split at h
      · cases h
      rename_i r hr
      split_ifs at h with hra hq1
      subst hra
      rcases canonLog_log hr with ⟨rfl, rfl⟩ | ⟨n, hn, -, rfl, hB⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun hm => hq1 ⟨rfl, by simpa using hm⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl, hB⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨c, w, rfl, hw, hw0, h⟩))
  · cases h

/-- Every atom of the terms: an atom of `B` with a `z` and an `e^z` gives a term. -/
theorem mem_terms_of_mem {A : List Expr} : ∀ {B : List Expr} {ts : List (Term A.length)},
    terms A B = some ts → ∀ {a z w : Expr}, a ∈ B → zw a = some (z, w) →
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
      obtain ⟨zK, -, wK, -, l, hl, rfl⟩ := h
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hzw'] at hzw
        simp only [Option.some.injEq, Prod.mk.injEq] at hzw
        exact ⟨_, List.mem_cons_self, rfl, hzw.1, hzw.2⟩
      · obtain ⟨t, ht, h1⟩ := mem_terms_of_mem hl ha hzw
        exact ⟨t, List.mem_cons_of_mem _ ht, h1⟩

end SympyProofs.Calculus.RischExpLogDecide
