module

public import SympyProofs.Calculus.RischExpLogDecide.Constants.Program
public import SympyProofs.Calculus.RischExpLogDecide.Algebraic.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Field.Derivation
public import SympyProofs.Calculus.RischExpLogDecide.Field.Extend
public import SympyProofs.Calculus.RischExpLog.Proofs.Linear

/-! The laws of the constants hold at the values, with the principal logarithm.

* **Laws.** The field of the constants gives them their values (`ConstField.Valid`), so a relation
  checked in it holds at the values. So an exponential is the product of powers of the earlier
  `e^z`, and `M log c` differs from `log r + Σᵢ kᵢ zᵢ` by `2πi n`, an integer that the enclosure
  fixes. Every law has the value of its left side and a regular right side, at every point
  (`pass_laws`).
* **Radicals.** The laws of a dependent radical are laws of logarithms too, over the radicands or
  their factors instead of the atoms (`radicalLaws_holds`).
* **The field.** Every candidate that passes keeps the field valid (`pass_valid`).
* **Rewriting.** So a rewritten integrand has the values of the input, and is regular where the
  input is (`constants_spec`).
* **Completeness.** A check finds every relation in the field (`expCheck_atom`,
  `logCheck_atom`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory ConstField

namespace Expr

/-- An expression in `e` is regular where `e` is. -/
theorem regular_of_mem_subs {a : Expr} {t : ℝ} : ∀ {e : Expr}, a ∈ e.subs → e.Regular t →
    a.Regular t
  | .x, h, he | .rat _, h, he | .I, h, he | .pi, h, he => by
    rw [List.mem_singleton.1 h]
    exact he
  | .add b c, h, he | .mul b c, h, he => by
    rcases List.mem_cons.1 h with rfl | h
    · exact he
    · exact (List.mem_append.1 h).elim (regular_of_mem_subs · he.1) (regular_of_mem_subs · he.2)
  | .neg b, h, he | .exp b, h, he => by
    rcases List.mem_cons.1 h with rfl | h
    · exact he
    · exact regular_of_mem_subs h he
  | .inv b, h, he | .pow b _, h, he | .log b, h, he => by
    rcases List.mem_cons.1 h with rfl | h
    · exact he
    · exact regular_of_mem_subs h he.1

theorem radical_spec {r a : Expr} {q : ℚ} (h : r.radical = some (a, q)) :
    r = .exp (.mul (.rat q) (.log a)) ∧ a.hasX = false := by
  unfold radical at h
  split at h
  · split_ifs at h with hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
    exact ⟨rfl, hx.1⟩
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
    unfold candidates at h
    split at h
    all_goals try first | contradiction | exact Or.inl h
    · rename_i q c he
      cases he
      have hc : ∀ {l}, a ∈ c.candidates l → a ∈ l ∨ (a.hasX = false ∧
          ∀ t, (exp (.mul (.rat q) (.log c))).Regular t → a.Regular t) := fun h =>
        (mem_candidates c h).imp_right fun h => ⟨h.1, fun t ht => h.2 t ht.2.1⟩
      dsimp only at h
      split_ifs at h with _ hx
      · exact Or.inl h
      · exact hc h
      · rcases List.mem_append.1 h with h | h
        · exact hc h
        · rw [List.mem_singleton.1 h]
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
          exact Or.inr ⟨by simpa [radicalKey, hasX] using hx.1, fun _ ht => ⟨trivial, ht.2⟩⟩
    · rename_i he
      cases he
      dsimp only at h
      have hb : ∀ {l}, a ∈ b.candidates l → a ∈ l ∨ (a.hasX = false ∧
          ∀ t, (exp b).Regular t → a.Regular t) := mem_candidates b
      split_ifs at h with hc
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

variable {C : ConstField}

theorem zw_spec {a z w : Expr} (h : zw a = some (z, w)) :
    (a = .exp z ∧ w = .exp z) ∨ (a = .log w ∧ z = .log w) := by
  cases a <;> simp only [zw, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  · exact Or.inl ⟨by rw [h.1], by rw [← h.2, h.1]⟩
  · exact Or.inr ⟨by rw [h.2], by rw [← h.1, h.2]⟩

theorem mem_terms : ∀ {B : List Expr} {ts : List (Term C.Γ)},
    terms C B = some ts → ∀ t ∈ ts, t.atom ∈ B ∧ zw t.atom = some (t.z, t.w) ∧
      C.constK t.z = some t.zK ∧ C.constF t.w = some t.wF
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
      obtain ⟨zK, hz, wF, hw, l, hl, rfl⟩ := h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨List.mem_cons_self, hzw, hz, hw⟩
      · obtain ⟨h1, h2⟩ := mem_terms hl t ht
        exact ⟨List.mem_cons_of_mem a h1, h2⟩

/-- The facts of a term at the values: constant and regular `z` and `e^z`, with
`exp z = e^z ≠ 0`. -/
structure Term.Good {Γ : Consts} (t : Term Γ) : Prop where
  z_hasX : t.z.hasX = false
  w_hasX : t.w.hasX = false
  z_reg : ∀ s, t.z.Regular s
  w_reg : ∀ s, t.w.Regular s
  exp_z : ∀ s, Complex.exp (t.z.val s) = t.w.val s
  w_ne : ∀ s, t.w.val s ≠ 0
  atom_exp : isExpAtom t.atom = true → t.atom = .exp t.z

theorem good_of_zw {Γ : Consts} {t : Term Γ} (h : zw t.atom = some (t.z, t.w))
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

/-- A term whose `e^z` has its value in the field. -/
def Term.HasW (C : ConstField) (t : Term C.Γ) : Prop :=
  t.Good ∧ ∀ s, HasValue (n := 0) (C.point s) t.wK (t.w.val s)

theorem terms_good (hC : C.Valid) {ts : List (Term C.Γ)} (h : terms C C.A = some ts)
    {t : Term C.Γ} (ht : t ∈ ts) : t.Good ∧ ∀ s, HasValue (n := 0) (C.point s) t.zK (t.z.val s) ∧
      HasValue (n := 0) (C.point s) t.wK (t.w.val s) := by
  obtain ⟨hmem, hzw, hz, hw⟩ := mem_terms h t ht
  have hg := good_of_zw hzw (hC.mem_A _ hmem).1 (hC.mem_A _ hmem).2
  exact ⟨hg, fun s => ⟨constK_hasValue hC _ hz (hg.z_reg s),
    constF_hasValue hC _ hw (hg.w_reg s)⟩⟩

theorem ratOfC_spec {Γ : Consts} {c : K Γ 0} {q : ℚ} (h : ratOfC c = some q) :
    c = (q : K Γ 0) := by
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
theorem expFactor_val {Γ : Consts} {L : ℕ} (hL : L ≠ 0) {p : Term Γ × ℚ} (hg : p.1.Good)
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

theorem expFactor_regular {Γ : Consts} {L : ℕ} {p : Term Γ × ℚ} (hg : p.1.Good) (s : ℝ) :
    (expFactor L p).1.Regular s ∧ (expFactor L p).1.val s ≠ 0 := by
  unfold expFactor
  split_ifs
  · exact ⟨hg.w_reg s, hg.w_ne s⟩
  all_goals exact ⟨Expr.regular_scaleE (hg.z_reg s), Complex.exp_ne_zero _⟩

/-- **The laws of an exponential relation** `c = Σᵢ qᵢ zᵢ` hold, over terms that are good and
have their values in `K`. -/
theorem expLaws_holds {c : Expr} {zc : K C.Γ 0} {ps : List (Term C.Γ × ℚ)}
    (hgood : ∀ p ∈ ps, p.1.Good ∧ ∀ s, HasValue (n := 0) (C.point s) p.1.zK (p.1.z.val s))
    (hc : ∀ s, HasValue (n := 0) (C.point s) zc (c.val s)) (h1 : zc = ratComb ps)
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
theorem expCheck_laws (hC : C.Valid) {c : Expr} {z : K C.Γ 0} (hz : C.constK c = some z)
    (hcx : c.hasX = false) (hcr : ∀ s, c.Regular s) {ls : List (Expr × Expr)}
    (h : expCheck C c z = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  unfold expCheck at h
  split at h
  · cases h
  rename_i ts hts
  split at h
  · cases h
  rename_i qs _
  dsimp only at h
  have hgood : ∀ p ∈ ts.zip qs, p.1.Good ∧
      ∀ s, HasValue (n := 0) (C.point s) p.1.zK (p.1.z.val s) := fun p hp =>
    ⟨(terms_good hC hts (List.of_mem_zip hp).1).1,
      fun s => ((terms_good hC hts (List.of_mem_zip hp).1).2 s).1⟩
  have hc : ∀ s, HasValue (n := 0) (C.point s) z (c.val s) := fun s =>
    constK_hasValue hC c hz (hcr s)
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
    · exact ⟨good_of_zw rfl (by simpa [Expr.hasX] using hcx) (fun s => hcr s), hc⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact hgood p' (List.mem_filter.1 hp').1
  split_ifs at h with h1 h2
  all_goals
    cases h
    simp only [not_or, not_not] at h1
  · cases hs : swapLaws c z (ts.zip qs) with
    | some ls' => exact hswap hs
    | none => exact expLaws_holds hgood hc h1.1 h1.2
  · exact expLaws_holds hgood hc h1.1 h1.2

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

theorem rootPow_spec {Γ : Consts} {u : K Γ 0} : ∀ {fuel n : ℕ} {acc : K Γ 0} {N : ℕ} {r : ℚ},
    acc = u ^ n → rootPow u fuel n acc = some (N, r) → n ≤ N ∧ u ^ N = (r : K Γ 0)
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

theorem powProd_pow {Γ : Consts} (ps : List (Term Γ × ℤ)) (N : ℕ) :
    powProd (ps.map fun p => (p.1, p.2 * N)) = powProd ps ^ N := by
  induction ps with
  | nil => simp [powProd]
  | cons p ps ih =>
    simp only [powProd, List.map_cons, List.prod_cons, mul_pow] at ih ⊢
    rw [ih, zpow_mul, zpow_natCast]

/-- **The law of a logarithm.** When `c^M = r Πᵢ wᵢ^{kᵢ}` is checked in `K`, the law of
`logCheckOver` holds, with its integer fixed by the enclosure. -/
theorem logCheckOver_laws {c : Expr} {w : Frac C.Γ 0} {ts0 : List (Term C.Γ)}
    (hts : ∀ t ∈ ts0, t.HasW C) (hw : ∀ s, HasValue (n := 0) (C.point s) (K.mk w) (c.val s))
    (hc : c.hasX = false) (hcr : ∀ s, (Expr.log c).Regular s)
    {ls : List (Expr × Expr)} (h : logCheckOver ts0 (.log c) w = .laws ls) :
    ∀ l ∈ ls, LawHolds l := by
  unfold logCheckOver at h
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
  replace hrel : K.mk w ^ (M₀ * N) = (r : K C.Γ 0) * powProd (ps₀.map fun p => (p.1, p.2 * N)) := by
    rw [pow_mul, hrel, mul_pow, hN, powProd_pow]
  set M := M₀ * N
  set ps := ps₀.map fun p => (p.1, p.2 * (N : ℤ)) with hps'
  set R := logSum r ps with hR
  have hgood : ∀ p ∈ ps, p.1.HasW C := fun p hp => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact hts _ (List.mem_filter.1 (List.of_mem_zip hp').1).1
  clear_value ps M
  have hc0 : ∀ s, c.val s ≠ 0 := fun s => (hcr s).2.ne_zero
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  -- the relation at the values
  have hrelv : ∀ s, c.val s ^ M = r * (ps.map fun p => p.1.w.val s ^ p.2).prod := by
    intro s
    have hv := (hw s).pow M
    rw [hrel, powProd] at hv
    exact hv.unique ((hasValue_ratCast hv.alphaAt r).mul (HasValue.list_prod hv.alphaAt fun p hp =>
      ((hgood p hp).2 s).zpow p.2 fun _ => (hgood p hp).1.w_ne s))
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

/-- The law of `logCheck`, over the atoms, holds. -/
theorem logCheck_laws (hC : C.Valid) {c : Expr} {w : Frac C.Γ 0}
    (hw : C.constF c = some w) (hc : c.hasX = false) (hcr : ∀ s, (Expr.log c).Regular s)
    {ls : List (Expr × Expr)} (h : logCheck C (.log c) w = .laws ls) :
    ∀ l ∈ ls, LawHolds l := by
  unfold logCheck at h
  split at h
  · cases h
  · rename_i ts hts
    refine logCheckOver_laws (fun t ht => ?_) (fun s => constF_hasValue hC c hw (hcr s).1) hc hcr h
    obtain ⟨h1, h2⟩ := terms_good hC hts ht
    exact ⟨h1, fun s => (h2 s).2⟩

/-- The term of a logarithm has its value. -/
theorem logTerm_hasW {a : Expr} {f : Frac C.Γ 0} (ha : a.hasX = false)
    (har : ∀ s, (Expr.log a).Regular s)
    (hf : ∀ s, HasValue (n := 0) (C.point s) (K.mk f) (a.val s)) : (logTerm a f).HasW C :=
  ⟨good_of_zw rfl ha har, hf⟩

/-- The radicands of the keys have their values. -/
theorem radicands_hasW (hC : C.Valid) : ∀ t ∈ radicands C, t.HasW C := by
  intro t ht
  obtain ⟨k, hmem, h⟩ := List.mem_filterMap.1 ht
  split at h
  · rename_i q a hka
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have := hC.keys_const k hmem
    rw [hka] at this
    exact logTerm_hasW (by simpa [Expr.hasX] using this.1) (fun s => (this.2 s).2)
      fun s => constF_hasValue hC a hf (this.2 s).2.1
  · cases h

/-- The factors of the radicands have their values. -/
theorem baseTerms_hasW (hC : C.Valid) (ps : List (RischExpLog.Poly C.Γ.m)) :
    ∀ t ∈ baseTerms C ps, t.HasW C := by
  intro t ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
  have h0 := polyNonzero_spec hC.mem_A (List.mem_filter.1 hb).2
  have hbc := polyExpr_const b hC.mem_A
  have hv : ∀ s, (polyExpr C.A b).val s = polyAt (pointOf C.A s) b := fun s =>
    val_polyExpr s C.A b
  refine logTerm_hasW hbc.1 (Expr.regular_log_const hbc.1 (fun s => by rw [hv]; exact h0 s) hbc.2)
    fun s => (hasValue_ofPoly (hC.alpha s) (embed (Γ := C.Γ) b)).congr ?_
  rw [hv, polyAt_embed, hC.point_castSucc]

/-- **The laws of a dependent radical** hold. -/
theorem radicalLaws_holds (hC : C.Valid) {c : Expr} (hc : c.hasX = false)
    (hcr : ∀ s, (Expr.log c).Regular s) {f : Frac C.Γ 0} (hf : C.constF c = some f) :
    ∀ l ∈ radicalLaws C c f, LawHolds l := by
  have hlaws : ∀ {ts : List (Term C.Γ)} {c : Expr} {w : Frac C.Γ 0}, (∀ t ∈ ts, t.HasW C) →
      (∀ s, HasValue (n := 0) (C.point s) (K.mk w) (c.val s)) → c.hasX = false →
      (∀ s, (Expr.log c).Regular s) → ∀ l ∈ (logCheckOver ts (.log c) w).toLaws, LawHolds l := by
    intro ts c w hts hw hc hcr l hl
    unfold Check.toLaws at hl
    split at hl
    · exact logCheckOver_laws hts hw hc hcr ‹_› l hl
    · cases hl
  have hcv := fun s => constF_hasValue hC c hf (hcr s).1
  have hr := radicands_hasW hC
  intro l hl
  unfold radicalLaws at hl
  dsimp only at hl
  split_ifs at hl
  · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
    have hmem := (List.mem_filter.1 (List.mem_filter.1 ht).1).1
    have key : t.HasW C ∧ ∀ s, (Expr.log t.w).Regular s := by
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact ⟨logTerm_hasW hc hcr hcv, hcr⟩
      · have h := hr t hmem
        exact ⟨h, Expr.regular_log_const h.1.w_hasX h.1.w_ne h.1.w_reg⟩
    exact hlaws (baseTerms_hasW hC _) key.1.2 key.1.1.w_hasX key.2 l hl
  · exact hlaws hr hcv hc hcr l hl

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

theorem checkLog_laws (hC : C.Valid) {c : Expr} (hc : c.hasX = false)
    (hcr : ∀ s, (Expr.log c).Regular s) {w : Frac C.Γ 0} (hw : C.constF c = some w)
    {ls : List (Expr × Expr)} (h : checkLog C (.log c) w = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  unfold checkLog at h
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
    split_ifs at h with hra
    cases h
    have hwq := ratOfC_spec hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [hwq, Rat.cast_zero])
    intro l hl
    rw [List.mem_singleton.1 hl]
    intro s
    have hcv : c.val s = q := (constF_hasValue hC c hw (hcr s).1).unique
      (by rw [hwq]; exact hasValue_ratCast (hC.alpha s) q)
    obtain ⟨h1, h2⟩ := canonLog_spec hr hq0 s
    exact ⟨by simp only [Expr.val, hcv, h1], h2⟩
  · exact logCheck_laws hC hw hc hcr h

/-- **The laws of a candidate** hold, when the field is valid and the candidate is a constant,
regular everywhere. -/
theorem checkAtom_laws (hC : C.Valid) {a : Expr} (ha : a.hasX = false) (har : ∀ s, a.Regular s)
    {ls : List (Expr × Expr)} (h : checkAtom C a = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  unfold checkAtom at h
  split at h
  · cases h
  · split at h
    · cases h
    rename_i f hf
    split_ifs at h
    split at h
    · rename_i hls
      cases h
      exact checkLog_laws hC (by simpa [Expr.hasX] using ha) (fun s => (har s).2) hf hls
    · split at h
      · cases h
      split at h <;> cases h
      exact radicalLaws_holds hC (by simpa [Expr.hasX] using ha) (fun s => (har s).2) hf
  · split at h
    · cases h
    rename_i z hz
    unfold Check.toPass at h
    split at h <;> cases h
    exact expCheck_laws hC hz (by simpa [Expr.hasX] using ha) har ‹_›
  · split at h
    · cases h
    rename_i w hw
    unfold Check.toPass at h
    split at h <;> cases h
    exact checkLog_laws hC (by simpa [Expr.hasX] using ha) har hw ‹_›
  · cases h

/-- **The field of a candidate**: the field with the candidate as an atom, after `π`, an
exponential or a logarithm that passed its check, or the field with it as a radical. -/
theorem checkAtom_field {a : Expr} {C' : ConstField} (h : checkAtom C a = .field C') :
    (C' = C.addAtom a ∧ (a = .pi ∨
      (∃ c z, a = .exp c ∧ C.constK c = some z ∧ expCheck C c z = .atom) ∨
      ∃ c w, a = .log c ∧ C.constF c = some w ∧ checkLog C a w = .atom)) ∨
    ∃ q c f, a = .exp (.mul (.rat q) (.log c)) ∧ C.constF c = some f ∧
      C.addRadical c q.den f = some C' := by
  unfold checkAtom at h
  split at h
  · cases h
    exact .inl ⟨rfl, .inl rfl⟩
  · split at h
    · cases h
    rename_i q c _ f hf
    split_ifs at h
    split at h
    · cases h
    · split at h
      · cases h
        exact .inr ⟨q, c, f, rfl, hf, ‹_›⟩
      · split at h <;> cases h
  · split at h
    · cases h
    rename_i c _ _ z hz
    unfold Check.toPass at h
    split at h <;> cases h
    exact .inl ⟨rfl, .inr (.inl ⟨c, z, rfl, hz, ‹_›⟩)⟩
  · split at h
    · cases h
    rename_i c _ w hw
    unfold Check.toPass at h
    split at h <;> cases h
    exact .inl ⟨rfl, .inr (.inr ⟨c, w, rfl, hw, ‹_›⟩)⟩
  · cases h

/-- A candidate that passes keeps the field valid. -/
theorem checkAtom_valid (hC : C.Valid) {a : Expr} (ha : a.hasX = false) (har : ∀ s, a.Regular s)
    {C' : ConstField} (h : checkAtom C a = .field C') : C'.Valid := by
  rcases checkAtom_field h with ⟨rfl, -⟩ | ⟨q, c, f, rfl, hf, h⟩
  · exact hC.addAtom ⟨ha, har⟩
  · exact (hC.addRadical q.den_ne_zero
      ⟨by simpa [Expr.hasX] using ha, fun s => (har s).2⟩ hf h).1

/-- What every passing candidate keeps holds for the field of a pass. -/
theorem passFrom_field {P : ConstField → Prop} : ∀ {cs : List Expr} {C D : ConstField},
    (∀ (C C' : ConstField), ∀ a ∈ cs, a ∉ C.A → checkAtom C a = .field C' → piCheck C' = true →
      P C → P C') → passFrom C cs = .field D → P C → P D
  | [], C, D, _, h, hP => by
    simp only [passFrom, Pass.field.injEq] at h
    exact h ▸ hP
  | a :: cs, C, D, hs, h, hP => by
    have hs' := fun C C' b hb => hs C C' b (List.mem_cons_of_mem a hb)
    unfold passFrom at h
    split_ifs at h with h0
    · exact passFrom_field hs' h hP
    simp only [Bool.or_eq_true, not_or, List.contains_iff_mem] at h0
    split at h
    · rename_i C' hc
      split_ifs at h with hπ
      exact passFrom_field hs' h (hs C C' a List.mem_cons_self h0.1 hc hπ hP)
    all_goals cases h

/-- The laws of the first candidate that fails its check hold. -/
theorem passFrom_laws : ∀ {cs : List Expr} {C : ConstField} {ls : List (Expr × Expr)}, C.Valid →
    (∀ a ∈ cs, a.hasX = false ∧ ∀ s, a.Regular s) → passFrom C cs = .laws ls →
      ∀ l ∈ ls, LawHolds l
  | [], _, _, _, _, h => by simp [passFrom] at h
  | a :: cs, C, ls, hC, hcs, h => by
    have hcs' := fun b hb => hcs b (List.mem_cons_of_mem a hb)
    have ha := hcs a List.mem_cons_self
    unfold passFrom at h
    split_ifs at h with h0
    · exact passFrom_laws hC hcs' h
    split at h
    · rename_i C' hc
      split_ifs at h
      · exact passFrom_laws (checkAtom_valid hC ha.1 ha.2 hc) hcs' h
      · cases h
        simpa using piLaw_holds
    · rename_i hc
      cases h
      exact checkAtom_laws hC ha.1 ha.2 hc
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

/-- **The laws of the common indices** hold, for an integrand regular somewhere. -/
theorem indexLaws_holds {e : Expr} {t : ℝ} (he : e.Regular t) : ∀ l ∈ indexLaws e, LawHolds l := by
  intro l hl
  unfold indexLaws at hl
  obtain ⟨⟨r, a, q⟩, hp, hl⟩ := List.mem_filterMap.1 hl
  obtain ⟨r', hr', hp⟩ := List.mem_filterMap.1 hp
  obtain ⟨p, hrp, hp⟩ := Option.map_eq_some_iff.1 hp
  cases hp
  obtain ⟨rfl, hx⟩ := Expr.radical_spec hrp
  dsimp only at hl
  split_ifs at hl with hd
  cases hl
  simp only [not_or, not_not] at hd
  generalize hLe : commonDen _ = L at hd ⊢
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast hLe ▸ (commonDen_pos _).ne'
  have hlog : ∀ s, (Expr.log a).Regular s := fun s =>
    (Expr.Regular.of_hasX _ (by simpa [Expr.hasX] using hx) (Expr.regular_of_mem_subs hr' he) :
      (Expr.exp (.mul (.rat q) (.log a))).Regular s).2
  intro s
  refine ⟨?_, Expr.regular_powE ⟨trivial, hlog s⟩ (Complex.exp_ne_zero _)⟩
  have hn := congrArg (Rat.cast (K := ℂ)) (Rat.intCast_num_of_den_eq_one hd.2)
  push_cast at hn
  simp only [Expr.val_powE, Expr.radicalKey, Expr.val, ← Complex.exp_int_mul]
  rw [hn]
  push_cast
  congr 1
  field_simp

/-- Hex's number is a root of its polynomial. -/
theorem eval_p (v : Hex.AlgebraicNumber) :
    (toPolynomial v.p).eval₂ (Int.castRingHom ℂ) v.toComplex = 0 := by
  have h := HexRootsTheory.RefinedIsolation.isRoot v.rep
  rw [← Polynomial.eval_map]
  exact h

/-- The same, with the coefficients as constants. -/
theorem eval_p_const (v : Hex.AlgebraicNumber) (φ : RischExpLog.Poly 0 →+* ℂ) :
    (toPolynomial (Hex.DensePoly.ofCoeffs (v.p.toArray.map
      (Poly.C : ℤ → RischExpLog.Poly 0)))).eval₂ φ v.toComplex = 0 := by
  have h : toPolynomial (Hex.DensePoly.ofCoeffs (v.p.toArray.map
      (Poly.C : ℤ → RischExpLog.Poly 0))) =
        (toPolynomial v.p).map (Int.castRingHom (RischExpLog.Poly 0)) := by
    ext i : 2
    rw [Bridge.coeff_toPolynomial_ofCoeffs_map _ (by simp [Poly.C]), Polynomial.coeff_map]
    exact HexMvPolyTheory.toMvPolynomial_injective (by simp [Poly.C])
  rw [h, Polynomial.eval₂_map, RingHom.ext_int (φ.comp _) (Int.castRingHom ℂ)]
  exact eval_p v

/-- **The outcomes of a pass**: the laws of the keys, or the checks of the candidates from a field
without atoms, valid for an integrand regular somewhere. -/
theorem pass_cases {e : Expr} {r : Pass} (h : pass e = r) :
    (∃ ls, r = .laws ls ∧ ∀ t, e.Regular t → ∀ l ∈ ls, LawHolds l) ∨ (∃ s, r = .refused s) ∨
    ∃ C : ConstField, passFrom C (e.candidates []) = r ∧ C.A = [] ∧
      C.IsConst ∧ ∀ t, e.Regular t → C.Valid := by
  have hkeys : ∀ {ks}, e.keys [] = ks → passKeys ks = r →
      (∃ ls, r = .laws ls ∧ ∀ t, e.Regular t → ∀ l ∈ ls, LawHolds l) ∨
        (∃ s, r = .refused s) := by
    intro ks hks h
    unfold passKeys at h
    split at h
    · rename_i ls hls
      exact Or.inl ⟨ls, h.symm, fun t ht => Expr.Keys.laws_holds (keys_ok ht) (hks ▸ hls)⟩
    · exact Or.inr ⟨_, h.symm⟩
  unfold pass at h
  dsimp only at h
  split_ifs at h
  · exact Or.inl ⟨_, h.symm, fun t ht => indexLaws_holds ht⟩
  split at h
  · exact Or.inr (Or.inr ⟨.rat, h, rfl,
      ⟨fun a ha => (valid_rat.const a ha).1, fun _ hk => absurd hk List.not_mem_nil⟩,
      fun _ _ => valid_rat⟩)
  · rename_i k ks hks
    split_ifs at h with h1 h2 h3
    · exact Or.inl ⟨_, h.symm, fun _ _ => Expr.Keys.ratLaws_holds⟩
    · exact Or.inr (Or.inl ⟨_, h.symm⟩)
    · exact (hkeys hks h).imp_right Or.inl
    · have hks' : ks = [] := not_not.1 h3
      subst hks'
      split at h
      · exact Or.inr (Or.inl ⟨_, h.symm⟩)
      rename_i v hv
      split_ifs at h with h4
      · have hmem : k ∈ e.keys [] := by simp [hks]
        have hkx : k.hasX = false := Expr.hasX_of_isAlg k
          (Expr.isAlg_of_isKey ((Expr.mem_keys e hmem).resolve_left (by simp)).1)
        refine Or.inr (Or.inr ⟨_, h, rfl, ⟨fun a ha => ?_, fun a ha => ?_⟩, fun t ht =>
          valid_ofAlgebraic h4.2 ⟨hkx, (keys_ok ht k hmem).2⟩ fun s => ?_⟩)
        · rw [List.mem_singleton.1 ha]
          exact hkx
        · rw [List.mem_singleton.1 ha]
          exact hkx
        · rw [← Expr.algebraic_val hv s]
          exact eval_p_const v _
      · exact (hkeys hks h).imp_right Or.inl

/-- **The laws of a pass** hold, for an integrand regular somewhere. -/
theorem pass_laws {e : Expr} {t : ℝ} (he : e.Regular t) {ls : List (Expr × Expr)}
    (h : pass e = .laws ls) : ∀ l ∈ ls, LawHolds l := by
  rcases pass_cases h with ⟨ls', h, hls⟩ | ⟨s, h⟩ | ⟨C, h, -, -, h0⟩
  · cases h
    exact hls t he
  · cases h
  · exact passFrom_laws (h0 t he) (candidates_ok he) h

/-- **The field of a pass** is valid, for an integrand regular somewhere. -/
theorem pass_valid {e : Expr} {t : ℝ} (he : e.Regular t) (h : pass e = .field C) : C.Valid := by
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨C₀, h, -, -, h0⟩
  · cases h
  · cases h
  · exact passFrom_field (P := ConstField.Valid) (fun C C' a ha _ hc _ hC =>
      checkAtom_valid hC (candidates_ok he a ha).1 (candidates_ok he a ha).2 hc) h (h0 t he)

theorem isConst_addAtom (hC : C.IsConst) {a : Expr} (ha : a.hasX = false) :
    (C.addAtom a).IsConst := by
  refine ⟨fun b hb => ?_, fun k hk => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact hC.1 b hb
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
    exact hC.2 l hl

theorem isConst_addRadical (hC : C.IsConst) {a : Expr} (ha : a.hasX = false)
    {n : ℕ} {f : Frac C.Γ 0} {C' : ConstField} (h : C.addRadical a n f = some C') :
    C'.IsConst := by
  have hkey : (Expr.radicalKey a n).hasX = false := by simpa [Expr.radicalKey, Expr.hasX] using ha
  unfold ConstField.addRadical at h
  dsimp only at h
  split_ifs at h
  · cases h
    refine ⟨hC.1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hkey
    · exact hC.2 k hk
  all_goals
    obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
    unfold ConstField.withRadical at h
    dsimp only at h
    split at h
    · cases h
    split_ifs at h
    cases h
    refine ⟨fun b hb => ?_, fun k hk => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hC.1 b (List.mem_append_left _ hb)
      · rw [List.mem_singleton.1 hb]
        exact Expr.hasX_addE (Expr.hasX_mulE (hasX_polyExpr _ fun b hb =>
          hC.1 b (List.mem_append_left _ hb)) hkey)
          (Expr.hasX_scaleE (hC.1 _ (List.mem_append_right _ List.mem_cons_self)))
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact hkey
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
        exact hC.2 l hl

/-- The constants of a pass are constants, for any integrand. -/
theorem pass_isConst {e : Expr} (h : pass e = .field C) : C.IsConst := by
  have hc : ∀ b ∈ e.candidates [], b.hasX = false := fun b hb =>
    ((Expr.mem_candidates e hb).resolve_left (by simp)).1
  rcases pass_cases h with ⟨ls', h, -⟩ | ⟨s, h⟩ | ⟨C₀, h, -, h0, -⟩
  · cases h
  · cases h
  · refine passFrom_field (P := IsConst) (fun C C' a ha _ hs _ hC => ?_) h h0
    rcases checkAtom_field hs with ⟨rfl, -⟩ | ⟨q, c, f, rfl, -, hs⟩
    · exact isConst_addAtom hC (hc _ ha)
    · exact isConst_addRadical hC (by simpa [Expr.hasX] using hc _ ha) hs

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

variable {Γ : Consts}

/-- When `solveRows` finds no solution of rational rows with first coordinate `1`, every
rational vector with first coordinate `1` fails some row. -/
theorem solveRows_rat_none {rows : List (List ℚ)} {n : ℕ}
    (h : solveRows rows (n + 1) [1] = none) (a : List ℚ) (ha : a.length = n) :
    ∃ r ∈ rows, rowValue r (1 :: a) ≠ 0 := by
  obtain ⟨r, hr, hne⟩ := solveRows_none ℚ h (by simp) (1 :: a) (by simp [ha])
    fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp
  refine ⟨r, hr, fun h0 => hne ?_⟩
  rw [show r.map (algebraMap ℚ ℚ) = r by simp]
  exact h0

/-- A product of integer powers of nonzero elements is nonzero. -/
theorem prod_zpow_ne_zero : ∀ (xs : List (K Γ 0)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
    (List.zipWith (fun x k => x ^ k) xs ks).prod ≠ 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, k :: ks, h => by
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact mul_ne_zero (zpow_ne_zero k (h x List.mem_cons_self))
      (prod_zpow_ne_zero xs ks fun y hy => h y (List.mem_cons_of_mem x hy))

theorem zipWith_neg_sum (qs : List ℚ) (zs : List (K Γ 0)) :
    (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c) (qs.map fun q => -q) zs).sum =
      -(List.zipWith (fun (q : ℚ) (v : K Γ 0) => (q : K Γ 0) * v) qs zs).sum := by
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
theorem ratRelation_none {z : K Γ 0} {zs : List (K Γ 0)} (h : ratRelation z zs = none)
    (qs : List ℚ) (hq : qs.length = zs.length) :
    z ≠ (List.zipWith (fun (q : ℚ) (v : K Γ 0) => (q : K Γ 0) * v) qs zs).sum := by
  intro hz
  unfold ratRelation at h
  obtain ⟨r, hr, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h)
    (qs.map fun q => -q) (by simp [hq])
  have hall := (ratRows_iff_field (RingHom.id (K Γ 0)) (z :: zs)
    (1 :: qs.map fun q => -q) (by simp [hq])).2 (by
      simp only [List.zipWith_cons_cons, List.sum_cons, Rat.cast_one, one_mul, RingHom.id_apply]
      rw [zipWith_neg_sum, ← hz, add_neg_cancel])
  exact hne (hall r hr)

/-- The logarithmic derivative of `x^k`. -/
theorem logDer_zpow (D : Derivation ℤ (K Γ 0) (K Γ 0)) {x : K Γ 0} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rw [Derivation.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ hx]
  field_simp

/-- The logarithmic derivative of `Πᵢ xᵢ^{kᵢ}`. -/
theorem logDer_prod (D : Derivation ℤ (K Γ 0) (K Γ 0)) :
    ∀ (xs : List (K Γ 0)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
      D (List.zipWith (fun x k => x ^ k) xs ks).prod /
          (List.zipWith (fun x k => x ^ k) xs ks).prod =
        (List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) xs ks).sum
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
theorem der_ratCast (D : Derivation ℤ (K Γ 0) (K Γ 0)) (q : ℚ) : D (q : K Γ 0) = 0 := by
  have hq : ((q.den : ℤ) : K Γ 0) * (q : K Γ 0) = (q.num : K Γ 0) := by
    rw [Int.cast_natCast]
    exact_mod_cast Rat.den_mul_eq_num q
  have h := congrArg D hq
  rw [Derivation.leibniz, Derivation.map_intCast, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast q.den_ne_zero)

/-- `Σᵢ (−kᵢ / M) uᵢ = −(Σᵢ kᵢ uᵢ) / M`, for the logarithmic derivatives `uᵢ = D wᵢ / wᵢ`. -/
theorem zipWith_logCoeffs_sum (D : K Γ 0 → K Γ 0) {M : ℕ} (hM : (M : K Γ 0) ≠ 0) :
    ∀ (ks : List ℤ) (ws : List (K Γ 0)),
      (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c)
          (ks.map fun k : ℤ => -((k : ℚ) / M)) (ws.map fun v => D v / v)).sum =
        -(List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) ws ks).sum / M
  | [], _ => by simp
  | _ :: _, [] => by simp
  | k :: ks, v :: ws => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [zipWith_logCoeffs_sum D hM ks ws]
    push_cast
    field_simp
    ring

/-- **No multiplicative relation.** When `logRelation` finds none, no power `w^M` is a rational
times a product of integer powers of the `wᵢ` in the field. -/
theorem logRelation_none {w : Frac Γ 0} {ws : List (Frac Γ 0)} (h : logRelation w ws = none)
    (hw : K.mk w ≠ 0) (hws : ∀ v ∈ ws, K.mk v ≠ 0) {M : ℕ} (hM : M ≠ 0) (r : ℚ) (ks : List ℤ)
    (hks : ks.length = ws.length) :
    K.mk w ^ M ≠ (r : K Γ 0) * (List.zipWith (fun x k => x ^ k) (ws.map K.mk) ks).prod := by
  intro he
  unfold logRelation at h
  obtain ⟨row, hrow, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h)
    (ks.map fun k : ℤ => -((k : ℚ) / M)) (by simp [hks])
  obtain ⟨t, -, hrow⟩ := List.mem_flatMap.1 hrow
  have hM' : (M : K Γ 0) ≠ 0 := by exact_mod_cast hM
  set D := gammaDer t
  have hD : ws.map (gammaLogDer t) = (ws.map K.mk).map fun v => D v / v := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => gammaLogDer_eq t (hws v hv)
  have hr0 : (r : K Γ 0) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact pow_ne_zero M hw he
  have hws' : ∀ v ∈ ws.map K.mk, v ≠ 0 := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hws u hu
  -- the logarithmic derivatives of the two sides
  have hlog : (M : K Γ 0) * (D (K.mk w) / K.mk w) =
      (List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) (ws.map K.mk) ks).sum := by
    have h1 := logDer_zpow D hw (M : ℤ)
    rw [zpow_natCast, he, Derivation.leibniz, der_ratCast, smul_zero, add_zero, smul_eq_mul,
      mul_div_mul_left _ _ hr0, logDer_prod D (ws.map K.mk) ks hws'] at h1
    rw [h1, Int.cast_natCast]
  have hall := (ratRows_iff_field (RingHom.id (K Γ 0))
    ((w :: ws).map (gammaLogDer t)) (1 :: ks.map fun k : ℤ => -((k : ℚ) / M)) (by simp [hks])).2 (by
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Rat.cast_one,
        one_mul, RingHom.id_apply, hD, gammaLogDer_eq t hw]
      rw [zipWith_logCoeffs_sum (fun v => D v) hM' ks (ws.map K.mk), ← hlog]
      field_simp
      ring)
  exact hne (hall row hrow)

/-- **A passing exponential.** Its `z` is outside the `ℚ`-span of the `z` of the earlier atoms
in the field. -/
theorem expCheck_atom {c : Expr} {z : K C.Γ 0} (h : expCheck C c z = .atom) :
    ∃ ts, terms C C.A = some ts ∧ ∀ qs : List ℚ, qs.length = ts.length →
      z ≠ (List.zipWith (fun (q : ℚ) (v : K C.Γ 0) => (q : K C.Γ 0) * v) qs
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

/-- **A passing logarithm.** No power of its argument is a rational times a product of integer
powers of the `e^z` of the earlier atoms that are not rational, in the field. -/
theorem logCheck_atom (hC : C.Valid) {a : Expr} {w : Frac C.Γ 0} (hw : K.mk w ≠ 0)
    (h : logCheck C a w = .atom) :
    ∃ ts, terms C C.A = some ts ∧ ∀ {M : ℕ}, M ≠ 0 → ∀ (r : ℚ) (ks : List ℤ),
      ks.length = (ts.filter fun t => (ratOfC t.wK).isNone).length →
      K.mk w ^ M ≠ (r : K C.Γ 0) * (List.zipWith (fun x k => x ^ k)
        ((ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)) ks).prod := by
  unfold logCheck at h
  split at h
  · cases h
  rename_i ts hts
  unfold logCheckOver at h
  dsimp only at h
  split at h
  · rename_i hrel
    refine ⟨ts, hts, fun hM r ks hks => ?_⟩
    have := logRelation_none hrel hw (fun v hv => ?_) hM r ks (by simpa using hks)
    · rwa [List.map_map] at this
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hg, hval⟩ := terms_good hC hts (List.mem_filter.1 ht).1
    intro h0
    have h1 := (hval 0).2
    rw [Term.wK, h0] at h1
    exact hg.w_ne 0 (h1.unique (hasValue_zero h1.alphaAt))
  · split at h
    · cases h
    · split_ifs at h
      split at h <;> cases h

end Complete

end SympyProofs.Calculus.RischExpLogDecide
