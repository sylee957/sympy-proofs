module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Constants
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Keys
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Radical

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
  input is (`constants_spec`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory ConstField

namespace Expr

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

/-- A key of `e` is a key by its form, regular where `e` is. -/
theorem mem_keys {e a : Expr} (h : a ∈ e.keys) :
    a.isKey = true ∧ ∀ t, e.Regular t → a.Regular t := by
  obtain ⟨h, hk⟩ := List.mem_filter.1 (List.mem_eraseDups.1 h)
  exact ⟨hk, fun _ => regular_of_mem_subs (mem_subs_of_mem_nodes h)⟩

/-- A candidate of `e` is a constant, regular where `e` is. -/
theorem mem_candidates {e a : Expr} (h : a ∈ e.candidates) :
    a.hasX = false ∧ ∀ t, e.Regular t → a.Regular t := by
  obtain ⟨n, hn, h⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 h)
  have hr : ∀ t, e.Regular t → n.Regular t := fun _ =>
    regular_of_mem_subs (mem_subs_of_mem_nodes hn)
  unfold candidate at h
  split at h
  · cases h
    exact ⟨rfl, hr⟩
  · split_ifs at h with hx
    cases h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
    exact ⟨by simpa [radicalKey, hasX] using hx.1, fun t ht => ⟨trivial, (hr t ht).2⟩⟩
  · split_ifs at h with hx
    cases h
    exact ⟨by simpa [hasX] using hx, hr⟩
  · split_ifs at h with hx
    cases h
    exact ⟨by simpa [hasX] using hx, hr⟩
  · cases h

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
  atom_exp : t.atom.isExp = true → t.atom = .exp t.z

theorem good_of_zw {Γ : Consts} {t : Term Γ} (h : zw t.atom = some (t.z, t.w))
    (hx : t.atom.hasX = false) (hr : ∀ s, t.atom.Regular s) : t.Good := by
  rcases zw_spec h with ⟨ha, hw⟩ | ⟨ha, hz⟩
  · rw [ha] at hx hr
    refine ⟨hx, by rw [hw]; exact hx, hr, by rw [hw]; exact hr, fun s => by rw [hw]; rfl,
      fun s => by rw [hw]; exact Complex.exp_ne_zero _, fun _ => ha⟩
  · rw [ha] at hx hr
    refine ⟨by rw [hz]; exact hx, hx, by rw [hz]; exact hr, fun s => (hr s).1, fun s => ?_,
      fun s => (hr s).2.ne_zero, fun he => by rw [ha] at he; simp [Expr.isExp] at he⟩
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
    (h3 : ¬ ps.any (fun p => (p.2 * commonDen (ps.map (·.2))).den != 1)) :
    ∀ l ∈ expLaws c ps, LawHolds l := by
  have hL := (commonDen_pos (ps.map (·.2))).ne'
  have hint : ∀ p ∈ ps, (p.2 * commonDen (ps.map (·.2))).den = 1 := by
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
    refine ⟨?_, Expr.regular_prodPow fun f hf _ => ?_⟩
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
    have hexp : p.1.atom.isExp = true := (Bool.and_eq_true _ _ ▸ hd).1
    intro s
    refine ⟨?_, ⟨Expr.regular_scaleE (hg.z_reg s), fun _ => Complex.exp_ne_zero _⟩⟩
    simp only
    rw [hg.atom_exp hexp]
    simp only [Expr.val, Expr.val_scaleE, zpow_natCast, ← Complex.exp_nat_mul]
    congr 1
    have hL' : (commonDen (ps.map (·.2)) : ℂ) ≠ 0 := by exact_mod_cast hL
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
  set M₀ := commonDen (((ts0.filter fun t => (ratOfC t.wK).isNone).zip qs).map (·.2)) with hMdef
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
    ∀ a ∈ e.candidates, a.hasX = false ∧ ∀ s, a.Regular s :=
  fun a ha => ⟨(Expr.mem_candidates ha).1, fun _ =>
    Expr.Regular.of_hasX a (Expr.mem_candidates ha).1 ((Expr.mem_candidates ha).2 t he)⟩

/-- The keys of an integrand are constants, regular everywhere. -/
theorem keys_ok {e : Expr} {t : ℝ} (he : e.Regular t) :
    ∀ k ∈ e.keys, k.isKey = true ∧ ∀ s, k.Regular s := by
  intro k hk
  obtain ⟨h1, h2⟩ := Expr.mem_keys hk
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
    (Expr.Regular.of_hasX _ (by simpa [Expr.hasX] using hx)
      (Expr.regular_of_mem_subs (Expr.mem_subs_of_mem_nodes hr') he) :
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
    ∃ C : ConstField, passFrom C e.candidates = r ∧ C.A = [] ∧
      C.IsConst ∧ ∀ t, e.Regular t → C.Valid := by
  have hkeys : ∀ {ks}, e.keys = ks → passKeys ks = r →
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
      · have hmem : k ∈ e.keys := by simp [hks]
        have hkx : k.hasX = false := Expr.hasX_of_isAlg k
          (Expr.isAlg_of_isKey (Expr.mem_keys hmem).1)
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
  have hc : ∀ b ∈ e.candidates, b.hasX = false := fun b hb => (Expr.mem_candidates hb).1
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

end SympyProofs.Calculus.RischExpLogDecide
