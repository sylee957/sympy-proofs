module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Keys
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Algebraic
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Rational

/-! The laws of the algebraic keys hold at the values: the radicals of rationals over their bases
(`ratLaws_holds`), and all the keys in one (`laws_holds`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

namespace Expr

namespace Keys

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
  refine ⟨?_, regular_prodPow fun p hp _ => ?_⟩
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

end SympyProofs.Calculus.RischExpLogDecide
