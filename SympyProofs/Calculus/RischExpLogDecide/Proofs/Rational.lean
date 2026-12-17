module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Rational
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Expr

/-! The logarithms of rational numbers over pairwise coprime bases: the canonical form of `log q`
has its value (`canonLog_spec`), and an atom split at a factor has the value of its parts
(`splitLaw_holds`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

theorem commonDen_pos (qs : List ℚ) : 0 < commonDen qs :=
  List.foldlRecOn qs _ Nat.one_pos fun _ hl q _ => Nat.lcm_pos hl q.den_pos

/-- The common denominator is a multiple of each. -/
theorem den_dvd_commonDen {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) : q.den ∣ commonDen qs := by
  unfold commonDen
  generalize 1 = l
  induction qs generalizing l with
  | nil => cases hq
  | cons r qs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (Nat.dvd_lcm_right _ _).trans
        (List.foldlRecOn qs _ dvd_rfl fun _ h _ _ => h.trans (Nat.dvd_lcm_left _ _))
    · exact ih hq _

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

end SympyProofs.Calculus.RischExpLogDecide
