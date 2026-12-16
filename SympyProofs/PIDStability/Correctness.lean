import SympyProofs.PIDStability.ClosedLoop
import SympyProofs.PIDStability.Meaning
import SympyProofs.PIDStability.Multiplier

/-!
# Correctness of the PID stability regions

`regions_correct` says that the inequalities returned by the program hold exactly for the real gains
`(ki, kd)` for which the closed loop is stable, with the degree it has for generic gains. When the
plant has at least two more poles than zeros the degree never drops, and
`regions_correct_of_degree_lt` needs no such side condition.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial RouthHurwitz

/-! ### Sign vectors -/

theorem eq_one_or_neg_one {n : ℕ} {v : List ℤ} (hv : v ∈ signVectors n) :
    ∀ e ∈ v, e = 1 ∨ e = -1 := by
  induction n generalizing v with
  | zero => simp_all [signVectors]
  | succ n ih =>
    simp only [signVectors, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨w, hw, rfl | rfl⟩ := hv <;> simpa using ih hw

theorem Inequality.scale_one (i : Inequality) : i.scale 1 = i := by
  cases i <;> simp [Inequality.scale, DensePoly.scale_one]

/-- The result of `admissible`, with every inequality multiplied by its sign. -/
theorem admissible_eq (gaps : List ℤ) (positive : List Inequality) (even : Bool) (target : ℤ) :
    admissible gaps positive even target =
      ((signVectors positive.length).filter fun v =>
        index gaps (if even then v else v ++ [0]) == target).map fun v =>
          List.zipWith Inequality.scale v positive := by
  refine List.map_congr_left fun v hv => ?_
  have hsign := eq_one_or_neg_one (List.mem_filter.mp hv).1
  rw [List.zipWith_map_right]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  rw [List.getElem_zipWith, List.getElem_zipWith]
  rw [List.length_zipWith] at hk
  rcases hsign _ (List.getElem_mem (hk.trans_le (min_le_left _ _))) with h | h <;>
    simp [h, Inequality.scale_one]

private theorem pos_mul_iff {e : ℤ} (he : e = 1 ∨ e = -1) (x : ℝ) :
    0 < e * x ↔ x ≠ 0 ∧ e = sgn x := by
  rcases lt_trichotomy x 0 with h | h | h <;> rcases he with rfl | rfl
  · simp [sgn_neg h, h.le]
  · simp [sgn_neg h, h, h.ne]
  · simp [h]
  · simp [h]
  · simp [sgn_pos h, h, h.ne']
  · simp [sgn_pos h, h.le]

/-- A sign vector that agrees with the signed inequalities is the vector of the signs of their
right-hand sides `w`. -/
theorem signVectors_agree {α : Type*} {ki kd : ℝ} {ineq : α → Inequality} {w : α → ℝ}
    {ps : List α} (h : ∀ p ∈ ps, ∀ e : ℤ, ((ineq p).scale e).Holds ki kd ↔ 0 < e * w p)
    (v : List ℤ) :
    (v ∈ signVectors ps.length ∧
        ∀ i ∈ List.zipWith Inequality.scale v (ps.map ineq), i.Holds ki kd) ↔
      (∀ p ∈ ps, w p ≠ 0) ∧ v = ps.map fun p => sgn (w p) := by
  induction ps generalizing v with
  | nil => simp [signVectors]
  | cons p ps ih =>
    cases v with
    | nil => simp [signVectors]
    | cons e v =>
      have hm : (e :: v ∈ signVectors (p :: ps).length) ↔
          (e = 1 ∨ e = -1) ∧ v ∈ signVectors ps.length := by
        simp only [List.length_cons, signVectors, List.mem_flatMap, List.mem_cons,
          List.cons.injEq, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨Or.inl rfl, hw⟩
          · exact ⟨Or.inr rfl, hw⟩
        · rintro ⟨rfl | rfl, hv⟩
          · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
      rw [List.forall_mem_cons] at h
      rw [hm]
      simp only [List.map_cons, List.zipWith_cons_cons, List.forall_mem_cons, List.cons.injEq, h.1]
      have h := ih h.2 v
      constructor
      · rintro ⟨⟨he, hv⟩, hp, hrest⟩
        have h1 := (pos_mul_iff he _).mp hp
        have h2 := h.mp ⟨hv, hrest⟩
        exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
      · rintro ⟨⟨hp, hrest⟩, he, hv⟩
        have h2 := h.mpr ⟨hrest, hv⟩
        have he' : e = 1 ∨ e = -1 := by
          rcases lt_or_gt_of_ne hp with h' | h'
          · exact Or.inr (he.trans (sgn_neg h'))
          · exact Or.inl (he.trans (sgn_pos h'))
        exact ⟨⟨he', h2.1⟩, (pos_mul_iff he' _).mpr ⟨hp, he⟩, h2.2⟩

theorem admissible_iff {α : Type*} {ki kd : ℝ} {ineq : α → Inequality} {w : α → ℝ}
    {ps : List α} (h : ∀ p ∈ ps, ∀ e : ℤ, ((ineq p).scale e).Holds ki kd ↔ 0 < e * w p)
    (gaps : List ℤ) (even : Bool) (target : ℤ) :
    Holds ki kd (admissible gaps (ps.map ineq) even target) ↔
      (∀ p ∈ ps, w p ≠ 0) ∧
        index gaps (if even then ps.map (fun p => sgn (w p))
          else ps.map (fun p => sgn (w p)) ++ [0]) = target := by
  simp only [Holds, admissible_eq, List.mem_map, List.mem_filter, beq_iff_eq,
    List.length_map]
  constructor
  · rintro ⟨_, ⟨v, ⟨hv, hi⟩, rfl⟩, hq⟩
    obtain ⟨hp, rfl⟩ := (signVectors_agree h v).mp ⟨hv, hq⟩
    exact ⟨hp, hi⟩
  · rintro ⟨hp, hi⟩
    obtain ⟨hv, hq⟩ := (signVectors_agree h _).mpr ⟨hp, rfl⟩
    exact ⟨_, ⟨_, ⟨hv, hi⟩, rfl⟩, hq⟩

theorem mem_points {pos : List DyadicInterval} {even : Bool} {I : DyadicInterval}
    (h : .root I ∈ points pos even) : I ∈ pos := by
  cases even <;> simpa [points] using h

/-- The inequalities as conditions on the signs of the real part at zero, at the roots, and at
infinity. -/
theorem holds_iff {constant gain core : ZPoly} {order : ℕ} {pos : List DyadicInterval}
    (hpos : ∀ I ∈ pos, RealRoot.Named ⟨core, I⟩) {gaps : List ℤ} {even : Bool} {target : ℤ}
    {ki kd : ℝ} {L : ℝ[X]} (hL : L = realPart constant gain ki kd) :
    Holds ki kd (admissible gaps ((points pos even).map (positiveAt constant gain core order)) even
        target) ↔ L.eval 0 ≠ 0 ∧
      (∀ u ∈ pos.map (rootIn core), L.eval u ≠ 0) ∧ (even = true → L.coeff order ≠ 0) ∧
      index gaps (sgn (L.eval 0) :: ((pos.map (rootIn core)).map fun u => sgn (L.eval u)) ++
        [if even = true then sgn (L.coeff order) else 0]) = target := by
  rw [admissible_iff (w := pointValue L core order) fun p hp e => by
    rw [hL]
    exact positiveAt_holds _ _ _ _ _ _ (fun I h => hpos I (mem_points (h ▸ hp))) e]
  cases even <;>
    simp [points, pointValue, or_imp, forall_and, and_assoc, Function.comp_def]

/-! ### The main theorem -/

section
variable {N D c : ZPoly} {kp : ℚ}

/-- The conditions on the imaginary part `r` under which no gains give a stable loop. -/
private theorem not_stable_of_empty (hc0 : toPolyℝ c ≠ 0)
    (hcax : ∀ z ∈ (toComplex (toPolyℝ c)).roots, z.re ≠ 0) (hM0 : toPolyℝ (axisIm (N * c)) = 0)
    (hdeg : c.natDegree ≤ N.natDegree) {r : ZPoly}
    (hr : r = imagPart (DensePoly.shift 1 (D * c)) (N * c) kp)
    (hempty : r.isZero ∨ ((order N D + c.natDegree) % 2 = 1 ∧
      r.coeff ((order N D + c.natDegree) / 2) = 0)) (ki kd : ℝ) :
    ¬((closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree = order N D ∧
      HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd)) := by
  have hb : (0 : ℝ) < kp.den := by exact_mod_cast kp.den_pos
  have hn2 : 2 ≤ order N D := by rw [order]; omega
  rcases hempty with hrz | hodd
  · have haxis := closedLoop_onAxis (D := D) (kp := kp) c hM0 ki kd
    rw [← hr, (isZero_iff _).mp hrz] at haxis
    refine not_stable_of_zero hb hc0 hcax haxis ?_
    rw [natDegree_cast, order]
    omega
  · rintro ⟨hd, hs⟩
    obtain ⟨k, hk⟩ : ∃ k, order N D + c.natDegree = 2 * (k + 1) + 1 :=
      ⟨(order N D + c.natDegree) / 2 - 1, by omega⟩
    have hco := closedLoop_coeff_odd (D := D) (kp := kp) c hM0 ki kd k
    have hz : (toPolyℝ r).coeff (k + 1) = 0 := by
      rw [coeff_toPolyℝ]
      have := hodd.2
      rw [show (order N D + c.natDegree) / 2 = k + 1 by omega] at this
      exact_mod_cast this
    have hne : (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd * toPolyℝ c).coeff
        (order N D + c.natDegree) ≠ 0 := by
      rw [← hd, ← natDegree_cast c, ← natDegree_mul (HurwitzStable.ne_zero hs) hc0]
      exact leadingCoeff_ne_zero.mpr (mul_ne_zero (HurwitzStable.ne_zero hs) hc0)
    rw [← hk, ← hr, hz] at hco
    have ha : ((alternate (k + 1) : ℤ) : ℝ) ≠ 0 := by unfold alternate; split_ifs <;> norm_num
    exact mul_ne_zero ha (mul_ne_zero hb.ne' hne) hco.symm

private theorem holds_iff_stable (hc0 : toPolyℝ c ≠ 0)
    (hcax : ∀ z ∈ (toComplex (toPolyℝ c)).roots, z.re ≠ 0) (hM0 : toPolyℝ (axisIm (N * c)) = 0)
    {T r carrier : ZPoly} (hT : T = DensePoly.shift 1 (D * c)) (hr : r = imagPart T (N * c) kp)
    (hcarrier : carrier = withZero (ZPoly.squareFreeCore r))
    {pos : List DyadicInterval} (hpos : pos = (isolate carrier).filter fun I => 0 ≤ I.lower)
    {n : ℕ} (hn : n = order N D + c.natDegree) (hrz : ¬r.isZero)
    (hodd : ¬(n % 2 = 1 ∧ r.coeff (n / 2) = 0)) (ki kd : ℝ) :
    Holds ki kd (admissible (gapSigns r 0 pos) ((points pos (n % 2 == 0)).map
        (positiveAt (axisRe T) (axisRe (N * c)) (ZPoly.squareFreeCore r) (n / 2)))
        (n % 2 == 0) (n - 2 * rightRoots c)) ↔
      (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree = order N D ∧
        HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  have hb : (0 : ℝ) < kp.den := by exact_mod_cast kp.den_pos
  have hn2 : 2 ≤ order N D := by rw [order]; omega
  have haxis := closedLoop_onAxis (D := D) (kp := kp) c hM0 ki kd
  set δ := closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd with hδ
  have hr0 : toPolyℝ r ≠ 0 := fun h => hrz ((isZero_iff r).mpr h)
  have hspec := positive_roots hr0
  simp only [← hcarrier, ← hpos] at hspec
  obtain ⟨H, hsort, hroot, hall, hg⟩ := hspec
  set L := realPart (axisRe T) (axisRe (N * c)) ki kd with hL
  have hLe : L = toPolyℝ (axisRe T) + (C ki - C kd * X) * toPolyℝ (axisRe (N * c)) := rfl
  rw [← hT, ← hr, ← hLe] at haxis
  have hcn : (toPolyℝ c).natDegree = c.natDegree := natDegree_cast c
  have key := stable_iff_signs (n := order N D) hb hc0 hcax haxis
    (natDegree_closedLoop_le ki kd) (fun he => by
      rw [hcn] at he ⊢
      obtain ⟨k, hk⟩ : ∃ k, order N D + c.natDegree = 2 * (k + 1) :=
        ⟨(order N D + c.natDegree) / 2 - 1, by omega⟩
      rw [hk, show 2 * (k + 1) / 2 = k + 1 by omega, hLe, hT]
      exact closedLoop_coeff_even c hM0 ki kd k)
    (fun ho => by
      rw [hcn] at ho
      obtain ⟨k, hk⟩ : ∃ k, order N D + c.natDegree = 2 * (k + 1) + 1 :=
        ⟨(order N D + c.natDegree) / 2 - 1, by omega⟩
      have hco := closedLoop_coeff_odd (D := D) (kp := kp) c hM0 ki kd k
      have hz : (toPolyℝ r).coeff (k + 1) ≠ 0 := by
        rw [coeff_toPolyℝ]
        intro hz
        refine hodd ⟨by omega, ?_⟩
        rw [show n / 2 = k + 1 by omega]
        exact_mod_cast hz
      rw [hr, hT, hco, ← hk] at hz
      have hne := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
      have hδ0 : δ ≠ 0 := by
        intro h'
        rw [← hδ, h', zero_mul, coeff_zero] at hne
        exact hne rfl
      have hle := le_natDegree_of_ne_zero hne
      rw [← hδ, natDegree_mul hδ0 hc0, hcn] at hle
      exact le_antisymm (natDegree_closedLoop_le ki kd) (by omega))
    hsort hroot hall hg
  rw [key, hcn, ← rightRoots_eq c fun h => hc0 (toPolyℝ_eq_zero_iff.mpr h)]
  have hcore (I : DyadicInterval) (hI : I ∈ pos) :=
    named_core (c := ZPoly.squareFreeCore r) (by rwa [← hcarrier]) (I := I)
      (by rwa [← hcarrier, ← hpos])
  have hmap : pos.map (rootIn (ZPoly.squareFreeCore r)) = pos.map (rootIn carrier) :=
    List.map_congr_left fun I hI => by rw [(hcore I hI).2, hcarrier]
  rw [holds_iff (fun I hI => (hcore I hI).1) hL, hmap, hn]
  simp only [beq_iff_eq]
  push_cast
  rfl

end

/-- The inequalities hold exactly for the gains that stabilize the loop, with the degree it has for
generic gains. The gains are arbitrary real numbers. -/
theorem regions_correct (N D : ZPoly) (kp : ℚ) (ki kd : ℝ) :
    Holds ki kd (regions N D kp) ↔
      (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree = order N D ∧
        HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  by_cases h0 : N.coeff 0 = 0
  · simp only [regions, h0, true_or, ite_true]
    exact iff_of_false (by simp [Holds]) fun hs => not_stable_of_eval_zero h0 hs.2
  obtain ⟨hc0, hcax, hM0, hdeg⟩ := multiplier_spec h0
  simp only [regions, h0, false_or]
  split_ifs with hempty
  · exact iff_of_false (by simp [Holds])
      (not_stable_of_empty hc0 hcax hM0 hdeg rfl hempty ki kd)
  · obtain ⟨hrz, hodd⟩ := not_or.mp hempty
    exact holds_iff_stable hc0 hcax hM0 rfl rfl rfl rfl rfl hrz hodd ki kd

/-- Every root that occurs in the result is the only root of its polynomial in its interval. -/
theorem regions_named {N D : ZPoly} {kp : ℚ} {region : List Inequality}
    (hregion : region ∈ regions N D kp) {i : Inequality} (hi : i ∈ region) : i.Named := by
  simp only [regions] at hregion
  split_ifs at hregion with hempty
  · simp at hregion
  obtain ⟨-, hrz, -⟩ := not_or.mp hempty |>.imp_right not_or.mp
  have hr0 := fun h => hrz ((isZero_iff _).mpr h)
  have H := (positive_roots hr0).1
  simp only [admissible_eq, List.mem_map] at hregion
  obtain ⟨v, -, rfl⟩ := hregion
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  simp only [List.getElem_zipWith, List.getElem_map]
  refine Inequality.Named.scale (positiveAt_named _ _ _ _ fun I h => ?_) _
  exact (named_core H (mem_points (h ▸ List.getElem_mem _))).1

/-- With at least two more poles than zeros, the inequalities hold exactly for the
stabilizing gains. -/
theorem regions_correct_of_degree_lt {N D : ZPoly} (hdeg : N.natDegree + 1 < D.natDegree) (kp : ℚ)
    (ki kd : ℝ) : Holds ki kd (regions N D kp) ↔
      HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  rw [regions_correct, and_iff_right_iff_imp]
  intro _
  have hD : toPolyℝ D ≠ 0 := by
    intro h0
    rw [← natDegree_cast D, h0, natDegree_zero] at hdeg
    omega
  have hq : (C ki + C (kp : ℝ) * X + C kd * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have h1 : (X * toPolyℝ D).natDegree = D.natDegree + 1 := by
    rw [natDegree_X_mul hD, natDegree_cast]
  have h2 : ((C ki + C (kp : ℝ) * X + C kd * X ^ 2) * toPolyℝ N).natDegree < D.natDegree + 1 := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_cast]
    omega
  rw [closedLoop, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1, order]
  omega

end PIDStability
