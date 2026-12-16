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

/-- A vector of `n` signs. -/
def IsSigns (n : ℕ) (v : List ℤ) : Prop := v.length = n ∧ ∀ e ∈ v, e = 1 ∨ e = -1

/-- The sum of the signs with the weights. -/
private def dot (ws v : List ℤ) : ℤ := (List.zipWith (· * ·) ws v).sum

private theorem foldl_natAbs (ws : List ℤ) (k : ℕ) :
    ws.foldl (fun s w => s + w.natAbs) k = k + (ws.map Int.natAbs).sum := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih => simp [ih, add_assoc]

private theorem natAbs_dot_le (ws : List ℤ) {v : List ℤ} (hv : ∀ e ∈ v, e = 1 ∨ e = -1) :
    (dot ws v).natAbs ≤ (ws.map Int.natAbs).sum := by
  induction ws generalizing v with
  | nil => simp [dot]
  | cons w ws ih =>
    cases v with
    | nil => simp [dot]
    | cons e v =>
      rw [List.forall_mem_cons] at hv
      have h := ih hv.2
      simp only [dot, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at h ⊢
      rcases hv.1 with rfl | rfl <;> omega

/-- The pruned search finds all solutions. -/
private theorem mem_signSolutions (ws : List ℤ) (target : ℤ) (v : List ℤ) :
    v ∈ signSolutions ws target ↔ IsSigns ws.length v ∧ dot ws v = target := by
  induction ws generalizing target v with
  | nil =>
    cases v <;> simp [signSolutions, IsSigns, dot, eq_comm]
  | cons w ws ih =>
    rw [signSolutions, foldl_natAbs]
    split_ifs with h
    · refine iff_of_false (by simp) fun ⟨⟨_, hv⟩, hdot⟩ => ?_
      have := natAbs_dot_le (w :: ws) hv
      rw [hdot, List.map_cons, List.sum_cons] at this
      omega
    · cases v with
      | nil => simp [IsSigns]
      | cons e v =>
        simp only [List.mem_append, List.mem_map, List.cons.injEq, ih, IsSigns, dot,
          List.length_cons, List.forall_mem_cons, List.zipWith_cons_cons, List.sum_cons]
        constructor
        · rintro (⟨_, ⟨⟨hl, hv⟩, hd⟩, rfl, rfl⟩ | ⟨_, ⟨⟨hl, hv⟩, hd⟩, rfl, rfl⟩)
          · exact ⟨⟨by omega, by simp, hv⟩, by omega⟩
          · exact ⟨⟨by omega, by simp, hv⟩, by omega⟩
        · rintro ⟨⟨hl, rfl | rfl, hv⟩, hd⟩
          · exact Or.inl ⟨v, ⟨⟨by omega, hv⟩, by omega⟩, rfl, rfl⟩
          · exact Or.inr ⟨v, ⟨⟨by omega, hv⟩, by omega⟩, rfl, rfl⟩

private theorem length_weights (before : ℤ) (gaps : List ℤ) (n : ℕ) :
    (weights before gaps n).length = n := by
  fun_induction weights <;> simp_all

private theorem dot_weights (before : ℤ) (gaps v : List ℤ) :
    dot (weights before gaps v.length) v = index gaps v - before * v.headD 0 := by
  induction v generalizing before gaps with
  | nil => cases gaps <;> simp [weights, dot, index]
  | cons a v ih =>
    cases v with
    | nil => cases gaps <;> simp [weights, dot, index]
    | cons b v =>
      cases gaps with
      | nil =>
        have h := ih 0 []
        simp only [dot, List.length_cons, weights, List.zipWith_cons_cons, List.sum_cons, index,
          List.headD_cons] at h ⊢
        rw [h]
        ring
      | cons e es =>
        have h := ih e es
        simp only [dot, List.length_cons, weights, List.zipWith_cons_cons, List.sum_cons, index,
          List.headD_cons] at h ⊢
        rw [h]
        ring

/-- `signVectors` gives the sign vectors with the target index. -/
theorem mem_signVectors {gaps : List ℤ} {n : ℕ} {even : Bool} {target : ℤ} {v : List ℤ} :
    v ∈ signVectors gaps n even target ↔
      IsSigns n v ∧ index gaps (if even then v else v ++ [0]) = target := by
  have hlen : ((weights 0 gaps (if even then n else n + 1)).take n).length = n := by
    rw [List.length_take, length_weights]
    split_ifs <;> omega
  rw [signVectors, mem_signSolutions, hlen]
  refine and_congr_right fun ⟨hv, _⟩ => ?_
  subst hv
  have h := dot_weights 0 gaps (if even then v else v ++ [0])
  rw [zero_mul, sub_zero] at h
  rw [← h]
  cases even with
  | true => simp [List.take_of_length_le (length_weights 0 gaps v.length).le]
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.length_append, List.length_singleton]
    obtain hw | ⟨ws, z, hw⟩ := List.eq_nil_or_concat' (weights 0 gaps (v.length + 1))
    · have := length_weights 0 gaps (v.length + 1)
      simp [hw] at this
    have hl : ws.length = v.length := by
      simpa [hw] using length_weights 0 gaps (v.length + 1)
    rw [hw, List.take_left' hl, dot, dot, List.zipWith_append hl]
    simp

theorem Inequality.scale_one (i : Inequality) : i.scale 1 = i := by
  cases i <;> simp [Inequality.scale, DensePoly.scale_one]

/-- The result of `admissible`, with every inequality multiplied by its sign. -/
theorem admissible_eq (gaps : List ℤ) (positive : List Inequality) (even : Bool) (target : ℤ) :
    admissible gaps positive even target =
      (signVectors gaps positive.length even target).map fun v =>
        List.zipWith Inequality.scale v positive := by
  refine List.map_congr_left fun v hv => ?_
  have hsign := (mem_signVectors.mp hv).1.2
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
theorem isSigns_agree {α : Type*} {ki kd : ℝ} {ineq : α → Inequality} {w : α → ℝ}
    {ps : List α} (h : ∀ p ∈ ps, ∀ e : ℤ, ((ineq p).scale e).Holds ki kd ↔ 0 < e * w p)
    (v : List ℤ) :
    (IsSigns ps.length v ∧
        ∀ i ∈ List.zipWith Inequality.scale v (ps.map ineq), i.Holds ki kd) ↔
      (∀ p ∈ ps, w p ≠ 0) ∧ v = ps.map fun p => sgn (w p) := by
  induction ps generalizing v with
  | nil => simp +contextual [IsSigns]
  | cons p ps ih =>
    cases v with
    | nil => simp [IsSigns]
    | cons e v =>
      have hm : IsSigns (p :: ps).length (e :: v) ↔
          (e = 1 ∨ e = -1) ∧ IsSigns ps.length v := by
        simp only [IsSigns, List.length_cons, List.forall_mem_cons, Nat.add_right_cancel_iff]
        tauto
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
  simp only [Holds, admissible_eq, List.mem_map, mem_signVectors, List.length_map]
  constructor
  · rintro ⟨_, ⟨v, ⟨hv, hi⟩, rfl⟩, hq⟩
    obtain ⟨hp, rfl⟩ := (isSigns_agree h v).mp ⟨hv, hq⟩
    exact ⟨hp, hi⟩
  · rintro ⟨hp, hi⟩
    obtain ⟨hv, hq⟩ := (isSigns_agree h _).mpr ⟨hp, rfl⟩
    exact ⟨_, ⟨_, ⟨hv, hi⟩, rfl⟩, hq⟩

/-! ### The early exit -/

/-- Each gap adds at most two half-turns, and the last one at most one if the last sign is zero. -/
theorem index_append_le {z : ℤ} (hz : |z| ≤ 1) (es v : List ℤ) (hes : ∀ e ∈ es, |e| ≤ 1)
    (hv : ∀ a ∈ v, |a| ≤ 1) (hne : v ≠ []) : index es (v ++ [z]) ≤ 2 * v.length - 1 + |z| := by
  have step {e a b : ℤ} (he : |e| ≤ 1) : e * (a - b) ≤ |a| + |b| := by
    calc e * (a - b) ≤ |e| * |a - b| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ 1 * |a - b| := by gcongr
      _ ≤ |a| + |b| := by rw [one_mul]; exact abs_sub a b
  have hz0 := abs_nonneg z
  induction v generalizing es with
  | nil => exact absurd rfl hne
  | cons a v ih =>
    have ha := hv a (by simp)
    cases es with
    | nil =>
      simp only [index, List.length_cons]
      push_cast
      omega
    | cons e es =>
      have he := hes e (by simp)
      cases v with
      | nil =>
        have := step (a := a) (b := z) he
        simp only [List.cons_append, List.nil_append, index, List.length_cons, List.length_nil]
        push_cast
        omega
      | cons b v =>
        have hb := hv b (by simp)
        have := step (a := a) (b := b) he
        have := ih es (fun x hx => hes x (by simp [hx])) (fun x hx => hv x (by simp [hx]))
          (by simp)
        simp only [List.cons_append, index, List.length_cons] at this ⊢
        push_cast at this ⊢
        omega

/-- With too few points, no signs reach the target. -/
theorem admissible_eq_nil {gaps : List ℤ} (hgaps : ∀ e ∈ gaps, |e| ≤ 1)
    {positive : List Inequality} {k m : ℕ} {even : Bool} {target : ℤ}
    (hlen : positive.length = k + if even then 2 else 1) (hkm : k ≤ m)
    (hlt : maxIndex m even < target) :
    admissible gaps positive even target = [] := by
  rw [admissible_eq, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  intro v hv
  obtain ⟨⟨hv, hone⟩, htarget⟩ := mem_signVectors.mp hv
  have hsign (a : ℤ) (ha : a ∈ v) : |a| ≤ 1 := by
    rcases hone a ha with rfl | rfl <;> simp
  rw [hlen] at hv
  refine absurd htarget (ne_of_lt ?_)
  rw [maxIndex] at hlt
  cases even with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hv hlt ⊢
    have := index_append_le (z := 0) (by simp) gaps v hgaps hsign (by rintro rfl; simp at hv)
    rw [hv, abs_zero] at this
    push_cast at this
    omega
  | true =>
    simp only [ite_true] at hv hlt ⊢
    obtain rfl | ⟨w, z, rfl⟩ := List.eq_nil_or_concat' v
    · simp at hv
    rw [List.length_append, List.length_singleton] at hv
    have hz := hsign z (by simp)
    have := index_append_le hz gaps w hgaps (fun a ha => hsign a (by simp [ha]))
      (by rintro rfl; simp at hv)
    omega

theorem length_points (pos : List DyadicInterval) (even : Bool) :
    (points pos even).length = pos.length + if even then 2 else 1 := by
  cases even <;> simp [points]

theorem length_positives (constant gain core : ZPoly) (order : ℕ) (pos : List DyadicInterval)
    (even : Bool) : (positives constant gain core order (points pos even)).length =
      pos.length + if even then 2 else 1 := by
  rw [positives_eq, List.length_map, length_points]

theorem mem_points {pos : List DyadicInterval} {even : Bool} {I : DyadicInterval}
    (h : .root I ∈ points pos even) : I ∈ pos := by
  cases even <;> simpa [points] using h

/-- The inequalities as conditions on the signs of the real part at zero, at the roots, and at
infinity. -/
theorem holds_iff {constant gain core : ZPoly} {order : ℕ} {pos : List DyadicInterval}
    (hpos : ∀ I ∈ pos, RealRoot.Named ⟨core, I⟩) {gaps : List ℤ} {even : Bool} {target : ℤ}
    {ki kd : ℝ} {L : ℝ[X]} (hL : L = realPart constant gain ki kd) :
    Holds ki kd (admissible gaps (positives constant gain core order (points pos even)) even
        target) ↔ L.eval 0 ≠ 0 ∧
      (∀ u ∈ pos.map (rootIn core), L.eval u ≠ 0) ∧ (even = true → L.coeff order ≠ 0) ∧
      index gaps (sgn (L.eval 0) :: ((pos.map (rootIn core)).map fun u => sgn (L.eval u)) ++
        [if even = true then sgn (L.coeff order) else 0]) = target := by
  rw [positives_eq, admissible_iff (w := pointValue L core order) fun p hp e => by
    rw [hL]
    exact inequalityAt_holds _ _ _ _ _ _ (fun I h => hpos I (mem_points (h ▸ hp))) e]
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
    {T r core : ZPoly} (hT : T = DensePoly.shift 1 (D * c)) (hr : r = imagPart T (N * c) kp)
    (hcore : ∀ x, (toPolyℝ core).IsRoot x ↔ (toPolyℝ r).eval x = 0)
    {pos : List DyadicInterval} (H : Isolates core pos)
    {n right : ℕ} (hn : n = order N D + c.natDegree)
    (hright : right = rightCount (toComplex (toPolyℝ c))) (hrz : ¬r.isZero)
    (hodd : ¬(n % 2 = 1 ∧ r.coeff (n / 2) = 0)) (ki kd : ℝ) :
    Holds ki kd (admissible (gapSigns r 0 pos)
        (positives (axisRe T) (axisRe (N * c)) core (n / 2) (points pos (n % 2 == 0)))
        (n % 2 == 0) (n - 2 * right)) ↔
      (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree = order N D ∧
        HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  have hb : (0 : ℝ) < kp.den := by exact_mod_cast kp.den_pos
  have hn2 : 2 ≤ order N D := by rw [order]; omega
  have haxis := closedLoop_onAxis (D := D) (kp := kp) c hM0 ki kd
  set δ := closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd with hδ
  have hr0 : toPolyℝ r ≠ 0 := fun h => hrz ((isZero_iff r).mpr h)
  obtain ⟨hsort, hroot, hall, hg⟩ := positive_roots hcore H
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
  rw [key, hcn, ← hright]
  rw [holds_iff H.named hL, hn]
  simp only [beq_iff_eq]
  push_cast
  rfl

end

/-- The intervals that `regions` computes isolate the positive roots of `r`, and their number is the
number it compares with the target. -/
private theorem isolates_core {r : ZPoly} (hrz : ¬r.isZero) :
    let part := squareFreePart r
    let V := variationsAt part.2
    let I := positiveRange part.1
    let l := bisect part.2 (searchDepth part.1) I (V I.lower) (V I.upper)
    (∀ x, (toPolyℝ part.1).IsRoot x ↔ (toPolyℝ r).eval x = 0) ∧ Isolates part.1 l ∧
      l.length = V I.lower - V I.upper := by
  obtain ⟨h0, hsq, hchain, hroot⟩ := squareFreePart_spec fun h => hrz ((isZero_iff r).mpr h)
  simp only [hchain]
  exact ⟨hroot, bisect_sound h0 hsq⟩

/-- The inequalities hold exactly for the gains that stabilize the loop, with the degree it has for
generic gains. The gains are arbitrary real numbers. -/
theorem regions_correct (N D : ZPoly) (kp : ℚ) (ki kd : ℝ) :
    Holds ki kd (regions N D kp) ↔
      (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd).natDegree = order N D ∧
        HurwitzStable (closedLoop (toPolyℝ N) (toPolyℝ D) kp ki kd) := by
  by_cases h0 : N.coeff 0 = 0
  · simp only [regions, h0, true_or, ite_true]
    exact iff_of_false (by simp [Holds]) fun hs => not_stable_of_eval_zero h0 hs.2
  obtain ⟨⟨hc0, hcax, hM0, hdeg⟩, hright⟩ := multiplier_spec h0
  simp only [regions, h0, false_or]
  split_ifs with hempty hsigns hexit
  · exact iff_of_false (by simp [Holds])
      (not_stable_of_empty hc0 hcax hM0 hdeg rfl hempty ki kd)
  all_goals
    obtain ⟨hrz, hodd⟩ := not_or.mp hempty
    obtain ⟨hcore, H, hlen⟩ := isolates_core hrz
    have key := holds_iff_stable hc0 hcax hM0 rfl rfl hcore H rfl hright hrz hodd ki kd
  · rwa [admissible_eq_nil (abs_gapSigns_le _ _ _) (length_positives _ _ _ _ _ _)
      (H.length_le_descartesVar (fun h => hrz ((isZero_iff _).mpr h)) hcore) hsigns] at key
  · rwa [admissible_eq_nil (abs_gapSigns_le _ _ _) (length_positives _ _ _ _ _ _)
      hlen.le hexit] at key
  · exact key

theorem named_of_mem_admissible {constant gain core : ZPoly} {order : ℕ}
    {pos : List DyadicInterval} (hpos : ∀ I ∈ pos, RealRoot.Named ⟨core, I⟩) {gaps : List ℤ}
    {even : Bool} {target : ℤ} {region : List Inequality}
    (hregion : region ∈
      admissible gaps (positives constant gain core order (points pos even)) even target)
    {i : Inequality} (hi : i ∈ region) : i.Named := by
  simp only [positives_eq, admissible_eq, List.mem_map] at hregion
  obtain ⟨v, -, rfl⟩ := hregion
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  simp only [List.getElem_zipWith, List.getElem_map]
  refine Inequality.Named.scale (inequalityAt_named _ _ _ _ fun I h => ?_) _
  exact hpos I (mem_points (h ▸ List.getElem_mem _))

/-- Every root that occurs in the result is the only root of its polynomial in its interval. -/
theorem regions_named {N D : ZPoly} {kp : ℚ} {region : List Inequality}
    (hregion : region ∈ regions N D kp) {i : Inequality} (hi : i ∈ region) : i.Named := by
  simp only [regions] at hregion
  split_ifs at hregion with hempty hsigns hexit
  · simp at hregion
  · simp at hregion
  · simp at hregion
  obtain ⟨-, hrz, -⟩ := not_or.mp hempty |>.imp_right not_or.mp
  exact named_of_mem_admissible (isolates_core hrz).2.1.named hregion hi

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
