module

public import SympyProofs.Calculus.RischExpLog.LogRelations.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof

/-! Elimination is exact on integer solutions, and `logRelations` at the constants finds the
unique integral solution.

* `eliminate` reads the rows at `(1, λ)` as Hex's system `A λ = r`. Every rational solution is
  `λ₀ + N μ` by Hex's `solve?_spec`. Hex's particular solution vanishes at the free coordinates of
  the reduced echelon form and its nullspace basis is the identity there, so `μ` is the part of
  `λ` at the free coordinates, and it is integral when `λ` is.
* A nonzero basis vector times a common denominator moves an integer solution to another one, so
  a unique integer solution leaves no basis.
* At the constants, `logRelationsBase` is the unique integer solution of `b + Σⱼ λⱼ wⱼ = 0`, by
  the law of `RationalRelations`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

section Rows

/-- A row at a list, as a sum over the indices of the list. -/
theorem rowValue_eq_sum (r x : List ℚ) :
    rowValue r x = ∑ j ∈ Finset.range x.length, r.getD j 0 * x.getD j 0 := by
  induction r generalizing x with
  | nil => simp [rowValue]
  | cons a r ih =>
    cases x with
    | nil => simp [rowValue]
    | cons b x =>
      have h := ih x
      simp only [rowValue] at h
      simp only [rowValue, List.zipWith_cons_cons, List.sum_cons, h, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- A row at `(c, x)`. -/
theorem rowValue_cons (r x : List ℚ) (c : ℚ) :
    rowValue r (c :: x) =
      r.getD 0 0 * c + ∑ j ∈ Finset.range x.length, r.getD (j + 1) 0 * x.getD j 0 := by
  rw [rowValue_eq_sum, List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  ring

theorem vector_getD_toList {m : ℕ} (x : Vector ℚ m) (j : Fin m) : x.toList.getD j 0 = x[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    Vector.getElem_toList]
  rfl

/-- Row `i` of `A x` for the matrix of `eliminate`. -/
theorem elimMatrix_mulVec (rows : List (List ℚ)) {m : ℕ} (x : Vector ℚ m)
    (i : Fin rows.length) :
    (elimMatrix rows m * x)[i] =
      ∑ j ∈ Finset.range m, (rows[i.val]'i.isLt).getD (j + 1) 0 * x.toList.getD j 0 := by
  rw [Matrix.getElem_mulVec, dotProduct_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.getElem_row, elimMatrix, Matrix.getElem_ofFn, vector_getD_toList]

/-- The system of `eliminate` holds at `x` exactly when every row vanishes at `(1, x)`. -/
theorem elim_system (rows : List (List ℚ)) {m : ℕ} (x : Vector ℚ m) :
    elimMatrix rows m * x = elimRhs rows ↔ ∀ r ∈ rows, rowValue r (1 :: x.toList) = 0 := by
  have hrow : ∀ i : Fin rows.length, (elimMatrix rows m * x)[i] = (elimRhs rows)[i] ↔
      rowValue (rows[i.val]'i.isLt) (1 :: x.toList) = 0 := by
    intro i
    rw [elimMatrix_mulVec, rowValue_cons, Vector.length_toList, mul_one, elimRhs]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    constructor <;> intro h <;> linarith
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro h i hi
    exact (hrow ⟨i, hi⟩).mp (by rw [h])
  · intro h
    ext i hi
    exact (hrow ⟨i, hi⟩).mpr (h i hi)

/-- The homogeneous system of `eliminate` holds at `x` exactly when every row vanishes at
`(0, x)`. -/
theorem elim_hom (rows : List (List ℚ)) {m : ℕ} (x : Vector ℚ m) :
    elimMatrix rows m * x = 0 ↔ ∀ r ∈ rows, rowValue r (0 :: x.toList) = 0 := by
  have hrow : ∀ i : Fin rows.length, (elimMatrix rows m * x)[i] = (0 : Vector ℚ _)[i] ↔
      rowValue (rows[i.val]'i.isLt) (0 :: x.toList) = 0 := by
    intro i
    rw [elimMatrix_mulVec, rowValue_cons, Vector.length_toList, mul_zero, zero_add]
    simp only [Fin.getElem_fin, Vector.getElem_zero]
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro h i hi
    exact (hrow ⟨i, hi⟩).mp (by rw [h])
  · intro h
    ext i hi
    exact (hrow ⟨i, hi⟩).mpr (h i hi)

end Rows

section Eliminate

/-- `Σⱼ qⱼ xⱼ` as a sum over the indices of `xs`. -/
theorem ratDot_eq_sum {A : Type} [Field A] (qs : List ℚ) (xs : List A) :
    ratDot qs xs = ∑ l ∈ Finset.range xs.length, (qs.getD l 0 : A) * xs.getD l 0 := by
  induction qs generalizing xs with
  | nil => simp [ratDot]
  | cons a qs ih =>
    cases xs with
    | nil => simp [ratDot]
    | cons x xs =>
      have h := ih xs
      simp only [ratDot] at h
      simp only [ratDot, List.zipWith_cons_cons, List.sum_cons, h, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- Hex's solution behind an answer of `eliminate`. -/
theorem eliminate_some {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) :
    ∃ s : Hex.Matrix.SolveData (elimMatrix rows m),
      Hex.Matrix.solve (elimMatrix rows m) (elimRhs rows) = .ok s ∧
      e = ⟨s.1.toList, (List.finRange _).map fun l => (Hex.Matrix.col s.2 l).toList⟩ := by
  unfold eliminate at h
  split at h
  · rename_i s hs
    exact ⟨s, hs, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- Hex's solution is the lifted particular solution with the nullspace matrix of the reduced
echelon form. -/
theorem solve_ok_eq {r m : ℕ} {A : Hex.Matrix ℚ r m} {b : Vector ℚ r}
    {s : Hex.Matrix.SolveData A} (hs : Hex.Matrix.solve A b = .ok s) :
    s = (Hex.Matrix.IsRowReduced.pivotLift (Hex.Matrix.rowReduce A) *
        ((Hex.Matrix.rowReduce A).transform * b),
      (Hex.Matrix.rowReduce_isRowReduced A).nullspaceMatrix) := by
  unfold Hex.Matrix.solve Hex.Matrix.solveFrom at hs
  dsimp only at hs
  split at hs
  · exact absurd hs (by simp)
  · exact (Except.ok.inj hs).symm

/-- The lifted particular solution vanishes at the free coordinates. -/
theorem pivotLift_free {r m : ℕ} {A : Hex.Matrix ℚ r m} {D : Hex.Matrix.RowEchelonData ℚ r m}
    (E : Hex.Matrix.IsRowReduced A D) (c : Vector ℚ r) (k : Fin (m - D.rank)) :
    (Hex.Matrix.IsRowReduced.pivotLift D * c)[E.toIsEchelonForm.freeCols.get k] = 0 := by
  rw [Hex.Matrix.getElem_mulVec, dotProduct_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.IsRowReduced.pivotLift, Hex.Matrix.getElem_ofFn]
  split_ifs with h1 h2
  · exact absurd h2 (E.toIsEchelonForm.pivotCols_disjoint_freeCols ⟨i.val, h1⟩ k)
  · exact zero_mul _
  · exact zero_mul _

/-- At the free coordinates, `λ₀ + N c` with Hex's particular solution and nullspace matrix is
`c`. -/
theorem lift_free {r m : ℕ} {A : Hex.Matrix ℚ r m} {D : Hex.Matrix.RowEchelonData ℚ r m}
    (E : Hex.Matrix.IsRowReduced A D) (v : Vector ℚ r) (c : Vector ℚ (m - D.rank))
    (l : Fin (m - D.rank)) :
    (Hex.Matrix.IsRowReduced.pivotLift D * v + E.nullspaceMatrix * c)[
      E.toIsEchelonForm.freeCols.get l] = c[l] := by
  have h0 := pivotLift_free E v l
  simp only [Fin.getElem_fin] at h0 ⊢
  rw [Vector.getElem_add, h0, zero_add]
  have h1 := Hex.Matrix.getElem_mulVec E.nullspaceMatrix c (E.toIsEchelonForm.freeCols.get l)
  simp only [Fin.getElem_fin] at h1
  rw [h1, dotProduct_eq_sum, Finset.sum_eq_single l]
  · rw [Hex.Matrix.getElem_row, Hex.Matrix.IsRowReduced.nullspaceMatrix_free, one_mul]
    rfl
  · intro k _ hk
    rw [Hex.Matrix.getElem_row, Hex.Matrix.IsRowReduced.nullspaceMatrix_free_ne _ hk, zero_mul]
  · simp

/-- Each coordinate of `c` is a coordinate of Hex's `λ₀ + N c`. -/
theorem solve_free {r m : ℕ} {A : Hex.Matrix ℚ r m} {b : Vector ℚ r}
    {s : Hex.Matrix.SolveData A} (hs : Hex.Matrix.solve A b = .ok s)
    (c : Vector ℚ (m - Hex.Matrix.rowReduce_rank A)) (l : Fin (m - Hex.Matrix.rowReduce_rank A)) :
    ∃ j : Fin m, (s.1 + s.2 * c)[j] = c[l] := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (solve_ok_eq hs)
  rw [h1, h2]
  exact ⟨_, lift_free (Hex.Matrix.rowReduce_isRowReduced A) _ c l⟩

/-- The free coordinates of Hex's `λ₀ + N c` are `c`, at indices that do not depend on `c`. -/
theorem solve_free_index {r m : ℕ} {A : Hex.Matrix ℚ r m} {b : Vector ℚ r}
    {s : Hex.Matrix.SolveData A} (hs : Hex.Matrix.solve A b = .ok s) :
    ∃ f : Fin (m - Hex.Matrix.rowReduce_rank A) → Fin m,
      ∀ (c : Vector ℚ (m - Hex.Matrix.rowReduce_rank A)) l, (s.1 + s.2 * c)[f l] = c[l] := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (solve_ok_eq hs)
  rw [h1, h2]
  exact ⟨_, fun c l => lift_free (Hex.Matrix.rowReduce_isRowReduced A) _ c l⟩

/-- `combo` of the answer of `eliminate` at a vector `c` is Hex's `λ₀ + N c`. -/
theorem combo_toList {r m : ℕ} {A : Hex.Matrix ℚ r m} (s : Hex.Matrix.SolveData A)
    (c : Vector ℚ (m - Hex.Matrix.rowReduce_rank A)) :
    (⟨s.1.toList, (List.finRange _).map fun l => (Hex.Matrix.col s.2 l).toList⟩ : Elim).combo
      c.toList = (s.1 + s.2 * c).toList := by
  apply List.ext_getElem
  · simp [Elim.combo]
  · intro j h1 h2
    have hj : j < m := by simpa [Elim.combo] using h1
    simp only [Elim.combo, List.getElem_map, List.getElem_range, Vector.getElem_toList,
      Vector.getElem_add, ratDot_eq_sum, List.length_map, List.length_finRange]
    rw [vector_getD_toList s.1 ⟨j, hj⟩]
    congr 1
    have h3 := Hex.Matrix.getElem_mulVec s.2 c ⟨j, hj⟩
    simp only [Fin.getElem_fin] at h3
    rw [h3, dotProduct_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Rat.cast_id, vector_getD_toList c l, Hex.Matrix.getElem_row, mul_comm]
    congr 1
    rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_map]
    simp only [Function.comp_apply, List.getElem_finRange]
    rw [vector_getD_toList _ ⟨j, hj⟩, Hex.Matrix.getElem_col]
    rfl

theorem solve_some {r m : ℕ} {A : Hex.Matrix ℚ r m} {b : Vector ℚ r}
    {s : Hex.Matrix.SolveData A} (hs : Hex.Matrix.solve A b = .ok s) :
    Hex.Matrix.solve? A b = some s := by
  rw [Hex.Matrix.solve?, hs]
  rfl

/-- The lengths in an answer of `eliminate`. -/
theorem eliminate_length {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) : e.point.length = m ∧ ∀ N ∈ e.basis, N.length = m := by
  obtain ⟨s, -, rfl⟩ := eliminate_some h
  refine ⟨by simp, fun N hN => ?_⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hN
  simp

/-- The particular solution of `eliminate` satisfies the rows. -/
theorem eliminate_point {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) : ∀ r ∈ rows, rowValue r (1 :: e.point) = 0 := by
  obtain ⟨s, hs, rfl⟩ := eliminate_some h
  exact (elim_system rows _).mp (Hex.Matrix.solve?_spec _ _ s (solve_some hs)).1

theorem combo_length (e : Elim) (μ : List ℚ) : (e.combo μ).length = e.point.length := by
  simp [Elim.combo]

/-- Every `λ₀ + Σₗ μₗ Nₗ` from `eliminate` satisfies the rows. -/
theorem eliminate_sound {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) {μ : List ℚ} (hμ : μ.length = e.basis.length) :
    ∀ r ∈ rows, rowValue r (1 :: e.combo μ) = 0 := by
  obtain ⟨s, hs, rfl⟩ := eliminate_some h
  have hμ' : μ.length = m - Hex.Matrix.rowReduce_rank (elimMatrix rows m) := by simpa using hμ
  let c : Vector ℚ _ := ⟨μ.toArray, by simpa using hμ'⟩
  have hc : c.toList = μ := by simp [c]
  rw [← hc, combo_toList s c]
  exact (elim_system rows _).mp
    (((Hex.Matrix.solve?_spec _ _ s (solve_some hs)).2.2 _).mpr ⟨c, rfl⟩)

/-- Every rational solution of the rows is `λ₀ + Σₗ μₗ Nₗ`, with each `μₗ` a coordinate of the
solution. -/
theorem eliminate_complete {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) {x : List ℚ} (hx : x.length = m)
    (hrows : ∀ r ∈ rows, rowValue r (1 :: x) = 0) :
    ∃ μ : List ℚ, μ.length = e.basis.length ∧ e.combo μ = x ∧ ∀ a ∈ μ, a ∈ x := by
  obtain ⟨s, hs, rfl⟩ := eliminate_some h
  let xv : Vector ℚ m := ⟨x.toArray, by simpa using hx⟩
  have hxv : xv.toList = x := by simp [xv]
  rw [← hxv] at hrows
  obtain ⟨c, hc⟩ := ((Hex.Matrix.solve?_spec _ _ s (solve_some hs)).2.2 xv).mp
    ((elim_system rows xv).mpr hrows)
  refine ⟨c.toList, by simp, by rw [combo_toList s c, ← hc, hxv], fun a ha => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj⟩ := solve_free hs c ⟨l, by simpa using hl⟩
  rw [← hxv, hc]
  simp only [Fin.getElem_fin] at hj
  simp only [Vector.getElem_toList]
  rw [← hj, ← Vector.getElem_toList (by simp)]
  exact List.getElem_mem _

/-- `combo` is injective: the free coordinates of `λ₀ + Σₗ μₗ Nₗ` are `μ`. -/
theorem eliminate_combo_injective {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) {μ₁ μ₂ : List ℚ} (h₁ : μ₁.length = e.basis.length)
    (h₂ : μ₂.length = e.basis.length) (heq : e.combo μ₁ = e.combo μ₂) : μ₁ = μ₂ := by
  obtain ⟨s, hs, rfl⟩ := eliminate_some h
  obtain ⟨f, hf⟩ := solve_free_index hs
  have h₁' : μ₁.length = m - Hex.Matrix.rowReduce_rank (elimMatrix rows m) := by simpa using h₁
  have h₂' : μ₂.length = m - Hex.Matrix.rowReduce_rank (elimMatrix rows m) := by simpa using h₂
  let c₁ : Vector ℚ _ := ⟨μ₁.toArray, by simpa using h₁'⟩
  let c₂ : Vector ℚ _ := ⟨μ₂.toArray, by simpa using h₂'⟩
  have hc₁ : c₁.toList = μ₁ := by simp [c₁]
  have hc₂ : c₂.toList = μ₂ := by simp [c₂]
  rw [← hc₁, ← hc₂, combo_toList, combo_toList] at heq
  have hv := Vector.toList_inj.mp heq
  rw [← hc₁, ← hc₂]
  congr 1
  ext l hl
  have := congrArg (fun x : Vector ℚ m => x[f ⟨l, hl⟩]) hv
  simp only [hf] at this
  exact this

/-- When `eliminate` fails, the rows have no rational solution. -/
theorem eliminate_none {rows : List (List ℚ)} {m : ℕ} (h : eliminate rows m = none)
    {x : List ℚ} (hx : x.length = m) : ¬ ∀ r ∈ rows, rowValue r (1 :: x) = 0 := by
  intro hrows
  unfold eliminate at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    let xv : Vector ℚ m := ⟨x.toArray, by simpa using hx⟩
    have hxv : xv.toList = x := by simp [xv]
    rw [← hxv] at hrows
    have hnone : Hex.Matrix.solve? (elimMatrix rows m) (elimRhs rows) = none := by
      rw [Hex.Matrix.solve?, hy]
      rfl
    exact (Hex.Matrix.solve?_eq_none _ _).mp hnone ⟨xv, (elim_system rows xv).mpr hrows⟩

/-- Each basis vector of `eliminate` is nonzero and solves the homogeneous rows. -/
theorem eliminate_basis {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) {N : List ℚ} (hN : N ∈ e.basis) :
    (∃ a ∈ N, a ≠ 0) ∧ ∀ r ∈ rows, rowValue r (0 :: N) = 0 := by
  obtain ⟨s, hs, rfl⟩ := eliminate_some h
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hN
  have h2 := (Hex.Matrix.solve?_spec _ _ s (solve_some hs)).2.1
  rw [h2, Hex.Matrix.nullspaceBasisMatrix_col]
  refine ⟨?_, (elim_hom rows _).mp (Hex.Matrix.nullspace_sound _ l)⟩
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  apply Hex.Matrix.nullspace_ne_zero _ l
  ext i hi
  rw [Vector.getElem_zero, ← Vector.getElem_toList (by simpa using hi)]
  exact hall _ (List.getElem_mem _)

end Eliminate

section Back

/-- An answer of `back` is `λ₀ + Σₗ μₗ Nₗ`. -/
theorem back_some {e : Elim} {μ ls : List ℤ} (h : e.back μ = some ls) :
    ls.map (fun a : ℤ => (a : ℚ)) = e.combo (μ.map fun a : ℤ => (a : ℚ)) := by
  unfold Elim.back at h
  dsimp only at h
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (e.combo _)]
  refine List.map_congr_left fun q hq => ?_
  have := List.all_eq_true.mp hall q hq
  simp only [beq_iff_eq] at this
  simp only [Function.comp_apply, id_eq]
  exact Rat.intCast_num_of_den_eq_one this

/-- `back` finds an integral `λ₀ + Σₗ μₗ Nₗ`. -/
theorem back_of_eq {e : Elim} {μ ls : List ℤ}
    (h : ls.map (fun a : ℤ => (a : ℚ)) = e.combo (μ.map fun a : ℤ => (a : ℚ))) :
    e.back μ = some ls := by
  unfold Elim.back
  rw [← h]
  have hall : (ls.map fun a : ℤ => (a : ℚ)).all (·.den == 1) = true := by
    simp [List.all_eq_true]
  dsimp only
  simp only [hall, ↓reduceIte, List.map_map]
  simp [Function.comp_def]

end Back

section Shift

theorem rowValue_shift (r x y : List ℚ) (hxy : x.length = y.length) (c : ℚ) :
    rowValue r (1 :: List.zipWith (fun a b => a + c * b) x y) =
      rowValue r (1 :: x) + c * rowValue r (0 :: y) := by
  have hlen : (List.zipWith (fun a b => a + c * b) x y).length = x.length := by
    simp [hxy]
  rw [rowValue_cons, rowValue_cons, rowValue_cons, hlen, ← hxy, mul_zero, zero_add,
    Finset.mul_sum, mul_one, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < x.length := Finset.mem_range.mp hj
  have hz : (List.zipWith (fun a b => a + c * b) x y).getD j 0 = x.getD j 0 + c * y.getD j 0 := by
    simp [List.getD_eq_getElem?_getD, hj', hxy ▸ hj']
  rw [hz]
  ring

/-- Moving a solution of the rows along a solution of the homogeneous rows. -/
theorem rows_shift {rows : List (List ℚ)} {x y : List ℚ} (hxy : x.length = y.length)
    (hx : ∀ r ∈ rows, rowValue r (1 :: x) = 0) (hy : ∀ r ∈ rows, rowValue r (0 :: y) = 0)
    (c : ℚ) : ∀ r ∈ rows, rowValue r (1 :: List.zipWith (fun a b => a + c * b) x y) = 0 :=
  fun r hr => by rw [rowValue_shift r x y hxy c, hx r hr, hy r hr, mul_zero, add_zero]

/-- A unique integer solution of rows over `ℚ` leaves `eliminate` no basis: a basis vector
times a common denominator moves it to another integer solution. -/
theorem eliminate_basis_nil {rows : List (List ℚ)} {m : ℕ} {e : Elim}
    (h : eliminate rows m = some e) {ls : List ℤ} (hls : ls.length = m)
    (hsol : ∀ r ∈ rows, rowValue r (1 :: ls.map fun a : ℤ => (a : ℚ)) = 0)
    (huniq : ∀ ms : List ℤ, ms.length = m →
      (∀ r ∈ rows, rowValue r (1 :: ms.map fun a : ℤ => (a : ℚ)) = 0) → ms = ls) :
    e.basis = [] := by
  rcases hb : e.basis with _ | ⟨N, rest⟩
  · rfl
  · exfalso
    have hN : N ∈ e.basis := by rw [hb]; exact List.mem_cons_self
    obtain ⟨⟨a, ha, ha0⟩, hhom⟩ := eliminate_basis h hN
    have hNl := (eliminate_length h).2 N hN
    obtain ⟨D, z, hD, hz, hzN⟩ := exists_intVector N
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have hlen : (ls.map fun a : ℤ => (a : ℚ)).length = N.length := by simp [hls, hNl]
    have hsh := rows_shift hlen hsol hhom (D : ℚ)
    set ms := List.zipWith (· + ·) ls z with hms
    have hmsq : ms.map (fun a : ℤ => (a : ℚ)) =
        List.zipWith (fun a b => a + (D : ℚ) * b) (ls.map fun a : ℤ => (a : ℚ)) N := by
      apply List.ext_getElem
      · simp [ms, hls, hz, hNl]
      · intro j h1 h2
        have hj : j < ls.length := by simp [ms] at h1; omega
        have hjz : j < z.length := by simp [ms] at h1; omega
        have hjN : j < N.length := by rw [← hz]; exact hjz
        have hzj := congrArg (fun l : List ℚ => l[j]?) hzN
        simp only [List.getElem?_map, List.getElem?_eq_getElem hjz,
          List.getElem?_eq_getElem hjN, Option.map_some, Option.some.injEq] at hzj
        simp only [ms, List.getElem_map, List.getElem_zipWith, Int.cast_add, hzj]
        ring
    have heq := huniq ms (by simp [ms, hls, hz, hNl]) (by rw [hmsq]; exact hsh)
    apply ha0
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hjz : j < z.length := by rw [hz]; exact hj
    have hjl : j < ls.length := by rw [hls, ← hNl]; exact hj
    have hzj := congrArg (fun l : List ℚ => l[j]?) hzN
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjz,
      List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hzj
    have hmsj := congrArg (fun l : List ℤ => l[j]?) heq
    simp only [ms, List.getElem?_zipWith, List.getElem?_eq_getElem hjl,
      List.getElem?_eq_getElem hjz, Option.some.injEq] at hmsj
    have hz0 : z[j] = 0 := by omega
    rw [hz0, Int.cast_zero] at hzj
    exact (mul_eq_zero.mp hzj.symm).resolve_right hDq

end Shift

section QRows

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} [CharZero R] [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
  (k : Type) [Field k] [Algebra (K R nc) k]

/-- At a rational vector `q`, the rows over `ℚ` of rows over `C` hold exactly when the rows over
`C` vanish at `q` in `k`. -/
theorem qRows_iff (rows : List (List (K R nc))) (q : List ℚ)
    (hq : ∀ r ∈ rows, r.length = q.length) :
    (∀ ρ ∈ qRows rows, rowValue ρ q = 0) ↔
      ∀ r ∈ rows, listDot (r.map (algebraMap (K R nc) k))
        (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)) = 0 := by
  have hone : ∀ r ∈ rows, ((∀ ρ ∈ RationalRelations.rows r, rowValue ρ q = 0) ↔
      listDot (r.map (algebraMap (K R nc) k))
        (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)) = 0) := by
    intro r hr
    rw [rows_iff_field (RingHom.id (K R nc)) Function.injective_id r q (hq r hr).symm]
    have e : listDot (r.map (algebraMap (K R nc) k))
        (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)) =
        algebraMap (K R nc) k (List.zipWith (fun (a : ℚ) (c : K R nc) => (a : K R nc) *
          (RingHom.id (K R nc)) c) q r).sum := by
      have hq' : (q.map fun a : ℚ => algebraMap (K R nc) k (a : K R nc)) =
          (q.map fun a : ℚ => (a : K R nc)).map (algebraMap (K R nc) k) := by
        rw [List.map_map]
        rfl
      rw [listDot_comm, hq', listDot_map, listDot, List.zipWith_map_left]
      rfl
    rw [e, map_eq_zero_iff _ (algebraMap (K R nc) k).injective]
  simp only [qRows, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h r hr
    exact (hone r hr).mp fun ρ hρ => h ρ r hr hρ
  · intro h ρ r hr hρ
    exact (hone r hr).mpr (h r hr) ρ hρ

end QRows

section Base

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- `Σⱼ zⱼ xⱼ` for integers `zⱼ`. -/
def intDot (zs : List ℤ) (xs : List (K R n)) : K R n :=
  (List.zipWith (fun (a : ℤ) c => (a : K R n) * c) zs xs).sum

variable [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

/-- The rows of `b + Σⱼ λⱼ wⱼ` hold at `(1, λ)` exactly when it vanishes. -/
theorem rows_base (p : LogProblem R nc nc) {ms : List ℤ} (hms : ms.length = p.ws.length) :
    (∀ r ∈ RationalRelations.rows (p.b :: p.ws), rowValue r (1 :: ms.map fun a : ℤ => (a : ℚ)) = 0)
      ↔ p.b + intDot ms p.ws = 0 := by
  have h := LawfulRationalRelations.rows_iff (p.b :: p.ws) (1 :: ms) (by simp [hms])
  simp only [List.map_cons, Int.cast_one, List.zipWith_cons_cons, List.sum_cons, one_mul] at h
  exact h

/-- `logRelations` at the constants is the unique integer solution of `b + Σⱼ λⱼ wⱼ = 0`. -/
theorem logRelationsBase_iff (p : LogProblem R nc nc) (ls : List ℤ) :
    logRelationsBase p = some ls ↔
      ls.length = p.ws.length ∧ p.b + intDot ls p.ws = 0 ∧
        ∀ ms : List ℤ, ms.length = p.ws.length → p.b + intDot ms p.ws = 0 → ms = ls := by
  constructor
  · intro h
    unfold logRelationsBase at h
    split at h
    · rename_i e he
      split_ifs at h with hb
      have hb' : e.basis = [] := List.isEmpty_iff.mp hb
      have hback := back_some h
      have hlen : ls.length = p.ws.length := by
        have := congrArg List.length hback
        rw [List.length_map, combo_length, (eliminate_length he).1] at this
        exact this
      have hsound := eliminate_sound he (μ := []) (by rw [hb']; rfl)
      simp only [List.map_nil] at hback
      rw [← hback] at hsound
      refine ⟨hlen, (rows_base p hlen).mp hsound, fun ms hms hsol => ?_⟩
      obtain ⟨μ, hμ, hcombo, -⟩ := eliminate_complete he (by simp [hms])
        ((rows_base p hms).mpr hsol)
      rw [hb', List.length_nil, List.length_eq_zero_iff] at hμ
      subst hμ
      rw [← hback] at hcombo
      exact (List.map_injective_iff.mpr Int.cast_injective hcombo).symm
    · exact absurd h (by simp)
  · rintro ⟨hlen, hsol, huniq⟩
    have hrows := (rows_base p hlen).mpr hsol
    unfold logRelationsBase
    split
    · rename_i e he
      have hb := eliminate_basis_nil he hlen hrows fun ms hms h => huniq ms hms
        ((rows_base p hms).mp h)
      rw [hb]
      simp only [List.isEmpty_nil, ↓reduceIte]
      obtain ⟨μ, hμ, hcombo, -⟩ := eliminate_complete he (by simp [hlen]) hrows
      rw [hb, List.length_nil, List.length_eq_zero_iff] at hμ
      subst hμ
      exact back_of_eq hcombo.symm
    · rename_i he
      exact absurd hrows (eliminate_none he (by simp [hlen]))

end Base

section Subst

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} [CharZero R] {n : ℕ}

omit [CharZero R] in
theorem ratDot_intCast (zs : List ℤ) (xs : List (K R (nc + n))) :
    ratDot (zs.map fun a : ℤ => (a : ℚ)) xs = intDot zs xs := by
  unfold ratDot intDot
  rw [List.zipWith_map_left]
  simp only [Rat.cast_intCast]

theorem getD_map_of_zero {α β : Type} [Zero β] (l : List α) (d : α) (f : α → β) (hf : f d = 0)
    (j : ℕ) : (l.map f).getD j 0 = f (l.getD j d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [hf]

/-- The substituted problem at `μ` is the problem at `λ₀ + Σₗ μₗ Nₗ`. -/
theorem subst_value {p : LogProblem R nc (nc + n)} {e : Elim} (hp : e.point.length = p.ws.length)
    (μ : List ℚ) :
    (p.subst e).b + ratDot μ (p.subst e).ws = p.b + ratDot (e.combo μ) p.ws := by
  simp only [LogProblem.subst]
  rw [add_assoc]
  congr 1
  have hc : ∀ j ∈ Finset.range p.ws.length, (((e.combo μ).getD j 0 : ℚ) : K R (nc + n)) =
      (e.point.getD j 0 : K R (nc + n)) +
        ∑ l ∈ Finset.range e.basis.length,
          (μ.getD l 0 : K R (nc + n)) * ((e.basis.getD l []).getD j 0) := by
    intro j hj
    have hj' : j < (e.combo μ).length := by
      rw [combo_length, hp]; exact Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    simp only [Elim.combo, List.getElem_map, List.getElem_range, Rat.cast_add, ratDot_eq_sum,
      List.length_map, Rat.cast_sum, Rat.cast_mul, Rat.cast_id]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [getD_map_of_zero _ [] _ (by simp)]
  symm
  rw [ratDot_eq_sum (e.combo μ),
    Finset.sum_congr rfl fun j hj => congrArg (· * p.ws.getD j 0) (hc j hj)]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [ratDot_eq_sum e.point, ratDot_eq_sum μ, List.length_map]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [getD_map_of_zero _ [] _ (by simp [ratDot]), ratDot_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- The integer form of `subst_value`: at an integral `μ` with `back μ = λ`, the substituted
problem is the problem at `λ`. -/
theorem subst_back {rows : List (List ℚ)} {p : LogProblem R nc (nc + n)} {e : Elim}
    (he : eliminate rows p.ws.length = some e) {μ ls : List ℤ} (hb : e.back μ = some ls) :
    (p.subst e).b + intDot μ (p.subst e).ws = p.b + intDot ls p.ws := by
  rw [← ratDot_intCast, ← ratDot_intCast, subst_value (eliminate_length he).1, back_some hb]

end Subst

section WellFormed

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

/-- A well-formed problem: each `wⱼ` is a derivative plus `Σₖ cⱼₖ ℓₖ′/ℓₖ`, with each `ℓₖ ≠ 0`. -/
structure LogProblem.WellFormed (v : Fin n → K R (nc + n)) (p : LogProblem R nc (nc + n))
    : Prop where
  /-- One row of constants for each unknown. -/
  length_coeffs : p.coeffs.length = p.ws.length
  /-- One constant for each logarithm argument. -/
  length_row : ∀ c ∈ p.coeffs, c.length = p.logs.length
  /-- The logarithm arguments are nonzero. -/
  logs_ne_zero : ∀ ℓ ∈ p.logs, ℓ ≠ 0
  /-- Each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` is a derivative. -/
  derivative : ∀ j < p.ws.length, ∃ u, K.der v u + logCombo v (p.coeffs.getD j []) p.logs =
    p.ws.getD j 0

/-- The problems of `solve`, `α + λ w` with `w` a derivative, are well formed. -/
theorem LogProblem.wellFormed_single (v : Fin n → K R (nc + n)) (α : K R (nc + n))
    {w : K R (nc + n)}
    (hw : ∃ u, K.der v u = w) : (⟨α, [w], [], [[]]⟩ : LogProblem R nc (nc + n)).WellFormed v where
  length_coeffs := rfl
  length_row c hc := by
    simp only [List.mem_singleton] at hc
    simp [hc]
  logs_ne_zero ℓ hℓ := by simp at hℓ
  derivative j hj := by
    obtain ⟨u, hu⟩ := hw
    have : j = 0 := by simpa using hj
    subst this
    exact ⟨u, by simp [logCombo, hu]⟩

/-- `K.ofBase` as a ring hom. -/
def K.ofBaseHom : (n : ℕ) → K R nc →+* K R (nc + n)
  | 0 => RingHom.id (K R nc)
  | n + 1 => K.liftHom.comp (K.ofBaseHom n)

theorem K.ofBaseHom_apply : ∀ (n : ℕ) (x : K R nc), K.ofBaseHom n x = K.ofBase (nc + n) x
  | 0, x => (K.ofBase_self x).symm
  | n + 1, x => by
    rw [K.ofBaseHom, RingHom.comp_apply, K.ofBaseHom_apply n, K.liftHom_apply, K.ofBase_succ]

/-- A rational constant is constant at every height. -/
theorem K.der_ratCast [CharZero R] (v : Fin n → K R (nc + n)) (q : ℚ) :
    K.der v (q : K R (nc + n)) = 0 := by
  have h := map_ratCast (K.ofBaseHom (R := R) (nc := nc) n) q
  rw [K.ofBaseHom_apply] at h
  rw [← h, K.der_ofBase]

/-- `Σₖ cₖ ℓₖ′/ℓₖ` as a sum over the indices of the `ℓₖ`. -/
theorem logCombo_eq_sum (v : Fin n → K R (nc + n)) (cs : List (K R nc)) (ls : List (K R (nc + n))) :
    logCombo v cs ls = ∑ j ∈ Finset.range ls.length,
      K.ofBase (nc + n) (cs.getD j 0) * (K.der v (ls.getD j 0) / ls.getD j 0) := by
  induction cs generalizing ls with
  | nil =>
    simp only [logCombo, List.zipWith_nil_left, List.sum_nil, List.getD_nil]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [← K.ofBaseHom_apply, map_zero, zero_mul]
  | cons c cs ih =>
    cases ls with
    | nil => simp [logCombo]
    | cons ℓ ls =>
      have h := ih ls
      simp only [logCombo] at h
      simp only [logCombo, List.zipWith_cons_cons, List.sum_cons, h, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- Rational combinations keep a problem well formed: `Σⱼ Nⱼ wⱼ` is the derivative of `Σⱼ Nⱼ uⱼ`
plus `Σₖ (Σⱼ Nⱼ cⱼₖ) ℓₖ′/ℓₖ`. -/
theorem LogProblem.WellFormed.subst [CharZero R] {v : Fin n → K R (nc + n)}
    {p : LogProblem R nc (nc + n)}
    (hp : p.WellFormed v) (e : Elim) : (p.subst e).WellFormed v where
  length_coeffs := by simp [LogProblem.subst]
  length_row c hc := by
    simp only [LogProblem.subst, List.mem_map] at hc
    obtain ⟨N, -, rfl⟩ := hc
    simp [LogProblem.subst]
  logs_ne_zero := hp.logs_ne_zero
  derivative j hj := by
    simp only [LogProblem.subst, List.length_map] at hj ⊢
    set N := e.basis.getD j []
    have hNj : N = e.basis[j] := by
      simp only [N, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hwj : (e.basis.map (ratDot · p.ws)).getD j 0 = ratDot N p.ws :=
      getD_map_of_zero _ [] _ (by simp [ratDot]) j
    have hcj : (e.basis.map fun N => (List.range p.logs.length).map fun k =>
        ratDot N (p.coeffs.map (·.getD k 0))).getD j [] =
        (List.range p.logs.length).map fun k => ratDot N (p.coeffs.map (·.getD k 0)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some, hNj]
    rw [hwj, hcj]
    choose! U hU using hp.derivative
    refine ⟨∑ l ∈ Finset.range p.ws.length, (N.getD l 0 : K R (nc + n)) * U l, ?_⟩
    have hc : ∀ k < p.logs.length, K.ofBase (nc + n)
        (((List.range p.logs.length).map fun k => ratDot N (p.coeffs.map (·.getD k 0))).getD k 0) =
        ∑ l ∈ Finset.range p.ws.length,
          (N.getD l 0 : K R (nc + n)) * K.ofBase (nc + n) ((p.coeffs.getD l []).getD k 0) := by
      intro k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.getD_some, ratDot_eq_sum, List.length_map, hp.length_coeffs, ← K.ofBaseHom_apply,
        map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_ratCast, K.ofBaseHom_apply,
        getD_map_of_zero _ [] (·.getD k 0) (by simp) l]
    rw [ratDot_eq_sum, logCombo_eq_sum, Finset.sum_congr rfl fun k hk =>
      congrArg (· * _) (hc k (Finset.mem_range.mp hk)), ← K.derivation_apply, map_sum]
    simp only [Finset.sum_mul, Derivation.leibniz, K.derivation_apply, K.der_ratCast, smul_eq_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hU := hU l (Finset.mem_range.mp hl)
    rw [logCombo_eq_sum] at hU
    rw [← hU, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring

end WellFormed

end SympyProofs.Calculus.RischExpLog
