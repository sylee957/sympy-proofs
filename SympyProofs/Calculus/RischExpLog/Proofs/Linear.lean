module

public import SympyProofs.Calculus.RischExpLog.Programs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.Constants
public import SympyProofs.Calculus.RischExpLog.Proofs.Hermite
public import SympyProofs.Calculus.RischExpLog.Proofs.LogPart
public import SympyProofs.Calculus.RischExpLog.Proofs.Model

/-! The linear algebra over the constants is exact: solutions, natural roots, and the elimination of
integer unknowns. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

/-! What `solve` must answer, and the linear algebra over `C` that reads its answers.

* `Solution.Exact` is the specification of `solve`: in the model, the solutions `(y, c)` of
  `y′ + f y = Σⱼ cⱼ gⱼ`, with `y` in `Model k n` and `c` in `k`, are exactly `y = Σₗ dₗ hₗ` for the
  `(c, d)` over `k` that satisfy the rows.
* `solveRows` answers with certificates from Hex's row reduction. A solution satisfies the rows,
  and a failure comes with a combination of the rows that is `0` while its right side is not, so
  no solution exists over any field that contains `C`.
* The Risch equation and limited integration derived from an exact `solve` are sound and
  complete.
* `constRows` is exact: a combination of elements of `K Γ n` with constant coefficients in
  `k` vanishes in the model exactly when its rows do. So `natRootsK` finds exactly the natural
  roots of a nonzero polynomial over `K Γ n`. -/

section SolvePart

open HexPolyTheory (coeff_toPolynomial eval_toPolynomial toPolynomial toPolynomial_mul
  toPolynomial_one toPolynomial_zero)

open Hex

section Dot

variable {M : Type} [CommSemiring M]

/-- `Σᵢ aᵢ bᵢ` over two lists, to the shorter length. -/
def listDot (as bs : List M) : M := (List.zipWith (· * ·) as bs).sum

@[simp] theorem listDot_nil_left (bs : List M) : listDot [] bs = 0 := by simp [listDot]

@[simp] theorem listDot_nil_right (as : List M) : listDot as [] = 0 := by simp [listDot]

@[simp] theorem listDot_cons (a b : M) (as bs : List M) :
    listDot (a :: as) (b :: bs) = a * b + listDot as bs := by simp [listDot]

theorem listDot_map {N : Type} [CommSemiring N] (φ : M →+* N) (as bs : List M) :
    listDot (as.map φ) (bs.map φ) = φ (listDot as bs) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih]

theorem listDot_comm (as bs : List M) : listDot as bs = listDot bs as := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih, mul_comm]

theorem listDot_append {as bs cs ds : List M} (h : as.length = cs.length) :
    listDot (as ++ bs) (cs ++ ds) = listDot as cs + listDot bs ds := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons c cs => simp at h
  | cons a as ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.cons_append, listDot_cons, ih (by simpa using h)]
      ring

/-- Against a list of length `m`, the dot product is a sum over `Fin m`, with `0` past the end
of the other list. -/
theorem listDot_eq_sum (as : List M) {m : ℕ} (bs : List M) (hb : bs.length = m) :
    listDot as bs = ∑ j : Fin m, as.getD j 0 * bs.getD j 0 := by
  induction bs generalizing as m with
  | nil =>
    subst hb
    simp
  | cons b bs ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨bs.length, by simp at hb; omega⟩
    cases as with
    | nil => simp
    | cons a as =>
      rw [listDot_cons, ih as (by simpa using hb), Fin.sum_univ_succ]
      simp

theorem getD_map_zero {N : Type} [CommSemiring N] (φ : M →+* N) (l : List M) (j : ℕ) :
    (l.map φ).getD j 0 = φ (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

theorem foldl_add_eq_sum {α : Type} (f : α → M) (l : List α) (acc : M) :
    l.foldl (fun s i => s + f i) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

/-- Hex's dot product as a finite sum. -/
theorem dotProduct_eq_sum {n : ℕ} (u v : Vector M n) :
    Vector.dotProduct u v = ∑ i : Fin n, u[i] * v[i] := by
  rw [Vector.dotProduct, foldl_add_eq_sum, zero_add, Fin.sum_univ_def]

theorem listDot_div {M : Type} [Field M] (as bs : List M) (c : M) :
    listDot as (bs.map (· / c)) = listDot as bs / c := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, listDot_cons, ih]
      ring

end Dot

section Rows

variable {F : Type} [Field F]

/-- Row `i` of the system against `xs`, over any field `k` that contains `C`: a row of `rows`, or
a coordinate of `xs`. -/
theorem system_row (k : Type) [Field k] [Algebra F k] (rows : List (List F)) {m : ℕ}
    {pre : List F} (hpre : pre.length ≤ m) (xs : List k) (hxs : xs.length = m)
    (i : Fin (rows.length + pre.length)) :
    ∑ j : Fin m, algebraMap F k ((systemMatrix rows m pre)[i][j]) * xs.getD j 0 =
      if h : i.val < rows.length then listDot ((rows[i.val]'h).map (algebraMap F k)) xs
      else xs.getD (i.val - rows.length) 0 := by
  simp only [systemMatrix, Hex.Matrix.getElem_ofFn]
  split_ifs with h
  · rw [listDot_eq_sum _ _ hxs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getD_map_zero]
  · rw [Finset.sum_eq_single ⟨i.val - rows.length, by omega⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun h' => hj (Fin.ext h')), map_zero, zero_mul]
    · simp

theorem systemRhs_entry (rows : List (List F)) (pre : List F)
    (i : Fin (rows.length + pre.length)) :
    (systemRhs rows pre)[i] =
      if i.val < rows.length then 0 else pre.getD (i.val - rows.length) 0 := by
  simp [systemRhs]

theorem listDot_subRow {k : Type} [Field k] (φ : F →+* k) (c : F) (r s : List F) (x : List k) :
    listDot ((subRow c r s).map φ) x = listDot (r.map φ) x - φ c * listDot (s.map φ) x := by
  induction s generalizing r x with
  | nil => cases r <;> simp [subRow]
  | cons b s ih =>
    cases x with
    | nil => simp
    | cons y x =>
      cases r with
      | nil =>
        simp only [subRow, List.map_cons, listDot_cons, ih, map_neg, map_mul, List.map_nil,
          listDot_nil_left]
        ring
      | cons a r =>
        simp only [subRow, List.map_cons, listDot_cons, ih, map_sub, map_mul]
        ring

variable [DecidableEq F]

/-- Reducing a row by rows that vanish at `x` keeps its value there. -/
theorem listDot_reduceRow {k : Type} [Field k] (φ : F →+* k) {E : List (ℕ × List F)} {x : List k}
    (hE : ∀ s ∈ E, listDot (s.2.map φ) x = 0) (r : List F) :
    listDot ((reduceRow E r).map φ) x = listDot (r.map φ) x := by
  unfold reduceRow
  induction E generalizing r with
  | nil => rfl
  | cons s E ih =>
    rw [List.foldl_cons, ih fun t ht => hE t (List.mem_cons_of_mem _ ht)]
    split
    · rfl
    · rw [listDot_subRow, hE s List.mem_cons_self, mul_zero, sub_zero]

theorem mem_of_mem_independentFrom {E : List (ℕ × List F)} {rows : List (List F)} {r : List F}
    (h : r ∈ independentFrom E rows) : r ∈ rows := by
  induction rows generalizing E with
  | nil => simp [independentFrom] at h
  | cons a rows ih =>
    unfold independentFrom at h
    dsimp only at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem independentFrom_zero {k : Type} [Field k] (φ : F →+* k) {E : List (ℕ × List F)}
    {rows : List (List F)} {x : List k} (hE : ∀ s ∈ E, listDot (s.2.map φ) x = 0)
    (h : ∀ r ∈ independentFrom E rows, listDot (r.map φ) x = 0) :
    ∀ r ∈ rows, listDot (r.map φ) x = 0 := by
  induction rows generalizing E with
  | nil => simp
  | cons a rows ih =>
    unfold independentFrom at h
    dsimp only at h
    split at h
    · rename_i hnone
      refine List.forall_mem_cons.mpr ⟨?_, ih hE h⟩
      rw [← listDot_reduceRow φ hE a]
      have hz : ∀ b ∈ (reduceRow E a).map φ, b = 0 := by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have := List.findIdx?_eq_none_iff.mp hnone c hc
        simp_all
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_zipWith, hz _ (List.getElem_mem _), zero_mul]
    · rename_i j _
      obtain ⟨ha, h⟩ := List.forall_mem_cons.mp h
      refine List.forall_mem_cons.mpr ⟨ha, ih (fun s hs => ?_) h⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact hE s hs
      · rw [List.mem_singleton.mp hs, List.map_map,
          show (φ ∘ fun b => b / (reduceRow E a).getD j 0) =
            (· / φ ((reduceRow E a).getD j 0)) ∘ φ from funext fun b => map_div₀ φ _ _,
          ← List.map_map, listDot_comm, listDot_div, listDot_comm, listDot_reduceRow φ hE, ha,
          zero_div]

/-- The independent rows vanish exactly where all rows do, over any field that contains `F`. -/
theorem independent_zero_iff {k : Type} [Field k] (φ : F →+* k) (rows : List (List F))
    (x : List k) :
    (∀ r ∈ independent rows, listDot (r.map φ) x = 0) ↔ ∀ r ∈ rows, listDot (r.map φ) x = 0 :=
  ⟨independentFrom_zero φ (by simp), fun h r hr => h r (mem_of_mem_independentFrom hr)⟩

/-- A solution of `solveRows` has the given first coordinates and satisfies the rows. -/
theorem solveRows_some {rows : List (List F)} {m : ℕ} {pre x : List F}
    (h : solveRows rows m pre = some x) (hpre : pre.length ≤ m) :
    x.length = m ∧ (∀ i < pre.length, x.getD i 0 = pre.getD i 0) ∧
      ∀ row ∈ rows, listDot row x = 0 := by
  have hid : ∀ r : List F, r.map (RingHom.id F) = r := by simp
  have hiff := independent_zero_iff (RingHom.id F) rows x
  simp only [hid] at hiff
  rw [← hiff]
  clear hiff
  unfold solveRows at h
  dsimp only at h
  generalize independent rows = rows at h ⊢
  split at h
  · rename_i s hs
    simp only [Option.some.injEq] at h
    subst h
    have hsol : systemMatrix rows m pre * s.1 = systemRhs rows pre :=
      (Hex.Matrix.solve?_spec _ _ s (by rw [Hex.Matrix.solve?, hs]; rfl)).1
    have hent : ∀ i : Fin (rows.length + pre.length),
        ∑ j : Fin m, algebraMap F F ((systemMatrix rows m pre)[i][j]) *
          s.1.toList.getD j 0 = (systemRhs rows pre)[i] := by
      intro i
      have h1 := congrArg (fun v => v[i]) hsol
      rw [Hex.Matrix.getElem_mulVec, dotProduct_eq_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Hex.Matrix.getElem_row, Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        Vector.getElem_toList]
      rfl
    refine ⟨by simp, fun i hi => ?_, fun row hrow => ?_⟩
    · have h1 := hent ⟨rows.length + i, by omega⟩
      rw [system_row _ rows hpre _ (by simp), systemRhs_entry] at h1
      simpa using h1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      have h1 := hent ⟨i, by omega⟩
      rw [system_row _ rows hpre _ (by simp), systemRhs_entry] at h1
      simpa [hi] using h1
  · exact absurd h (by simp)

/-- When `solveRows` fails, no `xs` over a field containing `C` has the given first coordinates
and satisfies the rows: the separating row of Hex's reduction rules it out. -/
theorem solveRows_none (k : Type) [Field k] [Algebra F k] {rows : List (List F)}
    {m : ℕ} {pre : List F} (h : solveRows rows m pre = none) (hpre : pre.length ≤ m)
    (xs : List k) (hxs : xs.length = m)
    (hx : ∀ i < pre.length, xs.getD i 0 = algebraMap F k (pre.getD i 0)) :
    ∃ row ∈ rows, listDot (row.map (algebraMap F k)) xs ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  rw [← independent_zero_iff (algebraMap F k) rows xs] at hall
  unfold solveRows at h
  dsimp only at h
  generalize independent rows = rows at h hall
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    obtain ⟨hyA, hyb⟩ := Hex.Matrix.solve_error _ _ y hy
    have heq : ∀ i : Fin (rows.length + pre.length),
        ∑ j : Fin m, algebraMap F k ((systemMatrix rows m pre)[i][j]) * xs.getD j 0 =
          algebraMap F k ((systemRhs rows pre)[i]) := by
      intro i
      rw [system_row k rows hpre xs hxs, systemRhs_entry]
      split_ifs with h1
      · rw [hall _ (List.getElem_mem _), map_zero]
      · exact hx _ (by omega)
    have hcol : ∀ j : Fin m,
        ∑ i : Fin (rows.length + pre.length), (systemMatrix rows m pre)[i][j] * y[i] = 0 := by
      intro j
      have h1 := congrArg (fun v => v[j]) hyA
      change (Hex.Matrix.transpose (systemMatrix rows m pre) * y)[j] = _ at h1
      rw [Hex.Matrix.getElem_mulVec, Hex.Matrix.row_transpose, dotProduct_eq_sum] at h1
      have h2 : ∑ i : Fin (rows.length + pre.length),
          (Hex.Matrix.col (systemMatrix rows m pre) j)[i] * y[i] = 0 := by
        rw [h1]
        simp
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Hex.Matrix.getElem_col]
    apply hyb
    apply (algebraMap F k).injective
    rw [map_zero, dotProduct_eq_sum, map_sum]
    calc ∑ i : Fin (rows.length + pre.length),
          algebraMap F k (y[i] * (systemRhs rows pre)[i])
        = ∑ i : Fin (rows.length + pre.length), ∑ j : Fin m, algebraMap F k
            ((systemMatrix rows m pre)[i][j] * y[i]) * xs.getD j 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ← heq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          ring
      _ = ∑ j : Fin m, algebraMap F k (∑ i : Fin (rows.length + pre.length),
            (systemMatrix rows m pre)[i][j] * y[i]) * xs.getD j 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hcol j, map_zero, zero_mul]

/-- A solution of `solveRows` with first coordinate `1` is `1 :: x.drop 1`. -/
theorem eq_one_cons {rows : List (List F)} {m : ℕ} {x : List F} (hm : 1 ≤ m)
    (h : solveRows rows m [1] = some x) : x = 1 :: x.drop 1 := by
  obtain ⟨hlen, hpre, -⟩ := solveRows_some h (by simpa using hm)
  obtain ⟨x0, xs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < x.length)
  have := hpre 0 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_zero] at this
  simp [this]

end Rows

section Exact

variable (k : Type) [Field k] [Algebra (K Γ 0) k]

/-- Every element of the model at height `0` is a constant. -/
theorem model_height_zero (y : Model k 0) : ∃ c : k, y = algebraMap k (Model k 0) c := by
  obtain ⟨a, b, -, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) y
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  rw [map_div₀, MvPolynomial.eq_C_of_isEmpty a, MvPolynomial.eq_C_of_isEmpty b,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  simp

section MatchRows

variable {k}

theorem listDot_unitRow {m l : ℕ} (hl : l < m) (xs : List k) (hxs : xs.length = m) :
    listDot ((unitRow m l).map (algebraMap (K Γ 0) k)) xs = xs.getD l 0 := by
  rw [listDot_eq_sum _ _ hxs, Finset.sum_eq_single ⟨l, hl⟩]
  · simp [unitRow, hl]
  · intro j _ hj
    have hj' : j.val ≠ l := fun h => hj (Fin.ext h)
    simp [unitRow, hj']
  · simp

theorem listDot_neg_left (u : List (K Γ 0)) (ds : List k) :
    listDot ((u.map (- ·)).map (algebraMap (K Γ 0) k)) ds =
      -listDot (u.map (algebraMap (K Γ 0) k)) ds := by
  induction u generalizing ds with
  | nil => simp
  | cons a u ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      simp only [List.map_cons, listDot_cons, ih, map_neg]
      ring

theorem listDot_matchRow {m l : ℕ} (hl : l < m) (cs ds : List k) (hcs : cs.length = m)
    (hds : ds.length = m) :
    listDot ((matchRow m l).map (algebraMap (K Γ 0) k)) (cs ++ ds) =
      cs.getD l 0 - ds.getD l 0 := by
  rw [matchRow, List.map_append, listDot_append (by simp [unitRow, hcs]), listDot_neg_left,
    listDot_unitRow hl _ hcs, listDot_unitRow hl _ hds]
  ring

end MatchRows

theorem K.val_ofBase (x : K Γ 0) : ∀ n,
    K.val k (n := n) (K.ofBase n x) = algebraMap k (Model k n) (algebraMap (K Γ 0) k x)
  | 0 => by
    exact K.val_height_zero k x
  | n + 1 => by rw [K.ofBase, K.val_lift, K.val_ofBase x n, liftModel_algebraMap_const]

/-- A constant of `K Γ 0` has derivative `0` at every height. -/
theorem K.der_ofBase {n : ℕ} (v : Fin n → K Γ n) (x : K Γ 0) : K.der v (K.ofBase n x)
    = 0 := by
  apply K.val_injective (K Γ 0)
  rw [K.val_der, K.val_ofBase, modelDer_const, map_zero]

variable {n : ℕ}

/-- The specification of `solve`: in the model, the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ`,
with `y` in `Model k n` and the constants `c` in `k`, are exactly `y = Σₗ dₗ hₗ` for the `(c, d)`
over `k` that satisfy the rows. -/
def Solution.Exact (v : Fin n → K Γ n) (f : K Γ n) (gs : List (K Γ n))
    (s : Solution Γ n) :
    Prop :=
  ∀ (y : Model k n) (cs : List k), cs.length = gs.length →
    (modelDer (fun i => K.val k (v i)) y + K.val k f * y =
        listDot (cs.map (algebraMap k (Model k n))) (gs.map (K.val k)) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        y = listDot (ds.map (algebraMap k (Model k n))) (s.basis.map (K.val k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K Γ 0) k)) (cs ++ ds) = 0)

/-- `Σₗ dₗ hₗ` in the model. -/
theorem Solution.val_value (s : Solution Γ n) (ds : List (K Γ 0)) :
    K.val k (s.value ds) = listDot ((ds.map (algebraMap (K Γ 0) k)).map
      (algebraMap k (Model k n))) (s.basis.map (K.val k)) := by
  unfold Solution.value
  generalize s.basis = hs
  induction ds generalizing hs with
  | nil => simp
  | cons d ds ih =>
    cases hs with
    | nil => simp
    | cons h hs =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, map_add, map_mul,
        K.val_ofBase, listDot_cons, ← ih]

end Exact

section Oracles

variable (k : Type) [Field k] [Algebra (K Γ 0) k] {n : ℕ}
  {solve : K Γ n → List (K Γ n) → Solution Γ n} {v : Fin n → K Γ n}

/-- The Risch equation derived from an exact `solve` is sound. -/
theorem rischOf_sound {f g y : K Γ n} (hs : (solve f [g]).Exact k v f [g])
    (h : rischOf solve f g = some y) : K.der v y + f * y = g := by
  unfold rischOf at h
  dsimp only at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hlen, -, hrows⟩ := solveRows_some hx (by simp)
    have hx1 := eq_one_cons (by omega) hx
    have hmod := (hs (K.val k ((solve f [g]).value (x.drop 1))) [1] rfl).mpr
      ⟨(x.drop 1).map (algebraMap (K Γ 0) k), by simp; omega, Solution.val_value k _ _,
        fun row hrow => by
          have h1 := hrows row hrow
          rw [hx1] at h1
          rw [show [(1 : k)] ++ (x.drop 1).map (algebraMap (K Γ 0) k) =
              (1 :: x.drop 1).map (algebraMap (K Γ 0) k) by simp, listDot_map, h1, map_zero]⟩
    apply K.val_injective k
    rw [map_add, map_mul, K.val_der, hmod]
    simp [listDot]
  · exact absurd h (by simp)

/-- The Risch equation derived from an exact `solve` is complete: `none` means no solution in the
model. -/
theorem rischOf_complete {f g : K Γ n} (hs : (solve f [g]).Exact k v f [g])
    (h : rischOf solve f g = none) :
    ∀ y : Model k n, modelDer (fun i => K.val k (v i)) y + K.val k f * y ≠ K.val k g := by
  intro y hy
  unfold rischOf at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i hx
    obtain ⟨ds, hds, -, hrows⟩ := (hs y [1] rfl).mp (by rw [hy]; simp [listDot])
    obtain ⟨row, hrow, hne⟩ := solveRows_none k hx (by simp) ((1 : k) :: ds)
      (by simp [hds]; omega) (fun i hi => by simp at hi; subst hi; simp)
    exact hne (hrows row hrow)

/-- Limited integration derived from an exact `solve` is sound. -/
theorem limitedIntegrateOf_sound {a w b c : K Γ n} (hs : (solve 0 [a, w]).Exact k v 0 [a, w])
    (h : limitedIntegrateOf solve a w = some (b, c)) :
    a = K.der v b + c * w ∧ K.der v c = 0 := by
  unfold limitedIntegrateOf at h
  dsimp only at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpre : ([1] : List (K Γ 0)).length ≤ 2 + (solve 0 [a, w]).basis.length := by
      rw [List.length_singleton]
      omega
    obtain ⟨hlen, -, hrows⟩ := solveRows_some hx hpre
    have hx1 := eq_one_cons (by omega) hx
    obtain ⟨x1, xs, hxs⟩ := List.exists_cons_of_length_pos (by simp; omega : 0 < (x.drop 1).length)
    have hd2 : x.drop 2 = xs := by
      have := congrArg (List.drop 1) hxs
      simpa [List.drop_drop] using this
    have hx2 : x = 1 :: x1 :: x.drop 2 := by
      rw [hd2, ← hxs]
      exact hx1
    have hget : x.getD 1 0 = x1 := by rw [hx2]; rfl
    have hmod := (hs (K.val k ((solve 0 [a, w]).value (x.drop 2)))
      [1, algebraMap (K Γ 0) k x1] rfl).mpr
      ⟨(x.drop 2).map (algebraMap (K Γ 0) k), by simp; omega, Solution.val_value k _ _,
        fun row hrow => by
          have h1 := hrows row hrow
          rw [hx2] at h1
          rw [show [(1 : k), algebraMap (K Γ 0) k x1] ++ (x.drop 2).map (algebraMap (K Γ 0) k) =
              (1 :: x1 :: x.drop 2).map (algebraMap (K Γ 0) k) by simp, listDot_map, h1,
            map_zero]⟩
    refine ⟨?_, K.der_ofBase v _⟩
    apply K.val_injective k
    rw [map_zero, zero_mul, add_zero] at hmod
    simp only [listDot, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.sum_cons, List.sum_nil, map_one, one_mul, add_zero] at hmod
    rw [map_add, map_mul, K.val_der, hmod, hget, K.val_ofBase, map_neg, map_neg]
    ring
  · exact absurd h (by simp)

/-- Limited integration derived from an exact `solve` is complete when the constants of the model
are `k`: `none` means no solution in the model. -/
theorem limitedIntegrateOf_complete {a w : K Γ n}
    (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    (hs : (solve 0 [a, w]).Exact k v 0 [a, w]) (h : limitedIntegrateOf solve a w = none) :
    ∀ b c : Model k n, modelDer (fun i => K.val k (v i)) c = 0 →
      K.val k a ≠ modelDer (fun i => K.val k (v i)) b + c * K.val k w := by
  intro b c hc hab
  obtain ⟨c₀, rfl⟩ := hk0 c hc
  unfold limitedIntegrateOf at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i hx
    obtain ⟨ds, hds, -, hrows⟩ := (hs b [1, -c₀] rfl).mp (by
      rw [map_zero, zero_mul, add_zero]
      simp only [listDot, List.map_cons, List.map_nil, List.zipWith_cons_cons,
        List.zipWith_nil_left, List.sum_cons, List.sum_nil, map_one, one_mul, add_zero, map_neg]
      rw [hab]
      ring)
    have hpre : ([1] : List (K Γ 0)).length ≤ 2 + (solve 0 [a, w]).basis.length := by
      rw [List.length_singleton]
      omega
    obtain ⟨row, hrow, hne⟩ := solveRows_none k hx hpre ((1 : k) :: (-c₀) :: ds)
      (by simp [hds]; omega) (fun i hi => by simp at hi; subst hi; simp)
    exact hne (hrows row hrow)

end Oracles

section Base

variable (k : Type) [Field k] [Algebra (K Γ 0) k]

/-- `solve` at the constants is exact. -/
theorem solveBase_exact (v : Fin 0 → K Γ 0) (f : K Γ 0) (gs : List (K Γ 0)) :
    (solveBase f gs).Exact k v f gs := by
  intro y cs hcs
  rw [modelDer_height_zero, zero_add]
  have hgs : gs.map (K.val k (n := 0)) =
      (gs.map (algebraMap (K Γ 0) k)).map (algebraMap k (Model k 0)) := by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => K.val_height_zero k g
  have hrhs : listDot (cs.map (algebraMap k (Model k 0))) (gs.map (K.val k (n := 0))) =
      algebraMap k (Model k 0) (listDot cs (gs.map (algebraMap (K Γ 0) k))) := by
    rw [hgs, listDot_map]
  unfold solveBase
  split_ifs with hf
  · have hf0 : f = 0 := by simpa using hf
    subst hf0
    rw [map_zero, zero_mul, hrhs]
    constructor
    · intro h0
      obtain ⟨y₀, rfl⟩ := model_height_zero k y
      refine ⟨[y₀], rfl, by simp [listDot, K.val_height_zero], fun row hrow => ?_⟩
      simp only [List.mem_singleton] at hrow
      subst hrow
      rw [List.map_append, listDot_append (by simp [hcs]), listDot_comm]
      have h1 := (algebraMap k (Model k 0)).injective (h0.symm.trans (map_zero _).symm)
      simp [h1]
    · rintro ⟨ds, hds, -, hrows⟩
      have h1 := hrows _ (List.mem_singleton_self _)
      rw [List.map_append, listDot_append (by simp [hcs]), listDot_comm] at h1
      obtain ⟨d, rfl⟩ : ∃ d, ds = [d] := List.length_eq_one_iff.mp hds
      simp only [List.map_cons, List.map_nil, map_zero, listDot_cons, zero_mul, listDot_nil_left,
        add_zero] at h1
      rw [h1, map_zero]
  · have hf0 : f ≠ 0 := by simpa using hf
    have hvf : K.val k (n := 0) f ≠ 0 := (map_ne_zero _).mpr hf0
    have hbasis : (gs.map (· / f)).map (K.val k (n := 0)) = (gs.map (K.val k (n := 0))).map
        (· / K.val k (n := 0) f) := by
      simp [Function.comp_def]
    constructor
    · intro hy
      refine ⟨cs, by simp [hcs], ?_, fun row hrow => ?_⟩
      · rw [hbasis, listDot_div, ← hy]
        field_simp
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hrow
        rw [List.mem_range] at hl
        rw [listDot_matchRow hl cs cs hcs hcs, sub_self]
    · rintro ⟨ds, hds, hyd, hrows⟩
      have hds' : ds.length = gs.length := by simpa using hds
      have heq : ds = cs := by
        refine List.ext_getElem (by omega) fun l h1 h2 => ?_
        have h3 := hrows _ (List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩)
        rw [listDot_matchRow (by omega) cs ds hcs hds', sub_eq_zero] at h3
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h3
        exact h3.symm
      subst heq
      rw [hyd, hbasis, listDot_div]
      field_simp

end Base

section Const

open Polynomial

variable (k : Type) [Field k] [Algebra (K Γ 0) k]

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem listDot_map_zero {M A : Type} [CommSemiring M] (as : List M) (bs : List A) :
    listDot as (bs.map fun _ => (0 : M)) = 0 := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp only [List.map_cons, listDot_cons, mul_zero, zero_add, ih]

theorem listDot_div' {M A : Type} [Field M] (as : List M) (bs : List A) (f : A → M) (c : M) :
    listDot as (bs.map fun b => f b / c) = listDot as (bs.map f) / c := by
  have h : bs.map (fun b => f b / c) = (bs.map f).map (· / c) := by
    rw [List.map_map]
    rfl
  rw [h, listDot_div]

theorem coeff_listDot_C {n : ℕ} (cs : List k) (ps : List (Model k n)[X]) (i : ℕ) :
    (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps).coeff i =
      listDot (cs.map (algebraMap k (Model k n))) (ps.map (·.coeff i)) := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => simp
    | cons p ps => simp [ih, coeff_C_mul]

/-- Each row of `constRows` has one entry per element. -/
theorem constRows_length : ∀ (n : ℕ) (as : List (K Γ n)),
    ∀ row ∈ constRows n as, row.length = as.length
  | 0, as, row, h => by
    rw [constRows, List.mem_singleton] at h
    rw [h]
  | n + 1, as, row, h => by
    simp only [constRows, List.mem_flatMap, List.mem_range] at h
    obtain ⟨i, -, hrow⟩ := h
    rw [constRows_length n _ row hrow]
    simp

/-- Constant systems are exact: `Σⱼ cⱼ aⱼ = 0` in the model, with constants `cⱼ` in `k`, exactly
when the rows of `constRows` vanish at `c`. -/
theorem constRows_spec : ∀ (n : ℕ) (as : List (K Γ n)) (cs : List k),
    cs.length = as.length →
    (listDot (cs.map (algebraMap k (Model k n))) (as.map (K.val k)) = 0 ↔
      ∀ row ∈ constRows n as, listDot (row.map (algebraMap (K Γ 0) k)) cs = 0)
  | 0, as, cs, _ => by
    have hval : as.map (K.val k (n := 0)) =
        (as.map (algebraMap (K Γ 0) k)).map (algebraMap k (Model k 0)) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => K.val_height_zero k a
    rw [hval, listDot_map, map_eq_zero_iff _ (algebraMap k (Model k 0)).injective,
      constRows]
    simp [listDot_comm]
  | n + 1, as, cs, hcs => by
    obtain ⟨L, hL⟩ : ∃ L : DensePoly (K Γ n),
        L = ((as.map (K.split (n := n))).map (·.2)).foldr (· * ·) 1 := ⟨_, rfl⟩
    obtain ⟨ps, hps⟩ : ∃ ps : List (DensePoly (K Γ n)),
        ps = (as.map (K.split (n := n))).map fun p => p.1 * (L / p.2) := ⟨_, rfl⟩
    have hrows : constRows (n + 1) as =
        (List.range ((ps.map (·.size)).foldr max 0)).flatMap
          fun i => constRows n (ps.map (·.coeff i)) := by
      rw [constRows, hps, hL]
    rw [hrows]
    have hprod : ∀ l : List (DensePoly (K Γ n)), toPolynomial (l.foldr (· * ·) 1) =
        (l.map toPolynomial).prod := by
      intro l
      induction l with
      | nil => simp [toPolynomial_one]
      | cons a l ih => simp [toPolynomial_mul, ih]
    have hdvd : ∀ a ∈ as, toPolynomial (K.split a).2 ∣ toPolynomial L := by
      intro a ha
      rw [hL, hprod]
      exact List.dvd_prod (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨a, ha, rfl⟩, rfl⟩, rfl⟩)
    have hL0 : toPolynomial L ≠ 0 := by
      rw [hL, hprod]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨_, h1, h2⟩ := List.mem_map.mp h0
      obtain ⟨_, h3, rfl⟩ := List.mem_map.mp h1
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp h3
      exact (K.split_snd_monic a).ne_zero h2
    have hpL : polyVal k L ≠ 0 := Polynomial.map_ne_zero hL0
    have hval : as.map (K.val k) = ps.map fun P =>
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k P) /
          algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k L) := by
      rw [hps, List.map_map, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have hD0 := (K.split_snd_monic a).ne_zero
      obtain ⟨e, he⟩ := hdvd a ha
      have hq : toPolynomial (L / (K.split a).2) = e := by
        have h1 : toPolynomial (L / (K.split a).2) =
            toPolynomial L / toPolynomial (K.split a).2 :=
          Bridge.toPolynomial_div_of_dvd (fun h0 => hD0 (by rw [h0, toPolynomial_zero]))
            ⟨e, he⟩
        rw [h1, he, mul_div_cancel_left₀ _ hD0]
      have hLe : polyVal k L = polyVal k (K.split a).2 * polyVal k (L / (K.split a).2) := by
        rw [← polyVal_mul]
        unfold polyVal
        rw [toPolynomial_mul, hq, ← he]
      have he0 : algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (L / (K.split a).2)) ≠
          0 := by
        refine algebraMap_ne_zero fun h0 => hpL ?_
        rw [hLe, h0, mul_zero]
      have hD0' : algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (K.split a).2) ≠ 0 :=
        algebraMap_ne_zero (Polynomial.map_ne_zero hD0)
      simp only [Function.comp_apply]
      conv_lhs => rw [← K.join_split a]
      rw [K.join, map_div₀, K.val_evalGen_polyVal, K.val_evalGen_polyVal, polyVal_mul, hLe,
        map_mul, map_mul]
      field_simp
    have hcs' : cs.map (algebraMap k (Model k (n + 1))) =
        (cs.map fun c => C (algebraMap k (Model k n) c)).map
          (algebraMap (Model k n)[X] (Model k (n + 1))) := by
      rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply]
      rw [algebraMap_step, stepEmbed_C, liftModel_algebraMap_const]
    have hmapP : (ps.map fun P => algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k P)) =
        (ps.map (polyVal k)).map (algebraMap (Model k n)[X] (Model k (n + 1))) := by
      rw [List.map_map]
      rfl
    have hpslen : ps.length = as.length := by simp [hps]
    have hcoef : ∀ i, (ps.map (polyVal k)).map (·.coeff i) = (ps.map (·.coeff i)).map (K.val k) :=
      fun i => by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun P _ => coeff_polyVal k P i
    rw [hval, listDot_div', hcs', hmapP, listDot_map, div_eq_zero_iff,
      or_iff_left (algebraMap_ne_zero hpL),
      map_eq_zero_iff _ (IsFractionRing.injective (Model k n)[X] (Model k (n + 1)))]
    constructor
    · intro h row hrow
      simp only [List.mem_flatMap, List.mem_range] at hrow
      obtain ⟨i, -, hrow⟩ := hrow
      have h1 := congrArg (·.coeff i) h
      simp only [coeff_listDot_C, coeff_zero, hcoef] at h1
      exact (constRows_spec n _ cs (by simp [hcs, hpslen])).mp h1 row hrow
    · intro h
      ext i
      rw [coeff_listDot_C, coeff_zero, hcoef]
      by_cases hi : i < (ps.map (·.size)).foldr max 0
      · refine (constRows_spec n _ cs (by simp [hcs, hpslen])).mpr fun row hrow => h row ?_
        simp only [List.mem_flatMap, List.mem_range]
        exact ⟨i, hi, hrow⟩
      · have hz : (ps.map (·.coeff i)).map (K.val k) = ps.map fun _ => 0 := by
          rw [List.map_map]
          refine List.map_congr_left fun P hP => ?_
          simp only [Function.comp_apply]
          rw [DensePoly.coeff_eq_zero_of_size_le P (by
            have := le_foldr_max (List.mem_map_of_mem (f := (·.size)) hP)
            omega)]
          exact map_zero _
        rw [hz, listDot_map_zero]

end Const

section RatRows

open Polynomial

/-- Each row of `ratRows` has one entry per constant. -/
theorem ratRows_length (cs : List (K Γ 0)) : ∀ r ∈ ratRows cs, r.length = cs.length := by
  intro r hr
  obtain ⟨k, -, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
  simpa using constRows_length _ _ row hrow

/-- **The rational relations of the constants.** A rational vector satisfies the rows of `ratRows`
exactly when its combination of the constants is `0`. -/
theorem ratRows_iff (cs : List (K Γ 0)) (q : List ℚ) (hq : q.length = cs.length) :
    (∀ r ∈ ratRows cs, rowValue r q = 0) ↔
      (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c) q cs).sum = 0 := by
  let _ : Algebra (K (.free 0) 0) ℚ := K.toRatHom.toAlgebra
  have e : K.toRat = algebraMap (K (.free 0) 0) ℚ := funext K.toRat_eq_hom
  have hq' : List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c) q cs =
      List.zipWith (· * ·) cs (q.map fun a : ℚ => (a : K Γ 0)) := by
    rw [List.zipWith_map_right, List.zipWith_comm]
    simp only [mul_comm]
  rw [hq', ← K.coords_rows_iff]
  simp only [ratRows, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
  refine forall₂_congr fun k _ => ?_
  rw [List.map_map, ← map_eq_zero_iff (K.val ℚ) (K.val_injective ℚ), map_list_sum,
    List.map_zipWith, e]
  refine ((constRows_spec ℚ Γ.m (cs.map fun c => c.coords.coeff k) q (by simpa using hq)).symm.trans
    (Eq.to_iff (congrArg (· = 0) ?_)))
  rw [listDot_comm]
  simp only [listDot, List.map_map, Function.comp_def, map_ratCast, map_mul, eq_ratCast,
    List.zipWith_map_left, List.zipWith_map_right]

/-- The rows describe the rational relations among the constants in any field of characteristic
zero that contains them. -/
theorem ratRows_iff_field {k : Type} [Field k] [CharZero k] (f : K Γ 0 →+* k)
    (cs : List (K Γ 0)) (q : List ℚ) (hq : q.length = cs.length) :
    (∀ r ∈ ratRows cs, rowValue r q = 0) ↔
      (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : k) * f c) q cs).sum = 0 := by
  rw [ratRows_iff cs q hq, ← map_eq_zero_iff f f.injective, map_list_sum, List.map_zipWith]
  simp only [map_mul, map_ratCast]

/-- `natValue` finds every natural number. -/
theorem natValue_natCast (m : ℕ) : natValue (m : K Γ 0) = some m := by
  have hrel : ∀ q0 q1 : ℚ, (∀ r ∈ ratRows [(m : K Γ 0), 1],
      rowValue r [q0, q1] = 0) ↔ (q0 : K Γ 0) * m + (q1 : K Γ 0) = 0 := fun q0 q1 => by
    rw [ratRows_iff_field (RingHom.id (K Γ 0)) [(m : K Γ 0), 1] [q0, q1] rfl]
    simp
  have h1 := (hrel 1 (-m)).mpr (by push_cast; ring)
  have h0 : ¬ ∀ r ∈ ratRows [(m : K Γ 0), 1], rowValue r [0, 1] = 0 := by
    rw [hrel]
    simp
  have hlen : ∀ r ∈ ratRows [(m : K Γ 0), 1], r.length = 2 := fun r hr =>
    ratRows_length _ r hr
  have hval : ∀ r ∈ ratRows [(m : K Γ 0), 1], ∀ q0 q1 : ℚ,
      rowValue r [q0, q1] = r.getD 0 0 * q0 + r.getD 1 0 * q1 := fun r hr q0 q1 => by
    obtain ⟨r0, r1, rfl⟩ := List.length_eq_two.mp (hlen r hr)
    simp [rowValue]
  unfold natValue
  split
  · rename_i hnone
    refine absurd (fun r hr => ?_) h0
    have hr1 : r.getD 1 0 = 0 := by
      have := List.find?_eq_none.mp hnone r hr
      simpa using this
    rw [hval r hr, hr1]
    simp
  · rename_i r hfind
    have hr := List.mem_of_find?_eq_some hfind
    have hr1 : r.getD 1 0 ≠ 0 := by simpa using List.find?_some hfind
    have hm := h1 r hr
    rw [hval r hr] at hm
    have hq : r.getD 0 0 / r.getD 1 0 = m := by
      field_simp
      linear_combination hm
    dsimp only
    rw [hq, Rat.num_natCast, Int.toNat_natCast]
    simp

/-- A natural number `x` is a root of `Σⱼ cⱼ zʲ` exactly when `(xʲ)ⱼ` satisfies the rows. -/
theorem rows_powers_iff (cs : List (K Γ 0)) (x : ℕ) :
    (∀ r ∈ ratRows cs, rowValue r (powers (x : ℚ) cs.length) = 0) ↔
      evalList cs (x : K Γ 0) = 0 := by
  rw [ratRows_iff cs _ (length_powers _ _), ← sum_zipWith_powers,
    ← List.zipWith_map_left (f := fun a : ℚ => (a : K Γ 0)) (g := fun a c => a * c),
    List.zipWith_comm]
  have e : (powers (x : ℚ) cs.length).map (fun a : ℚ => (a : K Γ 0)) =
      powers (x : K Γ 0) cs.length := by
    simpa using map_powers (Rat.castHom (K Γ 0)) (x : ℚ) cs.length
  simp only [e, mul_comm]

/-- `natRoots` finds exactly the natural roots of a nonzero `Σⱼ cⱼ zʲ` over `C`. -/
theorem natRoots_mem {cs : List (K Γ 0)} (hcs : listPoly cs ≠ 0) (m : ℕ) :
    m ∈ natRoots cs ↔ evalList cs (m : K Γ 0) = 0 := by
  unfold natRoots
  split
  · rename_i hnone
    exfalso
    refine hcs (eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : K Γ 0))
      Nat.cast_injective fun x => ?_
    simp only [Set.mem_ofPred_eq, IsRoot, eval_listPoly]
    refine (rows_powers_iff cs x).mp fun r hr => rowValue_of_forall_zero ?_ _
    simpa using List.find?_eq_none.mp hnone r hr
  · rename_i q hfind
    rw [List.mem_filter, beq_iff_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hq := List.mem_of_find?_eq_some hfind
    have hq1 := List.find?_some hfind
    have hq0 : listPoly q ≠ 0 := listPoly_ne_zero_of_any hq1
    have hqd : Hex.DensePoly.ofCoeffs q.toArray ≠ 0 := fun h0 => hq0 (by
      rw [← toPolynomial_ofCoeffs_toArray, h0]
      exact toPolynomial_zero)
    rw [natRootsQ_mem hqd, toPolynomial_ofCoeffs_toArray, eval_listPoly,
      ← sum_zipWith_powers, ratRows_length cs q hq]
    exact (rows_powers_iff cs m).mpr h q hq

end RatRows

section ConstValue

variable {n : ℕ}

/-- The rows of `x₀ c + x₁ = 0`, read over `C` itself. -/
theorem constRows_value (c : K Γ n) (x : List (K Γ 0)) (hx : x.length = 2) :
    (∀ row ∈ constRows n [c, 1], listDot row x = 0) ↔
      algebraMap (K Γ 0) (Model (K Γ 0) n) (x.getD 0 0) * K.val (K Γ 0) c +
        algebraMap (K Γ 0) (Model (K Γ 0) n) (x.getD 1 0) = 0 := by
  have h := constRows_spec (K Γ 0) n [c, 1] x (by simp [hx])
  simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at h
  rw [← h]
  obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp hx
  simp

theorem K.ofBase_injective : Function.Injective (K.ofBase (Γ := Γ) n) := by
  intro a b h
  have h1 := congrArg (K.val (K Γ 0) (n := n)) h
  rw [K.val_ofBase, K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply] at h1
  exact (algebraMap (K Γ 0) (Model (K Γ 0) n)).injective h1

/-- An answer of `constValue` is the constant. -/
theorem constValue_some {c : K Γ n} {y : K Γ 0} (h : constValue c = some y) :
    K.ofBase n y = c := by
  unfold constValue at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hlen, hpre, hrows⟩ := solveRows_some hx (by simp)
    have h0 : x.getD 0 0 = 1 := by simpa using hpre 0 (by simp)
    have hv := (constRows_value c x hlen).mp hrows
    rw [h0, map_one, one_mul] at hv
    apply K.val_injective (K Γ 0)
    rw [K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply, map_neg]
    linear_combination -hv
  · exact absurd h (by simp)

/-- `constValue` finds every constant of `C`. -/
theorem constValue_ofBase (y : K Γ 0) : constValue (K.ofBase n y) = some y := by
  have hrows : ∀ row ∈ constRows n [K.ofBase n y, 1], listDot row
      [1, -y] = 0 :=
    (constRows_value _ [1, -y] rfl).mpr (by
      rw [K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply]
      simp)
  cases hx : solveRows (constRows n [K.ofBase n y, 1]) 2 [1] with
  | none =>
    obtain ⟨row, hrow, hne⟩ := solveRows_none (K Γ 0) hx (by simp) [1, -y] rfl (by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at hne
    exact absurd (hrows row hrow) hne
  | some x =>
    have h := constValue_some (c := K.ofBase n y) (y := -(x.getD 1 0)) (by
      simp only [constValue, hx])
    simp only [constValue, hx, K.ofBase_injective h]

end ConstValue

section NatRoots

variable {n : ℕ}

open Polynomial

/-- The coefficient list of `r` gives back `r`. -/
theorem listPoly_coeffs {N : ℕ} (r : DensePoly (K Γ N)) :
    listPoly ((List.range r.size).map r.coeff) = toPolynomial r := by
  ext i
  rw [coeff_listPoly, coeff_toPolynomial]
  by_cases hi : i < r.size
  · simp [List.getD_eq_getElem?_getD, hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le r (by omega)]
    rfl

theorem listDot_of_forall_zero {M : Type} [CommSemiring M] {as : List M}
    (h : ∀ a ∈ as, a = 0) (bs : List M) : listDot as bs = 0 := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [listDot_cons, h a List.mem_cons_self, zero_mul, zero_add,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `r(x) = 0` exactly when the constants `xʲ` satisfy the rows of `Σⱼ xʲ rⱼ = 0`. -/
theorem constRows_powers_iff (r : DensePoly (K Γ n)) (x : ℕ) :
    (∀ row ∈ constRows n ((List.range r.size).map r.coeff),
        listDot row (powers (x : K Γ 0) ((List.range r.size).map r.coeff).length) = 0) ↔
      (toPolynomial r).eval (x : K Γ n) = 0 := by
  set rs := (List.range r.size).map r.coeff with hrs
  have h := constRows_spec (K Γ 0) n rs (powers (x : K Γ 0) rs.length)
    (length_powers _ _)
  simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at h
  rw [← h, map_powers, map_natCast, listDot_comm, listDot,
    show rs.length = (rs.map (K.val (K Γ 0) (n := n))).length from
        (List.length_map _).symm,
    sum_zipWith_powers, ← map_natCast (K.val (Γ := Γ) (K Γ 0) (n := n)), evalList_map,
    map_eq_zero_iff _ (K.val_injective _), ← eval_listPoly, hrs, listPoly_coeffs]

/-- `natRootsK` finds exactly the natural roots of a nonzero `r` over `K Γ n`. -/
theorem natRootsK_mem {r : DensePoly (K Γ n)} (hr : r ≠ 0) (m : ℕ) :
    m ∈ natRootsK r ↔ (toPolynomial r).eval (m : K Γ n) = 0 := by
  unfold natRootsK
  split
  · rename_i hnone
    exfalso
    have hT : toPolynomial r ≠ 0 := fun h0 =>
      hr (Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm))
    refine hT (eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : K Γ n))
      Nat.cast_injective fun x => ?_
    simp only [Set.mem_ofPred_eq, IsRoot]
    refine (constRows_powers_iff r x).mp fun row hrow => listDot_of_forall_zero ?_ _
    simpa using List.find?_eq_none.mp hnone row hrow
  · rename_i row hfind
    rw [List.mem_filter, beq_iff_eq, ← DensePoly.eval_eq_evalImpl, ← eval_toPolynomial]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hrow := List.mem_of_find?_eq_some hfind
    have hrow1 := List.find?_some hfind
    have hrow0 : listPoly row ≠ 0 := listPoly_ne_zero_of_any hrow1
    rw [natRoots_mem hrow0, ← sum_zipWith_powers, constRows_length n _ row hrow]
    exact (constRows_powers_iff r m).mpr h row hrow

end NatRoots

end SolvePart

/-! Elimination is exact on integer solutions, and `logRelations` at the constants finds the
unique integral solution.

* `eliminate` reads the rows at `(1, λ)` as Hex's system `A λ = r`. Every rational solution is
  `λ₀ + N μ` by Hex's `solve?_spec`. Hex's particular solution vanishes at the free coordinates of
  the reduced echelon form and its nullspace basis is the identity there, so `μ` is the part of
  `λ` at the free coordinates, and it is integral when `λ` is.
* A nonzero basis vector times a common denominator moves an integer solution to another one, so
  a unique integer solution leaves no basis.
* At the constants, `logRelationsBase` is the unique integer solution of `b + Σⱼ λⱼ wⱼ = 0`, by
  the law of `ratRows`, `ratRows_iff`. -/

section LogRelationsPart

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

theorem independent_rowValue (rows : List (List ℚ)) (x : List ℚ) :
    (∀ r ∈ independent rows, rowValue r x = 0) ↔ ∀ r ∈ rows, rowValue r x = 0 := by
  have h := independent_zero_iff (RingHom.id ℚ) rows x
  simp only [RingHom.coe_id, List.map_id] at h
  exact h

/-- The system of `eliminate` holds at `x` exactly when every row vanishes at `(1, x)`. -/
theorem elim_system (rows : List (List ℚ)) {m : ℕ} (x : Vector ℚ m) :
    elimMatrix (independent rows) m * x = elimRhs (independent rows) ↔
      ∀ r ∈ rows, rowValue r (1 :: x.toList) = 0 := by
  rw [← independent_rowValue]
  generalize independent rows = rows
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
    elimMatrix (independent rows) m * x = 0 ↔ ∀ r ∈ rows, rowValue r (0 :: x.toList) = 0 := by
  rw [← independent_rowValue]
  generalize independent rows = rows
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
    ∃ s : Hex.Matrix.SolveData (elimMatrix (independent rows) m),
      Hex.Matrix.solve (elimMatrix (independent rows) m) (elimRhs (independent rows)) = .ok s ∧
      e = ⟨s.1.toList, (List.finRange _).map fun l => (Hex.Matrix.col s.2 l).toList⟩ := by
  unfold eliminate at h
  dsimp only at h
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
  have hμ' : μ.length = m - Hex.Matrix.rowReduce_rank (elimMatrix (independent rows) m) := by
    simpa using hμ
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
  have h₁' : μ₁.length = m - Hex.Matrix.rowReduce_rank (elimMatrix (independent rows) m) := by
    simpa using h₁
  have h₂' : μ₂.length = m - Hex.Matrix.rowReduce_rank (elimMatrix (independent rows) m) := by
    simpa using h₂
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
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    let xv : Vector ℚ m := ⟨x.toArray, by simpa using hx⟩
    have hxv : xv.toList = x := by simp [xv]
    rw [← hxv] at hrows
    have hnone : Hex.Matrix.solve? (elimMatrix (independent rows) m)
        (elimRhs (independent rows)) = none := by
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

variable (k : Type) [Field k] [Algebra (K Γ 0) k]

/-- At a rational vector `q`, the rows over `ℚ` of rows over `C` hold exactly when the rows over
`C` vanish at `q` in `k`. -/
theorem qRows_iff (rows : List (List (K Γ 0))) (q : List ℚ)
    (hq : ∀ r ∈ rows, r.length = q.length) :
    (∀ ρ ∈ qRows rows, rowValue ρ q = 0) ↔
      ∀ r ∈ rows, listDot (r.map (algebraMap (K Γ 0) k))
        (q.map fun a : ℚ => algebraMap (K Γ 0) k (a : K Γ 0)) = 0 := by
  have hone : ∀ r ∈ rows, ((∀ ρ ∈ ratRows r, rowValue ρ q = 0) ↔
      listDot (r.map (algebraMap (K Γ 0) k))
        (q.map fun a : ℚ => algebraMap (K Γ 0) k (a : K Γ 0)) = 0) := by
    intro r hr
    rw [ratRows_iff_field (RingHom.id (K Γ 0)) r q (hq r hr).symm]
    have e : listDot (r.map (algebraMap (K Γ 0) k))
        (q.map fun a : ℚ => algebraMap (K Γ 0) k (a : K Γ 0)) =
        algebraMap (K Γ 0) k (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) *
          (RingHom.id (K Γ 0)) c) q r).sum := by
      have hq' : (q.map fun a : ℚ => algebraMap (K Γ 0) k (a : K Γ 0)) =
          (q.map fun a : ℚ => (a : K Γ 0)).map (algebraMap (K Γ 0) k) := by
        rw [List.map_map]
        rfl
      rw [listDot_comm, hq', listDot_map, listDot, List.zipWith_map_left]
      rfl
    rw [e, map_eq_zero_iff _ (algebraMap (K Γ 0) k).injective]
  simp only [qRows, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h r hr
    exact (hone r hr).mp fun ρ hρ => h ρ r hr hρ
  · intro h ρ r hr hρ
    exact (hone r hr).mpr (h r hr) ρ hρ

end QRows

section Base

variable {n : ℕ}

/-- `Σⱼ zⱼ xⱼ` for integers `zⱼ`. -/
def intDot (zs : List ℤ) (xs : List (K Γ n)) : K Γ n :=
  (List.zipWith (fun (a : ℤ) c => (a : K Γ n) * c) zs xs).sum

/-- The rows of `b + Σⱼ λⱼ wⱼ` hold at `(1, λ)` exactly when it vanishes. -/
theorem rows_base (p : LogProblem Γ 0) {ms : List ℤ} (hms : ms.length = p.ws.length) :
    (∀ r ∈ ratRows (p.b :: p.ws), rowValue r (1 :: ms.map fun a : ℤ => (a : ℚ)) = 0)
      ↔ p.b + intDot ms p.ws = 0 := by
  rw [ratRows_iff (p.b :: p.ws) _ (by simp [hms]), List.zipWith_cons_cons, List.sum_cons,
    Rat.cast_one, one_mul, List.zipWith_map_left]
  simp only [Rat.cast_intCast, intDot]

/-- `logRelations` at the constants is the unique integer solution of `b + Σⱼ λⱼ wⱼ = 0`. -/
theorem logRelationsBase_iff (p : LogProblem Γ 0) (ls : List ℤ) :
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

variable {n : ℕ}

theorem ratDot_intCast (zs : List ℤ) (xs : List (K Γ n)) :
    ratDot (zs.map fun a : ℤ => (a : ℚ)) xs = intDot zs xs := by
  unfold ratDot intDot
  rw [List.zipWith_map_left]
  simp only [Rat.cast_intCast]

theorem getD_map_of_zero {α β : Type} [Zero β] (l : List α) (d : α) (f : α → β) (hf : f d = 0)
    (j : ℕ) : (l.map f).getD j 0 = f (l.getD j d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [hf]

/-- The substituted problem at `μ` is the problem at `λ₀ + Σₗ μₗ Nₗ`. -/
theorem subst_value {p : LogProblem Γ n} {e : Elim} (hp : e.point.length = p.ws.length)
    (μ : List ℚ) :
    (p.subst e).b + ratDot μ (p.subst e).ws = p.b + ratDot (e.combo μ) p.ws := by
  simp only [LogProblem.subst]
  rw [add_assoc]
  congr 1
  have hc : ∀ j ∈ Finset.range p.ws.length, (((e.combo μ).getD j 0 : ℚ) : K Γ n) =
      (e.point.getD j 0 : K Γ n) +
        ∑ l ∈ Finset.range e.basis.length,
          (μ.getD l 0 : K Γ n) * ((e.basis.getD l []).getD j 0) := by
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
theorem subst_back {rows : List (List ℚ)} {p : LogProblem Γ n} {e : Elim}
    (he : eliminate rows p.ws.length = some e) {μ ls : List ℤ} (hb : e.back μ = some ls) :
    (p.subst e).b + intDot μ (p.subst e).ws = p.b + intDot ls p.ws := by
  rw [← ratDot_intCast, ← ratDot_intCast, subst_value (eliminate_length he).1, back_some hb]

end Subst

section WellFormed

variable {n : ℕ}

/-- A well-formed problem: each `wⱼ` is a derivative plus `Σₖ cⱼₖ ℓₖ′/ℓₖ`, with each `ℓₖ ≠ 0`. -/
structure LogProblem.WellFormed (v : Fin n → K Γ n) (p : LogProblem Γ n)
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
theorem LogProblem.wellFormed_single (v : Fin n → K Γ n) (α : K Γ n)
    {w : K Γ n}
    (hw : ∃ u, K.der v u = w) : (⟨α, [w], [], [[]]⟩ : LogProblem Γ n).WellFormed v where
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
def K.ofBaseHom : (n : ℕ) → K Γ 0 →+* K Γ n
  | 0 => RingHom.id (K Γ 0)
  | n + 1 => K.liftHom.comp (K.ofBaseHom n)

theorem K.ofBaseHom_apply : ∀ (n : ℕ) (x : K Γ 0), K.ofBaseHom n x = K.ofBase n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [K.ofBaseHom, RingHom.comp_apply, K.ofBaseHom_apply n, K.liftHom_apply, K.ofBase]

/-- `Σₖ cₖ ℓₖ′/ℓₖ` as a sum over the indices of the `ℓₖ`. -/
theorem logCombo_eq_sum (v : Fin n → K Γ n) (cs : List (K Γ 0)) (ls : List (K Γ n)) :
    logCombo v cs ls = ∑ j ∈ Finset.range ls.length,
      K.ofBase n (cs.getD j 0) * (K.der v (ls.getD j 0) / ls.getD j 0) := by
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

/-- A rational constant is constant at every height. -/
theorem K.der_ratCast (v : Fin n → K Γ n) (q : ℚ) :
    K.der v (q : K Γ n) = 0 := by
  have h := map_ratCast (K.ofBaseHom (Γ := Γ) n) q
  rw [K.ofBaseHom_apply] at h
  rw [← h, K.der_ofBase]

/-- Rational combinations keep a problem well formed: `Σⱼ Nⱼ wⱼ` is the derivative of `Σⱼ Nⱼ uⱼ`
plus `Σₖ (Σⱼ Nⱼ cⱼₖ) ℓₖ′/ℓₖ`. -/
theorem LogProblem.WellFormed.subst {v : Fin n → K Γ n}
    {p : LogProblem Γ n}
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
    refine ⟨∑ l ∈ Finset.range p.ws.length, (N.getD l 0 : K Γ n) * U l, ?_⟩
    have hc : ∀ k < p.logs.length, K.ofBase n
        (((List.range p.logs.length).map fun k => ratDot N (p.coeffs.map (·.getD k 0))).getD k 0) =
        ∑ l ∈ Finset.range p.ws.length,
          (N.getD l 0 : K Γ n) * K.ofBase n ((p.coeffs.getD l []).getD k 0) := by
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

end LogRelationsPart

end SympyProofs.Calculus.RischExpLog
