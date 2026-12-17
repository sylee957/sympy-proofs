module

public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Monomial.Proof
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import SympyProofs.Calculus.RischExpLog.Squarefree.Proof

/-! What `solve` must answer, and the linear algebra over `C` that reads its answers.

* `Solution.Exact` is the specification of `solve`: in the model, the solutions `(y, c)` of
  `y′ + f y = Σⱼ cⱼ gⱼ`, with `y` in `Model k n` and `c` in `k`, are exactly `y = Σₗ dₗ hₗ` for the
  `(c, d)` over `k` that satisfy the rows.
* `solveRows` answers with certificates from Hex's row reduction. A solution satisfies the rows,
  and a failure comes with a combination of the rows that is `0` while its right side is not, so
  no solution exists over any field that contains `C`.
* The Risch equation and limited integration derived from an exact `solve` are sound and
  complete.
* `constRows` is exact: a combination of elements of `K (nc + n)` with constant coefficients in
  `k` vanishes in the model exactly when its rows do. So `natRootsK` finds exactly the natural
  roots of a nonzero polynomial over `K (nc + n)`. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial eval_toPolynomial toPolynomial toPolynomial_mul
  toPolynomial_one toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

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

end Dot

section Rows

variable {nc : ℕ}

/-- Row `i` of the system against `xs`, over any field `k` that contains `C`: a row of `rows`, or
a coordinate of `xs`. -/
theorem system_row (k : Type) [Field k] [Algebra (K nc) k] (rows : List (List (K nc))) {m : ℕ}
    {pre : List (K nc)} (hpre : pre.length ≤ m) (xs : List k) (hxs : xs.length = m)
    (i : Fin (rows.length + pre.length)) :
    ∑ j : Fin m, algebraMap (K nc) k ((systemMatrix rows m pre)[i][j]) * xs.getD j 0 =
      if h : i.val < rows.length then listDot ((rows[i.val]'h).map (algebraMap (K nc) k)) xs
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

theorem systemRhs_entry (rows : List (List (K nc))) (pre : List (K nc))
    (i : Fin (rows.length + pre.length)) :
    (systemRhs rows pre)[i] =
      if i.val < rows.length then 0 else pre.getD (i.val - rows.length) 0 := by
  simp [systemRhs]

/-- A solution of `solveRows` has the given first coordinates and satisfies the rows. -/
theorem solveRows_some {rows : List (List (K nc))} {m : ℕ} {pre x : List (K nc)}
    (h : solveRows rows m pre = some x) (hpre : pre.length ≤ m) :
    x.length = m ∧ (∀ i < pre.length, x.getD i 0 = pre.getD i 0) ∧
      ∀ row ∈ rows, listDot row x = 0 := by
  unfold solveRows at h
  split at h
  · rename_i s hs
    simp only [Option.some.injEq] at h
    subst h
    have hsol : systemMatrix rows m pre * s.1 = systemRhs rows pre :=
      (Hex.Matrix.solve?_spec _ _ s (by rw [Hex.Matrix.solve?, hs]; rfl)).1
    have hent : ∀ i : Fin (rows.length + pre.length),
        ∑ j : Fin m, algebraMap (K nc) (K nc) ((systemMatrix rows m pre)[i][j]) *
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
theorem solveRows_none (k : Type) [Field k] [Algebra (K nc) k] {rows : List (List (K nc))}
    {m : ℕ} {pre : List (K nc)} (h : solveRows rows m pre = none) (hpre : pre.length ≤ m)
    (xs : List k) (hxs : xs.length = m)
    (hx : ∀ i < pre.length, xs.getD i 0 = algebraMap (K nc) k (pre.getD i 0)) :
    ∃ row ∈ rows, listDot (row.map (algebraMap (K nc) k)) xs ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  unfold solveRows at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    obtain ⟨hyA, hyb⟩ := Hex.Matrix.solve_error _ _ y hy
    have heq : ∀ i : Fin (rows.length + pre.length),
        ∑ j : Fin m, algebraMap (K nc) k ((systemMatrix rows m pre)[i][j]) * xs.getD j 0 =
          algebraMap (K nc) k ((systemRhs rows pre)[i]) := by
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
    apply (algebraMap (K nc) k).injective
    rw [map_zero, dotProduct_eq_sum, map_sum]
    calc ∑ i : Fin (rows.length + pre.length),
          algebraMap (K nc) k (y[i] * (systemRhs rows pre)[i])
        = ∑ i : Fin (rows.length + pre.length), ∑ j : Fin m, algebraMap (K nc) k
            ((systemMatrix rows m pre)[i][j] * y[i]) * xs.getD j 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ← heq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]
          ring
      _ = ∑ j : Fin m, algebraMap (K nc) k (∑ i : Fin (rows.length + pre.length),
            (systemMatrix rows m pre)[i][j] * y[i]) * xs.getD j 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hcol j, map_zero, zero_mul]

/-- A solution of `solveRows` with first coordinate `1` is `1 :: x.drop 1`. -/
theorem eq_one_cons {rows : List (List (K nc))} {m : ℕ} {x : List (K nc)} (hm : 1 ≤ m)
    (h : solveRows rows m [1] = some x) : x = 1 :: x.drop 1 := by
  obtain ⟨hlen, hpre, -⟩ := solveRows_some h (by simpa using hm)
  obtain ⟨x0, xs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < x.length)
  have := hpre 0 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_zero] at this
  simp [this]

end Rows

section Exact

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

/-- Every element of the model at height `0` is a constant. -/
theorem model_height_zero (y : Model k 0) : ∃ c : k, y = algebraMap k (Model k 0) c := by
  obtain ⟨a, b, -, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) y
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  rw [map_div₀, MvPolynomial.eq_C_of_isEmpty a, MvPolynomial.eq_C_of_isEmpty b,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  simp

/-- A constant at the height of the constants is itself. -/
theorem K.ofBase_self (x : K nc) : K.ofBase nc x = x := by
  cases nc with
  | zero => simp [K.ofBase]
  | succ c => simp [K.ofBase]

/-- A constant one generator up is the lift of the constant below. -/
theorem K.ofBase_succ (x : K nc) (n : ℕ) :
    K.ofBase (nc + (n + 1)) x = K.lift (n := nc + n) (K.ofBase (nc + n) x) := by
  change K.ofBase (nc + n + 1) x = _
  simp only [K.ofBase.eq_2, show ¬ (nc + n + 1 = nc) by omega, ↓reduceIte]

section MatchRows

variable {k}

theorem listDot_unitRow {m l : ℕ} (hl : l < m) (xs : List k) (hxs : xs.length = m) :
    listDot ((unitRow (nc := nc) m l).map (algebraMap (K nc) k)) xs = xs.getD l 0 := by
  rw [listDot_eq_sum _ _ hxs, Finset.sum_eq_single ⟨l, hl⟩]
  · simp [unitRow, hl]
  · intro j _ hj
    have hj' : j.val ≠ l := fun h => hj (Fin.ext h)
    simp [unitRow, hj']
  · simp

theorem listDot_neg_left (u : List (K nc)) (ds : List k) :
    listDot ((u.map (- ·)).map (algebraMap (K nc) k)) ds =
      -listDot (u.map (algebraMap (K nc) k)) ds := by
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
    listDot ((matchRow (nc := nc) m l).map (algebraMap (K nc) k)) (cs ++ ds) =
      cs.getD l 0 - ds.getD l 0 := by
  rw [matchRow, List.map_append, listDot_append (by simp [unitRow, hcs]), listDot_neg_left,
    listDot_unitRow hl _ hcs, listDot_unitRow hl _ hds]
  ring

end MatchRows

variable [AlphaFits pα nc]

theorem K.val_ofBase (x : K nc) : ∀ n,
    K.val k (n := n) (K.ofBase (nc + n) x) = algebraMap k (Model k n) (algebraMap (K nc) k x)
  | 0 => by
    change K.val k (n := 0) (K.ofBase nc x) = _
    rw [K.ofBase_self]
    exact K.val_height_zero k x
  | n + 1 => by rw [K.ofBase_succ, K.val_lift, K.val_ofBase x n, liftModel_algebraMap_const]

/-- A constant of `K nc` has derivative `0` at every height. -/
theorem K.der_ofBase {n : ℕ} (v : Fin n → K (nc + n)) (x : K nc) : K.der v (K.ofBase (nc + n) x)
    = 0 := by
  apply K.val_injective (K nc)
  rw [K.val_der, K.val_ofBase, modelDer_const, map_zero]

variable {n : ℕ}

/-- The specification of `solve`: in the model, the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ`,
with `y` in `Model k n` and the constants `c` in `k`, are exactly `y = Σₗ dₗ hₗ` for the `(c, d)`
over `k` that satisfy the rows. -/
def Solution.Exact (v : Fin n → K (nc + n)) (f : K (nc + n)) (gs : List (K (nc + n)))
    (s : Solution nc (nc + n)) :
    Prop :=
  ∀ (y : Model k n) (cs : List k), cs.length = gs.length →
    (modelDer (fun i => K.val k (v i)) y + K.val k f * y =
        listDot (cs.map (algebraMap k (Model k n))) (gs.map (K.val k)) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        y = listDot (ds.map (algebraMap k (Model k n))) (s.basis.map (K.val k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K nc) k)) (cs ++ ds) = 0)

/-- `Σₗ dₗ hₗ` in the model. -/
theorem Solution.val_value (s : Solution nc (nc + n)) (ds : List (K nc)) :
    K.val k (s.value ds) = listDot ((ds.map (algebraMap (K nc) k)).map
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

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc] {n : ℕ}
  {solve : K (nc + n) → List (K (nc + n)) → Solution nc (nc + n)} {v : Fin n → K (nc + n)}

/-- The Risch equation derived from an exact `solve` is sound. -/
theorem rischOf_sound {f g y : K (nc + n)} (hs : (solve f [g]).Exact k v f [g])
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
      ⟨(x.drop 1).map (algebraMap (K nc) k), by simp; omega, Solution.val_value k _ _,
        fun row hrow => by
          have h1 := hrows row hrow
          rw [hx1] at h1
          rw [show [(1 : k)] ++ (x.drop 1).map (algebraMap (K nc) k) =
              (1 :: x.drop 1).map (algebraMap (K nc) k) by simp, listDot_map, h1, map_zero]⟩
    apply K.val_injective k
    rw [map_add, map_mul, K.val_der, hmod]
    simp [listDot]
  · exact absurd h (by simp)

/-- The Risch equation derived from an exact `solve` is complete: `none` means no solution in the
model. -/
theorem rischOf_complete {f g : K (nc + n)} (hs : (solve f [g]).Exact k v f [g])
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
theorem limitedIntegrateOf_sound {a w b c : K (nc + n)} (hs : (solve 0 [a, w]).Exact k v 0 [a, w])
    (h : limitedIntegrateOf solve a w = some (b, c)) :
    a = K.der v b + c * w ∧ K.der v c = 0 := by
  unfold limitedIntegrateOf at h
  dsimp only at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpre : ([1] : List (K nc)).length ≤ 2 + (solve 0 [a, w]).basis.length := by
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
      [1, algebraMap (K nc) k x1] rfl).mpr
      ⟨(x.drop 2).map (algebraMap (K nc) k), by simp; omega, Solution.val_value k _ _,
        fun row hrow => by
          have h1 := hrows row hrow
          rw [hx2] at h1
          rw [show [(1 : k), algebraMap (K nc) k x1] ++ (x.drop 2).map (algebraMap (K nc) k) =
              (1 :: x1 :: x.drop 2).map (algebraMap (K nc) k) by simp, listDot_map, h1,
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
theorem limitedIntegrateOf_complete {a w : K (nc + n)}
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
    have hpre : ([1] : List (K nc)).length ≤ 2 + (solve 0 [a, w]).basis.length := by
      rw [List.length_singleton]
      omega
    obtain ⟨row, hrow, hne⟩ := solveRows_none k hx hpre ((1 : k) :: (-c₀) :: ds)
      (by simp [hds]; omega) (fun i hi => by simp at hi; subst hi; simp)
    exact hne (hrows row hrow)

end Oracles

section Base

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]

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

/-- `solve` at the constants is exact. -/
theorem solveBase_exact (v : Fin 0 → K nc) (f : K nc) (gs : List (K nc)) :
    (solveBase f gs).Exact k v f gs := by
  intro y cs hcs
  rw [modelDer_height_zero, zero_add]
  have hgs : gs.map (K.val k (n := 0)) =
      (gs.map (algebraMap (K nc) k)).map (algebraMap k (Model k 0)) := by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => K.val_height_zero k g
  have hrhs : listDot (cs.map (algebraMap k (Model k 0))) (gs.map (K.val k (n := 0))) =
      algebraMap k (Model k 0) (listDot cs (gs.map (algebraMap (K nc) k))) := by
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

variable {nc : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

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

/-- At the height of the constants the constant system is its one row. -/
theorem constRows_self (as : List (K nc)) : constRows (nc := nc) nc as = [as] := by
  cases nc with
  | zero => simp [constRows]
  | succ c => simp [constRows]

/-- One generator up, the constant system is the systems of the coefficients of the numerators
over a common denominator. -/
theorem constRows_succ (n : ℕ) (as : List (K (nc + (n + 1)))) :
    constRows (nc := nc) (nc + (n + 1)) as =
      let sp := as.map (K.split (n := nc + n))
      let L := (sp.map (·.2)).foldr (· * ·) 1
      let ps := sp.map fun p => p.1 * (L / p.2)
      (List.range ((ps.map (·.size)).foldr max 0)).flatMap
        fun i => constRows (nc := nc) (nc + n) (ps.map (·.coeff i)) := by
  change constRows (nc := nc) (nc + n + 1) as = _
  simp only [constRows.eq_2, show ¬ (nc + n + 1 = nc) by omega, ↓reduceIte]

theorem constRows_length : ∀ (n : ℕ) (as : List (K (nc + n))),
    ∀ row ∈ constRows (nc := nc) (nc + n) as, row.length = as.length
  | 0, as, row, h => by
    rw [show constRows (nc := nc) (nc + 0) as = [as] from constRows_self as,
      List.mem_singleton] at h
    rw [h]
  | n + 1, as, row, h => by
    rw [constRows_succ] at h
    simp only [List.mem_flatMap, List.mem_range] at h
    obtain ⟨i, -, hrow⟩ := h
    rw [constRows_length n _ row hrow]
    simp

/-- `constRows_length` at any height, also below the constants. -/
theorem constRows_length_all : ∀ (n : ℕ) (as : List (K n)),
    ∀ row ∈ constRows (nc := nc) n as, row.length = as.length
  | 0, as, row, h => by
    rw [constRows, List.mem_singleton] at h
    simp [h]
  | n + 1, as, row, h => by
    rw [constRows] at h
    split_ifs at h
    · rw [List.mem_singleton] at h
      simp [h]
    · simp only [List.mem_flatMap, List.mem_range] at h
      obtain ⟨i, -, hrow⟩ := h
      rw [constRows_length_all n _ row hrow]
      simp

variable [AlphaFits pα nc]

/-- Constant systems are exact: `Σⱼ cⱼ aⱼ = 0` in the model, with constants `cⱼ` in `k`, exactly
when the rows of `constRows` vanish at `c`. -/
theorem constRows_spec : ∀ (n : ℕ) (as : List (K (nc + n))) (cs : List k),
    cs.length = as.length →
    (listDot (cs.map (algebraMap k (Model k n))) (as.map (K.val k)) = 0 ↔
      ∀ row ∈ constRows (nc := nc) (nc + n) as, listDot (row.map (algebraMap (K nc) k)) cs = 0)
  | 0, as, cs, _ => by
    have hval : as.map (K.val k (n := 0)) =
        (as.map (algebraMap (K nc) k)).map (algebraMap k (Model k 0)) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => K.val_height_zero k a
    rw [hval, listDot_map, map_eq_zero_iff _ (algebraMap k (Model k 0)).injective,
      show constRows (nc := nc) (nc + 0) as = [as] from constRows_self as]
    simp [listDot_comm]
  | n + 1, as, cs, hcs => by
    obtain ⟨L, hL⟩ : ∃ L : DensePoly (K (nc + n)),
        L = ((as.map (K.split (n := nc + n))).map (·.2)).foldr (· * ·) 1 := ⟨_, rfl⟩
    obtain ⟨ps, hps⟩ : ∃ ps : List (DensePoly (K (nc + n))),
        ps = (as.map (K.split (n := nc + n))).map fun p => p.1 * (L / p.2) := ⟨_, rfl⟩
    have hrows : constRows (nc := nc) (nc + (n + 1)) as =
        (List.range ((ps.map (·.size)).foldr max 0)).flatMap
          fun i => constRows (nc := nc) (nc + n) (ps.map (·.coeff i)) := by
      rw [constRows_succ, hps, hL]
    rw [hrows]
    have hprod : ∀ l : List (DensePoly (K (nc + n))), toPolynomial (l.foldr (· * ·) 1) =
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

variable {nc : ℕ}

open Polynomial

/-- The constant system at a height equal to `a` is the one at `a`. -/
theorem constRows_recast {a b : ℕ} (h : a = b) (as : List (K a)) :
    constRows (nc := nc) b (as.map K.recast) = constRows (nc := nc) a as := by
  subst h
  simp

/-- An integer combination vanishes at a height equal to `a` exactly when it vanishes at `a`. -/
theorem zipWith_recast_eq_zero {a b : ℕ} (h : a = b) (z : List ℤ) (as : List (K a)) :
    (List.zipWith (fun (x : ℤ) c => (x : K b) * c) z (as.map K.recast)).sum = 0 ↔
      (List.zipWith (fun (x : ℤ) c => (x : K a) * c) z as).sum = 0 := by
  subst h
  simp

/-- Each row of `ratRows` has one entry per constant. -/
theorem ratRows_length {m : ℕ} (cs : List (K m)) : ∀ r ∈ ratRows cs, r.length = cs.length := by
  intro r hr
  unfold ratRows at hr
  split_ifs at hr
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    simpa using constRows_length_all m cs row hrow
  · obtain ⟨row, hrow, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
    simpa using constRows_length_all m cs row hrow

/-- **The rational relations of the constants.** An integer vector satisfies the rows of `ratRows`
exactly when its combination of the constants is `0`. -/
theorem ratRows_iff {m : ℕ} [AlphaFits pα m] (cs : List (K m)) (z : List ℤ)
    (hz : z.length = cs.length) :
    (∀ r ∈ ratRows cs, rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0) ↔
      (List.zipWith (fun (a : ℤ) (c : K m) => (a : K m) * c) z cs).sum = 0 := by
  by_cases hα : alphaDeg pα = 0
  · have : AlphaFits pα 0 := ⟨Or.inl hα⟩
    let _ : Algebra (K 0) ℚ := K.toRatHom.toAlgebra
    have h := constRows_spec ℚ m (cs.map (K.recast (b := 0 + m))) (z.map fun a : ℤ => (a : ℚ))
      (by simpa using hz)
    have e : (K.toRat : K 0 → ℚ) = algebraMap (K 0) ℚ := funext K.toRat_eq_hom
    have hl : ∀ row : List (K 0), rowValue (row.map K.toRat) (z.map fun a : ℤ => (a : ℚ)) =
        listDot (row.map (algebraMap (K 0) ℚ)) (z.map fun a : ℤ => (a : ℚ)) := fun row => by
      rw [e]
      rfl
    rw [ratRows, ite_eq_left hα]
    rw [← constRows_recast (Nat.zero_add m).symm cs, List.forall_mem_map]
    simp only [hl]
    rw [← h, ← zipWith_recast_eq_zero (Nat.zero_add m).symm z cs,
      ← map_eq_zero_iff (K.val ℚ) (K.val_injective ℚ), map_list_sum, List.map_zipWith]
    simp only [listDot, List.map_map, Function.comp_def, map_intCast, map_mul,
      List.zipWith_map_left, List.zipWith_map_right]
  · have hm : 1 + (m - 1) = m := by
      have := (AlphaFits.fits (pα := pα) (n := m)).resolve_left hα
      omega
    have : AlphaRoot pα := Alpha.root (Nat.pos_of_ne_zero hα)
    have h := constRows_spec (nc := 1) (K 1) (m - 1) (cs.map (K.recast (b := 1 + (m - 1))))
      (z.map fun a : ℤ => (a : K 1)) (by simpa using hz)
    have hrow : ∀ row : List (K 1),
        (∀ r ∈ (List.range (alphaDeg pα)).map (fun k => (row.map K.coords).map (·.getD k 0)),
          rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0) ↔
        listDot (row.map (algebraMap (K 1) (K 1))) (z.map fun a : ℤ => (a : K 1)) = 0 := by
      intro row
      rw [List.forall_mem_map]
      simp only [List.mem_range, List.map_map, Function.comp_def]
      rw [K.coords_rows_iff]
      simp [listDot, Function.comp_def, Rat.cast_intCast]
    rw [ratRows, ite_eq_right hα]
    change (∀ r ∈ (constRows (nc := 1) m cs).flatMap _, _) ↔ _
    rw [← constRows_recast hm.symm cs]
    simp only [List.forall_mem_flatMap, hrow]
    rw [← h, ← zipWith_recast_eq_zero hm.symm z cs,
      ← map_eq_zero_iff (K.val (K 1)) (K.val_injective (K 1)), map_list_sum, List.map_zipWith]
    simp only [listDot, List.map_map, Function.comp_def, map_intCast, map_mul,
      List.zipWith_map_left, List.zipWith_map_right]

/-- The rows describe the rational relations among the constants in any field of characteristic
zero that contains them. -/
theorem ratRows_iff_field {m : ℕ} [AlphaFits pα m] {k : Type} [Field k] [CharZero k] (f : K m →+* k)
    (hf : Function.Injective f) (cs : List (K m)) (q : List ℚ) (hq : q.length = cs.length) :
    (∀ r ∈ ratRows cs, rowValue r q = 0) ↔
      (List.zipWith (fun (a : ℚ) (c : K m) => (a : k) * f c) q cs).sum = 0 := by
  obtain ⟨D, z, hD, hz, hzq⟩ := exists_intVector q
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hDk : (D : k) ≠ 0 := by exact_mod_cast hD
  have h1 : ∀ r, rowValue r q = 0 ↔ rowValue r (z.map fun a : ℤ => (a : ℚ)) = 0 := fun r => by
    rw [hzq, rowValue_map_mul, mul_eq_zero, or_iff_left hDq]
  have h2 : (List.zipWith (fun (a : ℤ) (c : K m) => (a : K m) * c) z cs).sum = 0 ↔
      (List.zipWith (fun (a : ℚ) (c : K m) => (a : k) * f c) q cs).sum = 0 := by
    rw [← map_eq_zero_iff f hf, map_list_sum, List.map_zipWith]
    simp only [map_mul, map_intCast]
    have e : ∀ a : ℤ, (a : k) = ((a : ℚ) : k) := fun a => (Rat.cast_intCast a).symm
    simp only [e]
    rw [← List.zipWith_map_left (f := fun a : ℤ => (a : ℚ))
      (g := fun (b : ℚ) (c : K m) => (b : k) * f c), hzq, List.zipWith_map_left]
    simp only [Rat.cast_mul, Rat.cast_natCast, mul_right_comm _ (D : k)]
    rw [← List.map_zipWith (f := (· * (D : k))) (g := fun (a : ℚ) (c : K m) => (a : k) * f c),
      List.sum_map_mul_right]
    simp [hDk]
  simp_rw [h1]
  rw [ratRows_iff cs z (hz.trans hq), h2]

/-- An answer of `natValue` is the constant. -/
theorem natValue_some {y : K nc} {m : ℕ}
    (h : natValue y = some m) : y = m := by
  unfold natValue at h
  split at h
  · exact absurd h (by simp)
  · dsimp only at h
    split_ifs at h with hy
    simp only [Option.some.injEq] at h
    subst h
    exact beq_iff_eq.mp hy

variable [AlphaFits pα nc]

/-- `natValue` finds every natural number. -/
theorem natValue_natCast (m : ℕ) : natValue (m : K nc) = some m := by
  have hrel : ∀ q0 q1 : ℚ, (∀ r ∈ ratRows [(m : K nc), 1],
      rowValue r [q0, q1] = 0) ↔ (q0 : K nc) * m + (q1 : K nc) = 0 := fun q0 q1 => by
    rw [ratRows_iff_field (RingHom.id (K nc)) Function.injective_id [(m : K nc), 1] [q0, q1] rfl]
    simp
  have h1 := (hrel 1 (-m)).mpr (by push_cast; ring)
  have h0 : ¬ ∀ r ∈ ratRows [(m : K nc), 1], rowValue r [0, 1] = 0 := by
    rw [hrel]
    simp
  have hlen : ∀ r ∈ ratRows [(m : K nc), 1], r.length = 2 := fun r hr =>
    ratRows_length _ r hr
  have hval : ∀ r ∈ ratRows [(m : K nc), 1], ∀ q0 q1 : ℚ,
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
theorem rows_powers_iff (cs : List (K nc)) (x : ℕ) :
    (∀ r ∈ ratRows cs, rowValue r (powers (x : ℚ) cs.length) = 0) ↔
      evalList cs (x : K nc) = 0 := by
  have h := ratRows_iff cs (powers (x : ℤ) cs.length) (length_powers _ _)
  have e1 : (powers (x : ℤ) cs.length).map (fun a : ℤ => (a : ℚ)) =
      powers (x : ℚ) cs.length := by
    simpa using map_powers (Int.castRingHom ℚ) (x : ℤ) cs.length
  have e2 : (powers (x : ℤ) cs.length).map (fun a : ℤ => (a : K nc)) =
      powers (x : K nc) cs.length := by
    simpa using map_powers (Int.castRingHom (K nc)) (x : ℤ) cs.length
  rw [e1] at h
  have e3 : (List.zipWith (fun (a : ℤ) (c : K nc) => (a : K nc) * c)
      (powers (x : ℤ) cs.length) cs).sum =
      (List.zipWith (· * ·) cs ((powers (x : ℤ) cs.length).map fun a : ℤ => (a : K nc))).sum := by
    rw [List.zipWith_map_right, List.zipWith_comm]
    simp [mul_comm]
  rw [h, e3, e2, sum_zipWith_powers]

/-- `natRoots` finds exactly the natural roots of a nonzero `Σⱼ cⱼ zʲ` over `C`. -/
theorem natRoots_mem {cs : List (K nc)} (hcs : listPoly cs ≠ 0) (m : ℕ) :
    m ∈ natRoots cs ↔ evalList cs (m : K nc) = 0 := by
  unfold natRoots
  split
  · rename_i hnone
    exfalso
    refine hcs (eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : K nc))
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

variable {nc n : ℕ} [AlphaFits pα nc]

/-- The rows of `x₀ c + x₁ = 0`, read over `C` itself. -/
theorem constRows_value (c : K (nc + n)) (x : List (K nc)) (hx : x.length = 2) :
    (∀ row ∈ constRows (nc := nc) (nc + n) [c, 1], listDot row x = 0) ↔
      algebraMap (K nc) (Model (K nc) n) (x.getD 0 0) * K.val (K nc) c +
        algebraMap (K nc) (Model (K nc) n) (x.getD 1 0) = 0 := by
  have h := constRows_spec (K nc) n [c, 1] x (by simp [hx])
  simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at h
  rw [← h]
  obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.mp hx
  simp

theorem K.ofBase_injective : Function.Injective (K.ofBase (nc := nc) (nc + n)) := by
  intro a b h
  have h1 := congrArg (K.val (K nc) (n := n)) h
  rw [K.val_ofBase, K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply] at h1
  exact (algebraMap (K nc) (Model (K nc) n)).injective h1

/-- An answer of `constValue` is the constant. -/
theorem constValue_some {c : K (nc + n)} {y : K nc} (h : constValue (nc := nc) c = some y) :
    K.ofBase (nc + n) y = c := by
  unfold constValue at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hlen, hpre, hrows⟩ := solveRows_some hx (by simp)
    have h0 : x.getD 0 0 = 1 := by simpa using hpre 0 (by simp)
    have hv := (constRows_value c x hlen).mp hrows
    rw [h0, map_one, one_mul] at hv
    apply K.val_injective (K nc)
    rw [K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply, map_neg]
    linear_combination -hv
  · exact absurd h (by simp)

/-- `constValue` finds every constant of `C`. -/
theorem constValue_ofBase (y : K nc) : constValue (nc := nc) (K.ofBase (nc + n) y) = some y := by
  have hrows : ∀ row ∈ constRows (nc := nc) (nc + n) [K.ofBase (nc + n) y, 1], listDot row
      [1, -y] = 0 :=
    (constRows_value _ [1, -y] rfl).mpr (by
      rw [K.val_ofBase, Algebra.algebraMap_self, RingHom.id_apply]
      simp)
  cases hx : solveRows (constRows (nc := nc) (nc + n) [K.ofBase (nc + n) y, 1]) 2 [1] with
  | none =>
    obtain ⟨row, hrow, hne⟩ := solveRows_none (K nc) hx (by simp) [1, -y] rfl (by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      simp)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at hne
    exact absurd (hrows row hrow) hne
  | some x =>
    have h := constValue_some (c := K.ofBase (nc + n) y) (y := -(x.getD 1 0)) (by
      simp only [constValue, hx])
    simp only [constValue, hx, K.ofBase_injective h]

end ConstValue

section NatRoots

variable {nc n : ℕ} [AlphaFits pα nc]

open Polynomial

/-- The coefficient list of `r` gives back `r`. -/
theorem listPoly_coeffs {N : ℕ} (r : DensePoly (K N)) :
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
theorem constRows_powers_iff (r : DensePoly (K (nc + n))) (x : ℕ) :
    (∀ row ∈ constRows (nc := nc) (nc + n) ((List.range r.size).map r.coeff),
        listDot row (powers (x : K nc) ((List.range r.size).map r.coeff).length) = 0) ↔
      (toPolynomial r).eval (x : K (nc + n)) = 0 := by
  set rs := (List.range r.size).map r.coeff with hrs
  have h := constRows_spec (K nc) n rs (powers (x : K nc) rs.length)
    (length_powers _ _)
  simp only [Algebra.algebraMap_self, RingHom.coe_id, List.map_id] at h
  rw [← h, map_powers, map_natCast, listDot_comm, listDot,
    show rs.length = (rs.map (K.val (nc := nc) (K nc) (n := n))).length from
        (List.length_map _).symm,
    sum_zipWith_powers, ← map_natCast (K.val (nc := nc) (K nc) (n := n)), evalList_map,
    map_eq_zero_iff _ (K.val_injective _), ← eval_listPoly, hrs, listPoly_coeffs]

/-- `natRootsK` finds exactly the natural roots of a nonzero `r` over `K (nc + n)`. -/
theorem natRootsK_mem {r : DensePoly (K (nc + n))} (hr : r ≠ 0) (m : ℕ) :
    m ∈ natRootsK (nc := nc) r ↔ (toPolynomial r).eval (m : K (nc + n)) = 0 := by
  unfold natRootsK
  split
  · rename_i hnone
    exfalso
    have hT : toPolynomial r ≠ 0 := fun h0 =>
      hr (Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm))
    refine hT (eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : K (nc + n)))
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

end SympyProofs.Calculus.RischExpLog
