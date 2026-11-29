module

public import SympyProofs.Calculus.RischExpLog.PolyRde.Program
public import SympyProofs.Calculus.RischExpLog.Elementary.Proof

/-! `polyRde` is exact: in the model, for `q` in `F[θ]` with `deg q ≤ N` and constants `c` in `k`,
`q′ + b q = Σⱼ cⱼ Gⱼ` holds exactly for the `q` and `c` that `polyRde` describes.

* The equation is read in `(Model k n)[X]`, where `q′` is `polyDelta`, with `θ′` the polynomial
  `w` or `w X`. Its coefficient `i` is `qᵢ′ + (i + 1) w qᵢ₊₁` or `qᵢ′ + i w qᵢ`, and it raises the
  degree of no polynomial.
* **No cancellation.** For `deg b ≥ 1`, `p′ + b p` has degree `deg p + deg b` and leading
  coefficient `lc b · lc p`. Division from the top leaves remainders `rⱼ` that vanish in the
  degrees from `deg b` to `N + deg b`, so a solution minus `Σⱼ cⱼ Qⱼ` would have its leading
  coefficient there: it is `0`.
* **Cancellation.** After the coefficients from `i` up, the equations in those degrees hold
  exactly when the coefficients of `q` there are a combination of the basis found so far and the
  rows hold. Each step adds coefficient `i` by `solve` below.
* **SPDE.** `polyRdeA` is exact for `a q′ + b q = Σⱼ cⱼ Gⱼ` with `a ≠ 0`. With `g = gcd(a, b)`,
  `Gⱼ = g Hⱼ + Rⱼ` and `deg Rⱼ < deg g`, so `Σⱼ cⱼ Rⱼ` is divisible by `g` only when it is `0`. For
  `deg a = 0` the equation is divided by `a`. Otherwise `b q ≡ Σⱼ cⱼ b rⱼ` modulo `a`, so
  `a ∣ q − Σⱼ cⱼ rⱼ` by coprimality, and the quotient `h` solves the next equation, with
  `deg h ≤ N − deg a`. For `N < deg a`, `h = 0`, and the degree of `Σⱼ cⱼ rⱼ` is checked by rows. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

section Degree

variable {F : Type} [Field F]

theorem natDegree_polyDelta_prim_le (D : Derivation ℤ F F) (w : F) (p : F[X]) :
    (polyDelta D (C w) p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_polyDelta_prim, coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem natDegree_polyDelta_hexp_le (D : Derivation ℤ F F) (w : F) (p : F[X]) :
    (polyDelta D (C w * X) p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_polyDelta_hexp, coeff_eq_zero_of_natDegree_lt hi]
  simp

end Degree

section Model

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

/-- `q′ + b q` in the model, for `q` a polynomial in `θ` over the model. -/
noncomputable def modelL (b : DensePoly (K R (nc + n))) (q : (Model k n)[X]) : (Model k n)[X] :=
  polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) q + polyVal k b * q

/-- The specification of `polyRde`: in the model, with `q` in `F[θ]` of degree at most `N` and
constants `c` in `k`, `q′ + b q = Σⱼ cⱼ Gⱼ` holds exactly for `q = Σₗ dₗ hₗ` with `(c, d)` over
`k` satisfying the rows. -/
def PolySolution.Exact (b : DensePoly (K R (nc + n))) (Gs : List (DensePoly (K R (nc + n)))) (N : ℕ)
    (s : PolySolution R nc (nc + n)) : Prop :=
  ∀ (q : (Model k n)[X]) (cs : List k), cs.length = Gs.length → q.natDegree ≤ N →
    (modelL k v m b q =
        listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k)) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        q = listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (s.basis.map (polyVal k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0)

theorem polyVal_polyL (b q : DensePoly (K R (nc + n))) :
    polyVal k (polyL v m b q) = modelL k v m b (polyVal k q) := by
  rw [polyL, polyVal_add, polyVal_mul, modelL]
  congr 1
  exact map_val_polyD v m k q

theorem natDegree_modelL_delta (p : (Model k n)[X]) :
    (polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) p).natDegree ≤
      p.natDegree := by
  cases m with
  | prim w₀ =>
    rw [Monomial.deriv, polyVal_C]
    exact natDegree_polyDelta_prim_le _ _ _
  | hexp w₀ =>
    rw [Monomial.deriv, polyVal_monomial, ← C_mul_X_pow_eq_monomial, pow_one]
    exact natDegree_polyDelta_hexp_le _ _ _

theorem modelL_add (b : DensePoly (K R (nc + n))) (p q : (Model k n)[X]) :
    modelL k v m b (p + q) = modelL k v m b p + modelL k v m b q := by
  simp only [modelL, map_add]
  ring

theorem modelL_sub (b : DensePoly (K R (nc + n))) (p q : (Model k n)[X]) :
    modelL k v m b (p - q) = modelL k v m b p - modelL k v m b q := by
  simp only [modelL, map_sub]
  ring

theorem modelL_zero (b : DensePoly (K R (nc + n))) : modelL k v m b 0 = 0 := by
  simp [modelL]

/-- `q′ + b q` is linear over the constants. -/
theorem modelL_listDot (b : DensePoly (K R (nc + n))) (cs : List k) (ps : List (Model k n)[X]) :
    modelL k v m b (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps) =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (ps.map (modelL k v m b)) := by
  induction cs generalizing ps with
  | nil => simp [modelL_zero]
  | cons c cs ih =>
    cases ps with
    | nil => simp [modelL_zero]
    | cons p ps =>
      simp only [List.map_cons, listDot_cons, modelL_add, ih]
      congr 1
      simp only [modelL, Derivation.leibniz, polyDelta_C, modelDer_const, C_0, smul_eq_mul]
      ring

end Model

section Lists

variable {M : Type} [CommSemiring M]

theorem listDot_append_right {as xs : List M} (h : as.length ≤ xs.length) (ys : List M) :
    listDot as (xs ++ ys) = listDot as xs := by
  induction as generalizing xs with
  | nil => simp
  | cons a as ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => simp [ih (by simpa using h)]

theorem listDot_take {as xs : List M} {M' : ℕ} (h : xs.length ≤ M') :
    listDot (as.take M') xs = listDot as xs := by
  induction as generalizing xs M' with
  | nil => simp
  | cons a as ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨M', rfl⟩ : ∃ M'', M' = M'' + 1 := ⟨M' - 1, by simp at h; omega⟩
      simp [ih (by simpa using h)]

theorem listDot_map_mul {A : Type} (as : List M) (bs : List A) (f : A → M) (c : M) :
    listDot as (bs.map fun b => c * f b) = c * listDot as (bs.map f) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, listDot_cons, ih]
      ring

end Lists

section NoCancel

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))
  {b : DensePoly (K R (nc + n))}

theorem natDegree_polyVal (p : DensePoly (K R (nc + n))) : (polyVal k p).natDegree = p.size
    - 1 := by
  rw [polyVal, natDegree_map, Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]

theorem listDot_map_add {M A : Type} [CommSemiring M] (as : List M) (bs : List A) (f g : A → M) :
    listDot as (bs.map fun x => f x + g x) = listDot as (bs.map f) + listDot as (bs.map g) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons x bs =>
      simp only [List.map_cons, listDot_cons, ih]
      ring

omit [Algebra (K R nc) k] in
theorem natDegree_listDot_le (cs : List k) {ps : List (Model k n)[X]} {N : ℕ}
    (h : ∀ p ∈ ps, p.natDegree ≤ N) :
    (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps).natDegree ≤ N := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      simp only [List.map_cons, listDot_cons]
      refine (natDegree_add_le _ _).trans (max_le ?_ (ih fun q hq => h q
        (List.mem_cons_of_mem _ hq)))
      exact (natDegree_C_mul_le _ _).trans (h p List.mem_cons_self)

/-- For `deg b ≥ 1`, the coefficient of `p′ + b p` in degree `deg p + deg b` is `lc b · lc p`. -/
theorem modelL_coeff_top (hb : 2 ≤ b.size) (p : (Model k n)[X]) :
    (modelL k v m b p).coeff (p.natDegree + (b.size - 1)) =
      K.val k b.leadingCoeff * p.leadingCoeff := by
  rw [modelL, coeff_add, coeff_eq_zero_of_natDegree_lt
    ((natDegree_modelL_delta k v m p).trans_lt (by omega)), zero_add,
    show p.natDegree + (b.size - 1) = (polyVal k b).natDegree + p.natDegree by
      rw [natDegree_polyVal]
      ring,
    coeff_mul_degree_add_degree, polyVal, leadingCoeff_map, Bridge.leadingCoeff_toPolynomial]

/-- Division from the top keeps `q′ + b q + r`, keeps `deg q ≤ N`, and clears the remainder in
the degrees it has passed. -/
theorem noCancelLoop_spec (hb : 2 ≤ b.size) (N : ℕ) :
    ∀ (i : ℕ) (q r : DensePoly (K R (nc + n))), i ≤ N + 1 → (polyVal k q).natDegree ≤ N →
      (∀ j, i + (b.size - 1) ≤ j → j ≤ N + (b.size - 1) → (polyVal k r).coeff j = 0) →
      (polyVal k (noCancelLoop v m b i q r).1).natDegree ≤ N ∧
        (∀ j, b.size - 1 ≤ j → j ≤ N + (b.size - 1) →
          (polyVal k (noCancelLoop v m b i q r).2).coeff j = 0) ∧
        modelL k v m b (polyVal k (noCancelLoop v m b i q r).1) +
            polyVal k (noCancelLoop v m b i q r).2 =
          modelL k v m b (polyVal k q) + polyVal k r := by
  intro i
  induction i with
  | zero =>
    intro q r _ hq hr
    exact ⟨hq, fun j h1 h2 => hr j (by omega) h2, rfl⟩
  | succ i ih =>
    intro q r hi hq hr
    simp only [noCancelLoop]
    have hlc : b.leadingCoeff ≠ 0 := DensePoly.leadingCoeff_ne_zero_of_pos_size b (by omega)
    have hbtop : b.coeff (b.size - 1) = b.leadingCoeff :=
      (DensePoly.leadingCoeff_eq_coeff_last b (by omega)).symm
    generalize hc : r.coeff (i + (b.size - 1)) / b.leadingCoeff = c
    have hLt : ∀ j, i + (b.size - 1) ≤ j →
        (modelL k v m b (polyVal k (DensePoly.monomial i c))).coeff j =
          if j = i + (b.size - 1) then K.val k (r.coeff (i + (b.size - 1))) else 0 := by
      intro j hj
      rw [modelL, coeff_add, coeff_eq_zero_of_natDegree_lt
        ((natDegree_modelL_delta k v m _).trans_lt (by
          rw [polyVal_monomial]
          exact (natDegree_monomial_le _).trans_lt (by omega))), zero_add, polyVal_monomial,
        show j = (j - i) + i by omega, coeff_mul_monomial, coeff_polyVal]
      split_ifs with h
      · rw [show j - i = b.size - 1 by omega, hbtop, ← hc, ← map_mul,
          mul_div_cancel₀ _ hlc]
      · rw [DensePoly.coeff_eq_zero_of_size_le b (by omega)]
        change K.val k 0 * _ = 0
        rw [map_zero, zero_mul]
    obtain ⟨h1, h2, h3⟩ := ih (q + DensePoly.monomial i c)
      (r - polyL v m b (DensePoly.monomial i c)) (by omega)
      (by
        rw [polyVal_add, polyVal_monomial]
        refine (natDegree_add_le _ _).trans (max_le hq ((natDegree_monomial_le _).trans ?_))
        omega)
      (fun j h1 h2 => by
        rw [polyVal_sub, coeff_sub, polyVal_polyL, hLt j h1]
        split_ifs with h
        · rw [h, coeff_polyVal, sub_self]
        · rw [hr j (by omega) h2, sub_zero])
    refine ⟨h1, h2, ?_⟩
    rw [h3, polyVal_add, polyVal_sub, polyVal_polyL, modelL_add]
    ring

/-- No cancellation is exact: for `deg b ≥ 1`, the solutions are `q = Σⱼ cⱼ Qⱼ` with
`Σⱼ cⱼ rⱼ = 0`. -/
theorem noCancelSolution_exact (hb : 2 ≤ b.size) (Gs : List (DensePoly (K R (nc + n)))) (N : ℕ) :
    (noCancelSolution v m b Gs N).Exact k v m b Gs N := by
  intro q cs hcs hq
  have hloop : ∀ G : DensePoly (K R (nc + n)),
      (polyVal k (noCancelLoop v m b (N + 1) 0 G).1).natDegree ≤ N ∧
        (∀ j, b.size - 1 ≤ j → j ≤ N + (b.size - 1) →
          (polyVal k (noCancelLoop v m b (N + 1) 0 G).2).coeff j = 0) ∧
        modelL k v m b (polyVal k (noCancelLoop v m b (N + 1) 0 G).1) +
          polyVal k (noCancelLoop v m b (N + 1) 0 G).2 = polyVal k G := fun G => by
    obtain ⟨h1, h2, h3⟩ := noCancelLoop_spec k v m hb N (N + 1) 0 G le_rfl
      (by rw [polyVal_zero, natDegree_zero]; omega) (fun j h1 h2 => by omega)
    exact ⟨h1, h2, by rw [h3, polyVal_zero, modelL_zero, zero_add]⟩
  unfold noCancelSolution
  dsimp only
  generalize hQR : Gs.map (fun G => noCancelLoop v m b (N + 1) 0 G) = QR
  have hmem : ∀ x ∈ QR, (polyVal k x.1).natDegree ≤ N ∧
      (∀ j, b.size - 1 ≤ j → j ≤ N + (b.size - 1) → (polyVal k x.2).coeff j = 0) := by
    intro x hx
    rw [← hQR] at hx
    obtain ⟨G, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨(hloop G).1, (hloop G).2.1⟩
  have hG : Gs.map (polyVal k) =
      QR.map fun x => modelL k v m b (polyVal k x.1) + polyVal k x.2 := by
    rw [← hQR, List.map_map]
    exact List.map_congr_left fun G _ => ((hloop G).2.2).symm
  have hQRlen : QR.length = Gs.length := by rw [← hQR, List.length_map]
  set C' := fun c : k => C (algebraMap k (Model k n) c) with hC'
  have hsplit : listDot (cs.map C') (Gs.map (polyVal k)) =
      modelL k v m b (listDot (cs.map C') ((QR.map (·.1)).map (polyVal k))) +
        listDot (cs.map C') ((QR.map (·.2)).map (polyVal k)) := by
    rw [hG, listDot_map_add, modelL_listDot, List.map_map, List.map_map, List.map_map]
    rfl
  -- the remainders vanish exactly when their rows do
  have hrem : listDot (cs.map C') ((QR.map (·.2)).map (polyVal k)) = 0 ↔
      ∀ i < maxSize (QR.map (·.2)), ∀ row ∈ constRows (nc := nc) (nc + n)
          ((QR.map (·.2)).map (·.coeff i)),
        listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
    have hcoef : ∀ i, listDot (cs.map (algebraMap k (Model k n)))
        (((QR.map (·.2)).map (polyVal k)).map (·.coeff i)) =
        listDot (cs.map (algebraMap k (Model k n)))
          (((QR.map (·.2)).map (·.coeff i)).map (K.val k)) := fun i => by
      congr 1
      rw [List.map_map, List.map_map, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => coeff_polyVal k x.2 i
    constructor
    · intro h i _ row hrow
      have h1 := congrArg (·.coeff i) h
      simp only [hC', coeff_listDot_C, coeff_zero, hcoef] at h1
      exact (constRows_spec k n _ cs (by simp [hcs, hQRlen])).mp h1 row hrow
    · intro h
      ext i
      rw [hC', coeff_listDot_C, coeff_zero, hcoef]
      by_cases hi : i < maxSize (QR.map (·.2))
      · exact (constRows_spec k n _ cs (by simp [hcs, hQRlen])).mpr (h i hi)
      · have hz : ((QR.map (·.2)).map (·.coeff i)).map (K.val k) =
            (QR.map (·.2)).map fun _ => 0 := by
          rw [List.map_map]
          refine List.map_congr_left fun P hP => ?_
          simp only [Function.comp_apply]
          rw [DensePoly.coeff_eq_zero_of_size_le P (by
            have := le_foldr_max (List.mem_map_of_mem (f := (·.size)) hP)
            unfold maxSize at hi
            omega)]
          exact map_zero _
        rw [hz, listDot_map_zero]
  have hbasis : ((QR.map (·.1)).map (polyVal k)).length = cs.length := by simp [hQRlen, hcs]
  constructor
  · intro hL
    -- the solution is the combination of the quotients
    set S := listDot (cs.map C') ((QR.map (·.1)).map (polyVal k)) with hS
    have hSdeg : S.natDegree ≤ N := natDegree_listDot_le k cs fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hmem y hy).1
    have hdiff : modelL k v m b (q - S) =
        listDot (cs.map C') ((QR.map (·.2)).map (polyVal k)) := by
      rw [modelL_sub, hL, hsplit]
      ring
    have hqS : q = S := by
      by_contra hne
      have hp0 : q - S ≠ 0 := sub_ne_zero.mpr hne
      have htop := modelL_coeff_top k v m hb (q - S)
      rw [hdiff, coeff_listDot_C] at htop
      have hdeg : (q - S).natDegree ≤ N :=
        (natDegree_sub_le _ _).trans (max_le hq hSdeg)
      have hzero : listDot (cs.map (algebraMap k (Model k n)))
          (((QR.map (·.2)).map (polyVal k)).map (·.coeff ((q - S).natDegree + (b.size - 1)))) =
            0 := by
        have hz : ((QR.map (·.2)).map (polyVal k)).map
            (·.coeff ((q - S).natDegree + (b.size - 1))) = QR.map fun _ => 0 := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun x hx => (hmem x hx).2 _ (by omega) (by omega)
        rw [hz, listDot_map_zero]
      rw [hzero] at htop
      have hlc : K.val k b.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr
        (DensePoly.leadingCoeff_ne_zero_of_pos_size b (by omega))
      exact mul_ne_zero hlc (leadingCoeff_ne_zero.mpr hp0) htop.symm
    have hr0 : listDot (cs.map C') ((QR.map (·.2)).map (polyVal k)) = 0 := by
      rw [← hdiff, hqS, sub_self, modelL_zero]
    refine ⟨cs, by simp [hQRlen, hcs], hqS, fun row hrow => ?_⟩
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hrow
      rw [List.mem_range] at hl
      rw [listDot_matchRow hl cs cs hcs hcs, sub_self]
    · obtain ⟨i, hi, hrow⟩ := List.mem_flatMap.mp hrow
      rw [List.mem_range] at hi
      rw [listDot_append_right (by
        rw [List.length_map, constRows_length n _ row hrow]
        simp [hQRlen, hcs])]
      exact hrem.mp hr0 i hi row hrow
  · rintro ⟨ds, hds, hqd, hrows⟩
    have hds' : ds.length = Gs.length := by simpa [hQRlen] using hds
    have heq : ds = cs := by
      refine List.ext_getElem (by omega) fun l h1 h2 => ?_
      have h3 := hrows _ (List.mem_append_left _
        (List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩))
      rw [listDot_matchRow (by omega) cs ds hcs hds', sub_eq_zero] at h3
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h3
      exact h3.symm
    subst heq
    have hr0 : listDot (ds.map C') ((QR.map (·.2)).map (polyVal k)) = 0 := by
      refine hrem.mpr fun i hi row hrow => ?_
      have h1 := hrows row (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, hrow⟩))
      rwa [listDot_append_right (by
        rw [List.length_map, constRows_length n _ row hrow]
        simp [hQRlen, hcs])] at h1
    rw [hsplit, hr0, add_zero, hqd]

end NoCancel

section Reduce

section ListLemmas

variable {M : Type} [CommRing M]

/-- The term at index `a` split off a dot product, for `a` below the length of the second
list. -/
theorem listDot_eraseIdx : ∀ (as bs : List M) (a : ℕ), a < bs.length →
    listDot as bs = listDot (as.eraseIdx a) (bs.eraseIdx a) + as.getD a 0 * bs.getD a 0
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => absurd h (by simp)
  | x :: as, y :: bs, 0, _ => by
    simp only [listDot_cons, List.eraseIdx_cons_zero, List.getD_cons_zero]
    ring
  | x :: as, y :: bs, a + 1, h => by
    rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ, listDot_cons, listDot_cons,
      listDot_eraseIdx as bs a (by simpa using h)]
    simp only [List.getD_cons_succ]
    ring

theorem getD_map_range {α : Type} [Zero α] (f : ℕ → α) {L t : ℕ} (ht : t < L) :
    ((List.range L).map f).getD t 0 = f t := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem getD_append_left' {α : Type} (l l' : List α) (d : α) {t : ℕ} (h : t < l.length) :
    (l ++ l').getD t d = l.getD t d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l l' : List α) (d : α) {t : ℕ} (h : l.length ≤ t) :
    (l ++ l').getD t d = l'.getD (t - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

end ListLemmas

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

theorem polyVal_subScale (h u : DensePoly (K R (nc + n))) (c : K R nc) :
    polyVal k (subScale h u c) =
      polyVal k h - C (algebraMap k (Model k n) (algebraMap (K R nc) k c)) * polyVal k u := by
  have hs : polyVal k (DensePoly.scale (K.ofBase (nc + n) c) u) =
      C (K.val k (K.ofBase (nc + n) c)) * polyVal k u := by
    rw [polyVal, Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, polyVal]
  unfold subScale
  split
  · rename_i hc
    rw [beq_iff_eq.mp hc, map_zero, map_zero, C_0, zero_mul, sub_zero]
  · rw [polyVal_sub, hs, K.val_ofBase]

variable {k}

theorem listDot_shiftMatchRow {m' off l : ℕ} (hl : l < m') (cs ds dr : List k)
    (hcs : cs.length = m') (hds : ds.length = off) (hdr : dr.length = m') :
    listDot ((shiftMatchRow (nc := nc) (R := R) m' off l).map (algebraMap (K R nc) k))
        (cs ++ ds ++ dr) =
      cs.getD l 0 - dr.getD l 0 := by
  have hz : listDot ((List.replicate off (0 : K R nc)).map (algebraMap (K R nc) k)) ds = 0 := by
    rw [List.map_replicate, map_zero]
    clear hds
    induction off generalizing ds with
    | zero => simp
    | succ o ih =>
      cases ds with
      | nil => simp
      | cons d ds => simp [List.replicate_succ, ih]
  rw [shiftMatchRow, List.map_append, List.map_append,
    listDot_append (by simp [unitRow, hcs, hds]), listDot_append (by simp [unitRow, hcs]), hz,
    add_zero, listDot_neg_left, listDot_unitRow hl _ hcs, listDot_unitRow hl _ hdr]
  ring

variable (k)

/-- What `addC` describes: the solutions of `s` plus `Σⱼ cⱼ uⱼ`. -/
theorem addC_spec (s : PolySolution R nc (nc + n)) {m' : ℕ} (us : List (DensePoly (K R (nc + n))))
    (hus : us.length = m') (q : (Model k n)[X]) (cs : List k) (hcs : cs.length = m') :
    (∃ ds : List k, ds.length = (s.addC m' us).basis.length ∧
        q = listDot (ds.map fun d => C (algebraMap k (Model k n) d))
          ((s.addC m' us).basis.map (polyVal k)) ∧
        ∀ row ∈ (s.addC m' us).rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        q - listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (us.map (polyVal k)) =
          listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (s.basis.map (polyVal k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0 := by
  unfold PolySolution.addC
  dsimp only
  constructor
  · rintro ⟨dsn, hdsn, hq, hrows⟩
    obtain ⟨ds, dr, rfl, hds⟩ : ∃ ds dr, dsn = ds ++ dr ∧ ds.length = s.basis.length :=
      ⟨dsn.take s.basis.length, dsn.drop s.basis.length, (List.take_append_drop _ _).symm,
        by simp at hdsn; simp; omega⟩
    have hdr : dr.length = m' := by simp [hds, hus] at hdsn; omega
    have hdrc : dr = cs := by
      refine List.ext_getElem (by omega) fun l h1 h2 => ?_
      have h3 := hrows _ (List.mem_append_right _
        (List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩))
      rw [← List.append_assoc, listDot_shiftMatchRow (by omega) cs ds dr hcs hds hdr,
        sub_eq_zero] at h3
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h3
      exact h3.symm
    subst hdrc
    refine ⟨ds, hds, ?_, fun row hrow => ?_⟩
    · rw [hq, List.map_append, List.map_append, listDot_append (by simp [hds])]
      ring
    · have := hrows _ (List.mem_append_left _ (List.mem_map_of_mem hrow))
      rw [List.map_take, ← List.append_assoc, listDot_append_right (by
          simp only [List.length_take, List.length_append, List.length_map, hds, hcs]
          omega),
        listDot_take (by simp only [List.length_append, hds, hcs]; omega)] at this
      exact this
  · rintro ⟨ds, hds, hq, hrows⟩
    refine ⟨ds ++ cs, by simp [hds, hcs, hus], ?_, fun row hrow => ?_⟩
    · rw [List.map_append, List.map_append, listDot_append (by simp [hds]), ← hq]
      ring
    · rcases List.mem_append.mp hrow with hrow | hrow
      · obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
        rw [← List.append_assoc, listDot_append_right (by simp [hds, hcs]), List.map_take,
          listDot_take (by simp [hds, hcs])]
        exact hrows row' hrow'
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hrow
        rw [List.mem_range] at hl
        rw [← List.append_assoc, listDot_shiftMatchRow hl cs ds cs hcs hds hcs, sub_self]


/-- The values `Σₗ dₗ hₗ + Σⱼ cⱼ uⱼ` of an elimination at the parameters `cs`, over the `ds` that
satisfy its rows with `cs`. -/
def PolyElim.Values (e : PolyElim R nc (nc + n)) (cs : List k) (y : (Model k n)[X]) : Prop :=
  ∃ ds : List k, ds.length = e.basis.length ∧
    y = listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (e.basis.map (polyVal k)) +
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (e.offsets.map (polyVal k)) ∧
    ∀ row ∈ e.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0

variable {k}

/-- A row after one elimination step: `τ − τₐ σ` without coordinate `a`, for `σₐ = 1`. -/
theorem listDot_rowStep (τ σ : List (K R nc)) {L a : ℕ} (ha : a < L) (hσa : σ.getD a 0 = 1)
    (x : List k) (hx : x.length = L) :
    listDot ((rowStep L a σ τ).map (algebraMap (K R nc) k)) (x.eraseIdx a) =
      listDot (τ.map (algebraMap (K R nc) k)) x -
        algebraMap (K R nc) k (τ.getD a 0) * listDot (σ.map (algebraMap (K R nc) k)) x := by
  unfold rowStep
  split
  · rename_i hτa
    have h0 : τ.getD a 0 = 0 := beq_iff_eq.mp hτa
    have hsplit := listDot_eraseIdx (τ.map (algebraMap (K R nc) k)) x a (by omega)
    rw [getD_map_zero, h0, map_zero, zero_mul, add_zero, List.eraseIdx_map] at hsplit
    rw [h0, map_zero, zero_mul, sub_zero, hsplit]
  set ζ := (List.range L).map fun t => τ.getD t 0 - τ.getD a 0 * σ.getD t 0 with hζ
  have hsum : listDot (ζ.map (algebraMap (K R nc) k)) x = listDot
      (τ.map (algebraMap (K R nc) k)) x -
      algebraMap (K R nc) k (τ.getD a 0) * listDot (σ.map (algebraMap (K R nc) k)) x := by
    rw [listDot_eq_sum _ x hx, listDot_eq_sum _ x hx, listDot_eq_sum _ x hx, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [getD_map_zero, getD_map_zero, getD_map_zero, hζ, getD_map_range _ t.isLt, map_sub,
      map_mul]
    ring
  have hsplit := listDot_eraseIdx (ζ.map (algebraMap (K R nc) k)) x a (by omega)
  rw [getD_map_zero, hζ, getD_map_range _ ha, hσa, mul_one, sub_self, map_zero, zero_mul,
    add_zero, List.eraseIdx_map, ← hζ] at hsplit
  rw [← hsplit, hsum]


/-- A row whose entries are all `0` holds everywhere. -/
theorem listDot_map_of_not_any {ρ : List (K R nc)} (hz : ¬ ρ.any (· != 0) = true) (x : List k) :
    listDot (ρ.map (algebraMap (K R nc) k)) x = 0 := by
  refine listDot_of_forall_zero (fun y hy => ?_) _
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have : ¬ (t != 0) = true := fun h' => hz (List.any_eq_true.mpr ⟨t, ht, h'⟩)
  simp only [bne_iff_ne, ne_eq, not_not] at this
  rw [this, map_zero]

/-- The value of an elimination step: `V(e, d) = V(e', d without dₗ) + σ(x) h`, at `x = (c, d)`,
for `l = a − m`, `σ = ρ / ρₐ` with `σₐ = 1`, and `h` the basis element of `dₗ`. -/
theorem PolyElim.step_value (m : ℕ) (e : PolyElim R nc (nc + n)) (ρ : List (K R nc)) {a : ℕ}
    (hoff : e.offsets.length = m) (hma : m ≤ a) (haL : a < m + e.basis.length)
    (hσa : (ρ.map (· / ρ.getD a 0)).getD a 0 = 1) (cs ds : List k) (hcs : cs.length = m)
    (hds : ds.length = e.basis.length) :
    listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (e.basis.map (polyVal k)) +
        listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (e.offsets.map (polyVal k)) =
      listDot ((ds.eraseIdx (a - m)).map fun d => C (algebraMap k (Model k n) d))
          ((e.step m ρ a).basis.map (polyVal k)) +
        listDot (cs.map fun c => C (algebraMap k (Model k n) c))
          ((e.step m ρ a).offsets.map (polyVal k)) +
        C (algebraMap k (Model k n)
            (listDot ((ρ.map (· / ρ.getD a 0)).map (algebraMap (K R nc) k)) (cs ++ ds))) *
          polyVal k (e.basis.getD (a - m) 0) := by
  set σ := ρ.map (· / ρ.getD a 0) with hσ
  set r := e.basis.length with hr
  set hh := e.basis.getD (a - m) 0 with hhh
  have hlr : a - m < r := by omega
  have hml : m + (a - m) = a := by omega
  have hι0 : (fun d : k => C (algebraMap k (Model k n) d)) 0 = 0 := by simp
  set Bt := (List.range r).map fun l => subScale (e.basis.getD l 0) hh (σ.getD (m + l) 0)
    with hBt
  set Ut := (List.range m).map fun j => subScale (e.offsets.getD j 0) hh (σ.getD j 0) with hUt
  have hB : (e.step m ρ a).basis = Bt.eraseIdx (a - m) := rfl
  have hU : (e.step m ρ a).offsets = Ut := rfl
  have hBlen : (Bt.map (polyVal k)).length = r := by simp [hBt]
  have hUlen : (Ut.map (polyVal k)).length = m := by simp [hUt]
  have h1 : listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (Bt.map (polyVal k)) =
      listDot ((ds.eraseIdx (a - m)).map fun d => C (algebraMap k (Model k n) d))
        ((Bt.eraseIdx (a - m)).map (polyVal k)) := by
    rw [listDot_eraseIdx _ _ (a - m) (by rw [hBlen]; exact hlr),
      getD_map_of_zero Bt 0 (polyVal k) (polyVal_zero k), hBt, getD_map_range _ hlr,
      polyVal_subScale, hml, hσa, map_one, map_one, C_1, one_mul, sub_self, mul_zero, add_zero,
      List.eraseIdx_map, List.eraseIdx_map]
  have h2 : listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (e.basis.map (polyVal k)) =
      listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (Bt.map (polyVal k)) +
        (∑ j : Fin r, C (algebraMap k (Model k n)
          (algebraMap (K R nc) k (σ.getD (m + j) 0) * ds.getD j 0))) * polyVal k hh := by
    rw [listDot_eq_sum _ _ hBlen, listDot_eq_sum _ (e.basis.map (polyVal k))
      (show (e.basis.map (polyVal k)).length = r by simp [hr]),
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getD_map_of_zero Bt 0 (polyVal k) (polyVal_zero k), hBt, getD_map_range _ j.isLt,
      polyVal_subScale, getD_map_of_zero e.basis 0 (polyVal k) (polyVal_zero k),
      getD_map_of_zero ds 0 _ hι0, map_mul, map_mul]
    ring
  have h3 : listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (e.offsets.map (polyVal k)) =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Ut.map (polyVal k)) +
        (∑ j : Fin m, C (algebraMap k (Model k n)
          (algebraMap (K R nc) k (σ.getD j 0) * cs.getD j 0))) * polyVal k hh := by
    rw [listDot_eq_sum _ _ hUlen, listDot_eq_sum _ (e.offsets.map (polyVal k))
      (show (e.offsets.map (polyVal k)).length = m by simp [hoff]),
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getD_map_of_zero Ut 0 (polyVal k) (polyVal_zero k), hUt, getD_map_range _ j.isLt,
      polyVal_subScale, getD_map_of_zero e.offsets 0 (polyVal k) (polyVal_zero k),
      getD_map_of_zero cs 0 _ hι0, map_mul, map_mul]
    ring
  have h4 : listDot (σ.map (algebraMap (K R nc) k)) (cs ++ ds) =
      ∑ j : Fin m, algebraMap (K R nc) k (σ.getD j 0) * cs.getD j 0 +
        ∑ j : Fin r, algebraMap (K R nc) k (σ.getD (m + j) 0) * ds.getD j 0 := by
    rw [listDot_eq_sum _ (cs ++ ds) (by simp [hcs, hds, hr] : (cs ++ ds).length = m + r),
      Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [getD_map_zero, Fin.val_castAdd, getD_append_left' _ _ _ (by omega)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [getD_map_zero, Fin.val_natAdd, getD_append_right' _ _ _ (by omega), hcs,
        Nat.add_sub_cancel_left]
  rw [hB, hU, ← h1, h2, h3, h4, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  ring

/-- A pivot that `findPivot` finds: a row of the list, with a nonzero coefficient at `a`, for
`m ≤ a < L`. -/
theorem findPivot_some {m L : ℕ} {rows : List (List (K R nc))} {ρ : List (K R nc)} {a : ℕ}
    (h : findPivot m L rows = some (ρ, a)) : ρ ∈ rows ∧ m ≤ a ∧ a < L ∧ ρ.getD a 0 ≠ 0 := by
  unfold findPivot at h
  obtain ⟨l₁, ρ', l₂, hrows, hf, -⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨a', hfind, heq⟩ := Option.map_eq_some_iff.mp hf
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hp := List.find?_some hfind
  have hmem := List.mem_of_find?_eq_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hp
  exact ⟨by rw [hrows]; simp, hp.1, List.mem_range.mp hmem, hp.2⟩

/-- One elimination step keeps the values: a solution loses its coordinate `a`, and a solution of
the step gets it back as `−Σ_{j ≠ a} σⱼ xⱼ`. -/
theorem PolyElim.step_values (m : ℕ) (e : PolyElim R nc (nc + n)) {ρ : List (K R nc)} {a : ℕ}
    (hoff : e.offsets.length = m) (hρ : ρ ∈ e.rows) (hma : m ≤ a)
    (haL : a < m + e.basis.length) (hρa : ρ.getD a 0 ≠ 0) (cs : List k) (hcs : cs.length = m)
    (y : (Model k n)[X]) : (e.step m ρ a).Values k cs y ↔ e.Values k cs y := by
  have hσa : (ρ.map (· / ρ.getD a 0)).getD a 0 = 1 := by
    rw [getD_map_of_zero ρ 0 (· / ρ.getD a 0) (zero_div _)]
    exact div_self hρa
  set σ := ρ.map (· / ρ.getD a 0) with hσ
  have hs : ∀ x : List k, listDot (σ.map (algebraMap (K R nc) k)) x =
      listDot (ρ.map (algebraMap (K R nc) k)) x / algebraMap (K R nc) k (ρ.getD a 0) := by
    intro x
    rw [hσ, List.map_map, listDot_comm, listDot_comm (ρ.map _)]
    rw [show ((algebraMap (K R nc) k) ∘ fun t => t / ρ.getD a 0) =
      fun t => algebraMap (K R nc) k t / algebraMap (K R nc) k (ρ.getD a 0) from
        funext fun t => by simp [map_div₀]]
    exact listDot_div' x ρ (algebraMap (K R nc) k) _
  have hblen : (e.step m ρ a).basis.length = e.basis.length - 1 := by
    simp only [PolyElim.step, List.length_eraseIdx, List.length_map, List.length_range]
    rw [ite_eq_left (by omega)]
  have hrows : (e.step m ρ a).rows =
      (e.rows.map (rowStep (m + e.basis.length) a σ)).filter fun τ => τ.any (· != 0) := rfl
  constructor
  · rintro ⟨ds', hds', hy, hrows'⟩
    have hl' : a - m ≤ ds'.length := by rw [hds', hblen]; omega
    set d₀ := -listDot (σ.map (algebraMap (K R nc) k)) (cs ++ ds'.insertIdx (a - m) 0) with hd₀
    have hlen : ∀ v : k, (ds'.insertIdx (a - m) v).length = e.basis.length := fun v => by
      rw [List.length_insertIdx, ite_eq_left hl', hds', hblen]
      omega
    have hera : ∀ v : k, (cs ++ ds'.insertIdx (a - m) v).eraseIdx a = cs ++ ds' := fun v => by
      rw [List.eraseIdx_append_of_length_le (by omega), hcs, List.eraseIdx_insertIdx_self]
    have hget : ∀ v : k, (cs ++ ds'.insertIdx (a - m) v).getD a 0 = v := fun v => by
      rw [getD_append_right' _ _ _ (by omega), hcs, List.getD_eq_getElem?_getD,
        List.getElem?_insertIdx, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hl']
      rfl
    have hs0 : listDot (σ.map (algebraMap (K R nc) k)) (cs ++ ds'.insertIdx (a - m) d₀) = 0 := by
      have e1 := listDot_eraseIdx (σ.map (algebraMap (K R nc) k))
        (cs ++ ds'.insertIdx (a - m) d₀) a (by simp only [List.length_append, hlen]; omega)
      have e2 := listDot_eraseIdx (σ.map (algebraMap (K R nc) k))
        (cs ++ ds'.insertIdx (a - m) 0) a (by simp only [List.length_append, hlen]; omega)
      rw [hera, hget, getD_map_zero, hσa, map_one, one_mul] at e1
      rw [hera, hget, mul_zero, add_zero] at e2
      rw [e1, hd₀, ← e2]
      ring
    refine ⟨ds'.insertIdx (a - m) d₀, hlen d₀, ?_, fun τ hτ => ?_⟩
    · rw [hy, PolyElim.step_value m e ρ hoff hma haL hσa cs _ hcs (hlen d₀),
        List.eraseIdx_insertIdx_self, ← hσ, hs0, map_zero, C_0, zero_mul, add_zero]
    · have h1 := listDot_rowStep τ σ haL hσa (cs ++ ds'.insertIdx (a - m) d₀)
        (by simp only [List.length_append, hlen]; omega)
      rw [hera, hs0, mul_zero, sub_zero] at h1
      rw [← h1]
      by_cases hz : (rowStep (m + e.basis.length) a σ τ).any (· != 0) = true
      · exact hrows' _ (by
          rw [hrows]
          exact List.mem_filter.mpr ⟨List.mem_map_of_mem hτ, hz⟩)
      · exact listDot_map_of_not_any hz _
  · rintro ⟨ds, hds, hy, hrows0⟩
    have hs0 : listDot (σ.map (algebraMap (K R nc) k)) (cs ++ ds) = 0 := by
      rw [hs, hrows0 ρ hρ, zero_div]
    refine ⟨ds.eraseIdx (a - m), ?_, ?_, fun τ' hτ' => ?_⟩
    · rw [List.length_eraseIdx, ite_eq_left (by omega), hds, hblen]
    · rw [hy, PolyElim.step_value m e ρ hoff hma haL hσa cs ds hcs hds, ← hσ, hs0, map_zero,
        C_0, zero_mul, add_zero]
    · rw [hrows] at hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hτ')
      have h1 := listDot_rowStep τ σ haL hσa (cs ++ ds) (by simp [hcs, hds])
      rw [List.eraseIdx_append_of_length_le (by omega), hcs] at h1
      rw [h1, hrows0 τ hτ, hs0, mul_zero, sub_zero]

/-- Elimination keeps the values and the number of offsets. -/
theorem PolyElim.run_values (m : ℕ) : ∀ (fuel : ℕ) (e : PolyElim R nc (nc + n)),
    e.offsets.length = m →
    (e.run m fuel).offsets.length = m ∧
      ∀ cs : List k, cs.length = m → ∀ y, (e.run m fuel).Values k cs y ↔ e.Values k cs y
  | 0, e, h => ⟨h, fun _ _ _ => Iff.rfl⟩
  | fuel + 1, e, h => by
    unfold PolyElim.run
    split
    · exact ⟨h, fun _ _ _ => Iff.rfl⟩
    · rename_i ρ a hp
      obtain ⟨hρ, hma, haL, hρa⟩ := findPivot_some hp
      have hoff' : (e.step m ρ a).offsets.length = m := by simp [PolyElim.step]
      obtain ⟨h1, h2⟩ := PolyElim.run_values m fuel (e.step m ρ a) hoff'
      exact ⟨h1, fun cs hcs y =>
        (h2 cs hcs y).trans (e.step_values m h hρ hma haL hρa cs hcs y)⟩

/-- **Reduction keeps the solutions.** For `m` parameters, the reduced solutions describe the
same values, at every `cs`, as the original ones. -/
theorem PolySolution.reduce_values (m : ℕ) (s : PolySolution R nc (nc + n)) (cs : List k)
    (hcs : cs.length = m) (q : (Model k n)[X]) :
    (∃ ds : List k, ds.length = (s.reduce m).basis.length ∧
        q = listDot (ds.map fun d => C (algebraMap k (Model k n) d))
          ((s.reduce m).basis.map (polyVal k)) ∧
        ∀ row ∈ (s.reduce m).rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        q = listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (s.basis.map (polyVal k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0 := by
  obtain ⟨hoff, hval⟩ := PolyElim.run_values (k := k) m s.basis.length
    ⟨s.basis, List.replicate m 0, s.rows⟩ (by simp)
  unfold PolySolution.reduce
  dsimp only
  generalize PolyElim.run m s.basis.length ⟨s.basis, List.replicate m 0, s.rows⟩ = e
    at hoff hval ⊢
  rw [addC_spec k _ _ hoff q cs hcs]
  have hfilter : ∀ ds : List k,
      (∀ row ∈ e.rows.filter fun ρ => ρ.any (· != 0),
        listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0) ↔
      ∀ row ∈ e.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0 := by
    intro ds
    refine ⟨fun h row hrow => ?_, fun h row hrow => h row (List.mem_of_mem_filter hrow)⟩
    by_cases hz : row.any (· != 0) = true
    · exact h row (List.mem_filter.mpr ⟨hrow, hz⟩)
    · exact listDot_map_of_not_any hz _
  have hzero : listDot (cs.map fun c => C (algebraMap k (Model k n) c))
      ((List.replicate m (0 : DensePoly (K R (nc + n)))).map (polyVal k)) = 0 := by
    rw [listDot_comm]
    refine listDot_of_forall_zero (fun x hx => ?_) _
    rw [List.map_replicate, polyVal_zero] at hx
    exact List.eq_of_mem_replicate hx
  have := hval cs hcs q
  unfold PolyElim.Values at this
  simp only [hzero, add_zero] at this
  rw [← this]
  simp only [hfilter, sub_eq_iff_eq_add]

theorem coeff_subScale_eq_zero {h u : DensePoly (K R (nc + n))} (c : K R nc) {j : ℕ}
    (hh : h.coeff j = 0) (hu : u.coeff j = 0) : (subScale h u c).coeff j = 0 := by
  unfold subScale
  split
  · exact hh
  · rw [← Bridge.coeff_toPolynomial, Bridge.toPolynomial_sub, Bridge.toPolynomial_scale,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Bridge.coeff_toPolynomial,
      Bridge.coeff_toPolynomial, hh, hu, mul_zero, sub_zero]

/-- Elimination keeps the basis and the offsets vanishing below `i`. -/
theorem PolyElim.run_vanish (m i : ℕ) : ∀ (fuel : ℕ) (e : PolyElim R nc (nc + n)),
    (∀ h ∈ e.basis ++ e.offsets, ∀ j < i, h.coeff j = 0) →
      ∀ h ∈ (e.run m fuel).basis ++ (e.run m fuel).offsets, ∀ j < i, h.coeff j = 0
  | 0, _, he => he
  | fuel + 1, e, he => by
    unfold PolyElim.run
    split
    · exact he
    · rename_i ρ a _
      refine PolyElim.run_vanish m i fuel _ ?_
      have hget : ∀ (l : List (DensePoly (K R (nc + n)))), (∀ h ∈ l, ∀ j < i, h.coeff j = 0) →
          ∀ t, ∀ j < i, (l.getD t 0).coeff j = 0 := by
        intro l hl t j hj
        rw [List.getD_eq_getElem?_getD]
        cases hlt : l[t]? with
        | none => simp
        | some h => exact hl h (List.mem_of_getElem? hlt) j hj
      have hb := hget e.basis fun h hm => he h (List.mem_append_left _ hm)
      have ho := hget e.offsets fun h hm => he h (List.mem_append_right _ hm)
      intro h hh j hj
      rcases List.mem_append.mp hh with hh | hh
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_eraseIdx hh)
        exact coeff_subScale_eq_zero _ (hb l j hj) (hb (a - m) j hj)
      · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hh
        exact coeff_subScale_eq_zero _ (ho l j hj) (hb (a - m) j hj)

end Reduce

section Cancel

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

/-- The invariant of `cancelLoop` after the coefficients from `i` up: the basis vanishes below
`i`, every row is over the parameters so far, and the equations in degrees `i` and up hold exactly
when the coefficients of `q` there are a combination of the basis that satisfies the rows. -/
def CancelInv (b : DensePoly (K R (nc + n))) (Gs : List (DensePoly (K R (nc + n)))) (N i : ℕ)
    (acc : PolySolution R nc (nc + n)) : Prop :=
  (∀ h ∈ acc.basis, ∀ j < i, h.coeff j = 0) ∧
  (∀ row ∈ acc.rows, row.length ≤ Gs.length + acc.basis.length) ∧
  ∀ (q : (Model k n)[X]) (cs : List k), cs.length = Gs.length → q.natDegree ≤ N →
    ((∀ j, i ≤ j → (modelL k v m b q).coeff j =
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff j) ↔
      ∃ ds : List k, ds.length = acc.basis.length ∧
        (∀ j, i ≤ j → q.coeff j = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
          (acc.basis.map (polyVal k))).coeff j) ∧
        ∀ row ∈ acc.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0)

variable {k v m}

theorem coeff_listDot_basis {basis : List (DensePoly (K R (nc + n)))} {ds : List k} (j : ℕ) :
    (listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (basis.map (polyVal k))).coeff j =
      listDot (ds.map (algebraMap k (Model k n))) (basis.map fun h => K.val k (h.coeff j)) := by
  rw [coeff_listDot_C, List.map_map]
  congr 1
  exact List.map_congr_left fun h _ => coeff_polyVal k h j

theorem listDot_eq_zero_of_coeff {basis : List (DensePoly (K R (nc + n)))} {ds : List k} {j : ℕ}
    (h : ∀ h ∈ basis, h.coeff j = 0) :
    listDot (ds.map (algebraMap k (Model k n))) (basis.map fun h => K.val k (h.coeff j)) = 0 := by
  have hz : (basis.map fun h => K.val k (h.coeff j)) = basis.map fun _ => 0 :=
    List.map_congr_left fun x hx => by rw [h x hx]; exact map_zero _
  rw [hz, listDot_map_zero]

/-- One step of the cancellation cases keeps the invariant, given the equation in degree `i` as
the equation over `F` that `solve` answers. -/
theorem cancelStepRaw_inv {b : DensePoly (K R (nc + n))} {Gs : List (DensePoly (K R (nc + n)))}
    {N : ℕ}
    {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
        (hs : ∀ f gs, (solve f gs).Exact k v f gs)
    {beta : ℕ → K R (nc + n)} {rho : ℕ → DensePoly (K R (nc + n)) → K R (nc + n)} {i : ℕ}
        {acc : PolySolution R nc (nc + n)}
    (hinv : CancelInv k v m b Gs N (i + 1) acc)
    (hi : ∀ (q : (Model k n)[X]) (cs ds : List k), cs.length = Gs.length →
      ds.length = acc.basis.length →
      q.coeff (i + 1) = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
        (acc.basis.map (polyVal k))).coeff (i + 1) →
      ((modelL k v m b q).coeff i =
          (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff i ↔
        modelDer (fun i => K.val k (v i)) (q.coeff i) + K.val k (beta i) * q.coeff i =
          listDot ((cs ++ ds).map (algebraMap k (Model k n)))
            ((Gs.map (·.coeff i) ++ acc.basis.map (rho i)).map (K.val k)))) :
    CancelInv k v m b Gs N i (cancelStepRaw solve beta rho Gs i acc) := by
  obtain ⟨hzero, hlen, heqv⟩ := hinv
  unfold cancelStepRaw
  generalize hsdef : solve (beta i) (Gs.map (·.coeff i) ++ acc.basis.map (rho i)) = s
  have hsx := hs (beta i) (Gs.map (·.coeff i) ++ acc.basis.map (rho i))
  rw [hsdef] at hsx
  dsimp only
  -- the coefficients of the new basis
  have hnew : ∀ (ds' : List k) (j : ℕ), (listDot (ds'.map fun d => C (algebraMap k (Model k n) d))
      ((s.basis.map (DensePoly.monomial i)).map (polyVal k))).coeff j =
        if j = i then listDot (ds'.map (algebraMap k (Model k n))) (s.basis.map (K.val k))
        else 0 := by
    intro ds' j
    rw [coeff_listDot_basis, List.map_map]
    split_ifs with hj
    · subst hj
      congr 1
      exact List.map_congr_left fun h _ => by simp
    · rw [← listDot_map_zero (ds'.map (algebraMap k (Model k n))) s.basis]
      congr 1
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply, DensePoly.coeff_monomial, hj, ↓reduceIte]
      exact map_zero _
  have hsplit : ∀ (ds ds' : List k), ds.length = acc.basis.length → ∀ j,
      (listDot ((ds ++ ds').map fun d => C (algebraMap k (Model k n) d))
        ((acc.basis ++ s.basis.map (DensePoly.monomial i)).map (polyVal k))).coeff j =
      (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
        (acc.basis.map (polyVal k))).coeff j +
      (if j = i then listDot (ds'.map (algebraMap k (Model k n))) (s.basis.map (K.val k))
        else 0) := by
    intro ds ds' hds j
    rw [List.map_append, List.map_append, listDot_append (by simp [hds]), coeff_add, hnew]
  refine ⟨fun h hh j hj => ?_, fun row hrow => ?_, fun q cs hcs hq => ⟨fun heqs => ?_, ?_⟩⟩
  · rcases List.mem_append.mp hh with hh | hh
    · exact hzero h hh j (by omega)
    · obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh
      simp only [DensePoly.coeff_monomial, show j ≠ i by omega, ↓reduceIte]
      rfl
  · rcases List.mem_append.mp hrow with hrow | hrow
    · have := hlen row hrow
      simp only [List.length_append, List.length_map]
      omega
    · obtain ⟨row', -, rfl⟩ := List.mem_map.mp hrow
      simp only [List.length_take, List.length_append, List.length_map]
      omega
  · obtain ⟨ds, hds, hcoef, hrows⟩ := (heqv q cs hcs hq).mp fun j hj => heqs j (by omega)
    have h1 := (hi q cs ds hcs hds (hcoef (i + 1) le_rfl)).mp (heqs i le_rfl)
    obtain ⟨ds', hds', hqi, hrows'⟩ := (hsx (q.coeff i) (cs ++ ds) (by simp [hcs, hds])).mp h1
    refine ⟨ds ++ ds', by simp [hds, hds'], fun j hj => ?_, fun row hrow => ?_⟩
    · rw [hsplit ds ds' hds j]
      split_ifs with hji
      · subst hji
        rw [coeff_listDot_basis, listDot_eq_zero_of_coeff fun h hh => hzero h hh j (by omega),
          zero_add, hqi]
      · rw [add_zero]
        exact hcoef j (by omega)
    · rcases List.mem_append.mp hrow with hrow | hrow
      · rw [← List.append_assoc, listDot_append_right (by
          rw [List.length_map]
          have := hlen row hrow
          simp only [List.length_append]
          omega)]
        exact hrows row hrow
      · obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
        have hM : (cs ++ (ds ++ ds')).length ≤
            Gs.length + acc.basis.length + s.basis.length := by
          simp only [List.length_append, hcs, hds, hds']
          omega
        rw [List.map_take, listDot_take hM, ← List.append_assoc]
        exact hrows' row' hrow'
  · rintro ⟨dsn, hdsn, hcoef, hrows⟩
    obtain ⟨ds, ds', rfl, hds⟩ : ∃ ds ds', dsn = ds ++ ds' ∧ ds.length = acc.basis.length :=
      ⟨dsn.take acc.basis.length, dsn.drop acc.basis.length, (List.take_append_drop _ _).symm,
        by simp at hdsn; simp; omega⟩
    have hds' : ds'.length = s.basis.length := by simp [hds] at hdsn; omega
    have hcoef' : ∀ j, i + 1 ≤ j → q.coeff j = (listDot (ds.map fun d =>
        C (algebraMap k (Model k n) d)) (acc.basis.map (polyVal k))).coeff j := by
      intro j hj
      have := hcoef j (by omega)
      rwa [hsplit ds ds' hds j, ite_eq_right (by omega : j ≠ i), add_zero] at this
    have hold := (heqv q cs hcs hq).mpr ⟨ds, hds, hcoef', fun row hrow => by
      have := hrows row (List.mem_append_left _ hrow)
      rwa [← List.append_assoc, listDot_append_right (by
        rw [List.length_map]
        have := hlen row hrow
        simp only [List.length_append]
        omega)] at this⟩
    have hqi : q.coeff i = listDot (ds'.map (algebraMap k (Model k n)))
        (s.basis.map (K.val k)) := by
      have := hcoef i le_rfl
      rwa [hsplit ds ds' hds i, ite_eq_left rfl, coeff_listDot_basis,
        listDot_eq_zero_of_coeff fun h hh => hzero h hh i (by omega), zero_add] at this
    have h1 := (hsx (q.coeff i) (cs ++ ds) (by simp [hcs, hds])).mpr ⟨ds', hds', hqi,
      fun row hrow => by
        have := hrows _ (List.mem_append_right _ (List.mem_map_of_mem hrow))
        rwa [List.map_take, listDot_take (by simp only [List.length_append, hcs, hds, hds']; omega),
          ← List.append_assoc] at this⟩
    have hi' := (hi q cs ds hcs hds (hcoef' (i + 1) le_rfl)).mpr h1
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact hi'
    · exact hold j hlt

/-- Reduction keeps the invariant of `cancelLoop`. -/
theorem cancelInv_reduce {b : DensePoly (K R (nc + n))} {Gs : List (DensePoly (K R (nc + n)))}
    {N i : ℕ}
    {acc : PolySolution R nc (nc + n)} (h : CancelInv k v m b Gs N i acc) :
    CancelInv k v m b Gs N i (acc.reduce Gs.length) := by
  obtain ⟨hzero, hlen, heqv⟩ := h
  obtain ⟨hoff, -⟩ := PolyElim.run_values (k := k) Gs.length acc.basis.length
    ⟨acc.basis, List.replicate Gs.length 0, acc.rows⟩ (by simp)
  refine ⟨?_, ?_, fun q cs hcs hq => (heqv q cs hcs hq).trans ?_⟩
  · unfold PolySolution.reduce PolySolution.addC
    dsimp only
    refine PolyElim.run_vanish Gs.length i _ _ fun h hh j hj => ?_
    rcases List.mem_append.mp hh with hh | hh
    · exact hzero h hh j hj
    · rw [List.eq_of_mem_replicate hh]
      exact DensePoly.coeff_zero j
  · unfold PolySolution.reduce PolySolution.addC
    dsimp only
    intro row hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨row', -, rfl⟩ := List.mem_map.mp hrow
      rw [List.length_append, hoff]
      exact (List.length_take_le _ _).trans (by omega)
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hrow
      simp only [shiftMatchRow, unitRow, List.length_append, List.length_map, List.length_range,
        List.length_replicate, hoff]
      omega
  · constructor
    · rintro ⟨ds, hds, hco, hrows⟩
      obtain ⟨ds', hds', hq', hrows'⟩ :=
        (PolySolution.reduce_values Gs.length acc cs hcs _).mpr ⟨ds, hds, rfl, hrows⟩
      exact ⟨ds', hds', fun j hj => (hco j hj).trans (by rw [hq']), hrows'⟩
    · rintro ⟨ds', hds', hco, hrows'⟩
      obtain ⟨ds, hds, hq, hrows⟩ :=
        (PolySolution.reduce_values Gs.length acc cs hcs _).mp ⟨ds', hds', rfl, hrows'⟩
      exact ⟨ds, hds, fun j hj => (hco j hj).trans (by rw [hq]), hrows⟩

/-- One step of the cancellation cases keeps the invariant, after the reduction. -/
theorem cancelStep_inv {b : DensePoly (K R (nc + n))} {Gs : List (DensePoly (K R (nc + n)))} {N : ℕ}
    {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
        (hs : ∀ f gs, (solve f gs).Exact k v f gs)
    {beta : ℕ → K R (nc + n)} {rho : ℕ → DensePoly (K R (nc + n)) → K R (nc + n)} {i : ℕ}
        {acc : PolySolution R nc (nc + n)}
    (hinv : CancelInv k v m b Gs N (i + 1) acc)
    (hi : ∀ (q : (Model k n)[X]) (cs ds : List k), cs.length = Gs.length →
      ds.length = acc.basis.length →
      q.coeff (i + 1) = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
        (acc.basis.map (polyVal k))).coeff (i + 1) →
      ((modelL k v m b q).coeff i =
          (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff i ↔
        modelDer (fun i => K.val k (v i)) (q.coeff i) + K.val k (beta i) * q.coeff i =
          listDot ((cs ++ ds).map (algebraMap k (Model k n)))
            ((Gs.map (·.coeff i) ++ acc.basis.map (rho i)).map (K.val k)))) :
    CancelInv k v m b Gs N i (cancelStep solve beta rho Gs i acc) :=
  cancelInv_reduce (cancelStepRaw_inv hs hinv hi)

end Cancel

section Exact

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))

theorem polyVal_of_size_le_one {b : DensePoly (K R (nc + n))} (hb : b.size ≤ 1) :
    polyVal k b = C (K.val k (b.coeff 0)) := by
  ext j
  rw [coeff_polyVal, coeff_C]
  split_ifs with hj
  · rw [hj]
  · rw [DensePoly.coeff_eq_zero_of_size_le b (by omega)]
    exact map_zero _

theorem natDegree_modelL_le (m : Monomial (K R (nc + n))) {b : DensePoly (K R (nc + n))}
    (hb : b.size ≤ 1)
    (q : (Model k n)[X]) : (modelL k v m b q).natDegree ≤ q.natDegree := by
  rw [modelL, polyVal_of_size_le_one k hb]
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_modelL_delta k v m q) (natDegree_C_mul_le _ _))

/-- The coefficients above `N`, where `q` vanishes: the start of the cancellation cases. -/
theorem cancelInv_top (m : Monomial (K R (nc + n))) {b : DensePoly (K R (nc + n))} (hb : b.size ≤ 1)
    (Gs : List (DensePoly (K R (nc + n)))) (N : ℕ) :
    CancelInv k v m b Gs N (N + 1) ⟨[], topRows (nc := nc) Gs N⟩ := by
  have htop : ∀ (q : (Model k n)[X]), q.natDegree ≤ N → ∀ j, N + 1 ≤ j →
      (modelL k v m b q).coeff j = 0 := fun q hq j hj =>
    coeff_eq_zero_of_natDegree_lt ((natDegree_modelL_le k v m hb q).trans_lt (by omega))
  have hmem : ∀ row, row ∈ topRows (nc := nc) Gs N ↔
      ∃ i, (i < maxSize Gs ∧ N < i) ∧ row ∈ constRows (nc := nc) (nc + n) (Gs.map (·.coeff i)) := by
    intro row
    simp only [topRows, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h hh => by simp at hh, fun row hrow => ?_, fun q cs hcs hq => ?_⟩
  · obtain ⟨i, -, hrow⟩ := (hmem row).mp hrow
    rw [constRows_length n _ row hrow]
    simp
  · constructor
    · intro heqs
      refine ⟨[], rfl, fun j hj => ?_, fun row hrow => ?_⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
      · obtain ⟨i, ⟨-, hNi⟩, hrow⟩ := (hmem row).mp hrow
        have h1 := heqs i (by omega)
        rw [htop q hq i (by omega), coeff_listDot_basis] at h1
        rw [List.append_nil]
        have e : (Gs.map fun G => K.val k (G.coeff i)) = (Gs.map (·.coeff i)).map (K.val k) := by
          rw [List.map_map]
          rfl
        rw [e] at h1
        exact (constRows_spec k n _ cs (by simp [hcs])).mp h1.symm row hrow
    · rintro ⟨ds, hds, -, hrows⟩
      have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hds
      subst hds0
      intro j hj
      rw [htop q hq j hj, coeff_listDot_basis]
      have e : (Gs.map fun G => K.val k (G.coeff j)) = (Gs.map (·.coeff j)).map (K.val k) := by
        rw [List.map_map]
        rfl
      rw [e]
      by_cases hjs : j < maxSize Gs
      · refine ((constRows_spec k n _ cs (by simp [hcs])).mpr fun row hrow => ?_).symm
        have := hrows row ((hmem row).mpr ⟨j, ⟨hjs, by omega⟩, hrow⟩)
        simpa using this
      · have hz : (Gs.map (·.coeff j)).map (K.val k) = Gs.map fun _ => 0 := by
          rw [List.map_map]
          refine List.map_congr_left fun P hP => ?_
          simp only [Function.comp_apply]
          rw [DensePoly.coeff_eq_zero_of_size_le P (by
            have := le_foldr_max (List.mem_map_of_mem (f := (·.size)) hP)
            unfold maxSize at hjs
            omega)]
          exact map_zero _
        rw [hz, listDot_map_zero]

variable {k v}

/-- The invariant at `0` is the specification. -/
theorem exact_of_cancelInv {m : Monomial (K R (nc + n))} {b : DensePoly (K R (nc + n))}
    {Gs : List (DensePoly (K R (nc + n)))} {N : ℕ} {acc : PolySolution R nc (nc + n)}
    (h : CancelInv k v m b Gs N 0 acc) : acc.Exact k v m b Gs N := by
  intro q cs hcs hq
  obtain ⟨-, -, heqv⟩ := h
  have hq' := heqv q cs hcs hq
  constructor
  · intro hL
    obtain ⟨ds, hds, hcoef, hrows⟩ := hq'.mp fun j _ => by rw [hL]
    refine ⟨ds, hds, ?_, hrows⟩
    ext j
    exact hcoef j (Nat.zero_le j)
  · rintro ⟨ds, hds, hqd, hrows⟩
    have h1 := hq'.mpr ⟨ds, hds, fun j _ => by rw [hqd], hrows⟩
    ext j
    exact h1 j (Nat.zero_le j)

/-- `cancelLoop` keeps the invariant down to `0`. -/
theorem cancelLoop_inv {m : Monomial (K R (nc + n))} {b : DensePoly (K R (nc + n))}
    {Gs : List (DensePoly (K R (nc + n)))} {N : ℕ} {solve : K R (nc + n) → List (K R (nc + n))
        → Solution R nc (nc + n)}
    (hs : ∀ f gs, (solve f gs).Exact k v f gs) {beta : ℕ → K R (nc + n)}
    {rho : ℕ → DensePoly (K R (nc + n)) → K R (nc + n)}
    (hi : ∀ (i : ℕ) (acc : PolySolution R nc (nc + n)) (q : (Model k n)[X]) (cs ds : List k),
      cs.length = Gs.length → ds.length = acc.basis.length →
      q.coeff (i + 1) = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
        (acc.basis.map (polyVal k))).coeff (i + 1) →
      ((modelL k v m b q).coeff i =
          (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff i ↔
        modelDer (fun i => K.val k (v i)) (q.coeff i) + K.val k (beta i) * q.coeff i =
          listDot ((cs ++ ds).map (algebraMap k (Model k n)))
            ((Gs.map (·.coeff i) ++ acc.basis.map (rho i)).map (K.val k)))) :
    ∀ (i : ℕ) (acc : PolySolution R nc (nc + n)), CancelInv k v m b Gs N i acc →
      CancelInv k v m b Gs N 0 (cancelLoop solve beta rho Gs i acc)
  | 0, _, h => h
  | i + 1, acc, h => cancelLoop_inv hs hi i _ (cancelStep_inv hs h (hi i acc))

/-- The equation in degree `i` for a primitive `θ`: `qᵢ′ + b qᵢ = Gᵢ − (i + 1) θ′ qᵢ₊₁`. -/
theorem cancelEq_prim {w₀ : K R (nc + n)} {b : DensePoly (K R (nc + n))} (hb : b.size ≤ 1)
    (Gs : List (DensePoly (K R (nc + n)))) (i : ℕ) (acc : PolySolution R nc (nc + n))
        (q : (Model k n)[X])
    (cs ds : List k) (hcs : cs.length = Gs.length) (_ : ds.length = acc.basis.length)
    (hq : q.coeff (i + 1) = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
      (acc.basis.map (polyVal k))).coeff (i + 1)) :
    (modelL k v (.prim w₀) b q).coeff i =
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff i ↔
      modelDer (fun i => K.val k (v i)) (q.coeff i) + K.val k (b.coeff 0) * q.coeff i =
        listDot ((cs ++ ds).map (algebraMap k (Model k n)))
          ((Gs.map (·.coeff i) ++ acc.basis.map
            fun h => -(((i + 1 : ℕ) : K R (nc + n)) * w₀ * h.coeff (i + 1))).map (K.val k)) := by
  have hrho : (acc.basis.map fun h => -(((i + 1 : ℕ) : K R (nc + n)) * w₀ * h.coeff (i + 1))).map
      (K.val k) = acc.basis.map fun h =>
        (-(((i + 1 : ℕ) : Model k n) * K.val k w₀)) * K.val k (h.coeff (i + 1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun h _ => ?_
    simp only [Function.comp_apply, map_neg, map_mul, map_natCast]
    ring
  rw [coeff_listDot_basis] at hq
  rw [modelL, polyVal_of_size_le_one k hb, Monomial.deriv, polyVal_C, coeff_add,
    coeff_polyDelta_prim, coeff_C_mul, coeff_listDot_basis, List.map_append, List.map_append,
    listDot_append (by simp [hcs]), hrho, listDot_map_mul, ← hq]
  have e : (Gs.map fun G => K.val k (G.coeff i)) = (Gs.map (·.coeff i)).map (K.val k) := by
    rw [List.map_map]
    rfl
  rw [e]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- The equation in degree `i` for `θ′ = w θ`: `qᵢ′ + (b + i w) qᵢ = Gᵢ`. -/
theorem cancelEq_hexp {w₀ : K R (nc + n)} {b : DensePoly (K R (nc + n))} (hb : b.size ≤ 1)
    (Gs : List (DensePoly (K R (nc + n)))) (i : ℕ) (acc : PolySolution R nc (nc + n))
        (q : (Model k n)[X])
    (cs ds : List k) (hcs : cs.length = Gs.length) (_ : ds.length = acc.basis.length)
    (_ : q.coeff (i + 1) = (listDot (ds.map fun d => C (algebraMap k (Model k n) d))
      (acc.basis.map (polyVal k))).coeff (i + 1)) :
    (modelL k v (.hexp w₀) b q).coeff i =
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k))).coeff i ↔
      modelDer (fun i => K.val k (v i)) (q.coeff i) +
          K.val k (b.coeff 0 + (i : K R (nc + n)) * w₀) * q.coeff i =
        listDot ((cs ++ ds).map (algebraMap k (Model k n)))
          ((Gs.map (·.coeff i) ++ acc.basis.map fun _ => (0 : K R (nc + n))).map (K.val k)) := by
  have hrho : (acc.basis.map fun _ => (0 : K R (nc + n))).map (K.val k) = acc.basis.map fun _
      => 0 := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => map_zero _
  rw [modelL, polyVal_of_size_le_one k hb, Monomial.deriv, polyVal_monomial,
    ← C_mul_X_pow_eq_monomial, pow_one, coeff_add, coeff_polyDelta_hexp, coeff_C_mul,
    coeff_listDot_basis, List.map_append, List.map_append, listDot_append (by simp [hcs]), hrho,
    listDot_map_zero, add_zero]
  have e : (Gs.map fun G => K.val k (G.coeff i)) = (Gs.map (·.coeff i)).map (K.val k) := by
    rw [List.map_map]
    rfl
  rw [e, map_add, map_mul, map_natCast]
  constructor <;> intro h <;> linear_combination h

variable (k v)

/-- `polyRde` is exact for every degree bound `N`, when `solve` below is exact. -/
theorem polyRde_exact {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
    (hs : ∀ f gs, (solve f gs).Exact k v f gs) (m : Monomial (K R (nc + n)))
        (b : DensePoly (K R (nc + n)))
    (Gs : List (DensePoly (K R (nc + n)))) (N : ℕ) :
    (polyRde solve v m b Gs N).Exact k v m b Gs N := by
  unfold polyRde
  split_ifs with hb
  · exact noCancelSolution_exact k v m hb Gs N
  · have hb1 : b.size ≤ 1 := by omega
    cases m with
    | prim w₀ =>
      exact exact_of_cancelInv (cancelLoop_inv (beta := fun _ => b.coeff 0)
        (rho := fun i h => -(((i + 1 : ℕ) : K R (nc + n)) * w₀ * h.coeff (i + 1))) hs
        (cancelEq_prim hb1 Gs) (N + 1) _ (cancelInv_top k v _ hb1 Gs N))
    | hexp w₀ =>
      exact exact_of_cancelInv (cancelLoop_inv
          (beta := fun i => b.coeff 0 + (i : K R (nc + n)) * w₀)
        (rho := fun _ _ => 0) hs (cancelEq_hexp hb1 Gs) (N + 1) _
        (cancelInv_top k v _ hb1 Gs N))

end Exact

section SpdeParts

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

/-- `a q′ + b q` in the model, for `q` a polynomial in `θ` over the model. -/
noncomputable def modelLA (a b : DensePoly (K R (nc + n))) (q : (Model k n)[X]) : (Model k n)[X] :=
  polyVal k a * polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) q +
    polyVal k b * q

/-- The specification of `spde`: in the model, with `q` of degree at most `N` and constants `c`
in `k`, `a q′ + b q = Σⱼ cⱼ Gⱼ` holds exactly for the `q` and `c` that `s` describes. -/
def PolySolution.ExactA (a b : DensePoly (K R (nc + n))) (Gs : List (DensePoly (K R (nc + n))))
    (N : ℕ)
    (s : PolySolution R nc (nc + n)) : Prop :=
  ∀ (q : (Model k n)[X]) (cs : List k), cs.length = Gs.length → q.natDegree ≤ N →
    (modelLA k v m a b q =
        listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k)) ↔
      ∃ ds : List k, ds.length = s.basis.length ∧
        q = listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (s.basis.map (polyVal k)) ∧
        ∀ row ∈ s.rows, listDot (row.map (algebraMap (K R nc) k)) (cs ++ ds) = 0)

theorem polyVal_polyD (p : DensePoly (K R (nc + n))) :
    polyVal k (polyD v m p) =
      polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) (polyVal k p) :=
  map_val_polyD v m k p

theorem modelLA_zero (a b : DensePoly (K R (nc + n))) : modelLA k v m a b 0 = 0 := by
  simp [modelLA]

theorem polyVal_scale (c : K R (nc + n)) (p : DensePoly (K R (nc + n))) :
    polyVal k (DensePoly.scale c p) = C (K.val k c) * polyVal k p := by
  rw [polyVal, Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, polyVal]

/-- The derivation of `F[θ]` in the model is linear over the constants. -/
theorem delta_listDot (cs : List k) (ps : List (Model k n)[X]) :
    polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv)
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps) =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        (ps.map (polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv))) := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      simp only [List.map_cons, listDot_cons, map_add, ih, Derivation.leibniz, polyDelta_C,
        modelDer_const, C_0, smul_eq_mul, mul_zero, add_zero]

theorem listDot_map_mul_left {M A : Type} [CommSemiring M] (as : List M) (bs : List A)
    (f : A → M) (c : M) :
    listDot as (bs.map fun x => f x * c) = listDot as (bs.map f) * c := by
  rw [show (bs.map fun x => f x * c) = bs.map fun x => c * f x by
    exact List.map_congr_left fun _ _ => mul_comm _ _, listDot_map_mul, mul_comm]

/-- `Σⱼ cⱼ pⱼ = 0` exactly when the rows of `polyRows` hold. -/
theorem polyRows_spec (ps : List (DensePoly (K R (nc + n)))) (cs : List k)
    (hcs : cs.length = ps.length) :
    listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (ps.map (polyVal k)) = 0 ↔
      ∀ row ∈ polyRows (nc := nc) ps, listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
  have hcoef : ∀ i, listDot (cs.map (algebraMap k (Model k n)))
      ((ps.map (polyVal k)).map (·.coeff i)) =
      listDot (cs.map (algebraMap k (Model k n))) ((ps.map (·.coeff i)).map (K.val k)) :=
    fun i => by
      congr 1
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => coeff_polyVal k x i
  constructor
  · intro h row hrow
    obtain ⟨i, -, hrow⟩ := List.mem_flatMap.mp hrow
    have h1 := congrArg (·.coeff i) h
    simp only [coeff_listDot_C, coeff_zero, hcoef] at h1
    exact (constRows_spec k n _ cs (by simp [hcs])).mp h1 row hrow
  · intro h
    ext i
    rw [coeff_listDot_C, coeff_zero, hcoef]
    by_cases hi : i < maxSize ps
    · exact (constRows_spec k n _ cs (by simp [hcs])).mpr fun row hrow =>
        h row (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hrow⟩)
    · have hz : (ps.map (·.coeff i)).map (K.val k) = ps.map fun _ => 0 := by
        rw [List.map_map]
        refine List.map_congr_left fun P hP => ?_
        simp only [Function.comp_apply]
        rw [DensePoly.coeff_eq_zero_of_size_le P (by
          have := le_foldr_max (List.mem_map_of_mem (f := (·.size)) hP)
          unfold maxSize at hi
          omega)]
        exact map_zero _
      rw [hz, listDot_map_zero]

theorem polyRows_length (ps : List (DensePoly (K R (nc + n)))) :
    ∀ row ∈ polyRows (nc := nc) ps, row.length = ps.length := by
  intro row hrow
  obtain ⟨i, -, hrow⟩ := List.mem_flatMap.mp hrow
  rw [constRows_length n _ row hrow]
  simp

/-- The coefficients above `N` of `Σⱼ cⱼ pⱼ` vanish exactly when the rows of `topRows` hold. -/
theorem topRows_spec (ps : List (DensePoly (K R (nc + n)))) (N : ℕ) (cs : List k)
    (hcs : cs.length = ps.length) :
    (∀ j, N < j →
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (ps.map (polyVal k))).coeff j =
          0) ↔
      ∀ row ∈ topRows (nc := nc) ps N, listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
  have hcoef : ∀ i, (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
      (ps.map (polyVal k))).coeff i =
      listDot (cs.map (algebraMap k (Model k n))) ((ps.map (·.coeff i)).map (K.val k)) :=
    fun i => by
      rw [coeff_listDot_C]
      congr 1
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => coeff_polyVal k x i
  have hmem : ∀ row, row ∈ topRows (nc := nc) ps N ↔
      ∃ i, (i < maxSize ps ∧ N < i) ∧ row ∈ constRows (nc := nc) (nc + n) (ps.map (·.coeff i)) := by
    intro row
    simp only [topRows, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h row hrow
    obtain ⟨i, ⟨-, hNi⟩, hrow⟩ := (hmem row).mp hrow
    have h1 := h i hNi
    rw [hcoef] at h1
    exact (constRows_spec k n _ cs (by simp [hcs])).mp h1 row hrow
  · intro h j hj
    rw [hcoef]
    by_cases hjs : j < maxSize ps
    · exact (constRows_spec k n _ cs (by simp [hcs])).mpr fun row hrow =>
        h row ((hmem row).mpr ⟨j, ⟨hjs, hj⟩, hrow⟩)
    · have hz : (ps.map (·.coeff j)).map (K.val k) = ps.map fun _ => 0 := by
        rw [List.map_map]
        refine List.map_congr_left fun P hP => ?_
        simp only [Function.comp_apply]
        rw [DensePoly.coeff_eq_zero_of_size_le P (by
          have := le_foldr_max (List.mem_map_of_mem (f := (·.size)) hP)
          unfold maxSize at hjs
          omega)]
        exact map_zero _
      rw [hz, listDot_map_zero]

theorem topRows_length (ps : List (DensePoly (K R (nc + n)))) (N : ℕ) :
    ∀ row ∈ topRows (nc := nc) ps N, row.length = ps.length := by
  intro row hrow
  simp only [topRows, List.mem_flatMap] at hrow
  obtain ⟨i, -, hrow⟩ := hrow
  rw [constRows_length n _ row hrow]
  simp

/-- What `mulBasis` describes: the solutions of `s` times `a`. -/
theorem mulBasis_value (s : PolySolution R nc (nc + n)) (a : DensePoly (K R (nc + n)))
    (ds : List k) :
    listDot (ds.map fun d => C (algebraMap k (Model k n) d))
        ((s.mulBasis a).basis.map (polyVal k)) =
      polyVal k a *
        listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (s.basis.map (polyVal k)) := by
  unfold PolySolution.mulBasis
  dsimp only
  rw [List.map_map, show (polyVal k ∘ (a * ·)) = fun h => polyVal k a * polyVal k h from
    funext fun h => polyVal_mul k a h, listDot_map_mul]

end SpdeParts

section Spde

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

omit [Algebra (K R nc) k] in
theorem degree_listDot_lt (cs : List k) {ps : List (Model k n)[X]} {d : WithBot ℕ} (hd : ⊥ < d)
    (h : ∀ p ∈ ps, p.degree < d) :
    (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ps).degree < d := by
  induction cs generalizing ps with
  | nil => simpa using hd
  | cons c cs ih =>
    cases ps with
    | nil => simpa using hd
    | cons p ps =>
      simp only [List.map_cons, listDot_cons]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (ih fun q hq => h q
        (List.mem_cons_of_mem _ hq)))
      rw [← smul_eq_C_mul]
      exact lt_of_le_of_lt (degree_smul_le _ _) (h p List.mem_cons_self)

/-- `deg a = 0`: the equation divided by the constant `a`. -/
theorem exactA_of_unit {a b : DensePoly (K R (nc + n))} (ha : a.size ≤ 1) (ha0 : a.coeff 0 ≠ 0)
    (Hs : List (DensePoly (K R (nc + n)))) (N : ℕ) {s : PolySolution R nc (nc + n)}
    (hs : s.Exact k v m (DensePoly.scale (a.coeff 0)⁻¹ b)
      (Hs.map (DensePoly.scale (a.coeff 0)⁻¹)) N) :
    s.ExactA k v m a b Hs N := by
  intro q cs hcs hq
  have hval : K.val k (a.coeff 0) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hunit : C (K.val k (a.coeff 0)) * C (K.val k (a.coeff 0)⁻¹) = 1 := by
    rw [← C_mul, map_inv₀, mul_inv_cancel₀ hval, C_1]
  have hL : modelLA k v m a b q = C (K.val k (a.coeff 0)) *
      modelL k v m (DensePoly.scale (a.coeff 0)⁻¹ b) q := by
    rw [modelLA, modelL, polyVal_of_size_le_one k ha, polyVal_scale]
    linear_combination (-(polyVal k b * q)) * hunit
  have hR : listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Hs.map (polyVal k)) =
      C (K.val k (a.coeff 0)) * listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Hs.map (DensePoly.scale (a.coeff 0)⁻¹)).map (polyVal k)) := by
    rw [List.map_map, show (polyVal k ∘ DensePoly.scale (a.coeff 0)⁻¹) =
      fun H => C (K.val k (a.coeff 0)⁻¹) * polyVal k H from funext fun H => polyVal_scale k _ H,
      listDot_map_mul, ← mul_assoc, hunit, one_mul]
  rw [hL, hR, mul_right_inj' (C_ne_zero.mpr hval)]
  exact hs q cs (by simpa using hcs) hq

/-- The gcd step: `g` divides `a q′ + b q`, so the remainders of the `Gⱼ` modulo `g` must cancel,
and the equation is divided by `g`. -/
theorem exactA_gcd {a b g a' b' : DensePoly (K R (nc + n))} (Gs : List (DensePoly (K R (nc + n))))
    (N : ℕ)
    (fH fR : DensePoly (K R (nc + n)) → DensePoly (K R (nc + n))) (hg0 : polyVal k g ≠ 0)
    (ha : polyVal k a = polyVal k g * polyVal k a')
    (hb : polyVal k b = polyVal k g * polyVal k b')
    (hG : ∀ G, polyVal k G = polyVal k g * polyVal k (fH G) + polyVal k (fR G))
    (hR : ∀ G, (polyVal k (fR G)).degree < (polyVal k g).degree)
    {X : PolySolution R nc (nc + n)} (hX : X.ExactA k v m a' b' (Gs.map fH) N) :
    (⟨X.basis, polyRows (nc := nc) (Gs.map fR) ++ X.rows⟩ : PolySolution R nc
        (nc + n)).ExactA k v m a b Gs N := by
  intro q cs hcs hq
  have hL : modelLA k v m a b q = polyVal k g * modelLA k v m a' b' q := by
    rw [modelLA, modelLA, ha, hb]
    ring
  have hRHS : listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Gs.map (polyVal k)) =
      polyVal k g * listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Gs.map fH).map (polyVal k)) +
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Gs.map fR).map (polyVal k)) := by
    rw [show Gs.map (polyVal k) = Gs.map fun G => polyVal k g * polyVal k (fH G) +
        polyVal k (fR G) from List.map_congr_left fun G _ => hG G, listDot_map_add,
      listDot_map_mul, List.map_map, List.map_map]
    rfl
  have hdegR : (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
      ((Gs.map fR).map (polyVal k))).degree < (polyVal k g).degree := by
    refine degree_listDot_lt k cs ?_ fun p hp => ?_
    · rw [degree_eq_natDegree hg0]
      exact WithBot.bot_lt_coe _
    · obtain ⟨G, -, rfl⟩ := List.mem_map.mp (List.map_map ▸ hp : p ∈ Gs.map (polyVal k ∘ fR))
      exact hR G
  have hrowlen : ∀ row ∈ polyRows (nc := nc) (Gs.map fR), (row.map (algebraMap (K R nc) k)).length ≤
      cs.length := fun row hrow => by
    rw [List.length_map, polyRows_length _ row hrow, List.length_map, hcs]
  have hcsH : cs.length = (Gs.map fH).length := by rw [List.length_map, hcs]
  constructor
  · intro h
    rw [hL, hRHS] at h
    have hdvd : polyVal k g ∣ listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Gs.map fR).map (polyVal k)) :=
      ⟨modelLA k v m a' b' q - listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Gs.map fH).map (polyVal k)), by linear_combination -h⟩
    have hR0 := eq_zero_of_dvd_of_degree_lt hdvd hdegR
    rw [hR0, add_zero] at h
    obtain ⟨ds, hds, hqd, hrows⟩ := (hX q cs hcsH hq).mp (mul_left_cancel₀ hg0 h)
    refine ⟨ds, hds, hqd, fun row hrow => ?_⟩
    rcases List.mem_append.mp hrow with hrow | hrow
    · rw [listDot_append_right (hrowlen row hrow)]
      exact (polyRows_spec k _ cs (by simp [hcs])).mp hR0 row hrow
    · exact hrows row hrow
  · rintro ⟨ds, hds, hqd, hrows⟩
    have hR0 := (polyRows_spec k (Gs.map fR) cs (by simp [hcs])).mpr fun row hrow => by
      have := hrows row (List.mem_append_left _ hrow)
      rwa [listDot_append_right (hrowlen row hrow)] at this
    have h' := (hX q cs hcsH hq).mpr
      ⟨ds, hds, hqd, fun row hrow => hrows row (List.mem_append_right _ hrow)⟩
    rw [hL, hRHS, h', hR0, add_zero]

omit [Algebra (K R nc) k] in
theorem bezoutAll_some {b a : DensePoly (K R (nc + n))} :
    ∀ {Hs : List (DensePoly (K R (nc + n)))} {ps : List
        (DensePoly (K R (nc + n)) × DensePoly (K R (nc + n)))},
      bezoutAll b a Hs = some ps →
        ps = Hs.map fun H => (solveBezout b a H).getD (0, 0)
  | [], ps, h => by
    simp only [bezoutAll, Option.some.injEq] at h
    subst h
    rfl
  | H :: Hs, ps, h => by
    unfold bezoutAll at h
    split at h
    · rename_i p ps' h1 h2
      simp only [Option.some.injEq] at h
      subst h
      rw [bezoutAll_some h2, List.map_cons, h1]
      rfl
    · exact absurd h (by simp)

omit [Algebra (K R nc) k] in
theorem bezoutAll_isSome {b a : DensePoly (K R (nc + n))}
    (h : ∀ H, ∃ p, solveBezout b a H = some p) :
    ∀ Hs : List (DensePoly (K R (nc + n))), ∃ ps, bezoutAll b a Hs = some ps
  | [] => ⟨[], rfl⟩
  | H :: Hs => by
    obtain ⟨p, hp⟩ := h H
    obtain ⟨ps, hps⟩ := bezoutAll_isSome h Hs
    exact ⟨p :: ps, by simp [bezoutAll, hp, hps]⟩

omit [Algebra (K R nc) k] in
/-- Dividing by Hex's gcd leaves coprime polynomials. -/
theorem isCoprime_div_gcd {a b : DensePoly (K R (nc + n))} (ha : Bridge.toPolynomial a ≠ 0) :
    IsCoprime (Bridge.toPolynomial (a / DensePoly.gcd a b))
      (Bridge.toPolynomial (b / DensePoly.gcd a b)) := by
  have hg0 := toPolynomial_gcd_ne_zero (q := b) ha
  obtain ⟨A, hA⟩ := toPolynomial_gcd_dvd_left a b
  obtain ⟨B, hB⟩ := toPolynomial_gcd_dvd_right a b
  have hTA : Bridge.toPolynomial (a / DensePoly.gcd a b) = A := by
    rw [toPolynomial_div hg0 ⟨A, hA⟩, hA, mul_div_cancel_left₀ _ hg0]
  have hTB : Bridge.toPolynomial (b / DensePoly.gcd a b) = B := by
    rw [toPolynomial_div hg0 ⟨B, hB⟩, hB, mul_div_cancel_left₀ _ hg0]
  rw [hTA, hTB, ← EuclideanDomain.gcd_isUnit_iff]
  have he : Bridge.toPolynomial (DensePoly.gcd a b) * EuclideanDomain.gcd A B ∣
      Bridge.toPolynomial (DensePoly.gcd a b) := by
    refine dvd_trans ?_ (Bridge.toPolynomial_gcd_associated a b).symm.dvd
    refine EuclideanDomain.dvd_gcd ?_ ?_
    · rw [hA]
      exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left A B)
    · rw [hB]
      exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_right A B)
  have h1 : Bridge.toPolynomial (DensePoly.gcd a b) * EuclideanDomain.gcd A B ∣
      Bridge.toPolynomial (DensePoly.gcd a b) * 1 := by rwa [mul_one]
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp h1)

/-- The right side split by Bézout: `Σⱼ cⱼ Gⱼ = (Σⱼ cⱼ rⱼ) b + (Σⱼ cⱼ sⱼ) a`. -/
theorem listDot_bezout {a b : DensePoly (K R (nc + n))} (Hs : List (DensePoly (K R (nc + n))))
    (fr fs : DensePoly (K R (nc + n)) → DensePoly (K R (nc + n)))
    (hbez : ∀ H, polyVal k (fr H) * polyVal k b + polyVal k (fs H) * polyVal k a = polyVal k H)
    (cs : List k) :
    listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Hs.map (polyVal k)) =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fr).map (polyVal k)) *
          polyVal k b +
        listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fs).map (polyVal k)) *
          polyVal k a := by
  induction cs generalizing Hs with
  | nil => simp
  | cons c cs ih =>
    cases Hs with
    | nil => simp
    | cons H Hs =>
      simp only [List.map_cons, listDot_cons]
      rw [ih Hs, ← hbez H]
      ring

/-- The Bézout substitution: for `q = a h + Σⱼ cⱼ rⱼ`, `a q′ + b q − Σⱼ cⱼ Gⱼ` is `a` times
`a h′ + (b + a′) h − Σⱼ cⱼ (sⱼ − rⱼ′)`. -/
theorem bezout_identity {a b : DensePoly (K R (nc + n))} (Hs : List (DensePoly (K R (nc + n))))
    (fr fs : DensePoly (K R (nc + n)) → DensePoly (K R (nc + n)))
    (hbez : ∀ H, polyVal k (fr H) * polyVal k b + polyVal k (fs H) * polyVal k a = polyVal k H)
    (cs : List k) (h : (Model k n)[X]) :
    modelLA k v m a b (polyVal k a * h + listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Hs.map fr).map (polyVal k))) -
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Hs.map (polyVal k)) =
    polyVal k a * (modelLA k v m a (b + polyD v m a) h -
      listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Hs.map fun H => fs H - polyD v m (fr H)).map (polyVal k))) := by
  have hS : listDot (cs.map fun c => C (algebraMap k (Model k n) c))
      ((Hs.map fun H => fs H - polyD v m (fr H)).map (polyVal k)) =
      listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fs).map (polyVal k)) -
        polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv)
          (listDot (cs.map fun c => C (algebraMap k (Model k n) c))
            ((Hs.map fr).map (polyVal k))) := by
    rw [delta_listDot]
    clear hbez
    induction cs generalizing Hs with
    | nil => simp
    | cons c cs ih =>
      cases Hs with
      | nil => simp
      | cons H Hs =>
        simp only [List.map_cons, listDot_cons, ih, polyVal_sub, polyVal_polyD]
        ring
  rw [modelLA, modelLA, listDot_bezout k Hs fr fs hbez cs, hS, polyVal_add, polyVal_polyD,
    map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Bézout with `deg a ≤ N`: every solution is `a h + Σⱼ cⱼ rⱼ`, with `h` a solution of the next
equation. -/
theorem exactA_bezout {a b : DensePoly (K R (nc + n))} (Hs : List (DensePoly (K R (nc + n))))
    (N : ℕ)
    (fr fs : DensePoly (K R (nc + n)) → DensePoly (K R (nc + n))) (ha0 : polyVal k a ≠ 0)
    (hcop : IsCoprime (polyVal k a) (polyVal k b))
    (hbez : ∀ H, polyVal k (fr H) * polyVal k b + polyVal k (fs H) * polyVal k a = polyVal k H)
    (hdeg : ∀ H, (polyVal k (fr H)).degree < (polyVal k a).degree)
    (hN : (polyVal k a).natDegree ≤ N) {S : PolySolution R nc (nc + n)}
    (hS : S.ExactA k v m a (b + polyD v m a) (Hs.map fun H => fs H - polyD v m (fr H))
      (N - (polyVal k a).natDegree)) :
    ((S.mulBasis a).addC Hs.length (Hs.map fr)).ExactA k v m a b Hs N := by
  intro q cs hcs hq
  rw [addC_spec k (S.mulBasis a) (Hs.map fr) (by simp) q cs hcs]
  simp only [mulBasis_value]
  rw [show (S.mulBasis a).basis.length = S.basis.length from List.length_map _]
  set Rq := listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fr).map (polyVal k))
    with hRq
  have hRqdeg : Rq.natDegree ≤ (polyVal k a).natDegree := by
    by_cases h0 : Rq = 0
    · rw [h0, natDegree_zero]
      exact Nat.zero_le _
    · refine natDegree_le_natDegree (le_of_lt ?_)
      refine degree_listDot_lt k cs ?_ fun p hp => ?_
      · rw [degree_eq_natDegree ha0]
        exact WithBot.bot_lt_coe _
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        obtain ⟨H, -, rfl⟩ := List.mem_map.mp hx
        exact hdeg H
  have hhdeg : ∀ h, q - Rq = polyVal k a * h → h.natDegree ≤ N - (polyVal k a).natDegree := by
    intro h hh
    by_cases h0 : h = 0
    · rw [h0, natDegree_zero]
      exact Nat.zero_le _
    · have h1 : (polyVal k a * h).natDegree ≤ N := by
        rw [← hh]
        exact (natDegree_sub_le _ _).trans (max_le hq (hRqdeg.trans hN))
      rw [natDegree_mul ha0 h0] at h1
      omega
  constructor
  · intro hL
    have hHs := bezout_identity k v m Hs fr fs hbez cs
    have hdvd : polyVal k a ∣ q - Rq := by
      have h1 : polyVal k b * (q - Rq) = polyVal k a *
          (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fs).map (polyVal k)) -
            polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) q) := by
        rw [modelLA, listDot_bezout k Hs fr fs hbez cs, ← hRq] at hL
        linear_combination hL
      exact hcop.dvd_of_dvd_mul_left ⟨_, h1⟩
    obtain ⟨h, hh⟩ := hdvd
    have hnew : modelLA k v m a (b + polyD v m a) h =
        listDot (cs.map fun c => C (algebraMap k (Model k n) c))
          ((Hs.map fun H => fs H - polyD v m (fr H)).map (polyVal k)) := by
      have h1 := hHs h
      rw [← hh, sub_add_cancel, hL, sub_self] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left ha0)
    obtain ⟨ds, hds, hhd, hrows⟩ := (hS h cs (by simp [hcs]) (hhdeg h hh)).mp hnew
    exact ⟨ds, hds, by rw [hh, hhd], hrows⟩
  · rintro ⟨ds, hds, hqd, hrows⟩
    have hnew := (hS _ cs (by simp [hcs]) (hhdeg _ hqd)).mpr ⟨ds, hds, rfl, hrows⟩
    have h1 := bezout_identity k v m Hs fr fs hbez cs
      (listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (S.basis.map (polyVal k)))
    rw [hnew, sub_self, mul_zero, ← hqd, sub_add_cancel] at h1
    exact sub_eq_zero.mp h1

/-- Bézout with `N < deg a`: the only solutions are `Σⱼ cⱼ rⱼ`, when the next equation holds with
`h = 0` and their degree is at most `N`. -/
theorem exactA_bezout_small {a b : DensePoly (K R (nc + n))} (Hs : List (DensePoly (K R (nc + n))))
    (N : ℕ)
    (fr fs : DensePoly (K R (nc + n)) → DensePoly (K R (nc + n))) (ha0 : polyVal k a ≠ 0)
    (hcop : IsCoprime (polyVal k a) (polyVal k b))
    (hbez : ∀ H, polyVal k (fr H) * polyVal k b + polyVal k (fs H) * polyVal k a = polyVal k H)
    (hdeg : ∀ H, (polyVal k (fr H)).degree < (polyVal k a).degree)
    (hN : N < (polyVal k a).natDegree) :
    ((⟨[], polyRows (nc := nc) (Hs.map fun H => fs H - polyD v m (fr H)) ++ topRows (nc := nc)
        (Hs.map fr) N⟩ :
      PolySolution R nc (nc + n)).addC Hs.length (Hs.map fr)).ExactA k v m a b Hs N := by
  intro q cs hcs hq
  rw [addC_spec k _ (Hs.map fr) (by simp) q cs hcs]
  have hHs := bezout_identity k v m Hs fr fs hbez cs 0
  rw [mul_zero, zero_add, modelLA_zero, zero_sub] at hHs
  set Rq := listDot (cs.map fun c => C (algebraMap k (Model k n) c)) ((Hs.map fr).map (polyVal k))
    with hRq
  constructor
  · intro hL
    -- `q = Σⱼ cⱼ rⱼ`
    have hdvd : polyVal k a ∣ q - Rq := by
      rw [modelLA, listDot_bezout k Hs fr fs hbez cs, ← hRq] at hL
      exact hcop.dvd_of_dvd_mul_left ⟨listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Hs.map fs).map (polyVal k)) - polyDelta (modelDer fun i => K.val k (v i))
          (polyVal k m.deriv) q, by linear_combination hL⟩
    have hRqdeg : Rq.degree < (polyVal k a).degree := by
      refine degree_listDot_lt k cs ?_ fun p hp => ?_
      · rw [degree_eq_natDegree ha0]
        exact WithBot.bot_lt_coe _
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        obtain ⟨H, -, rfl⟩ := List.mem_map.mp hx
        exact hdeg H
    have hqdeg : q.degree < (polyVal k a).degree := by
      rw [degree_eq_natDegree ha0]
      exact lt_of_le_of_lt degree_le_natDegree
        (by exact_mod_cast (by omega : q.natDegree < (polyVal k a).natDegree))
    have hqR : q = Rq := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hqdeg hRqdeg)))
    have hS0 : listDot (cs.map fun c => C (algebraMap k (Model k n) c))
        ((Hs.map fun H => fs H - polyD v m (fr H)).map (polyVal k)) = 0 := by
      rw [← hqR, hL, sub_self] at hHs
      have := (mul_eq_zero.mp hHs.symm).resolve_left ha0
      exact neg_eq_zero.mp this
    refine ⟨[], rfl, by rw [hqR, sub_self]; simp, fun row hrow => ?_⟩
    rcases List.mem_append.mp hrow with hrow | hrow
    · rw [List.append_nil]
      exact (polyRows_spec k _ cs (by simp [hcs])).mp hS0 row hrow
    · rw [List.append_nil]
      refine (topRows_spec k _ N cs (by simp [hcs])).mp (fun j hj => ?_) row hrow
      rw [← hRq, ← hqR]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨ds, hds, hqd, hrows⟩
    have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hds
    subst hds0
    have hqR : q = Rq := by
      simp only [List.map_nil, listDot_nil_left] at hqd
      exact sub_eq_zero.mp hqd
    have hS0 := (polyRows_spec k (Hs.map fun H => fs H - polyD v m (fr H)) cs
      (by simp [hcs])).mpr fun row hrow => by
        have := hrows row (List.mem_append_left _ hrow)
        rwa [List.append_nil] at this
    rw [hS0, neg_zero, mul_zero, ← hqR] at hHs
    exact sub_eq_zero.mp hHs

/-- Rothstein's SPDE is exact for `a ≠ 0` and fuel above `N`: each step removes `deg a ≥ 1` from
the bound, or ends. -/
theorem spde_exact {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
    (hs : ∀ f gs, (solve f gs).Exact k v f gs) :
    ∀ (fuel : ℕ) (a b : DensePoly (K R (nc + n))) (Gs : List (DensePoly (K R (nc + n)))) (N : ℕ),
      Bridge.toPolynomial a ≠ 0 → N < fuel →
        (spde solve v m fuel a b Gs N).ExactA k v m a b Gs N := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ hN => absurd hN (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro a b Gs N ha hN
    simp only [spde]
    obtain ⟨g, hg⟩ : ∃ g, DensePoly.gcd a b = g := ⟨_, rfl⟩
    have hg0 : Bridge.toPolynomial g ≠ 0 := hg ▸ toPolynomial_gcd_ne_zero ha
    obtain ⟨A, hA⟩ := hg ▸ toPolynomial_gcd_dvd_left a b
    obtain ⟨B, hB⟩ := hg ▸ toPolynomial_gcd_dvd_right a b
    have hcop := isCoprime_div_gcd (b := b) ha
    rw [hg] at hcop ⊢
    have hTA : Bridge.toPolynomial (a / g) = A := by
      rw [toPolynomial_div hg0 ⟨A, hA⟩, hA, mul_div_cancel_left₀ _ hg0]
    have hTB : Bridge.toPolynomial (b / g) = B := by
      rw [toPolynomial_div hg0 ⟨B, hB⟩, hB, mul_div_cancel_left₀ _ hg0]
    have hTa0 : Bridge.toPolynomial (a / g) ≠ 0 := by
      rw [hTA]
      rintro rfl
      rw [mul_zero] at hA
      exact ha hA
    have hpa : polyVal k a = polyVal k g * polyVal k (a / g) := by
      simp only [polyVal]
      rw [hTA, hA, Polynomial.map_mul]
    have hpb : polyVal k b = polyVal k g * polyVal k (b / g) := by
      simp only [polyVal]
      rw [hTB, hB, Polynomial.map_mul]
    have hG : ∀ G, polyVal k G = polyVal k g * polyVal k ((G - G % g) / g) + polyVal k (G % g) := by
      intro G
      have hsub : Bridge.toPolynomial (G - G % g) =
          Bridge.toPolynomial g * (Bridge.toPolynomial G / Bridge.toPolynomial g) := by
        rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_mod, EuclideanDomain.mod_eq_sub_mul_div,
          sub_sub_cancel]
      have h1 : Bridge.toPolynomial ((G - G % g) / g) =
          Bridge.toPolynomial G / Bridge.toPolynomial g := by
        rw [toPolynomial_div hg0 ⟨_, hsub⟩, hsub, mul_div_cancel_left₀ _ hg0]
      simp only [polyVal]
      rw [h1, Bridge.toPolynomial_mod, ← Polynomial.map_mul, ← Polynomial.map_add,
        EuclideanDomain.div_add_mod]
    have hR : ∀ G, (polyVal k (G % g)).degree < (polyVal k g).degree := by
      intro G
      simp only [polyVal]
      rw [Polynomial.degree_map, Polynomial.degree_map, Bridge.toPolynomial_mod]
      exact Polynomial.degree_mod_lt _ hg0
    refine exactA_gcd k v m Gs N (fun G => (G - G % g) / g) (· % g) (Polynomial.map_ne_zero hg0)
      hpa hpb hG hR ?_
    generalize Gs.map (fun G => (G - G % g) / g) = Hs
    generalize a / g = a' at hTa0 hcop ⊢
    generalize b / g = b' at hcop ⊢
    have hpa0 : polyVal k a' ≠ 0 := Polynomial.map_ne_zero hTa0
    have hsome : ∀ H, ∃ p, solveBezout b' a' H = some p := fun H => by
      obtain ⟨r, s, h⟩ := solveBezout_isSome H hcop.symm hTa0
      exact ⟨(r, s), h⟩
    have hbez : ∀ H, polyVal k ((solveBezout b' a' H).getD (0, 0)).1 * polyVal k b' +
        polyVal k ((solveBezout b' a' H).getD (0, 0)).2 * polyVal k a' = polyVal k H := by
      intro H
      obtain ⟨⟨r, s⟩, hp⟩ := hsome H
      rw [hp, Option.getD_some, ← polyVal_mul, ← polyVal_mul, ← polyVal_add, solveBezout_spec hp]
    have hdeg : ∀ H, (polyVal k ((solveBezout b' a' H).getD (0, 0)).1).degree <
        (polyVal k a').degree := by
      intro H
      obtain ⟨⟨r, s⟩, hp⟩ := hsome H
      rw [hp, Option.getD_some]
      simp only [polyVal]
      rw [Polynomial.degree_map, Polynomial.degree_map]
      exact solveBezout_fst_degree hp hTa0
    have hcopv : IsCoprime (polyVal k a') (polyVal k b') :=
      hcop.map (Polynomial.mapRingHom (K.val k))
    have hdegA : (polyVal k a').natDegree = a'.size - 1 := natDegree_polyVal k a'
    obtain ⟨ps, hps⟩ := bezoutAll_isSome hsome Hs
    rw [hps, bezoutAll_some hps]
    simp only [List.map_map]
    split_ifs with hsize hNa
    · have hc0 : a'.coeff 0 ≠ 0 := by
        intro h0
        apply hpa0
        rw [polyVal_of_size_le_one k hsize, h0, map_zero, C_0]
      exact exactA_of_unit k v m hsize hc0 Hs N (polyRde_exact k v hs m _ _ N)
    · exact exactA_bezout_small k v m Hs N (fun H => ((solveBezout b' a' H).getD (0, 0)).1)
        (fun H => ((solveBezout b' a' H).getD (0, 0)).2) hpa0 hcopv hbez hdeg (by omega)
    · refine exactA_bezout k v m Hs N (fun H => ((solveBezout b' a' H).getD (0, 0)).1)
        (fun H => ((solveBezout b' a' H).getD (0, 0)).2) hpa0 hcopv hbez hdeg (by omega) ?_
      rw [hdegA]
      exact ih _ _ _ _ hTa0 (by omega)

/-- The polynomial solutions of `a q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N` are exact for `a ≠ 0`. -/
theorem polyRdeA_exact {solve : K R (nc + n) → List (K R (nc + n)) → Solution R nc (nc + n)}
    (hs : ∀ f gs, (solve f gs).Exact k v f gs) {a : DensePoly (K R (nc + n))}
    (ha : Bridge.toPolynomial a ≠ 0) (b : DensePoly (K R (nc + n)))
        (Gs : List (DensePoly (K R (nc + n))))
    (N : ℕ) : (polyRdeA solve v m a b Gs N).ExactA k v m a b Gs N :=
  spde_exact k v m hs (N + 1) a b Gs N ha (Nat.lt_succ_self N)

end Spde

end SympyProofs.Calculus.RischExpLog
