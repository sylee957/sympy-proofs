module

public import SympyProofs.Calculus.RischExpLog.Specialize.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.Euclid.Proof

/-! Every natural root of `res_θ(d, A − z B)` is among `resNatRoots d A B`.

* **One variable.** When every coefficient of `d`, `A` and `B` over `K (k + 1)` has a value at
  `t` in the newest variable, they lie in the subring `localSub` and their values are their
  images under `localHom`. At `z = c` the resultant is Mathlib's resultant of `d` and `A − c B`
  at the degrees in `θ` (`eval_resultant`). It is the image of the resultant over the subring,
  which `localHom` sends to the resultant of the values at the same degrees
  (`resultant_map_map`); when the degrees are kept, that is the resultant of the values at
  `z = c`.
* **Every variable above `K b`.** `valueAbove` takes the newest variable first, so the step
  above, once per variable, takes a natural root of the resultant to a root of the resultant of
  the values in `K b`. The degrees in between are kept, since the value of `0` is `0`. Each step
  is at a height of at least `b`, which has room for `α`: `K 0` without it, `K 1` with it.
* **Two points.** A root of both resultants is a root of their gcd, and the natural roots of the
  nonzero gcd over `K b` are found by `natRootsK`. -/

@[expose] public section

open HexPolyTheory (coeff_toPolynomial eval_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_monomial toPolynomial_sub toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex Polynomial

section Coeffs

variable {α β : Type} [Zero α] [DecidableEq α] [Zero β] [DecidableEq β]

/-- What `mapCoeffs?` gives, for an `f` with `f 0 = some 0`: every coefficient under `f`. -/
theorem mapCoeffs?_coeff {f : α → Option β} (h0 : f 0 = some 0) {P : DensePoly α}
    {Q : DensePoly β} (h : mapCoeffs? f P = some Q) (j : ℕ) : f (P.coeff j) = some (Q.coeff j) := by
  unfold mapCoeffs? at h
  dsimp only at h
  split_ifs at h with hall
  obtain rfl := Option.some.inj h
  rw [Array.map_map, coeff_ofCoeffs_map _ (by change (f 0).getD 0 = 0; rw [h0]; rfl)]
  by_cases hj : j < P.size
  · rw [Array.all_eq_true] at hall
    have hj' : j < (P.toArray.map f).size := by simpa using hj
    have hs := hall j hj'
    rw [Array.getElem_map] at hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have hc : P.toArray[j]'(by simpa using hj) = P.coeff j := by
      rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
    rw [hc] at hb
    simp [hb]
  · rw [DensePoly.coeff_eq_zero_of_size_le P (by omega)]
    change f 0 = some ((f 0).getD 0)
    rw [h0]
    rfl

/-- A polynomial whose coefficients vanish where those of `P` do is at most as long. -/
theorem size_le_of_coeff {P : DensePoly α} {Q : DensePoly β}
    (h : ∀ j, P.coeff j = 0 → Q.coeff j = 0) : Q.size ≤ P.size := by
  by_contra hlt
  rw [not_le] at hlt
  exact DensePoly.coeff_last_ne_zero_of_pos_size Q (by omega)
    (h _ (DensePoly.coeff_eq_zero_of_size_le P (by omega)))

end Coeffs

section Values

variable {nc : ℕ}

theorem size_subZMul {n : ℕ} (A B : DensePoly (K n)) :
    (subZMul A B).size = max A.size B.size := by
  apply le_antisymm
  · unfold subZMul
    exact (DensePoly.size_ofCoeffs_le _).trans (by simp)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := DensePoly.coeff_eq_zero_of_size_le (subZMul A B)
      (i := max A.size B.size - 1) (by omega)
    rw [coeff_subZMul] at h0
    have h1 := congrArg toPolynomial h0
    rw [toPolynomial_sub, toPolynomial_C, toPolynomial_monomial] at h1
    change _ = toPolynomial 0 at h1
    rw [toPolynomial_zero] at h1
    have ha := congrArg (fun p => p.coeff 0) h1
    have hb := congrArg (fun p => p.coeff 1) h1
    simp [coeff_monomial, coeff_C] at ha hb
    rcases le_total A.size B.size with h | h
    · rw [max_eq_right h] at hb
      exact DensePoly.coeff_last_ne_zero_of_pos_size B (by omega) hb
    · rw [max_eq_left h] at ha
      exact DensePoly.coeff_last_ne_zero_of_pos_size A (by omega) ha

/-- At its own height `valueAbove` keeps `x`. -/
theorem valueAbove_self (s : ℕ) : ∀ {b : ℕ} (x : K b), valueAbove (nc := b) s b x = some x
  | 0, x => by simp [valueAbove]
  | b + 1, x => by simp [valueAbove]

/-- At its own height `valueAbove` keeps every coefficient. -/
theorem eq_of_valueAbove_self {s b : ℕ} {P Q : DensePoly (K b)}
    (h : ∀ j, valueAbove (nc := b) s b (P.coeff j) = some (Q.coeff j)) : Q = P :=
  DensePoly.ext_coeff fun j => by
    have hj := h j
    rw [valueAbove_self] at hj
    exact (Option.some.inj hj).symm

theorem valueAbove_zero {b : ℕ} [AlphaFits pα b] (s : ℕ) :
    ∀ k, b ≤ k → valueAbove (nc := b) s k (0 : K k) = some 0
  | 0, hk => by
    obtain rfl : b = 0 := by omega
    exact valueAbove_self s 0
  | k + 1, hk => by
    by_cases hkb : k + 1 = b
    · subst hkb
      exact valueAbove_self s 0
    · have := AlphaFits.of_le (pα := pα) (b := b) (n := k) (by omega)
      simp only [valueAbove, hkb, ↓reduceIte, K.valueNewest_eq, K.splitValue_zero]
      exact valueAbove_zero s k (by omega)

/-- The coefficients of `P` lie in `localSub`, with the coefficients of `Q` as values. -/
theorem exists_lift_local {k : ℕ} [AlphaFits pα k] {t : K k} {P : DensePoly (K (k + 1))}
    {Q : DensePoly (K k)}
    (h : ∀ j, ∃ hj : P.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = Q.coeff j) :
    ∃ P' : (localSub (genEval k) t)[X],
      P'.map (localSub (genEval k) t).subtype = toPolynomial P ∧
        P'.map (localHom (genEval_injective k)) = toPolynomial Q := by
  have hsub : (↑(toPolynomial P).coeffs : Set (K (k + 1))) ⊆
      localSub (genEval k) t := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [coeff_toPolynomial]
    exact (h j).1
  refine ⟨(toPolynomial P).toSubring _ hsub, map_toSubring _ _ _, ?_⟩
  ext j
  rw [Polynomial.coeff_map, coeff_toPolynomial]
  obtain ⟨hj, hv⟩ := h j
  rw [← hv]
  congr 1
  apply Subtype.ext
  rw [coeff_toSubring, coeff_toPolynomial]

/-- One variable at `t`: a natural root of `res_θ(d, A − z B)` is a root of the resultant of the
values, when the degrees in `θ` are kept. -/
theorem eval_resultant_local {k : ℕ} [AlphaFits pα k] {t : K k} {d A B : DensePoly (K (k + 1))}
    {d' A' B' : DensePoly (K k)}
    (hd : ∀ j, ∃ hj : d.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = d'.coeff j)
    (hA : ∀ j, ∃ hj : A.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = A'.coeff j)
    (hB : ∀ j, ∃ hj : B.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = B'.coeff j)
    (hsd : d'.size = d.size) (hsAB : max A'.size B'.size = max A.size B.size) {c : ℕ}
    (hc : (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K (k + 1)) = 0) :
    (toPolynomial (DensePoly.resultant (constZ d') (subZMul A' B'))).eval
      (c : K k) = 0 := by
  obtain ⟨dO, hd₁, hd₂⟩ := exists_lift_local hd
  obtain ⟨AO, hA₁, hA₂⟩ := exists_lift_local hA
  obtain ⟨BO, hB₁, hB₂⟩ := exists_lift_local hB
  have hM : (constZ d').natDegree = (constZ d).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one, size_constZ,
      size_constZ, hsd]
  have hN : (subZMul A' B').natDegree = (subZMul A B).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one, size_subZMul,
      size_subZMul, hsAB]
  rw [eval_toPolynomial, Hex.DensePoly.eval_resultant, specialize_constZ,
    specialize_subZMul] at hc ⊢
  rw [hM, hN]
  have hg : toPolynomial A - C (c : K (k + 1)) * toPolynomial B =
      (AO - C (c : localSub (genEval k) t) * BO).map (localSub (genEval k) t).subtype := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hA₁, hB₁,
      map_natCast (localSub (genEval k) t).subtype]
  have hg' : toPolynomial A' - C (c : K k) * toPolynomial B' =
      (AO - C (c : localSub (genEval k) t) * BO).map (localHom (genEval_injective k)) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hA₂, hB₂,
      map_natCast (localHom (genEval_injective k))]
  rw [← hd₁, hg, resultant_map_map] at hc
  rw [← hd₂, hg', resultant_map_map]
  have h0 : resultant dO (AO - C (c : localSub (genEval k) t) * BO) (constZ d).natDegree
      (subZMul A B).natDegree = 0 := Subtype.ext hc
  rw [h0, map_zero]

/-- One variable at a time from the newest: a natural root of `res_θ(d, A − z B)` is a root of
the resultant of the values in `K b`, when the degrees in `θ` are kept. -/
theorem eval_resultant_valueAbove {b : ℕ} [AlphaFits pα b] (s : ℕ) : ∀ (k : ℕ), b ≤ k →
    ∀ {d A B : DensePoly (K k)} {d' A' B' : DensePoly (K b)},
    (∀ j, valueAbove (nc := b) s k (d.coeff j) = some (d'.coeff j)) →
    (∀ j, valueAbove (nc := b) s k (A.coeff j) = some (A'.coeff j)) →
    (∀ j, valueAbove (nc := b) s k (B.coeff j) = some (B'.coeff j)) →
    d'.size = d.size → max A'.size B'.size = max A.size B.size → ∀ {c : ℕ},
    (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval (c : K k) = 0 →
    (toPolynomial (DensePoly.resultant (constZ d') (subZMul A' B'))).eval
      (c : K b) = 0
  | 0, hk, d, A, B, d', A', B', hd, hA, hB, _, _, c, hc => by
    obtain rfl : b = 0 := by omega
    rw [eq_of_valueAbove_self hd, eq_of_valueAbove_self hA, eq_of_valueAbove_self hB]
    exact hc
  | k + 1, hk, d, A, B, d', A', B', hd, hA, hB, hsd, hsAB, c, hc => by
    by_cases hkb : k + 1 = b
    · subst hkb
      rw [eq_of_valueAbove_self hd, eq_of_valueAbove_self hA, eq_of_valueAbove_self hB]
      exact hc
    have := AlphaFits.of_le (pα := pα) (b := b) (n := k) (by omega)
    let g : K (k + 1) → K k := fun x => (K.valueNewest (pointCoord s k) x).getD 0
    have hg0 : g 0 = 0 := by simp [g, K.valueNewest_eq, K.splitValue_zero]
    have step : ∀ {P : DensePoly (K (k + 1))} {Q : DensePoly (K b)},
        (∀ j, valueAbove (nc := b) s (k + 1) (P.coeff j) = some (Q.coeff j)) →
        (∀ j, ∃ hj : P.coeff j ∈ localSub (genEval k) ((pointCoord s k : ℕ) : K k),
          localHom (genEval_injective k) ⟨_, hj⟩ =
            (DensePoly.ofCoeffs (P.toArray.map g)).coeff j) ∧
        (∀ j, valueAbove (nc := b) s k ((DensePoly.ofCoeffs (P.toArray.map g)).coeff j) =
          some (Q.coeff j)) := by
      intro P Q h
      have hv : ∀ j, ∃ y, K.valueNewest (pointCoord s k) (P.coeff j) = some y ∧
          valueAbove (nc := b) s k y = some (Q.coeff j) := by
        intro j
        have hj := h j
        simp only [valueAbove, hkb, ↓reduceIte] at hj
        split at hj
        · rename_i y hy
          exact ⟨y, hy, hj⟩
        · simp at hj
      refine ⟨fun j => ?_, fun j => ?_⟩
      · obtain ⟨y, hy, -⟩ := hv j
        rw [coeff_ofCoeffs_map g hg0]
        rw [K.valueNewest_eq] at hy
        obtain ⟨hj, hval⟩ := K.splitValue_spec hy
        refine ⟨hj, ?_⟩
        rw [hval]
        simp [g, K.valueNewest_eq, hy]
      · obtain ⟨y, hy, hyv⟩ := hv j
        rw [coeff_ofCoeffs_map g hg0]
        simp [g, hy, hyv]
    obtain ⟨hd₁, hd₂⟩ := step hd
    obtain ⟨hA₁, hA₂⟩ := step hA
    obtain ⟨hB₁, hB₂⟩ := step hB
    have hle : ∀ {P : DensePoly (K (k + 1))} {Q : DensePoly (K b)},
        (∀ j, valueAbove (nc := b) s k ((DensePoly.ofCoeffs (P.toArray.map g)).coeff j) =
          some (Q.coeff j)) →
        Q.size ≤ (DensePoly.ofCoeffs (P.toArray.map g)).size ∧
          (DensePoly.ofCoeffs (P.toArray.map g)).size ≤ P.size := by
      intro P Q h
      refine ⟨size_le_of_coeff fun j hj => ?_, size_le_of_coeff fun j hj => ?_⟩
      · have := h j
        rw [hj, valueAbove_zero s k (by omega)] at this
        exact (Option.some.inj this).symm
      · rw [coeff_ofCoeffs_map g hg0, hj, hg0]
    obtain ⟨hd₃, hd₄⟩ := hle hd₂
    obtain ⟨hA₃, hA₄⟩ := hle hA₂
    obtain ⟨hB₃, hB₄⟩ := hle hB₂
    have hc₁ := eval_resultant_local hd₁ hA₁ hB₁ (by omega) (by omega) hc
    exact eval_resultant_valueAbove s k (by omega) hd₂ hA₂ hB₂ (by omega) (by omega) hc₁

/-- The values at a point keep every natural root of the resultant. -/
theorem valuesAt_spec {b : ℕ} [AlphaFits pα b] (s : ℕ) {n : ℕ} (hb : b ≤ n)
    {d A B : DensePoly (K n)} {v : DensePoly (K b) × DensePoly (K b) × DensePoly (K b)}
    (h : valuesAt b s d A B = some v) {c : ℕ}
    (hc : (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K n) = 0) :
    (toPolynomial (DensePoly.resultant (constZ v.1) (subZMul v.2.1 v.2.2))).eval
      (c : K b) = 0 := by
  unfold valuesAt at h
  split at h
  · rename_i d' A' B' hd hA hB
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    have h0 := valueAbove_zero (pα := pα) s n hb
    exact eval_resultant_valueAbove s n hb (mapCoeffs?_coeff h0 hd) (mapCoeffs?_coeff h0 hA)
      (mapCoeffs?_coeff h0 hB) hs.1 hs.2 hc
  · simp at h

theorem resOf_spec {b : ℕ} {v : DensePoly (K b) × DensePoly (K b) × DensePoly (K b)}
    {r : DensePoly (K b)} (h : resOf v = some r) :
    r ≠ 0 ∧ r = DensePoly.resultant (constZ v.1) (subZMul v.2.1 v.2.2) := by
  unfold resOf at h
  dsimp only at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  exact ⟨by simpa using h0, resZ_eq _ _ _⟩

/-- A root of both `p` and `q` is a root of their gcd. -/
theorem eval_gcd_eq_zero {F : Type} [Field F] [DecidableEq F]
    {p q : DensePoly F} {a : F} (hp : (toPolynomial p).eval a = 0)
    (hq : (toPolynomial q).eval a = 0) :
    (toPolynomial (gcdMonic p q)).eval a = 0 := by
  have h1 : X - C a ∣ EuclideanDomain.gcd (toPolynomial p) (toPolynomial q) :=
    EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)
  exact dvd_iff_isRoot.mp (h1.trans (toPolynomial_gcdMonic_associated p q).symm.dvd)

/-- `resAtPoints` is nonzero, and a natural root of the resultant is a root of it. -/
theorem resAtPoints_spec {b : ℕ} [AlphaFits pα b] {n : ℕ} (hb : b ≤ n)
    {d A B : DensePoly (K n)} {g : DensePoly (K b)} (h : resAtPoints b d A B = some g) :
    g ≠ 0 ∧ ∀ c : ℕ, (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K n) = 0 → (toPolynomial g).eval (c : K b) = 0 := by
  unfold resAtPoints at h
  split at h
  · rename_i v₀ v₁ h₀ h₁
    split at h
    · simp at h
    · rename_i r₀ hr₀
      obtain ⟨hr₀0, hr₀e⟩ := resOf_spec hr₀
      split_ifs at h with hv
      · obtain rfl := Option.some.inj h
        exact ⟨hr₀0, fun c hc => by rw [hr₀e]; exact valuesAt_spec 0 hb h₀ hc⟩
      · split at h
        · simp at h
        · rename_i r₁ hr₁
          obtain ⟨-, hr₁e⟩ := resOf_spec hr₁
          obtain rfl := Option.some.inj h
          refine ⟨toPolynomial_ne_zero.mp
            (toPolynomial_gcd_ne_zero (toPolynomial_ne_zero.mpr hr₀0)), fun c hc => ?_⟩
          refine eval_gcd_eq_zero ?_ ?_
          · rw [hr₀e]
            exact valuesAt_spec 0 hb h₀ hc
          · rw [hr₁e]
            exact valuesAt_spec 1 hb h₁ hc
  · simp at h

/-- Every natural root of `res_θ(d, A − z B) ≠ 0` is among `natRootsAbove b d A B`. -/
theorem natRootsAbove_mem [AlphaFits pα nc] {b : ℕ} [AlphaFits pα b] {n : ℕ}
    {d A B : DensePoly (K (nc + n))}
    (hr : DensePoly.resultant (constZ d) (subZMul A B) ≠ 0) {c : ℕ}
    (hc : (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K (nc + n)) = 0) :
    c ∈ natRootsAbove (nc := nc) b d A B := by
  have hexact : c ∈ natRootsK (nc := nc) (resZ d A B) := by
    rw [resZ_eq]
    exact (natRootsK_mem hr c).mpr hc
  unfold natRootsAbove
  split_ifs with hn
  · exact hexact
  · split
    · rename_i g hg
      obtain ⟨hg0, hgc⟩ := resAtPoints_spec (by omega) hg
      exact (natRootsK_mem (nc := b) (n := 0) hg0 c).mpr (hgc c hc)
    · exact hexact

/-- Every natural root of `res_θ(d, A − z B) ≠ 0` is among `resNatRoots d A B`. -/
theorem resNatRoots_mem [AlphaFits pα nc] {n : ℕ} {d A B : DensePoly (K (nc + n))}
    (hr : DensePoly.resultant (constZ d) (subZMul A B) ≠ 0) {c : ℕ}
    (hc : (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K (nc + n)) = 0) :
    c ∈ resNatRoots (nc := nc) d A B := by
  have : AlphaFits pα (if alphaDeg pα = 0 then 0 else 1) := ⟨by split <;> simp_all⟩
  exact natRootsAbove_mem hr hc

end Values

end SympyProofs.Calculus.RischExpLog
