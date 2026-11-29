module

public import SympyProofs.Calculus.RischExpLog.Specialize.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.Euclid.Proof

/-! Every natural root of `res_θ(d, A − z B)` is among `resNatRoots d A B`.

* **One variable.** When every coefficient of `d`, `A` and `B` over `K R (k + 1)` has a value at
  `t` in the newest variable, they lie in the subring `localSub` and their values are their
  images under `localHom`. At `z = c` the resultant is Mathlib's resultant of `d` and `A − c B`
  at the degrees in `θ` (`eval_resultant`). It is the image of the resultant over the subring,
  which `localHom` sends to the resultant of the values at the same degrees
  (`resultant_map_map`); when the degrees are kept, that is the resultant of the values at
  `z = c`.
* **Every variable.** `valueAt` takes the newest variable first, so the step above, once per
  variable, takes a natural root of the resultant to a root of the resultant of the values in
  `K R 0`. The degrees in between are kept, since the value of `0` is `0`.
* **Two points.** A root of both resultants is a root of their gcd, and the natural roots of the
  nonzero gcd read in `K R nc` are found by `natRootsK`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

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

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

theorem size_subZMul {n : ℕ} (A B : DensePoly (K R n)) :
    (subZMul A B).size = max A.size B.size := by
  apply le_antisymm
  · unfold subZMul
    exact (DensePoly.size_ofCoeffs_le _).trans (by simp)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := DensePoly.coeff_eq_zero_of_size_le (subZMul A B)
      (i := max A.size B.size - 1) (by omega)
    rw [coeff_subZMul] at h0
    have h1 := congrArg Bridge.toPolynomial h0
    rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_C, Bridge.toPolynomial_monomial] at h1
    change _ = Bridge.toPolynomial 0 at h1
    rw [Bridge.toPolynomial_zero] at h1
    have ha := congrArg (fun p => p.coeff 0) h1
    have hb := congrArg (fun p => p.coeff 1) h1
    simp [coeff_monomial, coeff_C] at ha hb
    rcases le_total A.size B.size with h | h
    · rw [max_eq_right h] at hb
      exact DensePoly.coeff_last_ne_zero_of_pos_size B (by omega) hb
    · rw [max_eq_left h] at ha
      exact DensePoly.coeff_last_ne_zero_of_pos_size A (by omega) ha

theorem valueAt_zero (s : ℕ) : ∀ k, valueAt (R := R) s k 0 = some 0
  | 0 => rfl
  | k + 1 => by
    simp only [valueAt, K.valueNewest_eq, K.splitValue_zero]
    exact valueAt_zero s k

/-- The coefficients of `P` lie in `localSub`, with the coefficients of `Q` as values. -/
theorem exists_lift_local {k : ℕ} {t : K R k} {P : DensePoly (K R (k + 1))}
    {Q : DensePoly (K R k)}
    (h : ∀ j, ∃ hj : P.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = Q.coeff j) :
    ∃ P' : (localSub (genEval k) t)[X],
      P'.map (localSub (genEval k) t).subtype = Bridge.toPolynomial P ∧
        P'.map (localHom (genEval_injective k)) = Bridge.toPolynomial Q := by
  have hsub : (↑(Bridge.toPolynomial P).coeffs : Set (K R (k + 1))) ⊆
      localSub (genEval k) t := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [Bridge.coeff_toPolynomial]
    exact (h j).1
  refine ⟨(Bridge.toPolynomial P).toSubring _ hsub, map_toSubring _ _ _, ?_⟩
  ext j
  rw [Polynomial.coeff_map, Bridge.coeff_toPolynomial]
  obtain ⟨hj, hv⟩ := h j
  rw [← hv]
  congr 1
  apply Subtype.ext
  rw [coeff_toSubring, Bridge.coeff_toPolynomial]

/-- One variable at `t`: a natural root of `res_θ(d, A − z B)` is a root of the resultant of the
values, when the degrees in `θ` are kept. -/
theorem eval_resultant_local {k : ℕ} {t : K R k} {d A B : DensePoly (K R (k + 1))}
    {d' A' B' : DensePoly (K R k)}
    (hd : ∀ j, ∃ hj : d.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = d'.coeff j)
    (hA : ∀ j, ∃ hj : A.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = A'.coeff j)
    (hB : ∀ j, ∃ hj : B.coeff j ∈ localSub (genEval k) t,
      localHom (genEval_injective k) ⟨_, hj⟩ = B'.coeff j)
    (hsd : d'.size = d.size) (hsAB : max A'.size B'.size = max A.size B.size) {c : ℕ}
    (hc : (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K R (k + 1)) = 0) :
    (Bridge.toPolynomial (DensePoly.resultant (constZ d') (subZMul A' B'))).eval
      (c : K R k) = 0 := by
  obtain ⟨dO, hd₁, hd₂⟩ := exists_lift_local hd
  obtain ⟨AO, hA₁, hA₂⟩ := exists_lift_local hA
  obtain ⟨BO, hB₁, hB₂⟩ := exists_lift_local hB
  have hM : (constZ d').natDegree = (constZ d).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one, size_constZ,
      size_constZ, hsd]
  have hN : (subZMul A' B').natDegree = (subZMul A B).natDegree := by
    rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one, size_subZMul,
      size_subZMul, hsAB]
  rw [Bridge.eval_toPolynomial, DensePoly.eval_resultant, specialize_constZ,
    specialize_subZMul] at hc ⊢
  rw [hM, hN]
  have hg : Bridge.toPolynomial A - C (c : K R (k + 1)) * Bridge.toPolynomial B =
      (AO - C (c : localSub (genEval k) t) * BO).map (localSub (genEval k) t).subtype := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hA₁, hB₁,
      map_natCast (localSub (genEval k) t).subtype]
  have hg' : Bridge.toPolynomial A' - C (c : K R k) * Bridge.toPolynomial B' =
      (AO - C (c : localSub (genEval k) t) * BO).map (localHom (genEval_injective k)) := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hA₂, hB₂,
      map_natCast (localHom (genEval_injective k))]
  rw [← hd₁, hg, resultant_map_map] at hc
  rw [← hd₂, hg', resultant_map_map]
  have h0 : resultant dO (AO - C (c : localSub (genEval k) t) * BO) (constZ d).natDegree
      (subZMul A B).natDegree = 0 := Subtype.ext hc
  rw [h0, map_zero]

/-- One variable at a time from the newest: a natural root of `res_θ(d, A − z B)` is a root of
the resultant of the values in `K R 0`, when the degrees in `θ` are kept. -/
theorem eval_resultant_valueAt (s : ℕ) : ∀ (k : ℕ) {d A B : DensePoly (K R k)}
    {d' A' B' : DensePoly (K R 0)},
    (∀ j, valueAt s k (d.coeff j) = some (d'.coeff j)) →
    (∀ j, valueAt s k (A.coeff j) = some (A'.coeff j)) →
    (∀ j, valueAt s k (B.coeff j) = some (B'.coeff j)) →
    d'.size = d.size → max A'.size B'.size = max A.size B.size → ∀ {c : ℕ},
    (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval (c : K R k) = 0 →
    (Bridge.toPolynomial (DensePoly.resultant (constZ d') (subZMul A' B'))).eval
      (c : K R 0) = 0
  | 0, d, A, B, d', A', B', hd, hA, hB, _, _, c, hc => by
    have e : ∀ {P Q : DensePoly (K R 0)}, (∀ j, valueAt s 0 (P.coeff j) = some (Q.coeff j)) →
        Q = P := fun h => DensePoly.ext_coeff fun j => (Option.some.inj (h j)).symm
    rw [e hd, e hA, e hB]
    exact hc
  | k + 1, d, A, B, d', A', B', hd, hA, hB, hsd, hsAB, c, hc => by
    let g : K R (k + 1) → K R k := fun x => (K.valueNewest (pointCoord s k) x).getD 0
    have hg0 : g 0 = 0 := by simp [g, K.valueNewest_eq, K.splitValue_zero]
    have step : ∀ {P : DensePoly (K R (k + 1))} {Q : DensePoly (K R 0)},
        (∀ j, valueAt s (k + 1) (P.coeff j) = some (Q.coeff j)) →
        (∀ j, ∃ hj : P.coeff j ∈ localSub (genEval k) ((pointCoord s k : ℕ) : K R k),
          localHom (genEval_injective k) ⟨_, hj⟩ =
            (DensePoly.ofCoeffs (P.toArray.map g)).coeff j) ∧
        (∀ j, valueAt s k ((DensePoly.ofCoeffs (P.toArray.map g)).coeff j) =
          some (Q.coeff j)) := by
      intro P Q h
      have hv : ∀ j, ∃ y, K.valueNewest (pointCoord s k) (P.coeff j) = some y ∧
          valueAt s k y = some (Q.coeff j) := by
        intro j
        have hj := h j
        simp only [valueAt] at hj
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
    have hle : ∀ {P : DensePoly (K R (k + 1))} {Q : DensePoly (K R 0)},
        (∀ j, valueAt s k ((DensePoly.ofCoeffs (P.toArray.map g)).coeff j) =
          some (Q.coeff j)) →
        Q.size ≤ (DensePoly.ofCoeffs (P.toArray.map g)).size ∧
          (DensePoly.ofCoeffs (P.toArray.map g)).size ≤ P.size := by
      intro P Q h
      refine ⟨size_le_of_coeff fun j hj => ?_, size_le_of_coeff fun j hj => ?_⟩
      · have := h j
        rw [hj, valueAt_zero] at this
        exact (Option.some.inj this).symm
      · rw [coeff_ofCoeffs_map g hg0, hj, hg0]
    obtain ⟨hd₃, hd₄⟩ := hle hd₂
    obtain ⟨hA₃, hA₄⟩ := hle hA₂
    obtain ⟨hB₃, hB₄⟩ := hle hB₂
    have hc₁ := eval_resultant_local hd₁ hA₁ hB₁ (by omega) (by omega) hc
    exact eval_resultant_valueAt s k hd₂ hA₂ hB₂ (by omega) (by omega) hc₁

/-- The values at a point keep every natural root of the resultant. -/
theorem valuesAt_spec (s : ℕ) {n : ℕ} {d A B : DensePoly (K R n)}
    {v : DensePoly (K R 0) × DensePoly (K R 0) × DensePoly (K R 0)}
    (h : valuesAt s d A B = some v) {c : ℕ}
    (hc : (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K R n) = 0) :
    (Bridge.toPolynomial (DensePoly.resultant (constZ v.1) (subZMul v.2.1 v.2.2))).eval
      (c : K R 0) = 0 := by
  unfold valuesAt at h
  split at h
  · rename_i d' A' B' hd hA hB
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    exact eval_resultant_valueAt s n (mapCoeffs?_coeff (valueAt_zero s n) hd)
      (mapCoeffs?_coeff (valueAt_zero s n) hA) (mapCoeffs?_coeff (valueAt_zero s n) hB) hs.1
      hs.2 hc
  · simp at h

theorem resOf_spec {v : DensePoly (K R 0) × DensePoly (K R 0) × DensePoly (K R 0)}
    {r : DensePoly (K R 0)} (h : resOf v = some r) :
    r ≠ 0 ∧ r = DensePoly.resultant (constZ v.1) (subZMul v.2.1 v.2.2) := by
  unfold resOf at h
  dsimp only at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  exact ⟨by simpa using h0, resZ_eq _ _ _⟩

/-- A root of both `p` and `q` is a root of their gcd. -/
theorem eval_gcd_eq_zero {F : Type} [Field F] [DecidableEq F] [DensePoly.GcdLaws F]
    {p q : DensePoly F} {a : F} (hp : (Bridge.toPolynomial p).eval a = 0)
    (hq : (Bridge.toPolynomial q).eval a = 0) :
    (Bridge.toPolynomial (DensePoly.gcd p q)).eval a = 0 := by
  have h1 : X - C a ∣ EuclideanDomain.gcd (Bridge.toPolynomial p) (Bridge.toPolynomial q) :=
    EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)
  exact dvd_iff_isRoot.mp (h1.trans (Bridge.toPolynomial_gcd_associated p q).symm.dvd)

/-- `resAtPoints` is nonzero, and a natural root of the resultant is a root of it. -/
theorem resAtPoints_spec {n : ℕ} {d A B : DensePoly (K R n)} {g : DensePoly (K R 0)}
    (h : resAtPoints d A B = some g) :
    g ≠ 0 ∧ ∀ c : ℕ, (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K R n) = 0 → (Bridge.toPolynomial g).eval (c : K R 0) = 0 := by
  unfold resAtPoints at h
  split at h
  · rename_i v₀ v₁ h₀ h₁
    split at h
    · simp at h
    · rename_i r₀ hr₀
      obtain ⟨hr₀0, hr₀e⟩ := resOf_spec hr₀
      split_ifs at h with hv
      · obtain rfl := Option.some.inj h
        exact ⟨hr₀0, fun c hc => by rw [hr₀e]; exact valuesAt_spec 0 h₀ hc⟩
      · split at h
        · simp at h
        · rename_i r₁ hr₁
          obtain ⟨-, hr₁e⟩ := resOf_spec hr₁
          obtain rfl := Option.some.inj h
          refine ⟨toPolynomial_ne_zero.mp
            (toPolynomial_gcd_ne_zero (toPolynomial_ne_zero.mpr hr₀0)), fun c hc => ?_⟩
          refine eval_gcd_eq_zero ?_ ?_
          · rw [hr₀e]
            exact valuesAt_spec 0 h₀ hc
          · rw [hr₁e]
            exact valuesAt_spec 1 h₁ hc
  · simp at h

/-- `liftConst` as a ring homomorphism. -/
def liftConstHom : (k : ℕ) → K R 0 →+* K R k
  | 0 => RingHom.id _
  | k + 1 => K.liftHom.comp (liftConstHom k)

theorem liftConst_eq : ∀ (k : ℕ) (x : K R 0), liftConst k x = liftConstHom k x
  | 0, _ => rfl
  | k + 1, x => by
    rw [liftConst, liftConstHom, RingHom.comp_apply, K.liftHom_apply, liftConst_eq k x]

/-- Every natural root of `res_θ(d, A − z B) ≠ 0` is among `resNatRoots d A B`. -/
theorem resNatRoots_mem [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {n : ℕ} {d A B : DensePoly (K R (nc + n))}
    (hr : DensePoly.resultant (constZ d) (subZMul A B) ≠ 0) {c : ℕ}
    (hc : (Bridge.toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).eval
      (c : K R (nc + n)) = 0) :
    c ∈ resNatRoots (nc := nc) d A B := by
  have hexact : c ∈ natRootsK (nc := nc) (resZ d A B) := by
    rw [resZ_eq]
    exact (natRootsK_mem hr c).mpr hc
  unfold resNatRoots
  split_ifs
  · exact hexact
  · split
    · rename_i g hg
      obtain ⟨hg0, hgc⟩ := resAtPoints_spec hg
      have hmap : Bridge.toPolynomial (DensePoly.ofCoeffs (g.toArray.map (liftConst nc))) =
          (Bridge.toPolynomial g).map (liftConstHom (R := R) nc) := by
        rw [show (liftConst (R := R) nc) = ⇑(liftConstHom nc) from funext (liftConst_eq nc),
          Bridge.toPolynomial_ofCoeffs_map]
      refine (natRootsK_mem (n := 0) ?_ c).mpr ?_
      · intro h0
        have h1 := congrArg Bridge.toPolynomial h0
        rw [hmap, Bridge.toPolynomial_zero] at h1
        exact Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hg0) h1
      · rw [hmap, eval_natCast_map, hgc c hc, map_zero]
    · exact hexact

end Values

end SympyProofs.Calculus.RischExpLog
