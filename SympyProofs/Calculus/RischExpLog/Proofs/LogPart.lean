module

public import SympyProofs.Calculus.RischExpLog.Proofs.Elementary

/-! The logarithmic part is correct: Euclid's algorithm over `F[z]/(Q)`, the residue criterion, and
the logarithmic part of a simple element. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! Euclid's algorithm over `F[z]/(P)` is correct at every root of `P` in the model.

* `evZ α` evaluates a polynomial in `z` over `K (nc + n)` at `α` in the model, and `evθ α` does so
  coefficient by coefficient for a polynomial in `θ` over `K (nc + n) [z]`.
* At a root `α` of `P`, reducing the coefficients modulo `P` does not change `evθ α`, and the
  steps of `gcdMod` act on `evθ α` as Euclid's algorithm does over the model: scaling by a unit
  and subtracting multiples.
* `gcdMod` splits `P` into factors `P'` whose product is `P` up to a unit, and its `G` has, at
  each root `α` of `P'`, `evθ α G` nonzero and associated to the gcd of `evθ α p` and
  `evθ α q`. -/

section EuclidPart

open HexPolyTheory (natDegree_toPolynomial toPolynomial toPolynomial_C toPolynomial_add
  toPolynomial_mod toPolynomial_monomial toPolynomial_mul toPolynomial_one toPolynomial_scale
  toPolynomial_sub toPolynomial_zero)

open Hex Polynomial

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k]

section Eval

variable [AlphaFits pα nc]

/-- A polynomial in `z` over `K (nc + n)`, evaluated at `α` in the model. -/
noncomputable def evZ (α : Model k n) (p : DensePoly (K (nc + n))) : Model k n :=
  ((toPolynomial p).map (K.val k)).eval α

variable {k} {α : Model k n}

theorem evZ_zero : evZ k α (0 : DensePoly (K (nc + n))) = 0 := by
  rw [evZ, toPolynomial_zero, Polynomial.map_zero, eval_zero]

theorem evZ_one : evZ k α (1 : DensePoly (K (nc + n))) = 1 := by
  rw [evZ, toPolynomial_one, Polynomial.map_one, eval_one]

theorem evZ_sub (p q : DensePoly (K (nc + n))) : evZ k α (p - q) = evZ k α p - evZ k α q := by
  rw [evZ, toPolynomial_sub, Polynomial.map_sub, eval_sub, evZ, evZ]

theorem evZ_mul (p q : DensePoly (K (nc + n))) : evZ k α (p * q) = evZ k α p * evZ k α q := by
  rw [evZ, toPolynomial_mul, Polynomial.map_mul, eval_mul, evZ, evZ]

theorem evZ_C (c : K (nc + n)) : evZ k α (DensePoly.C c) = K.val k c := by
  rw [evZ, toPolynomial_C, Polynomial.map_C, eval_C]

theorem evZ_monomial_one (b : K (nc + n)) : evZ k α (DensePoly.monomial 1 b) = K.val k b * α := by
  rw [evZ, toPolynomial_monomial, Polynomial.map_monomial, eval_monomial, pow_one]

/-- At a root of `P`, reduction modulo `P` does not change the value. -/
theorem evZ_mod {P : DensePoly (K (nc + n))} (hα : evZ k α P = 0) (x : DensePoly (K (nc + n))) :
    evZ k α (x % P) = evZ k α x := by
  have h := EuclideanDomain.mod_add_div (toPolynomial x) (toPolynomial P)
  rw [← toPolynomial_mod] at h
  have := congrArg (fun q => (q.map (K.val k)).eval α) h
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at this
  rw [evZ, evZ, ← this]
  rw [evZ] at hα
  rw [hα, zero_mul, add_zero]

/-- A polynomial in `θ` over `K (nc + n) [z]`, with `z` evaluated at `α` in the model. -/
noncomputable def evθ (k : Type) [Field k] [Algebra (K nc) k] (α : Model k n)
    (p : DensePoly (DensePoly (K (nc + n)))) : (Model k n)[X] :=
  ∑ i ∈ Finset.range p.size, monomial i (evZ k α (p.coeff i))

theorem coeff_evθ (p : DensePoly (DensePoly (K (nc + n)))) (i : ℕ) :
    (evθ k α p).coeff i = evZ k α (p.coeff i) := by
  unfold evθ
  rw [finsetSum_coeff]
  by_cases hi : i < p.size
  · rw [Finset.sum_eq_single i]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      exact coeff_monomial_of_ne _ (Ne.symm hj)
    · intro h
      exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero, DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    · exact evZ_zero.symm
    · intro j hj
      exact coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hj; omega)

theorem evθ_ext {p q : DensePoly (DensePoly (K (nc + n)))}
    (h : ∀ i, evZ k α (p.coeff i) = evZ k α (q.coeff i)) : evθ k α p = evθ k α q := by
  ext i
  rw [coeff_evθ, coeff_evθ, h]

end Eval

section Ops

variable {k} {α : Model k n}

theorem coeff_reduceMod (P : DensePoly (K (nc + n))) (p : DensePoly (DensePoly (K (nc + n))))
    (i : ℕ) :
    (reduceMod P p).coeff i = p.coeff i % P :=
  coeff_ofCoeffs_map (· % P) (dense_zero_mod P) p i

theorem coeff_scaleMod (P c : DensePoly (K (nc + n))) (p : DensePoly (DensePoly (K (nc + n))))
    (i : ℕ) :
    (scaleMod P c p).coeff i = (c * p.coeff i) % P :=
  coeff_ofCoeffs_map (fun x => (c * x) % P)
    (show (c * 0) % P = 0 by rw [dense_mul_zero, dense_zero_mod]) p i

theorem coeff_subShiftMod (P c : DensePoly (K (nc + n))) (j : ℕ)
    (p q : DensePoly (DensePoly (K (nc + n))))
    (i : ℕ) : (subShiftMod P c j p q).coeff i =
      (p.coeff i - if j ≤ i then c * q.coeff (i - j) else 0) % P := by
  unfold subShiftMod
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hi : i < max p.size (q.size + j)
  · rw [Array.getElem?_eq_getElem (by simpa using hi)]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    change (0 : DensePoly (K (nc + n))) = (0 - _) % P
    split_ifs with hj
    · rw [DensePoly.coeff_eq_zero_of_size_le q (by omega)]
      change (0 : DensePoly (K (nc + n))) = (0 - c * 0) % P
      rw [dense_mul_zero, dense_sub_zero, dense_zero_mod]
    · rw [dense_sub_zero, dense_zero_mod]

theorem size_reduceMod_le (P : DensePoly (K (nc + n))) (p : DensePoly
    (DensePoly (K (nc + n)))) :
    (reduceMod P p).size ≤ p.size :=
  (DensePoly.size_ofCoeffs_le _).trans (by simp)

theorem size_scaleMod_le (P c : DensePoly (K (nc + n))) (p : DensePoly
    (DensePoly (K (nc + n)))) :
    (scaleMod P c p).size ≤ p.size :=
  (DensePoly.size_ofCoeffs_le _).trans (by simp)

theorem dense_one_ne_zero : (1 : DensePoly (K (nc + n))) ≠ 0 := fun h => by
  have := congrArg toPolynomial h
  rw [toPolynomial_one, toPolynomial_zero] at this
  exact one_ne_zero this

/-- When `c` inverts the leading coefficient of `q` modulo `P`, `scaleMod P c q` keeps the size of
`q` and has leading coefficient `1`. -/
theorem scaleMod_spec {P c : DensePoly (K (nc + n))} {q : DensePoly (DensePoly (K (nc + n)))}
    (hq : 0 < q.size) (htop : (c * q.leadingCoeff) % P = 1) :
    (scaleMod P c q).size = q.size ∧ (scaleMod P c q).leadingCoeff = 1 := by
  have hcoeff : (scaleMod P c q).coeff (q.size - 1) = 1 := by
    rw [coeff_scaleMod, ← DensePoly.leadingCoeff_eq_coeff_last q hq, htop]
  have hsize : (scaleMod P c q).size = q.size := by
    refine le_antisymm (size_scaleMod_le P c q) ?_
    by_contra hlt
    rw [not_le] at hlt
    rw [DensePoly.coeff_eq_zero_of_size_le _ (by omega)] at hcoeff
    exact dense_one_ne_zero hcoeff.symm
  refine ⟨hsize, ?_⟩
  rw [DensePoly.leadingCoeff_eq_coeff_last _ (by omega), hsize, hcoeff]

/-- One step of the remainder cancels the leading coefficient. -/
theorem size_subShiftMod_lt (P : DensePoly (K (nc + n))) {p q : DensePoly
    (DensePoly (K (nc + n)))}
    (hq : q.leadingCoeff = 1) (hqpos : 0 < q.size) (hpq : q.size ≤ p.size) :
    (subShiftMod P p.leadingCoeff (p.size - q.size) p q).size < p.size := by
  have hle : (subShiftMod P p.leadingCoeff (p.size - q.size) p q).size ≤ p.size - 1 := by
    refine size_le_of_coeff_eq_zero fun i hi => ?_
    rw [coeff_subShiftMod, ite_eq_left (by omega : p.size - q.size ≤ i)]
    change _ % P = 0
    rcases Nat.lt_or_ge i p.size with hlt | hge
    · have hi' : i = p.size - 1 := by omega
      have hiq : i - (p.size - q.size) = q.size - 1 := by omega
      rw [hiq, ← DensePoly.leadingCoeff_eq_coeff_last q hqpos, hq, dense_mul_one, hi',
        ← DensePoly.leadingCoeff_eq_coeff_last p (by omega), dense_sub_self, dense_zero_mod]
    · rw [DensePoly.coeff_eq_zero_of_size_le p hge,
        DensePoly.coeff_eq_zero_of_size_le q (by omega : q.size ≤ i - (p.size - q.size))]
      change (0 - p.leadingCoeff * 0) % P = 0
      rw [dense_mul_zero, dense_sub_zero, dense_zero_mod]
  omega

variable [AlphaFits pα nc]

theorem evθ_reduceMod {P : DensePoly (K (nc + n))} (hα : evZ k α P = 0)
    (p : DensePoly (DensePoly (K (nc + n)))) : evθ k α (reduceMod P p) = evθ k α p :=
  evθ_ext fun i => by rw [coeff_reduceMod, evZ_mod hα]

theorem evθ_scaleMod {P : DensePoly (K (nc + n))} (hα : evZ k α P = 0)
    (c : DensePoly (K (nc + n)))
    (p : DensePoly (DensePoly (K (nc + n)))) :
    evθ k α (scaleMod P c p) = C (evZ k α c) * evθ k α p := by
  ext i
  rw [coeff_evθ, coeff_scaleMod, evZ_mod hα, evZ_mul, coeff_C_mul, coeff_evθ]

theorem evθ_subShiftMod {P : DensePoly (K (nc + n))} (hα : evZ k α P = 0)
    (c : DensePoly (K (nc + n)))
    (j : ℕ) (p q : DensePoly (DensePoly (K (nc + n)))) :
    evθ k α (subShiftMod P c j p q) = evθ k α p - C (evZ k α c) * X ^ j * evθ k α q := by
  ext i
  rw [coeff_evθ, coeff_subShiftMod, evZ_mod hα, evZ_sub, coeff_sub, coeff_evθ, mul_comm (C _),
    mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hj
  · rw [evZ_mul, coeff_evθ]
  · rw [evZ_zero]

/-- The remainder by a `q` with leading coefficient `1`: smaller than `q`, and congruent to `p`
modulo `q` at every root of `P`. -/
theorem remMod_spec {P : DensePoly (K (nc + n))} {q : DensePoly (DensePoly (K (nc + n)))}
    (hq : q.leadingCoeff = 1) (hqpos : 0 < q.size) :
    ∀ (fuel : ℕ) (p : DensePoly (DensePoly (K (nc + n)))), p.size ≤ fuel →
      (remMod P q fuel p).size < q.size ∧ ∀ α, evZ k α P = 0 →
        ∃ Q : (Model k n)[X], evθ k α (remMod P q fuel p) = evθ k α p - Q * evθ k α q := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp
    refine ⟨by simp only [remMod]; omega, fun α _ => ⟨0, by simp [remMod]⟩⟩
  | succ fuel ih =>
    intro p hp
    unfold remMod
    split
    · exact ⟨by assumption, fun α _ => ⟨0, by simp⟩⟩
    · rename_i hlt
      rw [not_lt] at hlt
      have hs := size_subShiftMod_lt P hq hqpos hlt
      obtain ⟨h1, h2⟩ := ih (subShiftMod P p.leadingCoeff (p.size - q.size) p q) (by omega)
      refine ⟨h1, fun α hα => ?_⟩
      obtain ⟨Q, hQ⟩ := h2 α hα
      refine ⟨C (evZ k α p.leadingCoeff) * X ^ (p.size - q.size) + Q, ?_⟩
      rw [hQ, evθ_subShiftMod hα]
      ring

end Ops

section Gcd

variable {k}

variable [AlphaFits pα nc]

theorem evθ_zero {α : Model k n} : evθ k α (0 : DensePoly (DensePoly (K (nc + n)))) = 0 := by
  ext i
  rw [coeff_evθ, coeff_zero]
  change evZ k α 0 = 0
  exact evZ_zero

theorem evZ_eq_zero_of_dvd {a b : DensePoly (K (nc + n))}
    (h : toPolynomial a ∣ toPolynomial b) {α : Model k n} (ha : evZ k α a = 0) :
    evZ k α b = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [evZ] at ha ⊢
  rw [hc, Polynomial.map_mul, eval_mul, ha, zero_mul]

/-- Euclid's algorithm over `F[z]/(P)`. The factors `P'` multiply to `P` up to a unit, each divides
`P` and is not constant, the coefficients of `G` are reduced modulo `P'`, and at every root `α` of
`P'`, `evθ α G` is nonzero and has exactly the common divisors of `evθ α p` and `evθ α q`. -/
theorem gcdMod_spec :
    ∀ (fuel : ℕ) (P : DensePoly (K (nc + n))) (p q : DensePoly (DensePoly (K (nc + n)))),
      toPolynomial P ≠ 0 → P.size + q.size ≤ fuel →
      (∀ α : Model k n, evZ k α P = 0 → evθ k α p ≠ 0) →
      Associated (toPolynomial P)
          ((gcdMod fuel P p q).map fun x => toPolynomial x.1).prod ∧
        ∀ x ∈ gcdMod fuel P p q, 1 < x.1.size ∧
          toPolynomial x.1 ∣ toPolynomial P ∧
          (∀ i, (toPolynomial (x.2.coeff i)).degree < (toPolynomial x.1).degree) ∧
          ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0 ∧
            ∀ c : (Model k n)[X], c ∣ evθ k α x.2 ↔ c ∣ evθ k α p ∧ c ∣ evθ k α q := by
  intro fuel
  induction fuel with
  | zero =>
    intro P p q hP hsize _
    exfalso
    have : P.size = 0 := by omega
    exact hP (by rw [(DensePoly.size_eq_zero_iff P).mp this, toPolynomial_zero])
  | succ fuel ih =>
    intro P p q hP hsize hp
    unfold gcdMod
    split
    · rename_i hP1
      refine ⟨?_, fun x hx => absurd hx (by simp)⟩
      simp only [List.map_nil, List.prod_nil]
      exact associated_one_iff_isUnit.mpr (isUnit_of_size_le_one hP hP1)
    rename_i hP1
    rw [not_le] at hP1
    dsimp only
    have hq₁ : ∀ α : Model k n, evZ k α P = 0 → evθ k α (reduceMod P q) = evθ k α q :=
      fun α hα => evθ_reduceMod hα q
    split
    · rename_i hq0
      have hq0 : reduceMod P q = 0 := (DensePoly.size_eq_zero_iff _).mp (by simpa using hq0)
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨hP1, dvd_rfl, fun i => ?_, fun α hα => ⟨?_, fun c => ?_⟩⟩
      · rw [coeff_reduceMod, toPolynomial_mod]
        exact degree_mod_lt _ hP
      · rw [evθ_reduceMod hα]
        exact hp α hα
      · rw [evθ_reduceMod hα, ← hq₁ α hα, hq0, evθ_zero]
        simp
    rename_i hq0
    have hqpos : 0 < (reduceMod P q).size := by
      by_contra h0
      exact hq0 (by simp [show (reduceMod P q).size = 0 by omega])
    have hc0 : (reduceMod P q).leadingCoeff ≠ 0 :=
      DensePoly.leadingCoeff_ne_zero_of_pos_size _ hqpos
    have hTc0 : toPolynomial (reduceMod P q).leadingCoeff ≠ 0 :=
      toPolynomial_ne_zero.mpr hc0
    have hqsize := size_reduceMod_le P q
    split
    · -- the leading coefficient is invertible modulo `P`
      rename_i cinv hinv
      have htop : (cinv * (reduceMod P q).leadingCoeff) % P = 1 :=
        mod_eq_one hP1 (by rw [toPolynomial_mul, mul_comm]; exact invMod_spec hinv)
      obtain ⟨hq'size, hq'lc⟩ := scaleMod_spec (P := P) (c := cinv) hqpos htop
      have hq'pos : 0 < (scaleMod P cinv (reduceMod P q)).size := by omega
      obtain ⟨hrsize, hrcong⟩ := remMod_spec (k := k) (P := P) hq'lc hq'pos p.size (reduceMod P p)
        (size_reduceMod_le P p)
      have hq'ne : ∀ α : Model k n, evZ k α P = 0 →
          evθ k α (scaleMod P cinv (reduceMod P q)) ≠ 0 := by
        intro α _ h0
        have := congrArg (fun f => f.coeff ((scaleMod P cinv (reduceMod P q)).size - 1)) h0
        simp only [coeff_evθ, coeff_zero] at this
        rw [← DensePoly.leadingCoeff_eq_coeff_last _ hq'pos, hq'lc, evZ_one] at this
        exact one_ne_zero this
      obtain ⟨hassoc, hout⟩ := ih P (scaleMod P cinv (reduceMod P q))
        (remMod P (scaleMod P cinv (reduceMod P q)) p.size (reduceMod P p)) hP (by omega) hq'ne
      refine ⟨hassoc, fun x hx => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hout x hx
      refine ⟨h1, h2, h3, fun α hα => ?_⟩
      have hαP := evZ_eq_zero_of_dvd h2 hα
      obtain ⟨h5, h6⟩ := h4 α hα
      refine ⟨h5, fun c => ?_⟩
      obtain ⟨Q, hQ⟩ := hrcong α hαP
      have hu : evZ k α cinv ≠ 0 := by
        intro h0
        have := congrArg (evZ k α) htop
        rw [evZ_mod hαP, evZ_mul, h0, zero_mul, evZ_one] at this
        exact zero_ne_one this
      rw [h6, hQ, evθ_reduceMod hαP, evθ_scaleMod hαP, hq₁ α hαP]
      have hunit : IsUnit (C (evZ k α cinv)) := isUnit_C.mpr hu.isUnit
      constructor
      · rintro ⟨hc1, hc2⟩
        have hq : c ∣ evθ k α q := hunit.dvd_mul_left.mp hc1
        exact ⟨by simpa using dvd_add hc2 (dvd_mul_of_dvd_right hc1 Q), hq⟩
      · rintro ⟨hc1, hc2⟩
        have hq : c ∣ C (evZ k α cinv) * evθ k α q := hunit.dvd_mul_left.mpr hc2
        exact ⟨hq, dvd_sub hc1 (dvd_mul_of_dvd_right hq Q)⟩
    · -- the leading coefficient is a zero divisor: split `P`
      rename_i hnone
      have hg0 : toPolynomial (gcdMonic (reduceMod P q).leadingCoeff P) ≠ 0 :=
        toPolynomial_gcd_ne_zero hTc0
      have hg : 1 < (gcdMonic (reduceMod P q).leadingCoeff P).size := by
        by_contra hle
        obtain ⟨u, hu⟩ := invMod_isSome (EuclideanDomain.gcd_isUnit_iff.mp
          ((toPolynomial_gcdMonic_associated _ P).isUnit_iff.mp
            (isUnit_of_size_le_one hg0 (not_lt.mp hle))))
        rw [hu] at hnone
        exact absurd hnone (by simp)
      have hgc := toPolynomial_gcd_dvd_left (reduceMod P q).leadingCoeff P
      have hgP := toPolynomial_gcd_dvd_right (reduceMod P q).leadingCoeff P
      generalize gcdMonic (reduceMod P q).leadingCoeff P = g at hg0 hgc hgP hg
      obtain ⟨u, hu0, hTg'⟩ := toPolynomial_toMonic g
      have hassg : Associated (toPolynomial (toMonic g)) (toPolynomial g) := by
        rw [hTg']
        exact (associated_isUnit_mul_left_iff (isUnit_C.mpr hu0.isUnit)).mpr (Associated.refl _)
      generalize toMonic g = g' at hTg' hassg
      have hg'0 : toPolynomial g' ≠ 0 := fun h0 => hg0 (hassg.eq_zero_iff.mp h0)
      have hg'P : toPolynomial g' ∣ toPolynomial P := hassg.dvd.trans hgP
      obtain ⟨Pc, hPc⟩ := hg'P
      have hTPc : toPolynomial (P / g') = Pc := by
        rw [toPolynomial_div hg'0 ⟨Pc, hPc⟩, hPc, mul_div_cancel_left₀ _ hg'0]
      have hPc0 : Pc ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hPc
        exact hP hPc
      -- degrees
      have hdg : (toPolynomial g').natDegree = (toPolynomial g).natDegree := by
        rw [hTg', natDegree_C_mul hu0]
      have hgpos : 1 ≤ (toPolynomial g).natDegree := by
        have := size_eq_natDegree_add_one hg0
        omega
      have hcdeg : (toPolynomial (reduceMod P q).leadingCoeff).degree <
          (toPolynomial P).degree := by
        rw [DensePoly.leadingCoeff_eq_coeff_last _ hqpos, coeff_reduceMod, toPolynomial_mod]
        exact degree_mod_lt _ hP
      have hgle : (toPolynomial g).natDegree < (toPolynomial P).natDegree :=
        lt_of_le_of_lt (natDegree_le_of_dvd hgc hTc0)
          (natDegree_lt_natDegree hTc0 hcdeg)
      have hPdeg : (toPolynomial P).natDegree =
          (toPolynomial g').natDegree + Pc.natDegree := by
        rw [hPc, natDegree_mul hg'0 hPc0]
      have hsP := size_eq_natDegree_add_one hP
      have hsg' := size_eq_natDegree_add_one hg'0
      have hsPc := size_eq_natDegree_add_one (P := P / g') (by rw [hTPc]; exact hPc0)
      rw [hTPc] at hsPc
      have hroots : ∀ (x : DensePoly (K (nc + n))),
          toPolynomial x ∣ toPolynomial P →
          ∀ α : Model k n, evZ k α x = 0 → evθ k α p ≠ 0 :=
        fun x hx α hα => hp α (evZ_eq_zero_of_dvd hx hα)
      have hg'dvd : toPolynomial g' ∣ toPolynomial P := ⟨Pc, hPc⟩
      have hPcdvd : toPolynomial (P / g') ∣ toPolynomial P :=
        ⟨toPolynomial g', by rw [hTPc, hPc, mul_comm]⟩
      obtain ⟨h1a, h1b⟩ := ih g' p (reduceMod P q) hg'0 (by omega) (hroots g' hg'dvd)
      obtain ⟨h2a, h2b⟩ := ih (P / g') p (reduceMod P q) (by rw [hTPc]; exact hPc0)
        (by omega) (hroots _ hPcdvd)
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.map_append, List.prod_append, hPc, ← hTPc]
        exact h1a.mul_mul h2a
      · have hcase : ∀ D : DensePoly (K (nc + n)), toPolynomial D ∣ toPolynomial P →
            (1 < x.1.size ∧ toPolynomial x.1 ∣ toPolynomial D ∧
              (∀ i, (toPolynomial (x.2.coeff i)).degree <
                (toPolynomial x.1).degree) ∧
              ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0 ∧
                ∀ c : (Model k n)[X], c ∣ evθ k α x.2 ↔
                  c ∣ evθ k α p ∧ c ∣ evθ k α (reduceMod P q)) →
            1 < x.1.size ∧ toPolynomial x.1 ∣ toPolynomial P ∧
              (∀ i, (toPolynomial (x.2.coeff i)).degree <
                (toPolynomial x.1).degree) ∧
              ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0 ∧
                ∀ c : (Model k n)[X], c ∣ evθ k α x.2 ↔ c ∣ evθ k α p ∧ c ∣ evθ k α q := by
          intro D hD ⟨e1, e2, e3, e4⟩
          refine ⟨e1, e2.trans hD, e3, fun α hα => ?_⟩
          obtain ⟨e5, e6⟩ := e4 α hα
          refine ⟨e5, fun c => ?_⟩
          rw [e6, hq₁ α (evZ_eq_zero_of_dvd (e2.trans hD) hα)]
        rcases List.mem_append.mp hx with hx | hx
        · exact hcase g' hg'dvd (h1b x hx)
        · exact hcase _ hPcdvd (h2b x hx)

end Gcd

end EuclidPart

/-! The residue criterion for the logarithmic part: in an admissible tower, when the integrand
has a Liouville form, the residues that `logPart` computes are constants.

* At a root `β` of the squarefree denominator `d`, in an algebraic closure of `F`, the residue
  `a(β) / (D d)(β)` is a constant: the residue criterion of `Proofs/Normal` at the minimal
  polynomial of `β`. In an admissible tower that constant lies in `k`.
* The resultant `r(z) = res_θ(d, a − z D d)` that `logPart` computes is, in the algebraic closure,
  `lc(d)ᴺ ∏_{d(β) = 0} (a(β) − z (D d)(β))`: both sides agree at every point of `K (nc + n)`, by
  Hex's specialization of resultants, and `K (nc + n)` is infinite.
* So `r ≠ 0`, and the monic `r` is `∏_{d(β) = 0} (z − a(β) / (D d)(β))`, whose coefficients
  lie in `k`. They are constants, and the check of `logPart` passes. -/

section ResiduePart

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial toPolynomial toPolynomial_monomial
  toPolynomial_scale)

open Polynomial

section Root

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- At a root `β` of a squarefree `d` coprime to `D d`, in an algebraic closure of `F`: when
`a / d + r` has a Liouville form and `r` is integral at every irreducible factor of `d`, the
residue at `β` is a constant `c` of `F`, `a(β) = c (D d)(β)`. -/
theorem residue_at_root (hc : NoNewConstants F (stepDer D (algebraMap F[X] L t))) {d a : F[X]}
    (hd : Squarefree d) (hcop : IsCoprime d (polyDelta D t d)) {r : L}
    (hr : ∀ P : F[X], Irreducible P → P ∣ d → IntegralAt P r)
    (h : HasLiouvilleForm (stepDer D (algebraMap F[X] L t))
      (algebraMap F[X] L a / algebraMap F[X] L d + r))
    {β : AlgebraicClosure F} (hβ : aeval β d = 0) :
    ∃ c : F, D c = 0 ∧
      aeval β a = algebraMap F (AlgebraicClosure F) c * aeval β (polyDelta D t d) := by
  have hβi : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  have hP : Irreducible (minpoly F β) := minpoly.irreducible hβi
  have hPd : minpoly F β ∣ d := minpoly.dvd F β hβ
  have hn : ¬ minpoly F β ∣ polyDelta D t (minpoly F β) := by
    intro hPP
    obtain ⟨e, he⟩ := hPd
    have hdvd : minpoly F β ∣ polyDelta D t d := by
      rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hPP _)
    exact hP.not_isUnit (hcop.isUnit_of_dvd' ⟨e, he⟩ hdvd)
  obtain ⟨c, hcD, hdvd⟩ := residue_const hc hP hn hd hPd (hr _ hP hPd) h
  refine ⟨c, hcD, ?_⟩
  have h0 : aeval β (a - C c * polyDelta D t d) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  rwa [map_sub, map_mul, aeval_C, sub_eq_zero] at h0

end Root

section Identity

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]

open Hex

/-- `K (nc + n)` read in an algebraic closure of the model. -/
noncomputable def closureVal : K (nc + n) →+* AlgebraicClosure (Model k n) :=
  (algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp (K.val k)

theorem closureVal_injective : Function.Injective (closureVal (nc := nc) (n := n) k) :=
  (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective.comp (K.val_injective k)

/-- The resultant of `logPart` in an algebraic closure of the model:
`r(z) = lc(d)ᴺ ∏_{d(β) = 0} (A(β) − z B(β))`, at the formal degree `N` of `A − z B`. -/
theorem map_resultant (d A B : DensePoly (K (nc + n))) :
    (toPolynomial (DensePoly.resultant (constZ d) (subZMul A B))).map (closureVal k) =
      C (((toPolynomial d).map (closureVal k)).leadingCoeff ^ (subZMul A B).natDegree) *
        (((toPolynomial d).map (closureVal k)).roots.map fun β =>
          C (((toPolynomial A).map (closureVal k)).eval β) -
            X * C (((toPolynomial B).map (closureVal k)).eval β)).prod := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (closureVal_injective (nc := nc) (n := n) k))
  rintro _ ⟨a, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hbound : ((toPolynomial A - C a * toPolynomial B).map
      (closureVal k)).natDegree ≤ (subZMul A B).natDegree :=
    natDegree_map_le.trans
      (specialize_subZMul A B a ▸ Bridge.DensePoly.natDegree_specialize_le _ a)
  rw [eval_map, eval₂_at_apply, ← Hex.DensePoly.eval_toPolynomial,
    Hex.DensePoly.eval_resultant, specialize_constZ, specialize_subZMul, ← resultant_map_map,
    natDegree_constZ,
    ← natDegree_map (p := toPolynomial d) (closureVal k),
    resultant_eq_prod_eval _ _ _ hbound (IsAlgClosed.splits _), eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_C]

/-- The monic `res_θ(Q, A − z B)` in an algebraic closure of the model is
`∏_{Q(t) = 0} (z − A(t) / B(t))`, when `B` does not vanish at the roots of `Q`. -/
theorem map_monicRes {Q A B : DensePoly (K (nc + n))} (hQ : Q ≠ 0)
    (hb0 : ∀ t ∈ ((toPolynomial Q).map (closureVal k)).roots,
      ((toPolynomial B).map (closureVal k)).eval t ≠ 0) :
    (toPolynomial (monicRes Q A B)).map (closureVal k) =
      (((toPolynomial Q).map (closureVal k)).roots.map fun t =>
        X - C (((toPolynomial A).map (closureVal k)).eval t /
          ((toPolynomial B).map (closureVal k)).eval t)).prod := by
  have hres := map_resultant k Q A B
  have hQΩ0 : (toPolynomial Q).map (closureVal k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hQ)
  rw [monicRes, toMonic_eq, resZ]
  generalize (toPolynomial Q).map (closureVal k) = dΩ at hres hQΩ0 hb0 ⊢
  generalize (toPolynomial A).map (closureVal k) = aΩ at hres ⊢
  generalize (toPolynomial B).map (closureVal k) = bΩ at hres hb0 ⊢
  have hfactor : ∀ β ∈ dΩ.roots, C (aΩ.eval β) - X * C (bΩ.eval β) =
      C (-bΩ.eval β) * (X - C (aΩ.eval β / bΩ.eval β)) := by
    intro β hβ
    rw [mul_sub, ← C_mul, neg_mul, mul_div_cancel₀ _ (hb0 β hβ), C_neg, C_neg]
    ring
  have hC : (dΩ.roots.map fun β => C (-bΩ.eval β)).prod =
      C ((dΩ.roots.map fun β => -bΩ.eval β).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [Multiset.map_congr rfl hfactor, Multiset.prod_map_mul, ← mul_assoc, hC, ← C_mul] at hres
  generalize hMdef : (dΩ.roots.map fun β => X - C (aΩ.eval β / bΩ.eval β)).prod = M at hres ⊢
  have hκ0 : dΩ.leadingCoeff ^ (subZMul A B).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hQΩ0))
      (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
        exact hb0 β hβ (neg_eq_zero.mp h))
  generalize dΩ.leadingCoeff ^ (subZMul A B).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod = κ at hres hκ0
  have hMm : M.Monic := by
    rw [← hMdef]
    exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  generalize DensePoly.resultant (constZ Q) (subZMul A B) = r at hres ⊢
  have hlc : closureVal k r.leadingCoeff = κ := by
    rw [← leadingCoeff_toPolynomial, ← leadingCoeff_map, hres, leadingCoeff_mul,
      leadingCoeff_C, hMm.leadingCoeff, mul_one]
  rw [toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, hres, map_inv₀, hlc,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ0, C_1, one_mul]

/-- For `d` coprime to `B`, `B` vanishes at no root of `d`. -/
theorem eval_ne_zero_of_isCoprime {d B : DensePoly (K (nc + n))} (hd : d ≠ 0)
    (hcop : IsCoprime (toPolynomial d) (toPolynomial B)) :
    ∀ β ∈ ((toPolynomial d).map (closureVal k)).roots,
      ((toPolynomial B).map (closureVal k)).eval β ≠ 0 := by
  intro β hβ h0
  obtain ⟨u, v, huv⟩ := (Polynomial.isCoprime_map (closureVal (nc := nc) (n := n) k)).mpr hcop
  have := congrArg (eval β) huv
  rw [eval_add, eval_mul, eval_mul, ((mem_roots (Polynomial.map_ne_zero
    (toPolynomial_ne_zero.mpr hd))).mp hβ).eq_zero, h0, mul_zero, mul_zero, add_zero,
    eval_one] at this
  exact zero_ne_one this

end Identity

section Main

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex


/-- The residues are constants: in an admissible tower, when the integrand has a Liouville form,
`a(β) / (D d)(β)` lies in `k` at every root `β` of the denominator `d` of Hermite reduction. -/
theorem residue_mem_range
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {f : K (nc + (n + 1))} {hr : HermiteResult (nc + n)} (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    ∀ β ∈ ((toPolynomial hr.den).map (closureVal k)).roots,
      ((toPolynomial hr.num).map (closureVal k)).eval β /
          ((toPolynomial (polyD w m hr.den)).map (closureVal k)).eval β ∈
        Set.range ((algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
          (algebraMap k (Model k n))) := by
  obtain ⟨hfeq, hden0, hsep, hcopD, -⟩ := hermiteReduce_spec w m hh
  have hb0 := eval_ne_zero_of_isCoprime k hden0 hcopD
  set D := modelDer fun i => K.val k (w i) with hDdef
  set t := (toPolynomial m.deriv).map (K.val k) with htdef
  have hc := noNewConstants_of_admissible w m k hk
  set dF := (toPolynomial hr.den).map (K.val k) with hdFdef
  set aF := (toPolynomial hr.num).map (K.val k) with haFdef
  have hδ : polyDelta D t dF = (toPolynomial (polyD w m hr.den)).map (K.val k) :=
    (map_val_polyD w m k hr.den).symm
  -- the Liouville form of `a / d + r` in the model
  set rL := algebraMap (Model k n)[X] (Model k (n + 1))
      ((toPolynomial hr.poly).map (K.val k)) +
    algebraMap (Model k n)[X] (Model k (n + 1))
        ((toPolynomial hr.special).map (K.val k)) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (X ^ hr.k) with hrLdef
  have hmono : (toPolynomial (DensePoly.monomial hr.k (1 : K (nc + n)))).map (K.val k) =
      X ^ hr.k := by
    rw [toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul,
      Polynomial.map_pow, Polynomial.map_X]
  have hform : HasLiouvilleForm (stepDer D (algebraMap (Model k n)[X] (Model k (n + 1)) t))
      (algebraMap (Model k n)[X] (Model k (n + 1)) aF /
        algebraMap (Model k n)[X] (Model k (n + 1)) dF + rL) := by
    have h1 := hf.sub (HasLiouvilleForm.der (K.val k (n := n + 1) hr.g))
    rw [modelDer_tower] at h1
    convert h1 using 1
    rw [hfeq]
    simp only [map_add, K.join, map_div₀, K.val_der, modelDer_tower, K.val_evalGen, hmono,
      hrLdef]
    ring
  -- `d` is squarefree and coprime to `D d` in the model
  have hdsq : Squarefree dF :=
    ((show (toPolynomial hr.den).Separable from hsep).map).squarefree
  have hcop : IsCoprime dF (polyDelta D t dF) := by
    rw [hδ, hdFdef, Polynomial.isCoprime_map]
    exact hcopD
  -- the reduced part is integral at every irreducible factor of `d`
  have hrint : ∀ P : (Model k n)[X], Irreducible P → P ∣ dF → IntegralAt P rL := by
    intro P hP hPd
    have hPX : ¬ P ∣ X ^ hr.k := by
      intro hPX
      cases m with
      | prim w₀ =>
        rw [hermiteReduce_k_prim w hh, pow_zero] at hPX
        exact hP.not_isUnit (isUnit_of_dvd_one hPX)
      | hexp w₀ =>
        have hXP : X ∣ P := hP.dvd_symm irreducible_X (hP.prime.dvd_of_dvd_pow hPX)
        have hXd : X ∣ dF := hXP.trans hPd
        have ht : t = C (K.val k w₀) * X := by
          rw [htdef, Monomial.deriv, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
        have hXδ : X ∣ polyDelta D t dF := by
          obtain ⟨e, he⟩ := hXd
          rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, polyDelta_X, ht]
          exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        exact not_isUnit_X (hcop.isUnit_of_dvd' hXd hXδ)
    have h1 : IntegralAt P (algebraMap (Model k n)[X] (Model k (n + 1))
        ((toPolynomial hr.special).map (K.val k)) /
          algebraMap (Model k n)[X] (Model k (n + 1)) (X ^ hr.k)) := ⟨_, _, hPX, rfl⟩
    exact (integralAt_algebraMap hP.prime _).add hP.prime h1
  -- the residue at each root
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hmapι : ∀ p : DensePoly (K (nc + n)), (toPolynomial p).map (closureVal k) =
      ((toPolynomial p).map (K.val k)).map
        (algebraMap (Model k n) (AlgebraicClosure (Model k n))) := fun p => by
    rw [Polynomial.map_map]
    rfl
  intro β hβ
  have hdΩ0 : (toPolynomial hr.den).map (closureVal k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hden0)
  have hroot : aeval β dF = 0 := by
    have h1 := (mem_roots hdΩ0).mp hβ
    rwa [IsRoot.def, hmapι, eval_map_algebraMap] at h1
  obtain ⟨c, hcD, hres⟩ := residue_at_root hc hdsq hcop hrint hform hroot
  obtain ⟨c₀, rfl⟩ := constantsAre_of_admissible w m k hk c hcD
  refine ⟨c₀, ?_⟩
  rw [hδ, haFdef, ← eval_map_algebraMap, ← eval_map_algebraMap, ← hmapι, ← hmapι] at hres
  rw [hres, mul_div_cancel_right₀ _ (hb0 β hβ)]
  rfl

/-- The residue criterion: in an admissible tower, when the integrand has a Liouville form, the
monic resultant of the logarithmic part has constant coefficients. -/
theorem der_coeff_monicRes
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {f : K (nc + (n + 1))} {hr : HermiteResult (nc + n)} (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f))
    (j : ℕ) : K.der w ((monicRes hr.den hr.num (polyD w m hr.den)).coeff j) = 0 := by
  obtain ⟨-, hden0, -, hcopD, -⟩ := hermiteReduce_spec w m hh
  have hmon := map_monicRes k (A := hr.num) hden0 (eval_ne_zero_of_isCoprime k hden0 hcopD)
  have hρ := residue_mem_range k w m hk hh hf
  generalize ((toPolynomial hr.den).map (closureVal k)).roots = rs at hmon hρ
  have hMl : (rs.map fun β => X - C (((toPolynomial hr.num).map (closureVal k)).eval β /
      ((toPolynomial (polyD w m hr.den)).map (closureVal k)).eval β)).prod ∈
      Polynomial.lifts ((algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
        (algebraMap k (Model k n))) := by
    refine Subsemiring.multiset_prod_mem _ _ fun x hx => ?_
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨c₀, hc₀⟩ := hρ β hβ
    rw [← hc₀]
    exact (mem_lifts _).mpr ⟨X - C c₀, by rw [Polynomial.map_sub, map_X, map_C]⟩
  rw [← hmon] at hMl
  obtain ⟨c₀, hc₀⟩ := (lifts_iff_coeff_lifts _).mp hMl j
  rw [Polynomial.coeff_map, coeff_toPolynomial, closureVal, RingHom.comp_apply,
    RingHom.comp_apply] at hc₀
  have hval := (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective hc₀
  apply K.val_injective k
  rw [K.val_der, ← hval, modelDer_const, map_zero]

end Main

end ResiduePart

/-! The logarithmic part is complete: in an admissible tower `logPart` never fails.

* A simple `a / d` whose residues are constants of `F` is a polynomial plus
  `Σ_α α D G_α / G_α`, for distinct `α` and `G_α` dividing `d` and `a − α D d`, when every root
  of `d` is a root of some `G_α`: at a root `β` of `d`, only the `G_α` with `α` the residue at
  `β` vanishes, and the numerator vanishes there.
* In an admissible tower, when the monic resultant `r` passes the check of `logPart`, it splits
  over `k`. Its squarefree part `Q` has the residues as its simple roots, so `gcdMod` gives pairs
  `(P, G)` whose roots `α` are the residues, each once, with `G(α)` the gcd of `d` and
  `a − α D d`.
* The check that `h` minus the derivative of the terms is a polynomial passes. -/

section SimplePart

open HexPolyTheory (coeff_toPolynomial leadingCoeff_toPolynomial toPolynomial toPolynomial_one
  toPolynomial_scale toPolynomial_zero)

open Polynomial

section Residues

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {t : F[X]}

/-- A simple element whose residues are constants of `F`: when each `G` of a pair `(α, G)` divides
`d` and `a − α D d`, the `α` are distinct, and every root of `d` is a root of some `G`, then
`a / d − Σ α D G / G` is a polynomial. -/
theorem exists_poly_of_residues {d a : F[X]} (hd : Squarefree d)
    (hcop : IsCoprime d (polyDelta D t d)) (s : Finset (F × F[X]))
    (hinj : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y)
    (hdvd : ∀ x ∈ s, x.2 ∣ d ∧ x.2 ∣ a - C x.1 * polyDelta D t d)
    (hcover : ∀ β : AlgebraicClosure F, aeval β d = 0 → ∃ x ∈ s, aeval β x.2 = 0) :
    ∃ q : F[X], algebraMap F[X] L a / algebraMap F[X] L d -
      ∑ x ∈ s, algebraMap F[X] L (C x.1) *
        (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L x.2) / algebraMap F[X] L x.2) =
      algebraMap F[X] L q := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hx0 : ∀ x ∈ s, x.2 ≠ 0 := fun x hx h0 => hd0 (zero_dvd_iff.mp (h0 ▸ (hdvd x hx).1))
  set N := a - ∑ x ∈ s, C x.1 * polyDelta D t x.2 * (d / x.2) with hN
  -- `N` vanishes at every root of `d`
  have hroot : ∀ β : AlgebraicClosure F, aeval β d = 0 → aeval β N = 0 := by
    intro β hβ
    have hδ : aeval β (polyDelta D t d) ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (aeval β) huv
      rw [map_add, map_mul, map_mul, hβ, h0, mul_zero, mul_zero, add_zero, map_one] at this
      exact zero_ne_one this
    have hres : ∀ x ∈ s, aeval β x.2 = 0 →
        aeval β a = algebraMap F (AlgebraicClosure F) x.1 * aeval β (polyDelta D t d) := by
      intro x hx h0
      obtain ⟨e, he⟩ := (hdvd x hx).2
      have := congrArg (aeval β) he
      rw [map_sub, map_mul, map_mul, aeval_C, h0, zero_mul] at this
      exact sub_eq_zero.mp this
    obtain ⟨x₀, hx₀, hβx₀⟩ := hcover β hβ
    have hcof : ∀ x ∈ s, aeval β x.2 * aeval β (d / x.2) = aeval β d := fun x hx => by
      rw [← map_mul, EuclideanDomain.mul_div_cancel' (hx0 x hx) (hdvd x hx).1]
    rw [hN, map_sub, map_sum, Finset.sum_eq_single x₀]
    · obtain ⟨e, he⟩ := (hdvd x₀ hx₀).1
      have hde : d / x₀.2 = e := by rw [he, mul_div_cancel_left₀ _ (hx0 x₀ hx₀)]
      have hδd : aeval β (polyDelta D t d) = aeval β (polyDelta D t x₀.2) * aeval β e := by
        conv_lhs => rw [he]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hβx₀,
          zero_mul, zero_add, mul_comm]
      rw [hde, map_mul, map_mul, aeval_C, mul_assoc, ← hδd, ← hres x₀ hx₀ hβx₀, sub_self]
    · intro x hx hne
      have hβx : aeval β x.2 ≠ 0 := by
        intro h0
        refine hne (hinj x hx x₀ hx₀ ?_)
        have h1 := (hres x hx h0).symm.trans (hres x₀ hx₀ hβx₀)
        exact (algebraMap F (AlgebraicClosure F)).injective (mul_right_cancel₀ hδ h1)
      have h2 : aeval β (d / x.2) = 0 := by
        have := hcof x hx
        rw [hβ] at this
        exact (mul_eq_zero.mp this).resolve_left hβx
      rw [map_mul, h2, mul_zero]
    · exact fun h => absurd hx₀ h
  -- so `d` divides `N`
  have hdN : d ∣ N := by
    by_cases hN0 : N = 0
    · rw [hN0]
      exact dvd_zero d
    refine (dvd_iff_mult_le hd0 hN0).mpr fun β => ?_
    have h1 := (squarefree_iff_mult hd0).mp hd β
    rcases Nat.lt_or_ge (mult β d) 1 with h | h
    · omega
    have hβ : aeval β d = 0 := by
      have h3 : 0 < rootMultiplicity β (d.map (algebraMap F (AlgebraicClosure F))) := by
        unfold mult at h
        omega
      have := (rootMultiplicity_pos (Polynomial.map_ne_zero hd0)).mp h3
      rwa [IsRoot.def, eval_map_algebraMap] at this
    have h2 : 0 < mult β N := by
      unfold mult
      rw [rootMultiplicity_pos (Polynomial.map_ne_zero hN0), IsRoot.def, eval_map_algebraMap]
      exact hroot β hβ
    omega
  obtain ⟨q, hq⟩ := hdN
  refine ⟨q, ?_⟩
  have hterm : ∀ x ∈ s, algebraMap F[X] L (C x.1) *
      (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L x.2) / algebraMap F[X] L x.2) =
      algebraMap F[X] L (C x.1 * polyDelta D t x.2 * (d / x.2)) / algebraMap F[X] L d := by
    intro x hx
    rw [stepDer_algebraMap_delta]
    obtain ⟨e, he⟩ := (hdvd x hx).1
    have hde : d / x.2 = e := by rw [he, mul_div_cancel_left₀ _ (hx0 x hx)]
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [mul_zero] at he
      exact hd0 he
    rw [hde, he, map_mul, map_mul, map_mul]
    have h1 : algebraMap F[X] L x.2 ≠ 0 := algebraMap_ne_zero (hx0 x hx)
    have h2 : algebraMap F[X] L e ≠ 0 := algebraMap_ne_zero he0
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← map_sum, ← sub_div, ← map_sub, ← hN, hq,
    map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero hd0)]

end Residues

section Steps

variable {nc n : ℕ}

open Hex

/-- `toMonic P` is a nonzero constant times `P`, with the same size and leading coefficient
`1`. -/
theorem toMonic_spec {P : DensePoly (K (nc + n))} (hP : P ≠ 0) :
    toPolynomial (toMonic P) = C P.leadingCoeff⁻¹ * toPolynomial P ∧
      (toMonic P).size = P.size ∧ (toMonic P).leadingCoeff = 1 := by
  rw [toMonic_eq]
  have hT : toPolynomial (DensePoly.scale P.leadingCoeff⁻¹ P) =
      C P.leadingCoeff⁻¹ * toPolynomial P := toPolynomial_scale _ _
  have hP0 : toPolynomial P ≠ 0 := toPolynomial_ne_zero.mpr hP
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_toPolynomial]
    exact leadingCoeff_ne_zero.mpr hP0
  have hS0 : toPolynomial (DensePoly.scale P.leadingCoeff⁻¹ P) ≠ 0 := by
    rw [hT]
    exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hlc)) hP0
  refine ⟨hT, ?_, ?_⟩
  · rw [size_eq_natDegree_add_one hS0, size_eq_natDegree_add_one hP0, hT,
      natDegree_C_mul (inv_ne_zero hlc)]
  · rw [← leadingCoeff_toPolynomial, hT, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_toPolynomial, inv_mul_cancel₀ hlc]

/-- A degree below that of `P` is below its size minus one. -/
theorem degree_lt_size_sub_one {P : DensePoly (K (nc + n))} (hP : P ≠ 0) {c : (K (nc + n))[X]}
    (h : c.degree < (toPolynomial P).degree) : c.degree < (P.size - 1 : ℕ) := by
  have hP0 : toPolynomial P ≠ 0 := toPolynomial_ne_zero.mpr hP
  rwa [size_eq_natDegree_add_one hP0, Nat.add_sub_cancel, ← degree_eq_natDegree hP0]

theorem coeff_toZPoly (S : DensePoly (DensePoly (K (nc + n)))) (m l : ℕ) :
    (toZPoly S m).coeff l = if l < m then coeffZ S l else 0 := by
  unfold toZPoly
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hl : l < m
  · rw [Array.getElem?_eq_getElem (by simpa using hl), ite_eq_left hl]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hl), ite_eq_right hl]
    rfl

/-- The value of a polynomial of degree below `m` as a sum over `range m`. -/
theorem eval_eq_sum_range_of_degree_lt {A : Type} [Field A] {p : A[X]} {m : ℕ}
    (h : p.degree < m) (x : A) : p.eval x = ∑ l ∈ Finset.range m, p.coeff l * x ^ l := by
  by_cases hp : p = 0
  · simp [hp]
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp).mpr h) x

variable (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

/-- A log argument read at a residue: when every coefficient of `G` has degree below `m` in `z`,
`toZPoly G m` at `z = α` is `evθ α G`, a polynomial in `θ` over the model. -/
theorem eval_toZPoly {G : DensePoly (DensePoly (K (nc + n)))} {m : ℕ}
    (hG : ∀ i, (toPolynomial (G.coeff i)).degree < m) (α : Model k n) :
    (polyVal k (n := n + 1) (toZPoly G m)).eval (liftModel α) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (evθ k α G) := by
  set B : ℕ → (Model k n)[X] := fun l =>
    (toPolynomial (DensePoly.ofCoeffs (G.toArray.map fun c => c.coeff l))).map
      (K.val k) with hB
  have hBc : ∀ l i, (B l).coeff i = K.val k ((G.coeff i).coeff l) := by
    intro l i
    rw [hB, coeff_map, coeff_toPolynomial,
      coeff_ofCoeffs_map (fun c : DensePoly (K (nc + n)) => c.coeff l)
          (DensePoly.coeff_zero l) G i]
  have hz : polyVal k (n := n + 1) (toZPoly G m) = (∑ l ∈ Finset.range m, monomial l (B l)).map
      (algebraMap (Model k n)[X] (Model k (n + 1))) := by
    ext l
    rw [polyVal, coeff_map, coeff_toPolynomial, coeff_toZPoly, coeff_map, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hl
    · rw [coeffZ, K.val_evalGen]
    · rw [map_zero, map_zero]
  rw [hz, eval_map, show liftModel α = algebraMap (Model k n)[X] (Model k (n + 1)) (C α) by
    rw [algebraMap_step, stepEmbed_C], eval₂_at_apply]
  congr 1
  ext i
  rw [eval_finsetSum, finsetSum_coeff, coeff_evθ, evZ,
    eval_eq_sum_range_of_degree_lt (by rw [degree_map]; exact hG i) α]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_monomial, ← C_pow, coeff_mul_C, hBc, coeff_map, coeff_toPolynomial]

/-- When `val f` is a polynomial in `θ` over the model, the denominator of `split f` is `1`. -/
theorem split_snd_eq_one {x : K (nc + (n + 1))} {q : (Model k n)[X]}
    (h : K.val k x = algebraMap (Model k n)[X] (Model k (n + 1)) q) : (K.split x).2 = 1 := by
  have hval := congrArg (K.val k (n := n + 1)) (K.join_split x)
  rw [K.join, map_div₀, K.val_evalGen, K.val_evalGen, h] at hval
  have hmon := (K.split_snd_monic x).map (K.val k)
  have hE0 : algebraMap (Model k n)[X] (Model k (n + 1))
      ((toPolynomial (K.split x).2).map (K.val k)) ≠ 0 :=
    algebraMap_ne_zero hmon.ne_zero
  have heq : (toPolynomial (K.split x).1).map (K.val k) =
      q * (toPolynomial (K.split x).2).map (K.val k) := by
    apply IsFractionRing.injective (Model k n)[X] (Model k (n + 1))
    rw [map_mul, ← hval, div_mul_cancel₀ _ hE0]
  have hunit : IsUnit ((toPolynomial (K.split x).2).map (K.val k)) :=
    ((Polynomial.isCoprime_map (K.val k)).mpr (K.split_isCoprime x)).isUnit_of_dvd'
      ⟨q, by rw [heq, mul_comm]⟩ dvd_rfl
  have hdeg : (toPolynomial (K.split x).2).natDegree = 0 := by
    have := natDegree_eq_zero_of_isUnit hunit
    rwa [natDegree_map] at this
  apply Bridge.toPolynomial_injective
  rw [(K.split_snd_monic x).natDegree_eq_zero.mp hdeg, toPolynomial_one]

variable [IsAlgClosed k]

/-- A polynomial `S` over `F(θ)` that vanishes at no root of a monic `P` over `F` with constant
coefficients is coprime to `P`. -/
theorem isCoprime_liftZ (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {P : DensePoly (K (nc + n))} {S : DensePoly (K (nc + (n + 1)))} (hm : P.leadingCoeff = 1)
    (hc : ∀ j, K.der w (P.coeff j) = 0)
    (hS : ∀ α ∈ zRoots k P, (polyVal k S).eval (liftModel α) ≠ 0) :
    IsCoprime (toPolynomial S) (toPolynomial (liftZ P)) := by
  obtain ⟨hsplit, hmon, -⟩ := roots_of_const k w hk hm hc
  refine (Polynomial.isCoprime_map (K.val k)).mp ?_
  change IsCoprime (polyVal k S) (polyVal k (liftZ P))
  rw [polyVal_liftZ, (hsplit.map liftModel).eq_prod_roots_of_monic (hmon.map _),
    hsplit.roots_map_of_injective liftModel.injective]
  have key : ∀ s : Multiset (Model k n), (∀ α ∈ s, (polyVal k S).eval (liftModel α) ≠ 0) →
      IsCoprime (polyVal k S) ((s.map liftModel).map fun a => X - C a).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [isCoprime_one_right]
    | cons α s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (ih fun β hβ => h β (Multiset.mem_cons_of_mem hβ))
      refine ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
      rw [dvd_iff_isRoot]
      exact h α (Multiset.mem_cons_self α s)
  exact key _ hS

end Steps

section Sound

variable {nc n : ℕ} [AlphaFits pα nc] (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex

theorem logPartWith_spec {a d r : DensePoly (K (nc + n))} {lp : LogPart (nc + n)}
    (h : logPartWith w m a d r = some lp) :
    K.join a d = K.evalGen lp.poly + lp.deriv ∧
      logsDeriv (K.der (m.tower w)) lp.terms = some lp.deriv := by
  unfold logPartWith at h
  split at h
  · exact absurd h (by simp)
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i L hL
  split_ifs at h with hs
  obtain rfl := Option.some.inj h
  refine ⟨?_, hL⟩
  have hj := K.join_split (K.join a d - L)
  rw [K.join, beq_iff_eq.mp hs, K.evalGen_one, div_one] at hj
  rw [hj]
  ring

/-- The logarithmic part is sound: `h = p + L` for a polynomial `p` in `θ`, with `L` the
derivative of the log terms. -/
theorem logPart_spec {nc' : ℕ} {a d : DensePoly (K (nc + n))} {lp : LogPart (nc + n)}
    (h : logPart (nc := nc') w m a d = some lp) :
    K.join a d = K.evalGen lp.poly + lp.deriv ∧
      logsDeriv (K.der (m.tower w)) lp.terms = some lp.deriv := by
  unfold logPart at h
  split at h
  · rename_i ha
    obtain rfl := Option.some.inj h
    exact ⟨by rw [beq_iff_eq.mp ha]; simp [K.join, K.evalGen_zero], rfl⟩
  · split at h
    · rename_i p hp
      obtain rfl := Option.some.inj h
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hp
      exact logPartWith_spec w m hr
    · exact logPartWith_spec w m h

end Sound

section Complete

variable
  {nc : ℕ} {n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [AlphaFits pα nc]
  (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

open Hex

theorem evθ_constZ (α : Model k n) (d : DensePoly (K (nc + n))) :
    evθ k α (constZ d) = (toPolynomial d).map (K.val k) := by
  ext i
  rw [coeff_evθ, coeff_constZ, evZ_C, coeff_map, coeff_toPolynomial]

theorem evθ_subZMul (α : Model k n) (A B : DensePoly (K (nc + n))) :
    evθ k α (subZMul A B) =
      (toPolynomial A).map (K.val k) - C α * (toPolynomial B).map (K.val k) := by
  ext i
  rw [coeff_evθ, coeff_subZMul, evZ_sub, evZ_C, evZ_monomial_one, coeff_sub, coeff_C_mul,
    coeff_map, coeff_map, coeff_toPolynomial, coeff_toPolynomial, mul_comm]

theorem zRoots_toMonic {P : DensePoly (K (nc + n))} (hP : P ≠ 0) :
    zRoots k (toMonic P) = zRoots k P := by
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_toPolynomial]
    exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr hP)
  rw [zRoots, zRoots, (toMonic_spec hP).1, Polynomial.map_mul, Polynomial.map_C,
    roots_C_mul _ ((_root_.map_ne_zero _).mpr (inv_ne_zero hlc))]

variable [IsAlgClosed k]

/-- A monic divisor of a monic polynomial with constant coefficients has constant coefficients:
both split over `k`. -/
theorem der_coeff_of_dvd (hk : ConstantsAre k (modelDer fun i => K.val k (w i)))
    {f P : DensePoly (K (nc + n))} (hf : f.leadingCoeff = 1) (hc : ∀ j, K.der w (f.coeff j) = 0)
    (hP : P.leadingCoeff = 1) (hdvd : toPolynomial P ∣ toPolynomial f) (j : ℕ) :
    K.der w (P.coeff j) = 0 := by
  obtain ⟨hsplit, hmon, hroots⟩ := roots_of_const k w hk hf hc
  have hPm : ((toPolynomial P).map (K.val k)).Monic :=
    Monic.map _ (by rw [Monic, leadingCoeff_toPolynomial, hP])
  have hdvdF := Polynomial.map_dvd (K.val k) hdvd
  have hlift := (hsplit.of_dvd hmon.ne_zero hdvdF).mem_lift_of_roots_mem_range hPm
    (algebraMap k (Model k n)) fun α hα => by
      obtain ⟨c, hc⟩ := hroots α (Multiset.subset_of_le (roots.le_of_dvd hmon.ne_zero hdvdF) hα)
      exact RingHom.mem_range.mpr ⟨c, hc⟩
  obtain ⟨c, hc'⟩ := (lifts_iff_coeff_lifts _).mp hlift j
  apply K.val_injective k
  rw [K.val_der, map_zero, ← coeff_toPolynomial, ← coeff_map, ← hc', modelDer_const]

/-- In an admissible tower, for `d` squarefree and coprime to `D d`, a monic resultant with
constant coefficients gives the logarithmic part. -/
theorem logPartWith_isSome (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {a d : DensePoly (K (nc + n))} (hd : d ≠ 0)
    (hsep : IsCoprime (toPolynomial d) (toPolynomial d).derivative)
    (hcopD : IsCoprime (toPolynomial d) (toPolynomial (polyD w m d)))
    (hall : ∀ j, K.der w ((monicRes d a (polyD w m d)).coeff j) = 0) :
    ∃ lp, logPartWith w m a d (monicRes d a (polyD w m d)) = some lp := by
  have hk0 : ConstantsAre k (modelDer fun i => K.val k (w i)) :=
    constantsAre_of_admissible w m k hk
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hb0 := eval_ne_zero_of_isCoprime k hd hcopD
  have hmon := map_monicRes k (A := a) hd hb0
  have hrlc : (monicRes d a (polyD w m d)).leadingCoeff = 1 := by
    apply closureVal_injective k
    rw [← leadingCoeff_toPolynomial, ← leadingCoeff_map, hmon, map_one]
    exact (monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _).leadingCoeff
  generalize monicRes d a (polyD w m d) = rm at hall hmon hrlc ⊢
  unfold logPartWith
  have hchk : (!(rm.toArray.all fun c => K.der w c == 0)) = false := by
    rw [all_of_coeff fun j => by rw [hall j]; exact beq_self_eq_true 0]
    rfl
  simp only [hchk, Bool.false_eq_true, ↓reduceIte, sqfPart]
  have hrm0 : toPolynomial rm ≠ 0 := by
    intro h0
    have := congrArg Polynomial.leadingCoeff h0
    rw [leadingCoeff_toPolynomial, hrlc, leadingCoeff_zero] at this
    exact one_ne_zero this
  obtain ⟨hsplit, -, -⟩ := roots_of_const k w hk0 hrlc hall
  -- the squarefree part `Q` of `rm`
  obtain ⟨-, hQrm, hQ0, hQm⟩ := sqfPart_spec hrm0
  have hQpow : toPolynomial rm ∣ toPolynomial
      (rm / gcdMonic rm rm.derivative) ^ (toPolynomial rm).natDegree := by
    refine (dvd_iff_mult_le hrm0 (pow_ne_zero _ hQ0)).mpr fun t => ?_
    rw [mult_pow hQ0, hQm t]
    have := mult_le_natDegree (p := toPolynomial rm) t
    split_ifs with h1 <;> omega
  have hQsep : (toPolynomial (rm / gcdMonic rm rm.derivative)).Separable := by
    refine PerfectField.separable_iff_squarefree.mpr ((squarefree_iff_mult hQ0).mpr fun t => ?_)
    rw [hQm t]
    split_ifs <;> omega
  have hQrmdvd : toPolynomial (rm / gcdMonic rm rm.derivative) ∣
      toPolynomial rm := Dvd.intro_left _ hQrm.symm
  generalize rm / gcdMonic rm rm.derivative = Q at hQ0 hQpow hQsep hQrmdvd ⊢
  -- Euclid's algorithm over `F[z]/(Q)`
  have hdF0 : (toPolynomial d).map (K.val k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd)
  obtain ⟨hassoc, hout⟩ := gcdMod_spec (k := k) (Q.size + (subZMul a (polyD w m d)).size + 1) Q
    (constZ d) (subZMul a (polyD w m d)) hQ0 (by omega) fun α _ => by
      rw [evθ_constZ]
      exact hdF0
  generalize gcdMod (Q.size + (subZMul a (polyD w m d)).size + 1) Q (constZ d)
    (subZMul a (polyD w m d)) = ps at hassoc hout ⊢
  have hps0 : ∀ x ∈ ps, x.1 ≠ 0 := fun x hx h0 => by
    have := (hout x hx).1
    rw [h0] at this
    simp at this
  -- every log term has a derivative
  have hPc : ∀ x ∈ ps, (toMonic x.1).leadingCoeff = 1 ∧
      ∀ j, K.der w ((toMonic x.1).coeff j) = 0 := fun x hx => by
    obtain ⟨hT, -, hlc⟩ := toMonic_spec (hps0 x hx)
    have hlc0 : x.1.leadingCoeff ≠ 0 := by
      rw [← leadingCoeff_toPolynomial]
      exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr (hps0 x hx))
    refine ⟨hlc, der_coeff_of_dvd k w hk0 hrlc hall hlc ?_⟩
    rw [hT]
    exact (isUnit_C.mpr (inv_ne_zero hlc0).isUnit).mul_left_dvd.mpr
      ((hout x hx).2.1.trans hQrmdvd)
  obtain ⟨L, hL⟩ := logsDeriv_isSome (K.der (m.tower w))
    (ts := ps.map fun x => (liftZ (toMonic x.1), toZPoly x.2 (x.1.size - 1))) fun t ht => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hlc, hc⟩ := hPc x hx
      refine logDerivAt_isSome _ ?_ ?_ (fun j => ?_) (isCoprime_liftZ k w hk0 hlc hc fun α hα => ?_)
      · rw [size_liftZ, (toMonic_spec (hps0 x hx)).2.1]
        exact (hout x hx).1
      · rw [leadingCoeff_liftZ, hlc, ← K.liftHom_apply, map_one]
      · rw [coeff_liftZ, K.der_tower_lift, hc, ← K.liftHom_apply, map_zero]
      · rw [zRoots_toMonic k (hps0 x hx)] at hα
        rw [eval_toZPoly k (fun i =>
          degree_lt_size_sub_one (hps0 x hx) ((hout x hx).2.2.1 i)) α]
        exact (map_ne_zero_iff _ (IsFractionRing.injective (Model k n)[X] (Model k (n + 1)))).mpr
          ((hout x hx).2.2.2 α (isRoot_of_mem_roots hα)).1
  have hLval := (logsDeriv_spec k (m.tower w) hk _ _ hL).1
  rw [List.map_map] at hLval
  rw [hL]
  dsimp only
  -- the residue sum in the model
  set D := modelDer fun i => K.val k (w i) with hDdef
  set t := (toPolynomial m.deriv).map (K.val k) with htdef
  set dF := (toPolynomial d).map (K.val k) with hdFdef
  set aF := (toPolynomial a).map (K.val k) with haFdef
  have hδ : polyDelta D t dF = (toPolynomial (polyD w m d)).map (K.val k) :=
    (map_val_polyD w m k d).symm
  set Mp : Multiset (Model k n × (Model k n)[X]) :=
    (ps : Multiset (DensePoly (K (nc + n)) × DensePoly (DensePoly (K (nc + n))))).bind fun x =>
      (zRoots k x.1).map fun α => (α, evθ k α x.2) with hMp
  have hmemMp : ∀ y ∈ Mp, ∃ x ∈ ps, y.1 ∈ zRoots k x.1 ∧ y.2 = evθ k y.1 x.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Multiset.mem_bind.mp hy
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨x, Multiset.mem_coe.mp hx, hα, rfl⟩
  have hfst : Mp.map Prod.fst =
      ((ps.map fun x => toPolynomial x.1).prod.map (K.val k)).roots := by
    rw [hMp, Multiset.map_bind, Polynomial.map_list_prod, List.map_map, roots_list_prod,
      ← Multiset.map_coe, Multiset.bind_map]
    · simp only [Multiset.map_map, Function.comp_def, Multiset.map_id']
      rfl
    · intro h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr (hps0 x hx)) hx0
  have hnd : (Mp.map Prod.fst).Nodup := by
    rw [hfst]
    exact nodup_roots (hQsep.of_dvd hassoc.symm.dvd).map
  have hdivs : ∀ x ∈ ps, ∀ α ∈ zRoots k x.1, evθ k α x.2 ∣ dF ∧
      evθ k α x.2 ∣ aF - C α * polyDelta D t dF := by
    intro x hx α hα
    have h := ((hout x hx).2.2.2 α (isRoot_of_mem_roots hα)).2 (evθ k α x.2)
    rw [evθ_constZ, evθ_subZMul, ← hδ] at h
    exact h.mp dvd_rfl
  have hmapι : ∀ p : DensePoly (K (nc + n)), (toPolynomial p).map (closureVal k) =
      ((toPolynomial p).map (K.val k)).map
        (algebraMap (Model k n) (AlgebraicClosure (Model k n))) := fun p => by
    rw [Polynomial.map_map]
    rfl
  -- every root of `d` is a root of the gcd at its residue
  have hcover : ∀ β : AlgebraicClosure (Model k n), aeval β dF = 0 →
      ∃ y ∈ Mp, aeval β y.2 = 0 := by
    intro β hβ
    have hβr : β ∈ ((toPolynomial d).map (closureVal k)).roots := by
      rw [mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd)), IsRoot.def, hmapι,
        eval_map_algebraMap]
      exact hβ
    have hρ : ((toPolynomial a).map (closureVal k)).eval β /
        ((toPolynomial (polyD w m d)).map (closureVal k)).eval β ∈
        ((toPolynomial rm).map (closureVal k)).roots := by
      have h := roots_multiset_prod_X_sub_C
        (((toPolynomial d).map (closureVal k)).roots.map fun β =>
          ((toPolynomial a).map (closureVal k)).eval β /
            ((toPolynomial (polyD w m d)).map (closureVal k)).eval β)
      rw [Multiset.map_map, Function.comp_def] at h
      rw [hmon, h]
      exact Multiset.mem_map_of_mem _ hβr
    rw [hmapι, hsplit.roots_map_of_injective
      (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective] at hρ
    obtain ⟨c, hc, hcρ⟩ := Multiset.mem_map.mp hρ
    have hcQ : evZ k c Q = 0 := by
      have h1 : ((toPolynomial rm).map (K.val k)).eval c = 0 := isRoot_of_mem_roots hc
      obtain ⟨e, he⟩ := hQpow
      have h2 := congrArg (fun p => (p.map (K.val k)).eval c) he
      simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, h1, zero_mul] at h2
      exact (pow_eq_zero_iff'.mp h2).1
    obtain ⟨x, hx, hcx⟩ : ∃ x ∈ ps, evZ k c x.1 = 0 := by
      obtain ⟨e, he⟩ := hassoc.dvd
      have h2 := congrArg (fun p => (p.map (K.val k)).eval c) he
      simp only [Polynomial.map_mul, eval_mul] at h2
      rw [show ((toPolynomial Q).map (K.val k)).eval c = 0 from hcQ, zero_mul,
        Polynomial.map_list_prod, eval_list_prod, List.prod_eq_zero_iff, List.map_map,
        List.map_map, List.mem_map] at h2
      obtain ⟨x, hx, hx0⟩ := h2
      exact ⟨x, hx, hx0⟩
    have hcroot : c ∈ zRoots k x.1 := by
      rw [zRoots, mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr (hps0 x hx)))]
      exact hcx
    refine ⟨(c, evθ k c x.2), Multiset.mem_bind.mpr
      ⟨x, Multiset.mem_coe.mpr hx, Multiset.mem_map_of_mem _ hcroot⟩, ?_⟩
    have hβi : IsIntegral (Model k n) β := Algebra.IsIntegral.isIntegral β
    have hmind : minpoly (Model k n) β ∣ evθ k c x.2 := by
      refine (((hout x hx).2.2.2 c hcx).2 _).mpr ⟨?_, ?_⟩
      · rw [evθ_constZ]
        exact minpoly.dvd _ _ hβ
      · rw [evθ_subZMul]
        refine minpoly.dvd _ _ ?_
        rw [map_sub, map_mul, aeval_C, ← eval_map_algebraMap, ← eval_map_algebraMap, ← hmapι,
          ← hmapι, hcρ, div_mul_cancel₀ _ (hb0 β hβr), sub_self]
    obtain ⟨e, he⟩ := hmind
    change aeval β (evθ k c x.2) = 0
    rw [he, map_mul, minpoly.aeval, zero_mul]
  -- the simple part minus the residue sum is a polynomial
  have hsq : Squarefree dF :=
    ((show (toPolynomial d).Separable from hsep).map).squarefree
  have hcop : IsCoprime dF (polyDelta D t dF) := by
    rw [hδ, hdFdef, Polynomial.isCoprime_map]
    exact hcopD
  obtain ⟨q, hq⟩ := exists_poly_of_residues (L := Model k (n + 1)) hsq hcop ⟨Mp, hnd.of_map _⟩
    (fun x hx y hy hxy => Multiset.inj_on_of_nodup_map hnd x hx y hy hxy)
    (fun y hy => by
      obtain ⟨x, hx, hα, hy2⟩ := hmemMp y hy
      rw [hy2]
      exact hdivs x hx y.1 hα)
    hcover
  have hvalL : K.val k (n := n + 1) L = ∑ y ∈ (⟨Mp, hnd.of_map _⟩ : Finset _),
      algebraMap (Model k n)[X] (Model k (n + 1)) (C y.1) *
        (stepDer D (algebraMap (Model k n)[X] (Model k (n + 1)) t)
          (algebraMap (Model k n)[X] (Model k (n + 1)) y.2) /
            algebraMap (Model k n)[X] (Model k (n + 1)) y.2) := by
    rw [hLval, Finset.sum_mk, hMp, Multiset.map_bind, Multiset.sum_bind, Multiset.map_coe,
      Multiset.sum_coe]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hsplit, -, -⟩ := roots_of_const k w hk0 (hPc x hx).1 (hPc x hx).2
    simp only [Function.comp_apply, logSumAt]
    rw [polyVal_liftZ, hsplit.roots_map_of_injective liftModel.injective, Multiset.map_map,
      Multiset.map_map]
    change ((zRoots k (toMonic x.1)).map _).sum = _
    rw [zRoots_toMonic k (hps0 x hx)]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun α _ => ?_)
    simp only [Function.comp_apply]
    rw [eval_toZPoly k (fun i => degree_lt_size_sub_one (hps0 x hx) ((hout x hx).2.2.1 i)) α,
      modelDer_tower, show liftModel α = algebraMap (Model k n)[X] (Model k (n + 1)) (C α) by
        rw [algebraMap_step, stepEmbed_C], mul_div_assoc]
  have hval : K.val k (n := n + 1) (K.join a d - L) = algebraMap (Model k n)[X] (Model k (n + 1))
      q := by
    rw [map_sub, K.join, map_div₀, K.val_evalGen, K.val_evalGen, hvalL]
    exact hq
  rw [split_snd_eq_one k hval]
  simp

/-- The logarithmic part is complete: in an admissible tower, when the integrand has a Liouville
form, `logPart` finds the logarithmic part of the simple part of Hermite reduction. -/
theorem logPart_found (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
    {nc' : ℕ} {f : K (nc + (n + 1))} {hr : HermiteResult (nc + n)}
    (hh : hermiteReduce w m f = some hr)
    (hf : HasLiouvilleForm (modelDer fun i => K.val k (n := n + 1) (m.tower w i)) (K.val k f)) :
    ∃ lp, logPart (nc := nc') w m hr.num hr.den = some lp := by
  obtain ⟨-, hden0, hsep, hcopD, -⟩ := hermiteReduce_spec w m hh
  unfold logPart
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact logPartWith_isSome k w m hk hden0 hsep hcopD (der_coeff_monicRes k w m hk hh hf)

end Complete

end SimplePart

end SympyProofs.Calculus.RischExpLog
