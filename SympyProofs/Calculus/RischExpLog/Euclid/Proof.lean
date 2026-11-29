module

public import SympyProofs.Calculus.RischExpLog.LogPart.Program
public import SympyProofs.Calculus.RischExpLog.Hermite.Proof

/-! Euclid's algorithm over `F[z]/(P)` is correct at every root of `P` in the model.

* `evZ α` evaluates a polynomial in `z` over `K R (nc + n)` at `α` in the model, and `evθ α` does so
  coefficient by coefficient for a polynomial in `θ` over `K R (nc + n) [z]`.
* At a root `α` of `P`, reducing the coefficients modulo `P` does not change `evθ α`, and the
  steps of `gcdMod` act on `evθ α` as Euclid's algorithm does over the model: scaling by a unit
  and subtracting multiples.
* `gcdMod` splits `P` into factors `P'` whose product is `P` up to a unit, and its `G` has, at
  each root `α` of `P'`, `evθ α G` nonzero and associated to the gcd of `evθ α p` and
  `evθ α q`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

section Dense

variable {F : Type} [Field F] [DecidableEq F]

theorem dense_zero_mod (P : DensePoly F) : (0 : DensePoly F) % P = 0 := by
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_zero, EuclideanDomain.zero_mod]

theorem dense_mul_zero (c : DensePoly F) : c * 0 = 0 := by
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_zero, mul_zero]

theorem dense_sub_zero (p : DensePoly F) : p - 0 = p := by
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_zero, sub_zero]

theorem dense_mul_one (c : DensePoly F) : c * 1 = c := by
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_one, mul_one]

theorem dense_sub_self (c : DensePoly F) : c - c = 0 := by
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_zero, sub_self]

/-- A dense polynomial whose coefficients vanish from `s` on has size at most `s`. -/
theorem size_le_of_coeff_eq_zero {A : Type} [Zero A] [DecidableEq A] {p : DensePoly A} {s : ℕ}
    (h : ∀ i, s ≤ i → p.coeff i = Zero.zero) : p.size ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  exact DensePoly.coeff_last_ne_zero_of_pos_size p (by omega) (h _ (by omega))

/-- The coefficients of a dense polynomial built from a mapped coefficient array. -/
theorem coeff_ofCoeffs_map {A B : Type} [Zero A] [DecidableEq A] [Zero B] [DecidableEq B]
    (f : A → B) (hf : f Zero.zero = Zero.zero) (p : DensePoly A) (i : ℕ) :
    (DensePoly.ofCoeffs (p.toArray.map f)).coeff i = f (p.coeff i) := by
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hi : i < p.size
  · rw [Array.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some,
      ← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
  · rw [Array.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le p (by omega), hf]

end Dense

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

section Eval

/-- A polynomial in `z` over `K R (nc + n)`, evaluated at `α` in the model. -/
noncomputable def evZ (α : Model k n) (p : DensePoly (K R (nc + n))) : Model k n :=
  ((Bridge.toPolynomial p).map (K.val k)).eval α

variable {k} {α : Model k n}

theorem evZ_zero : evZ k α (0 : DensePoly (K R (nc + n))) = 0 := by
  rw [evZ, Bridge.toPolynomial_zero, Polynomial.map_zero, eval_zero]

theorem evZ_one : evZ k α (1 : DensePoly (K R (nc + n))) = 1 := by
  rw [evZ, Bridge.toPolynomial_one, Polynomial.map_one, eval_one]

theorem evZ_add (p q : DensePoly (K R (nc + n))) : evZ k α (p + q) = evZ k α p + evZ k α q := by
  rw [evZ, Bridge.toPolynomial_add, Polynomial.map_add, eval_add, evZ, evZ]

theorem evZ_sub (p q : DensePoly (K R (nc + n))) : evZ k α (p - q) = evZ k α p - evZ k α q := by
  rw [evZ, Bridge.toPolynomial_sub, Polynomial.map_sub, eval_sub, evZ, evZ]

theorem evZ_mul (p q : DensePoly (K R (nc + n))) : evZ k α (p * q) = evZ k α p * evZ k α q := by
  rw [evZ, Bridge.toPolynomial_mul, Polynomial.map_mul, eval_mul, evZ, evZ]

theorem evZ_C (c : K R (nc + n)) : evZ k α (DensePoly.C c) = K.val k c := by
  rw [evZ, Bridge.toPolynomial_C, Polynomial.map_C, eval_C]

theorem evZ_scale (c : K R (nc + n)) (p : DensePoly (K R (nc + n))) :
    evZ k α (DensePoly.scale c p) = K.val k c * evZ k α p := by
  rw [evZ, Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, evZ]

theorem evZ_monomial_one (b : K R (nc + n)) : evZ k α (DensePoly.monomial 1 b) = K.val k b * α := by
  rw [evZ, Bridge.toPolynomial_monomial, Polynomial.map_monomial, eval_monomial, pow_one]

/-- At a root of `P`, reduction modulo `P` does not change the value. -/
theorem evZ_mod {P : DensePoly (K R (nc + n))} (hα : evZ k α P = 0) (x : DensePoly (K R (nc + n))) :
    evZ k α (x % P) = evZ k α x := by
  have h := EuclideanDomain.mod_add_div (Bridge.toPolynomial x) (Bridge.toPolynomial P)
  rw [← Bridge.toPolynomial_mod] at h
  have := congrArg (fun q => (q.map (K.val k)).eval α) h
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at this
  rw [evZ, evZ, ← this]
  rw [evZ] at hα
  rw [hα, zero_mul, add_zero]

/-- A polynomial in `θ` over `K R (nc + n) [z]`, with `z` evaluated at `α` in the model. -/
noncomputable def evθ (k : Type) [Field k] [Algebra (K R nc) k] (α : Model k n)
    (p : DensePoly (DensePoly (K R (nc + n)))) : (Model k n)[X] :=
  ∑ i ∈ Finset.range p.size, monomial i (evZ k α (p.coeff i))

theorem coeff_evθ (p : DensePoly (DensePoly (K R (nc + n)))) (i : ℕ) :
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
    · exact (evZ_zero (R := R)).symm
    · intro j hj
      exact coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hj; omega)

theorem evθ_ext {p q : DensePoly (DensePoly (K R (nc + n)))}
    (h : ∀ i, evZ k α (p.coeff i) = evZ k α (q.coeff i)) : evθ k α p = evθ k α q := by
  ext i
  rw [coeff_evθ, coeff_evθ, h]

end Eval

section Ops

variable {k} {α : Model k n}

theorem coeff_reduceMod (P : DensePoly (K R (nc + n))) (p : DensePoly (DensePoly (K R (nc + n))))
    (i : ℕ) :
    (reduceMod P p).coeff i = p.coeff i % P :=
  coeff_ofCoeffs_map (· % P) (dense_zero_mod P) p i

theorem coeff_scaleMod (P c : DensePoly (K R (nc + n))) (p : DensePoly (DensePoly (K R (nc + n))))
    (i : ℕ) :
    (scaleMod P c p).coeff i = (c * p.coeff i) % P :=
  coeff_ofCoeffs_map (fun x => (c * x) % P)
    (show (c * 0) % P = 0 by rw [dense_mul_zero, dense_zero_mod]) p i

theorem coeff_subShiftMod (P c : DensePoly (K R (nc + n))) (j : ℕ)
    (p q : DensePoly (DensePoly (K R (nc + n))))
    (i : ℕ) : (subShiftMod P c j p q).coeff i =
      (p.coeff i - if j ≤ i then c * q.coeff (i - j) else 0) % P := by
  unfold subShiftMod
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hi : i < max p.size (q.size + j)
  · rw [Array.getElem?_eq_getElem (by simpa using hi)]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
      DensePoly.coeff_eq_zero_of_size_le p (by omega)]
    change (0 : DensePoly (K R (nc + n))) = (0 - _) % P
    split_ifs with hj
    · rw [DensePoly.coeff_eq_zero_of_size_le q (by omega)]
      change (0 : DensePoly (K R (nc + n))) = (0 - c * 0) % P
      rw [dense_mul_zero, dense_sub_zero, dense_zero_mod]
    · rw [dense_sub_zero, dense_zero_mod]

theorem size_reduceMod_le (P : DensePoly (K R (nc + n))) (p : DensePoly
    (DensePoly (K R (nc + n)))) :
    (reduceMod P p).size ≤ p.size :=
  (DensePoly.size_ofCoeffs_le _).trans (by simp)

theorem size_scaleMod_le (P c : DensePoly (K R (nc + n))) (p : DensePoly
    (DensePoly (K R (nc + n)))) :
    (scaleMod P c p).size ≤ p.size :=
  (DensePoly.size_ofCoeffs_le _).trans (by simp)

theorem dense_one_ne_zero : (1 : DensePoly (K R (nc + n))) ≠ 0 := fun h => by
  have := congrArg Bridge.toPolynomial h
  rw [Bridge.toPolynomial_one, Bridge.toPolynomial_zero] at this
  exact one_ne_zero this

/-- When `c` inverts the leading coefficient of `q` modulo `P`, `scaleMod P c q` keeps the size of
`q` and has leading coefficient `1`. -/
theorem scaleMod_spec {P c : DensePoly (K R (nc + n))} {q : DensePoly (DensePoly (K R (nc + n)))}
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
theorem size_subShiftMod_lt (P : DensePoly (K R (nc + n))) {p q : DensePoly
    (DensePoly (K R (nc + n)))}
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

theorem evθ_reduceMod {P : DensePoly (K R (nc + n))} (hα : evZ k α P = 0)
    (p : DensePoly (DensePoly (K R (nc + n)))) : evθ k α (reduceMod P p) = evθ k α p :=
  evθ_ext fun i => by rw [coeff_reduceMod, evZ_mod hα]

theorem evθ_scaleMod {P : DensePoly (K R (nc + n))} (hα : evZ k α P = 0)
    (c : DensePoly (K R (nc + n)))
    (p : DensePoly (DensePoly (K R (nc + n)))) :
    evθ k α (scaleMod P c p) = C (evZ k α c) * evθ k α p := by
  ext i
  rw [coeff_evθ, coeff_scaleMod, evZ_mod hα, evZ_mul, coeff_C_mul, coeff_evθ]

theorem evθ_subShiftMod {P : DensePoly (K R (nc + n))} (hα : evZ k α P = 0)
    (c : DensePoly (K R (nc + n)))
    (j : ℕ) (p q : DensePoly (DensePoly (K R (nc + n)))) :
    evθ k α (subShiftMod P c j p q) = evθ k α p - C (evZ k α c) * X ^ j * evθ k α q := by
  ext i
  rw [coeff_evθ, coeff_subShiftMod, evZ_mod hα, evZ_sub, coeff_sub, coeff_evθ, mul_comm (C _),
    mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hj
  · rw [evZ_mul, coeff_evθ]
  · rw [evZ_zero]

/-- The remainder by a `q` with leading coefficient `1`: smaller than `q`, and congruent to `p`
modulo `q` at every root of `P`. -/
theorem remMod_spec {P : DensePoly (K R (nc + n))} {q : DensePoly (DensePoly (K R (nc + n)))}
    (hq : q.leadingCoeff = 1) (hqpos : 0 < q.size) :
    ∀ (fuel : ℕ) (p : DensePoly (DensePoly (K R (nc + n)))), p.size ≤ fuel →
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

theorem evθ_zero {α : Model k n} : evθ k α (0 : DensePoly (DensePoly (K R (nc + n)))) = 0 := by
  ext i
  rw [coeff_evθ, coeff_zero]
  change evZ k α 0 = 0
  exact evZ_zero

theorem evZ_eq_zero_of_dvd {a b : DensePoly (K R (nc + n))}
    (h : Bridge.toPolynomial a ∣ Bridge.toPolynomial b) {α : Model k n} (ha : evZ k α a = 0) :
    evZ k α b = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [evZ] at ha ⊢
  rw [hc, Polynomial.map_mul, eval_mul, ha, zero_mul]

/-- A nonzero polynomial of size at most `1` is a unit. -/
theorem isUnit_of_size_le_one {P : DensePoly (K R (nc + n))} (hP : Bridge.toPolynomial P ≠ 0)
    (h : P.size ≤ 1) : IsUnit (Bridge.toPolynomial P) := by
  have hdeg := size_le_one_iff.mp h
  rw [eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
  exact isUnit_C.mpr (Ne.isUnit fun h0 => hP (by rw [h0, C_0]))

/-- The size of a nonzero dense polynomial is its degree plus one. -/
theorem size_eq_natDegree_add_one {P : DensePoly (K R (nc + n))} (hP : Bridge.toPolynomial P ≠ 0) :
    P.size = (Bridge.toPolynomial P).natDegree + 1 := by
  have hpos : 0 < P.size := Nat.pos_of_ne_zero fun h0 =>
    hP (by rw [(DensePoly.size_eq_zero_iff P).mp h0, Bridge.toPolynomial_zero])
  rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
  omega

/-- `x % P = 1` when `P` divides `x − 1` and is not constant. -/
theorem mod_eq_one {x P : DensePoly (K R (nc + n))} (hP : 1 < P.size)
    (h : Bridge.toPolynomial P ∣ Bridge.toPolynomial x - 1) : x % P = 1 := by
  have hP0 : Bridge.toPolynomial P ≠ 0 := fun h0 => by
    rw [(Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm) : P = 0)] at hP
    simp at hP
  have hdeg : 0 < (Bridge.toPolynomial P).degree := by
    rw [← natDegree_pos_iff_degree_pos]
    have := size_eq_natDegree_add_one hP0
    omega
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_one]
  have hm := EuclideanDomain.mod_add_div (Bridge.toPolynomial x) (Bridge.toPolynomial P)
  have hdvd : Bridge.toPolynomial P ∣ Bridge.toPolynomial x % Bridge.toPolynomial P - 1 := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t - Bridge.toPolynomial x / Bridge.toPolynomial P, by linear_combination ht + hm⟩
  have hlt : (Bridge.toPolynomial x % Bridge.toPolynomial P - 1).degree <
      (Bridge.toPolynomial P).degree :=
    lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt (degree_mod_lt _ hP0) (by rwa [degree_one]))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hlt)

/-- For `S` coprime to a nonconstant `P`, the first Bézout coefficient of `xgcdLeftMonic S P`,
scaled by the inverse of the gcd, inverts `S` modulo `P`. -/
theorem xgcd_inv {S P : DensePoly (K R (nc + n))}
    (hcop : IsCoprime (Bridge.toPolynomial S) (Bridge.toPolynomial P)) (hP : 1 < P.size) :
    (DensePoly.xgcdLeftMonic S P).gcd.size = 1 ∧
      (S * DensePoly.scale ((DensePoly.xgcdLeftMonic S P).gcd.coeff 0)⁻¹
        (DensePoly.xgcdLeftMonic S P).left) % P = 1 := by
  have hsz := xgcdLeftMonic_size_eq_one hcop
  obtain ⟨hC, hne⟩ := toPolynomial_of_size_one hsz
  obtain ⟨t, hbez⟩ := toPolynomial_xgcdLeftMonic_bezout S P
  rw [hC] at hbez
  refine ⟨hsz, mod_eq_one hP ?_⟩
  rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_scale]
  refine ⟨-(C ((DensePoly.xgcdLeftMonic S P).gcd.coeff 0)⁻¹ * t), ?_⟩
  have hg1 : C ((DensePoly.xgcdLeftMonic S P).gcd.coeff 0)⁻¹ *
      C ((DensePoly.xgcdLeftMonic S P).gcd.coeff 0) = (1 : (K R (nc + n))[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hne, C_1]
  linear_combination C ((DensePoly.xgcdLeftMonic S P).gcd.coeff 0)⁻¹ * hbez + hg1

/-- Euclid's algorithm over `F[z]/(P)`. The factors `P'` multiply to `P` up to a unit, each divides
`P` and is not constant, the coefficients of `G` are reduced modulo `P'`, and at every root `α` of
`P'`, `evθ α G` is nonzero and has exactly the common divisors of `evθ α p` and `evθ α q`. -/
theorem gcdMod_spec :
    ∀ (fuel : ℕ) (P : DensePoly (K R (nc + n))) (p q : DensePoly (DensePoly (K R (nc + n)))),
      Bridge.toPolynomial P ≠ 0 → P.size + q.size ≤ fuel →
      (∀ α : Model k n, evZ k α P = 0 → evθ k α p ≠ 0) →
      Associated (Bridge.toPolynomial P)
          ((gcdMod fuel P p q).map fun x => Bridge.toPolynomial x.1).prod ∧
        ∀ x ∈ gcdMod fuel P p q, 1 < x.1.size ∧
          Bridge.toPolynomial x.1 ∣ Bridge.toPolynomial P ∧
          (∀ i, (Bridge.toPolynomial (x.2.coeff i)).degree < (Bridge.toPolynomial x.1).degree) ∧
          ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0 ∧
            ∀ c : (Model k n)[X], c ∣ evθ k α x.2 ↔ c ∣ evθ k α p ∧ c ∣ evθ k α q := by
  intro fuel
  induction fuel with
  | zero =>
    intro P p q hP hsize _
    exfalso
    have : P.size = 0 := by omega
    exact hP (by rw [(DensePoly.size_eq_zero_iff P).mp this, Bridge.toPolynomial_zero])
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
      · rw [coeff_reduceMod, Bridge.toPolynomial_mod]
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
    have hTc0 : Bridge.toPolynomial (reduceMod P q).leadingCoeff ≠ 0 :=
      toPolynomial_ne_zero.mpr hc0
    have hqsize := size_reduceMod_le P q
    split
    · -- the leading coefficient is invertible modulo `P`
      rename_i hg
      have hcop : IsCoprime (Bridge.toPolynomial (reduceMod P q).leadingCoeff)
          (Bridge.toPolynomial P) := by
        rw [← EuclideanDomain.gcd_isUnit_iff]
        exact (toPolynomial_gcdMonic_associated _ P).isUnit_iff.mp
          (isUnit_of_size_le_one (toPolynomial_gcd_ne_zero hTc0) hg)
      obtain ⟨hC, hne⟩ := toPolynomial_of_size_one (xgcdLeftMonic_size_eq_one hcop)
      obtain ⟨t, hbez⟩ := toPolynomial_xgcdLeftMonic_bezout (reduceMod P q).leadingCoeff P
      rw [hC] at hbez
      generalize hcinv : DensePoly.scale
        ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹
          (DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).left % P = cinv
      have htop : (cinv * (reduceMod P q).leadingCoeff) % P = 1 := by
        refine mod_eq_one hP1 ?_
        rw [← hcinv, Bridge.toPolynomial_mul, Bridge.toPolynomial_mod, Bridge.toPolynomial_scale]
        have hm := EuclideanDomain.mod_add_div
          (C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹ *
            Bridge.toPolynomial (DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).left)
          (Bridge.toPolynomial P)
        have hg1 : C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹ *
            C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0) =
              (1 : (K R (nc + n))[X]) := by
          rw [← C_mul, inv_mul_cancel₀ hne, C_1]
        refine ⟨-(C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹ * t) -
          (C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹ *
            Bridge.toPolynomial (DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).left) /
              Bridge.toPolynomial P * Bridge.toPolynomial (reduceMod P q).leadingCoeff, ?_⟩
        linear_combination (Bridge.toPolynomial (reduceMod P q).leadingCoeff) * hm +
          C ((DensePoly.xgcdLeftMonic (reduceMod P q).leadingCoeff P).gcd.coeff 0)⁻¹ * hbez + hg1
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
      rename_i hg
      rw [not_le] at hg
      have hg0 : Bridge.toPolynomial (gcdMonic (reduceMod P q).leadingCoeff P) ≠ 0 :=
        toPolynomial_gcd_ne_zero hTc0
      have hgc := toPolynomial_gcd_dvd_left (reduceMod P q).leadingCoeff P
      have hgP := toPolynomial_gcd_dvd_right (reduceMod P q).leadingCoeff P
      generalize hgdef : gcdMonic (reduceMod P q).leadingCoeff P = g at hg0 hgc hgP hg
      have hlc : g.leadingCoeff ≠ 0 :=
        DensePoly.leadingCoeff_ne_zero_of_pos_size g (by omega)
      have hTg' : Bridge.toPolynomial (DensePoly.scale g.leadingCoeff⁻¹ g) =
          C g.leadingCoeff⁻¹ * Bridge.toPolynomial g := Bridge.toPolynomial_scale _ _
      have hassg : Associated (Bridge.toPolynomial (DensePoly.scale g.leadingCoeff⁻¹ g))
          (Bridge.toPolynomial g) := by
        rw [hTg']
        exact (associated_isUnit_mul_left_iff (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).mpr
          (Associated.refl _)
      generalize hg'def : DensePoly.scale g.leadingCoeff⁻¹ g = g' at hTg' hassg
      have hg'0 : Bridge.toPolynomial g' ≠ 0 := fun h0 => hg0 (hassg.eq_zero_iff.mp h0)
      have hg'P : Bridge.toPolynomial g' ∣ Bridge.toPolynomial P := hassg.dvd.trans hgP
      obtain ⟨Pc, hPc⟩ := hg'P
      have hTPc : Bridge.toPolynomial (P / g') = Pc := by
        rw [toPolynomial_div hg'0 ⟨Pc, hPc⟩, hPc, mul_div_cancel_left₀ _ hg'0]
      have hPc0 : Pc ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hPc
        exact hP hPc
      -- degrees
      have hdg : (Bridge.toPolynomial g').natDegree = (Bridge.toPolynomial g).natDegree := by
        rw [hTg', natDegree_C_mul (inv_ne_zero hlc)]
      have hgpos : 1 ≤ (Bridge.toPolynomial g).natDegree := by
        have := size_eq_natDegree_add_one hg0
        omega
      have hcdeg : (Bridge.toPolynomial (reduceMod P q).leadingCoeff).degree <
          (Bridge.toPolynomial P).degree := by
        rw [DensePoly.leadingCoeff_eq_coeff_last _ hqpos, coeff_reduceMod, Bridge.toPolynomial_mod]
        exact degree_mod_lt _ hP
      have hgle : (Bridge.toPolynomial g).natDegree < (Bridge.toPolynomial P).natDegree :=
        lt_of_le_of_lt (natDegree_le_of_dvd hgc hTc0)
          (natDegree_lt_natDegree hTc0 hcdeg)
      have hPdeg : (Bridge.toPolynomial P).natDegree =
          (Bridge.toPolynomial g').natDegree + Pc.natDegree := by
        rw [hPc, natDegree_mul hg'0 hPc0]
      have hsP := size_eq_natDegree_add_one hP
      have hsg' := size_eq_natDegree_add_one hg'0
      have hsPc := size_eq_natDegree_add_one (P := P / g') (by rw [hTPc]; exact hPc0)
      rw [hTPc] at hsPc
      have hroots : ∀ (x : DensePoly (K R (nc + n))),
          Bridge.toPolynomial x ∣ Bridge.toPolynomial P →
          ∀ α : Model k n, evZ k α x = 0 → evθ k α p ≠ 0 :=
        fun x hx α hα => hp α (evZ_eq_zero_of_dvd hx hα)
      have hg'dvd : Bridge.toPolynomial g' ∣ Bridge.toPolynomial P := ⟨Pc, hPc⟩
      have hPcdvd : Bridge.toPolynomial (P / g') ∣ Bridge.toPolynomial P :=
        ⟨Bridge.toPolynomial g', by rw [hTPc, hPc, mul_comm]⟩
      obtain ⟨h1a, h1b⟩ := ih g' p (reduceMod P q) hg'0 (by omega) (hroots g' hg'dvd)
      obtain ⟨h2a, h2b⟩ := ih (P / g') p (reduceMod P q) (by rw [hTPc]; exact hPc0)
        (by omega) (hroots _ hPcdvd)
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.map_append, List.prod_append, hPc, ← hTPc]
        exact h1a.mul_mul h2a
      · have hcase : ∀ D : DensePoly (K R (nc + n)), Bridge.toPolynomial D ∣ Bridge.toPolynomial P →
            (1 < x.1.size ∧ Bridge.toPolynomial x.1 ∣ Bridge.toPolynomial D ∧
              (∀ i, (Bridge.toPolynomial (x.2.coeff i)).degree <
                (Bridge.toPolynomial x.1).degree) ∧
              ∀ α : Model k n, evZ k α x.1 = 0 → evθ k α x.2 ≠ 0 ∧
                ∀ c : (Model k n)[X], c ∣ evθ k α x.2 ↔
                  c ∣ evθ k α p ∧ c ∣ evθ k α (reduceMod P q)) →
            1 < x.1.size ∧ Bridge.toPolynomial x.1 ∣ Bridge.toPolynomial P ∧
              (∀ i, (Bridge.toPolynomial (x.2.coeff i)).degree <
                (Bridge.toPolynomial x.1).degree) ∧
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

end SympyProofs.Calculus.RischExpLog
