module

public import SympyProofs.Calculus.RischExpLog.Hermite.Program
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect

/-! Yun's squarefree factorization is correct over a field of characteristic `0`.

* Root multiplicities are taken over an algebraic closure: `mult t p` is the multiplicity of `t`
  as a root of `p`. Divisibility, coprimality, squarefreeness and the gcd are read through them,
  and `min (mult t p) (mult t p′) = mult t p − 1`.
* At stage `k`, Yun's loop has a `b` whose roots are the roots of `f` of multiplicity at least
  `k`, each simple, and a `d` with `P d = b P′` for a `P` whose roots are those of `f` with
  multiplicity lowered by `k`. Then `gcd(b, d)` has as simple roots exactly the roots of `f` of
  multiplicity `k`, and the stage `k + 1` holds with `P / (b / gcd(b, d))`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Mult

variable {F : Type} [Field F]

/-- The multiplicity of `t` as a root of `p`, over an algebraic closure of `F`. -/
noncomputable def mult (t : AlgebraicClosure F) (p : F[X]) : ℕ :=
  (p.map (algebraMap F (AlgebraicClosure F))).rootMultiplicity t

variable {p q : F[X]}

theorem mult_mul (hp : p ≠ 0) (hq : q ≠ 0) (t : AlgebraicClosure F) :
    mult t (p * q) = mult t p + mult t q := by
  unfold mult
  rw [Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero hp) (Polynomial.map_ne_zero hq))]

theorem mult_C (c : F) (t : AlgebraicClosure F) : mult t (C c) = 0 := by
  unfold mult
  rw [map_C, rootMultiplicity_C]

theorem mult_one (t : AlgebraicClosure F) : mult t (1 : F[X]) = 0 := by
  simpa using mult_C (1 : F) t

theorem mult_pow (hp : p ≠ 0) (k : ℕ) (t : AlgebraicClosure F) :
    mult t (p ^ k) = k * mult t p := by
  induction k with
  | zero => rw [pow_zero, mult_one, zero_mul]
  | succ k ih => rw [pow_succ, mult_mul (pow_ne_zero _ hp) hp, ih, add_mul, one_mul]

theorem mult_eq_of_associated (h : Associated p q) (t : AlgebraicClosure F) :
    mult t p = mult t q := by
  obtain ⟨u, rfl⟩ := h
  by_cases hp : p = 0
  · rw [hp, zero_mul]
  obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu, mult_mul hp (C_ne_zero.mpr hc.ne_zero), mult_C, add_zero]

theorem mult_eq_zero_of_natDegree_eq_zero (h : p.natDegree = 0) (t : AlgebraicClosure F) :
    mult t p = 0 := by
  rw [eq_C_of_natDegree_eq_zero h, mult_C]

theorem mult_le_natDegree (t : AlgebraicClosure F) : mult t p ≤ p.natDegree := by
  classical
  unfold mult
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map _).le)

/-- Divisibility through root multiplicities. -/
theorem dvd_iff_mult_le (hp : p ≠ 0) (hq : q ≠ 0) : p ∣ q ↔ ∀ t, mult t p ≤ mult t q := by
  classical
  rw [← map_dvd_map' (algebraMap F (AlgebraicClosure F)),
    (IsAlgClosed.splits _).dvd_iff_roots_le_roots (Polynomial.map_ne_zero hp)
      (Polynomial.map_ne_zero hq), Multiset.le_iff_count]
  simp only [count_roots, mult]

theorem associated_of_mult_eq (hp : p ≠ 0) (hq : q ≠ 0) (h : ∀ t, mult t p = mult t q) :
    Associated p q :=
  associated_of_dvd_dvd ((dvd_iff_mult_le hp hq).mpr fun t => (h t).le)
    ((dvd_iff_mult_le hq hp).mpr fun t => (h t).ge)

theorem mult_div (hq : q ≠ 0) (h : q ∣ p) (hp : p ≠ 0) (t : AlgebraicClosure F) :
    mult t (p / q) = mult t p - mult t q := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_div_cancel_left₀ r hq, mult_mul hq (right_ne_zero_of_mul hp)]
  omega

theorem isUnit_iff_mult (hp : p ≠ 0) : IsUnit p ↔ ∀ t, mult t p = 0 := by
  classical
  constructor
  · intro h t
    obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp h
    exact mult_C c t
  · intro h
    have hroots : (p.map (algebraMap F (AlgebraicClosure F))).roots = 0 :=
      Multiset.eq_zero_of_forall_notMem fun t ht => by
        have := Multiset.count_pos.mpr ht
        rw [count_roots] at this
        exact absurd (h t) (Nat.pos_iff_ne_zero.mp this)
    have hdeg : p.natDegree = 0 := by
      rw [← natDegree_map (algebraMap F (AlgebraicClosure F)),
        (IsAlgClosed.splits _).natDegree_eq_card_roots, hroots, Multiset.card_zero]
    rw [eq_C_of_natDegree_eq_zero hdeg]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => hp ?_)
    rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]

theorem mult_gcd [DecidableEq F] (hp : p ≠ 0) (hq : q ≠ 0) (t : AlgebraicClosure F) :
    mult t (EuclideanDomain.gcd p q) = min (mult t p) (mult t q) := by
  classical
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  refine le_antisymm (le_min ((dvd_iff_mult_le hg hp).mp (EuclideanDomain.gcd_dvd_left p q) t)
    ((dvd_iff_mult_le hg hq).mp (EuclideanDomain.gcd_dvd_right p q) t)) ?_
  unfold mult
  rw [le_rootMultiplicity_iff (Polynomial.map_ne_zero hg), ← gcd_map]
  exact EuclideanDomain.dvd_gcd
    ((le_rootMultiplicity_iff (Polynomial.map_ne_zero hp)).mp (min_le_left _ _))
    ((le_rootMultiplicity_iff (Polynomial.map_ne_zero hq)).mp (min_le_right _ _))

theorem mult_derivative_min [CharZero F] (t : AlgebraicClosure F) :
    min (mult t p) (mult t (derivative p)) = mult t p - 1 := by
  unfold mult
  by_cases hr : (p.map (algebraMap F (AlgebraicClosure F))).IsRoot t
  · rw [← derivative_map, derivative_rootMultiplicity_of_root hr]
    omega
  · rw [rootMultiplicity_eq_zero hr]
    simp

theorem squarefree_iff_mult [CharZero F] (hp : p ≠ 0) : Squarefree p ↔ ∀ t, mult t p ≤ 1 := by
  classical
  rw [← PerfectField.separable_iff_squarefree, ← separable_map (algebraMap F (AlgebraicClosure F)),
    ← nodup_roots_iff_of_splits (Polynomial.map_ne_zero hp) (IsAlgClosed.splits _),
    Multiset.nodup_iff_count_le_one]
  simp only [count_roots, mult]

theorem isCoprime_iff_mult [DecidableEq F] (hp : p ≠ 0) (hq : q ≠ 0) :
    IsCoprime p q ↔ ∀ t, mult t p = 0 ∨ mult t q = 0 := by
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  rw [← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_mult hg]
  simp only [mult_gcd hp hq, Nat.min_eq_zero_iff]

end Mult

section Dense

variable {F : Type} [Field F] [DecidableEq F]

open Hex

theorem toPolynomial_ne_zero {p : DensePoly F} : Bridge.toPolynomial p ≠ 0 ↔ p ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, Bridge.toPolynomial_zero]),
    fun h h0 => h (Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm))⟩

theorem toPolynomial_div {p q : DensePoly F} (hq : Bridge.toPolynomial q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) :
    Bridge.toPolynomial (p / q) = Bridge.toPolynomial p / Bridge.toPolynomial q :=
  Bridge.toPolynomial_div_of_dvd (toPolynomial_ne_zero.mp hq) h

theorem size_le_one_iff {p : DensePoly F} :
    p.size ≤ 1 ↔ (Bridge.toPolynomial p).natDegree = 0 := by
  rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
  omega

theorem toPolynomial_gcd_dvd_left (p q : DensePoly F) :
    Bridge.toPolynomial (DensePoly.gcd p q) ∣ Bridge.toPolynomial p :=
  Bridge.toPolynomial_dvd (DensePoly.gcd_dvd_left p q)

theorem toPolynomial_gcd_dvd_right (p q : DensePoly F) :
    Bridge.toPolynomial (DensePoly.gcd p q) ∣ Bridge.toPolynomial q :=
  Bridge.toPolynomial_dvd (DensePoly.gcd_dvd_right p q)

theorem toPolynomial_gcd_ne_zero {p q : DensePoly F} (hp : Bridge.toPolynomial p ≠ 0) :
    Bridge.toPolynomial (DensePoly.gcd p q) ≠ 0 := fun h0 =>
  hp (zero_dvd_iff.mp (h0 ▸ toPolynomial_gcd_dvd_left p q))

theorem mult_toPolynomial_gcd {p q : DensePoly F} (hp : Bridge.toPolynomial p ≠ 0)
    (hq : Bridge.toPolynomial q ≠ 0) (t : AlgebraicClosure F) :
    mult t (Bridge.toPolynomial (DensePoly.gcd p q)) =
      min (mult t (Bridge.toPolynomial p)) (mult t (Bridge.toPolynomial q)) := by
  rw [mult_eq_of_associated (Bridge.toPolynomial_gcd_associated p q), mult_gcd hp hq]

theorem mult_toPolynomial_gcd_zero {p q : DensePoly F} (hq : Bridge.toPolynomial q = 0)
    (t : AlgebraicClosure F) :
    mult t (Bridge.toPolynomial (DensePoly.gcd p q)) = mult t (Bridge.toPolynomial p) := by
  rw [mult_eq_of_associated (Bridge.toPolynomial_gcd_associated p q), hq,
    EuclideanDomain.gcd_zero_right]

end Dense

section Yun

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] [CharZero R] {n : ℕ}

/-- In characteristic `0`, a positive integer is not `0` in the tower. -/
theorem K.natCast_ne_zero {m j : ℕ} (hj : j ≠ 0) : (j : K R m) ≠ 0 := by
  intro h
  have h1 := congrArg K.toModel h
  rw [K.toModel_natCast, K.toModel_zero,
    ← map_natCast (algebraMap (MvPolynomial (Fin m) R) (Model R m))] at h1
  have h2 : (j : MvPolynomial (Fin m) R) = 0 :=
    (IsFractionRing.injective _ (Model R m)) (h1.trans (map_zero _).symm)
  exact hj (by exact_mod_cast h2)

instance K.instCharZero {m : ℕ} : CharZero (K R m) :=
  charZero_of_inj_zero fun j hj => by
    by_contra h
    exact K.natCast_ne_zero h hj

open Hex

/-- The invariant of Yun's loop at stage `k`, for the multiplicities `M` of its input. -/
theorem yunLoop_spec (M : AlgebraicClosure (K R n) → ℕ) :
    ∀ (fuel k : ℕ) (b d : DensePoly (K R n)) (P : (K R n)[X]),
      Bridge.toPolynomial b ≠ 0 → P ≠ 0 →
      (∀ t, mult t (Bridge.toPolynomial b) = if k ≤ M t then 1 else 0) →
      (∀ t, mult t P = M t - k) →
      P * Bridge.toPolynomial d = Bridge.toPolynomial b * derivative P →
      (∀ t, M t < k + fuel) →
      (∀ j (hj : j < (yunLoop fuel b d).length),
        Bridge.toPolynomial (yunLoop fuel b d)[j] ≠ 0 ∧
          ∀ t, mult t (Bridge.toPolynomial (yunLoop fuel b d)[j]) =
            if M t = k + j then 1 else 0) ∧
      ∀ t, M t < k + (yunLoop fuel b d).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro k b d P _ _ _ _ _ hfuel
    simp only [yunLoop, List.length_nil, add_zero]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun t => by simpa using hfuel t⟩
  | succ fuel ih =>
    intro k b d P hb hP hbm hPm hPd hfuel
    unfold yunLoop
    split
    · rename_i hsize
      have hdeg := size_le_one_iff.mp hsize
      refine ⟨fun j hj => absurd hj (by simp), fun t => ?_⟩
      have := hbm t
      rw [mult_eq_zero_of_natDegree_eq_zero hdeg] at this
      simp only [List.length_nil, add_zero]
      split_ifs at this with h
      omega
    · rename_i hsize
      dsimp only
      have hG0 : Bridge.toPolynomial (DensePoly.gcd b d) ≠ 0 := toPolynomial_gcd_ne_zero hb
      -- the gcd has as simple roots the roots of multiplicity `k`
      have hGm : ∀ t, mult t (Bridge.toPolynomial (DensePoly.gcd b d)) =
          if M t = k then 1 else 0 := by
        intro t
        by_cases hD0 : Bridge.toPolynomial d = 0
        · rw [mult_toPolynomial_gcd_zero hD0, hbm t]
          have hP' : derivative P = 0 := by
            have := hPd
            rw [hD0, mul_zero, eq_comm, mul_eq_zero] at this
            exact this.resolve_left hb
          have := hPm t
          rw [mult_eq_zero_of_natDegree_eq_zero (derivative_eq_zero.mp hP')] at this
          split_ifs <;> omega
        · have hP' : derivative P ≠ 0 := fun h0 => by
            have := hPd
            rw [h0, mul_zero, mul_eq_zero] at this
            exact this.elim hP hD0
          have heq := congrArg (mult t) hPd
          rw [mult_mul hP hD0, mult_mul hb hP'] at heq
          have hmin := mult_derivative_min (p := P) t
          rw [mult_toPolynomial_gcd hb hD0, hbm t]
          have hPt := hPm t
          have hbt := hbm t
          split_ifs at * <;> omega
      obtain ⟨B₁, hB₁⟩ := toPolynomial_gcd_dvd_left b d
      obtain ⟨C₁, hC₁⟩ := toPolynomial_gcd_dvd_right b d
      have hTb' : Bridge.toPolynomial (b / DensePoly.gcd b d) = B₁ := by
        rw [toPolynomial_div hG0 ⟨B₁, hB₁⟩, hB₁, mul_div_cancel_left₀ _ hG0]
      have hTc : Bridge.toPolynomial (d / DensePoly.gcd b d) = C₁ := by
        rw [toPolynomial_div hG0 ⟨C₁, hC₁⟩, hC₁, mul_div_cancel_left₀ _ hG0]
      have hB₁0 : B₁ ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hB₁
        exact hb hB₁
      have hB₁m : ∀ t, mult t B₁ = if k + 1 ≤ M t then 1 else 0 := fun t => by
        have := mult_mul hG0 hB₁0 t
        rw [← hB₁, hbm t, hGm t] at this
        split_ifs at * <;> omega
      obtain ⟨P', hP'⟩ : B₁ ∣ P := (dvd_iff_mult_le hB₁0 hP).mpr fun t => by
        rw [hB₁m t, hPm t]
        split_ifs <;> omega
      have hP'0 : P' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hP'
        exact hP hP'
      have hP'm : ∀ t, mult t P' = M t - (k + 1) := fun t => by
        have := mult_mul hB₁0 hP'0 t
        rw [← hP', hPm t, hB₁m t] at this
        split_ifs at this <;> omega
      have hid : P' * (C₁ - derivative B₁) = B₁ * derivative P' := by
        have h1 : Bridge.toPolynomial (DensePoly.gcd b d) * (P * C₁) =
            Bridge.toPolynomial (DensePoly.gcd b d) * (B₁ * derivative P) := by
          rw [hC₁, hB₁] at hPd
          linear_combination hPd
        have h2 := mul_left_cancel₀ hG0 h1
        rw [hP', derivative_mul] at h2
        have h3 : B₁ * (P' * C₁) = B₁ * (derivative B₁ * P' + B₁ * derivative P') := by
          linear_combination h2
        linear_combination mul_left_cancel₀ hB₁0 h3
      obtain ⟨hIH1, hIH2⟩ := ih (k + 1) (b / DensePoly.gcd b d)
        (d / DensePoly.gcd b d - (b / DensePoly.gcd b d).derivative) P'
        (by rw [hTb']; exact hB₁0) hP'0 (fun t => by rw [hTb', hB₁m t]) hP'm
        (by rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_derivative, hTc, hTb']; exact hid)
        (fun t => by have := hfuel t; omega)
      refine ⟨fun j hj => ?_, fun t => ?_⟩
      · cases j with
        | zero =>
          refine ⟨hG0, fun t => ?_⟩
          rw [List.getElem_cons_zero, hGm t, add_zero]
        | succ j =>
          rw [List.getElem_cons_succ]
          obtain ⟨h1, h2⟩ := hIH1 j (by simpa using hj)
          refine ⟨h1, fun t => ?_⟩
          rw [h2 t]
          congr 1
          exact propext ⟨fun h => by omega, fun h => by omega⟩
      · rw [List.length_cons]
        have := hIH2 t
        omega

/-- The squarefree part `f / gcd(f, f′)`. The gcd has each root of `f` with multiplicity lowered
by one, and the squarefree part, its nonzero cofactor in `f`, has each root of `f` as a simple
root. -/
theorem sqfPart_spec {f : DensePoly (K R n)} (hf : Bridge.toPolynomial f ≠ 0) :
    (∀ t, mult t (Bridge.toPolynomial (DensePoly.gcd f f.derivative)) =
      mult t (Bridge.toPolynomial f) - 1) ∧
      Bridge.toPolynomial f = Bridge.toPolynomial (DensePoly.gcd f f.derivative) *
        Bridge.toPolynomial (f / DensePoly.gcd f f.derivative) ∧
      Bridge.toPolynomial (f / DensePoly.gcd f f.derivative) ≠ 0 ∧
      ∀ t, mult t (Bridge.toPolynomial (f / DensePoly.gcd f f.derivative)) =
        if 1 ≤ mult t (Bridge.toPolynomial f) then 1 else 0 := by
  have hA0 : Bridge.toPolynomial (DensePoly.gcd f f.derivative) ≠ 0 := toPolynomial_gcd_ne_zero hf
  have hAm : ∀ t, mult t (Bridge.toPolynomial (DensePoly.gcd f f.derivative)) =
      mult t (Bridge.toPolynomial f) - 1 := by
    intro t
    by_cases h' : derivative (Bridge.toPolynomial f) = 0
    · rw [mult_toPolynomial_gcd_zero (by rw [Bridge.toPolynomial_derivative]; exact h'),
        mult_eq_zero_of_natDegree_eq_zero (derivative_eq_zero.mp h')]
    · rw [mult_toPolynomial_gcd hf (by rwa [Bridge.toPolynomial_derivative]),
        Bridge.toPolynomial_derivative, mult_derivative_min]
  obtain ⟨B₁, hB₁⟩ := toPolynomial_gcd_dvd_left f f.derivative
  have hTb : Bridge.toPolynomial (f / DensePoly.gcd f f.derivative) = B₁ := by
    rw [toPolynomial_div hA0 ⟨B₁, hB₁⟩, hB₁, mul_div_cancel_left₀ _ hA0]
  have hB₁0 : B₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hB₁
    exact hf hB₁
  refine ⟨hAm, by rw [hTb, ← hB₁], by rw [hTb]; exact hB₁0, fun t => ?_⟩
  have := mult_mul hA0 hB₁0 t
  rw [← hB₁, hAm t] at this
  rw [hTb]
  split_ifs <;> omega

/-- Yun's squarefree factorization: the `j`-th factor has as simple roots exactly the roots of
`f` of multiplicity `j + 1`, and every root of `f` has multiplicity at most the number of
factors. -/
theorem yun_spec {f : DensePoly (K R n)} (hf : Bridge.toPolynomial f ≠ 0) :
    (∀ j (hj : j < (yun f).length), Bridge.toPolynomial (yun f)[j] ≠ 0 ∧
      ∀ t, mult t (Bridge.toPolynomial (yun f)[j]) =
        if mult t (Bridge.toPolynomial f) = j + 1 then 1 else 0) ∧
      ∀ t, mult t (Bridge.toPolynomial f) ≤ (yun f).length := by
  have hA0 : Bridge.toPolynomial (DensePoly.gcd f f.derivative) ≠ 0 := toPolynomial_gcd_ne_zero hf
  obtain ⟨hAm, hB₁, hB₁0, hB₁m⟩ := sqfPart_spec hf
  generalize hTb : Bridge.toPolynomial (f / DensePoly.gcd f f.derivative) = B₁ at hB₁ hB₁0 hB₁m
  obtain ⟨C₁, hC₁⟩ := toPolynomial_gcd_dvd_right f f.derivative
  rw [Bridge.toPolynomial_derivative] at hC₁
  have hTc : Bridge.toPolynomial (f.derivative / DensePoly.gcd f f.derivative) = C₁ := by
    rw [toPolynomial_div hA0 ⟨C₁, by rw [Bridge.toPolynomial_derivative, hC₁]⟩,
      Bridge.toPolynomial_derivative, hC₁, mul_div_cancel_left₀ _ hA0]
  have hid : Bridge.toPolynomial (DensePoly.gcd f f.derivative) * (C₁ - derivative B₁) =
      B₁ * derivative (Bridge.toPolynomial (DensePoly.gcd f f.derivative)) := by
    have := congrArg derivative hB₁
    rw [derivative_mul, hC₁] at this
    linear_combination this
  have hfuel : ∀ t, mult t (Bridge.toPolynomial f) < 1 + f.size := fun t => by
    have h1 := mult_le_natDegree (F := K R n) (p := Bridge.toPolynomial f) t
    rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at h1
    omega
  obtain ⟨h1, h2⟩ := yunLoop_spec (fun t => mult t (Bridge.toPolynomial f)) f.size 1
    (f / DensePoly.gcd f f.derivative)
    (f.derivative / DensePoly.gcd f f.derivative - (f / DensePoly.gcd f f.derivative).derivative)
    (Bridge.toPolynomial (DensePoly.gcd f f.derivative)) (by rw [hTb]; exact hB₁0) hA0
    (fun t => by rw [hTb, hB₁m t]) hAm
    (by rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_derivative, hTc, hTb]; exact hid) hfuel
  unfold yun
  dsimp only
  refine ⟨fun j hj => ?_, fun t => ?_⟩
  · obtain ⟨h3, h4⟩ := h1 j hj
    exact ⟨h3, fun t => by rw [h4 t, add_comm 1 j]⟩
  · have := h2 t
    omega

end Yun

end SympyProofs.Calculus.RischExpLog
