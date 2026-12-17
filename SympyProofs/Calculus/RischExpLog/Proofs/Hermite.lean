module

public import SympyProofs.Calculus.RischExpLog.Programs.Integrate
public import SympyProofs.Calculus.RischExpLog.Proofs.Model
public import SympyProofs.Calculus.RischExpLog.Proofs.Normal
public import SympyProofs.Calculus.RischExpLog.Proofs.Step
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect

/-! Squarefree factorization and Hermite reduction are correct and never fail in an admissible
tower. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-! Yun's squarefree factorization is correct over a field of characteristic `0`.

* Root multiplicities are taken over an algebraic closure: `mult t p` is the multiplicity of `t`
  as a root of `p`. Divisibility, coprimality, squarefreeness and the gcd are read through them,
  and `min (mult t p) (mult t p′) = mult t p − 1`.
* At stage `k`, Yun's loop has a `b` whose roots are the roots of `f` of multiplicity at least
  `k`, each simple, and a `d` with `P d = b P′` for a `P` whose roots are those of `f` with
  multiplicity lowered by `k`. Then `gcd(b, d)` has as simple roots exactly the roots of `f` of
  multiplicity `k`, and the stage `k + 1` holds with `P / (b / gcd(b, d))`. -/

section SquarefreePart

open HexPolyTheory (natDegree_toPolynomial toPolynomial toPolynomial_derivative toPolynomial_sub
  toPolynomial_zero)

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

theorem toPolynomial_ne_zero {p : DensePoly F} : toPolynomial p ≠ 0 ↔ p ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, toPolynomial_zero]),
    fun h h0 => h (Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm))⟩

theorem toPolynomial_div {p q : DensePoly F} (hq : toPolynomial q ≠ 0)
    (h : toPolynomial q ∣ toPolynomial p) :
    toPolynomial (p / q) = toPolynomial p / toPolynomial q :=
  Bridge.toPolynomial_div_of_dvd (toPolynomial_ne_zero.mp hq) h

theorem size_le_one_iff {p : DensePoly F} :
    p.size ≤ 1 ↔ (toPolynomial p).natDegree = 0 := by
  rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
  omega

theorem toPolynomial_gcd_dvd_left (p q : DensePoly F) :
    toPolynomial (gcdMonic p q) ∣ toPolynomial p :=
  toPolynomial_gcdMonic_dvd_left p q

theorem toPolynomial_gcd_dvd_right (p q : DensePoly F) :
    toPolynomial (gcdMonic p q) ∣ toPolynomial q :=
  toPolynomial_gcdMonic_dvd_right p q

theorem toPolynomial_gcd_ne_zero {p q : DensePoly F} (hp : toPolynomial p ≠ 0) :
    toPolynomial (gcdMonic p q) ≠ 0 := fun h0 =>
  hp (zero_dvd_iff.mp (h0 ▸ toPolynomial_gcd_dvd_left p q))

theorem mult_toPolynomial_gcd {p q : DensePoly F} (hp : toPolynomial p ≠ 0)
    (hq : toPolynomial q ≠ 0) (t : AlgebraicClosure F) :
    mult t (toPolynomial (gcdMonic p q)) =
      min (mult t (toPolynomial p)) (mult t (toPolynomial q)) := by
  rw [mult_eq_of_associated (toPolynomial_gcdMonic_associated p q), mult_gcd hp hq]

theorem mult_toPolynomial_gcd_zero {p q : DensePoly F} (hq : toPolynomial q = 0)
    (t : AlgebraicClosure F) :
    mult t (toPolynomial (gcdMonic p q)) = mult t (toPolynomial p) := by
  rw [mult_eq_of_associated (toPolynomial_gcdMonic_associated p q), hq,
    EuclideanDomain.gcd_zero_right]

end Dense

section Yun

variable {n : ℕ}

open Hex

/-- The invariant of Yun's loop at stage `k`, for the multiplicities `M` of its input. -/
theorem yunLoop_spec (M : AlgebraicClosure (K n) → ℕ) :
    ∀ (fuel k : ℕ) (b d : DensePoly (K n)) (P : (K n)[X]),
      toPolynomial b ≠ 0 → P ≠ 0 →
      (∀ t, mult t (toPolynomial b) = if k ≤ M t then 1 else 0) →
      (∀ t, mult t P = M t - k) →
      P * toPolynomial d = toPolynomial b * derivative P →
      (∀ t, M t < k + fuel) →
      (∀ j (hj : j < (yunLoop fuel b d).length),
        toPolynomial (yunLoop fuel b d)[j] ≠ 0 ∧
          ∀ t, mult t (toPolynomial (yunLoop fuel b d)[j]) =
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
      have hG0 : toPolynomial (gcdMonic b d) ≠ 0 := toPolynomial_gcd_ne_zero hb
      -- the gcd has as simple roots the roots of multiplicity `k`
      have hGm : ∀ t, mult t (toPolynomial (gcdMonic b d)) =
          if M t = k then 1 else 0 := by
        intro t
        by_cases hD0 : toPolynomial d = 0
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
      have hTb' : toPolynomial (b / gcdMonic b d) = B₁ := by
        rw [toPolynomial_div hG0 ⟨B₁, hB₁⟩, hB₁, mul_div_cancel_left₀ _ hG0]
      have hTc : toPolynomial (d / gcdMonic b d) = C₁ := by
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
        have h1 : toPolynomial (gcdMonic b d) * (P * C₁) =
            toPolynomial (gcdMonic b d) * (B₁ * derivative P) := by
          rw [hC₁, hB₁] at hPd
          linear_combination hPd
        have h2 := mul_left_cancel₀ hG0 h1
        rw [hP', derivative_mul] at h2
        have h3 : B₁ * (P' * C₁) = B₁ * (derivative B₁ * P' + B₁ * derivative P') := by
          linear_combination h2
        linear_combination mul_left_cancel₀ hB₁0 h3
      obtain ⟨hIH1, hIH2⟩ := ih (k + 1) (b / gcdMonic b d)
        (d / gcdMonic b d - (b / gcdMonic b d).derivative) P'
        (by rw [hTb']; exact hB₁0) hP'0 (fun t => by rw [hTb', hB₁m t]) hP'm
        (by rw [toPolynomial_sub, toPolynomial_derivative, hTc, hTb']; exact hid)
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
theorem sqfPart_spec {f : DensePoly (K n)} (hf : toPolynomial f ≠ 0) :
    (∀ t, mult t (toPolynomial (gcdMonic f f.derivative)) =
      mult t (toPolynomial f) - 1) ∧
      toPolynomial f = toPolynomial (gcdMonic f f.derivative) *
        toPolynomial (f / gcdMonic f f.derivative) ∧
      toPolynomial (f / gcdMonic f f.derivative) ≠ 0 ∧
      ∀ t, mult t (toPolynomial (f / gcdMonic f f.derivative)) =
        if 1 ≤ mult t (toPolynomial f) then 1 else 0 := by
  have hA0 : toPolynomial (gcdMonic f f.derivative) ≠ 0 := toPolynomial_gcd_ne_zero hf
  have hAm : ∀ t, mult t (toPolynomial (gcdMonic f f.derivative)) =
      mult t (toPolynomial f) - 1 := by
    intro t
    by_cases h' : derivative (toPolynomial f) = 0
    · rw [mult_toPolynomial_gcd_zero (by rw [toPolynomial_derivative]; exact h'),
        mult_eq_zero_of_natDegree_eq_zero (derivative_eq_zero.mp h')]
    · rw [mult_toPolynomial_gcd hf (by rwa [toPolynomial_derivative]),
        toPolynomial_derivative, mult_derivative_min]
  obtain ⟨B₁, hB₁⟩ := toPolynomial_gcd_dvd_left f f.derivative
  have hTb : toPolynomial (f / gcdMonic f f.derivative) = B₁ := by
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
theorem yun_spec {f : DensePoly (K n)} (hf : toPolynomial f ≠ 0) :
    (∀ j (hj : j < (yun f).length), toPolynomial (yun f)[j] ≠ 0 ∧
      ∀ t, mult t (toPolynomial (yun f)[j]) =
        if mult t (toPolynomial f) = j + 1 then 1 else 0) ∧
      ∀ t, mult t (toPolynomial f) ≤ (yun f).length := by
  have hA0 : toPolynomial (gcdMonic f f.derivative) ≠ 0 := toPolynomial_gcd_ne_zero hf
  obtain ⟨hAm, hB₁, hB₁0, hB₁m⟩ := sqfPart_spec hf
  generalize hTb : toPolynomial (f / gcdMonic f f.derivative) = B₁ at hB₁ hB₁0 hB₁m
  obtain ⟨C₁, hC₁⟩ := toPolynomial_gcd_dvd_right f f.derivative
  rw [toPolynomial_derivative] at hC₁
  have hTc : toPolynomial (f.derivative / gcdMonic f f.derivative) = C₁ := by
    rw [toPolynomial_div hA0 ⟨C₁, by rw [toPolynomial_derivative, hC₁]⟩,
      toPolynomial_derivative, hC₁, mul_div_cancel_left₀ _ hA0]
  have hid : toPolynomial (gcdMonic f f.derivative) * (C₁ - derivative B₁) =
      B₁ * derivative (toPolynomial (gcdMonic f f.derivative)) := by
    have := congrArg derivative hB₁
    rw [derivative_mul, hC₁] at this
    linear_combination this
  have hfuel : ∀ t, mult t (toPolynomial f) < 1 + f.size := fun t => by
    have h1 := mult_le_natDegree (F := K n) (p := toPolynomial f) t
    rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at h1
    omega
  obtain ⟨h1, h2⟩ := yunLoop_spec (fun t => mult t (toPolynomial f)) f.size 1
    (f / gcdMonic f f.derivative)
    (f.derivative / gcdMonic f f.derivative - (f / gcdMonic f f.derivative).derivative)
    (toPolynomial (gcdMonic f f.derivative)) (by rw [hTb]; exact hB₁0) hA0
    (fun t => by rw [hTb, hB₁m t]) hAm
    (by rw [toPolynomial_sub, toPolynomial_derivative, hTc, hTb]; exact hid) hfuel
  unfold yun
  dsimp only
  refine ⟨fun j hj => ?_, fun t => ?_⟩
  · obtain ⟨h3, h4⟩ := h1 j hj
    exact ⟨h3, fun t => by rw [h4 t, add_comm 1 j]⟩
  · have := h2 t
    omega

end Yun

end SquarefreePart

/-! Hermite reduction is sound: whenever `hermiteReduce` gives a result,
`f = D g + num / den + poly + special / θᵏ`, with `den` squarefree and normal and
`deg num < deg den`. Each step is an identity in `K (nc + (n + 1))`, through `evalGen` and
`der_evalGen`.

It is complete: when every squarefree normal polynomial is coprime to its derivative, every check
passes. Yun's factors give the multiplicities of the denominator, and the factor of multiplicity
`i` divides it `i` times and is coprime to the rest. In an admissible tower the step adds no
constants, and `Proofs/Normal` gives the coprimality in the model. -/

section HermitePart

open HexPolyTheory (coeff_toPolynomial natDegree_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_derivative toPolynomial_dvd toPolynomial_mod toPolynomial_monomial
  toPolynomial_mul toPolynomial_one toPolynomial_scale toPolynomial_sub toPolynomial_zero)

open Hex Polynomial

variable {nc n : ℕ}

namespace K

theorem evalGen_polyPow (v : DensePoly (K (nc + n))) (i : ℕ) :
    evalGen (polyPow v i) = evalGen v ^ i := by
  induction i with
  | zero => rw [polyPow, pow_zero, evalGen_one]
  | succ i ih => rw [polyPow, evalGen_mul, ih, pow_succ]

theorem lift_natCast (j : ℕ) : lift (j : K (nc + n)) = (j : K (nc + (n + 1)))
    := map_natCast liftHom j

end K

/-- The Bézout coefficient `b` of `solveBezout` is reduced modulo `q`. -/
theorem solveBezout_fst_degree {p q r b c : DensePoly (K (nc + n))}
    (h : solveBezout p q r = some (b, c)) (hq : toPolynomial q ≠ 0) :
    (toPolynomial b).degree < (toPolynomial q).degree := by
  obtain ⟨u, -, hbc⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := congrArg Prod.fst hbc
  rw [toPolynomial_mod]
  exact degree_mod_lt _ hq

/-- The Bézout step: `q` divides `r − b p` for `b = u r mod q` and `u` the inverse of `p`
modulo `q`. -/
theorem solveBezout_spec {p q r b c : DensePoly (K (nc + n))}
    (h : solveBezout p q r = some (b, c)) : b * p + c * q = r := by
  obtain ⟨u, hu, hbc⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
  obtain ⟨t, ht⟩ := invMod_spec hu
  have hm := EuclideanDomain.mod_add_div (toPolynomial u * toPolynomial r) (toPolynomial q)
  have hdvd : toPolynomial q ∣ toPolynomial (r - (u * r) % q * p) := by
    rw [toPolynomial_sub, toPolynomial_mul, toPolynomial_mod, toPolynomial_mul]
    exact ⟨toPolynomial u * toPolynomial r / toPolynomial q * toPolynomial p -
      t * toPolynomial r, by linear_combination (-toPolynomial p) * hm - toPolynomial r * ht⟩
  have hspec := congrArg toPolynomial
    (Hex.DensePoly.DivModLaws.divMod_spec (r - (u * r) % q * p) q)
  have hrem : toPolynomial (DensePoly.divMod (r - (u * r) % q * p) q).2 = 0 := by
    change toPolynomial ((r - (u * r) % q * p) % q) = 0
    rw [toPolynomial_mod, EuclideanDomain.mod_eq_zero.mpr hdvd]
  rw [toPolynomial_add, toPolynomial_mul, hrem, add_zero] at hspec
  apply Bridge.toPolynomial_injective
  rw [toPolynomial_add, toPolynomial_mul, toPolynomial_mul]
  change _ + toPolynomial (DensePoly.divMod (r - (u * r) % q * p) q).1 * _ = _
  rw [hspec, toPolynomial_sub, toPolynomial_mul]
  ring

/-- A nonzero polynomial of size at most `1` is a unit. -/
theorem isUnit_of_size_le_one {P : DensePoly (K (nc + n))} (hP : toPolynomial P ≠ 0)
    (h : P.size ≤ 1) : IsUnit (toPolynomial P) := by
  have hdeg := size_le_one_iff.mp h
  rw [eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
  exact isUnit_C.mpr (Ne.isUnit fun h0 => hP (by rw [h0, C_0]))

theorem coprime_spec {p q : DensePoly (K (nc + n))} (h : coprime p q = true) :
    IsCoprime (toPolynomial p) (toPolynomial q) := by
  have hs : (gcdMonic p q).size = 1 := beq_iff_eq.mp h
  have h0 : toPolynomial (gcdMonic p q) ≠ 0 := toPolynomial_ne_zero.mpr fun h0 => by simp [h0] at hs
  exact EuclideanDomain.gcd_isUnit_iff.mp
    ((toPolynomial_gcdMonic_associated p q).isUnit_iff.mp (isUnit_of_size_le_one h0 hs.le))

section Reduction

variable [AlphaFits pα nc] (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

/-- One Hermite step: `a / (u vʲ⁺²) = D (b / vʲ⁺¹) + a' / (u vʲ⁺¹)`. -/
theorem hermiteStep_spec {u v a b a' : DensePoly (K (nc + n))} {j : ℕ}
    (h : hermiteStep w m u v a (j + 1) = some (b, a'))
    (hu : K.evalGen u ≠ 0) (hv : K.evalGen v ≠ 0) :
    K.evalGen a / (K.evalGen u * K.evalGen v ^ (j + 2)) =
      K.der (m.tower w) (K.evalGen b / K.evalGen v ^ (j + 1)) +
        K.evalGen a' / (K.evalGen u * K.evalGen v ^ (j + 1)) := by
  unfold hermiteStep at h
  split at h
  · exact absurd h (by simp)
  · rename_i b₀ c₀ hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e := congrArg K.evalGen (solveBezout_spec hs)
    have hl : K.lift ((-((j + 1 : ℕ) : K (nc + n)))⁻¹) =
        (-((j + 1 : ℕ) : K (nc + (n + 1))))⁻¹ := by
      rw [← K.liftHom_apply, map_inv₀, map_neg, map_natCast]
    rw [K.evalGen_add, K.evalGen_mul, K.evalGen_mul, K.evalGen_mul, K.evalGen_scale, hl] at e
    have hj : ((j + 1 : ℕ) : K (nc + (n + 1))) ≠ 0 := K.natCast_ne_zero (Nat.succ_ne_zero j)
    have hA : K.evalGen a = -((j + 1 : ℕ) : K (nc + (n + 1))) *
        (K.evalGen b₀ * (K.evalGen u * K.evalGen (polyD w m v)) + K.evalGen c₀ * K.evalGen v) := by
      rw [e]
      field_simp
    have hdiv := der_div (K.derivation (m.tower w)) (K.evalGen b₀) (K.evalGen v ^ (j + 1))
    simp only [K.derivation_apply] at hdiv
    have hpow : K.der (m.tower w) (K.evalGen v ^ (j + 1)) =
        ((j + 1 : ℕ) : K (nc + (n + 1))) * K.evalGen v ^ j * K.evalGen (polyD w m v) := by
      rw [← K.derivation_apply, Derivation.leibniz_pow, K.derivation_apply, K.der_evalGen,
        nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, mul_assoc]
    rw [hdiv, hpow, K.der_evalGen, K.evalGen_sub, K.evalGen_neg, K.evalGen_scale,
      K.evalGen_mul, K.lift_natCast, hA]
    field_simp
    ring

/-- The Hermite steps for one factor keep `D g + a / (u vʲ⁺¹)`, down to multiplicity `1`. -/
theorem hermiteInner_spec {u v : DensePoly (K (nc + n))} (hu : K.evalGen u ≠ 0)
    (hv : K.evalGen v ≠ 0) : ∀ (j : ℕ) (g : K (nc + (n + 1))) (a : DensePoly (K (nc + n)))
      (g' : K (nc + (n + 1))) (a' : DensePoly (K (nc + n))),
      hermiteInner w m u v j g a = some (g', a') →
        K.der (m.tower w) g + K.evalGen a / (K.evalGen u * K.evalGen v ^ (j + 1)) =
          K.der (m.tower w) g' + K.evalGen a' / (K.evalGen u * K.evalGen v) := by
  intro j
  induction j with
  | zero =>
    intro g a g' a' h
    simp only [hermiteInner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [zero_add, pow_one]
  | succ j ih =>
    intro g a g' a' h
    unfold hermiteInner at h
    split at h
    · exact absurd h (by simp)
    · rename_i b a₁ hs
      rw [hermiteStep_spec w m hs hu hv, ← add_assoc, ← K.der_add, ← ih _ _ _ _ h, K.join,
        K.evalGen_polyPow]

/-- The Hermite steps over all factors keep `D g + a / d`, with `d` nonzero. -/
theorem hermiteOuter_spec : ∀ (vs : List (DensePoly (K (nc + n)))) (i : ℕ)
    (g : K (nc + (n + 1)))
    (a d : DensePoly (K (nc + n))) (g' : K (nc + (n + 1))) (a' d' : DensePoly (K (nc + n))),
    hermiteOuter w m vs i g a d = some (g', a', d') → K.evalGen d ≠ 0 →
      K.der (m.tower w) g + K.evalGen a / K.evalGen d =
        K.der (m.tower w) g' + K.evalGen a' / K.evalGen d' ∧ K.evalGen d' ≠ 0 := by
  intro vs
  induction vs with
  | nil =>
    intro i g a d g' a' d' h hd
    simp only [hermiteOuter, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, hd⟩
  | cons v vs ih =>
    intro i g a d g' a' d' h hd
    unfold hermiteOuter at h
    split at h
    · exact ih _ _ _ _ _ _ _ h hd
    · rename_i hi
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hi
      dsimp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i hud
        have hud : d / polyPow v i * polyPow v i = d := by simpa using hud
        split at h
        · exact absurd h (by simp)
        · rename_i g₁ a₁ hin
          have hD : K.evalGen d = K.evalGen (d / polyPow v i) * K.evalGen v ^ i := by
            rw [← K.evalGen_polyPow, ← K.evalGen_mul, hud]
          have hu : K.evalGen (d / polyPow v i) ≠ 0 := fun h0 => hd (by rw [hD, h0, zero_mul])
          have hv : K.evalGen v ≠ 0 := fun h0 => hd (by
            rw [hD, h0, zero_pow (by omega), mul_zero])
          have hi' : i - 1 + 1 = i := by omega
          have inner := hermiteInner_spec w m hu hv (i - 1) g a g₁ a₁ hin
          rw [hi'] at inner
          have hd₁ : K.evalGen (d / polyPow v i * v) ≠ 0 := by
            rw [K.evalGen_mul]
            exact mul_ne_zero hu hv
          obtain ⟨e, hd'⟩ := ih _ _ _ _ _ _ _ h hd₁
          refine ⟨?_, hd'⟩
          rw [hD, inner, ← K.evalGen_mul, e]

/-- Hermite reduction of `a / d`: `a / d = D g + a' / d'`, with `d'` nonzero. -/
theorem hermite_spec {a d a' d' : DensePoly (K (nc + n))} {g : K (nc + (n + 1))}
    (h : hermite w m a d = some (g, a', d')) (hd : K.evalGen d ≠ 0) :
    K.evalGen a / K.evalGen d = K.der (m.tower w) g + K.evalGen a' / K.evalGen d' ∧
      K.evalGen d' ≠ 0 := by
  obtain ⟨e, hd'⟩ := hermiteOuter_spec w m _ _ _ _ _ _ _ _ h hd
  rw [K.der_zero, zero_add] at e
  exact ⟨e, hd'⟩

/-- The canonical representation: `N / D = p + s / θᵏ + c / e`, with `e` nonzero. -/
theorem canonicalRep_spec {N D : DensePoly (K (nc + n))} {c : Canonical (nc + n)}
    (h : canonicalRep m N D = some c) :
    K.join N D = K.evalGen c.poly + K.join c.special (DensePoly.monomial c.k 1) +
      K.join c.num c.den ∧ K.evalGen c.den ≠ 0 := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hchk
    obtain ⟨⟨hD, he⟩, hqr⟩ := hchk
    have hDe : K.evalGen D ≠ 0 := fun h0 => hD (K.evalGen_eq_zero.mp h0)
    have hE : K.evalGen (divTheta k D) * K.evalGen (DensePoly.monomial k (1 : K (nc + n))) =
        K.evalGen D := by rw [← K.evalGen_mul, he]
    have hEne : K.evalGen (divTheta k D) ≠ 0 := fun h0 => hDe (by rw [← hE, h0, zero_mul])
    have hTne : K.evalGen (DensePoly.monomial k (1 : K (nc + n))) ≠ 0 := fun h0 =>
      hDe (by rw [← hE, h0, mul_zero])
    have hN : K.evalGen N = K.evalGen (DensePoly.divMod N D).1 * K.evalGen D +
        K.evalGen (DensePoly.divMod N D).2 := by rw [← K.evalGen_mul, ← K.evalGen_add, hqr]
    split at h
    · rename_i hk0
      simp only [Option.some.injEq] at h
      subst h
      have hk0 : k = 0 := by simpa using hk0
      subst hk0
      refine ⟨?_, hEne⟩
      have h1 : K.evalGen (DensePoly.monomial 0 (1 : K (nc + n))) = 1 := by
        rw [K.evalGen_monomial, pow_zero, mul_one, ← K.liftHom_apply, map_one]
      rw [h1, mul_one] at hE
      simp only [K.join]
      rw [hN, K.evalGen_zero, zero_div, add_zero, hE]
      field_simp
    · split at h
      · exact absurd h (by simp)
      · rename_i b c' hs
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, hEne⟩
        have e := congrArg K.evalGen (solveBezout_spec hs)
        rw [K.evalGen_add, K.evalGen_mul, K.evalGen_mul] at e
        simp only [K.join]
        rw [hN, ← e, ← hE]
        field_simp
        ring

end Reduction

/-- Hermite reduction is sound: `f = D g + num / den + poly + special / θᵏ`, where `den` is
nonzero, squarefree and normal, and `deg num < deg den`. -/
theorem hermiteReduce_spec [AlphaFits pα nc] (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))
    {f : K (nc + (n + 1))} {r : HermiteResult (nc + n)} (h : hermiteReduce w m f = some r) :
    f = K.der (m.tower w) r.g + K.join r.num r.den + K.evalGen r.poly +
        K.join r.special (DensePoly.monomial r.k 1) ∧
      r.den ≠ 0 ∧
      IsCoprime (toPolynomial r.den) (toPolynomial r.den).derivative ∧
      IsCoprime (toPolynomial r.den) (toPolynomial (polyD w m r.den)) ∧
      (toPolynomial r.num).degree < (toPolynomial r.den).degree := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · rename_i g a d hh
      split at h
      · rename_i hchk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hd0, hqr⟩, hsimple⟩ := hchk
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        obtain ⟨hcan, hden⟩ := canonicalRep_spec m hc
        obtain ⟨hher, hd'⟩ := hermite_spec w m hh hden
        unfold isSimple at hsimple
        simp only [Bool.and_eq_true] at hsimple
        refine ⟨?_, hd0, ?_, coprime_spec hsimple.2, ?_⟩
        · have ha : K.evalGen a = K.evalGen (DensePoly.divMod a d).1 * K.evalGen d +
              K.evalGen (DensePoly.divMod a d).2 := by
            rw [← K.evalGen_mul, ← K.evalGen_add, hqr]
          conv_lhs => rw [← K.join_split f]
          rw [hcan]
          simp only [K.join] at hher ⊢
          rw [hher, ha, K.evalGen_add]
          field_simp
          ring
        · have := coprime_spec hsimple.1
          rwa [toPolynomial_derivative] at this
        · change (toPolynomial (a % d)).degree < _
          rw [toPolynomial_mod]
          refine Polynomial.degree_mod_lt _ fun h0 => hd0 ?_
          exact Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm)
      · exact absurd h (by simp)

section Completeness

/-- `v` is prime to `θ` when `θ` is hyperexponential: the condition for `v` to be normal. -/
def NormalFor : Monomial (K (nc + n)) → DensePoly (K (nc + n)) → Prop
  | .prim _, _ => True
  | .hexp _, v => v.coeff 0 ≠ 0

theorem toPolynomial_polyPow {N : ℕ} (v : DensePoly (K N)) (i : ℕ) :
    toPolynomial (polyPow v i) = toPolynomial v ^ i := by
  induction i with
  | zero => rw [polyPow, toPolynomial_one, pow_zero]
  | succ i ih => rw [polyPow, toPolynomial_mul, ih, pow_succ]

/-- A polynomial that is a unit has size `1`. -/
theorem size_eq_one_of_isUnit {p : DensePoly (K (nc + n))} (h : IsUnit (toPolynomial p)) :
    p.size = 1 := by
  have hle := size_le_one_iff.mpr (natDegree_eq_zero_of_isUnit h)
  have hpos : p.size ≠ 0 := fun h' => h.ne_zero (by
    rw [(DensePoly.size_eq_zero_iff p).mp h', toPolynomial_zero])
  omega

/-- `coprime` holds for coprime polynomials. -/
theorem coprime_eq_true {p q : DensePoly (K (nc + n))}
    (h : IsCoprime (toPolynomial p) (toPolynomial q)) : coprime p q = true := by
  unfold coprime
  rw [size_eq_one_of_isUnit ((toPolynomial_gcdMonic_associated p q).isUnit_iff.mpr
    (EuclideanDomain.gcd_isUnit_iff.mpr h))]
  rfl

/-- `solveBezout` succeeds for coprime `p` and `q`. -/
theorem solveBezout_isSome {p q : DensePoly (K (nc + n))} (r : DensePoly (K (nc + n)))
    (h : IsCoprime (toPolynomial p) (toPolynomial q)) :
    ∃ b c, solveBezout p q r = some (b, c) := by
  obtain ⟨u, hu⟩ := invMod_isSome h
  exact ⟨_, _, by rw [solveBezout, hu]; rfl⟩

theorem coeff_divTheta (k : ℕ) (D : DensePoly (K (nc + n))) (j : ℕ) :
    (divTheta k D).coeff j = D.coeff (k + j) := by
  unfold divTheta
  rw [DensePoly.coeff_ofCoeffs, ← DensePoly.toArray_getD]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, DensePoly.toArray_size]
  split_ifs with h
  · rfl
  · rw [Array.getElem?_eq_none (by simp; omega)]

/-- The order of `θ` in a nonzero `D`: the lowest nonzero coefficient. -/
theorem ordTheta_spec {D : DensePoly (K (nc + n))} (hD : D ≠ 0) :
    D.coeff (ordTheta D) ≠ 0 ∧ ∀ i < ordTheta D, D.coeff i = 0 := by
  have hpos : 0 < D.size := by
    by_contra h0
    exact hD ((DensePoly.size_eq_zero_iff D).mp (by omega))
  have hlast : D.coeff (D.size - 1) ≠ 0 := DensePoly.coeff_last_ne_zero_of_pos_size D hpos
  unfold ordTheta
  cases hfind : (List.range D.size).find? (fun i => D.coeff i != 0) with
  | none =>
    rw [List.find?_range_eq_none] at hfind
    exact absurd (hfind (D.size - 1) (by omega)) (by simpa using hlast)
  | some i =>
    rw [List.find?_range_eq_some] at hfind
    obtain ⟨hi, -, hlt⟩ := hfind
    simp only [Option.getD_some]
    exact ⟨by simpa using hi, fun j hj => by simpa using hlt j hj⟩

theorem divTheta_mul_monomial {k : ℕ} {D : DensePoly (K (nc + n))} (h : ∀ i < k, D.coeff i = 0) :
    divTheta k D * DensePoly.monomial k 1 = D := by
  apply Bridge.toPolynomial_injective
  ext i
  rw [toPolynomial_mul, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
    one_mul, coeff_mul_X_pow', coeff_toPolynomial, coeff_toPolynomial]
  split_ifs with hki
  · rw [coeff_divTheta, Nat.add_sub_cancel' hki]
  · exact (h i (by omega)).symm

theorem specialOrder_low (m : Monomial (K (nc + n))) {D : DensePoly (K (nc + n))} (hD : D ≠ 0) :
    ∀ i < specialOrder m D, D.coeff i = 0 := by
  cases m with
  | prim w => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | hexp w => exact (ordTheta_spec hD).2

/-- The normal part of a nonzero denominator is nonzero and normal. -/
theorem normalPart_spec (m : Monomial (K (nc + n))) {D : DensePoly (K (nc + n))} (hD : D ≠ 0) :
    toPolynomial (divTheta (specialOrder m D) D) ≠ 0 ∧
      NormalFor m (divTheta (specialOrder m D) D) := by
  refine ⟨fun h0 => hD ?_, ?_⟩
  · rw [← divTheta_mul_monomial (specialOrder_low m hD),
      Bridge.toPolynomial_injective (h0.trans toPolynomial_zero.symm), DensePoly.zero_mul]
  · cases m with
    | prim w => trivial
    | hexp w =>
      change (divTheta (ordTheta D) D).coeff 0 ≠ 0
      rw [coeff_divTheta, add_zero]
      exact (ordTheta_spec hD).1

/-- The canonical representation exists for a nonzero denominator, with the normal part as its
denominator. -/
theorem canonicalRep_isSome (m : Monomial (K (nc + n))) (N : DensePoly (K (nc + n)))
    {D : DensePoly (K (nc + n))} (hD : D ≠ 0) :
    ∃ c, canonicalRep m N D = some c ∧ c.den = divTheta (specialOrder m D) D := by
  have he := divTheta_mul_monomial (specialOrder_low m hD)
  obtain ⟨he0, hen⟩ := normalPart_spec m hD
  unfold canonicalRep
  dsimp only
  split
  · rename_i hbad
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
    exfalso
    rcases hbad with (h | h) | h
    · exact hD h
    · exact h he
    · exact h (Hex.DensePoly.DivModLaws.divMod_spec N D)
  · split
    · exact ⟨_, rfl, rfl⟩
    · rename_i hk
      have hk : specialOrder m D ≠ 0 := by simpa using hk
      have hcop : IsCoprime (toPolynomial (divTheta (specialOrder m D) D))
          (toPolynomial (DensePoly.monomial (specialOrder m D) (1 : K (nc + n)))) := by
        rw [toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul]
        refine IsCoprime.pow_right (IsCoprime.symm ((irreducible_X.coprime_iff_not_dvd).mpr ?_))
        rw [X_dvd_iff, coeff_toPolynomial]
        cases m with
        | prim w => exact absurd rfl hk
        | hexp w => exact hen
      obtain ⟨b, c, hs⟩ := solveBezout_isSome (DensePoly.divMod N D).2 hcop
      rw [hs]
      exact ⟨_, rfl, rfl⟩

/-- `0` is a root of `p` exactly when its constant coefficient is `0`. -/
theorem mult_zero_eq_zero_iff {p : DensePoly (K (nc + n))} (hp : toPolynomial p ≠ 0) :
    mult 0 (toPolynomial p) = 0 ↔ p.coeff 0 ≠ 0 := by
  have hmap := Polynomial.map_ne_zero (f := algebraMap (K (nc + n))
      (AlgebraicClosure (K (nc + n)))) hp
  have key : ((toPolynomial p).map
      (algebraMap (K (nc + n)) (AlgebraicClosure (K (nc + n))))).IsRoot 0 ↔ p.coeff 0 = 0 := by
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, map_eq_zero, coeff_toPolynomial]
  unfold mult
  rw [ne_eq, ← key, ← rootMultiplicity_pos hmap]
  omega

theorem normalFor_of_mult_le (m : Monomial (K (nc + n))) {e v : DensePoly (K (nc + n))}
    (hn : NormalFor m e) (he : toPolynomial e ≠ 0) (hv : toPolynomial v ≠ 0)
    (h : ∀ t, mult t (toPolynomial v) ≤ mult t (toPolynomial e)) :
    NormalFor m v := by
  cases m with
  | prim w₀ => trivial
  | hexp w₀ =>
    have he0 := (mult_zero_eq_zero_iff he).mpr hn
    exact (mult_zero_eq_zero_iff hv).mp (Nat.eq_zero_of_le_zero (he0 ▸ h 0))

variable (w : Fin n → K (nc + n)) (m : Monomial (K (nc + n)))

/-- `hermiteInner` succeeds when `u D v` and `v` are coprime. -/
theorem hermiteInner_isSome {u v : DensePoly (K (nc + n))}
    (hcop : IsCoprime (toPolynomial (u * polyD w m v)) (toPolynomial v)) :
    ∀ (j : ℕ) (g : K (nc + (n + 1))) (a : DensePoly (K (nc + n))),
      ∃ g' a', hermiteInner w m u v j g a = some (g', a') := by
  intro j
  induction j with
  | zero => exact fun g a => ⟨g, a, rfl⟩
  | succ j ih =>
    intro g a
    obtain ⟨b, c, hs⟩ := solveBezout_isSome (DensePoly.scale (-((j + 1 : ℕ) : K (nc + n)))⁻¹ a)
        hcop
    simp only [hermiteInner, hermiteStep, hs]
    exact ih _ _

/-- For a primitive `θ` the canonical representation has no special part. -/
theorem canonicalRep_k_prim {w₀ : K (nc + n)} {N D : DensePoly (K (nc + n))}
    {c : Canonical (nc + n)}
    (h : canonicalRep (.prim w₀) N D = some c) : c.k = 0 := by
  unfold canonicalRep at h
  simp only [specialOrder, beq_self_eq_true, ↓reduceIte] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  rw [← h]

/-- The special part of the canonical representation has degree below `k`. -/
theorem canonicalRep_special_size {N D : DensePoly (K (nc + n))} {c : Canonical (nc + n)}
    (h : canonicalRep m N D = some c) : c.special.size ≤ c.k := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · simp only [Option.some.injEq] at h
      rw [← h]
      simp
    · split at h
      · exact absurd h (by simp)
      · rename_i hk0 b c' hs
        simp only [Option.some.injEq] at h
        rw [← h]
        dsimp only
        have hq : toPolynomial (DensePoly.monomial k (1 : K (nc + n))) ≠ 0 := by
          rw [toPolynomial_monomial]
          exact fun h0 => one_ne_zero ((monomial_eq_zero_iff (1 : K (nc + n)) k).mp h0)
        have hdeg := solveBezout_fst_degree hs hq
        rw [toPolynomial_monomial, degree_monomial _ one_ne_zero] at hdeg
        by_cases hb : b = 0
        · rw [hb]
          simp
        · have hb0 : toPolynomial b ≠ 0 := toPolynomial_ne_zero.mpr hb
          have hnat := (natDegree_lt_iff_degree_lt hb0).mpr hdeg
          rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at hnat
          have hpos : 0 < b.size := Nat.pos_of_ne_zero fun h0 =>
            hb ((DensePoly.size_eq_zero_iff b).mp h0)
          omega

/-- The normal part `c / e` of the canonical representation is a proper fraction. -/
theorem canonicalRep_num_degree {N D : DensePoly (K (nc + n))} {c : Canonical (nc + n)}
    (h : canonicalRep m N D = some c) :
    (toPolynomial c.num).degree < (toPolynomial c.den).degree := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hchk
    obtain ⟨⟨hD, he⟩, -⟩ := hchk
    have hTD : toPolynomial D ≠ 0 := toPolynomial_ne_zero.mpr hD
    have hT : toPolynomial D = toPolynomial (divTheta k D) * X ^ k := by
      conv_lhs => rw [← he]
      rw [toPolynomial_mul, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
        one_mul]
    have hr : (toPolynomial (DensePoly.divMod N D).2).degree <
        (toPolynomial D).degree := by
      change (toPolynomial (N % D)).degree < _
      rw [toPolynomial_mod]
      exact degree_mod_lt _ hTD
    have hE : toPolynomial (divTheta k D) ≠ 0 := fun h0 => hTD (by rw [hT, h0, zero_mul])
    split at h
    · rename_i hk0
      simp only [Option.some.injEq] at h
      subst h
      have hk0 : k = 0 := by simpa using hk0
      subst hk0
      rw [hT, pow_zero, mul_one] at hr
      exact hr
    · split at h
      · exact absurd h (by simp)
      · rename_i b c' hs
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        have hq : toPolynomial (DensePoly.monomial k (1 : K (nc + n))) ≠ 0 := by
          rw [toPolynomial_monomial]
          exact fun h0 => one_ne_zero ((monomial_eq_zero_iff (1 : K (nc + n)) k).mp h0)
        have hb := solveBezout_fst_degree hs hq
        rw [toPolynomial_monomial, degree_monomial _ one_ne_zero] at hb
        have hbez := congrArg toPolynomial (solveBezout_spec hs)
        rw [toPolynomial_add, toPolynomial_mul, toPolynomial_mul,
          toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul] at hbez
        set E := toPolynomial (divTheta k D)
        set B := toPolynomial b
        set Cc := toPolynomial c'
        have hEbot : E.degree ≠ ⊥ := degree_ne_bot.mpr hE
        have hrE : (toPolynomial (DensePoly.divMod N D).2).degree < E.degree + k := by
          rw [hT, degree_mul, degree_X_pow] at hr
          exact hr
        have hBE : (B * E).degree < E.degree + k := by
          rw [degree_mul, add_comm]
          exact WithBot.add_lt_add_left hEbot hb
        have hCX : Cc * X ^ k = toPolynomial (DensePoly.divMod N D).2 - B * E := by
          rw [← hbez]
          ring
        by_contra hge
        replace hge := not_lt.mp hge
        have hlt : (Cc * X ^ k).degree < E.degree + k := by
          rw [hCX]
          exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hrE hBE)
        rw [degree_mul, degree_X_pow] at hlt
        exact absurd (lt_of_le_of_lt (add_le_add hge le_rfl) hlt) (lt_irrefl _)

/-- The Hermite steps over Yun's factors succeed, and leave a denominator whose roots are those of
the original one, each simple. At index `i`, the denominator `d` has the roots of multiplicity
at least `i` unchanged and the others simple. -/
theorem hermiteOuter_isSome
    (hnormal : ∀ v : DensePoly (K (nc + n)), toPolynomial v ≠ 0 →
      Squarefree (toPolynomial v) → NormalFor m v →
        IsCoprime (toPolynomial v) (toPolynomial (polyD w m v)))
    {e : DensePoly (K (nc + n))} (he : toPolynomial e ≠ 0) (hen : NormalFor m e) :
    ∀ (vs : List (DensePoly (K (nc + n)))) (i : ℕ) (g : K (nc + (n + 1)))
        (a d : DensePoly (K (nc + n))),
      1 ≤ i →
      (∀ j (hj : j < vs.length), toPolynomial vs[j] ≠ 0 ∧
        ∀ t, mult t (toPolynomial vs[j]) =
          if mult t (toPolynomial e) = i + j then 1 else 0) →
      (∀ t, mult t (toPolynomial e) < i + vs.length) →
      toPolynomial d ≠ 0 →
      (∀ t, mult t (toPolynomial d) = if i ≤ mult t (toPolynomial e)
        then mult t (toPolynomial e) else min (mult t (toPolynomial e)) 1) →
      ∃ g' a' d', hermiteOuter w m vs i g a d = some (g', a', d') ∧
        toPolynomial d' ≠ 0 ∧
        ∀ t, mult t (toPolynomial d') = min (mult t (toPolynomial e)) 1 := by
  intro vs
  induction vs with
  | nil =>
    intro i g a d _ _ hlen hd hdm
    refine ⟨g, a, d, rfl, hd, fun t => ?_⟩
    have := hlen t
    rw [hdm t]
    simp only [List.length_nil, add_zero] at this
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  | cons v vs ih =>
    intro i g a d hi hvs hlen hd hdm
    have hvs' : ∀ j (hj : j < vs.length), toPolynomial vs[j] ≠ 0 ∧
        ∀ t, mult t (toPolynomial vs[j]) =
          if mult t (toPolynomial e) = (i + 1) + j then 1 else 0 := by
      intro j hj
      obtain ⟨h1, h2⟩ := hvs (j + 1) (by simpa using hj)
      refine ⟨by simpa using h1, fun t => ?_⟩
      have := h2 t
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have hlen' : ∀ t, mult t (toPolynomial e) < (i + 1) + vs.length := fun t => by
      have := hlen t
      simp only [List.length_cons] at this
      omega
    obtain ⟨hv0, hvm⟩ := hvs 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hv0 hvm
    unfold hermiteOuter
    by_cases hskip : (i ≤ 1 || v.size ≤ 1) = true
    · rw [ite_eq_left hskip]
      refine ih (i + 1) g a d (by omega) hvs' hlen' hd fun t => ?_
      have hvt := hvm t
      rw [hdm t]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      by_cases hti : mult t (toPolynomial e) = i
      · rcases hskip with hskip | hskip
        · split_ifs <;> omega
        · exfalso
          rw [mult_eq_zero_of_natDegree_eq_zero (size_le_one_iff.mp hskip), ite_eq_left hti] at hvt
          exact absurd hvt (by norm_num)
      · split_ifs <;> omega
    · rw [ite_eq_right hskip]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
      obtain ⟨hi2, -⟩ := hskip
      have hpow0 : toPolynomial (polyPow v i) ≠ 0 := by
        rw [toPolynomial_polyPow]
        exact pow_ne_zero _ hv0
      obtain ⟨U, hU⟩ : toPolynomial (polyPow v i) ∣ toPolynomial d := by
        rw [toPolynomial_polyPow]
        refine (dvd_iff_mult_le (pow_ne_zero _ hv0) hd).mpr fun t => ?_
        rw [mult_pow hv0, hvm t, hdm t]
        split_ifs <;> omega
      have hTu : toPolynomial (d / polyPow v i) = U := by
        rw [toPolynomial_div hpow0 ⟨U, hU⟩, hU, mul_div_cancel_left₀ _ hpow0]
      have hU0 : U ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hU
        exact hd hU
      have hcheck : (d / polyPow v i * polyPow v i != d) = false := by
        rw [bne_eq_false_iff_eq]
        apply Bridge.toPolynomial_injective
        rw [toPolynomial_mul, hTu, hU, mul_comm]
      simp only [hcheck, Bool.false_eq_true, ↓reduceIte]
      have hUm : ∀ t, mult t U = mult t (toPolynomial d) -
          i * (if mult t (toPolynomial e) = i then 1 else 0) := by
        intro t
        have := mult_mul hpow0 hU0 t
        rw [← hU, toPolynomial_polyPow, mult_pow hv0, hvm t] at this
        omega
      have hcopu : IsCoprime U (toPolynomial v) := by
        rw [isCoprime_iff_mult hU0 hv0]
        intro t
        rw [hUm t, hvm t, hdm t]
        split_ifs <;> omega
      have hsq : Squarefree (toPolynomial v) :=
        (squarefree_iff_mult hv0).mpr fun t => by rw [hvm t]; split_ifs <;> omega
      have hnv : NormalFor m v := normalFor_of_mult_le m hen he hv0 fun t => by
        rw [hvm t]
        split_ifs <;> omega
      have hcop : IsCoprime (toPolynomial (d / polyPow v i * polyD w m v))
          (toPolynomial v) := by
        rw [toPolynomial_mul, hTu]
        exact hcopu.mul_left (hnormal v hv0 hsq hnv).symm
      obtain ⟨g₁, a₁, hin⟩ := hermiteInner_isSome w m hcop (i - 1) g a
      simp only [hin]
      refine ih (i + 1) g₁ a₁ _ (by omega) hvs' hlen' ?_ fun t => ?_
      · rw [toPolynomial_mul, hTu]
        exact mul_ne_zero hU0 hv0
      · rw [toPolynomial_mul, hTu, mult_mul hU0 hv0, hUm t, hvm t, hdm t]
        split_ifs <;> omega

/-- For a primitive `θ` Hermite reduction leaves no special part. -/
theorem hermiteReduce_k_prim {w₀ : K (nc + n)} {f : K (nc + (n + 1))}
    {r : HermiteResult (nc + n)}
    (h : hermiteReduce w (.prim w₀) f = some r) : r.k = 0 := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        exact canonicalRep_k_prim hc
      · exact absurd h (by simp)

/-- The special part of Hermite reduction has degree below `k`. -/
theorem hermiteReduce_special_size {f : K (nc + (n + 1))} {r : HermiteResult (nc + n)}
    (h : hermiteReduce w m f = some r) : r.special.size ≤ r.k := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        exact canonicalRep_special_size m hc
      · exact absurd h (by simp)

/-- Hermite reduction of `a / d` succeeds for a nonzero normal `d`, and leaves the squarefree
part of `d`. -/
theorem hermite_isSome
    (hnormal : ∀ v : DensePoly (K (nc + n)), toPolynomial v ≠ 0 →
      Squarefree (toPolynomial v) → NormalFor m v →
        IsCoprime (toPolynomial v) (toPolynomial (polyD w m v)))
    (a : DensePoly (K (nc + n))) {d : DensePoly (K (nc + n))} (hd : toPolynomial d ≠ 0)
    (hdn : NormalFor m d) :
    ∃ g a' d', hermite w m a d = some (g, a', d') ∧ toPolynomial d' ≠ 0 ∧
      ∀ t, mult t (toPolynomial d') = min (mult t (toPolynomial d)) 1 := by
  obtain ⟨hy1, hy2⟩ := yun_spec hd
  exact hermiteOuter_isSome w m hnormal hd hdn (yun d) 1 0 a d le_rfl
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hy1 j hj
      exact ⟨h1, fun t => by rw [h2 t, add_comm j 1]⟩)
    (fun t => by have := hy2 t; omega) hd (fun t => by split_ifs <;> omega)

variable [AlphaFits pα nc]

/-- Hermite reduction succeeds when every nonzero squarefree normal polynomial is coprime to its
derivative. -/
theorem hermiteReduce_isSome
    (hnormal : ∀ v : DensePoly (K (nc + n)), toPolynomial v ≠ 0 →
      Squarefree (toPolynomial v) → NormalFor m v →
        IsCoprime (toPolynomial v) (toPolynomial (polyD w m v)))
    (f : K (nc + (n + 1))) : ∃ r, hermiteReduce w m f = some r := by
  have hD : (K.split f).2 ≠ 0 := fun h0 =>
    (K.split_snd_monic f).ne_zero (by rw [h0, toPolynomial_zero])
  obtain ⟨c, hc, hcden⟩ := canonicalRep_isSome m (K.split f).1 hD
  obtain ⟨he0, hen⟩ := normalPart_spec m hD
  rw [← hcden] at he0 hen
  obtain ⟨g, a, d, hh, hd0, hdm⟩ := hermite_isSome w m hnormal c.num he0 hen
  have hdsq : Squarefree (toPolynomial d) :=
    (squarefree_iff_mult hd0).mpr fun t => by rw [hdm t]; exact min_le_right _ _
  have hdn : NormalFor m d := normalFor_of_mult_le m hen he0 hd0 fun t => by
    rw [hdm t]
    exact min_le_left _ _
  have hcheck : (d != 0 && (DensePoly.divMod a d).1 * d + (DensePoly.divMod a d).2 == a &&
      isSimple w m d) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨fun h0 => hd0 (by rw [h0, toPolynomial_zero]),
      Hex.DensePoly.DivModLaws.divMod_spec a d⟩, ?_⟩
    unfold isSimple
    rw [Bool.and_eq_true]
    refine ⟨coprime_eq_true ?_, coprime_eq_true (hnormal d hd0 hdsq hdn)⟩
    rw [toPolynomial_derivative]
    exact PerfectField.separable_iff_squarefree.mpr hdsq
  unfold hermiteReduce
  simp only [hc, hh, hcheck, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `polyD` read in the model is the step derivation `polyDelta` of `F[θ]`. -/
theorem map_val_polyD (k : Type) [Field k] [Algebra (K nc) k] (p : DensePoly (K (nc + n))) :
    (toPolynomial (polyD w m p)).map (K.val k) =
      polyDelta (modelDer fun i => K.val k (w i)) ((toPolynomial m.deriv).map (K.val k))
        ((toPolynomial p).map (K.val k)) := by
  rw [polyDelta_apply, polyD, toPolynomial_add, toPolynomial_mul,
    toPolynomial_derivative, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.derivative_map]
  congr 1
  ext i
  rw [coeff_coeffDer, Polynomial.coeff_map, Polynomial.coeff_map,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), K.val_der]

/-- In an admissible tower the step adds no constants. -/
theorem noNewConstants_of_admissible (k : Type) [Field k] [Algebra (K nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) :
    NoNewConstants (Model k n) (stepDer (modelDer fun i => K.val k (w i))
      (algebraMap (Model k n)[X] (Model k (n + 1))
        ((toPolynomial m.deriv).map (K.val k)))) := by
  intro x hx
  rw [← modelDer_tower] at hx
  obtain ⟨c, rfl⟩ := hk x hx
  exact ⟨algebraMap k (Model k n) c, by
    rw [algebraMap_step, stepEmbed_C, liftModel_algebraMap_const]⟩

/-- In an admissible tower the constants of the field below are `k` as well. -/
theorem constantsAre_of_admissible (k : Type) [Field k] [Algebra (K nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) :
    ConstantsAre k (modelDer fun i => K.val k (w i)) := by
  intro c hc
  obtain ⟨c₀, hc₀⟩ := hk (algebraMap (Model k n)[X] (Model k (n + 1)) (C c)) (by
    rw [modelDer_tower, stepDer_C, hc, C_0, map_zero])
  refine ⟨c₀, ?_⟩
  rw [← liftModel_algebraMap_const, ← stepEmbed_C, ← algebraMap_step] at hc₀
  exact C_injective (IsFractionRing.injective (Model k n)[X] (Model k (n + 1)) hc₀)

/-- In an admissible tower, a nonzero squarefree normal polynomial is coprime to its derivative:
in the model the step adds no constants, so `Proofs/Normal` applies there, and coprimality comes
back from the model. -/
theorem coprime_polyD_of_admissible (k : Type) [Field k] [Algebra (K nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
        (p : DensePoly (K (nc + n)))
    (hsq : Squarefree (toPolynomial p)) (hpn : NormalFor m p) :
    IsCoprime (toPolynomial p) (toPolynomial (polyD w m p)) := by
  have hmap := map_val_polyD w m k p
  have hc := noNewConstants_of_admissible w m k hk
  rw [← Polynomial.isCoprime_map (K.val k), hmap]
  have hsep : ((toPolynomial p).map (K.val k)).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsq).map
  refine isCoprime_der_of_squarefree _ hsep.squarefree fun Q hQ hQd => ?_
  have hdeg : 0 < Q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hQ)
  cases m with
  | prim w₀ =>
    have ht : (toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
      rw [Monomial.deriv, toPolynomial_C, Polynomial.map_C]
    rw [ht] at hc ⊢
    exact prim_normal hc hdeg
  | hexp w₀ =>
    have ht : (toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
        C (K.val k w₀) * X := by
      rw [Monomial.deriv, toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
    rw [ht] at hc ⊢
    refine hexp_normal hc hdeg fun h0 => hpn ?_
    have hX : X ∣ (toPolynomial p).map (K.val k) := (X_dvd_iff.mpr h0).trans hQd
    rwa [X_dvd_iff, Polynomial.coeff_map, coeff_toPolynomial, map_eq_zero] at hX

/-- In an admissible tower, Hermite reduction never fails. -/
theorem hermiteReduce_isSome_of_admissible (k : Type) [Field k] [Algebra (K nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
        (f : K (nc + (n + 1))) :
    ∃ r, hermiteReduce w m f = some r :=
  hermiteReduce_isSome w m (fun p _ hsq hpn => coprime_polyD_of_admissible w m k hk p hsq hpn) f

end Completeness

end HermitePart

end SympyProofs.Calculus.RischExpLog
