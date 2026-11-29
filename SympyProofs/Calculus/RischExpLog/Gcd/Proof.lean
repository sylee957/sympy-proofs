module

public import SympyProofs.Calculus.RischExpLog.Gcd.Program
public import SympyProofs.Calculus.RischExpLog.Bridge.Euclid
public import SympyProofs.Calculus.RischExpLog.Bridge.Extra

/-! `gcdMonic` is a gcd: the divisors of `gcdMonic p q` are the common divisors of `p` and `q`.

* A step replaces `(r₀, r₁)` by `(u r₁, r₀ mod u r₁)` for a nonzero constant `u`, which keeps the
  common divisors, and the size of the second polynomial falls, so `q.size + 1` steps suffice.
* So `gcdMonic p q` is associated with Mathlib's `EuclideanDomain.gcd`
  (`toPolynomial_gcdMonic_associated`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

variable {F : Type} [Field F] [DecidableEq F]

theorem toPolynomial_toMonic (p : DensePoly F) :
    ∃ u : F, u ≠ 0 ∧ Bridge.toPolynomial (toMonic p) = C u * Bridge.toPolynomial p := by
  unfold toMonic
  dsimp only
  split_ifs with h
  · exact ⟨1, one_ne_zero, by rw [C_1, one_mul]⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact ⟨p.leadingCoeff⁻¹, inv_ne_zero h.1, Bridge.toPolynomial_scale _ _⟩

/-- The size of a polynomial is read off its degree. -/
theorem size_eq_of_degree_eq {p q : DensePoly F}
    (h : (Bridge.toPolynomial p).degree = (Bridge.toPolynomial q).degree) : p.size = q.size := by
  by_cases hp : Bridge.toPolynomial p = 0
  · have hq : Bridge.toPolynomial q = 0 := by
      rw [hp, degree_zero, eq_comm, degree_eq_bot] at h
      exact h
    rw [Bridge.toPolynomial_injective (hp.trans Bridge.toPolynomial_zero.symm),
      Bridge.toPolynomial_injective (hq.trans Bridge.toPolynomial_zero.symm)]
  · have hq : Bridge.toPolynomial q ≠ 0 := fun h0 => hp (by rwa [h0, degree_zero,
      degree_eq_bot] at h)
    have hp0 : p ≠ 0 := fun h0 => hp (by rw [h0, Bridge.toPolynomial_zero])
    have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, Bridge.toPolynomial_zero])
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_inj,
      Bridge.natDegree_toPolynomial, Bridge.natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one] at h
    have hps : p.size ≠ 0 := fun h0 => hp0 ((DensePoly.size_eq_zero_iff p).mp h0)
    have hqs : q.size ≠ 0 := fun h0 => hq0 ((DensePoly.size_eq_zero_iff q).mp h0)
    omega

/-- A polynomial of smaller degree is shorter. -/
theorem size_lt_of_degree_lt {p q : DensePoly F}
    (h : (Bridge.toPolynomial p).degree < (Bridge.toPolynomial q).degree) : p.size < q.size := by
  have hq : Bridge.toPolynomial q ≠ 0 := fun h0 => by simp [h0] at h
  have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, Bridge.toPolynomial_zero])
  have hqs : q.size ≠ 0 := fun h0 => hq0 ((DensePoly.size_eq_zero_iff q).mp h0)
  by_cases hp : Bridge.toPolynomial p = 0
  · rw [Bridge.toPolynomial_injective (hp.trans Bridge.toPolynomial_zero.symm)]
    change (0 : DensePoly F).size < q.size
    rw [DensePoly.size_zero]
    omega
  · have hp0 : p ≠ 0 := fun h0 => hp (by rw [h0, Bridge.toPolynomial_zero])
    have hps : p.size ≠ 0 := fun h0 => hp0 ((DensePoly.size_eq_zero_iff p).mp h0)
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_lt,
      Bridge.natDegree_toPolynomial, Bridge.natDegree_toPolynomial,
      DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one] at h
    omega

/-- One step keeps the common divisors, and the fuel exceeds the size of the second polynomial
until it is `0`. -/
theorem gcdMonicAux_dvd_iff : ∀ (fuel : ℕ) (r₀ r₁ : DensePoly F), r₁.size < fuel →
    ∀ d : F[X], d ∣ Bridge.toPolynomial (gcdMonicAux fuel r₀ r₁) ↔
      d ∣ Bridge.toPolynomial r₀ ∧ d ∣ Bridge.toPolynomial r₁
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, r₀, r₁, h, d => by
    rw [gcdMonicAux]
    split_ifs with h0
    · rw [(DensePoly.size_eq_zero_iff r₁).mp (beq_iff_eq.mp h0), Bridge.toPolynomial_zero]
      simp
    · obtain ⟨u, hu, hT⟩ := toPolynomial_toMonic r₁
      have hr₁ : Bridge.toPolynomial r₁ ≠ 0 := fun h1 => h0 (by
        rw [Bridge.toPolynomial_injective (h1.trans Bridge.toPolynomial_zero.symm)]
        rfl)
      have hM : Bridge.toPolynomial (toMonic r₁) ≠ 0 := by
        rw [hT]
        exact mul_ne_zero (C_ne_zero.mpr hu) hr₁
      have hs : (toMonic r₁).size = r₁.size :=
        size_eq_of_degree_eq (by rw [hT, degree_C_mul hu])
      have hlt : (r₀ % toMonic r₁).size < fuel := by
        have := size_lt_of_degree_lt (p := r₀ % toMonic r₁) (q := toMonic r₁)
          (by rw [Bridge.toPolynomial_mod]; exact degree_mod_lt _ hM)
        omega
      rw [gcdMonicAux_dvd_iff fuel _ _ hlt d, Bridge.toPolynomial_mod]
      have hdM : d ∣ Bridge.toPolynomial (toMonic r₁) ↔ d ∣ Bridge.toPolynomial r₁ := by
        rw [hT]
        exact (isUnit_C.mpr (IsUnit.mk0 u hu)).dvd_mul_left
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(EuclideanDomain.dvd_mod_iff h1).mp h2, hdM.mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hdM.mpr h2, (EuclideanDomain.dvd_mod_iff (hdM.mpr h2)).mpr h1⟩

/-- The divisors of `gcdMonic p q` are the common divisors of `p` and `q`. -/
theorem toPolynomial_gcdMonic_dvd_iff (p q : DensePoly F) (d : F[X]) :
    d ∣ Bridge.toPolynomial (gcdMonic p q) ↔
      d ∣ Bridge.toPolynomial p ∧ d ∣ Bridge.toPolynomial q :=
  gcdMonicAux_dvd_iff _ p q (Nat.lt_succ_self _) d

theorem toPolynomial_gcdMonic_dvd_left (p q : DensePoly F) :
    Bridge.toPolynomial (gcdMonic p q) ∣ Bridge.toPolynomial p :=
  ((toPolynomial_gcdMonic_dvd_iff p q _).mp dvd_rfl).1

theorem toPolynomial_gcdMonic_dvd_right (p q : DensePoly F) :
    Bridge.toPolynomial (gcdMonic p q) ∣ Bridge.toPolynomial q :=
  ((toPolynomial_gcdMonic_dvd_iff p q _).mp dvd_rfl).2

theorem dvd_toPolynomial_gcdMonic {p q : DensePoly F} {d : F[X]}
    (hp : d ∣ Bridge.toPolynomial p) (hq : d ∣ Bridge.toPolynomial q) :
    d ∣ Bridge.toPolynomial (gcdMonic p q) :=
  (toPolynomial_gcdMonic_dvd_iff p q d).mpr ⟨hp, hq⟩

/-- `gcdMonic` is associated with Mathlib's gcd. -/
theorem toPolynomial_gcdMonic_associated (p q : DensePoly F) :
    Associated (Bridge.toPolynomial (gcdMonic p q))
      (EuclideanDomain.gcd (Bridge.toPolynomial p) (Bridge.toPolynomial q)) :=
  associated_of_dvd_dvd
    (EuclideanDomain.dvd_gcd (toPolynomial_gcdMonic_dvd_left p q)
      (toPolynomial_gcdMonic_dvd_right p q))
    (dvd_toPolynomial_gcdMonic (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _))

end SympyProofs.Calculus.RischExpLog
