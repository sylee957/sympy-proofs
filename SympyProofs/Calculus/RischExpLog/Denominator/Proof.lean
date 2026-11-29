module

public import SympyProofs.Calculus.RischExpLog.Denominator.Program
public import SympyProofs.Calculus.RischExpLog.Residue.Proof
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.PolyRde.Proof
public import SympyProofs.Calculus.RischExpLog.Specialize.Proof

/-! Weak normalization and the normal denominator are correct: every solution of
`y′ + f y = Σⱼ cⱼ gⱼ` in the model is `z / (h q)` with `z` free of normal poles.

* At an irreducible `P` with a root `β` in an algebraic closure, the multiplicity of `β` in a
  polynomial is its order at `P`, since `P` is separable in characteristic `0`.
* At a normal `P`, a solution `y = u / P^μ` with `u` a unit and `μ ≥ 1` makes `P^{μ+1} g` a unit
  when `f` has at most a simple pole with residue other than `μ`, and `P^{μ+Δ} g` a unit when `f`
  has a pole of order `Δ ≥ 2`. So `μ + max(1, Δ) ≤ ε`, for the order `ε` of the denominator of
  `g`, and `μ` is at most the order of `h = gcd(e, ∂e) / gcd(p, ∂p)`, which is
  `(ε − 1) − (min(Δ, ε) − 1)`.
* After weak normalization, at a normal `P` where `f − q′/q` has at most a simple pole with
  residue `μ ≥ 1`, `f` has a simple pole with residue `μ + e`, for the order `e` of `q`. Then `P`
  divides `d₁` and `A − (μ + e) B`, so `μ + e` is a natural root of the resultant, a candidate
  of `resNatRoots` (`resNatRoots_mem`), `P^{μ+e}` divides `q`, and `e` is not the order of `q`.
  -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Valuation

variable {F : Type} [Field F] {P : F[X]} {β : AlgebraicClosure F}

theorem exists_root_closure (hP : Irreducible P) : ∃ β : AlgebraicClosure F, aeval β P = 0 :=
  IsAlgClosed.exists_aeval_eq_zero _ P (degree_pos_of_irreducible hP).ne'

theorem isRoot_map_of_aeval {x : F[X]} (h : aeval β x = 0) :
    (x.map (algebraMap F (AlgebraicClosure F))).IsRoot β := by
  rwa [IsRoot, eval_map, ← aeval_def]

/-- A polynomial not divisible by the irreducible `P` does not vanish at a root of `P`. -/
theorem aeval_ne_zero_of_not_dvd (hP : Irreducible P) (hβ : aeval β P = 0) {x : F[X]}
    (hx : ¬ P ∣ x) : aeval β x ≠ 0 := by
  intro h0
  have hint : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  have hm : Associated (minpoly F β) P :=
    (minpoly.irreducible hint).associated_of_dvd hP (minpoly.dvd F β hβ)
  exact hx (hm.symm.dvd.trans (minpoly.dvd F β h0))

theorem mult_eq_zero_of_not_dvd (hP : Irreducible P) (hβ : aeval β P = 0) {x : F[X]}
    (hx : ¬ P ∣ x) : mult β x = 0 := by
  unfold mult
  refine rootMultiplicity_eq_zero fun hr => aeval_ne_zero_of_not_dvd hP hβ hx ?_
  rwa [IsRoot, eval_map, ← aeval_def] at hr

theorem one_le_mult (hβ : aeval β P = 0) {x : F[X]} (hx : x ≠ 0) (hdvd : P ∣ x) :
    1 ≤ mult β x := by
  obtain ⟨y, rfl⟩ := hdvd
  unfold mult
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, rootMultiplicity_pos
    (Polynomial.map_ne_zero hx), Polynomial.map_mul, IsRoot, eval_mul]
  rw [isRoot_map_of_aeval hβ, zero_mul]

variable [CharZero F]

theorem mult_irreducible (hP : Irreducible P) (hβ : aeval β P = 0) : mult β P = 1 :=
  le_antisymm ((squarefree_iff_mult hP.ne_zero).mp hP.squarefree β)
    (one_le_mult hβ hP.ne_zero dvd_rfl)

/-- A nonzero `x` is `P^m t` with `P ∤ t`, for the multiplicity `m` of a root of `P`. -/
theorem eq_pow_mult_mul (hP : Irreducible P) (hβ : aeval β P = 0) {x : F[X]} (hx : x ≠ 0) :
    ∃ t : F[X], ¬ P ∣ t ∧ x = P ^ mult β x * t := by
  obtain ⟨i, t, ht, rfl⟩ := WfDvdMonoid.max_power_factor hx hP
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨t, ht, ?_⟩
  rw [mult_mul (pow_ne_zero _ hP.ne_zero) ht0, mult_pow hP.ne_zero, mult_irreducible hP hβ,
    mult_eq_zero_of_not_dvd hP hβ ht, mul_one, add_zero]

/-- The order at `P` is the multiplicity of a root of `P`. -/
theorem pow_dvd_iff_le_mult (hP : Irreducible P) (hβ : aeval β P = 0) {x : F[X]} (hx : x ≠ 0)
    (j : ℕ) : P ^ j ∣ x ↔ j ≤ mult β x := by
  obtain ⟨t, ht, hxt⟩ := eq_pow_mult_mul hP hβ hx
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 : P ^ (mult β x + 1) ∣ P ^ mult β x * t := hxt ▸ (pow_dvd_pow P hlt).trans h
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hP.ne_zero)] at h1
    exact ht h1
  · intro h
    rw [hxt]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P h) t

end Valuation

section Pole

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ L L} {δ : Derivation ℤ F[X] F[X]} {P : F[X]}

/-- `f` is weakly normalized at `P`: where `f` has at most a simple pole at `P`, its residue is
not a positive integer. -/
def WeaklyNormalizedAt (δ : Derivation ℤ F[X] F[X]) (P : F[X]) (f : L) : Prop :=
  IntegralAt P (algebraMap F[X] L P * f) → ∀ μ : ℕ, 0 < μ →
    ¬ VanishesAt P (algebraMap F[X] L P * f - μ * algebraMap F[X] L (δ P))

omit [IsFractionRing F[X] L] in
theorem unitAt_of_not_vanishesAt {x : L} (hi : IntegralAt P x) (hv : ¬ VanishesAt P x) :
    UnitAt P x := by
  obtain ⟨a, b, hb, rfl⟩ := hi
  exact ⟨a, b, fun ha => hv ⟨a, b, ha, hb, rfl⟩, hb, rfl⟩

omit [IsFractionRing F[X] L] in
theorem integralAt_natCast (hP : Prime P) (c : ℕ) : IntegralAt P (c : L) := by
  rw [← Int.cast_natCast]
  exact integralAt_intCast hP c

/-- `a / b` with `P ∤ b` vanishes at `P` only when `P ∣ a`. -/
theorem dvd_of_vanishesAt_div (hP : Prime P) {a b : F[X]} (hb : ¬ P ∣ b)
    (h : VanishesAt P (algebraMap F[X] L a / algebraMap F[X] L b)) : P ∣ a := by
  obtain ⟨a', b', ha', hb', he⟩ := h
  rw [div_eq_div_iff (algebraMap_ne_zero_of_not_dvd hb) (algebraMap_ne_zero_of_not_dvd hb'),
    ← map_mul, ← map_mul] at he
  have hdvd : P ∣ a * b' := IsFractionRing.injective F[X] L he ▸ dvd_mul_of_dvd_left ha' b
  exact (hP.dvd_or_dvd hdvd).resolve_right hb'

/-- When `P^ν g` is a unit at `P` and `e g` is a polynomial, `P^ν ∣ e`. -/
theorem pow_dvd_of_unitAt (hP : Irreducible P) {e G : F[X]} (he : e ≠ 0) {g : L}
    (hg : algebraMap F[X] L e * g = algebraMap F[X] L G) {ν : ℕ}
    (h : UnitAt P (algebraMap F[X] L P ^ ν * g)) : P ^ ν ∣ e := by
  by_contra hne
  obtain ⟨i, t, ht, rfl⟩ := WfDvdMonoid.max_power_factor he hP
  have hi : i < ν := by
    by_contra hle
    replace hle := not_lt.mp hle
    exact hne (dvd_mul_of_dvd_left (pow_dvd_pow P hle) t)
  have hp : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have ht0 : algebraMap F[X] L t ≠ 0 := algebraMap_ne_zero_of_not_dvd ht
  have hg' : g = algebraMap F[X] L G / (algebraMap F[X] L P ^ i * algebraMap F[X] L t) := by
    rw [← hg, map_mul, map_pow]
    field_simp
  apply h.not_vanishesAt hP.prime
  refine ⟨P ^ (ν - i) * G, t, dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) G, ht, ?_⟩
  rw [hg', map_mul, map_pow]
  obtain ⟨j, rfl⟩ : ∃ j, ν = i + j := ⟨ν - i, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

variable (hD : ∀ p, D (algebraMap F[X] L p) = algebraMap F[X] L (δ p))
include hD

/-- `P^{μ+1} (y′ + f y) = P u′ + u (P f − μ P′)` for `y = u / P^μ`. -/
theorem pow_mul_rde (hP : P ≠ 0) (y f u : L) (μ : ℕ)
    (hy : y = u / algebraMap F[X] L P ^ μ) :
    algebraMap F[X] L P ^ (μ + 1) * (D y + f * y) =
      algebraMap F[X] L P * D u +
        u * (algebraMap F[X] L P * f - μ * algebraMap F[X] L (δ P)) := by
  have hp : algebraMap F[X] L P ≠ 0 := algebraMap_ne_zero hP
  rw [hy, der_div, ← hD]
  rcases μ with _ | μ
  · simp
    ring
  · rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-- At a normal `P`, a pole `y = u / P^μ` of a solution of `y′ + f y = g`, where `f` has at most
a simple pole with residue other than `μ`, makes `P^{μ+1} g` a unit. -/
theorem unitAt_rhs_simple (hP : Irreducible P) {y f g u : L} (h : D y + f * y = g)
    (hu : UnitAt P u) {μ : ℕ} (hy : y = u / algebraMap F[X] L P ^ μ)
    (hf : IntegralAt P (algebraMap F[X] L P * f))
    (hw : ¬ VanishesAt P (algebraMap F[X] L P * f - μ * algebraMap F[X] L (δ P))) :
    UnitAt P (algebraMap F[X] L P ^ (μ + 1) * g) := by
  rw [← h, pow_mul_rde hD hP.ne_zero y f u μ hy, add_comm]
  have h1 : VanishesAt P (algebraMap F[X] L P * D u) :=
    vanishesAt_mul_self (hu.integralAt.der hD hP.prime)
  have h2 : UnitAt P (algebraMap F[X] L P * f - μ * algebraMap F[X] L (δ P)) :=
    unitAt_of_not_vanishesAt (hf.sub hP.prime ((integralAt_natCast hP.prime μ).mul hP.prime
      (integralAt_algebraMap hP.prime _))) hw
  exact (hu.mul hP.prime h2).add_vanishesAt hP.prime h1

/-- At a normal `P`, a pole `y = u / P^μ` of a solution of `y′ + f y = g`, where `f` has a pole
of order `Δ ≥ 2`, makes `P^{μ+Δ} g` a unit. -/
theorem unitAt_rhs_multiple (hP : Irreducible P) {y f g u : L} (h : D y + f * y = g)
    (hu : UnitAt P u) {μ : ℕ} (hy : y = u / algebraMap F[X] L P ^ μ) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hf : UnitAt P (algebraMap F[X] L P ^ Δ * f)) :
    UnitAt P (algebraMap F[X] L P ^ (μ + Δ) * g) := by
  set p := algebraMap F[X] L P with hpdef
  have hp : p ≠ 0 := algebraMap_ne_zero hP.ne_zero
  obtain ⟨Δ', rfl⟩ : ∃ Δ', Δ = Δ' + 2 := ⟨Δ - 2, by omega⟩
  have key : p ^ (μ + (Δ' + 2)) * g =
      p * (p ^ Δ' * (p * D u - μ * (u * algebraMap F[X] L (δ P)))) +
        u * (p ^ (Δ' + 2) * f) := by
    rw [← h, show μ + (Δ' + 2) = (Δ' + 1) + (μ + 1) by ring, pow_add, mul_assoc,
      pow_mul_rde hD hP.ne_zero y f u μ hy]
    ring
  rw [key, add_comm]
  have hDu : IntegralAt P (p * D u - μ * (u * algebraMap F[X] L (δ P))) :=
    ((integralAt_algebraMap hP.prime P).mul hP.prime (hu.integralAt.der hD hP.prime)).sub
      hP.prime ((integralAt_natCast hP.prime μ).mul hP.prime
        (hu.integralAt.mul hP.prime (integralAt_algebraMap hP.prime _)))
  have hpow : IntegralAt P (p ^ Δ') := by
    rw [hpdef, ← map_pow]
    exact integralAt_algebraMap hP.prime _
  exact (hu.mul hP.prime hf).add_vanishesAt hP.prime
    (vanishesAt_mul_self (hpow.mul hP.prime hDu))

end Pole

section Abstract

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ L L} {δ : Derivation ℤ F[X] F[X]} {P : F[X]}

omit [IsFractionRing F[X] L] in
/-- At a normal `P`, `c P′` does not vanish for a positive integer `c`. -/
theorem not_vanishesAt_natCast_mul [IsFractionRing F[X] L] (hP : Irreducible P)
    (hn : ¬ P ∣ δ P) {c : ℕ} (hc : 0 < c) :
    ¬ VanishesAt P ((c : L) * algebraMap F[X] L (δ P)) := by
  rw [← map_natCast (algebraMap F[X] L), ← map_mul, vanishesAt_algebraMap_iff hP.prime]
  intro h
  have hu : IsUnit (c : F[X]) := by
    rw [← C_eq_natCast]
    exact isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hc.ne'))
  exact hn (hu.dvd_mul_left.mp h)

variable (hD : ∀ p, D (algebraMap F[X] L p) = algebraMap F[X] L (δ p))
include hD

/-- Weak normalization at a normal `P`, for `f = a₀ / d₀` with `d₀ = d₁ d₂`, `A ≡ a₀` and
`B ≡ d₂ D d₁` modulo `d₁`. When every `P` of multiplicity one in `d₀` divides `d₁`, and `P ∣ d₁`
with `P ∣ A − c B` makes `P^c ∣ q`, then `f − q′/q` is weakly normalized at `P`. -/
theorem weaklyNormalizedAt_sub {a₀ d₀ d₁ d₂ A B q : F[X]} (hd₀ : d₀ ≠ 0)
    (hcop : IsCoprime a₀ d₀) (hd : d₀ = d₁ * d₂) (hA : d₁ ∣ A - a₀)
    (hB : d₁ ∣ B - d₂ * δ d₁) (hq0 : q ≠ 0)
    (hsimple : ∀ P : F[X], Irreducible P → P ∣ d₀ → ¬ P ^ 2 ∣ d₀ → P ∣ d₁)
    (hroots : ∀ P : F[X], Irreducible P → P ∣ d₁ → ∀ c : ℕ, 0 < c →
      P ∣ A - (c : F[X]) * B → P ^ c ∣ q)
    (hP : Irreducible P) (hn : ¬ P ∣ δ P) :
    WeaklyNormalizedAt δ P (algebraMap F[X] L a₀ / algebraMap F[X] L d₀ -
      D (algebraMap F[X] L q) / algebraMap F[X] L q) := by
  intro hint μ hμ hvan
  set p := algebraMap F[X] L P with hpdef
  have hp : p ≠ 0 := algebraMap_ne_zero hP.ne_zero
  have hDp : D p = algebraMap F[X] L (δ P) := hD P
  obtain ⟨e, q₀, hq₀, rfl⟩ := WfDvdMonoid.max_power_factor hq0 hP
  have hq₀0 : algebraMap F[X] L q₀ ≠ 0 := algebraMap_ne_zero_of_not_dvd hq₀
  have hlog : D (algebraMap F[X] L (P ^ e * q₀)) / algebraMap F[X] L (P ^ e * q₀) =
      (e : L) * (D p / p) + D (algebraMap F[X] L q₀) / algebraMap F[X] L q₀ := by
    rw [map_mul, map_pow, logDer_mul D (pow_ne_zero _ hp) hq₀0, logDer_pow D hp]
  have hI : VanishesAt P (p * (D (algebraMap F[X] L q₀) / algebraMap F[X] L q₀)) :=
    vanishesAt_mul_self ((unitAt_algebraMap hq₀ hP.prime).logDer_integralAt hD hP.prime)
  set f := algebraMap F[X] L a₀ / algebraMap F[X] L d₀ with hfdef
  set Q := algebraMap F[X] L (P ^ e * q₀) with hQ
  set c : ℕ := μ + e with hc
  have e1 : p * f - (c : L) * algebraMap F[X] L (δ P) =
      (p * (f - D Q / Q) - μ * algebraMap F[X] L (δ P)) +
        p * (D (algebraMap F[X] L q₀) / algebraMap F[X] L q₀) := by
    rw [hlog, ← hDp, hc]
    field_simp
    push_cast
    ring
  have hvan2 : VanishesAt P (p * f - (c : L) * algebraMap F[X] L (δ P)) := by
    rw [e1]
    exact hvan.add hP.prime hI
  have e2 : p * f = p * (f - D Q / Q) +
      ((e : L) * algebraMap F[X] L (δ P) +
        p * (D (algebraMap F[X] L q₀) / algebraMap F[X] L q₀)) := by
    rw [hlog, ← hDp]
    field_simp
    ring
  have hint2 : IntegralAt P (p * f) := by
    rw [e2]
    exact hint.add hP.prime (((integralAt_natCast hP.prime e).mul hP.prime
      (integralAt_algebraMap hP.prime _)).add hP.prime hI.integralAt)
  have hPa : P ∣ d₀ → ¬ P ∣ a₀ := fun hd' ha => hP.not_isUnit (hcop.isUnit_of_dvd' ha hd')
  have hPd : P ∣ d₀ := by
    by_contra hPd
    have hf : VanishesAt P (p * f) := vanishesAt_mul_self ⟨a₀, d₀, hPd, rfl⟩
    have h' := hf.sub hP.prime hvan2
    rw [sub_sub_cancel] at h'
    exact not_vanishesAt_natCast_mul hP hn (by omega) h'
  have hP2 : ¬ P ^ 2 ∣ d₀ := by
    rintro ⟨d', hd'⟩
    have hd'0 : P * d' ≠ 0 := fun h0 => hd₀ (by rw [hd', pow_two, mul_assoc, h0, mul_zero])
    have hd'L : algebraMap F[X] L d' ≠ 0 := algebraMap_ne_zero (right_ne_zero_of_mul hd'0)
    refine not_integralAt (L := L) hP.prime (hPa hPd) (dvd_mul_right P d') hd'0 ?_
    convert hint2 using 1
    rw [hfdef, hd', pow_two, mul_assoc, map_mul, map_mul, map_mul, ← hpdef]
    field_simp
  obtain ⟨s, hs⟩ := hsimple P hP hPd hP2
  have hsd : ¬ P ∣ s * d₂ := fun h => hP2 (by
    rw [hd, hs, pow_two, mul_assoc]
    exact mul_dvd_mul_left P h)
  have e3 : p * f - (c : L) * algebraMap F[X] L (δ P) =
      algebraMap F[X] L (a₀ - (c : F[X]) * (s * d₂) * δ P) / algebraMap F[X] L (s * d₂) := by
    have hsd0 : algebraMap F[X] L (s * d₂) ≠ 0 := algebraMap_ne_zero_of_not_dvd hsd
    rw [map_mul] at hsd0
    have hs0 : algebraMap F[X] L s ≠ 0 := left_ne_zero_of_mul hsd0
    have hd₂0 : algebraMap F[X] L d₂ ≠ 0 := right_ne_zero_of_mul hsd0
    rw [hfdef, hd, hs, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_natCast,
      ← hpdef]
    field_simp
  rw [e3] at hvan2
  have h3 : P ∣ a₀ - (c : F[X]) * (s * d₂) * δ P := dvd_of_vanishesAt_div hP.prime hsd hvan2
  have hd₁ : P ∣ d₁ := ⟨s, hs⟩
  have h4 : P ∣ A - (c : F[X]) * B := by
    have e4 : A - (c : F[X]) * B = (A - a₀) - (c : F[X]) * (B - d₂ * δ d₁) +
        (a₀ - (c : F[X]) * (s * d₂) * δ P) - (c : F[X]) * d₂ * P * δ s := by
      rw [hs, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [e4]
    exact dvd_sub (dvd_add (dvd_sub (hd₁.trans hA) (dvd_mul_of_dvd_right (hd₁.trans hB) _)) h3)
      (dvd_mul_of_dvd_left (dvd_mul_left P _) _)
  have h5 := hroots P hP hd₁ c (by omega) h4
  have h6 : P ^ (e + 1) ∣ P ^ e * q₀ := (pow_dvd_pow P (by omega)).trans h5
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero e hP.ne_zero)] at h6
  exact hq₀ h6

/-- The normal denominator at a normal `P` with a root `β`. Let `y` solve `y′ + f y = g`, for
`f = a₀ / d₀` weakly normalized at `P` and `e₀ g` a polynomial. Then `h y` is integral at `P`
when the multiplicity of `β` in `h` is at least every `μ` with
`μ + max(1, mult β d₀) ≤ mult β e₀`. -/
theorem integralAt_mul_solution (hP : Irreducible P) {β : AlgebraicClosure F}
    (hβ : aeval β P = 0) {a₀ d₀ e₀ G h : F[X]} (hd₀ : d₀ ≠ 0) (he₀ : e₀ ≠ 0) (hh0 : h ≠ 0)
    (hcop : IsCoprime a₀ d₀) {f g y : L} (hf : f = algebraMap F[X] L a₀ / algebraMap F[X] L d₀)
    (hg : algebraMap F[X] L e₀ * g = algebraMap F[X] L G) (hw : WeaklyNormalizedAt δ P f)
    (hy : D y + f * y = g)
    (hh : ∀ μ : ℕ, μ + max 1 (mult β d₀) ≤ mult β e₀ → μ ≤ mult β h) :
    IntegralAt P (algebraMap F[X] L h * y) := by
  set p := algebraMap F[X] L P with hpdef
  have hp : p ≠ 0 := algebraMap_ne_zero hP.ne_zero
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]
    exact IntegralAt.zero hP.prime
  obtain ⟨i, j, u, hu, hyu⟩ := exists_pow_unitAt hP hy0
  by_cases hij : j ≤ i
  · have e : y = algebraMap F[X] L (P ^ (i - j)) * u := by
      rw [hyu, map_pow, ← hpdef, pow_sub₀ _ hp hij, div_eq_mul_inv]
    rw [e]
    exact (integralAt_algebraMap hP.prime _).mul hP.prime
      ((integralAt_algebraMap hP.prime _).mul hP.prime hu.integralAt)
  obtain ⟨μ, hμ⟩ : ∃ μ, j = i + μ := ⟨j - i, by omega⟩
  have hμ0 : 0 < μ := by omega
  have hyμ : y = u / p ^ μ := by
    rw [hyu, hμ, pow_add, ← hpdef]
    field_simp
  obtain ⟨t, ht, hdt⟩ := eq_pow_mult_mul hP hβ hd₀
  have ht0 : algebraMap F[X] L t ≠ 0 := algebraMap_ne_zero_of_not_dvd ht
  have hbound : μ + max 1 (mult β d₀) ≤ mult β e₀ := by
    rcases Nat.lt_or_ge (mult β d₀) 2 with hlt | hge
    · have hint : IntegralAt P (p * f) := by
        have hd₀' : algebraMap F[X] L d₀ = p ^ mult β d₀ * algebraMap F[X] L t := by
          rw [hpdef, ← map_pow, ← map_mul, ← hdt]
        rw [hf, hd₀']
        rcases (by omega : mult β d₀ = 0 ∨ mult β d₀ = 1) with h0 | h1
        · rw [h0, pow_zero, one_mul]
          refine ⟨P * a₀, t, ht, ?_⟩
          rw [map_mul, ← hpdef]
          field_simp
        · rw [h1, pow_one]
          refine ⟨a₀, t, ht, ?_⟩
          field_simp
      have h1 := pow_dvd_of_unitAt hP he₀ hg
        (unitAt_rhs_simple hD hP hy hu hyμ hint (hw hint μ hμ0))
      have h2 := (pow_dvd_iff_le_mult hP hβ he₀ _).mp h1
      omega
    · have hPa : ¬ P ∣ a₀ := fun ha => hP.not_isUnit (hcop.isUnit_of_dvd' ha (by
        rw [hdt]
        exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) t))
      have hunit : UnitAt P (p ^ mult β d₀ * f) := by
        have hd₀' : algebraMap F[X] L d₀ = p ^ mult β d₀ * algebraMap F[X] L t := by
          rw [hpdef, ← map_pow, ← map_mul, ← hdt]
        rw [hf, hd₀']
        refine ⟨a₀, t, hPa, ht, ?_⟩
        field_simp
      have h1 := pow_dvd_of_unitAt hP he₀ hg (unitAt_rhs_multiple hD hP hy hu hyμ hge hunit)
      have h2 := (pow_dvd_iff_le_mult hP hβ he₀ _).mp h1
      omega
  obtain ⟨h', hh'⟩ := (pow_dvd_iff_le_mult hP hβ hh0 μ).mpr (hh μ hbound)
  have e : algebraMap F[X] L h * y = algebraMap F[X] L h' * u := by
    rw [hh', hyμ, map_mul, map_pow, ← hpdef]
    field_simp
  rw [e]
  exact (integralAt_algebraMap hP.prime _).mul hP.prime hu.integralAt

end Abstract

section PolyVal

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

theorem polyVal_ne_zero {p : DensePoly (K R (nc + n))} (hp : p ≠ 0) : polyVal k p ≠ 0 :=
  Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hp)

theorem polyVal_derivative (p : DensePoly (K R (nc + n))) :
    polyVal k p.derivative = derivative (polyVal k p) := by
  rw [polyVal, Bridge.toPolynomial_derivative, ← derivative_map]
  rfl

theorem polyVal_mod (p q : DensePoly (K R (nc + n))) :
    polyVal k (p % q) = polyVal k p % polyVal k q := by
  rw [polyVal, Bridge.toPolynomial_mod, Polynomial.map_mod, polyVal, polyVal]

theorem polyVal_div {p q : DensePoly (K R (nc + n))} (hq : q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) :
    polyVal k (p / q) = polyVal k p / polyVal k q := by
  rw [polyVal, toPolynomial_div (toPolynomial_ne_zero.mpr hq) h, Polynomial.map_div, polyVal,
    polyVal]

theorem polyVal_mul_div {p q : DensePoly (K R (nc + n))} (hq : q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) :
    polyVal k q * polyVal k (p / q) = polyVal k p := by
  rw [polyVal_div k hq h]
  exact EuclideanDomain.mul_div_cancel' (polyVal_ne_zero k hq) (Polynomial.map_dvd _ h)

theorem polyVal_polyPow (v : DensePoly (K R (nc + n))) (i : ℕ) :
    polyVal k (polyPow v i) = polyVal k v ^ i := by
  rw [polyVal, toPolynomial_polyPow, Polynomial.map_pow, polyVal]

theorem polyVal_gcd_associated [DecidableEq (Model k n)] (p q : DensePoly (K R (nc + n))) :
    Associated (polyVal k (DensePoly.gcd p q))
      (EuclideanDomain.gcd (polyVal k p) (polyVal k q)) := by
  rw [polyVal, polyVal, polyVal, gcd_map]
  exact (Bridge.toPolynomial_gcd_associated p q).map (Polynomial.mapRingHom (K.val k))

omit [DecidableEq R] [PolyGcd R] in
theorem toPolynomial_gcd_ne_zero_right [DecidableEq R] [PolyGcd R]
    {p q : DensePoly (K R (nc + n))}
    (hq : q ≠ 0) :
    Bridge.toPolynomial (DensePoly.gcd p q) ≠ 0 := fun h0 =>
  toPolynomial_ne_zero.mpr hq (zero_dvd_iff.mp (h0 ▸ toPolynomial_gcd_dvd_right p q))

theorem gcd_ne_zero_right {p q : DensePoly (K R (nc + n))} (hq : q ≠ 0) : DensePoly.gcd p q ≠ 0 :=
  toPolynomial_ne_zero.mp (toPolynomial_gcd_ne_zero_right hq)

theorem gcd_ne_zero_left {p q : DensePoly (K R (nc + n))} (hp : p ≠ 0) : DensePoly.gcd p q ≠ 0 :=
  toPolynomial_ne_zero.mp (toPolynomial_gcd_ne_zero (toPolynomial_ne_zero.mpr hp))

/-- An exact quotient of a nonzero polynomial is nonzero. -/
theorem div_ne_zero_of_dvd {p q : DensePoly (K R (nc + n))} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) : p / q ≠ 0 := by
  intro h0
  have := polyVal_mul_div (K R nc) hq h
  rw [h0, polyVal_zero, mul_zero] at this
  exact polyVal_ne_zero (K R nc) hp this.symm

theorem toPolynomial_div_dvd {p q : DensePoly (K R (nc + n))} (hq : q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) :
    Bridge.toPolynomial (p / q) ∣ Bridge.toPolynomial p := by
  rw [toPolynomial_div (toPolynomial_ne_zero.mpr hq) h]
  exact Dvd.intro_left _ (EuclideanDomain.mul_div_cancel' (toPolynomial_ne_zero.mpr hq) h)

/-- The value of `f` from its numerator and denominator. -/
theorem val_eq_split (f : K R (nc + (n + 1))) :
    K.val k f = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (K.split f).1) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (K.split f).2) := by
  conv_lhs => rw [← K.join_split f]
  rw [K.join, map_div₀, K.val_evalGen_polyVal, K.val_evalGen_polyVal]

theorem split_snd_ne_zero (f : K R (nc + (n + 1))) : (K.split f).2 ≠ 0 :=
  toPolynomial_ne_zero.mp (K.split_snd_monic f).ne_zero

theorem isCoprime_polyVal_split (f : K R (nc + (n + 1))) :
    IsCoprime (polyVal k (K.split f).1) (polyVal k (K.split f).2) :=
  (K.split_isCoprime f).map (Polynomial.mapRingHom (K.val k))

theorem val_evalGen_ne_zero {p : DensePoly (K R (nc + n))} (hp : p ≠ 0) :
    K.val k (n := n + 1) (K.evalGen p) ≠ 0 := by
  rw [K.val_evalGen_polyVal]
  exact algebraMap_ne_zero (polyVal_ne_zero k hp)

end PolyVal

section Mult

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

theorem mult_polyVal_mul {p q : DensePoly (K R (nc + n))} (hp : p ≠ 0) (hq : q ≠ 0)
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (p * q)) = mult t (polyVal k p) + mult t (polyVal k q) := by
  rw [polyVal_mul, mult_mul (polyVal_ne_zero k hp) (polyVal_ne_zero k hq)]

theorem mult_polyVal_gcd {p q : DensePoly (K R (nc + n))} (hp : p ≠ 0) (hq : q ≠ 0)
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (DensePoly.gcd p q)) =
      min (mult t (polyVal k p)) (mult t (polyVal k q)) := by
  classical
  rw [mult_eq_of_associated (polyVal_gcd_associated k p q),
    mult_gcd (polyVal_ne_zero k hp) (polyVal_ne_zero k hq)]

theorem mult_polyVal_div {p q : DensePoly (K R (nc + n))} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Bridge.toPolynomial q ∣ Bridge.toPolynomial p) (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (p / q)) = mult t (polyVal k p) - mult t (polyVal k q) := by
  rw [polyVal_div k hq h]
  exact mult_div (polyVal_ne_zero k hq) (Polynomial.map_dvd _ h) (polyVal_ne_zero k hp) t

variable [CharZero (Model k n)]

/-- `gcd(p, ∂p)` lowers every multiplicity by one. -/
theorem mult_polyVal_gcd_derivative {p : DensePoly (K R (nc + n))} (hp : p ≠ 0)
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (DensePoly.gcd p p.derivative)) = mult t (polyVal k p) - 1 := by
  by_cases hd : p.derivative = 0
  · classical
    have ha := polyVal_gcd_associated k p p.derivative
    rw [hd, polyVal_zero, EuclideanDomain.gcd_zero_right] at ha
    have h0 : derivative (polyVal k p) = 0 := by rw [← polyVal_derivative, hd, polyVal_zero]
    rw [hd, mult_eq_of_associated ha,
      mult_eq_zero_of_natDegree_eq_zero (derivative_eq_zero.mp h0)]
  · rw [mult_polyVal_gcd k hp hd, polyVal_derivative, mult_derivative_min]

theorem simplePart_parts {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) :
    let g := DensePoly.gcd d d.derivative
    g ≠ 0 ∧ Bridge.toPolynomial g ∣ Bridge.toPolynomial d ∧ d / g ≠ 0 ∧
      DensePoly.gcd (d / g) g ≠ 0 ∧
      Bridge.toPolynomial (DensePoly.gcd (d / g) g) ∣ Bridge.toPolynomial (d / g) :=
  have hg0 := gcd_ne_zero_left (q := d.derivative) hd
  have hgd := toPolynomial_gcd_dvd_left d d.derivative
  have hs0 := div_ne_zero_of_dvd hd hg0 hgd
  ⟨hg0, hgd, hs0, gcd_ne_zero_left hs0, toPolynomial_gcd_dvd_left _ _⟩

omit [CharZero (Model k n)] in
theorem simplePart_ne_zero {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) : simplePart d ≠ 0 := by
  obtain ⟨-, -, hs0, hG0, hGs⟩ := simplePart_parts hd
  exact div_ne_zero_of_dvd hs0 hG0 hGs

omit [CharZero (Model k n)] in
theorem simplePart_dvd {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) :
    Bridge.toPolynomial (simplePart d) ∣ Bridge.toPolynomial d := by
  obtain ⟨hg0, hgd, -, hG0, hGs⟩ := simplePart_parts hd
  exact (toPolynomial_div_dvd hG0 hGs).trans (toPolynomial_div_dvd hg0 hgd)

/-- The simple part has the roots of multiplicity one, each simple. -/
theorem mult_simplePart {d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (simplePart d)) = if mult t (polyVal k d) = 1 then 1 else 0 := by
  obtain ⟨hg0, hgd, hs0, hG0, hGs⟩ := simplePart_parts hd
  unfold simplePart
  dsimp only
  rw [mult_polyVal_div k hs0 hG0 hGs, mult_polyVal_gcd k hs0 hg0,
    mult_polyVal_div k hd hg0 hgd, mult_polyVal_gcd_derivative k hd]
  split_ifs with h <;> omega

end Mult

section Normal

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

theorem polyVal_normalPart_mul (m : Monomial (K R (nc + n))) {d : DensePoly (K R (nc + n))}
    (hd : d ≠ 0) :
    polyVal k (normalPart m d) * X ^ specialOrder m d = polyVal k d := by
  conv_rhs => rw [← divTheta_mul_monomial (specialOrder_low m hd)]
  rw [polyVal_mul, polyVal_monomial, map_one, ← C_mul_X_pow_eq_monomial, C_1, one_mul]
  rfl

theorem normalPart_ne_zero (m : Monomial (K R (nc + n))) {d : DensePoly (K R (nc + n))}
    (hd : d ≠ 0) :
    normalPart m d ≠ 0 :=
  toPolynomial_ne_zero.mp (normalPart_spec m hd).1

/-- Away from `0`, or for a primitive `θ`, the normal part has the multiplicities of `d`. -/
theorem mult_normalPart (m : Monomial (K R (nc + n))) {d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    {t : AlgebraicClosure (Model k n)} (ht : specialOrder m d = 0 ∨ t ≠ 0) :
    mult t (polyVal k (normalPart m d)) = mult t (polyVal k d) := by
  rw [← polyVal_normalPart_mul k m hd, mult_mul (polyVal_ne_zero k (normalPart_ne_zero m hd))
    (pow_ne_zero _ X_ne_zero), mult_pow X_ne_zero]
  rcases ht with h0 | ht
  · rw [h0, zero_mul, add_zero]
  · have : mult t (X : (Model k n)[X]) = 0 := by
      unfold mult
      rw [Polynomial.map_X]
      exact rootMultiplicity_eq_zero (by simpa [IsRoot] using ht)
    rw [this, mul_zero, add_zero]

/-- For `θ = exp u`, a normal irreducible has no root `0`. -/
theorem root_ne_zero_of_normal_hexp (v : Fin n → K R (nc + n)) {w₀ : K R (nc + n)}
    {P : (Model k n)[X]} (hP : Irreducible P)
    (hn : ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i))
      (polyVal k (Monomial.hexp w₀).deriv) P)
    {β : AlgebraicClosure (Model k n)} (hβ : aeval β P = 0) : β ≠ 0 := by
  rintro rfl
  have hc : P.coeff 0 = 0 := by
    rw [aeval_def, eval₂_at_zero] at hβ
    exact (algebraMap (Model k n) (AlgebraicClosure (Model k n))).injective
      (hβ.trans (map_zero _).symm)
  obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr hc
  have hQ : IsUnit Q := (hP.isUnit_or_isUnit rfl).resolve_left not_isUnit_X
  apply hn
  have hPX : X * Q ∣ X := ⟨↑hQ.unit⁻¹, by rw [mul_assoc, hQ.mul_val_inv, mul_one]⟩
  refine hPX.trans ?_
  have hX : polyDelta (modelDer fun i => K.val k (v i)) (polyVal k (Monomial.hexp w₀).deriv) X =
      C (K.val k w₀) * X := by
    rw [polyDelta_apply, coeffDer_X, derivative_X, zero_add, one_mul, Monomial.deriv,
      polyVal_monomial, ← C_mul_X_pow_eq_monomial, pow_one]
  rw [Derivation.leibniz, hX, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right X _) (dvd_mul_of_dvd_right (dvd_mul_left X _) _)

end Normal

section Parts

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

theorem normalizerProd_ne_zero {A B d₁ : DensePoly (K R (nc + n))} (hd₁ : d₁ ≠ 0) :
    ∀ ns : List ℕ, normalizerProd A B d₁ ns ≠ 0
  | [] => dense_one_ne_zero
  | c :: ns => by
    have ih := normalizerProd_ne_zero (A := A) (B := B) hd₁ ns
    change polyPow (DensePoly.gcd (A - DensePoly.scale (c : K R (nc + n)) B) d₁) c *
      normalizerProd A B d₁ ns ≠ 0
    refine toPolynomial_ne_zero.mp ?_
    rw [Bridge.toPolynomial_mul, toPolynomial_polyPow]
    exact mul_ne_zero (pow_ne_zero _ (toPolynomial_gcd_ne_zero_right hd₁))
      (toPolynomial_ne_zero.mpr ih)

/-- Each factor `gcd(A − c B, d₁)ᶜ` divides the product. -/
theorem factor_dvd_normalizerProd (A B d₁ : DensePoly (K R (nc + n))) {c : ℕ} :
    ∀ {ns : List ℕ}, c ∈ ns →
      polyVal k (DensePoly.gcd (A - DensePoly.scale (c : K R (nc + n)) B) d₁) ^ c ∣
        polyVal k (normalizerProd A B d₁ ns)
  | [], h => absurd h List.not_mem_nil
  | c' :: ns, h => by
    change _ ∣ polyVal k (polyPow
        (DensePoly.gcd (A - DensePoly.scale (c' : K R (nc + n)) B) d₁) c' *
      normalizerProd A B d₁ ns)
    rw [polyVal_mul, polyVal_polyPow]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (factor_dvd_normalizerProd A B d₁ h) _

theorem closureVal_eval (p : DensePoly (K R (nc + n))) (β : AlgebraicClosure (Model k n)) :
    ((Bridge.toPolynomial p).map (closureVal k)).eval β = aeval β (polyVal k p) := by
  rw [eval_map, aeval_def, polyVal, eval₂_map]
  rfl

theorem aeval_ne_zero_of_isCoprime {F : Type} [Field F] {x y : F[X]} (h : IsCoprime x y)
    {β : AlgebraicClosure F} (hy : aeval β y = 0) : aeval β x ≠ 0 := by
  intro hx
  obtain ⟨u, w, huw⟩ := h
  have := congrArg (aeval β) huw
  rw [map_add, map_mul, map_mul, hx, hy, mul_zero, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

variable [CharZero R]

/-- At a common root `β` of `d₁` and `A − c B`, the resultant `res_θ(d₁, A − z B)` vanishes at
`z = c`. -/
theorem resultant_eval_eq_zero {d₁ A B : DensePoly (K R (nc + n))} (hd₁ : d₁ ≠ 0)
    {β : AlgebraicClosure (Model k n)} (hβd : aeval β (polyVal k d₁) = 0) {c : ℕ}
    (hβ : aeval β (polyVal k A) = (c : AlgebraicClosure (Model k n)) * aeval β (polyVal k B)) :
    (Bridge.toPolynomial (DensePoly.resultant (constZ d₁) (subZMul A B))).eval (c : K R (nc + n))
        = 0 := by
  have hres := map_resultant k d₁ A B
  have hroot : β ∈ ((Bridge.toPolynomial d₁).map (closureVal k)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd₁)), IsRoot,
      closureVal_eval]
    exact hβd
  have h0 : ((Bridge.toPolynomial (DensePoly.resultant (constZ d₁) (subZMul A B))).map
      (closureVal k)).eval (closureVal k (c : K R (nc + n))) = 0 := by
    rw [hres, eval_mul, eval_multiset_prod, Multiset.prod_eq_zero, mul_zero]
    rw [Multiset.map_map]
    refine Multiset.mem_map.mpr ⟨β, hroot, ?_⟩
    simp only [Function.comp_apply, eval_sub, eval_C, eval_mul, eval_X, closureVal_eval,
      map_natCast, hβ, sub_self]
  rw [eval_map, eval₂_at_apply] at h0
  exact (map_eq_zero_iff _ (closureVal_injective k)).mp h0

/-- The resultant is nonzero: at a root `β` of `d₁ ∣ d₀`, `A(β) = a₀(β) ≠ 0` for `a₀` coprime
to `d₀`. -/
theorem resultant_ne_zero {a₀ d₀ d₁ A B : DensePoly (K R (nc + n))} (hd₁ : d₁ ≠ 0)
    (hcop : IsCoprime (polyVal k a₀) (polyVal k d₀)) (hdvd : polyVal k d₁ ∣ polyVal k d₀)
    (hA : polyVal k d₁ ∣ polyVal k A - polyVal k a₀) :
    DensePoly.resultant (constZ d₁) (subZMul A B) ≠ 0 := by
  intro h0
  have hres := map_resultant k d₁ A B
  rw [h0, Bridge.toPolynomial_zero, Polynomial.map_zero] at hres
  have hlc : ((Bridge.toPolynomial d₁).map (closureVal k)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd₁))
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp hres.symm).resolve_left (C_ne_zero.mpr (pow_ne_zero _ hlc))))
  have hc0 := congrArg (fun p : (AlgebraicClosure (Model k n))[X] => p.coeff 0) hx0
  simp only [coeff_sub, coeff_C_zero, coeff_X_mul_zero, sub_zero, coeff_zero] at hc0
  have hroot := (mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hd₁))).mp hx
  rw [IsRoot, closureVal_eval] at hroot
  rw [closureVal_eval] at hc0
  have hd₀x : aeval x (polyVal k d₀) = 0 := by
    obtain ⟨w, hw⟩ := hdvd
    rw [hw, map_mul, hroot, zero_mul]
  have hAx : aeval x (polyVal k a₀) = 0 := by
    obtain ⟨w, hw⟩ := hA
    have := congrArg (aeval x) hw
    rw [map_sub, map_mul, hroot, zero_mul, hc0, zero_sub, neg_eq_zero] at this
    exact this
  exact aeval_ne_zero_of_isCoprime hcop hd₀x hAx

end Parts

section Common

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

/-- The common denominator is nonzero and a multiple of every denominator. -/
theorem commonDen_spec : ∀ gs : List (K R (nc + (n + 1))), commonDen gs ≠ 0 ∧
    ∀ g ∈ gs, Bridge.toPolynomial (K.split g).2 ∣ Bridge.toPolynomial (commonDen gs)
  | [] => ⟨dense_one_ne_zero, by simp⟩
  | g :: gs => by
    obtain ⟨he, hdiv⟩ := commonDen_spec gs
    have hd := split_snd_ne_zero g
    have hG0 := toPolynomial_gcd_ne_zero (q := (K.split g).2) (toPolynomial_ne_zero.mpr he)
    have hGd := toPolynomial_gcd_dvd_right (commonDen gs) (K.split g).2
    obtain ⟨e', he'⟩ := toPolynomial_gcd_dvd_left (commonDen gs) (K.split g).2
    have hT : Bridge.toPolynomial (commonDen (g :: gs)) = Bridge.toPolynomial (commonDen gs) *
        (Bridge.toPolynomial (K.split g).2 /
          Bridge.toPolynomial (DensePoly.gcd (commonDen gs) (K.split g).2)) := by
      change Bridge.toPolynomial (commonDen gs *
        ((K.split g).2 / DensePoly.gcd (commonDen gs) (K.split g).2)) = _
      rw [Bridge.toPolynomial_mul, toPolynomial_div hG0 hGd]
    have hq0 : Bridge.toPolynomial (K.split g).2 /
        Bridge.toPolynomial (DensePoly.gcd (commonDen gs) (K.split g).2) ≠ 0 := fun h0 => by
      have := EuclideanDomain.mul_div_cancel' hG0 hGd
      rw [h0, mul_zero] at this
      exact toPolynomial_ne_zero.mpr hd this.symm
    have hne : Bridge.toPolynomial (commonDen (g :: gs)) ≠ 0 := by
      rw [hT]
      exact mul_ne_zero (toPolynomial_ne_zero.mpr he) hq0
    refine ⟨toPolynomial_ne_zero.mp hne, fun g' hg' => ?_⟩
    rw [hT]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · refine ⟨e', ?_⟩
      rw [he', mul_comm _ e', mul_assoc, EuclideanDomain.mul_div_cancel' hG0 hGd, mul_comm]
    · exact dvd_mul_of_dvd_left (hdiv g' hg') _

theorem commonDen_ne_zero (gs : List (K R (nc + (n + 1)))) : commonDen gs ≠ 0 :=
    (commonDen_spec gs).1

theorem algebraMap_const (c : k) :
    algebraMap k (Model k (n + 1)) c =
      algebraMap (Model k n)[X] (Model k (n + 1)) (C (algebraMap k (Model k n) c)) := by
  rw [algebraMap_step, stepEmbed_C, liftModel_algebraMap_const]

/-- `e g` is a polynomial for the common denominator `e` and `g = Σⱼ cⱼ gⱼ`. -/
theorem commonDen_mul (gs : List (K R (nc + (n + 1)))) (cs : List k) :
    ∃ G : (Model k n)[X], algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs)) *
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) =
        algebraMap (Model k n)[X] (Model k (n + 1)) G := by
  set E := algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (commonDen gs))
  have hone : ∀ g ∈ gs, ∃ G : (Model k n)[X],
      E * K.val k g = algebraMap (Model k n)[X] (Model k (n + 1)) G := by
    intro g hg
    obtain ⟨Q, hQ⟩ := (commonDen_spec gs).2 g hg
    have hd0 := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
      (polyVal_ne_zero k (split_snd_ne_zero g))
    have hE : E = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (K.split g).2) *
        algebraMap (Model k n)[X] (Model k (n + 1)) (Q.map (K.val k)) := by
      simp only [E]
      rw [← map_mul]
      congr 1
      rw [polyVal, hQ, Polynomial.map_mul]
      rfl
    refine ⟨polyVal k (K.split g).1 * Q.map (K.val k), ?_⟩
    rw [hE, val_eq_split k g, map_mul]
    field_simp
  clear_value E
  induction gs generalizing cs with
  | nil => exact ⟨0, by simp⟩
  | cons g gs ih =>
    cases cs with
    | nil => exact ⟨0, by simp⟩
    | cons c cs =>
      obtain ⟨G₁, hG₁⟩ := hone g List.mem_cons_self
      obtain ⟨G₂, hG₂⟩ := ih cs (fun g' hg' => hone g' (List.mem_cons_of_mem _ hg'))
      refine ⟨C (algebraMap k (Model k n) c) * G₁ + G₂, ?_⟩
      rw [List.map_cons, List.map_cons, listDot_cons, mul_add, hG₂, map_add, map_mul,
        ← hG₁, ← algebraMap_const]
      ring

end Common

section Spec

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- The derivation of the tower in the model on polynomials in `θ`. -/
theorem modelDer_tower_algebraMap (p : (Model k n)[X]) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (algebraMap (Model k n)[X]
        (Model k (n + 1)) p) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) p) := by
  rw [modelDer_tower v m k]
  exact stepDer_algebraMap_delta _ _ p

/-- `q′ / q` in the model. -/
theorem val_logDer (q : DensePoly (K R (nc + n))) :
    K.val k (n := n + 1) (K.evalGen (polyD v m q) / K.evalGen q) =
      modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k (n := n + 1) (K.evalGen q)) /
        K.val k (n := n + 1) (K.evalGen q) := by
  rw [map_div₀, K.val_evalGen_polyVal, K.val_evalGen_polyVal, modelDer_tower_algebraMap,
    polyVal_polyD]

/-- `D h` in the model, for a polynomial `h` in `θ`. -/
theorem val_evalGen_polyD (h : DensePoly (K R (nc + n))) :
    K.val k (n := n + 1) (K.evalGen (polyD v m h)) =
      modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
          (K.val k (n := n + 1) (K.evalGen h)) := by
  rw [K.val_evalGen_polyVal, K.val_evalGen_polyVal, modelDer_tower_algebraMap, polyVal_polyD]

/-- Weak normalization: `f − q′/q` is weakly normalized at every normal irreducible. -/
theorem weakNormalizer_spec [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] (f : K R (nc + (n + 1))) {P : (Model k n)[X]}
        (hP : Irreducible P)
    (hn : ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P) :
    WeaklyNormalizedAt (polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv)) P
      (K.val k (f - K.evalGen (polyD v m (weakNormalizer (nc := nc) v m f)) /
        K.evalGen (weakNormalizer (nc := nc) v m f))) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hD := modelDer_tower_algebraMap k v m
  unfold weakNormalizer
  dsimp only
  set s := K.split f with hs
  set d₁ := simplePart s.2 with hd₁def
  set A := s.1 % d₁ with hAdef
  set B := s.2 / d₁ * polyD v m d₁ % d₁ with hBdef
  set r := DensePoly.resultant (constZ d₁) (subZMul A B) with hr
  set q := normalizerProd A B d₁ ((resNatRoots (nc := nc) d₁ A B).filter (0 < ·)) with hq
  have hd0 : s.2 ≠ 0 := split_snd_ne_zero f
  have hd₁0 : d₁ ≠ 0 := simplePart_ne_zero hd0
  have hd₁dvd := simplePart_dvd hd0
  have hq0 : q ≠ 0 := normalizerProd_ne_zero hd₁0 _
  have hA : polyVal k d₁ ∣ polyVal k A - polyVal k s.1 := by
    rw [hAdef, polyVal_mod]
    exact ⟨-(polyVal k s.1 / polyVal k d₁), by
      linear_combination EuclideanDomain.div_add_mod (polyVal k s.1) (polyVal k d₁)⟩
  have hB : polyVal k d₁ ∣ polyVal k B - polyVal k (s.2 / d₁) *
      polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) (polyVal k d₁) := by
    rw [hBdef, polyVal_mod, polyVal_mul, polyVal_polyD]
    exact ⟨-(polyVal k (s.2 / d₁) * polyDelta (modelDer fun i => K.val k (v i))
      (polyVal k m.deriv) (polyVal k d₁) / polyVal k d₁), by
      linear_combination EuclideanDomain.div_add_mod (polyVal k (s.2 / d₁) *
        polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) (polyVal k d₁))
        (polyVal k d₁)⟩
  rw [map_sub, val_logDer k v m, val_eq_split k f, K.val_evalGen_polyVal]
  refine weaklyNormalizedAt_sub hD (polyVal_ne_zero k hd0) (isCoprime_polyVal_split k f)
    (polyVal_mul_div k hd₁0 hd₁dvd).symm hA hB (polyVal_ne_zero k hq0) ?_ ?_ hP hn
  · intro P hP h1 h2
    obtain ⟨β, hβ⟩ := exists_root_closure hP
    have hM1 := (pow_dvd_iff_le_mult hP hβ (polyVal_ne_zero k hd0) 1).mp (by rwa [pow_one])
    have hM2 : ¬ 2 ≤ mult β (polyVal k s.2) := fun h =>
      h2 ((pow_dvd_iff_le_mult hP hβ (polyVal_ne_zero k hd0) 2).mpr h)
    have hsp := mult_simplePart k hd0 β
    have hM : mult β (polyVal k s.2) = 1 := by omega
    simp only [hM, ↓reduceIte] at hsp
    rw [← hd₁def] at hsp
    have h3 := (pow_dvd_iff_le_mult hP hβ (polyVal_ne_zero k hd₁0) 1).mpr (by omega)
    rwa [pow_one] at h3
  · intro P hP hPd c hc hPAB
    obtain ⟨β, hβ⟩ := exists_root_closure hP
    have hβd : aeval β (polyVal k d₁) = 0 := by
      obtain ⟨w, hw⟩ := hPd
      rw [hw, map_mul, hβ, zero_mul]
    have hβAB : aeval β (polyVal k A) =
        (c : AlgebraicClosure (Model k n)) * aeval β (polyVal k B) := by
      obtain ⟨w, hw⟩ := hPAB
      have := congrArg (aeval β) hw
      rw [map_mul, hβ, zero_mul, map_sub, map_mul, map_natCast, sub_eq_zero] at this
      exact this
    have hr0 : r ≠ 0 := resultant_ne_zero k hd₁0 (isCoprime_polyVal_split k f)
      (Polynomial.map_dvd _ hd₁dvd) hA
    have hrc := resultant_eval_eq_zero k hd₁0 hβd hβAB
    have hmem : c ∈ (resNatRoots (nc := nc) d₁ A B).filter (0 < ·) :=
      List.mem_filter.mpr ⟨resNatRoots_mem hr0 hrc, by simpa using hc⟩
    have hPg : P ∣ polyVal k (DensePoly.gcd (A - DensePoly.scale (c : K R (nc + n)) B) d₁) := by
      classical
      refine dvd_trans ?_ (polyVal_gcd_associated k _ _).symm.dvd
      refine EuclideanDomain.dvd_gcd ?_ hPd
      rw [polyVal_sub, polyVal_scale, map_natCast, C_eq_natCast]
      exact hPAB
    exact (pow_dvd_pow_of_dvd hPg c).trans (factor_dvd_normalizerProd k A B d₁ hmem)

/-- `gcd(p, ∂p) ∣ gcd(e, ∂e)` when `p ∣ e`. -/
theorem gcd_derivative_dvd {p e : DensePoly (K R (nc + n))}
    (hpe : Bridge.toPolynomial p ∣ Bridge.toPolynomial e) :
    Bridge.toPolynomial (DensePoly.gcd p p.derivative) ∣
      Bridge.toPolynomial (DensePoly.gcd e e.derivative) := by
  refine dvd_trans ?_ (Bridge.toPolynomial_gcd_associated e e.derivative).symm.dvd
  refine EuclideanDomain.dvd_gcd ((toPolynomial_gcd_dvd_left p _).trans hpe) ?_
  obtain ⟨w, hw⟩ := hpe
  have h1 := toPolynomial_gcd_dvd_right p p.derivative
  rw [Bridge.toPolynomial_derivative] at h1 ⊢
  rw [hw, derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left (toPolynomial_gcd_dvd_left p _) _)

theorem normalDen_parts (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1)))) :
    let d := normalPart m (K.split f).2
    let e := normalPart m (commonDen gs)
    d ≠ 0 ∧ e ≠ 0 ∧ DensePoly.gcd d e ≠ 0 ∧ DensePoly.gcd e e.derivative ≠ 0 ∧
      DensePoly.gcd (DensePoly.gcd d e) (DensePoly.gcd d e).derivative ≠ 0 ∧
      Bridge.toPolynomial (DensePoly.gcd (DensePoly.gcd d e) (DensePoly.gcd d e).derivative) ∣
        Bridge.toPolynomial (DensePoly.gcd e e.derivative) :=
  have hd := normalPart_ne_zero m (split_snd_ne_zero f)
  have he := normalPart_ne_zero m (commonDen_ne_zero gs)
  have hp := gcd_ne_zero_left (q := normalPart m (commonDen gs)) hd
  ⟨hd, he, hp, gcd_ne_zero_left he, gcd_ne_zero_left hp,
    gcd_derivative_dvd (toPolynomial_gcd_dvd_right _ _)⟩

theorem normalDen_ne_zero (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1))))
    : normalDen m f gs ≠ 0 := by
  obtain ⟨-, -, -, he, hp, hdvd⟩ := normalDen_parts m f gs
  exact div_ne_zero_of_dvd he hp hdvd

/-- The multiplicities of `h = gcd(e, ∂e) / gcd(p, ∂p)`: `(ε − 1) − (min(Δ, ε) − 1)`. -/
theorem mult_normalDen [CharZero (Model k n)] (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1))))
    (t : AlgebraicClosure (Model k n)) :
    mult t (polyVal k (normalDen m f gs)) =
      (mult t (polyVal k (normalPart m (commonDen gs))) - 1) -
        (min (mult t (polyVal k (normalPart m (K.split f).2)))
          (mult t (polyVal k (normalPart m (commonDen gs)))) - 1) := by
  obtain ⟨hd, he, hp, hee, hpp, hdvd⟩ := normalDen_parts m f gs
  unfold normalDen
  dsimp only
  rw [mult_polyVal_div k hee hpp hdvd, mult_polyVal_gcd_derivative k he,
    mult_polyVal_gcd_derivative k hp, mult_polyVal_gcd k hd he]

/-- The normal denominator: for `f` weakly normalized at a normal irreducible `P`, every solution
`y` of `y′ + f y = Σⱼ cⱼ gⱼ` has `h y` integral at `P`. -/
theorem normalDen_spec [CharZero R] (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1))))
    {P : (Model k n)[X]} (hP : Irreducible P)
    (hn : ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P)
    (hw : WeaklyNormalizedAt (polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv)) P
      (K.val k f))
    {y : Model k (n + 1)} {cs : List k}
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    IntegralAt P
      (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k (normalDen m f gs)) * y) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  obtain ⟨β, hβ⟩ := exists_root_closure hP
  have hd₀ := split_snd_ne_zero f
  have he₀ := commonDen_ne_zero gs
  obtain ⟨G, hG⟩ := commonDen_mul k gs cs
  have hβ0 : ∀ d : DensePoly (K R (nc + n)), specialOrder m d = 0 ∨ β ≠ 0 := by
    intro d
    cases m with
    | prim w₀ => exact Or.inl rfl
    | hexp w₀ => exact Or.inr (root_ne_zero_of_normal_hexp k v hP hn hβ)
  refine integralAt_mul_solution (modelDer_tower_algebraMap k v m) hP hβ
    (polyVal_ne_zero k hd₀) (polyVal_ne_zero k he₀) (polyVal_ne_zero k (normalDen_ne_zero m f gs))
    (isCoprime_polyVal_split k f) (val_eq_split k f) hG hw hy fun μ hμ => ?_
  rw [mult_normalDen k m f gs, mult_normalPart k m hd₀ (hβ0 _), mult_normalPart k m he₀ (hβ0 _)]
  omega

end Spec

section Reduce

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- `Q y` solves the equation with `f − Q′/Q` and right side `Q g`. -/
theorem rde_mul_logDer {L : Type} [Field L] (D : Derivation ℤ L L) {Q : L} (hQ : Q ≠ 0)
    (f y : L) : D (Q * y) + (f - D Q / Q) * (Q * y) = Q * (D y + f * y) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The equation after the normal denominator, for `z = H Q y`. -/
theorem rde_normal {L : Type} [Field L] (D : Derivation ℤ L L) {Q : L} (hQ : Q ≠ 0)
    (E H f y : L) :
    E * H * D (H * Q * y) + (E * H * (f - D Q / Q) - E * D H) * (H * Q * y) =
      E * H * H * Q * (D y + f * y) := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring

theorem weakNormalizer_ne_zero [RationalRelations (K R nc)] (f : K R (nc + (n + 1))) :
    weakNormalizer (nc := nc) v m f ≠ 0 :=
  normalizerProd_ne_zero (simplePart_ne_zero (split_snd_ne_zero f)) _

/-- The reduction is exact: for `z = h q y`, `y′ + f y = Σⱼ cⱼ gⱼ` holds exactly when
`a z′ + b z = Σⱼ cⱼ Gⱼ`. -/
theorem normalReduce_iff [RationalRelations (K R nc)] (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) (y : Model k (n + 1)) (cs : List k) :
    modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
        listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) ↔
      K.val k (n := n + 1) (K.evalGen (normalReduce (nc := nc) v m f gs).a) *
          modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
            (K.val k (n := n + 1) (K.evalGen
                ((normalReduce (nc := nc) v m f gs).h * (normalReduce (nc := nc)
                v m f gs).q)) * y) +
        K.val k (n := n + 1) (K.join (normalReduce (nc := nc) v m f gs).bNum
            (DensePoly.monomial (normalReduce (nc := nc) v m f gs).bExp 1)) *
          (K.val k (n := n + 1) (K.evalGen
              ((normalReduce (nc := nc) v m f gs).h * (normalReduce (nc := nc) v m f gs).q)) * y) =
        listDot (cs.map (algebraMap k (Model k (n + 1))))
          ((normalReduce (nc := nc) v m f gs).Gs.map (K.val k)) := by
  set D := modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) with hDdef
  have hQ := val_evalGen_ne_zero k (weakNormalizer_ne_zero v m f)
  have hH := val_evalGen_ne_zero k (normalDen_ne_zero m
    (f - K.evalGen (polyD v m (weakNormalizer (nc := nc) v m f)) / K.evalGen
        (weakNormalizer (nc := nc) v m f))
    (gs.map (K.evalGen (weakNormalizer (nc := nc) v m f) * ·)))
  have hE := val_evalGen_ne_zero k (normalPart_ne_zero m (split_snd_ne_zero
    (f - K.evalGen (polyD v m (weakNormalizer (nc := nc) v m f)) / K.evalGen
        (weakNormalizer (nc := nc) v m f))))
  have hf₁ : K.val k (f - K.evalGen (polyD v m (weakNormalizer (nc := nc) v m f)) /
      K.evalGen (weakNormalizer (nc := nc) v m f)) = K.val k f -
        D (K.val k (n := n + 1) (K.evalGen (weakNormalizer (nc := nc) v m f))) /
          K.val k (n := n + 1) (K.evalGen (weakNormalizer (nc := nc) v m f)) := by
    rw [map_sub, val_logDer]
  simp only [normalReduce]
  generalize f - K.evalGen (polyD v m (weakNormalizer (nc := nc) v m f)) /
    K.evalGen (weakNormalizer (nc := nc) v m f) = f₁ at hH hE hf₁ ⊢
  generalize weakNormalizer (nc := nc) v m f = q at hQ hH hE hf₁ ⊢
  generalize normalDen m f₁ (gs.map (K.evalGen q * ·)) = h at hH ⊢
  have hsplit : K.val k f₁ = algebraMap (Model k n)[X] (Model k (n + 1))
      (polyVal k (K.split (n := nc + n) f₁).1) / (algebraMap (Model k n)[X] (Model k (n + 1))
        (polyVal k (normalPart m (K.split (n := nc + n) f₁).2)) *
          algebraMap (Model k n)[X] (Model k (n + 1)) X ^
            specialOrder m (K.split (n := nc + n) f₁).2) := by
    rw [val_eq_split, ← polyVal_normalPart_mul k m (split_snd_ne_zero f₁), map_mul, map_pow]
  generalize (K.split (n := nc + n) f₁).1 = a₁ at hsplit ⊢
  generalize specialOrder m (K.split (n := nc + n) f₁).2 = kk at hsplit ⊢
  generalize normalPart m (K.split (n := nc + n) f₁).2 = d at hE hsplit ⊢
  have hva : K.val k (n := n + 1) (K.evalGen (d * h)) = K.val k (n := n + 1) (K.evalGen d) * K.val k
      (n := n + 1) (K.evalGen h) := by
    rw [K.evalGen_mul, map_mul]
  have hvz : K.val k (n := n + 1) (K.evalGen (h * q)) = K.val k (n := n + 1) (K.evalGen h) * K.val k
      (n := n + 1) (K.evalGen q) := by
    rw [K.evalGen_mul, map_mul]
  have hvb : K.val k (n := n + 1) (K.join (n := nc + n)
      (h * a₁ - DensePoly.monomial kk 1 * (d * polyD v m h)) (DensePoly.monomial kk 1)) =
      K.val k (n := n + 1) (K.evalGen d) * K.val k (n := n + 1) (K.evalGen h) * K.val k f₁ -
        K.val k (n := n + 1) (K.evalGen d) * D (K.val k (n := n + 1) (K.evalGen h)) := by
    have hE' : algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k d) ≠ 0 := by
      rwa [K.val_evalGen_polyVal] at hE
    have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
    rw [hsplit, ← val_evalGen_polyD, K.join, map_div₀]
    simp only [K.val_evalGen_polyVal, polyVal_sub, polyVal_mul, polyVal_monomial, map_one,
      polyVal_polyD, map_sub, map_mul]
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul, map_pow]
    field_simp
  have hrhs : listDot (cs.map (algebraMap k (Model k (n + 1))))
      (((gs.map (K.evalGen q * ·)).map (K.evalGen d * K.evalGen h * K.evalGen h * ·)).map
        (K.val k)) =
      K.val k (n := n + 1) (K.evalGen d) * K.val k (n := n + 1) (K.evalGen h) * K.val k (n := n + 1)
          (K.evalGen h) *
        K.val k (n := n + 1) (K.evalGen q) *
          listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)) := by
    rw [List.map_map, List.map_map, ← listDot_map_mul]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, map_mul (K.val k)]
    ring
  rw [hva, hvz, hvb, hf₁, hrhs, rde_normal D hQ]
  have hc : K.val k (n := n + 1) (K.evalGen d) * K.val k (n := n + 1) (K.evalGen h) * K.val k
      (n := n + 1) (K.evalGen h) *
      K.val k (n := n + 1) (K.evalGen q) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hE hH) hH) hQ
  exact ⟨fun e => by rw [e], fun e => mul_left_cancel₀ hc e⟩

omit [Field k] [Algebra (K R nc) k] in
theorem normalReduce_Gs_length [RationalRelations (K R nc)] (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) : (normalReduce (nc := nc) v m f gs).Gs.length
        = gs.length := by
  simp [normalReduce]

omit [Field k] [Algebra (K R nc) k] in
/-- The normal denominator has a nonzero constant coefficient for `θ = exp u`: it divides the
normal part of the common denominator. -/
theorem normalDen_coeff_zero {w₀ : K R (nc + n)} (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) :
    (normalDen (.hexp w₀) f gs).coeff 0 ≠ 0 := by
  obtain ⟨-, he, -, hee, hpp, hdvd⟩ := normalDen_parts (.hexp w₀) f gs
  have hdvd' : Bridge.toPolynomial (normalDen (.hexp w₀) f gs) ∣
      Bridge.toPolynomial (normalPart (.hexp w₀) (commonDen gs)) :=
    (toPolynomial_div_dvd hpp hdvd).trans (toPolynomial_gcd_dvd_left _ _)
  have hn : (normalPart (.hexp w₀) (commonDen gs)).coeff 0 ≠ 0 :=
    (normalPart_spec (.hexp w₀) (commonDen_ne_zero gs)).2
  intro h0
  apply hn
  rw [← Bridge.coeff_toPolynomial, ← X_dvd_iff]
  exact (X_dvd_iff.mpr (by rw [Bridge.coeff_toPolynomial]; exact h0)).trans hdvd'

omit [Field k] [Algebra (K R nc) k] in
/-- For `θ = exp u`, `a = d h` has a nonzero constant coefficient. -/
theorem normalReduce_a_coeff_zero [RationalRelations (K R nc)] {w₀ : K R (nc + n)}
    (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) : (normalReduce (nc := nc) v (.hexp w₀) f gs).a.coeff 0
        ≠ 0 := by
  simp only [normalReduce]
  rw [← Bridge.coeff_toPolynomial, Bridge.toPolynomial_mul, mul_coeff_zero,
    Bridge.coeff_toPolynomial, Bridge.coeff_toPolynomial]
  refine mul_ne_zero ?_ (normalDen_coeff_zero _ _)
  exact (normalPart_spec (.hexp w₀) (split_snd_ne_zero _)).2

/-- Every solution is within the normal denominator: `h q y` has no pole at a normal
irreducible. -/
theorem normalReduce_integralAt [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1))))
    {y : Model k (n + 1)} {cs : List k}
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k)))
    {P : (Model k n)[X]} (hP : Irreducible P)
    (hn : ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P) :
    IntegralAt P
      (K.val k (n := n + 1) (K.evalGen
          ((normalReduce (nc := nc) v m f gs).h * (normalReduce (nc := nc) v m f gs).q)) * y) := by
  set D := modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) with hDdef
  set q := weakNormalizer (nc := nc) v m f
  have hQ := val_evalGen_ne_zero k (weakNormalizer_ne_zero v m f)
  have hy₁ : D (K.val k (n := n + 1) (K.evalGen q) * y) +
      K.val k (f - K.evalGen (polyD v m q) / K.evalGen q) * (K.val k (n := n + 1)
          (K.evalGen q) * y) =
      listDot (cs.map (algebraMap k (Model k (n + 1))))
        ((gs.map (K.evalGen q * ·)).map (K.val k)) := by
    rw [map_sub, val_logDer k v m, rde_mul_logDer D hQ, hy, List.map_map, ← listDot_map_mul]
    congr 1
    exact List.map_congr_left fun g _ => by rw [Function.comp_apply, map_mul (K.val k)]
  have h := normalDen_spec k v m _ _ hP hn (weakNormalizer_spec k v m f hP hn) hy₁
  convert h using 1
  simp only [normalReduce]
  rw [K.evalGen_mul, map_mul, K.val_evalGen_polyVal k (normalDen _ _ _)]
  ring

/-- For a primitive `θ` in an admissible tower, `h q y` is a polynomial for every solution. -/
theorem normalReduce_prim [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {w₀ : K R (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)))
    (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hy : modelDer (fun i => K.val k (n := n + 1) ((Monomial.prim w₀).tower v i)) y
        + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∃ p : (Model k n)[X], K.val k (n := n + 1) (K.evalGen
        ((normalReduce (nc := nc) v (.prim w₀) f gs).h *
      (normalReduce (nc := nc) v (.prim w₀) f gs).q)) * y =
        algebraMap (Model k n)[X] (Model k (n + 1)) p := by
  have hc := noNewConstants_of_admissible v (.prim w₀) k hk
  have ht : (Bridge.toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
    rw [Monomial.deriv, Bridge.toPolynomial_C, Polynomial.map_C]
  rw [ht] at hc
  refine exists_eq_algebraMap fun P hP => normalReduce_integralAt k v _ f gs hy hP ?_
  have := prim_normal hc (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP))
  rwa [show polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) from ht]

/-- For `θ = exp u` in an admissible tower, `h q y` is a polynomial over a power of `θ` for every
solution. -/
theorem normalReduce_hexp [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {w₀ : K R (nc + n)}
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)))
    (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hy : modelDer (fun i => K.val k (n := n + 1) ((Monomial.hexp w₀).tower v i)) y
        + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∃ (p : (Model k n)[X]) (s : ℕ), K.val k (n := n + 1) (K.evalGen
        ((normalReduce (nc := nc) v (.hexp w₀) f gs).h *
      (normalReduce (nc := nc) v (.hexp w₀) f gs).q)) * y =
        algebraMap (Model k n)[X] (Model k (n + 1)) p /
          algebraMap (Model k n)[X] (Model k (n + 1)) X ^ s := by
  have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
  have ht : (Bridge.toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
      C (K.val k w₀) * X := by
    rw [Monomial.deriv, Bridge.toPolynomial_monomial, Polynomial.map_monomial,
      ← C_mul_X_pow_eq_monomial, pow_one]
  rw [ht] at hc
  refine exists_eq_div_X_pow fun P hP hX => normalReduce_integralAt k v _ f gs hy hP ?_
  have := hexp_normal hc (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP))
    (fun h0 => hX (X_dvd_iff.mpr h0))
  rwa [show polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X from ht]

end Reduce

end SympyProofs.Calculus.RischExpLog
