import SympyProofs.RouthHurwitz.Algorithms.Parametric.Basic
import SympyProofs.RouthHurwitz.Coefficients.Domain
import SympyProofs.RouthHurwitz.Minors.Determinants

/-! The rows of `Parametric.run` are Hurwitz minors times earlier pivots. So every division is
exact, and the first column consists of the leading Hurwitz minors. -/
namespace RouthHurwitz.Parametric.Proofs
open Hex Minors
variable {A : Type*} [CommRing A]

/-- The leading minor of order `k+1` for two starting rows, computed in the coefficient ring. -/
def minor (u l : ℕ → A) (k : ℕ) : A := (hMatrix u l (k+1) 0).det

theorem minor_map {K : Type*} [Field K] (f : A →+* K) (u l : ℕ → A) (k : ℕ) :
    (hMatrix (fun j => f (u j)) (fun j => f (l j)) (k+1) 0).det = f (minor u l k) := by
  rw [minor, RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hMatrix, hEntry]
  split_ifs <;> simp only [map_zero]

variable [DecidableEq A] {K : Type*} [Field K]

/-- The state after `k` eliminations from the starting rows `u` and `l`, all with nonzero pivots.
The scales are products of earlier pivots. -/
structure Regular (f : A →+* K) (u l : ℕ → A) (first : A) (n k : ℕ) (upper lower : DensePoly A)
    (rows : List (DensePoly A)) (divisor nextDivisor : A) : Prop where
  regular : Minors.Regular (fun j => f (u j)) (fun j => f (l j)) k
  divisor_ne : divisor ≠ 0
  upper_eq : ∀ j, f (upper.coeff j) =
    f divisor * (pair (fun j => f (u j)) (fun j => f (l j)) k).1 j
  lower_eq : ∀ j, f (lower.coeff j) = weight (fun j => f (u j)) (fun j => f (l j)) k *
    (pair (fun j => f (u j)) (fun j => f (l j)) k).2 j
  delayed : f nextDivisor = weight (fun j => f (u j)) (fun j => f (l j)) k
  upper_support : ∀ j, n - k < 2*j → upper.coeff j = 0
  lower_support : ∀ j, n - k < 2*j+1 → lower.coeff j = 0
  column : rows.map (·.coeff 0) = first :: (List.range k).map (minor u l)

variable {f : A →+* K} {u l : ℕ → A} {first : A} {n k : ℕ} {upper lower : DensePoly A}
  {rows : List (DensePoly A)} {divisor nextDivisor : A}

theorem Regular.start [Nontrivial A] (f : A →+* K) (n : ℕ) (upper lower : DensePoly A)
    (hu : ∀ j, n < 2*j → upper.coeff j = 0) (hl : ∀ j, n < 2*j+1 → lower.coeff j = 0) :
    Regular f upper.coeff lower.coeff (upper.coeff 0) n 0 upper lower [upper] 1 1 :=
  ⟨trivial, one_ne_zero, by simp [pair], by simp [pair, weight], by simp [weight], hu, hl,
    by simp⟩

/-- The current pivot is the next leading minor. -/
theorem Regular.pivot (hf : Function.Injective f)
    (h : Regular f u l first n k upper lower rows divisor nextDivisor) :
    lower.coeff 0 = minor u l k := by
  apply hf
  rw [h.lower_eq 0, ← minor_map, det_pair _ _ k 0 h.regular]

theorem Regular.column_append (hf : Function.Injective f)
    (h : Regular f u l first n k upper lower rows divisor nextDivisor) :
    (rows ++ [lower]).map (·.coeff 0) = first :: (List.range (k+1)).map (minor u l) := by
  rw [List.map_append, h.column, List.range_succ, List.map_append]
  simp [h.pivot hf]

private theorem Regular.pair_ne (h : Regular f u l first n k upper lower rows divisor nextDivisor)
    (hf : Function.Injective f) (hl : lower.coeff 0 ≠ 0) :
    (pair (fun j => f (u j)) (fun j => f (l j)) k).2 0 ≠ 0 := by
  intro hz
  apply (map_ne_zero_iff f hf).mpr hl
  rw [h.lower_eq 0, hz, mul_zero]

/-- The divisor divides every numerator in the coefficient ring. -/
theorem Regular.divides (hf : Function.Injective f)
    (h : Regular f u l first n k upper lower rows divisor nextDivisor)
    (hl : lower.coeff 0 ≠ 0) (j : ℕ) :
    divisor ∣ lower.coeff 0 * upper.coeff (j+1) - upper.coeff 0 * lower.coeff (j+1) :=
  bareiss_divisor_dvd f hf _ _ (fun j => ⟨u j, rfl⟩) (fun j => ⟨l j, rfl⟩) k
    ((regular_step _ _ k).mpr ⟨h.regular, h.pair_ne hf hl⟩) upper.coeff lower.coeff divisor
    h.upper_eq h.lower_eq j

private theorem cancel_divisor (w d a b x y : K) (hd : d ≠ 0) (hb : b ≠ 0) :
    (w * b * (d * x) - d * a * (w * y)) / d = w * b * (x - a / b * y) := by
  field_simp

theorem Regular.step [Div A] [MulDivCancelClass A] (hf : Function.Injective f)
    (h : Regular f u l first n k upper lower rows divisor nextDivisor) (hk : k < n)
    (hl : lower.coeff 0 ≠ 0) :
    Regular f u l first n (k+1) lower (eliminate (n-k) upper lower divisor) (rows ++ [lower])
      nextDivisor (lower.coeff 0) := by
  let U := fun j => f (u j)
  let L := fun j => f (l j)
  have hp : (pair U L k).2 0 ≠ 0 := h.pair_ne hf hl
  have hreg : Minors.Regular U L (k+1) := (regular_step U L k).mpr ⟨h.regular, hp⟩
  have hd : f divisor ≠ 0 := (map_ne_zero_iff f hf).mpr h.divisor_ne
  have hnext (j : ℕ) : f ((eliminate (n-k) upper lower divisor).coeff j) =
      weight U L (k+1) * (pair U L (k+1)).2 j := by
    refine (Exact.map_row_div f hf _ divisor _ h.divisor_ne (h.divides hf hl) ?_ j).trans ?_
    · intro j hj
      rw [h.upper_support (j+1) (by omega), h.lower_support (j+1) (by omega)]
      ring
    · rw [map_sub, map_mul, map_mul, h.lower_eq, h.upper_eq, h.upper_eq, h.lower_eq,
        weight_step, pair_step]
      exact cancel_divisor _ _ _ _ _ _ hd hp
  refine ⟨hreg, ?_, ?_, hnext, ?_, ?_, ?_, h.column_append hf⟩
  · intro hz
    have hh := h.delayed
    rw [hz, map_zero] at hh
    exact weight_ne_zero U L k h.regular hh.symm
  · intro j
    rw [h.lower_eq, h.delayed]
    exact congrArg (fun r => weight U L k * r j) (congrArg Prod.fst (pair_step U L k)).symm
  · rw [h.lower_eq]
    exact (weight_step U L k).symm
  · intro j hj
    exact h.lower_support j (by omega)
  · intro j hj
    by_cases hz : 2*j ≤ n - k - 2
    · obtain rfl : j = 0 := by omega
      apply (map_eq_zero_iff f hf).mp
      refine (Exact.map_row_div f hf _ divisor _ h.divisor_ne (h.divides hf hl) ?_ 0).trans ?_
      · intro j hj
        rw [h.upper_support (j+1) (by omega), h.lower_support (j+1) (by omega)]
        ring
      · rw [h.upper_support 1 (by omega), h.lower_support 1 (by omega)]
        simp
    · rw [eliminate, coeff_row, ite_eq_right hz]

end RouthHurwitz.Parametric.Proofs
