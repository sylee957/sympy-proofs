import SympyProofs.RouthHurwitz.Coefficients.Domain
import SympyProofs.RouthHurwitz.Algorithms.Exact.Real
import SympyProofs.RouthHurwitz.Algorithms.Exact.Integrality
import SympyProofs.RouthHurwitz.Dense

/-! Transport the actual coefficient-domain loop to the verified real loop. -/
namespace RouthHurwitz.Exact
open Polynomial Table.Bounds Hex HexPolyTheory
variable {A : Type*} [CommRing A]

namespace Proofs
variable [Algebra A ℝ]

local notation "ι" => algebraMap A ℝ

private theorem initial_map (p : Polynomial ℝ) (coeff : ℕ → A)
    (hc : ∀ j, ι (coeff j) = p.coeff j) (parity : ℕ) :
    (initialCoefficients p.natDegree coeff parity).map ι = Exact.initial p parity := by
  apply Vector.ext
  intro j hj
  simp only [Exact.initial, initialCoefficients, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs <;> simp [hc]

variable [LinearOrder A] [SMulPosStrictMono A ℝ]

theorem algebraMap_injective : Function.Injective ι := (algebraMap_strictMono ℝ).injective

@[simp] theorem embed_eq_zero (a : A) : ι a = 0 ↔ a = 0 :=
  map_eq_zero_iff ι algebraMap_injective

theorem lt_zero_iff_embed (a : A) : a < 0 ↔ ι a < 0 := by
  simpa only [map_zero] using ((algebraMap_strictMono (α := A) ℝ).lt_iff_lt (a := a) (b := 0)).symm

private theorem repair_map {W : ℕ} (d : ℕ) (w : Fin (W+2))
    (u r : Vector A (W+1)) :
    repair d w (u.map ι) (r.map ι) =
      ((repair d w u r).1.map ι, (repair d w u r).2) := by
  have hscan : scan w (r.map ι) = scan w r := by simp [scan]
  simp only [repair, hscan, Vector.getElem_map, embed_eq_zero]
  split_ifs
  all_goals simp only [Id.run_pure, Prod.mk.injEq, and_true]
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn, Vector.getElem_map]
    split_ifs <;> simp
  · apply Vector.ext
    intro j hj
    simp [Vector.getElem_ofFn]

def mapLocals {n : ℕ} (s : Locals A n) : Locals ℝ n :=
  (s.1.map ι, s.2.1.map ι, s.2.2.1.map (Vector.map ι),
    s.2.2.2.1, s.2.2.2.2.1, ι s.2.2.2.2.2.1, ι s.2.2.2.2.2.2)

variable [Div A] [MulDivCancelClass A] [IsStrictOrderedRing A]

private theorem step_map (n k : ℕ) (s : Locals A n)
    (hex : ExactDivision ι n k (mapLocals s)) :
    mapLocals (step n k s) = step n k (mapLocals s) := by
  obtain ⟨upper, lower, rows, count, deg, divisor, nextDivisor⟩ := s
  let w : Fin (width n+1) := ⟨activeWidth n (k+2), Nat.lt_succ_of_le (activeWidth_le n _)⟩
  let raw := Vector.ofFn (fun j : Fin (width n) =>
    if hj : j.val < w then
      ((if (lower[0]'(width_pos _)) < 0 then (-1 : A) else 1) *
        (lower[0]'(width_pos _) * upper[j.val+1]'(next_index_lt n k j.val hj) -
          upper[0]'(width_pos _) * lower[j.val+1]'(next_index_lt n k j.val hj))) / divisor
    else 0)
  let rawR := Vector.ofFn (fun j : Fin (width n) =>
    if hj : j.val < w then
      (if (lower.map ι)[0]'(width_pos _) < 0 then (-1 : ℝ) else 1) *
        ((lower.map ι)[0]'(width_pos _) * (upper.map ι)[j.val+1]'(next_index_lt n k j.val hj) -
          (upper.map ι)[0]'(width_pos _) * (lower.map ι)[j.val+1]'(next_index_lt n k j.val hj)) /
          ι divisor
    else 0)
  have hd : divisor ≠ 0 := by
    intro hz
    have hh := hex.1
    simp [mapLocals, hz] at hh
  have hraw : raw.map ι = rawR := by
    apply Vector.ext
    intro j hj
    simp only [raw, rawR, Vector.getElem_map, Vector.getElem_ofFn]
    by_cases ha : j < w
    · simp only [dite_eq_left ha]
      let numerator := (if (lower[0]'(width_pos _)) < 0 then (-1 : A) else 1) *
        (lower[0]'(width_pos _) * upper[j+1]'(next_index_lt n k j ha) -
          upper[0]'(width_pos _) * lower[j+1]'(next_index_lt n k j ha))
      have hn : cellNumerator n k (mapLocals
          (upper, lower, rows, count, deg, divisor, nextDivisor)) ⟨j, ha⟩ = ι numerator := by
        by_cases hsign : ι (lower[0]'(width_pos n)) < 0 <;>
          simp [cellNumerator, mapLocals, numerator, lt_zero_iff_embed (A := A), hsign]
      obtain ⟨q, hq⟩ := hex.2.2 ⟨j, ha⟩
      rw [hn] at hq
      have hdiv : divisor ∣ numerator := ⟨q, algebraMap_injective (by simpa [mapLocals] using hq)⟩
      have hm := map_quotient ι algebraMap_injective numerator divisor hd hdiv
      simpa [numerator, lt_zero_iff_embed (A := A), apply_ite] using hm
    · simp only [dite_eq_right ha, map_zero]
  have hr := repair_map (n+1-(k+2)) w lower raw
  dsimp only [width] at hr hraw ⊢
  rw [hraw] at hr
  simp only [step, mapLocals, step]
  change ( (lower.map ι), (repair (n+1-(k+2)) w lower raw).1.map ι,
    (List.append rows [(repair (n+1-(k+2)) w lower raw).1]).map (Vector.map ι),
    count + (if (lower[0]'(width_pos n) * (repair (n+1-(k+2)) w lower raw).1[0]) < 0 then 1 else 0),
    deg || !(repair (n+1-(k+2)) w lower raw).2,
    ι (if raw[0]'(width_pos n) = 0 then 1 else nextDivisor),
    ι (if raw[0]'(width_pos n) = 0 then 1 else |lower[0]'(width_pos n)|)) =
    (lower.map ι, (repair (n+1-(k+2)) w (lower.map ι) rawR).1,
      List.append (rows.map (Vector.map ι)) [(repair (n+1-(k+2)) w (lower.map ι) rawR).1],
      count + (if (lower.map ι)[0]'(width_pos n) * (repair (n+1-(k+2)) w (lower.map ι) rawR).1[0] < 0 then 1 else 0),
      deg || !(repair (n+1-(k+2)) w (lower.map ι) rawR).2,
      (if rawR[0]'(width_pos n) = 0 then (1 : ℝ) else ι nextDivisor),
      (if rawR[0]'(width_pos n) = 0 then (1 : ℝ) else |(lower.map ι)[0]'(width_pos n)|))
  dsimp only [width] at w upper lower rows raw rawR hr hraw ⊢
  simp only [hr]
  simp only [← hraw, Vector.getElem_map, lt_zero_iff_embed (A := A), map_mul]
  have habs : ι |lower[0]'(width_pos n)| = |ι (lower[0]'(width_pos n))| := by
    by_cases h : lower[0]'(width_pos n) < 0
    · rw [abs_of_neg h, map_neg, abs_of_neg ((lt_zero_iff_embed (A := A) _).mp h)]
    · rw [abs_of_nonneg (le_of_not_gt h),
        abs_of_nonneg (le_of_not_gt (fun hh => h ((lt_zero_iff_embed (A := A) _).mpr hh)))]
  by_cases hz : raw[0]'(Nat.zero_lt_succ (n/2)) = 0
  all_goals simp only [embed_eq_zero, hz, ite_true, ite_false,
    Prod.mk.injEq, true_and]
  all_goals simp only [map_one, habs]
  all_goals repeat' first | erw [List.map_append] | erw [List.map_cons] | erw [List.map_nil]
  all_goals simp only [and_true]
  all_goals repeat' constructor

private theorem outcome_map (p : DensePoly A) (q : DensePoly ℝ)
    (hq : toPolynomial q = (toPolynomial p).map ι) :
    ((run p).signChanges, (run p).degenerate) = ((run q).signChanges, (run q).degenerate) := by
  have loop_map (p : Polynomial ℝ) (coeff : ℕ → A)
      (hc : ∀ j, ι (coeff j) = p.coeff j) (k : ℕ) (hk : k+1 ≤ p.natDegree) :
      mapLocals ((List.range k).foldl (fun s j => step p.natDegree j s)
        (start p.natDegree coeff)) =
        (List.range k).foldl (fun s j => step p.natDegree j s)
          (initialLocals p) := by
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have hu := initial_map p coeff hc 0
      have hl := initial_map p coeff hc 1
      have hr := repair_map p.natDegree ⟨width p.natDegree, Nat.lt_succ_self _⟩
        (initialCoefficients p.natDegree coeff 0) (initialCoefficients p.natDegree coeff 1)
      dsimp only [width] at hu hl hr ⊢
      simp only [hu, hl] at hr
      simp only [start, mapLocals, initialLocals_eq, Id.run_pure]
      dsimp only [width] at ⊢
      simp only [← hu, ← hl, repair_map, Vector.getElem_map, List.map_cons, List.map_nil,
        map_one, lt_zero_iff_embed (A := A), map_mul]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hi := ih (by omega)
      rw [step_map _ _ _ (by
        rw [hi]
        exact run_exact_division ι p (fun j => ⟨coeff j, (hc j).symm⟩) k (by omega)), hi]
  have hd : p.natDegree = (toPolynomial q).natDegree := by
    rw [hq, natDegree_map_eq_of_injective algebraMap_injective, natDegree_toPolynomial]
  have hc (j : ℕ) : ι (p.coeff j) = (toPolynomial q).coeff j := by
    rw [hq, coeff_map, coeff_toPolynomial]
  have hd' := natDegree_toPolynomial q
  have hc' := coeff_toPolynomial_eq q
  simp only [run_eq]
  generalize toPolynomial q = r at hd hc hd' hc'
  generalize p.natDegree = n at hd ⊢
  generalize p.coeff = coeff at hc ⊢
  generalize q.natDegree = m at hd' ⊢
  generalize q.coeff = coeff' at hc' ⊢
  subst hd hd' hc'
  by_cases hn : r.natDegree = 0
  · simp only [ite_eq_left hn, ← hc, embed_eq_zero]
  · have hi := loop_map r coeff hc (r.natDegree-1) (by omega)
    have hh := congrArg (fun s : Locals ℝ r.natDegree =>
      (s.2.2.2.1, s.2.2.2.2.1)) hi
    simp only [ite_eq_right hn]
    exact hh

end Proofs

variable [LinearOrder A] [IsStrictOrderedRing A] [Div A] [MulDivCancelClass A]
  [Algebra A ℝ] [SMulPosStrictMono A ℝ]

/-- The domain-valued loop counts complex right-half-plane roots of the real
interpretation, including multiplicities and both exceptional repairs. -/
theorem run_signChanges_correct (p : DensePoly A) (hp : p ≠ 0) :
    (run p).signChanges =
      Polynomial.rightCount (((toPolynomial p).map (algebraMap A ℝ)).map Complex.ofRealHom) := by
  have hq := toPolynomial_ofPolynomial ((toPolynomial p).map (algebraMap A ℝ))
  have h0 : ofPolynomial ((toPolynomial p).map (algebraMap A ℝ)) ≠ 0 := by
    intro h
    rw [h, toPolynomial_zero] at hq
    exact (Polynomial.map_ne_zero_iff Proofs.algebraMap_injective).mpr
      (toPolynomial_ne_zero hp) hq.symm
  have h := real_run_signChanges_correct _ h0
  rw [hq] at h
  exact (congrArg Prod.fst (Proofs.outcome_map p _ hq)).trans h

/-- Exact coefficient arithmetic decides strict stability of the polynomial
read in `ℝ`. No field division is performed by `run`. -/
theorem accepts_run_iff_hurwitzStable (p : DensePoly A) :
    accepts (run p) = true ↔ HurwitzStable ((toPolynomial p).map (algebraMap A ℝ)) := by
  have hq := toPolynomial_ofPolynomial ((toPolynomial p).map (algebraMap A ℝ))
  have h := Proofs.outcome_map p _ hq
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  have he := accepts_real_run_iff_hurwitzStable
    (ofPolynomial ((toPolynomial p).map (algebraMap A ℝ)))
  rw [hq] at he
  rwa [accepts, h1, h2]

end RouthHurwitz.Exact
