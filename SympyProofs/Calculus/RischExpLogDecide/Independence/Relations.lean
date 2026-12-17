module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Multiplicative relations, and the exponentials of `ℚ`-spans.

* **`MulRel S x`**: `x` is a nonzero rational times a product of integer powers of elements of
  `S`. It is closed under products and powers, maps along ring homomorphisms, and pulls back
  along injective ones; elements of `S` that are rational can be dropped (`MulRel.absorb`).
  Over a list `L` of nonzero elements it is a rational times `Πᵢ Lᵢ^{kᵢ}` (`MulRel.exists_list`).
* **Exponentials** (`MulRel.exp_of_mem_span`). An element `x` of the `ℚ`-span of `S ⊆ ℂ` has a
  multiple `M x`, `M ≥ 1`, with `e^{M x}` in `MulRel (exp '' S)`: clear denominators.
* **Logarithms of naturals.** `log(−1) = iπ` is outside the `ℚ`-span of the `log n` for naturals
  `n ≥ 2`, which are real, and `log n` is outside the `ℚ`-span of `log(−1)` and the `log n'` for
  naturals `n'` coprime to `n`: by the real parts, `n^M` would be a rational of `p`-adic valuation
  `0`, for a prime `p` that divides `n`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

section MulRel

variable {F G : Type*} [Field F] [CharZero F] [Field G] [CharZero G] {S T : Set F} {x y : F}

/-- `x` is a nonzero rational times a product of integer powers of elements of `S`. -/
def MulRel (S : Set F) (x : F) : Prop :=
  ∃ (r : ℚ) (l : List (F × ℤ)), r ≠ 0 ∧ (∀ p ∈ l, p.1 ∈ S) ∧
    x = r * (l.map fun p => p.1 ^ p.2).prod

omit [CharZero F] in
theorem MulRel.ratCast {q : ℚ} (hq : q ≠ 0) : MulRel S (q : F) :=
  ⟨q, [], hq, by simp, by simp⟩

omit [CharZero F] in
theorem MulRel.one : MulRel S (1 : F) := by simpa using MulRel.ratCast (S := S) one_ne_zero

omit [CharZero F] in
theorem MulRel.of_mem (hx : x ∈ S) : MulRel S x :=
  ⟨1, [(x, 1)], one_ne_zero, by simpa using hx, by simp⟩

theorem MulRel.mul : MulRel S x → MulRel S y → MulRel S (x * y)
  | ⟨r, l, hr, hl, hx⟩, ⟨r', l', hr', hl', hy⟩ =>
    ⟨r * r', l ++ l', mul_ne_zero hr hr', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p),
      by rw [hx, hy, List.map_append, List.prod_append, Rat.cast_mul]; ring⟩

omit [CharZero F] in
theorem list_prod_zpow (l : List (F × ℤ)) (n : ℤ) :
    (l.map fun p => p.1 ^ p.2).prod ^ n = (l.map fun p => p.1 ^ (p.2 * n)).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.prod_cons, mul_zpow, ih, zpow_mul]

theorem MulRel.zpow (n : ℤ) : MulRel S x → MulRel S (x ^ n)
  | ⟨r, l, hr, hl, hx⟩ =>
    ⟨r ^ n, l.map fun p => (p.1, p.2 * n), zpow_ne_zero n hr, fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hl q hq, by rw [hx, mul_zpow, list_prod_zpow, Rat.cast_zpow, List.map_map]; rfl⟩

theorem MulRel.pow (n : ℕ) (h : MulRel S x) : MulRel S (x ^ n) := by
  simpa using h.zpow n

omit [CharZero F] in
theorem MulRel.mono (hST : S ⊆ T) : MulRel S x → MulRel T x
  | ⟨r, l, hr, hl, hx⟩ => ⟨r, l, hr, fun p hp => hST (hl p hp), hx⟩

theorem MulRel.list_prod {l : List (F × ℤ)} (hl : ∀ p ∈ l, MulRel S p.1) :
    MulRel S (l.map fun p => p.1 ^ p.2).prod := by
  induction l with
  | nil => simpa using MulRel.one
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons]
    exact ((hl p List.mem_cons_self).zpow _).mul (ih fun q hq => hl q (List.mem_cons_of_mem p hq))

/-- A relation is one in what it is made of. -/
theorem MulRel.trans (h : MulRel S x) (hS : ∀ s ∈ S, MulRel T s) : MulRel T x := by
  obtain ⟨r, l, hr, hl, rfl⟩ := h
  exact (MulRel.ratCast hr).mul (MulRel.list_prod fun p hp => hS _ (hl p hp))

/-- **Rational elements drop out.** -/
theorem MulRel.absorb (hT : ∀ t ∈ T, ∃ q : ℚ, q ≠ 0 ∧ t = q) (h : MulRel (S ∪ T) x) :
    MulRel S x :=
  h.trans fun s hs => hs.elim MulRel.of_mem fun ht => by
    obtain ⟨q, hq, rfl⟩ := hT s ht
    exact MulRel.ratCast hq

omit [CharZero F] [CharZero G] in
theorem MulRel.map (f : F →+* G) : MulRel S x → MulRel (f '' S) (f x)
  | ⟨r, l, hr, hl, hx⟩ =>
    ⟨r, l.map fun p => (f p.1, p.2), hr, fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨q.1, hl q hq, rfl⟩, by
      rw [hx, map_mul, map_ratCast, map_list_prod, List.map_map, List.map_map]
      congr 2
      exact List.map_congr_left fun p _ => by simp⟩

omit [CharZero G] in
/-- **Pulling back** along an injective homomorphism. -/
theorem MulRel.of_map (f : F →+* G) (h : MulRel (f '' S) (f x)) : MulRel S x := by
  obtain ⟨r, l, hr, hl, hx⟩ := h
  have key : ∀ l : List (G × ℤ), (∀ p ∈ l, p.1 ∈ f '' S) →
      ∃ y, MulRel S y ∧ f y = (l.map fun p => p.1 ^ p.2).prod := by
    intro l hl
    induction l with
    | nil => exact ⟨1, MulRel.one, by simp⟩
    | cons p l ih =>
      obtain ⟨y, hy, hfy⟩ := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      obtain ⟨s, hs, hfs⟩ := hl p List.mem_cons_self
      exact ⟨s ^ p.2 * y, ((MulRel.of_mem hs).zpow _).mul hy, by simp [hfs, hfy]⟩
  obtain ⟨y, hy, hfy⟩ := key l hl
  have : x = r * y := f.injective (by rw [hx, map_mul, map_ratCast, hfy])
  exact this ▸ (MulRel.ratCast hr).mul hy

/-- A relation over a field lies in it. -/
theorem MulRel.mem_intermediateField {L : IntermediateField ℚ F} (hS : S ⊆ L) :
    MulRel S x → x ∈ L
  | ⟨r, l, hr, hl, hx⟩ => by
    have hr' : (r : F) ∈ L := by simp
    exact hx ▸ L.mul_mem hr' (list_prod_mem fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact zpow_mem (hS (hl p hp)) _)

omit [CharZero F] in
theorem list_prod_eq_zpow {a : F} (ha : a ≠ 0) :
    ∀ {l : List (F × ℤ)}, (∀ p ∈ l, p.1 = a) →
      (l.map fun p => p.1 ^ p.2).prod = a ^ (l.map Prod.snd).sum
  | [], _ => by simp
  | p :: l, h => by
    rw [List.map_cons, List.prod_cons, list_prod_eq_zpow ha fun q hq =>
      h q (List.mem_cons_of_mem p hq), h p List.mem_cons_self, List.map_cons, List.sum_cons,
      zpow_add₀ ha]

omit [CharZero F] in
/-- **A relation over a list** of nonzero elements is a rational times `Πᵢ Lᵢ^{kᵢ}`. -/
theorem MulRel.exists_list {L : List F} (hL : ∀ y ∈ L, y ≠ 0) (h : MulRel {y | y ∈ L} x) :
    ∃ r : ℚ, r ≠ 0 ∧ ∃ ks : List ℤ, ks.length = L.length ∧
      x = r * (List.zipWith (fun y k => y ^ k) L ks).prod := by
  classical
  obtain ⟨r, l, hr, hl, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  suffices key : ∀ (L : List F), (∀ y ∈ L, y ≠ 0) → ∀ l : List (F × ℤ), (∀ p ∈ l, p.1 ∈ L) →
      ∃ ks : List ℤ, ks.length = L.length ∧
        (l.map fun p => p.1 ^ p.2).prod = (List.zipWith (fun y k => y ^ k) L ks).prod by
    obtain ⟨ks, hks, he⟩ := key L hL l hl
    exact ⟨ks, hks, by rw [he]⟩
  intro L hL
  induction L with
  | nil =>
    intro l hl
    refine ⟨[], rfl, ?_⟩
    cases l with
    | nil => simp
    | cons p l => exact absurd (hl p List.mem_cons_self) List.not_mem_nil
  | cons a L ih =>
    intro l hl
    obtain ⟨ks, hks, he⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem a hy))
      (l.filter fun p => decide (p.1 ≠ a)) fun p hp => by
        obtain ⟨hp, hpa⟩ := List.mem_filter.1 hp
        exact (List.mem_cons.1 (hl p hp)).resolve_left (by simpa using hpa)
    refine ⟨((l.filter fun p => decide (p.1 = a)).map Prod.snd).sum :: ks, by simp [hks], ?_⟩
    rw [List.zipWith_cons_cons, List.prod_cons, ← he, ← list_prod_eq_zpow
      (hL a List.mem_cons_self) fun p hp => by simpa using (List.mem_filter.1 hp).2,
      ← List.prod_map_filter_mul_prod_map_filter_not (p := fun p => decide (p.1 = a))]
    congr 3

end MulRel

section Span

variable {F : Type*} [Field F] [CharZero F]

/-- **A `ℚ`-span over a list** is a sum `Σᵢ qᵢ Lᵢ`. -/
theorem exists_list_of_mem_span {L : List F} {x : F}
    (h : x ∈ Submodule.span ℚ {y | y ∈ L}) :
    ∃ qs : List ℚ, qs.length = L.length ∧
      x = (List.zipWith (fun (q : ℚ) y => (q : F) * y) qs L).sum := by
  induction L generalizing x with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    simpa using h
  | cons a L ih =>
    have hs : {y | y ∈ a :: L} = insert a {y | y ∈ L} := by ext; simp
    rw [hs, Submodule.mem_span_insert] at h
    obtain ⟨q, z, hz, rfl⟩ := h
    obtain ⟨qs, hqs, rfl⟩ := ih hz
    exact ⟨q :: qs, by simp [hqs], by simp [Rat.smul_def]⟩

end Span

section Exp

open Complex

/-- **Exponentials of a `ℚ`-span.** A multiple `M x`, `M ≥ 1`, of an element of the `ℚ`-span of
`S` has `e^{M x}` a relation over `exp '' S`. -/
theorem MulRel.exp_of_mem_span {S : Set ℂ} {x : ℂ} (h : x ∈ Submodule.span ℚ S) :
    ∃ M : ℕ, M ≠ 0 ∧ MulRel (exp '' S) (exp (M * x)) := by
  induction h using Submodule.span_induction with
  | mem s hs =>
    exact ⟨1, one_ne_zero,
      by simpa using MulRel.of_mem (S := exp '' S) (Set.mem_image_of_mem exp hs)⟩
  | zero => exact ⟨1, one_ne_zero, by simpa using MulRel.one⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, hx⟩ := hx
    obtain ⟨N, hN, hy⟩ := hy
    refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
    have : exp ((M * N : ℕ) * (x + y)) = exp (M * x) ^ N * exp (N * y) ^ M := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    exact this ▸ (hx.pow N).mul (hy.pow M)
  | smul q x _ hx =>
    obtain ⟨M, hM, hx⟩ := hx
    refine ⟨q.den * M, mul_ne_zero q.den_nz hM, ?_⟩
    have : exp ((q.den * M : ℕ) * (q • x)) = exp (M * x) ^ q.num := by
      rw [← exp_int_mul]
      congr 1
      have hq : (q.den : ℂ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
      rw [Rat.smul_def]
      push_cast
      linear_combination (M * x) * hq
    exact this ▸ hx.zpow _

/-- The logarithms of nonzero rationals. -/
def ratLogs : Set ℂ := {z | ∃ q : ℚ, q ≠ 0 ∧ z = log q}

/-- **Exponentials of a `ℚ`-span with rational logarithms.** Their exponentials are rational, so
they drop out. -/
theorem MulRel.exp_of_mem_span_ratLogs {S : Set ℂ} {x : ℂ}
    (h : x ∈ Submodule.span ℚ (S ∪ ratLogs)) :
    ∃ M : ℕ, M ≠ 0 ∧ MulRel (exp '' S) (exp (M * x)) := by
  obtain ⟨M, hM, h⟩ := MulRel.exp_of_mem_span h
  refine ⟨M, hM, MulRel.absorb (T := exp '' ratLogs) ?_ (by rwa [← Set.image_union])⟩
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨q, hq, exp_log (by exact_mod_cast hq)⟩

end Exp

section Naturals

open Complex

/-- The logarithms of the naturals `n ≥ 2`. -/
def natLogs : Set ℂ := {z | ∃ n : ℕ, 2 ≤ n ∧ z = log n}

theorem im_eq_zero_of_mem_span {x : ℂ} (h : x ∈ Submodule.span ℚ natLogs) : x.im = 0 := by
  induction h using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨n, -, rfl⟩ := hs
    rw [log_im, arg_eq_zero_iff]
    simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul q x _ hx => simp [Rat.smul_def, hx]

/-- **`iπ` is not a combination of the `log n`**, which are real. -/
theorem log_neg_one_not_mem_span : log (-1) ∉ Submodule.span ℚ natLogs := fun h => by
  have := im_eq_zero_of_mem_span h
  rw [log_neg_one, mul_im, I_re, I_im] at this
  simp [Real.pi_ne_zero] at this

/-- **`log n` is not a combination of `iπ` and the logarithms of naturals coprime to `n`.** -/
theorem log_nat_not_mem_span {n : ℕ} (hn : 2 ≤ n) :
    log n ∉ Submodule.span ℚ ({z | ∃ n' : ℕ, 2 ≤ n' ∧ Nat.gcd n' n = 1 ∧ z = log n'} ∪
      {log (-1)}) := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hp
  intro h
  have key : ∀ x ∈ Submodule.span ℚ ({z | ∃ n' : ℕ, 2 ≤ n' ∧ Nat.gcd n' n = 1 ∧ z = log n'} ∪
      {log (-1)}), ∃ M : ℕ, M ≠ 0 ∧ ∃ r : ℚ, 0 < r ∧ padicValRat p r = 0 ∧
        ((M : ℂ) * x).re = Real.log r := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      refine ⟨1, one_ne_zero, ?_⟩
      rcases hs with ⟨n', hn', hco, rfl⟩ | hs
      · refine ⟨n', by exact_mod_cast (by omega : 0 < n'), ?_, ?_⟩
        · rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd, Nat.cast_zero]
          intro hpn'
          have := Nat.dvd_gcd hpn' (Nat.minFac_dvd n)
          rw [hco, Nat.dvd_one] at this
          exact hp.one_lt.ne' this
        · simp [log_re]
      · rw [Set.mem_singleton_iff.1 hs]
        exact ⟨1, one_pos, by simp, by simp [log_re]⟩
    | zero => exact ⟨1, one_ne_zero, 1, one_pos, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM, r, hr, hrv, hx⟩ := hx
      obtain ⟨N, hN, r', hr', hrv', hy⟩ := hy
      refine ⟨M * N, mul_ne_zero hM hN, r ^ N * r' ^ M, by positivity, ?_, ?_⟩
      · rw [padicValRat.mul (by positivity) (by positivity), padicValRat.pow, padicValRat.pow,
          hrv, hrv']
        simp
      · push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← hx, ← hy]
        simp only [mul_re, mul_im, natCast_re, natCast_im, add_re, add_im]
        ring
    | smul q x _ hx =>
      obtain ⟨M, hM, r, hr, hrv, hx⟩ := hx
      refine ⟨q.den * M, mul_ne_zero q.den_nz hM, r ^ q.num, zpow_pos hr _, by simp [hrv], ?_⟩
      have hq : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
      push_cast
      rw [Real.log_zpow, ← hx, Rat.smul_def]
      simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, ratCast_re, ratCast_im,
        mul_im, mul_zero, add_zero]
      linear_combination (M * x.re) * hq
  obtain ⟨M, hM, r, hr, hrv, hx⟩ := key _ h
  have h1 : ((M : ℂ) * log n).re = Real.log ((n : ℝ) ^ M) := by
    rw [Real.log_pow]
    simp [log_re]
  rw [h1] at hx
  have h2 : (n : ℝ) ^ M = r :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos (by exact_mod_cast (by omega : 0 < n)) M))
      (Set.mem_Ioi.2 (by exact_mod_cast hr)) hx
  have h3 : (n : ℚ) ^ M = r := by exact_mod_cast h2
  have hv := one_le_multiplicity_of_dvd (p := p) (by omega : n ≠ 0) (Nat.minFac_dvd n)
  rw [← h3, padicValRat.pow, padicValRat.of_nat] at hrv
  simp only [mul_eq_zero, Nat.cast_eq_zero, hM, false_or] at hrv
  omega

end Naturals

end SympyProofs.Calculus.RischExpLogDecide
