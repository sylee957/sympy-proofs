import SympyProofs.PIDStability.Turn
import SympyProofs.PIDStability.Program

/-!
# Counting half-planes from signs on the imaginary axis

Let `f` be a real polynomial with `f(iω) = P(ω²) + iω r(ω²)` and no root on the imaginary axis. The
number of its roots in the left half-plane minus the number in the right one is
`index gaps signs`, where `gaps` holds the sign of `r` between consecutive positive roots and
`signs`
holds the sign of `P` at zero, at each positive root of `r`, and at infinity.

This is the generalized Hermite–Biehler theorem. Between two consecutive roots the argument of
`f(iω)` stays in one half-turn, so its change is read off from the signs at both ends.
-/

namespace PIDStability
open Filter Topology Polynomial

/-- The sign of a real number, as an integer. -/
noncomputable def sgn (x : ℝ) : ℤ := SignType.sign x

theorem sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by simp [sgn, h]
theorem sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := by simp [sgn, h]
@[simp] theorem sgn_zero : sgn 0 = 0 := by simp [sgn]
theorem sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by simp [sgn, sign_mul]
theorem sgn_eq_zero {x : ℝ} : sgn x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sgn_neg h, h.ne]
  · simp [h]
  · simp [sgn_pos h, h.ne']

/-- `P` and `r` are the two parts of `f` on the imaginary axis. -/
def OnAxis (f P r : ℝ[X]) : Prop := ∀ ω : ℝ,
  (f.map Complex.ofRealHom).eval (Complex.I * ω) =
    ((P.eval (ω ^ 2) : ℝ) : ℂ) + Complex.I * ω * (r.eval (ω ^ 2) : ℝ)

/-- A continuous argument `θ` for a path with real part `P(ω²)` and imaginary part `ω r(ω²)`, up to
the constant sign `k`. -/
structure Phase (P r : ℝ[X]) (k : ℝ) (θ : ℝ → ℝ) : Prop where
  continuous : Continuous θ
  unit : k = 1 ∨ k = -1
  polar : ∀ ω, ∃ ρ : ℝ, 0 < ρ ∧ P.eval (ω ^ 2) = k * ρ * Real.cos (θ ω) ∧
    ω * r.eval (ω ^ 2) = k * ρ * Real.sin (θ ω)

theorem sgn_of_eq {k ρ x y : ℝ} (hk : k = 1 ∨ k = -1) (hρ : 0 < ρ) (h : x = k * ρ * y) :
    (sgn x : ℝ) = k * sgn y := by
  rw [h, sgn_mul, sgn_mul, sgn_pos hρ]
  rcases hk with rfl | rfl
  · simp [sgn_pos one_pos]
  · simp [sgn_neg (show (-1 : ℝ) < 0 by norm_num)]

namespace Phase
variable {P r : ℝ[X]} {k : ℝ} {θ : ℝ → ℝ} (H : Phase P r k θ)
include H

theorem sq_unit : k * k = 1 := by rcases H.unit with h | h <;> rw [h] <;> norm_num

theorem sin_eq_zero {ω : ℝ} (h : ω * r.eval (ω ^ 2) = 0) : Real.sin (θ ω) = 0 := by
  obtain ⟨ρ, hρ, -, hs⟩ := H.polar ω
  rw [h] at hs
  have hk : k ≠ 0 := by rcases H.unit with h | h <;> rw [h] <;> norm_num
  exact (mul_eq_zero.mp hs.symm).resolve_left (mul_ne_zero hk hρ.ne')

theorem sin_ne_zero {ω : ℝ} (h : ω * r.eval (ω ^ 2) ≠ 0) : Real.sin (θ ω) ≠ 0 := by
  obtain ⟨ρ, -, -, hs⟩ := H.polar ω
  intro h0
  rw [h0, mul_zero] at hs
  exact h hs

/-- Where the imaginary part vanishes, the cosine is the sign of the real part. -/
theorem sgn_real {ω : ℝ} (h : Real.sin (θ ω) = 0) :
    (sgn (P.eval (ω ^ 2)) : ℝ) = k * Real.cos (θ ω) := by
  obtain ⟨ρ, hρ, hc, -⟩ := H.polar ω
  rw [sgn_of_eq H.unit hρ hc]
  rcases Real.sin_eq_zero_iff_cos_eq.mp h with h | h
  · rw [h, sgn_pos one_pos]; norm_num
  · rw [h, sgn_neg (by norm_num)]; norm_num

theorem sgn_imag {ω : ℝ} (hω : 0 < ω) :
    (sgn (r.eval (ω ^ 2)) : ℝ) = k * sgn (Real.sin (θ ω)) := by
  obtain ⟨ρ, hρ, -, hs⟩ := H.polar ω
  rw [← sgn_of_eq H.unit hρ hs, sgn_mul, sgn_pos hω, one_mul]

/-- The change of the argument between two positions that bound a gap without roots of `r`. -/
theorem gap {s : Set ℝ} (hs : IsPreconnected s) {m : ℝ} (hm : m ∈ s)
    (h0 : ∀ x ∈ s, 0 < x ∧ r.eval (x ^ 2) ≠ 0) {x y : ℝ}
    (hx : ∀ n : ℤ, (∀ z ∈ s, n * Real.pi < θ z ∧ θ z < (n + 1) * Real.pi) →
      n * Real.pi ≤ x ∧ x ≤ (n + 1) * Real.pi)
    (hy : ∀ n : ℤ, (∀ z ∈ s, n * Real.pi < θ z ∧ θ z < (n + 1) * Real.pi) →
      n * Real.pi ≤ y ∧ y ≤ (n + 1) * Real.pi)
    (hx' : Real.sin x = 0 ∨ Real.cos x = 0) (hy' : Real.sin y = 0 ∨ Real.cos y = 0) :
    y - x = Real.pi / 2 *
      (sgn (r.eval (m ^ 2)) * (k * Real.cos x - k * Real.cos y)) := by
  obtain ⟨n, hn⟩ := exists_halfTurn H.continuous hs hm fun z hz =>
    H.sin_ne_zero (mul_ne_zero (h0 z hz).1.ne' (h0 z hz).2)
  have ex := eq_of_mem_halfTurn (hx n hn).1 (hx n hn).2 hx'
  have ey := eq_of_mem_halfTurn (hy n hn).1 (hy n hn).2 hy'
  have es : (sgn (Real.sin (θ m)) : ℝ) = (-1) ^ n := sign_sin_halfTurn (hn m hm).1 (hn m hm).2
  rw [H.sgn_imag (h0 m hm).1, es]
  linear_combination ey - ex - Real.pi / 2 * (-1) ^ n * (Real.cos x - Real.cos y) * H.sq_unit

end Phase

/-- `gaps` lists the sign of `r` at some point of each gap after `a` cut out by the given roots. -/
def Gaps (r : ℝ[X]) : ℝ → List ℝ → List ℤ → Prop
  | a, [], es => ∃ t, a < t ∧ es = [sgn (r.eval t)]
  | a, u :: us, es => ∃ t, a < t ∧ t < u ∧ ∃ es', es = sgn (r.eval t) :: es' ∧ Gaps r u us es'

theorem Phase.index_eq {P r : ℝ[X]} {k : ℝ} {θ : ℝ → ℝ} (H : Phase P r k θ) {L : ℝ}
    (hL : Tendsto θ atTop (𝓝 L)) (hL' : Real.sin L = 0 ∨ Real.cos L = 0) {last : ℤ}
    (hlast : (last : ℝ) = k * Real.cos L) (us : List ℝ) :
    ∀ (a : ℝ) (es : List ℤ), 0 ≤ a → Real.sin (θ (√a)) = 0 → (a :: us).Pairwise (· < ·) →
      (∀ u ∈ us, r.eval u = 0) → (∀ x, a < x → r.eval x = 0 → x ∈ us) → Gaps r a us es →
      L - θ (√a) = Real.pi / 2 *
        index es (sgn (P.eval a) :: (us.map fun u => sgn (P.eval u)) ++ [last]) := by
  induction us with
  | nil =>
    intro a es ha hs _ _ hall ⟨t, hat, hes⟩
    have h := H.gap (s := Set.Ioi (√a)) isPreconnected_Ioi (m := √t)
      (Real.sqrt_lt_sqrt ha hat) (fun x hx => by
        have hx0 : 0 < x := (Real.sqrt_nonneg a).trans_lt hx
        refine ⟨hx0, fun h => ?_⟩
        simpa using hall _ ((Real.sqrt_lt' hx0).mp hx) h)
      (x := θ (√a)) (y := L)
      (fun n hn => by
        have hc := (H.continuous.tendsto (√a)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (√a)))
        exact ⟨ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun z hz => (hn z hz).1.le),
          le_of_tendsto hc (eventually_nhdsWithin_of_forall fun z hz => (hn z hz).2.le)⟩)
      (fun n hn =>
        ⟨ge_of_tendsto hL ((eventually_gt_atTop (√a)).mono fun z hz => (hn z hz).1.le),
          le_of_tendsto hL ((eventually_gt_atTop (√a)).mono fun z hz => (hn z hz).2.le)⟩)
      (Or.inl hs) hL'
    have hr := H.sgn_real hs
    rw [Real.sq_sqrt ha] at hr
    rw [Real.sq_sqrt (ha.trans hat.le)] at h
    rw [h, hes]
    simp only [List.map_nil, List.cons_append, List.nil_append, index, add_zero]
    push_cast
    rw [hr, hlast]
  | cons u us ih =>
    intro a es ha hs hp hroot hall ⟨t, hat, htu, es', hes, hg⟩
    have hau : a < u := hat.trans htu
    have hu : 0 ≤ u := ha.trans hau.le
    have hsu : Real.sin (θ (√u)) = 0 := H.sin_eq_zero (by
      rw [Real.sq_sqrt hu, hroot u (by simp), mul_zero])
    have hp' := List.pairwise_cons.mp hp
    have hp'' := List.pairwise_cons.mp hp'.2
    have hrest := ih u es' hu hsu hp'.2 (fun v hv => hroot v (by simp [hv]))
      (fun x hx h => by
        rcases List.mem_cons.mp (hall x (hau.trans hx) h) with h' | h'
        · exact absurd h' hx.ne'
        · exact h') hg
    have hne : (Set.Ioo (√a) (√u)).Nonempty := ⟨√t, Real.sqrt_lt_sqrt ha hat,
      Real.sqrt_lt_sqrt (ha.trans hat.le) htu⟩
    have hlt : √a < √u := Real.sqrt_lt_sqrt ha hau
    have h := H.gap (s := Set.Ioo (√a) (√u)) isPreconnected_Ioo (m := √t)
      ⟨Real.sqrt_lt_sqrt ha hat, Real.sqrt_lt_sqrt (ha.trans hat.le) htu⟩ (fun x hx => by
        have hx0 : 0 < x := (Real.sqrt_nonneg a).trans_lt hx.1
        refine ⟨hx0, fun h => ?_⟩
        have h1 : a < x ^ 2 := (Real.sqrt_lt' hx0).mp hx.1
        have h2 : x ^ 2 < u := (Real.lt_sqrt hx0.le).mp hx.2
        rcases List.mem_cons.mp (hall _ h1 h) with h' | h'
        · exact h2.ne h'
        · exact (h2.trans (hp''.1 _ h')).false)
      (x := θ (√a)) (y := θ (√u))
      (fun n hn => by
        have hc := (H.continuous.tendsto (√a)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (√a)))
        have he : ∀ᶠ z in 𝓝[>] (√a), z ∈ Set.Ioo (√a) (√u) := Ioo_mem_nhdsGT hlt
        exact ⟨ge_of_tendsto hc (he.mono fun z hz => (hn z hz).1.le),
          le_of_tendsto hc (he.mono fun z hz => (hn z hz).2.le)⟩)
      (fun n hn => by
        have hc := (H.continuous.tendsto (√u)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (√u)))
        have he : ∀ᶠ z in 𝓝[<] (√u), z ∈ Set.Ioo (√a) (√u) := Ioo_mem_nhdsLT hlt
        exact ⟨ge_of_tendsto hc (he.mono fun z hz => (hn z hz).1.le),
          le_of_tendsto hc (he.mono fun z hz => (hn z hz).2.le)⟩)
      (Or.inl hs) (Or.inl hsu)
    have hra := H.sgn_real hs
    have hru := H.sgn_real hsu
    rw [Real.sq_sqrt ha] at hra
    rw [Real.sq_sqrt hu] at hru
    rw [Real.sq_sqrt (ha.trans hat.le), ← hra, ← hru] at h
    rw [hes]
    simp only [List.map_cons, List.cons_append, index] at hrest ⊢
    push_cast at hrest ⊢
    linear_combination hrest + h

/-- The sign of the real part at infinity. -/
noncomputable def lastSign (f : ℝ[X]) : ℤ :=
  if f.natDegree % 2 = 0 then alternate (f.natDegree / 2) * sgn f.leadingCoeff else 0

theorem alternate_eq (k : ℕ) : alternate k = (-1) ^ k := by
  unfold alternate
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, (Nat.even_iff.mpr h).neg_one_pow]
  · rw [ite_eq_right (by omega), (Nat.odd_iff.mpr h).neg_one_pow]

theorem conj_roots (f : ℝ[X]) : ((f.map Complex.ofRealHom).roots.map (starRingEnd ℂ)) =
    (f.map Complex.ofRealHom).roots := by
  rw [← (IsAlgClosed.splits _).roots_map_of_injective (starRingEnd ℂ).injective, Polynomial.map_map]
  congr 2

/-- A real polynomial without roots on the imaginary axis has a phase with a known limit. -/
theorem exists_phase {f P r : ℝ[X]} (hf : f ≠ 0)
    (hax : ∀ z ∈ (f.map Complex.ofRealHom).roots, z.re ≠ 0) (h : OnAxis f P r) :
    ∃ (k : ℝ) (θ : ℝ → ℝ) (L : ℝ), Phase P r k θ ∧ θ 0 = 0 ∧ Tendsto θ atTop (𝓝 L) ∧
      L = Real.pi / 2 * (f.natDegree - 2 * rightCount (f.map Complex.ofRealHom) : ℤ) ∧
      (Real.sin L = 0 ∨ Real.cos L = 0) ∧ (lastSign f : ℝ) = k * Real.cos L := by
  classical
  set s := (f.map Complex.ofRealHom).roots with hs
  set R := rightCount (f.map Complex.ofRealHom) with hR
  have hRs : (s.filter fun z => 0 < z.re).card = R := by
    simp only [hR, rightCount, regionCount, ← hs]
  have hcard : s.card = f.natDegree := by
    rw [hs, ← (IsAlgClosed.splits (f.map Complex.ofRealHom)).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  obtain ⟨σ, hσ, hprod⟩ := sign_prod s hax
  set k : ℝ := sgn f.leadingCoeff * (-1) ^ R with hk
  have hunit : k = 1 ∨ k = -1 := by
    rcases lt_or_gt_of_ne hlc with h' | h' <;> rcases neg_one_pow_eq_or ℝ R with e | e <;>
      simp [hk, sgn_neg, sgn_pos, h', e]
  have habs : f.leadingCoeff = sgn f.leadingCoeff * |f.leadingCoeff| := by
    rcases lt_or_gt_of_ne hlc with h' | h'
    · rw [sgn_neg h', abs_of_neg h']; simp
    · rw [sgn_pos h', abs_of_pos h']; simp
  have hpolar (ω : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ P.eval (ω ^ 2) = k * ρ * Real.cos (turn s ω) ∧
      ω * r.eval (ω ^ 2) = k * ρ * Real.sin (turn s ω) := by
    obtain ⟨τ, hτ, hp⟩ := prod_polar s hax ω
    refine ⟨|f.leadingCoeff| * σ * τ, by positivity, ?_⟩
    have he := h ω
    rw [(IsAlgClosed.splits (f.map Complex.ofRealHom)).eval_eq_prod_roots, ← hs, hp, hprod, hRs,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      leadingCoeff_map_of_injective Complex.ofRealHom.injective, Complex.ofRealHom_eq_coe] at he
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_cos, -Complex.ofReal_sin]
      at h1 h2
    constructor
    · rw [← h1]
      conv_lhs => rw [habs]
      ring
    · rw [← h2]
      conv_lhs => rw [habs]
      ring
  have h0 : turn s 0 = 0 := by
    have := turn_conj s 0
    rw [conj_roots] at this
    rw [neg_zero] at this
    linarith
  have hlim := tendsto_turn s hax
  rw [hcard, hRs] at hlim
  have hcos : Real.cos (Real.pi / 2 * ((f.natDegree : ℤ) - 2 * R : ℤ)) =
      (-1) ^ R * Real.cos (f.natDegree * Real.pi / 2) := by
    have : Real.pi / 2 * ((f.natDegree : ℤ) - 2 * R : ℤ) =
        f.natDegree * Real.pi / 2 - R * Real.pi := by push_cast; ring
    rw [this, Real.cos_sub_nat_mul_pi]
  refine ⟨k, turn s, _, ⟨continuous_turn s, hunit, hpolar⟩, h0, hlim, rfl, ?_, ?_⟩
  · have hdouble : Real.sin (2 * (Real.pi / 2 * ((f.natDegree : ℤ) - 2 * R : ℤ))) = 0 := by
      rw [← mul_assoc, mul_div_cancel₀ _ two_ne_zero, mul_comm, Real.sin_int_mul_pi]
    rw [Real.sin_two_mul] at hdouble
    simpa using hdouble
  · rw [hcos, hk]
    have hsq : ((-1 : ℝ) ^ R) * (-1) ^ R = 1 := by rw [← mul_pow]; norm_num
    rw [show (sgn f.leadingCoeff : ℝ) * (-1) ^ R * ((-1) ^ R * Real.cos (f.natDegree * Real.pi / 2))
      = sgn f.leadingCoeff * Real.cos (f.natDegree * Real.pi / 2) * ((-1) ^ R * (-1) ^ R) by ring,
      hsq, mul_one, lastSign]
    rcases Nat.even_or_odd' f.natDegree with ⟨j, hj | hj⟩
    · rw [ite_eq_left (by omega), alternate_eq, hj, show 2 * j / 2 = j by omega,
        show ((2 * j : ℕ) : ℝ) * Real.pi / 2 = j * Real.pi by push_cast; ring, Real.cos_nat_mul_pi]
      push_cast
      ring
    · rw [ite_eq_right (by omega), hj,
        show ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 = j * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
      simp

/-- The generalized Hermite–Biehler theorem: left roots minus right roots, from signs on the
imaginary axis. -/
theorem rootBalance_eq_index {f P r : ℝ[X]} (hf : f ≠ 0)
    (hax : ∀ z ∈ (f.map Complex.ofRealHom).roots, z.re ≠ 0) (h : OnAxis f P r)
    {us : List ℝ} {es : List ℤ} (hsort : (0 :: us).Pairwise (· < ·))
    (hroot : ∀ u ∈ us, r.eval u = 0) (hall : ∀ x, 0 < x → r.eval x = 0 → x ∈ us)
    (hg : Gaps r 0 us es) :
    (f.natDegree - 2 * rightCount (f.map Complex.ofRealHom) : ℤ) =
      index es (sgn (P.eval 0) :: (us.map fun u => sgn (P.eval u)) ++ [lastSign f]) := by
  obtain ⟨k, θ, L, H, h0, hL, hLe, hL', hlast⟩ := exists_phase hf hax h
  have he := H.index_eq hL hL' hlast us 0 es le_rfl (by rw [Real.sqrt_zero, h0, Real.sin_zero])
    hsort hroot hall hg
  rw [Real.sqrt_zero, h0, sub_zero, hLe] at he
  exact_mod_cast mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) he

/-- If the imaginary part vanishes identically, the two half-planes hold equally many roots. -/
theorem rootBalance_eq_zero {f P : ℝ[X]} (hf : f ≠ 0)
    (hax : ∀ z ∈ (f.map Complex.ofRealHom).roots, z.re ≠ 0) (h : OnAxis f P 0) :
    (f.natDegree - 2 * rightCount (f.map Complex.ofRealHom) : ℤ) = 0 := by
  obtain ⟨k, θ, L, H, h0, hL, hLe, -, -⟩ := exists_phase hf hax h
  have hs (ω : ℝ) : Real.sin (θ ω) = 0 := H.sin_eq_zero (by simp)
  have hconst (ω : ℝ) : θ ω = 0 := by
    have hconn : (Set.range θ).OrdConnected := (isPreconnected_range H.continuous).ordConnected
    by_contra hne
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (hs ω)
    have hp := Real.pi_pos
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      obtain ⟨y, hy⟩ := hconn.out ⟨ω, rfl⟩ ⟨0, h0⟩ (⟨by nlinarith, by linarith⟩ :
        -(Real.pi / 2) ∈ Set.Icc (θ ω) 0)
      have := hs y
      rw [hy, Real.sin_neg, Real.sin_pi_div_two] at this
      norm_num at this
    · exact hne (by rw [← hn, hn0]; simp)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      obtain ⟨y, hy⟩ := hconn.out ⟨0, h0⟩ ⟨ω, rfl⟩ (⟨by linarith, by nlinarith⟩ :
        Real.pi / 2 ∈ Set.Icc 0 (θ ω))
      have := hs y
      rw [hy, Real.sin_pi_div_two] at this
      norm_num at this
  have hz : L = 0 := tendsto_nhds_unique hL (by simp [funext hconst])
  rw [hLe] at hz
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left (by positivity)

end PIDStability
