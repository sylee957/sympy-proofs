module

public import SympyProofs.Calculus.RischExpLogDecide.Point.Program
public import SympyProofs.Calculus.RischExpLogDecide.Constants.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Schanuel

/-! A point decided regular is regular under Schanuel's conjecture, a point with a zero argument
is not, regular points form an open set, and `κ` has its value at `x₀`.

* **Constants at the point.** With `x₀` put in for `x`, an expression regular at `x₀` is a
  constant regular everywhere, with its value at `x₀` (`val_atPoint`, `regular_atPoint`). The
  constants pass keeps the value of a regular constant, and the atoms have values, so `0` in `K`
  has the value `0` (`zeroConst_true`). Under Schanuel's conjecture the atoms are algebraically
  independent, `K` embeds in `ℂ`, and anything else in `K` is nonzero (`zeroConst_false`).
* **Regularity** (`certify_spec`). Under Schanuel's conjecture, a point decided regular is
  regular, and an expression decided real is real near the point. A logarithm of an argument
  that is real and negative at the point is real and negative near it, by continuity, since a
  regular value is analytic.
* **Not regular** (`certify_zero`). At a regular point `x₀`, the argument `a` of every check is
  regular and nonzero, so `a(x₀)` is not `0` in `K`. Schanuel's conjecture is not needed.
* **Open** (`isOpen_setOf_regular`). The regular points of an expression form an open set:
  divisors stay nonzero and arguments of logarithms stay in the slit plane near a regular point.
  `I₀` is built on it in `Driver/Values.lean`.
* **`κ`** (`kappaAt_spec`). If `d u − R ∈ 2πiℤ` at `x₀`, the expression of `κ` is a constant
  with the value of `u` at `x₀`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology

/-- A complex number with imaginary part `0` is its real part. -/
theorem ofReal_re_of_im_eq_zero {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [h])

namespace Expr

/-- A box without `0` at `t` certifies a nonzero value there. -/
theorem nonzeroAt_spec {c : BoxConsts} (hc : c.Valid) {e : Expr} {t : ℚ} {p : ℕ}
    (h : e.nonzeroAt c t p = true) : e.val t ≠ 0 :=
  Box.ne_zero_of_nonzero (boxWith_mem hc t p e) h

/-- A nonzero value, certified by a box or by the form. -/
theorem nonzeroCert_spec {c : BoxConsts} (hc : c.Valid) {t : ℚ} {p : ℕ} :
    ∀ {e : Expr}, e.nonzeroCert c t p = true → e.val t ≠ 0
  | e, h => by
    unfold nonzeroCert at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact nonzeroAt_spec hc h
    · split at h
      · exact Complex.exp_ne_zero _
      · rw [Bool.and_eq_true] at h
        exact mul_ne_zero (nonzeroCert_spec hc h.1) (nonzeroCert_spec hc h.2)
      · exact neg_ne_zero.2 (nonzeroCert_spec hc h)
      · exact inv_ne_zero (nonzeroCert_spec hc h)
      · exact zpow_ne_zero _ (nonzeroCert_spec hc h)
      · simp at h

/-- A real value near `t` stays real under `f`, when `f` keeps reals real. -/
theorem eventually_im_eq_zero_map {f : ℝ → ℂ} {t : ℝ} (g : ℂ → ℂ)
    (hg : ∀ x : ℝ, (g x).im = 0) (hf : ∀ᶠ s in 𝓝 t, (f s).im = 0) :
    ∀ᶠ s in 𝓝 t, (g (f s)).im = 0 := by
  filter_upwards [hf] with s hs
  rw [← ofReal_re_of_im_eq_zero hs]
  exact hg _

theorem map_eq_ok {ε : Type} {x : Except ε Bool} {f : Bool → Bool} {r : Bool}
    (h : x.map f = .ok r) : ∃ s, x = .ok s ∧ f s = r := by
  cases x <;> simp_all [Except.map]

theorem map_eq_error {ε : Type} {x : Except ε Bool} {f : Bool → Bool} {a : ε}
    (h : x.map f = .error a) : x = .error a := by
  cases x <;> simp_all [Except.map]

theorem bind_eq_ok {ε : Type} {x : Except ε Bool} {f : Bool → Except ε Bool} {r : Bool}
    (h : x.bind f = .ok r) : ∃ s, x = .ok s ∧ f s = .ok r := by
  cases x <;> simp_all [Except.bind]

theorem bind_eq_error {ε : Type} {x : Except ε Bool} {f : Bool → Except ε Bool} {a : ε}
    (h : x.bind f = .error a) : x = .error a ∨ ∃ s, x = .ok s ∧ f s = .error a := by
  cases x <;> simp_all [Except.bind]

/-- `e` at `q` has the value of `e` at `q` everywhere. -/
theorem val_atPoint (q : ℚ) : ∀ (e : Expr) (s : ℝ), (e.atPoint q).val s = e.val q
  | .x, _ => by simp [atPoint, val]
  | .rat _, _ => rfl
  | .I, _ => rfl
  | .pi, _ => rfl
  | .add a b, s => by simp only [atPoint, val, val_atPoint q a s, val_atPoint q b s]
  | .mul a b, s => by simp only [atPoint, val, val_atPoint q a s, val_atPoint q b s]
  | .neg a, s => by simp only [atPoint, val, val_atPoint q a s]
  | .inv a, s => by simp only [atPoint, val, val_atPoint q a s]
  | .pow a _, s => by simp only [atPoint, val, val_atPoint q a s]
  | .exp a, s => by simp only [atPoint, val, val_atPoint q a s]
  | .log a, s => by simp only [atPoint, val, val_atPoint q a s]

/-- `e` at a regular point `q` is regular everywhere. -/
theorem regular_atPoint (q : ℚ) : ∀ (e : Expr), e.Regular q → ∀ s, (e.atPoint q).Regular s
  | .x, _, _ => trivial
  | .rat _, _, _ => trivial
  | .I, _, _ => trivial
  | .pi, _, _ => trivial
  | .add a b, h, s => ⟨regular_atPoint q a h.1 s, regular_atPoint q b h.2 s⟩
  | .mul a b, h, s => ⟨regular_atPoint q a h.1 s, regular_atPoint q b h.2 s⟩
  | .neg a, h, s => regular_atPoint q a h s
  | .inv a, h, s => ⟨regular_atPoint q a h.1 s, by rw [val_atPoint]; exact h.2⟩
  | .pow a _, h, s => ⟨regular_atPoint q a h.1 s, fun hk => by rw [val_atPoint]; exact h.2 hk⟩
  | .exp a, h, s => regular_atPoint q a h s
  | .log a, h, s => by
    refine ⟨regular_atPoint q a h.1 s, ?_⟩
    have hv : (a.atPoint q).val = fun _ => a.val q := funext (val_atPoint q a)
    rw [hv]
    rcases h.2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Eventually.of_forall fun _ => h2.self_of_nhds)

end Expr

/-- **A constant decided `0`** is `0` where it is regular. -/
theorem zeroConst_true {c : Expr} (h : zeroConst? c = some true) {s : ℝ} (hc : c.Regular s) :
    c.val s = 0 := by
  unfold zeroConst? at h
  split at h
  · rename_i c' C hk
    obtain ⟨k, hck, hk0⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hv, hr, hpass⟩ := constants_spec hk hc
    have hC := pass_valid (hr s hc) hpass
    have hk' : k = 0 := of_decide_eq_true hk0
    subst hk'
    rw [← hv s]
    exact (ConstField.constK_hasValue hC c' hck (hr s hc)).unique (hasValue_zero (hC.alpha s))
  · simp at h

/-- **A constant decided nonzero** is nonzero, under Schanuel's conjecture: its constants are
independent, so `K` embeds in `ℂ`. -/
theorem zeroConst_false (hS : SchanuelConjecture) {c : Expr} (h : zeroConst? c = some false)
    (hc : c.Regular 0) : c.val 0 ≠ 0 := by
  unfold zeroConst? at h
  split at h
  · rename_i c' C hk
    obtain ⟨k, hck, hk0⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hv, hr, hpass⟩ := constants_spec hk hc
    have hind := pass_indepAt hS (hr 0 hc) hpass
    rw [← hv 0, ← (ConstField.constK_hasValue (pass_valid (hr 0 hc) hpass) c' hck
      (hr 0 hc)).evalAt hind]
    exact (map_ne_zero (K.evalAt hind)).2 (of_decide_eq_false hk0)
  · simp at h

/-- The argument `a` of a check at `t` that is decided `0` there is `0`. -/
theorem zeroConst_atPoint {t : ℚ} {a : Expr} (h : zeroConst? (a.atPoint t) = some true)
    (ha : a.Regular t) : a.val t = 0 := by
  rw [← Expr.val_atPoint t a 0]
  exact zeroConst_true h (Expr.regular_atPoint t a ha 0)

/-- The oracle `real` is right at `t`: when it decides, it says whether `a` is real near `t`. -/
def RealOK (real : Expr → Option Bool) (t : ℝ) : Prop :=
  ∀ a : Expr, (real a = some true → ∀ᶠ s in 𝓝 t, (a.val s).im = 0) ∧
    (real a = some false → ¬ ∀ᶠ s in 𝓝 t, (a.val s).im = 0)

/-- The oracle that never decides is right. -/
theorem realOK_none (t : ℝ) : RealOK (fun _ => none) t := fun _ => ⟨by simp, by simp⟩

/-- `e'` has the conjugate values of `e` near `t`, and is regular there. -/
def ConjNear (e e' : Expr) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, e'.val s = starRingEnd ℂ (e.val s) ∧ e'.Regular s

/-- The conjugate of the logarithm of a negative number is `log z − 2 log(−1)`. -/
theorem conj_log_of_neg {z : ℂ} (him : z.im = 0) (hre : z.re < 0) :
    starRingEnd ℂ (Complex.log z) = Complex.log z + -2 * Complex.log (-1) := by
  have harg : z.arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre, him⟩
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, harg, Complex.log_neg_one]
  ring

/-- `z − z̄ = 0` makes `z` real. -/
theorem im_eq_zero_of_sub_conj {z w : ℂ} (hw : w = starRingEnd ℂ z) (h : z + -w = 0) :
    z.im = 0 := by
  have := congrArg Complex.im h
  simp [hw] at this
  linarith

/-- The logarithm of an argument in the slit plane near `t` has the logarithm of the conjugate
as its conjugate there. -/
theorem conjNear_log_slit {a a' : Expr} {t : ℝ} (ha : ConjNear a a' t)
    (hs : ∀ᶠ s in 𝓝 t, a.val s ∈ Complex.slitPlane) : ConjNear (.log a) (.log a') t := by
  filter_upwards [ha, hs] with s h1 h2
  have h2' : starRingEnd ℂ (a.val s) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa using h2
  refine ⟨?_, h1.2, Or.inl (h1.1 ▸ h2')⟩
  simp only [Expr.val, h1.1]
  exact Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 h2).1

namespace Expr

/-- Regularity at `t` holds near `t`. -/
theorem regular_eventually : ∀ (e : Expr) {t : ℝ}, e.Regular t → ∀ᶠ s in 𝓝 t, e.Regular s
  | .x, _, _ => Eventually.of_forall fun _ => trivial
  | .rat _, _, _ => Eventually.of_forall fun _ => trivial
  | .I, _, _ => Eventually.of_forall fun _ => trivial
  | .pi, _, _ => Eventually.of_forall fun _ => trivial
  | .add a b, _, h => (regular_eventually a h.1).and (regular_eventually b h.2)
  | .mul a b, _, h => (regular_eventually a h.1).and (regular_eventually b h.2)
  | .neg a, _, h => regular_eventually a h
  | .inv a, _, h =>
    (regular_eventually a h.1).and ((analyticAt_val a h.1).continuousAt.eventually_ne h.2)
  | .pow a k, _, h => by
    refine (regular_eventually a h.1).and ?_
    by_cases hk : k < 0
    · filter_upwards [(analyticAt_val a h.1).continuousAt.eventually_ne (h.2 hk)] with s hs
      exact fun _ => hs
    · exact Eventually.of_forall fun _ hk' => absurd hk' hk
  | .exp a, _, h => regular_eventually a h
  | .log a, t, h => by
    refine (regular_eventually a h.1).and ?_
    rcases h.2 with h2 | h2
    · filter_upwards [(analyticAt_val a h.1).continuousAt.eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds h2)] with s hs
      exact Or.inl hs
    · filter_upwards [h2.eventually_nhds] with s hs
      exact Or.inr hs

/-- The regular points of an expression form an open set. -/
theorem isOpen_setOf_regular (e : Expr) : IsOpen {t | e.Regular t} :=
  isOpen_iff_mem_nhds.2 fun _ ht => regular_eventually e ht

/-- A nonzero check that passes, under Schanuel's conjecture, for a regular `a`. -/
theorem nonzeroCheck_ok (hS : SchanuelConjecture) {c : BoxConsts} (hc : c.Valid) {t : ℚ} {p : ℕ}
    {a : Expr} {r r' : Bool} (h : a.nonzeroCheck c t p r = .ok r') (ha : a.Regular t) :
    r' = r ∧ a.val t ≠ 0 := by
  unfold nonzeroCheck at h
  split_ifs at h with hz
  · cases h
    exact ⟨rfl, nonzeroCert_spec hc hz⟩
  · split at h
    · cases h
    · rename_i hf
      cases h
      refine ⟨rfl, ?_⟩
      rw [← val_atPoint t a 0]
      exact zeroConst_false hS hf (regular_atPoint t a ha 0)
    · cases h

/-- A nonzero check that fails with a zero argument has a zero argument. -/
theorem nonzeroCheck_zero {c : BoxConsts} {t : ℚ} {p : ℕ} {a b : Expr} {r : Bool}
    (h : a.nonzeroCheck c t p r = .error (.zero b)) : zeroConst? (a.atPoint t) = some true := by
  unfold nonzeroCheck at h
  split_ifs at h
  split at h
  · assumption
  · cases h
  · cases h

theorem logFailure_zero {t : ℚ} {a b : Expr} (h : logFailure t a = .zero b) :
    zeroConst? (a.atPoint t) = some true := by
  unfold logFailure at h
  split_ifs at h with hz
  exact hz

theorem logFailure_ne_cut {t : ℚ} {a b : Expr} : logFailure t a ≠ .cut b := by
  unfold logFailure
  split_ifs <;> simp

theorem nonzeroCheck_ne_cut {c : BoxConsts} {t : ℚ} {p : ℕ} {a b : Expr} {r : Bool} :
    a.nonzeroCheck c t p r ≠ .error (.cut b) := by
  unfold nonzeroCheck
  split_ifs
  · simp
  · split <;> simp

theorem cutCheck_ne_zero {c : BoxConsts} {t : ℚ} {p : ℕ} {real : Expr → Option Bool} {a b : Expr}
    {r : Bool} : a.cutCheck c t p real r ≠ .error (.zero b) := by
  unfold cutCheck
  split_ifs
  · simp
  · split
    · split <;> simp
    · simp
  · split <;> simp

/-- `a(t)` is real when the cut check found `(a − ā)(t)` to be `0`. -/
theorem im_eq_zero_of_cutCheck {c : BoxConsts} {t : ℚ} {p : ℕ} {a : Expr} (ha : a.Regular t)
    (hac : ConjNear a (a.conjE c t p) t)
    (hz : zeroConst? ((Expr.add a (.neg (a.conjE c t p))).atPoint t) = some true) :
    (a.val t).im = 0 := by
  have hv := zeroConst_atPoint hz ⟨ha, hac.self_of_nhds.2⟩
  exact im_eq_zero_of_sub_conj hac.self_of_nhds.1 hv

/-- **A cut check that passes**: the argument is real near `t`. -/
theorem cutCheck_spec {c : BoxConsts} {t : ℚ} {p : ℕ} {real : Expr → Option Bool}
    (hreal : RealOK real t) {a : Expr} {r r' : Bool} (ha : a.Regular t)
    (hr : r = true → ∀ᶠ s in 𝓝 (t : ℝ), (a.val s).im = 0)
    (hac : ConjNear a (a.conjE c t p) t) (h : a.cutCheck c t p real r = .ok r') :
    r' = false ∧ ∀ᶠ s in 𝓝 (t : ℝ), (a.val s).im = 0 := by
  unfold cutCheck at h
  split_ifs at h with hr1 hx
  · cases h
    exact ⟨rfl, hr hr1⟩
  · split at h
    · split at h
      · rename_i ht
        cases h
        exact ⟨rfl, (hreal a).1 ht⟩
      · cases h
      · cases h
    · cases h
  · split at h
    · rename_i hz
      cases h
      refine ⟨rfl, Eventually.of_forall fun s => ?_⟩
      rw [val_eq_of_hasX a (by simpa using hx) s t]
      exact im_eq_zero_of_cutCheck ha hac hz
    · cases h

/-- **A logarithm on the cut**: an argument that is negative at `t`, decided real there, and
decided by a right oracle not to be real near `t` has no regular logarithm at `t`. -/
theorem cutCheck_cut {c : BoxConsts} {t : ℚ} {p : ℕ} {real : Expr → Option Bool}
    (hreal : RealOK real t) {a b : Expr} {r : Bool} (ha : a.Regular t)
    (hac : ConjNear a (a.conjE c t p) t) (hneg : (a.val t).re < 0)
    (h : a.cutCheck c t p real r = .error (.cut b)) : ¬ LogRegularAt a.val t := by
  unfold cutCheck at h
  split_ifs at h with hr1 hx
  · split at h
    · rename_i hz
      have him := im_eq_zero_of_cutCheck ha hac hz
      split at h
      · cases h
      · rename_i hf
        rintro (hl | hl)
        · rw [Complex.mem_slitPlane_iff] at hl
          rcases hl with hl | hl
          · exact absurd hneg (not_lt.2 hl.le)
          · exact hl him
        · exact (hreal a).2 hf (hl.mono fun _ h => h.1)
      · cases h
    · cases h
  · split at h <;> cases h

/-- **Regularity.** Under Schanuel's conjecture, with an oracle that is right, a point decided
regular is regular, an expression decided real is real near the point, and `conjE` writes its
conjugate near the point. -/
theorem certify_spec (hS : SchanuelConjecture) {c : BoxConsts} (hc : c.Valid) {t : ℚ} {p : ℕ}
    {real : Expr → Option Bool} (hreal : RealOK real t) :
    ∀ (e : Expr) {r : Bool}, e.certify c t p real = .ok r →
    e.Regular t ∧ (r = true → ∀ᶠ s in 𝓝 (t : ℝ), (e.val s).im = 0) ∧
      ConjNear e (e.conjE c t p) t
  | .x, _, _ => ⟨trivial, fun _ => Eventually.of_forall fun s => by simp [val],
      Eventually.of_forall fun s => ⟨by simp [conjE, val], trivial⟩⟩
  | .rat q, _, _ => ⟨trivial, fun _ => Eventually.of_forall fun s => by simp [val],
      Eventually.of_forall fun s => ⟨by simp [conjE, val], trivial⟩⟩
  | .pi, _, _ => ⟨trivial, fun _ => Eventually.of_forall fun s => by simp [val],
      Eventually.of_forall fun s => ⟨by simp [conjE, val], trivial⟩⟩
  | .I, r, h => by
    simp only [certify, Except.ok.injEq] at h
    exact ⟨trivial, fun hr => by simp [← h] at hr,
      Eventually.of_forall fun s => ⟨by simp [conjE, val], trivial⟩⟩
  | .add a b, r, h => by
    obtain ⟨ra, ha, h⟩ := bind_eq_ok h
    obtain ⟨rb, hb, rfl⟩ := map_eq_ok h
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a ha
    obtain ⟨hbr, hbi, hbc⟩ := certify_spec hS hc hreal b hb
    refine ⟨⟨har, hbr⟩, fun hr => ?_, ?_⟩
    · rw [Bool.and_eq_true] at hr
      filter_upwards [hai hr.1, hbi hr.2] with s h1 h2
      simp [val, h1, h2]
    · filter_upwards [hac, hbc] with s h1 h2
      exact ⟨by simp [conjE, val, h1.1, h2.1], h1.2, h2.2⟩
  | .mul a b, r, h => by
    obtain ⟨ra, ha, h⟩ := bind_eq_ok h
    obtain ⟨rb, hb, rfl⟩ := map_eq_ok h
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a ha
    obtain ⟨hbr, hbi, hbc⟩ := certify_spec hS hc hreal b hb
    refine ⟨⟨har, hbr⟩, fun hr => ?_, ?_⟩
    · rw [Bool.and_eq_true] at hr
      filter_upwards [hai hr.1, hbi hr.2] with s h1 h2
      simp [val, h1, h2]
    · filter_upwards [hac, hbc] with s h1 h2
      exact ⟨by simp [conjE, val, h1.1, h2.1], h1.2, h2.2⟩
  | .neg a, r, h => by
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a h
    refine ⟨har, fun hr => by filter_upwards [hai hr] with s h1; simp [val, h1], ?_⟩
    filter_upwards [hac] with s h1
    exact ⟨by simp [conjE, val, h1.1], h1.2⟩
  | .inv a, r, h => by
    obtain ⟨ra, ha, h⟩ := bind_eq_ok h
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a ha
    obtain ⟨rfl, hz⟩ := nonzeroCheck_ok hS hc h har
    refine ⟨⟨har, hz⟩, fun hr => by filter_upwards [hai hr] with s h1; simp [val, h1], ?_⟩
    filter_upwards [hac, regular_eventually (.inv a) (t := t) ⟨har, hz⟩] with s h1 h2
    exact ⟨by simp [conjE, val, h1.1], h1.2, by rw [h1.1]; exact (map_ne_zero _).2 h2.2⟩
  | .pow a k, r, h => by
    obtain ⟨ra, ha, h⟩ := bind_eq_ok h
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a ha
    have hpow : ∀ hr : ra = true, ∀ᶠ s in 𝓝 (t : ℝ), ((pow a k).val s).im = 0 := fun hr =>
      eventually_im_eq_zero_map (· ^ k) (fun x => by simp [← Complex.ofReal_zpow]) (hai hr)
    have hreg : (pow a k).Regular t ∧ r = ra := by
      split_ifs at h with hk
      · obtain ⟨rfl, hz⟩ := nonzeroCheck_ok hS hc h har
        exact ⟨⟨har, fun _ => hz⟩, rfl⟩
      · cases h
        exact ⟨⟨har, fun h' => absurd h' hk⟩, rfl⟩
    obtain ⟨hreg, rfl⟩ := hreg
    refine ⟨hreg, hpow, ?_⟩
    filter_upwards [hac, regular_eventually (.pow a k) hreg] with s h1 h2
    exact ⟨by simp [conjE, val, h1.1], h1.2,
      fun hk => by rw [h1.1]; exact (map_ne_zero _).2 (h2.2 hk)⟩
  | .exp a, r, h => by
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a h
    refine ⟨har, fun hr => eventually_im_eq_zero_map Complex.exp
      (fun x => by rw [← Complex.ofReal_exp]; simp) (hai hr), ?_⟩
    filter_upwards [hac] with s h1
    refine ⟨?_, h1.2⟩
    simp only [conjE, val]
    rw [h1.1, Complex.exp_conj]
  | .log a, r, h => by
    obtain ⟨ra, ha, h⟩ := bind_eq_ok h
    obtain ⟨har, hai, hac⟩ := certify_spec hS hc hreal a ha
    have hcont : ContinuousAt a.val (t : ℝ) := (analyticAt_val a har).continuousAt
    have hm := boxWith_mem hc t p a
    dsimp only at h
    split_ifs at h with hre hsl hneg
    · -- a positive box
      cases h
      have hpos := Ival.pos_spec hre hm.1
      have hslit : a.val t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hpos)
      refine ⟨⟨har, Or.inl hslit⟩, fun hr => ?_, ?_⟩
      · have hev : ∀ᶠ s in 𝓝 (t : ℝ), 0 < (a.val s).re :=
          continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hcont) hpos
        filter_upwards [hev, hai hr] with s h1 h2
        simp only [val, Complex.log_im]
        exact Complex.arg_eq_zero_iff.2 ⟨h1.le, h2⟩
      · have hce : (Expr.log a).conjE c t p = .log (a.conjE c t p) := by
          simp [conjE, Box.slit, hre]
        rw [hce]
        exact conjNear_log_slit hac
          (hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit))
    · -- a box off the real line
      cases h
      have hslit := Box.mem_slitPlane hm hsl
      refine ⟨⟨har, Or.inl hslit⟩, fun hr => by simp at hr, ?_⟩
      have hce : (Expr.log a).conjE c t p = .log (a.conjE c t p) := by simp [conjE, hsl]
      rw [hce]
      exact conjNear_log_slit hac (hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit))
    · -- a negative box around the real line: the cut check
      obtain ⟨rfl, hreal'⟩ := cutCheck_spec hreal har hai hac h
      have hev : ∀ᶠ s in 𝓝 (t : ℝ), (a.val s).re < 0 :=
        (Complex.continuous_re.continuousAt.comp hcont).eventually_lt continuousAt_const
          (Ival.negative_spec hneg hm.1)
      have hlog : (Expr.log a).Regular t :=
        ⟨har, Or.inr (by filter_upwards [hev, hreal'] with s h1 h2; exact ⟨h2, h1⟩)⟩
      refine ⟨hlog, fun hr => by simp at hr, ?_⟩
      have hce : (Expr.log a).conjE c t p = .add (.log a) (.mul (.rat (-2)) logNegOne) := by
        simp [conjE, hsl]
      rw [hce]
      filter_upwards [regular_eventually _ hlog, hev, hreal'] with s h1 h2 h3
      refine ⟨?_, h1, trivial, regular_logNegOne s⟩
      simp only [val, logNegOne]
      rw [conj_log_of_neg h3 h2]
      push_cast
      ring

/-- A point decided regular at some precision is regular, under Schanuel's conjecture, with an
oracle that is right. -/
theorem regularAt_spec (hS : SchanuelConjecture) {real : Expr → Option Bool} {e : Expr} {t : ℚ}
    {p : ℕ} (hreal : RealOK real t) (h : e.regularAt t p real = true) : e.Regular t := by
  unfold regularAt at h
  cases hr : e.certify (BoxConsts.make p) t p real with
  | error => simp [hr, Except.toBool] at h
  | ok r => exact (certify_spec hS (BoxConsts.make_valid p) hreal e hr).1

/-- **Not regular.** A point where a check fails with a zero argument is not regular. -/
theorem certify_zero {c : BoxConsts} {t : ℚ} {p : ℕ} {real : Expr → Option Bool} :
    ∀ (e : Expr) {a : Expr}, e.certify c t p real = .error (.zero a) → ¬ e.Regular t
  | .x, _, h, _ => by simp [certify] at h
  | .rat _, _, h, _ => by simp [certify] at h
  | .pi, _, h, _ => by simp [certify] at h
  | .I, _, h, _ => by simp [certify] at h
  | .add b d, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_zero b h he.1
    · exact certify_zero d (map_eq_error h) he.2
  | .mul b d, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_zero b h he.1
    · exact certify_zero d (map_eq_error h) he.2
  | .neg b, _, h, he => certify_zero b h he
  | .exp b, _, h, he => certify_zero b h he
  | .inv b, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_zero b h he.1
    · exact he.2 (zeroConst_atPoint (nonzeroCheck_zero h) he.1)
  | .pow b k, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_zero b h he.1
    · split_ifs at h with hk
      exact he.2 hk (zeroConst_atPoint (nonzeroCheck_zero h) he.1)
  | .log b, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_zero b h he.1
    · have hz : zeroConst? (b.atPoint t) = some true := by
        dsimp only at h
        split_ifs at h
        · exact absurd h cutCheck_ne_zero
        · exact logFailure_zero (Except.error.inj h)
      exact he.2.ne_zero (zeroConst_atPoint hz he.1)

/-- **On the cut.** Under Schanuel's conjecture, with an oracle that is right, a point where a
check finds a logarithm on the cut is not regular. -/
theorem certify_cut (hS : SchanuelConjecture) {c : BoxConsts} (hc : c.Valid) {t : ℚ} {p : ℕ}
    {real : Expr → Option Bool} (hreal : RealOK real t) :
    ∀ (e : Expr) {a : Expr}, e.certify c t p real = .error (.cut a) → ¬ e.Regular t
  | .x, _, h, _ => by simp [certify] at h
  | .rat _, _, h, _ => by simp [certify] at h
  | .pi, _, h, _ => by simp [certify] at h
  | .I, _, h, _ => by simp [certify] at h
  | .add b d, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_cut hS hc hreal b h he.1
    · exact certify_cut hS hc hreal d (map_eq_error h) he.2
  | .mul b d, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_cut hS hc hreal b h he.1
    · exact certify_cut hS hc hreal d (map_eq_error h) he.2
  | .neg b, _, h, he => certify_cut hS hc hreal b h he
  | .exp b, _, h, he => certify_cut hS hc hreal b h he
  | .inv b, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_cut hS hc hreal b h he.1
    · exact nonzeroCheck_ne_cut h
  | .pow b k, _, h, he => by
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact certify_cut hS hc hreal b h he.1
    · split_ifs at h
      exact nonzeroCheck_ne_cut h
  | .log b, _, h, he => by
    rcases bind_eq_error h with h | ⟨rb, hb, h⟩
    · exact certify_cut hS hc hreal b h he.1
    · obtain ⟨-, -, hbc⟩ := certify_spec hS hc hreal b hb
      dsimp only at h
      split_ifs at h with hre hsl hneg
      · exact cutCheck_cut hreal he.1 hbc (Ival.negative_spec hneg (boxWith_mem hc t p b).1) h he.2
      · exact logFailure_ne_cut (Except.error.inj h)

end Expr

/-- **`κ` at `x₀`.** If `d u − R ∈ 2πiℤ` at `x₀`, for a regular constant `R`, then the expression
of `κ` is a regular constant with the value of `u` at `x₀`. -/
theorem kappaAt_spec {x₀ : ℚ} {d : ℕ} {u R κ : Expr} (hd : d ≠ 0)
    (hR : R.hasX = false) (hRr : ∀ s, R.Regular s) (h : kappaAt x₀ d u R = some κ)
    (hexp : Complex.exp (d * u.val x₀) = Complex.exp (R.val x₀)) :
    κ.hasX = false ∧ ∀ s, κ.val s = u.val x₀ ∧ κ.Regular s := by
  unfold kappaAt at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hpi : (2 : ℂ) * (Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hbv : (branchExpr d u R).val x₀ = n := by
    simp only [branchExpr, Expr.val, Expr.val_logNegOne, Rat.cast_natCast, Rat.cast_ofNat]
    rw [hn]
    field_simp
    ring
  have hnk := Expr.branch_spec hk n hbv
  subst hnk
  refine ⟨Expr.hasX_scaleE (Expr.hasX_addE hR (Expr.hasX_scaleE (by simp [logNegOne,
    Expr.hasX]))), fun s => ⟨?_, ?_⟩⟩
  · have hR' : R.val s = d * u.val x₀ - n * (2 * Real.pi * Complex.I) := by
      rw [Expr.val_eq_of_hasX R hR s x₀]
      exact eq_sub_of_add_eq hn.symm
    simp only [logLawRhs, Expr.val_scaleE, Expr.val_addE, Expr.val_logNegOne, hR']
    push_cast
    field_simp
    ring
  · exact Expr.regular_scaleE (Expr.regular_addE (hRr s)
      (Expr.regular_scaleE (Expr.regular_logNegOne s)))

end SympyProofs.Calculus.RischExpLogDecide
