module

public import SympyProofs.Calculus.RischExpLogFrontend.Expr.Program
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The values of expressions at a real `t`, in `ℂ`, with the principal logarithm, and their
derivatives at regular points. A point is regular when each divisor and each base of a negative
power is nonzero there, and each logarithm has the derivative `a′ / a` along the real line: its
argument is in the slit plane `ℂ ∖ (−∞, 0]`, or is real and negative near the point. So `log x`
is regular at every `x ≠ 0`, with the value `log |x| + iπ` for `x < 0`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open Filter Topology

/-- The values of the atoms and of the free constants. -/
structure Values where
  /-- The value of the atom `γᵢ`. -/
  atom : ℕ → ℂ
  /-- The value of the free constant `cₖ`. -/
  free : ℕ → ℂ

/-- The principal logarithm of `f` has the derivative `f′ / f` along the real line at `t`: `f t`
is in the slit plane, or `f` is real and negative near `t`. -/
def LogRegularAt (f : ℝ → ℂ) (t : ℝ) : Prop :=
  f t ∈ Complex.slitPlane ∨ ∀ᶠ s in 𝓝 t, (f s).im = 0 ∧ (f s).re < 0

namespace Expr

variable (ρ : Values)

/-- The value at a real `t`, with the principal logarithm. The values that Lean gives to `z / 0`
and `log 0` are excluded by regularity. -/
noncomputable def val : Expr → ℝ → ℂ
  | .x, t => t
  | .num n, _ => n
  | .atom i, _ => ρ.atom i
  | .free k, _ => ρ.free k
  | .I, _ => Complex.I
  | .pi, _ => Real.pi
  | .add a b, t => val a t + val b t
  | .mul a b, t => val a t * val b t
  | .neg a, t => -val a t
  | .inv a, t => (val a t)⁻¹
  | .pow a k, t => val a t ^ k
  | .exp a, t => Complex.exp (val a t)
  | .log a, t => Complex.log (val a t)

/-- The derivative of the value at `t`, by the rules of differentiation. -/
noncomputable def dval : Expr → ℝ → ℂ
  | .x, _ => 1
  | .add a b, t => dval a t + dval b t
  | .mul a b, t => dval a t * b.val ρ t + a.val ρ t * dval b t
  | .neg a, t => -dval a t
  | .inv a, t => -dval a t / a.val ρ t ^ 2
  | .pow a k, t => (k : ℂ) * a.val ρ t ^ (k - 1) * dval a t
  | .exp a, t => Complex.exp (a.val ρ t) * dval a t
  | .log a, t => dval a t / a.val ρ t
  | _, _ => 0

/-- A regular point: each divisor and each base of a negative power is nonzero there, and each
logarithm is regular in the sense of `LogRegularAt`. -/
def Regular : Expr → ℝ → Prop
  | .add a b, t => Regular a t ∧ Regular b t
  | .mul a b, t => Regular a t ∧ Regular b t
  | .neg a, t => Regular a t
  | .inv a, t => Regular a t ∧ a.val ρ t ≠ 0
  | .pow a k, t => Regular a t ∧ (k < 0 → a.val ρ t ≠ 0)
  | .exp a, t => Regular a t
  | .log a, t => Regular a t ∧ LogRegularAt (a.val ρ) t
  | _, _ => True

end Expr

/-- The principal logarithm of a negative real number `z` is `log (−z) + iπ`. -/
theorem log_of_re_neg {z : ℂ} (him : z.im = 0) (hre : z.re < 0) :
    Complex.log z = (Real.log (-z.re) : ℂ) + Real.pi * Complex.I := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  conv_lhs => rw [hz]
  rw [Complex.log, Complex.arg_ofReal_of_neg hre, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hre]

/-- The derivative of the principal logarithm along a function that is real and negative near
`t`. -/
theorem hasDerivAt_log_of_neg {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hneg : ∀ᶠ s in 𝓝 t, (f s).im = 0 ∧ (f s).re < 0) :
    HasDerivAt (fun s => Complex.log (f s)) (f' / f t) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him0 : f'.im = 0 :=
    him.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hneg.mono fun s hs => hs.1))
  have ht := hneg.self_of_nhds
  have hn : HasDerivAt (fun s => -(f s).re) (-f'.re) t := hre.neg
  have hlog := ((hn.log (by linarith [ht.2])).ofReal_comp).add_const ((Real.pi : ℂ) * Complex.I)
  refine (hlog.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hneg] with s hs using log_of_re_neg hs.1 hs.2
  · have hf' : f' = (f'.re : ℂ) := Complex.ext (by simp) (by simp [him0])
    have hft : f t = ((f t).re : ℂ) := Complex.ext (by simp) (by simp [ht.1])
    rw [neg_div_neg_eq, Complex.ofReal_div, ← hf', ← hft]

/-- The derivative of the principal logarithm at a regular point. -/
theorem LogRegularAt.hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : LogRegularAt f t)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => Complex.log (f s)) (f' / f t) t :=
  h.elim hf.clog_real (hasDerivAt_log_of_neg hf)

/-- A function with derivative `0` on an open preconnected set, such as an open interval, is
constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ t ∈ U, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) : f s = f t :=
  hU.is_const_of_deriv_eq_zero hc (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hf u hu).deriv) hs ht

namespace Expr

variable (ρ : Values)

/-- **The derivative of a value** at a regular point is `dval`. -/
theorem hasDerivAt_val : ∀ (e : Expr) {t : ℝ}, e.Regular ρ t →
    HasDerivAt (e.val ρ) (e.dval ρ t) t
  | .x, t, _ => by simpa [val, dval] using (hasDerivAt_id t).ofReal_comp
  | .num _, t, _ => hasDerivAt_const t _
  | .atom _, t, _ => hasDerivAt_const t _
  | .free _, t, _ => hasDerivAt_const t _
  | .I, t, _ => hasDerivAt_const t _
  | .pi, t, _ => hasDerivAt_const t _
  | .add a b, _, h => (hasDerivAt_val a h.1).add (hasDerivAt_val b h.2)
  | .mul a b, _, h => (hasDerivAt_val a h.1).mul (hasDerivAt_val b h.2)
  | .neg a, _, h => (hasDerivAt_val a h).neg
  | .inv a, _, h => (hasDerivAt_val a h.1).inv h.2
  | .pow a k, t, h => by
    have hk : a.val ρ t ≠ 0 ∨ 0 ≤ k := by
      by_cases hk : k < 0
      · exact Or.inl (h.2 hk)
      · exact Or.inr (not_lt.mp hk)
    exact (hasDerivAt_zpow k (a.val ρ t) hk).comp t (hasDerivAt_val a h.1)
  | .exp a, _, h => (hasDerivAt_val a h).cexp
  | .log a, _, h => h.2.hasDerivAt (hasDerivAt_val a h.1)

/-- `log x` is regular at every `x ≠ 0`: in the slit plane for `x > 0`, and real and negative
near `x < 0`. -/
theorem regular_log_x {t : ℝ} (ht : t ≠ 0) : (Expr.log .x).Regular ρ t := by
  refine ⟨trivial, ?_⟩
  rcases ht.lt_or_gt with ht | ht
  · exact Or.inr (by
      filter_upwards [Iio_mem_nhds ht] with s hs using ⟨by simp [val], by simpa [val] using hs⟩)
  · exact Or.inl (by simpa [val] using ht)

/-- `log x` is `log |x| + iπ` for `x < 0`. -/
theorem val_log_x_of_neg {t : ℝ} (ht : t < 0) :
    (Expr.log .x).val ρ t = (Real.log (-t) : ℂ) + Real.pi * Complex.I := by
  simpa [val] using log_of_re_neg (z := (t : ℂ)) (by simp) (by simpa using ht)

/-- The value of an expression without `x` is the same at every point. -/
theorem val_eq_of_hasX : ∀ (e : Expr), e.hasX = false → ∀ s t, e.val ρ s = e.val ρ t
  | .x, h, _, _ => by simp [hasX] at h
  | .num _, _, _, _ => rfl
  | .atom _, _, _, _ => rfl
  | .free _, _, _, _ => rfl
  | .I, _, _, _ => rfl
  | .pi, _, _, _ => rfl
  | .add a b, h, s, t => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    simp only [val, val_eq_of_hasX a h.1 s t, val_eq_of_hasX b h.2 s t]
  | .mul a b, h, s, t => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    simp only [val, val_eq_of_hasX a h.1 s t, val_eq_of_hasX b h.2 s t]
  | .neg a, h, s, t => by simp only [val, val_eq_of_hasX a h s t]
  | .inv a, h, s, t => by simp only [val, val_eq_of_hasX a h s t]
  | .pow a _, h, s, t => by simp only [val, val_eq_of_hasX a h s t]
  | .exp a, h, s, t => by simp only [val, val_eq_of_hasX a h s t]
  | .log a, h, s, t => by simp only [val, val_eq_of_hasX a h s t]

/-- The derivative of the value of an expression without `x` is `0`. -/
theorem dval_eq_zero : ∀ (e : Expr), e.hasX = false → ∀ t, e.dval ρ t = 0
  | .x, h, _ => by simp [hasX] at h
  | .num _, _, _ => rfl
  | .atom _, _, _ => rfl
  | .free _, _, _ => rfl
  | .I, _, _ => rfl
  | .pi, _, _ => rfl
  | .add a b, h, t => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    simp [dval, dval_eq_zero a h.1 t, dval_eq_zero b h.2 t]
  | .mul a b, h, t => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    simp [dval, dval_eq_zero a h.1 t, dval_eq_zero b h.2 t]
  | .neg a, h, t => by simp [dval, dval_eq_zero a h t]
  | .inv a, h, t => by simp [dval, dval_eq_zero a h t]
  | .pow a _, h, t => by simp [dval, dval_eq_zero a h t]
  | .exp a, h, t => by simp [dval, dval_eq_zero a h t]
  | .log a, h, t => by simp [dval, dval_eq_zero a h t]

/-- An expression with the same values near `t` is regular at `t` where the logarithm is. -/
theorem _root_.SympyProofs.Calculus.RischExpLogFrontend.LogRegularAt.congr {f g : ℝ → ℂ} {t : ℝ}
    (h : LogRegularAt f t) (hfg : f =ᶠ[𝓝 t] g) : LogRegularAt g t := by
  rcases h with h | h
  · exact Or.inl (by rwa [← hfg.self_of_nhds])
  · exact Or.inr (by filter_upwards [h, hfg] with s hs hfs; rwa [← hfs])

/-- A generator as an expression: `exp a` for `(true, a)` and `log a` for `(false, a)`. -/
def ofGen (p : Bool × Expr) : Expr := if p.1 then .exp p.2 else .log p.2

/-- `a` is a subexpression of `e`. -/
def IsSub (a : Expr) : Expr → Prop
  | .add b c => a = .add b c ∨ a.IsSub b ∨ a.IsSub c
  | .mul b c => a = .mul b c ∨ a.IsSub b ∨ a.IsSub c
  | .neg b => a = .neg b ∨ a.IsSub b
  | .inv b => a = .inv b ∨ a.IsSub b
  | .pow b k => a = .pow b k ∨ a.IsSub b
  | .exp b => a = .exp b ∨ a.IsSub b
  | .log b => a = .log b ∨ a.IsSub b
  | e => a = e

theorem IsSub.refl : ∀ e : Expr, e.IsSub e
  | .add _ _ | .mul _ _ | .neg _ | .inv _ | .pow _ _ | .exp _ | .log _ => Or.inl rfl
  | .x | .num _ | .atom _ | .I | .pi | .free _ => rfl

/-- A subexpression of an expression regular at `t` is regular at `t`. -/
theorem IsSub.regular {a : Expr} {t : ℝ} : ∀ {e : Expr}, a.IsSub e → e.Regular ρ t →
    a.Regular ρ t
  | .add _ _, h, he => h.elim (fun h => h ▸ he) fun h =>
      h.elim (fun h => h.regular he.1) fun h => h.regular he.2
  | .mul _ _, h, he => h.elim (fun h => h ▸ he) fun h =>
      h.elim (fun h => h.regular he.1) fun h => h.regular he.2
  | .neg _, h, he => h.elim (fun h => h ▸ he) fun h => h.regular he
  | .inv _, h, he => h.elim (fun h => h ▸ he) fun h => h.regular he.1
  | .pow _ _, h, he => h.elim (fun h => h ▸ he) fun h => h.regular he.1
  | .exp _, h, he => h.elim (fun h => h ▸ he) fun h => h.regular he
  | .log _, h, he => h.elim (fun h => h ▸ he) fun h => h.regular he.1
  | .x, h, he | .num _, h, he | .atom _, h, he | .I, h, he | .pi, h, he | .free _, h, he =>
    h ▸ he

theorem IsSub.nextFree_le {a : Expr} : ∀ {e : Expr}, a.IsSub e → a.nextFree ≤ e.nextFree
  | .add _ _, h | .mul _ _, h => h.elim (fun h => h ▸ le_rfl) fun h => h.elim
      (fun h => h.nextFree_le.trans (by simp [nextFree]))
      fun h => h.nextFree_le.trans (by simp [nextFree])
  | .neg _, h | .inv _, h | .pow _ _, h | .exp _, h | .log _, h =>
    h.elim (fun h => h ▸ le_rfl) fun h => h.nextFree_le.trans (by simp [nextFree])
  | .x, h | .num _, h | .atom _, h | .I, h | .pi, h | .free _, h => h ▸ le_rfl

/-- The rule `r` holds on `I`: there, its generator has the values of its right side, which is
regular. -/
def _root_.SympyProofs.Calculus.RischExpLogFrontend.Rule.HoldsOn (I : Set ℝ) (r : Rule) : Prop :=
  ∀ s ∈ I, (ofGen r.1).val ρ s = r.2.val ρ s ∧ r.2.Regular ρ s

/-- **Rewriting keeps values.** On an open set `I` where a rule holds, rewriting with it keeps
the values of an expression and its regular points. -/
theorem rewrite_holdsOn {I : Set ℝ} (hI : IsOpen I) {r : Rule} (hr : r.HoldsOn ρ I) :
    ∀ e : Expr, (∀ s ∈ I, (e.rewrite r).val ρ s = e.val ρ s) ∧
      ∀ s ∈ I, e.Regular ρ s → (e.rewrite r).Regular ρ s
  | .exp a => by
    obtain ⟨hv, hreg⟩ := rewrite_holdsOn hI hr a
    simp only [rewrite]
    split
    · rename_i heq
      have h1 : r.1 = (true, a.rewrite r) := beq_iff_eq.mp heq
      refine ⟨fun s hs => ?_, fun s hs _ => (hr s hs).2⟩
      rw [← (hr s hs).1, h1]
      simp [ofGen, val, hv s hs]
    · exact ⟨fun s hs => by simp [val, hv s hs], fun s hs h => hreg s hs h⟩
  | .log a => by
    obtain ⟨hv, hreg⟩ := rewrite_holdsOn hI hr a
    simp only [rewrite]
    split
    · rename_i heq
      have h1 : r.1 = (false, a.rewrite r) := beq_iff_eq.mp heq
      refine ⟨fun s hs => ?_, fun s hs _ => (hr s hs).2⟩
      rw [← (hr s hs).1, h1]
      simp [ofGen, val, hv s hs]
    · refine ⟨fun s hs => by simp [val, hv s hs], fun s hs h => ⟨hreg s hs h.1, h.2.congr ?_⟩⟩
      filter_upwards [hI.mem_nhds hs] with s' hs' using (hv s' hs').symm
  | .add a b => by
    obtain ⟨hva, hra⟩ := rewrite_holdsOn hI hr a
    obtain ⟨hvb, hrb⟩ := rewrite_holdsOn hI hr b
    exact ⟨fun s hs => by simp [rewrite, val, hva s hs, hvb s hs],
      fun s hs h => ⟨hra s hs h.1, hrb s hs h.2⟩⟩
  | .mul a b => by
    obtain ⟨hva, hra⟩ := rewrite_holdsOn hI hr a
    obtain ⟨hvb, hrb⟩ := rewrite_holdsOn hI hr b
    exact ⟨fun s hs => by simp [rewrite, val, hva s hs, hvb s hs],
      fun s hs h => ⟨hra s hs h.1, hrb s hs h.2⟩⟩
  | .neg a => by
    obtain ⟨hva, hra⟩ := rewrite_holdsOn hI hr a
    exact ⟨fun s hs => by simp [rewrite, val, hva s hs], fun s hs h => hra s hs h⟩
  | .inv a => by
    obtain ⟨hva, hra⟩ := rewrite_holdsOn hI hr a
    exact ⟨fun s hs => by simp [rewrite, val, hva s hs],
      fun s hs h => ⟨hra s hs h.1, by rw [hva s hs]; exact h.2⟩⟩
  | .pow a k => by
    obtain ⟨hva, hra⟩ := rewrite_holdsOn hI hr a
    exact ⟨fun s hs => by simp [rewrite, val, hva s hs],
      fun s hs h => ⟨hra s hs h.1, fun hk => by rw [hva s hs]; exact h.2 hk⟩⟩
  | .x => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | .num _ => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | .atom _ => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | .I => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | .pi => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | .free _ => ⟨fun _ _ => rfl, fun _ _ h => h⟩

/-- Rewriting with rules that hold on an open set `I`, one after another, keeps the values of an
expression on `I` and its regular points there. -/
theorem foldl_rewrite_holdsOn {I : Set ℝ} (hI : IsOpen I) :
    ∀ (rules : List Rule), (∀ r ∈ rules, r.HoldsOn ρ I) → ∀ e : Expr,
      (∀ s ∈ I, (rules.foldl (fun e r => e.rewrite r) e).val ρ s = e.val ρ s) ∧
        ∀ s ∈ I, e.Regular ρ s → (rules.foldl (fun e r => e.rewrite r) e).Regular ρ s
  | [], _, _ => ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | r :: rules, hr, e => by
    obtain ⟨hv, hreg⟩ := rewrite_holdsOn ρ hI (hr r List.mem_cons_self) e
    obtain ⟨hv', hreg'⟩ := foldl_rewrite_holdsOn hI rules
      (fun r' hr' => hr r' (List.mem_cons_of_mem r hr')) (e.rewrite r)
    exact ⟨fun s hs => (hv' s hs).trans (hv s hs), fun s hs h => hreg' s hs (hreg s hs h)⟩

/-- The values of an expression do not depend on the free constants past `nextFree`. -/
theorem val_congr_free {ρ' : Values} (ha : ρ'.atom = ρ.atom) :
    ∀ e : Expr, (∀ j < e.nextFree, ρ'.free j = ρ.free j) → ∀ s, e.val ρ' s = e.val ρ s
  | .free k, h, _ => h k (by simp [nextFree])
  | .atom i, _, _ => by simp [val, ha]
  | .x, _, _ | .num _, _, _ | .I, _, _ | .pi, _, _ => rfl
  | .add a b, h, s => by
    simp only [val, val_congr_free ha a (fun j hj => h j (by simp [nextFree]; omega)) s,
      val_congr_free ha b (fun j hj => h j (by simp [nextFree]; omega)) s]
  | .mul a b, h, s => by
    simp only [val, val_congr_free ha a (fun j hj => h j (by simp [nextFree]; omega)) s,
      val_congr_free ha b (fun j hj => h j (by simp [nextFree]; omega)) s]
  | .neg a, h, s => by simp only [val, val_congr_free ha a h s]
  | .inv a, h, s => by simp only [val, val_congr_free ha a h s]
  | .pow a _, h, s => by simp only [val, val_congr_free ha a h s]
  | .exp a, h, s => by simp only [val, val_congr_free ha a h s]
  | .log a, h, s => by simp only [val, val_congr_free ha a h s]

/-- The regular points of an expression do not depend on the free constants past `nextFree`. -/
theorem regular_congr_free {ρ' : Values} (ha : ρ'.atom = ρ.atom) :
    ∀ e : Expr, (∀ j < e.nextFree, ρ'.free j = ρ.free j) → ∀ s, e.Regular ρ' s ↔ e.Regular ρ s
  | .free _, _, _ | .atom _, _, _ | .x, _, _ | .num _, _, _ | .I, _, _ | .pi, _, _ => Iff.rfl
  | .add a b, h, s => by
    simp only [Regular, regular_congr_free ha a (fun j hj => h j (by simp [nextFree]; omega)) s,
      regular_congr_free ha b (fun j hj => h j (by simp [nextFree]; omega)) s]
  | .mul a b, h, s => by
    simp only [Regular, regular_congr_free ha a (fun j hj => h j (by simp [nextFree]; omega)) s,
      regular_congr_free ha b (fun j hj => h j (by simp [nextFree]; omega)) s]
  | .neg a, h, s => by simp only [Regular, regular_congr_free ha a h s]
  | .inv a, h, s => by simp only [Regular, regular_congr_free ha a h s, val_congr_free ρ ha a h s]
  | .pow a _, h, s => by
    simp only [Regular, regular_congr_free ha a h s, val_congr_free ρ ha a h s]
  | .exp a, h, s => by simp only [Regular, regular_congr_free ha a h s]
  | .log a, h, s => by
    have hf : a.val ρ' = a.val ρ := funext (val_congr_free ρ ha a h)
    simp only [Regular, regular_congr_free ha a h s, hf]

end Expr

end SympyProofs.Calculus.RischExpLogFrontend
