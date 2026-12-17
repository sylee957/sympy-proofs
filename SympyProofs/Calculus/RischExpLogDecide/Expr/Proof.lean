module

public import SympyProofs.Calculus.RischExpLogDecide.Expr.Program
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The values of expressions at a real `t`, in `ℂ`, with the principal logarithm, and their
derivatives at regular points. A point is regular when each divisor and each base of a negative
power is nonzero there, and each logarithm has the derivative `a′ / a` along the real line: its
argument is in the slit plane `ℂ ∖ (−∞, 0]`, or is real and negative near the point. So `log x`
is regular at every `x ≠ 0`, with the value `log |x| + iπ` for `x < 0`. A value is analytic at a
regular point. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology

/-- The principal logarithm of `f` has the derivative `f′ / f` along the real line at `t`: `f t`
is in the slit plane, or `f` is real and negative near `t`. -/
def LogRegularAt (f : ℝ → ℂ) (t : ℝ) : Prop :=
  f t ∈ Complex.slitPlane ∨ ∀ᶠ s in 𝓝 t, (f s).im = 0 ∧ (f s).re < 0

namespace Expr

/-- The value at a real `t`, with the principal logarithm. The values that Lean gives to `z / 0`
and `log 0` are excluded by regularity. -/
noncomputable def val : Expr → ℝ → ℂ
  | .x, t => t
  | .rat q, _ => q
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
  | .mul a b, t => dval a t * b.val t + a.val t * dval b t
  | .neg a, t => -dval a t
  | .inv a, t => -dval a t / a.val t ^ 2
  | .pow a k, t => (k : ℂ) * a.val t ^ (k - 1) * dval a t
  | .exp a, t => Complex.exp (a.val t) * dval a t
  | .log a, t => dval a t / a.val t
  | _, _ => 0

/-- A regular point: each divisor and each base of a negative power is nonzero there, and each
logarithm is regular in the sense of `LogRegularAt`. -/
def Regular : Expr → ℝ → Prop
  | .add a b, t => Regular a t ∧ Regular b t
  | .mul a b, t => Regular a t ∧ Regular b t
  | .neg a, t => Regular a t
  | .inv a, t => Regular a t ∧ a.val t ≠ 0
  | .pow a k, t => Regular a t ∧ (k < 0 → a.val t ≠ 0)
  | .exp a, t => Regular a t
  | .log a, t => Regular a t ∧ LogRegularAt a.val t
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

/-- The principal logarithm of an analytic function at a regular point is analytic: in the slit
plane directly, and where the function is real and negative as `log(−f) + iπ`. -/
theorem LogRegularAt.analyticAt {f : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t)
    (hf : AnalyticAt ℝ f t) : AnalyticAt ℝ (fun s => Complex.log (f s)) t := by
  rcases h with h | h
  · exact ((analyticAt_clog h).restrictScalars (𝕜 := ℝ)).comp hf
  · have ht := h.self_of_nhds
    have hmem : (-f) t ∈ Complex.slitPlane := by
      rw [Pi.neg_apply, Complex.mem_slitPlane_iff]
      exact Or.inl (by simp only [Complex.neg_re]; linarith [ht.2])
    have hneg : AnalyticAt ℝ (Complex.log ∘ (-f)) t :=
      ((analyticAt_clog hmem).restrictScalars (𝕜 := ℝ)).comp hf.neg
    refine (hneg.add (analyticAt_const (v := (Real.pi : ℂ) * Complex.I))).congr ?_
    filter_upwards [h] with s hs
    have hpos : 0 ≤ (-f s).re := by simp only [Complex.neg_re]; linarith [hs.2]
    have hfs : -f s = ((-f s).re : ℂ) := Complex.ext (by simp) (by simp [hs.1])
    simp only [Pi.add_apply, Function.comp_apply, Pi.neg_apply]
    rw [log_of_re_neg hs.1 hs.2, hfs, ← Complex.ofReal_log hpos]
    simp

/-- A function with derivative `0` on an open preconnected set, such as an open interval, is
constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ t ∈ U, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) : f s = f t :=
  hU.is_const_of_deriv_eq_zero hc (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hf u hu).deriv) hs ht

/-- A function with the same values near `t` is regular for the logarithm where `f` is. -/
theorem LogRegularAt.congr {f g : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t) (hfg : f =ᶠ[𝓝 t] g) :
    LogRegularAt g t := by
  rcases h with h | h
  · exact Or.inl (by rwa [← hfg.self_of_nhds])
  · exact Or.inr (by filter_upwards [h, hfg] with s hs hfs; rwa [← hfs])

namespace Expr

/-- **The derivative of a value** at a regular point is `dval`. -/
theorem hasDerivAt_val : ∀ (e : Expr) {t : ℝ}, e.Regular t → HasDerivAt e.val (e.dval t) t
  | .x, t, _ => by simpa [val, dval] using (hasDerivAt_id t).ofReal_comp
  | .rat _, t, _ => hasDerivAt_const t _
  | .I, t, _ => hasDerivAt_const t _
  | .pi, t, _ => hasDerivAt_const t _
  | .add a b, _, h => (hasDerivAt_val a h.1).add (hasDerivAt_val b h.2)
  | .mul a b, _, h => (hasDerivAt_val a h.1).mul (hasDerivAt_val b h.2)
  | .neg a, _, h => (hasDerivAt_val a h).neg
  | .inv a, _, h => (hasDerivAt_val a h.1).inv h.2
  | .pow a k, t, h => by
    have hk : a.val t ≠ 0 ∨ 0 ≤ k := by
      by_cases hk : k < 0
      · exact Or.inl (h.2 hk)
      · exact Or.inr (not_lt.mp hk)
    exact (hasDerivAt_zpow k (a.val t) hk).comp t (hasDerivAt_val a h.1)
  | .exp a, _, h => (hasDerivAt_val a h).cexp
  | .log a, _, h => h.2.hasDerivAt (hasDerivAt_val a h.1)

/-- **A value is analytic** at a regular point. -/
theorem analyticAt_val : ∀ (e : Expr) {t : ℝ}, e.Regular t → AnalyticAt ℝ e.val t
  | .x, _, _ => Complex.ofRealCLM.analyticAt _
  | .rat _, _, _ => analyticAt_const
  | .I, _, _ => analyticAt_const
  | .pi, _, _ => analyticAt_const
  | .add a b, _, h => (analyticAt_val a h.1).add (analyticAt_val b h.2)
  | .mul a b, _, h => (analyticAt_val a h.1).mul (analyticAt_val b h.2)
  | .neg a, _, h => (analyticAt_val a h).neg
  | .inv a, _, h => (analyticAt_val a h.1).inv h.2
  | .pow a k, _, h => by
    by_cases hk : k < 0
    · exact (analyticAt_val a h.1).zpow (h.2 hk)
    · exact (analyticAt_val a h.1).zpow_nonneg (not_lt.mp hk)
  | .exp a, _, h => (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_val a h)
  | .log a, _, h => h.2.analyticAt (analyticAt_val a h.1)

/-- `log x` is regular at every `x ≠ 0`: in the slit plane for `x > 0`, and real and negative
near `x < 0`. -/
theorem regular_log_x {t : ℝ} (ht : t ≠ 0) : (Expr.log .x).Regular t := by
  refine ⟨trivial, ?_⟩
  rcases ht.lt_or_gt with ht | ht
  · exact Or.inr (by
      filter_upwards [Iio_mem_nhds ht] with s hs using ⟨by simp [val], by simpa [val] using hs⟩)
  · exact Or.inl (by simpa [val] using ht)

/-- `log x` is `log |x| + iπ` for `x < 0`. -/
theorem val_log_x_of_neg {t : ℝ} (ht : t < 0) :
    (Expr.log .x).val t = (Real.log (-t) : ℂ) + Real.pi * Complex.I := by
  simpa [val] using log_of_re_neg (z := (t : ℂ)) (by simp) (by simpa using ht)

/-- The value of an expression without `x` is the same at every point. -/
theorem val_eq_of_hasX : ∀ (e : Expr), e.hasX = false → ∀ s t, e.val s = e.val t
  | .x, h, _, _ => by simp [hasX] at h
  | .rat _, _, _, _ => rfl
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
theorem dval_eq_zero : ∀ (e : Expr), e.hasX = false → ∀ t, e.dval t = 0
  | .x, h, _ => by simp [hasX] at h
  | .rat _, _, _ => rfl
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

end Expr

end SympyProofs.Calculus.RischExpLogDecide
