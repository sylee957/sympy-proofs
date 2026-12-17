module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Expr
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The values of expressions at a real `t`, in `ℂ`, with the principal logarithm.

* **Regular points** (`Expr.Regular`). Each divisor and each base of a negative power is nonzero
  there, and each logarithm has the derivative `a′ / a` along the real line: its argument is in the
  slit plane `ℂ ∖ (−∞, 0]`, or is real and negative near the point. So `log x` is regular at every
  `x ≠ 0`, with the value `log |x| + iπ` for `x < 0`. A value is analytic at a regular point, so
  the regular points form an open set (`isOpen_setOf_regular`).
* **Evaluation** (`evalBy_rec`). A relation between expressions and elements that holds at the
  leaves and passes through the operations holds for every expression that `evalBy` reads.
* **Rewriting** (`val_replace`, `regular_replace`). A replacement that keeps the values and regular
  points at the subexpressions keeps those of the expression. A law `l = r` between constants holds
  when its sides have equal values and `r` is regular (`LawHolds`), and rewriting by such laws is an
  instance; so is putting a point in for `x`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology

/-- The principal logarithm of `f` has the derivative `f′ / f` along the real line at `t`: `f t`
is in the slit plane, or `f` is real and negative near `t`. -/
def LogRegularAt (f : ℝ → ℂ) (t : ℝ) : Prop :=
  f t ∈ Complex.slitPlane ∨ ∀ᶠ s in 𝓝 t, (f s).im = 0 ∧ (f s).re < 0

/-- `mapM` in `Option` gives the results in order. -/
theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → l.map f = vs.map some
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp [hv, mapM_some hvs]

theorem mem_of_mapM_some {α β : Type} {f : α → Option β} {l : List α} {vs : List β}
    (h : l.mapM f = some vs) {v : β} (hv : v ∈ vs) : ∃ a ∈ l, f a = some v :=
  List.mem_map.1 (mapM_some h ▸ List.mem_map_of_mem hv)

theorem mem_of_mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = .ok vs → ∀ {v}, v ∈ vs → ∃ a ∈ l, f a = .ok v
  | [], _, h, _, hv => by cases h; cases hv
  | a :: l, vs, h, v, hv => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨a, List.mem_cons_self, ‹_›⟩
    · obtain ⟨b, hb, h⟩ := mem_of_mapM_ok ‹_› hv
      exact ⟨b, List.mem_cons_of_mem a hb, h⟩

/-- The list without repeats has none. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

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

/-- Regularity for the logarithm pulls back along a continuous function. -/
theorem LogRegularAt.comp {f : ℝ → ℂ} {g : ℝ → ℝ} {t : ℝ} (h : LogRegularAt f (g t))
    (hg : ContinuousAt g t) : LogRegularAt (fun s => f (g s)) t :=
  h.imp id hg.eventually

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

/-- Whether `evalBy` takes the value of an expression from its `leaf`. -/
def isLeaf : Expr → Bool
  | .x | .I | .pi | .exp _ | .log _ => true
  | _ => false

/-- **Induction on an evaluation.** A relation `W` between expressions and values that is closed
under the operations, and holds for the leaves, holds for an expression and its value. At an
exponential or a logarithm, it may be used for the argument. -/
theorem evalBy_rec {R : Type} {o : Ops R} {leaf : Expr → Option R} {W : Expr → R → Prop}
    {e : Expr} {x : R} (h : evalBy o leaf e = some x)
    (hrat : ∀ q, W (.rat q) (o.rat q))
    (hadd : ∀ {a b x y}, W a x → W b y → W (.add a b) (o.add x y))
    (hmul : ∀ {a b x y}, W a x → W b y → W (.mul a b) (o.mul x y))
    (hneg : ∀ {a x}, W a x → W (.neg a) (o.neg x))
    (hinv : ∀ {a x}, W a x → o.isZero x = false → W (.inv a) (o.inv x))
    (hpow : ∀ {a x} {k : ℤ}, W a x → (k < 0 → o.isZero x = false) → W (.pow a k) (o.pow x k))
    (hleaf : ∀ {e x}, e.isLeaf = true → leaf e = some x →
      (∀ {a v}, e = .exp a ∨ e = .log a → evalBy o leaf a = some v → W a v) → W e x) :
    W e x := by
  induction e generalizing x with
  | x | I | pi => exact hleaf rfl h (by simp)
  | rat q => exact Option.some.inj h ▸ hrat q
  | add a b iha ihb | mul a b iha ihb =>
    simp only [evalBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    first | exact hadd (iha hx) (ihb hy) | exact hmul (iha hx) (ihb hy)
  | neg a ih =>
    simp only [evalBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hneg (ih hx)
  | inv a ih =>
    simp only [evalBy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h with h0
    cases h
    exact hinv (ih hx) (Bool.eq_false_of_not_eq_true h0)
  | pow a k ih =>
    simp only [evalBy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h with h0
    cases h
    exact hpow (ih hx) fun hk => by simpa [hk] using h0
  | exp a ih | log a ih =>
    refine hleaf rfl h fun {b v} hb hv => ?_
    simp only [reduceCtorEq, Expr.exp.injEq, Expr.log.injEq, or_false, false_or] at hb
    exact hb ▸ ih (hb ▸ hv)

/-- The value of an expression of rational numbers. -/
theorem ratValue_val {a : Expr} {r : ℚ} (h : a.ratValue = some r) (t : ℝ) : a.val t = r :=
  evalBy_rec (W := fun a (r : ℚ) => a.val t = r) h (fun _ => rfl)
    (fun ha hb => by simp [ratOps, val, ha, hb]) (fun ha hb => by simp [ratOps, val, ha, hb])
    (fun ha => by simp [ratOps, val, ha]) (fun ha _ => by simp [ratOps, val, ha])
    (fun ha _ => by simp [ratOps, val, ha]) (fun _ h _ => by cases h)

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

open Filter Topology

/-- A function `ℝ → ℂ` with nonzero values where its principal logarithm is regular. -/
theorem LogRegularAt.ne_zero {f : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t) : f t ≠ 0 := by
  rcases h with h | h
  · exact Complex.slitPlane_ne_zero h
  · intro h0
    have := h.self_of_nhds.2
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this

/-- The principal logarithm of a constant function is regular everywhere if it is somewhere. -/
theorem LogRegularAt.of_const {f : ℝ → ℂ} {t s : ℝ} (hf : ∀ a b, f a = f b)
    (h : LogRegularAt f t) : LogRegularAt f s := by
  rcases h with h | h
  · exact Or.inl (hf s t ▸ h)
  · exact Or.inr (Eventually.of_forall fun u => hf u t ▸ h.self_of_nhds)

/-- The principal logarithm of a nonzero rational constant is regular. -/
theorem logRegularAt_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : LogRegularAt (fun _ => (q : ℂ)) s := by
  rcases lt_or_gt_of_ne hq with h | h
  · refine Or.inr (Eventually.of_forall fun _ => ⟨?_, ?_⟩)
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_im]
    · rw [← Complex.ofReal_ratCast, Complex.ofReal_re]; exact_mod_cast h
  · refine Or.inl ?_
    rw [← Complex.ofReal_ratCast]
    exact Complex.ofReal_mem_slitPlane.2 (by exact_mod_cast h)

namespace Expr

/-- A constant is regular everywhere if it is somewhere. -/
theorem Regular.of_hasX : ∀ (e : Expr), e.hasX = false → ∀ {t s : ℝ}, e.Regular t → e.Regular s
  | .x, h, _, _, _ => by simp [hasX] at h
  | .rat _, _, _, _, _ => trivial
  | .I, _, _, _, _ => trivial
  | .pi, _, _, _, _ => trivial
  | .add a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .mul a b, h, _, _, hr => by
    simp only [hasX, Bool.or_eq_false_iff] at h
    exact ⟨Regular.of_hasX a h.1 hr.1, Regular.of_hasX b h.2 hr.2⟩
  | .neg a, h, _, _, hr => Regular.of_hasX a h hr
  | .inv a, h, t, s, hr => ⟨Regular.of_hasX a h hr.1, val_eq_of_hasX a h s t ▸ hr.2⟩
  | .pow a _, h, t, s, hr =>
    ⟨Regular.of_hasX a h hr.1, fun hk => val_eq_of_hasX a h s t ▸ hr.2 hk⟩
  | .exp a, h, _, _, hr => Regular.of_hasX a h hr
  | .log a, h, _, _, hr =>
    ⟨Regular.of_hasX a h hr.1, hr.2.of_const (val_eq_of_hasX a h)⟩

theorem regular_log_rat {q : ℚ} (hq : q ≠ 0) (s : ℝ) : (Expr.log (.rat q)).Regular s :=
  ⟨trivial, logRegularAt_rat hq s⟩

theorem regular_logNegOne (s : ℝ) : logNegOne.Regular s := regular_log_rat (by norm_num) s

@[simp] theorem val_logNegOne (s : ℝ) : logNegOne.val s = Real.pi * Complex.I := by
  simp [logNegOne, val, Complex.log_neg_one]

theorem val_addE (a b : Expr) (s : ℝ) : (addE a b).val s = a.val s + b.val s := by
  unfold addE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_addE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (addE a b).Regular s := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem hasX_addE {a b : Expr} (ha : a.hasX = false) (hb : b.hasX = false) :
    (addE a b).hasX = false := by
  unfold addE
  split_ifs
  · exact hb
  · exact ha
  · simp [hasX, ha, hb]

theorem val_mulE (a b : Expr) (s : ℝ) : (mulE a b).val s = a.val s * b.val s := by
  unfold mulE
  split_ifs with ha hb
  · subst ha; simp [val]
  · subst hb; simp [val]
  · rfl

theorem regular_mulE {a b : Expr} {s : ℝ} (ha : a.Regular s) (hb : b.Regular s) :
    (mulE a b).Regular s := by
  unfold mulE
  split_ifs
  · exact hb
  · exact ha
  · exact ⟨ha, hb⟩

theorem val_scaleE (q : ℚ) (a : Expr) (s : ℝ) : (scaleE q a).val s = q * a.val s := by
  unfold scaleE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · split
    · simp [val]
    · split_ifs with h
      · simp only [val, ← mul_assoc]
        rw [← Rat.cast_mul, h, Rat.cast_one, one_mul]
      · simp [val, mul_assoc]
    · rfl

theorem regular_scaleE {q : ℚ} {a : Expr} {s : ℝ} (ha : a.Regular s) : (scaleE q a).Regular s := by
  unfold scaleE
  split_ifs
  · trivial
  · exact ha
  · split
    · trivial
    · split_ifs
      · exact ha.2
      · exact ⟨trivial, ha.2⟩
    · exact ⟨trivial, ha⟩

theorem hasX_scaleE {q : ℚ} {a : Expr} (ha : a.hasX = false) : (scaleE q a).hasX = false := by
  unfold scaleE
  split_ifs
  · rfl
  · exact ha
  · split
    · rfl
    · split_ifs
      · simpa [hasX] using ha
      · simpa [hasX] using ha
    · simp [hasX, ha]

theorem val_powE (a : Expr) (k : ℤ) (s : ℝ) : (powE a k).val s = a.val s ^ k := by
  unfold powE
  split_ifs with h0 h1
  · simp [val, h0]
  · simp [h1]
  · rfl

theorem regular_powE {a : Expr} {k : ℤ} {s : ℝ} (ha : a.Regular s) (h0 : a.val s ≠ 0) :
    (powE a k).Regular s := by
  unfold powE
  split_ifs
  · trivial
  · exact ha
  · exact ⟨ha, fun _ => h0⟩

theorem val_sumE (es : List Expr) (s : ℝ) : (sumE es).val s = (es.map fun e => e.val s).sum := by
  induction es with
  | nil => simp [sumE, val]
  | cons e es ih =>
    simp only [sumE, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [val_addE, ih]

theorem regular_sumE {es : List Expr} {s : ℝ} (h : ∀ e ∈ es, e.Regular s) :
    (sumE es).Regular s := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact regular_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem hasX_sumE {es : List Expr} (h : ∀ e ∈ es, e.hasX = false) : (sumE es).hasX = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact hasX_addE (h e List.mem_cons_self) (ih fun e' he => h e' (List.mem_cons_of_mem e he))

theorem val_prodPow (fs : List (Expr × ℤ)) (s : ℝ) :
    (prodPow fs).val s = (fs.map fun f => f.1.val s ^ f.2).prod := by
  induction fs with
  | nil => simp [prodPow, val]
  | cons f fs ih =>
    simp only [prodPow, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [val_mulE, val_powE, ih]

/-- A product of powers is regular where the factors with nonzero exponents are regular and
nonzero. -/
theorem regular_prodPow {fs : List (Expr × ℤ)} {s : ℝ}
    (h : ∀ f ∈ fs, f.2 ≠ 0 → f.1.Regular s ∧ f.1.val s ≠ 0) : (prodPow fs).Regular s := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    refine regular_mulE ?_ (ih fun f' hf' => h f' (List.mem_cons_of_mem f hf'))
    by_cases h0 : f.2 = 0
    · simp only [powE, h0, ↓reduceIte]
      trivial
    · have hf := h f List.mem_cons_self h0
      exact regular_powE hf.1 hf.2

/-- `I^{2j} = (−1)ʲ`, as a sign. -/
theorem I_zpow_even {d : ℤ} (h : d % 2 = 0) :
    Complex.I ^ d = (((if d / 2 % 2 = 0 then 1 else -1 : ℚ)) : ℂ) := by
  have hd : d = 2 * (d / 2) := by omega
  rw [hd, zpow_mul, zpow_two, Complex.I_mul_I, Int.mul_ediv_cancel_left _ two_ne_zero]
  split_ifs with h2
  · simpa using (Int.even_iff.2 h2).neg_one_zpow
  · simpa using (Int.odd_iff.2 (by omega)).neg_one_zpow

theorem val_pairOf (c : Expr × ℤ × ℤ) (s : ℝ) :
    (collectIPi.pairOf c).val s = c.1.val s * Complex.I ^ c.2.1 * (Real.pi : ℂ) ^ c.2.2 := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsplit : Complex.I ^ c.2.1 = Complex.I ^ (c.2.1 - c.2.2) * Complex.I ^ c.2.2 := by
    rw [← zpow_add₀ hI, sub_add_cancel]
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    simp only [val_mulE, val_scaleE, val_powE, val_logNegOne, hsplit, I_zpow_even h1, mul_zpow]
    ring
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    simp only [val_mulE, val_powE, val, h2, zpow_zero, mul_one]
  rw [ite_eq_right h2]
  simp only [val_mulE, val_powE, val_logNegOne, val, hsplit, mul_zpow]
  ring

theorem regular_pairOf {c : Expr × ℤ × ℤ} {t : ℝ} (h : c.1.Regular t) :
    (collectIPi.pairOf c).Regular t := by
  have hl := regular_powE (k := c.2.2) (regular_logNegOne t)
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  unfold collectIPi.pairOf
  by_cases h1 : (c.2.1 - c.2.2) % 2 = 0
  · rw [ite_eq_left h1]
    exact regular_mulE (regular_scaleE h) hl
  rw [ite_eq_right h1]
  by_cases h2 : c.2.1 = 0
  · rw [ite_eq_left h2]
    exact regular_mulE h (regular_powE trivial (by simp [val, Real.pi_ne_zero]))
  rw [ite_eq_right h2]
  exact regular_mulE (regular_mulE h (regular_powE trivial Complex.I_ne_zero)) hl

/-- `e = r · Iᵃ · πᵇ` for `(r, a, b) = collectIPi e`. -/
theorem val_collectIPi : ∀ (e : Expr) (s : ℝ),
    e.collectIPi.1.val s * Complex.I ^ e.collectIPi.2.1 * (Real.pi : ℂ) ^ e.collectIPi.2.2 =
      e.val s
  | .x, _ => by simp [collectIPi]
  | .rat _, _ => by simp [collectIPi]
  | .I, _ => by simp [collectIPi, val]
  | .pi, _ => by simp [collectIPi, val]
  | .mul a b, s => by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [collectIPi, val, val_mulE, ← val_collectIPi a s, ← val_collectIPi b s,
      zpow_add₀ hI, zpow_add₀ hpi]
    ring
  | .pow a k, s => by
    simp only [collectIPi]
    split_ifs with h1
    · simp [val, ← val_collectIPi a s, h1, zpow_mul, mul_zpow]
    · simp only [val, ← val_collectIPi a s, zpow_mul, mul_zpow]
  | .inv a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s, zpow_neg, mul_inv]
  | .neg a, s => by
    simp only [collectIPi, val, ← val_collectIPi a s]
    ring
  | .add a b, s => by
    simp [collectIPi, val, val_pairOf, val_collectIPi a s, val_collectIPi b s]
  | .exp a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]
  | .log a, s => by simp [collectIPi, val, val_pairOf, val_collectIPi a s]

/-- `pairIPi` keeps the value. -/
theorem val_pairIPi (e : Expr) (s : ℝ) : e.pairIPi.val s = e.val s := by
  unfold pairIPi
  split_ifs
  · rw [val_pairOf, val_collectIPi]
  · rfl

/-- The rest of `collectIPi` is regular where `e` is. -/
theorem regular_collectIPi : ∀ (e : Expr) {t : ℝ}, e.Regular t → e.collectIPi.1.Regular t
  | .x, _, h => h
  | .rat _, _, h => h
  | .I, _, _ => trivial
  | .pi, _, _ => trivial
  | .mul a b, _, h => regular_mulE (regular_collectIPi a h.1) (regular_collectIPi b h.2)
  | .pow a k, t, h => by
    simp only [collectIPi]
    split_ifs
    · trivial
    · exact ⟨regular_collectIPi a h.1, fun hk hz => h.2 hk (by
        rw [← val_collectIPi a t]; simp [hz])⟩
  | .inv a, t, h => ⟨regular_collectIPi a h.1, fun hz => h.2 (by
      rw [← val_collectIPi a t]; simp [hz])⟩
  | .neg a, _, h => regular_collectIPi a h
  | .add a b, _, h =>
    ⟨regular_pairOf (regular_collectIPi a h.1), regular_pairOf (regular_collectIPi b h.2)⟩
  | .exp a, _, h => regular_pairOf (regular_collectIPi a h)
  | .log a, _, h => ⟨regular_pairOf (regular_collectIPi a h.1), h.2.congr
      (Filter.Eventually.of_forall fun s => by
        simp only [val_pairOf, val_collectIPi])⟩

/-- `pairIPi` keeps regular points. -/
theorem regular_pairIPi {e : Expr} {t : ℝ} (h : e.Regular t) : e.pairIPi.Regular t := by
  unfold pairIPi
  split_ifs
  · exact regular_pairOf (regular_collectIPi e h)
  · exact h

end Expr

/-- A law `l = r` between constants: at every point, the sides have equal values and `r` is
regular. -/
def LawHolds (l : Expr × Expr) : Prop := ∀ s, l.1.val s = l.2.val s ∧ l.2.Regular s

namespace Expr

section Replace

variable {f : Expr → Option Expr} {g : ℝ → ℝ} {U : Set ℝ}

/-- **Replacing.** When each replacement has on `U` the values that `a` has along `g`, and `x` is
replaced unless `g` fixes `U`, the result has on `U` the values of `e` along `g`. -/
theorem val_replace (hx : f .x = none → ∀ s ∈ U, g s = s)
    (hf : ∀ a r, f a = some r → ∀ s ∈ U, r.val s = a.val (g s)) (e : Expr) :
    ∀ s ∈ U, (replace f e).val s = e.val (g s) := by
  intro s hs
  induction e with
  | x =>
    unfold replace
    split
    · exact hf _ _ ‹_› s hs
    · simp only [val, hx ‹_› s hs]
  | rat | I | pi =>
    unfold replace
    split
    · exact hf _ _ ‹_› s hs
    · rfl
  | add a b iha ihb | mul a b iha ihb =>
    unfold replace
    split
    · exact hf _ _ ‹_› s hs
    · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold replace
    split
    · exact hf _ _ ‹_› s hs
    · simp only [val, ih]

/-- **Replacing keeps regular points** on an open `U`, when the replacements are regular there and
`g` is continuous. -/
theorem regular_replace (hU : IsOpen U) (hg : Continuous g) (hx : f .x = none → ∀ s ∈ U, g s = s)
    (hf : ∀ a r, f a = some r → ∀ s ∈ U, r.val s = a.val (g s))
    (hr : ∀ a r, f a = some r → ∀ s ∈ U, a.Regular (g s) → r.Regular s) {e : Expr} {s : ℝ}
    (hs : s ∈ U) (he : e.Regular (g s)) : (replace f e).Regular s := by
  induction e with
  | x | rat | I | pi =>
    unfold replace
    split
    · exact hr _ _ ‹_› s hs he
    · trivial
  | add a b iha ihb | mul a b iha ihb =>
    unfold replace
    split
    · exact hr _ _ ‹_› s hs he
    · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold replace
    split
    · exact hr _ _ ‹_› s hs he
    · exact ih he
  | inv a ih | pow a k ih =>
    unfold replace
    split
    · exact hr _ _ ‹_› s hs he
    · exact ⟨ih he.1, by rw [val_replace hx hf a s hs]; exact he.2⟩
  | log a ih =>
    unfold replace
    split
    · exact hr _ _ ‹_› s hs he
    · refine ⟨ih he.1, (he.2.comp hg.continuousAt).congr ?_⟩
      filter_upwards [hU.mem_nhds hs] with u hu using (val_replace hx hf a u hu).symm

end Replace

/-- `e` at `q` has the value of `e` at `q` everywhere. -/
theorem val_atPoint (q : ℚ) (e : Expr) (s : ℝ) : (e.atPoint q).val s = e.val q :=
  val_replace (U := Set.univ) (g := fun _ => q) (by simp)
    (fun a r h s _ => by split_ifs at h with ha; cases h; simp [ha, val]) e s trivial

/-- `e` at a regular point `q` is regular everywhere. -/
theorem regular_atPoint (q : ℚ) (e : Expr) (he : e.Regular q) (s : ℝ) : (e.atPoint q).Regular s :=
  regular_replace (g := fun _ => q) isOpen_univ continuous_const (by simp)
    (fun a r h s _ => by split_ifs at h with ha; cases h; simp [ha, val])
    (fun a r h s _ _ => by split_ifs at h; cases h; trivial) trivial he

/-- Rules that hold on `U` keep the values in `U`. -/
theorem val_rewrite_on {ls : List (Expr × Expr)} {U : Set ℝ}
    (hl : ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s) (e : Expr) {s : ℝ} (hs : s ∈ U) :
    (rewrite ls e).val s = e.val s := by
  induction ls generalizing e with
  | nil => rfl
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    rw [ih fun l' hl' => hl l' (List.mem_cons_of_mem l hl')]
    exact val_replace (g := id) (fun _ _ _ => rfl) (fun a r h s hs => by
      split_ifs at h with ha; cases h; rw [ha]; exact (hl l List.mem_cons_self s hs).symm) e s hs

/-- Rules that hold on an open `U`, with right sides regular there, keep the regular points in
`U`. -/
theorem regular_rewrite_on {ls : List (Expr × Expr)} {U : Set ℝ} (hU : IsOpen U)
    (hl : ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s ∧ l.2.Regular s) {e : Expr} {s : ℝ}
    (hs : s ∈ U) (he : e.Regular s) : (rewrite ls e).Regular s := by
  induction ls generalizing e with
  | nil => exact he
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    have h1 := hl l List.mem_cons_self
    refine ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl')) ?_
    exact regular_replace (g := id) hU continuous_id (fun _ _ _ => rfl)
      (fun a r h s hs => by split_ifs at h with ha; cases h; rw [ha]; exact (h1 s hs).1.symm)
      (fun a r h s hs _ => by split_ifs at h; cases h; exact (h1 s hs).2) hs he

/-- What `rewriteC` puts in by laws that hold: the same values, and regular where `a` is. -/
theorem rewriteC_law {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (a r : Expr)
    (h : (match ls.find? fun l => l.1 = a with
      | some l => some l.2
      | none => if a.isKey then some a else none) = some r) (s : ℝ) :
    r.val s = a.val s ∧ (a.Regular s → r.Regular s) := by
  split at h
  · rename_i l hf
    cases h
    have h1 := hl l (List.mem_of_find?_eq_some hf) s
    have h2 := List.find?_some hf
    rw [← of_decide_eq_true h2]
    exact ⟨h1.1.symm, fun _ => h1.2⟩
  · split_ifs at h
    cases h
    exact ⟨rfl, id⟩

theorem val_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) (e : Expr) (s : ℝ) :
    (rewriteC ls e).val s = e.val s :=
  val_replace (U := Set.univ) (g := id) (fun _ _ _ => rfl)
    (fun a r h s _ => (rewriteC_law hl a r h s).1) e s trivial

theorem regular_rewriteC {ls : List (Expr × Expr)} (hl : ∀ l ∈ ls, LawHolds l) {e : Expr} {s : ℝ}
    (he : e.Regular s) : (rewriteC ls e).Regular s :=
  regular_replace (g := id) isOpen_univ continuous_id (fun _ _ _ => rfl)
    (fun a r h s _ => (rewriteC_law hl a r h s).1)
    (fun a r h s _ => (rewriteC_law hl a r h s).2) trivial he

/-- An algebraic number by its form is a constant. -/
theorem hasX_of_isAlg (e : Expr) (h : e.isAlg = true) : e.hasX = false := by
  fun_induction Expr.isAlg e with
  | case1 | case2 => rfl
  | case3 a b iha ihb | case4 a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    simp [hasX, iha h.1, ihb h.2]
  | case5 a ih | case6 a ih | case7 a k ih => simpa [hasX] using ih h
  | case8 q a ih => simpa [hasX] using ih h
  | case9 => cases h

theorem isAlg_of_isKey {e : Expr} (h : e.isKey = true) : e.isAlg = true := by
  unfold isKey at h
  split at h
  · rfl
  · exact h
  · cases h

/-- An expression in `e` is regular where `e` is. -/
theorem regular_of_mem_subs {a : Expr} {t : ℝ} : ∀ {e : Expr}, a ∈ e.subs → e.Regular t →
    a.Regular t
  | .x, h, he | .rat _, h, he | .I, h, he | .pi, h, he => List.mem_singleton.1 h ▸ he
  | .add b c, h, he | .mul b c, h, he => by
    rcases List.mem_append.1 h with h | h
    · exact (List.mem_append.1 h).elim (regular_of_mem_subs · he.1) (regular_of_mem_subs · he.2)
    · exact List.mem_singleton.1 h ▸ he
  | .neg b, h, he | .exp b, h, he =>
    (List.mem_append.1 h).elim (regular_of_mem_subs · he) fun h => List.mem_singleton.1 h ▸ he
  | .inv b, h, he | .pow b _, h, he | .log b, h, he =>
    (List.mem_append.1 h).elim (regular_of_mem_subs · he.1) fun h => List.mem_singleton.1 h ▸ he

theorem self_mem_subs (e : Expr) : e ∈ e.subs := by cases e <;> simp [subs]

/-- A node of `e` is in `e`. -/
theorem mem_subs_of_mem_nodes {a e : Expr} (h : a ∈ e.nodes) : a ∈ e.subs := by
  fun_induction nodes e with
  | case1 e => exact List.mem_singleton.1 h ▸ self_mem_subs e
  | _ => grind [subs]

/-- An exponential or a logarithm. -/
def IsGen (g : Expr) : Prop := (∃ u, g = .exp u) ∨ ∃ a, g = .log a

theorem isGen_iff {g : Expr} : g.isGen = true ↔ g.IsGen := by
  cases g <;> simp [isGen, IsGen]

theorem IsGen.regular_arg {g : Expr} (hg : g.IsGen) {t : ℝ} (h : g.Regular t) :
    g.arg.Regular t := by
  rcases hg with ⟨u, rfl⟩ | ⟨a, rfl⟩
  · exact h
  · exact h.1

/-- The logarithm of a constant that is not `0` is regular. -/
theorem regular_log_const {a : Expr} (hx : a.hasX = false) (h0 : ∀ s, a.val s ≠ 0)
    (hr : ∀ s, a.Regular s) (s : ℝ) : (Expr.log a).Regular s := by
  refine ⟨hr s, ?_⟩
  by_cases h : a.val s ∈ Complex.slitPlane
  · exact Or.inl h
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine Or.inr (Filter.Eventually.of_forall fun t => ?_)
    rw [val_eq_of_hasX a hx t s]
    refine ⟨h.2, lt_of_le_of_ne h.1 fun hre => h0 s (Complex.ext hre h.2)⟩

end Expr

end SympyProofs.Calculus.RischExpLogDecide
