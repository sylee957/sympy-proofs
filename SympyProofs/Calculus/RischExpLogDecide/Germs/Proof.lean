module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.FieldTheory.Differential.Basic

/-! The differential field `𝓜 y` (`Mero y`) of germs at a real `y`: the germs on punctured
neighbourhoods of `y` of functions `ℝ → ℂ` meromorphic at `y`, with `d/dx`. It holds the
integrand and an arbitrary antiderivative, each with its own branches, as germs of analytic
functions.

* `Mero y` is a subring of `Germ (𝓝[≠] y) ℂ`, and a field: a germ that is not `0` has no zero on
  a punctured neighbourhood, by the isolated zeros of meromorphic functions, so the pointwise
  inverse is its inverse.
* `d/dx` is well defined on germs on punctured neighbourhoods, since they are open, and is a
  derivation since a meromorphic function is analytic on a punctured neighbourhood.
* `Mero.of f hf` is the germ of `f`, and `Mero.val` the germ of an element. The operations and
  the inverse act on functions pointwise, and the derivative is `deriv`.
* `Mero.const` gives the constants, and `Mero.x` is the germ of `x`, with `x′ = 1`.
* The constants of `𝓜 y` are `ℂ` (`Mero.exists_const_of_deriv_eq_zero`, `ContainConstants`): a
  germ with derivative `0` is constant on the right of `y`, and a meromorphic function that is
  `0` there is `0` on a punctured neighbourhood. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology
open scoped Differential

/-- The germs at `y`, on punctured neighbourhoods, of functions `ℝ → ℂ` meromorphic at `y`. -/
def meroSubring (y : ℝ) : Subring (Germ (𝓝[≠] y) ℂ) where
  carrier := {g | ∃ f : ℝ → ℂ, MeromorphicAt f y ∧ (f : Germ (𝓝[≠] y) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  one_mem' := ⟨fun _ => 1, MeromorphicAt.const 1 y, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, MeromorphicAt.const 0 y, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

/-- `𝓜 y`: the germs at `y` of functions `ℝ → ℂ` meromorphic at `y`. -/
abbrev Mero (y : ℝ) : Type := meroSubring y

namespace Mero

variable {y : ℝ}

/-- The germ of a function meromorphic at `y`. -/
def of (f : ℝ → ℂ) (hf : MeromorphicAt f y) : Mero y := ⟨f, f, hf, rfl⟩

theorem exists_of (a : Mero y) : ∃ f hf, a = of f hf := by
  obtain ⟨_, f, hf, rfl⟩ := a
  exact ⟨f, hf, rfl⟩

theorem of_eq_of {f g : ℝ → ℂ} {hf : MeromorphicAt f y} {hg : MeromorphicAt g y} :
    of f hf = of g hg ↔ f =ᶠ[𝓝[≠] y] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem zero_eq : (0 : Mero y) = of (fun _ => 0) (MeromorphicAt.const 0 y) := rfl

theorem one_eq : (1 : Mero y) = of (fun _ => 1) (MeromorphicAt.const 1 y) := rfl

theorem of_add (f g : ℝ → ℂ) (hf : MeromorphicAt f y) (hg : MeromorphicAt g y) :
    of f hf + of g hg = of (f + g) (hf.add hg) := rfl

theorem of_mul (f g : ℝ → ℂ) (hf : MeromorphicAt f y) (hg : MeromorphicAt g y) :
    of f hf * of g hg = of (f * g) (hf.mul hg) := rfl

/-- A germ of a meromorphic function is `0` or has no zero on a punctured neighbourhood. -/
theorem eventually_ne_zero {f : ℝ → ℂ} {hf : MeromorphicAt f y} (h : of f hf ≠ 0) :
    ∀ᶠ z in 𝓝[≠] y, f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((of_eq_of (hg := MeromorphicAt.const 0 y)).2 h0) h
  · exact h0

/-- The pointwise inverse of a germ in `Mero y`. -/
noncomputable def inv (a : Mero y) : Mero y :=
  ⟨(a : Germ (𝓝[≠] y) ℂ)⁻¹, by
    obtain ⟨f, hf, rfl⟩ := exists_of a
    exact ⟨f⁻¹, hf.inv, Germ.coe_inv f⟩⟩

theorem inv_of (f : ℝ → ℂ) (hf : MeromorphicAt f y) : inv (of f hf) = of f⁻¹ hf.inv :=
  Subtype.ext (Germ.coe_inv f).symm

theorem mul_inv_cancel (a : Mero y) (ha : a ≠ 0) : a * inv a = 1 := by
  obtain ⟨f, hf, rfl⟩ := exists_of a
  rw [inv_of, of_mul, one_eq, of_eq_of]
  filter_upwards [eventually_ne_zero ha] with z hz
  exact mul_inv_cancel₀ hz

theorem inv_zero : inv (0 : Mero y) = 0 := by
  rw [zero_eq, inv_of, of_eq_of]
  exact Eventually.of_forall fun _ => _root_.inv_zero

noncomputable instance : Field (Mero y) where
  __ := (inferInstance : CommRing (meroSubring y))
  inv := inv
  mul_inv_cancel := mul_inv_cancel
  inv_zero := inv_zero
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem of_inv (f : ℝ → ℂ) (hf : MeromorphicAt f y) : (of f hf)⁻¹ = of f⁻¹ hf.inv :=
  inv_of f hf

/-- The constants: germs of constant functions. -/
noncomputable def const (y : ℝ) : ℂ →+* Mero y where
  toFun c := of (fun _ => c) (MeromorphicAt.const c y)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem const_apply (c : ℂ) : const y c = of (fun _ => c) (MeromorphicAt.const c y) := rfl

noncomputable instance : Algebra ℂ (Mero y) := (const y).toAlgebra

theorem meromorphicAt_ofReal (y : ℝ) : MeromorphicAt (fun t : ℝ => (t : ℂ)) y :=
  (Complex.ofRealCLM.analyticAt y).meromorphicAt

/-- The germ of `x`. -/
noncomputable def x (y : ℝ) : Mero y :=
  of (fun t => (t : ℂ)) (meromorphicAt_ofReal y)

/-- The germ of an element of `Mero y`. -/
def val (y : ℝ) : Mero y →+* Germ (𝓝[≠] y) ℂ := (meroSubring y).subtype

theorem val_injective : Function.Injective (val y) := Subtype.val_injective

theorem val_of (f : ℝ → ℂ) (hf : MeromorphicAt f y) : val y (of f hf) = f := rfl

theorem val_inv (a : Mero y) : val y a⁻¹ = (val y a)⁻¹ := rfl

/-- An element whose germ is that of a function with no zero on a punctured neighbourhood is
not `0`. -/
theorem ne_zero_of_val {a : Mero y} {f : ℝ → ℂ} (ha : val y a = f)
    (h : ∀ᶠ z in 𝓝[≠] y, f z ≠ 0) : a ≠ 0 := by
  rintro rfl
  have h0 : f =ᶠ[𝓝[≠] y] (0 : ℝ → ℂ) :=
    Germ.coe_eq.1 (ha.symm.trans (map_zero _) :
      (f : Germ (𝓝[≠] y) ℂ) = ((0 : ℝ → ℂ) : Germ (𝓝[≠] y) ℂ))
  obtain ⟨z, hz, hz0⟩ := (h.and h0).exists
  exact hz hz0

/-- The derivatives of functions that agree on a punctured neighbourhood agree there. -/
theorem deriv_eventuallyEq {f g : ℝ → ℂ} (h : f =ᶠ[𝓝[≠] y] g) :
    deriv f =ᶠ[𝓝[≠] y] deriv g := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with z hz hzy
  rw [isOpen_compl_singleton.nhdsWithin_eq hzy] at hz
  exact EventuallyEq.deriv_eq (f₁ := f) (f := g) hz

/-- `d/dx` on germs on punctured neighbourhoods of `y`. -/
noncomputable def derivGerm (y : ℝ) : Germ (𝓝[≠] y) ℂ → Germ (𝓝[≠] y) ℂ :=
  Germ.map' deriv fun _ _ h => deriv_eventuallyEq h

theorem derivGerm_coe (f : ℝ → ℂ) :
    derivGerm y (f : Germ (𝓝[≠] y) ℂ) = (deriv f : Germ (𝓝[≠] y) ℂ) :=
  Germ.map'_coe deriv (fun _ _ h => deriv_eventuallyEq h) f

/-- `d/dx` on `Mero y`. -/
noncomputable def derivFun (a : Mero y) : Mero y :=
  ⟨derivGerm y a, by
    obtain ⟨f, hf, rfl⟩ := exists_of a
    exact ⟨deriv f, hf.deriv, (derivGerm_coe f).symm⟩⟩

theorem derivFun_of (f : ℝ → ℂ) (hf : MeromorphicAt f y) :
    derivFun (of f hf) = of (deriv f) hf.deriv :=
  Subtype.ext (derivGerm_coe f)

/-- `d/dx` on `Mero y`, as an additive map. -/
noncomputable def derivAdd (y : ℝ) : Mero y →+ Mero y where
  toFun := derivFun
  map_zero' := by
    rw [zero_eq, derivFun_of, of_eq_of]
    exact Eventually.of_forall fun z => deriv_const z 0
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_of a
    obtain ⟨g, hg, rfl⟩ := exists_of b
    rw [of_add, derivFun_of, derivFun_of, derivFun_of, of_add, of_eq_of]
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact deriv_add hfz.differentiableAt hgz.differentiableAt

theorem derivAdd_leibniz (a b : Mero y) :
    derivAdd y (a * b) = a • derivAdd y b + b • derivAdd y a := by
  obtain ⟨f, hf, rfl⟩ := exists_of a
  obtain ⟨g, hg, rfl⟩ := exists_of b
  change derivFun _ = _ * derivFun _ + _ * derivFun _
  rw [of_mul, derivFun_of, derivFun_of, derivFun_of, of_mul, of_mul, of_add, of_eq_of]
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    (hfz.differentiableAt.hasDerivAt.mul hgz.differentiableAt.hasDerivAt).deriv]
  ring

/-- `d/dx` makes `Mero y` a differential field. -/
noncomputable instance : Differential (Mero y) :=
  ⟨Derivation.mk' (derivAdd y).toIntLinearMap derivAdd_leibniz⟩

theorem deriv_of (f : ℝ → ℂ) (hf : MeromorphicAt f y) :
    (of f hf)′ = of (deriv f) hf.deriv :=
  derivFun_of f hf

theorem val_deriv (a : Mero y) : val y a′ = derivGerm y (val y a) := rfl

theorem const_deriv (c : ℂ) : (const y c)′ = 0 := by
  rw [const_apply, deriv_of, zero_eq, of_eq_of]
  exact Eventually.of_forall fun z => deriv_const z c

theorem x_deriv : (x y)′ = 1 := by
  rw [x, deriv_of, one_eq, of_eq_of]
  refine Eventually.of_forall fun z => ?_
  exact (Complex.ofRealCLM.hasDerivAt (x := z)).deriv

/-- **The constants.** A germ with derivative `0` is a constant. On the right of `y` the
function is analytic with derivative `0`, so it is a constant `c` on an interval `(y, u)`. Then
`f − c` is meromorphic and `0` on `(y, u)`, so `0` on a punctured neighbourhood. -/
theorem exists_const_of_deriv_eq_zero {a : Mero y} (h : a′ = 0) : ∃ c, const y c = a := by
  obtain ⟨f, hf, rfl⟩ := exists_of a
  rw [deriv_of, zero_eq, of_eq_of] at h
  have hGT : 𝓝[>] y ≤ 𝓝[≠] y :=
    nhdsWithin_mono y fun _ hz => Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 hz).ne'
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hGT (hf.eventually_analyticAt.and h))
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hsub hz).1.differentiableAt.differentiableWithinAt) fun z hz => (hsub hz).2
  refine ⟨c, ?_⟩
  rw [const_apply, of_eq_of]
  have hfc : MeromorphicAt (fun z => f z - c) y := hf.sub (MeromorphicAt.const c y)
  rcases hfc.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · filter_upwards [h0] with z hz
    exact (sub_eq_zero.1 hz).symm
  · have hc' : ∀ᶠ z in 𝓝[>] y, f z = c := mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨u, hu, hc⟩
    have h1 : ∀ᶠ z in 𝓝[>] y, f z - c ≠ 0 := hGT h0
    obtain ⟨z, hz0, hzc⟩ := (h1.and hc').exists
    exact absurd (sub_eq_zero.2 hzc) hz0

/-- The constants of `𝓜 y` are `ℂ`. -/
instance : Differential.ContainConstants ℂ (Mero y) where
  mem_range_of_deriv_eq_zero h := RingHom.mem_range.2 (exists_const_of_deriv_eq_zero h)

end Mero

end SympyProofs.Calculus.RischExpLogDecide
