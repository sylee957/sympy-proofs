module

public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Elem
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Germs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Denotation: a valuation by functions `ℝ → ℂ` that gives a term a value on an open set `J`,
pointwise and with any branch. Its germs at any `y ∈ J` are a valid valuation in `𝓜 y`.

* `Elem.fval ρ G` is the value of `G` as a function, by `Elem.eval` in `ℝ → ℂ`.
* `Elem.Denotes J ρ G`: on `J`, every inverse is of a value with no zero, an exponential of `g`
  has the value `exp ∘ g`, a logarithm of `g` has an analytic value `ℓ` with `exp ∘ ℓ = g`, and
  a root has an analytic value that is a simple root of its polynomial.
* `Elem.Denotes.analyticOnNhd`: then `G` has an analytic value on an open `J`.
* `Elem.Denotes.valid`: the germs at `y ∈ J` of the values of `ρ` are a valid valuation of `G`
  in `𝓜 y`, with the constants and the germ of `x`; and `Elem.Denotes.val_eval`: the value of
  `G` there is the germ of `fval ρ G`.
* `Elem.Denotes.valid_deriv`: there `Elem.deriv G` is valid, with the germ of the derivative of
  `fval ρ G`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Filter Topology Finset
open scoped Differential

namespace Elem

/-- The value of a term as a function `ℝ → ℂ`, pointwise, with `ρ` the values of the
exponentials, logarithms and roots. -/
noncomputable def fval (ρ : Elem ℂ → ℝ → ℂ) (G : Elem ℂ) : ℝ → ℂ :=
  G.eval (Pi.constRingHom ℝ ℂ) (fun t => (t : ℂ)) ρ

/-- `ρ` gives `G` a value on `J`, pointwise and with any branch. On `J`, every inverse is of a
value with no zero, an exponential of `g` has the value `exp ∘ g`, a logarithm of `g` has an
analytic value `ℓ` with `exp ∘ ℓ = g`, and a root of `Σᵢ gᵢ rⁱ` has an analytic value `r` with
`Σᵢ gᵢ rⁱ = 0` and no zero of `Σᵢ i gᵢ rⁱ⁻¹`. -/
def Denotes (J : Set ℝ) (ρ : Elem ℂ → ℝ → ℂ) : Elem ℂ → Prop
  | x => True
  | const _ => True
  | add G H => G.Denotes J ρ ∧ H.Denotes J ρ
  | mul G H => G.Denotes J ρ ∧ H.Denotes J ρ
  | neg G => G.Denotes J ρ
  | inv G => G.Denotes J ρ ∧ ∀ t ∈ J, G.fval ρ t ≠ 0
  | exp G => G.Denotes J ρ ∧ ∀ t ∈ J, ρ (exp G) t = Complex.exp (G.fval ρ t)
  | log G => G.Denotes J ρ ∧ AnalyticOnNhd ℝ (ρ (log G)) J ∧
      ∀ t ∈ J, Complex.exp (ρ (log G) t) = G.fval ρ t
  | root d G => (∀ i, (G i).Denotes J ρ) ∧ AnalyticOnNhd ℝ (ρ (root d G)) J ∧
      ∀ t ∈ J, ∑ i : Fin (d + 1), (G i).fval ρ t * ρ (root d G) t ^ (i : ℕ) = 0 ∧
        ∑ i : Fin (d + 1), ((i : ℕ) : ℂ) * (G i).fval ρ t * ρ (root d G) t ^ ((i : ℕ) - 1) ≠ 0
termination_by structural G => G

variable {J : Set ℝ} {ρ : Elem ℂ → ℝ → ℂ}

/-- A term that `ρ` denotes on an open `J` has an analytic value there. -/
theorem Denotes.analyticOnNhd (hJ : IsOpen J) (G : Elem ℂ) (hD : G.Denotes J ρ) :
    AnalyticOnNhd ℝ (G.fval ρ) J := by
  induction G with
  | x => exact fun t _ => Complex.ofRealCLM.analyticAt t
  | const c => exact fun _ _ => analyticAt_const
  | add G H ihG ihH => exact fun t ht => (ihG hD.1 t ht).add (ihH hD.2 t ht)
  | mul G H ihG ihH => exact fun t ht => (ihG hD.1 t ht).mul (ihH hD.2 t ht)
  | neg G ih => exact fun t ht => (ih hD t ht).neg
  | inv G ih => exact fun t ht => (ih hD.1 t ht).inv (hD.2 t ht)
  | exp G ih =>
    intro t ht
    have h : AnalyticAt ℝ (fun s => Complex.exp (G.fval ρ s)) t :=
      analyticAt_cexp.restrictScalars.comp (ih hD.1 t ht)
    exact h.congr (eventuallyEq_of_mem (hJ.mem_nhds ht) fun s hs => (hD.2 s hs).symm)
  | log G _ => exact hD.2.1
  | root d G _ => exact hD.2.1

open scoped Classical in
/-- The germs at `y` of the values of `ρ`, where they are meromorphic. -/
noncomputable def germs (y : ℝ) (ρ : Elem ℂ → ℝ → ℂ) (H : Elem ℂ) : Mero y :=
  if h : MeromorphicAt (ρ H) y then Mero.of (ρ H) h else 0

variable {y : ℝ}

theorem val_germs {H : Elem ℂ} (h : MeromorphicAt (ρ H) y) :
    Mero.val y (germs y ρ H) = (ρ H : Germ (𝓝[≠] y) ℂ) := by
  simp only [germs, h, ↓reduceDIte, Mero.val_of]

/-- The value of a term that `ρ` denotes, under the germs of `ρ`, is the germ of its value. -/
theorem Denotes.val_eval (hJ : IsOpen J) (hy : y ∈ J) (G : Elem ℂ) (hD : G.Denotes J ρ) :
    Mero.val y (G.eval (Mero.const y) (Mero.x y) (germs y ρ)) =
      (G.fval ρ : Germ (𝓝[≠] y) ℂ) := by
  have hA := Denotes.analyticOnNhd hJ G hD y hy
  induction G with
  | x => rfl
  | const c => rfl
  | add G H ihG ihH =>
    rw [eval, map_add, ihG hD.1 (Denotes.analyticOnNhd hJ G hD.1 y hy),
      ihH hD.2 (Denotes.analyticOnNhd hJ H hD.2 y hy)]
    rfl
  | mul G H ihG ihH =>
    rw [eval, map_mul, ihG hD.1 (Denotes.analyticOnNhd hJ G hD.1 y hy),
      ihH hD.2 (Denotes.analyticOnNhd hJ H hD.2 y hy)]
    rfl
  | neg G ih =>
    rw [eval, map_neg, ih hD (Denotes.analyticOnNhd hJ G hD y hy)]
    rfl
  | inv G ih =>
    rw [eval, Mero.val_inv, ih hD.1 (Denotes.analyticOnNhd hJ G hD.1 y hy)]
    rfl
  | exp G _ => exact val_germs hA.meromorphicAt
  | log G _ => exact val_germs hA.meromorphicAt
  | root d G _ => exact val_germs hA.meromorphicAt

/-- **Denotation and validity.** If `ρ` denotes `G` on an open `J` and `y ∈ J`, the germs of
`ρ` at `y` are a valid valuation of `G` in `𝓜 y`, with the constants and the germ of `x`. -/
theorem Denotes.valid (hJ : IsOpen J) (hy : y ∈ J) (G : Elem ℂ) (hD : G.Denotes J ρ) :
    G.Valid (Mero.const y) (Mero.x y) (germs y ρ) := by
  have hJy : ∀ᶠ z in 𝓝[≠] y, z ∈ J := nhdsWithin_le_nhds (hJ.mem_nhds hy)
  induction G with
  | x => trivial
  | const c => trivial
  | add G H ihG ihH => exact ⟨ihG hD.1, ihH hD.2⟩
  | mul G H ihG ihH => exact ⟨ihG hD.1, ihH hD.2⟩
  | neg G ih => exact ih hD
  | inv G ih =>
    exact ⟨ih hD.1, Mero.ne_zero_of_val (Denotes.val_eval hJ hy G hD.1)
      (hJy.mono fun z hz => hD.2 z hz)⟩
  | exp G ih =>
    have hv := val_germs (ρ := ρ) (H := exp G)
      (Denotes.analyticOnNhd hJ (exp G) hD y hy).meromorphicAt
    have hg := Denotes.val_eval hJ hy G hD.1
    have hA := Denotes.analyticOnNhd hJ G hD.1
    refine ⟨ih hD.1, Mero.ne_zero_of_val hv (hJy.mono fun z hz => ?_), Mero.val_injective ?_⟩
    · rw [hD.2 z hz]
      exact Complex.exp_ne_zero _
    rw [map_mul, Mero.val_deriv, Mero.val_deriv, hv, hg, Mero.derivGerm_coe,
      Mero.derivGerm_coe, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hJy] with z hz
    have he : ρ (exp G) =ᶠ[𝓝 z] fun s => Complex.exp (G.fval ρ s) :=
      eventuallyEq_of_mem (hJ.mem_nhds hz) fun s hs => hD.2 s hs
    rw [Pi.mul_apply, he.deriv_eq, ((hA z hz).differentiableAt.hasDerivAt.cexp).deriv,
      hD.2 z hz, mul_comm]
  | log G ih =>
    have hv := val_germs (ρ := ρ) (H := log G) (hD.2.1 y hy).meromorphicAt
    have hg := Denotes.val_eval hJ hy G hD.1
    have hne : ∀ z ∈ J, G.fval ρ z ≠ 0 := fun z hz => by
      rw [← hD.2.2 z hz]
      exact Complex.exp_ne_zero _
    refine ⟨ih hD.1, Mero.ne_zero_of_val hg (hJy.mono hne), Mero.val_injective ?_⟩
    rw [div_eq_mul_inv, map_mul, Mero.val_inv, Mero.val_deriv, Mero.val_deriv, hv, hg,
      Mero.derivGerm_coe, Mero.derivGerm_coe, ← Germ.coe_inv, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hJy] with z hz
    have hl : G.fval ρ =ᶠ[𝓝 z] fun s => Complex.exp (ρ (log G) s) :=
      eventuallyEq_of_mem (hJ.mem_nhds hz) fun s hs => (hD.2.2 s hs).symm
    rw [Pi.mul_apply, Pi.inv_apply, hl.deriv_eq,
      ((hD.2.1 z hz).differentiableAt.hasDerivAt.cexp).deriv, ← hD.2.2 z hz, mul_comm,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  | root d G ih =>
    have hv := val_germs (ρ := ρ) (H := root d G) (hD.2.1 y hy).meromorphicAt
    have hg i := Denotes.val_eval hJ hy (G i) (hD.1 i)
    have hc (f : ℝ → ℂ) : (f : Germ (𝓝[≠] y) ℂ) = Germ.coeRingHom _ f := rfl
    refine ⟨fun i => ih i (hD.1 i), Mero.val_injective ?_, Mero.ne_zero_of_val ?_
      (f := ∑ i : Fin (d + 1), ((i : ℕ) : ℝ → ℂ) * (G i).fval ρ * ρ (root d G) ^ ((i : ℕ) - 1))
      (hJy.mono fun z hz => ?_)⟩
    · rw [map_sum, map_zero]
      simp only [map_mul, map_pow, hg, hv]
      rw [← Germ.coe_zero]
      simp only [hc, ← map_pow, ← map_mul, ← map_sum]
      rw [← hc, ← hc, Germ.coe_eq]
      filter_upwards [hJy] with z hz
      simpa using (hD.2.2 z hz).1
    · rw [map_sum, hc, map_sum]
      simp only [map_mul, map_pow, map_natCast, hg, hv]
      rfl
    · simpa using (hD.2.2 z hz).2

/-- Under the germs of `ρ`, the symbolic derivative of a term that `ρ` denotes is valid, with the
germ of the derivative of its value. -/
theorem Denotes.valid_deriv (hJ : IsOpen J) (hy : y ∈ J) (G : Elem ℂ) (hD : G.Denotes J ρ) :
    G.deriv.Valid (Mero.const y) (Mero.x y) (germs y ρ) ∧
      Mero.val y (G.deriv.eval (Mero.const y) (Mero.x y) (germs y ρ)) =
        (_root_.deriv (G.fval ρ) : Germ (𝓝[≠] y) ℂ) := by
  obtain ⟨h1, h2⟩ := Elem.valid_deriv Mero.const_deriv Mero.x_deriv G (Denotes.valid hJ hy G hD)
  rw [h2, Mero.val_deriv, Denotes.val_eval hJ hy G hD, Mero.derivGerm_coe]
  exact ⟨h1, rfl⟩

end Elem

end SympyProofs.Calculus.RischExpLogDecide
