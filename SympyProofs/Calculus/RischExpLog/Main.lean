module

public import SympyProofs.Calculus.RischExpLog.Level.Proof
public import SympyProofs.Calculus.RischExpLog.Liouville.Proof

/-! The theorems of the integrator.

For a tower `t` of logarithms and exponentials over the constants `K nc`, `t.integrate f` answers
`.elementary e`, an integral `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)`, or `.nonelementary`. The theorems
read the field of `t` in its model over an algebraically closed field `k` that contains the
constants:

* `Model k n`, the rational functions in the generators over `k`, with the field of the tower
  inside it by `K.val k`; `t.derivation k`, the derivation of the tower: `k` constant, `x′ = 1`,
  `(log a)′ = a′ / a` and `(exp u)′ = u′ exp u`; and `Admissible k t`, which says that it adds
  no constants. These are in `Model/Proof.lean`.
* `HasLiouvilleForm D f`, and `a.Integrates D f` for an `ElementaryForm`, in `Model/Forms.lean`.
* `e.toModel k`, an answer read in the model, in `Elementary/Proof.lean`.

The check `t.admissible` decides admissibility (`Tower.admissible_iff`, in `Level/Proof.lean`), so
over `ℚ(γ₁, …, γₘ)` the theorems hold for every tower that passes it. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

section Tower

open Differential

variable {nc n : ℕ} (k : Type) [Field k] [Algebra (K nc) k] [IsAlgClosed k]

/-- **Soundness.** In an admissible tower over an algebraically closed `k`, an elementary answer
is an integral of `f`: its roots `α` are constants, no `Sⱼ(α)` vanishes, and its derivative is
`f`. It needs nothing of the levels below: the answer has passed the check of its derivative. -/
theorem Tower.integrate_sound (t : Tower nc n) (hk : Admissible k t) {f : K (nc + n)}
    {e : Elementary (nc + n)} (h : t.integrate f = .elementary e) :
    (e.toModel k).Integrates (t.derivation k) (K.val k f) := by
  rw [Tower.derivation_eq_modelDer]
  exact Elementary.toModel_integrates k t.der ((Tower.admissible_iff_modelDer k t).mp hk)
    (Tower.integrate_check t h)

/-- **Completeness.** In an admissible tower over an algebraically closed `k`, `nonelementary`
means that `f` has no Liouville form in the model. -/
theorem Tower.integrate_complete (t : Tower nc n) (hk : Admissible k t) {f : K (nc + n)}
    (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (t.derivation k) (K.val k f) := by
  rw [Tower.derivation_eq_modelDer]
  exact (Tower.level_spec k t hk).integrate_complete h

/-- **No elementary antiderivative.** In an admissible tower over an algebraically closed `k`,
after `nonelementary` the integrand has no antiderivative in any elementary extension of the
model, made a differential field by the derivation of the tower: it would have a Liouville form
in the model, by Liouville's theorem. -/
theorem Tower.no_elementary_antiderivative (t : Tower nc n) (hk : Admissible k t)
    {f : K (nc + n)} (h : t.integrate f = .nonelementary) [Differential (Model k n)]
    (hD : (Differential.deriv : Derivation ℤ (Model k n) (Model k n)) = t.derivation k)
    {E : Type} [Field E] [Differential E] [Algebra (Model k n) E]
    (hE : IsElementary (Model k n) E) (y : E) : y′ ≠ algebraMap (Model k n) E (K.val k f) := by
  intro hy
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (nc := nc) (n := n) k)
  have hLF := hE.hasLiouvilleForm hy
  rw [hD] at hLF
  exact Tower.integrate_complete k t hk h hLF

/-- **`solve_spec`.** In an admissible tower over an algebraically closed `k`, `solve` describes
exactly the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
theorem Tower.solve_spec (t : Tower nc n) (hk : Admissible k t) (f : K (nc + n))
    (gs : List (K (nc + n))) : (t.solve f gs).Exact k t.der f gs :=
  (Tower.level_spec k t hk).solve_exact f gs

end Tower

section Transcendental

variable {n : ℕ} (k : Type) [Field k] [IsAlgClosed k]

/-- **Soundness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over `ℚ`
for `m = 0`. In a tower over them that passes its check, an elementary answer is an integral of
`f` over every algebraically closed `k` that contains them. -/
theorem Tower.integrate_sound_transcendental {m : ℕ} [Algebra (K m) k] (t : Tower m n)
    (ht : t.admissible = true) {f : K (m + n)} {e : Elementary (m + n)}
    (h : t.integrate f = .elementary e) :
    (e.toModel k).Integrates (t.derivation k) (K.val k f) :=
  Tower.integrate_sound k t ((Tower.admissible_iff k t).mp ht) h

/-- **Completeness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over
`ℚ` for `m = 0`. In a tower over them that passes its check, `nonelementary` means that the
integrand has no Liouville form over any algebraically closed `k` that contains them. -/
theorem Tower.integrate_complete_transcendental {m : ℕ} [Algebra (K m) k] (t : Tower m n)
    (ht : t.admissible = true) {f : K (m + n)} (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (t.derivation k) (K.val k f) :=
  Tower.integrate_complete k t ((Tower.admissible_iff k t).mp ht) h

end Transcendental

end SympyProofs.Calculus.RischExpLog
