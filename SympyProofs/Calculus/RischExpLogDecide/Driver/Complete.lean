module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Sound

/-! Completeness with terms, and the decision.

* **`decide_complete`.** After `nonelementary`, `[e]`, the integrand in the model of the last
  tower, has no elementary integral as a term, over every algebraically closed `k` that contains
  the constants. In the model the constants of `k` have derivative `0` and `x′ = 1`, so a term
  integral would be an integral in the core's sense
  (`HasElementaryTermIntegral.hasElementaryIntegral`), which the core's completeness in the tower
  excludes (`decide_complete_tower`).
* **`decide_iff`.** When `decide` answers `elementary` or `nonelementary`, it answers
  `elementary` exactly when `[e]` has an elementary integral as a term: soundness
  (`decide_sound_integral`) and completeness together. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Differential

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- **Completeness.** After `nonelementary`, over every algebraically closed `k` that contains
the constants, the integrand `[e]` in the model of the last tower has no elementary integral as a
term: no term has a symbolic derivative with the value `[e]` in a differential field over the
model that adds no constants. -/
theorem decide_complete {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : decide e x₀ = .nonelementary pα c)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    ¬ HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  intro hT
  obtain ⟨hb, -, -⟩ := build_steps (decide_built (.inr h)).2.2
  exact decide_complete_tower h k
    (hT.hasElementaryIntegral c.b.derivation_algebraMap hb.derivation_xVal)

/-- **The decision.** When `decide` answers `elementary` or `nonelementary`, over every
algebraically closed `k` that contains the constants, it answers `elementary` exactly when the
integrand `[e]` in the model of the last tower has an elementary integral as a term. -/
theorem decide_iff {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c)
    (k : Type) [Field k] [Algebra (K c.A.length) k] [IsAlgClosed k] :
    letI : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
    (∃ G, decide e x₀ = .elementary pα c G) ↔
      HasElementaryTermIntegral (algebraMap k (c.model k)) (c.b.xVal k) (K.val k c.f) := by
  let _ : Differential (c.model k) := ⟨c.b.tower.derivation k⟩
  refine ⟨fun ⟨G, hG⟩ => decide_sound_integral hG k, fun hT => ?_⟩
  rcases h with hG | hn
  · exact hG
  · exact absurd hT (decide_complete hn k)

end SympyProofs.Calculus.RischExpLogDecide
