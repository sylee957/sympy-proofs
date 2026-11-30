module

public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.Level.Proof

/-! The theorems of towers over the constants `ℚ(γ₁, …, γₘ)`, with the check of a tower in place
of its admissibility: a tower that passes its check `t.admissible` integrates soundly and
completely over every algebraically closed field that contains its constants, by
`Tower.integrate_sound` and `Tower.integrate_complete` with `Tower.admissible_iff`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

section Towers

variable {n : ℕ} (k : Type) [Field k] [IsAlgClosed k]

/-- **Soundness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over `ℚ`
for `m = 0`. In a tower over them that passes its check, an elementary answer
`v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is an antiderivative over every algebraically closed `k` that
contains them: with `α` over the roots of each `Rⱼ`, all in `k`, its derivative is the integrand,
and no `Sⱼ(α)` vanishes. -/
theorem Tower.integrate_sound_transcendental {m : ℕ} [Algebra (K m) k] (t : Tower m n)
    (ht : t.admissible = true) {f : K (m + n)} {e : Elementary (m + n)}
    (h : t.integrate f = .elementary e) :
    K.val k f = modelDer (fun i => K.val k (t.der i)) (K.val k e.rational) +
        (e.logs.map fun l => logSumAt k t.der l.1 l.2).sum ∧
      ∀ l ∈ e.logs, ∀ β ∈ (zVal k l.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k l.2).eval β ≠ 0 :=
  Tower.integrate_sound k t ((Tower.admissible_iff k t).mp ht) h

/-- **Completeness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over
`ℚ` for `m = 0`. In a tower over them that passes its check, `nonelementary` means that the
integrand has no Liouville form over any algebraically closed `k` that contains them. -/
theorem Tower.integrate_complete_transcendental {m : ℕ} [Algebra (K m) k] (t : Tower m n)
    (ht : t.admissible = true) {f : K (m + n)} (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (t.der i)) (K.val k f) :=
  Tower.integrate_complete k t ((Tower.admissible_iff k t).mp ht) h

end Towers

end SympyProofs.Calculus.RischExpLog
