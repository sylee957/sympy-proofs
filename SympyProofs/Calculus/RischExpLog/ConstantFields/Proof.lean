module

public import SympyProofs.Calculus.RischExpLog.ConstantFields.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.Level.Proof

/-! The rows of `ℚ(γ₁, …, γₘ)` are lawful, so the theorems of towers hold over them. With `ℚ`
as the constants of the model of `K m`, `constRows_spec` says that the rows hold at a rational
vector exactly when its combination of the values in the model vanishes, and the model is
injective. The specification is stated at the height `0 + m`, which `K.recast` identifies with
`m`. A tower that passes its check `t.admissible` integrates soundly and completely over every
algebraically closed field that contains its constants, by `Tower.integrate_sound` and
`Tower.integrate_complete` with `Tower.admissible_iff`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {nc : ℕ}

/-- The constant system at a height equal to `a` is the one at `a`. -/
theorem constRows_recast {a b : ℕ} (h : a = b) (as : List (K a)) :
    constRows (nc := nc) b (as.map K.recast) = constRows (nc := nc) a as := by
  subst h
  simp

/-- An integer combination vanishes at a height equal to `a` exactly when it vanishes at `a`. -/
theorem zipWith_recast_eq_zero {a b : ℕ} (h : a = b) (z : List ℤ) (as : List (K a)) :
    (List.zipWith (fun (x : ℤ) c => (x : K b) * c) z (as.map K.recast)).sum = 0 ↔
      (List.zipWith (fun (x : ℤ) c => (x : K a) * c) z as).sum = 0 := by
  subst h
  simp

/-- The rows for `ℚ(γ₁, …, γₘ)` are lawful. -/
instance {m : ℕ} : LawfulRationalRelations (K m) where
  length_rows cs r hr := by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    rw [← constRows_recast (Nat.zero_add m).symm cs] at hrow
    simpa using constRows_length m (cs.map K.recast) row hrow
  rows_iff cs z hz := by
    let _ : Algebra (K 0) ℚ := K.toRatHom.toAlgebra
    have h := constRows_spec ℚ m (cs.map (K.recast (b := 0 + m))) (z.map fun a : ℤ => (a : ℚ))
      (by simpa using hz)
    have e : (K.toRat : K 0 → ℚ) = algebraMap (K 0) ℚ := funext K.toRat_eq_hom
    have hl : ∀ row : List (K 0), rowValue (row.map K.toRat) (z.map fun a : ℤ => (a : ℚ)) =
        listDot (row.map (algebraMap (K 0) ℚ)) (z.map fun a : ℤ => (a : ℚ)) := fun row => by
      rw [e]
      rfl
    change (∀ r ∈ (constRows (nc := 0) m cs).map (·.map K.toRat), _) ↔ _
    rw [← constRows_recast (Nat.zero_add m).symm cs, List.forall_mem_map]
    simp only [hl]
    rw [← h, ← zipWith_recast_eq_zero (Nat.zero_add m).symm z cs,
      ← map_eq_zero_iff (K.val ℚ) (K.val_injective ℚ), map_list_sum, List.map_zipWith]
    simp only [listDot, List.map_map, Function.comp_def, map_intCast, map_mul,
      List.zipWith_map_left, List.zipWith_map_right]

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
