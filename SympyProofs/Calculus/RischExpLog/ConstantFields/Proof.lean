module

public import SympyProofs.Calculus.RischExpLog.ConstantFields.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof
public import SympyProofs.Calculus.RischExpLog.Level.Proof

/-! The rows of the constant fields are lawful, so the theorems of towers hold over each of them.

* **`ℚ(γ₁, …, γₘ)`.** With `ℚ` as the constants of the model of `K ℤ m`, `constRows_spec` says
  that the rows hold at a rational vector exactly when its combination of the values in the
  model vanishes, and the model is injective. The specification is stated at the height
  `0 + m`, which `K.recast` identifies with `m`.
* **Number fields.** The remainders modulo `p` have degree below `d`, so an integer combination
  of the constants vanishes exactly when its coefficients of `1, t, …, t^{d−1}` do.
* **Towers.** Over `ℚ(i)` and over `ℚ(γ₁, …, γₘ)`, a tower that passes its check
  `t.admissible` integrates soundly and completely over every algebraically closed field that
  contains its constants, by `Tower.integrate_sound` and `Tower.integrate_complete` with
  `Tower.admissible_iff`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ}

/-- The constant system at a height equal to `a` is the one at `a`. -/
theorem constRows_recast {a b : ℕ} (h : a = b) (as : List (K R a)) :
    constRows (nc := nc) b (as.map K.recast) = constRows (nc := nc) a as := by
  subst h
  simp

/-- An integer combination vanishes at a height equal to `a` exactly when it vanishes at `a`. -/
theorem zipWith_recast_eq_zero {a b : ℕ} (h : a = b) (z : List ℤ) (as : List (K R a)) :
    (List.zipWith (fun (x : ℤ) c => (x : K R b) * c) z (as.map K.recast)).sum = 0 ↔
      (List.zipWith (fun (x : ℤ) c => (x : K R a) * c) z as).sum = 0 := by
  subst h
  simp

/-- The rows for `ℚ(γ₁, …, γₘ)` are lawful. -/
instance {m : ℕ} : LawfulRationalRelations (K ℤ m) where
  length_rows cs r hr := by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    rw [← constRows_recast (Nat.zero_add m).symm cs] at hrow
    simpa using constRows_length m (cs.map K.recast) row hrow
  rows_iff cs z hz := by
    let _ : Algebra (K ℤ 0) ℚ := K.toRatHom.toAlgebra
    have h := constRows_spec ℚ m (cs.map (K.recast (b := 0 + m))) (z.map fun a : ℤ => (a : ℚ))
      (by simpa using hz)
    have e : (K.toRat : K ℤ 0 → ℚ) = algebraMap (K ℤ 0) ℚ := funext K.toRat_eq_hom
    have hl : ∀ row : List (K ℤ 0), rowValue (row.map K.toRat) (z.map fun a : ℤ => (a : ℚ)) =
        listDot (row.map (algebraMap (K ℤ 0) ℚ)) (z.map fun a : ℤ => (a : ℚ)) := fun row => by
      rw [e]
      rfl
    change (∀ r ∈ (constRows (nc := 0) m cs).map (·.map K.toRat), _) ↔ _
    rw [← constRows_recast (Nat.zero_add m).symm cs, List.forall_mem_map]
    simp only [hl]
    rw [← h, ← zipWith_recast_eq_zero (Nat.zero_add m).symm z cs,
      ← map_eq_zero_iff (K.val ℚ) (K.val_injective ℚ), map_list_sum, List.map_zipWith]
    simp only [listDot, List.map_map, Function.comp_def, map_intCast, map_mul,
      List.zipWith_map_left, List.zipWith_map_right]

/-- The rows for a number field are lawful. -/
instance {p : Hex.DensePoly ℚ} [Fact (Irreducible (NumField.poly p))] :
    LawfulRationalRelations (K (NumField p) 0) :=
  K.lawful_of_toBase (fun as => let bs := as.map NumField.canon
      (List.range (p.size - 1)).map fun i => bs.map (·.coeff i)) (fun _ => rfl)
    (fun as r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      simp)
    (fun as z hz => by
      rw [NumField.sum_eq_zero_iff]
      simp only [List.forall_mem_map, List.mem_range]
      refine forall₂_congr fun i _ => ?_
      rw [rowValue, List.map_map, List.zipWith_map, List.zipWith_comm]
      simp only [Function.comp_def, mul_comm])

section Towers

variable {n : ℕ} (k : Type) [Field k] [IsAlgClosed k]

/-- **Soundness over `ℚ(i)`.** In a tower over `ℚ(i)` that passes its check, an elementary answer
`v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is an antiderivative over every algebraically closed `k` that
contains `ℚ(i)`: with `α` over the roots of each `Rⱼ`, all in `k`, its derivative is the
integrand, and no `Sⱼ(α)` vanishes. -/
theorem Tower.integrate_sound_gaussian [Algebra (K (NumField NumField.gaussian) 0) k]
    (t : Tower (NumField NumField.gaussian) 0 n) (ht : t.admissible = true)
    {f : K (NumField NumField.gaussian) (0 + n)}
    {e : Elementary (NumField NumField.gaussian) (0 + n)} (h : t.integrate f = .elementary e) :
    K.val k f = modelDer (fun i => K.val k (t.der i)) (K.val k e.rational) +
        (e.logs.map fun l => logSumAt k t.der l.1 l.2).sum ∧
      ∀ l ∈ e.logs, ∀ β ∈ (zVal k l.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k l.2).eval β ≠ 0 :=
  Tower.integrate_sound k t ((Tower.admissible_iff k t).mp ht) h

/-- **Completeness over `ℚ(i)`.** In a tower over `ℚ(i)` that passes its check, `nonelementary`
means that the integrand has no Liouville form over any algebraically closed `k` that contains
`ℚ(i)`. -/
theorem Tower.integrate_complete_gaussian [Algebra (K (NumField NumField.gaussian) 0) k]
    (t : Tower (NumField NumField.gaussian) 0 n) (ht : t.admissible = true)
    {f : K (NumField NumField.gaussian) (0 + n)} (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (t.der i)) (K.val k f) :=
  Tower.integrate_complete k t ((Tower.admissible_iff k t).mp ht) h

/-- **Soundness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over `ℚ`
for `m = 0`. In a tower over them that passes its check, an elementary answer
`v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is an antiderivative over every algebraically closed `k` that
contains them: with `α` over the roots of each `Rⱼ`, all in `k`, its derivative is the integrand,
and no `Sⱼ(α)` vanishes. -/
theorem Tower.integrate_sound_transcendental {m : ℕ} [Algebra (K ℤ m) k] (t : Tower ℤ m n)
    (ht : t.admissible = true) {f : K ℤ (m + n)} {e : Elementary ℤ (m + n)}
    (h : t.integrate f = .elementary e) :
    K.val k f = modelDer (fun i => K.val k (t.der i)) (K.val k e.rational) +
        (e.logs.map fun l => logSumAt k t.der l.1 l.2).sum ∧
      ∀ l ∈ e.logs, ∀ β ∈ (zVal k l.1).roots,
        β ∈ Set.range (algebraMap k (Model k n)) ∧ (zVal k l.2).eval β ≠ 0 :=
  Tower.integrate_sound k t ((Tower.admissible_iff k t).mp ht) h

/-- **Completeness over `ℚ(γ₁, …, γₘ)`**, the rational functions in `m` indeterminates, and over
`ℚ` for `m = 0`. In a tower over them that passes its check, `nonelementary` means that the
integrand has no Liouville form over any algebraically closed `k` that contains them. -/
theorem Tower.integrate_complete_transcendental {m : ℕ} [Algebra (K ℤ m) k] (t : Tower ℤ m n)
    (ht : t.admissible = true) {f : K ℤ (m + n)} (h : t.integrate f = .nonelementary) :
    ¬ HasLiouvilleForm (modelDer fun i => K.val k (t.der i)) (K.val k f) :=
  Tower.integrate_complete k t ((Tower.admissible_iff k t).mp ht) h

end Towers

end SympyProofs.Calculus.RischExpLog
