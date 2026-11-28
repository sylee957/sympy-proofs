module

public import SympyProofs.Calculus.RischExpLog.ConstantFields.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof

/-! The rows of the constant fields are lawful.

* **`ℚ(γ₁, …, γₘ)`.** With `ℚ` as the constants of the model of `K ℤ m`, `constRows_spec` says
  that the rows hold at a rational vector exactly when its combination of the values in the
  model vanishes, and the model is injective. The specification is stated at the height
  `0 + m`, which `K.recast` identifies with `m`.
* **Number fields.** The remainders modulo `p` have degree below `d`, so an integer combination
  of the constants vanishes exactly when its coefficients of `1, t, …, t^{d−1}` do. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  {nc : ℕ}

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

end SympyProofs.Calculus.RischExpLog
