module

public import SympyProofs.Calculus.RischExpLog.ConstantFields.Program
public import SympyProofs.Calculus.RischExpLog.Solve.Proof

/-! The rows of the constant fields are lawful.

* **`ℚ(γ₁, …, γₘ)`.** With `ℚ` as the constants of the model of `K ℤ m`, `constRows_spec` says
  that the rows hold at a rational vector exactly when its combination of the values in the
  model vanishes, and the model is injective.
* **Number fields.** The remainders modulo `p` have degree below `d`, so an integer combination
  of the constants vanishes exactly when its coefficients of `1, t, …, t^{d−1}` do. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The rows for `ℚ(γ₁, …, γₘ)` are lawful. -/
instance {m : ℕ} : LawfulRationalRelations (K (K ℤ m) 0) :=
  K.lawful_of_toBase (fun as => (constRows m as).map (·.map K.toRat)) (fun _ => rfl)
    (fun as r hr => by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
      simpa using constRows_length m as row hrow)
    (fun as z hz => by
      let _ : Algebra (K ℤ 0) ℚ := K.toRatHom.toAlgebra
      have h := constRows_spec ℚ m as (z.map fun a : ℤ => (a : ℚ)) (by simpa using hz)
      have e : (K.toRat : K ℤ 0 → ℚ) = algebraMap (K ℤ 0) ℚ := funext K.toRat_eq_hom
      have hl : ∀ row : List (K ℤ 0), rowValue (row.map K.toRat) (z.map fun a : ℤ => (a : ℚ)) =
          listDot (row.map (algebraMap (K ℤ 0) ℚ)) (z.map fun a : ℤ => (a : ℚ)) := fun row => by
        rw [e]
        rfl
      rw [List.forall_mem_map]
      simp only [hl]
      rw [← h, ← map_eq_zero_iff (K.val ℚ) (K.val_injective ℚ), map_list_sum, List.map_zipWith]
      simp only [listDot, List.map_map, Function.comp_def, map_intCast, map_mul,
        List.zipWith_map_left, List.zipWith_map_right])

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
