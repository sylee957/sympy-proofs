module

public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import SympyProofs.Calculus.RischExpLog.NumField.Proof

/-! Constant fields beyond `ℚ`, each with its rational relations on `C = K R 0`, for a field `R`
whose elements the constants stand for (`K.toBase`).

* **`ℚ(γ₁, …, γₘ)`.** `R = K ℤ m`, whose variables are the `γᵢ`. A rational relation among the
  constants is one among their elements of `K ℤ m`, and `constRows m` writes it as rows over
  `K ℤ 0`, one per monomial in the `γ`s, read in `ℚ`.
* **Number fields.** `R = NumField p`, for an irreducible `p` of degree `d`: one row per
  coordinate `i < d`, the coefficients of `tⁱ` in the remainders of the constants modulo `p`.
  Algebraic numbers are constants of a number field that contains them all, given by a
  primitive element. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The constants `ℚ(γ₁, …, γₘ)`, with the `γᵢ` the variables of `K ℤ m`: one row per monomial
in the `γ`s, over `ℚ`. -/
instance {m : ℕ} : RationalRelations (K (K ℤ m) 0) where
  rows cs := (constRows m (cs.map K.toBase)).map (·.map K.toRat)

/-- The constants of a number field `ℚ[t]/(p)`, for an irreducible `p` of degree `d`: one row per
coordinate `i < d`, the coefficients of `tⁱ` in the remainders modulo `p`. -/
instance {p : Hex.DensePoly ℚ} [Fact (Irreducible (NumField.poly p))] :
    RationalRelations (K (NumField p) 0) where
  rows cs :=
    let bs := (cs.map K.toBase).map NumField.canon
    (List.range (p.size - 1)).map fun i => bs.map (·.coeff i)

end SympyProofs.Calculus.RischExpLog
