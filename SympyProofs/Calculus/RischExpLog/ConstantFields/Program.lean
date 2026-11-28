module

public import SympyProofs.Calculus.RischExpLog.Solve.Program
public import SympyProofs.Calculus.RischExpLog.Constants.Proof
public import SympyProofs.Calculus.RischExpLog.NumField.Proof

/-! The constant fields, each with its rational relations on the computational constants
`C = K R nc`.

* **`ℚ(γ₁, …, γₘ)`.** `R = ℤ` and `nc = m`: the `γᵢ` are the variables of `C = K ℤ m`, the last
  `m` variables of every field of a tower. `constRows` writes a rational relation among elements
  of `K ℤ m` as rows over `K ℤ 0`, one per monomial in the `γ`s, read in `ℚ`. `ℚ` is the case
  `m = 0`.
* **Number fields.** `R = NumField p` and `nc = 0`, for an irreducible `p` of degree `d`, and a
  constant stands for an element of `R` (`K.toBase`): one row per coordinate `i < d`, the
  coefficients of `tⁱ` in the remainders of the constants modulo `p`. Algebraic numbers are
  constants of a number field that contains them all, given by a primitive element. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-- The constants `ℚ(γ₁, …, γₘ)`, with the `γᵢ` the variables of `K ℤ m`: one row per monomial
in the `γ`s, over `ℚ`. -/
instance {m : ℕ} : RationalRelations (K ℤ m) where
  rows cs := (constRows (nc := 0) m cs).map (·.map K.toRat)

/-- A number field takes the subresultant chain for its common divisors. -/
instance {p : Hex.DensePoly ℚ} [Fact (Irreducible (NumField.poly p))] :
    UniGcd (NumField p) := ⟨Poly.subresultantGcd⟩

/-- The constants of a number field `ℚ[t]/(p)`, for an irreducible `p` of degree `d`: one row per
coordinate `i < d`, the coefficients of `tⁱ` in the remainders modulo `p`. -/
instance {p : Hex.DensePoly ℚ} [Fact (Irreducible (NumField.poly p))] :
    RationalRelations (K (NumField p) 0) where
  rows cs :=
    let bs := (cs.map K.toBase).map NumField.canon
    (List.range (p.size - 1)).map fun i => bs.map (·.coeff i)

end SympyProofs.Calculus.RischExpLog
