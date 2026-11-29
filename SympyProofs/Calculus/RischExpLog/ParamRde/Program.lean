module

public import SympyProofs.Calculus.RischExpLog.Special.Program

/-! `solve` at a step `F(θ)`: the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in `F(θ)` with constants
`cⱼ`, by Bronstein's parametric Risch algorithm, with `solve` of the level below for the
coefficient equations.

1. Weak normalization and the normal denominator give `z = h q y`, with `a z′ + b z = Σⱼ cⱼ Gⱼ`
   (`normalReduce`).
2. The special denominator and the polynomial right side give `r = θˢ z`, with
   `A r′ + B r = Σⱼ cⱼ Hⱼ` in polynomials, and rows for the proper fractions (`specialReduce`).
3. The degree bound `N` (`degreeBound`) and Rothstein's SPDE (`polyRdeA`) give the polynomial
   solutions `r = Σₗ dₗ rₗ` of degree at most `N`. Rows make the coefficients of `Σₗ dₗ rₗ` above
   `N` vanish.
4. The basis is `rₗ / (θˢ h q)`, and the rows are those of the three steps, over `(c, d)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n ng : ℕ}

/-- `solve` at the step `F(θ)`, with the level below as oracles. -/
def solveStep [RationalRelations (K R nc)] (B : Below R nc n) (v : Fin ng → K R n)
    (m : Monomial (K R n)) (f : K R (n + 1)) (gs : List (K R (n + 1))) : Solution R nc (n + 1) :=
  let nr := normalReduce (nc := nc) v m f gs
  let sr := specialReduce B m nr.a nr.bNum nr.bExp nr.Gs
  let N := degreeBound B m sr.A sr.B sr.Hs
  let ps := polyRdeA B.solve v m sr.A sr.B sr.Hs N
  let den := DensePoly.monomial sr.s 1 * (nr.h * nr.q)
  ⟨ps.basis.map (K.join · den),
    sr.rows ++ ps.rows ++ (topRows ps.basis N).map (List.replicate gs.length 0 ++ ·)⟩

end SympyProofs.Calculus.RischExpLog
