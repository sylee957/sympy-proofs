module

public import SympyProofs.Calculus.RischExpLog.Monomial.Program
public import SympyProofs.Calculus.RischExpLog.Model.Proof

/-! The derivation of `F[θ]` is the derivation of the tower on polynomials in the newest
generator: `der (tower v m) (evalGen p) = evalGen (polyD v m p)`. `evalGen` is a ring
homomorphism, and the proof goes through the model over the constants `K R nc`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

namespace K

theorem evalGen_add (p q : DensePoly (K R (nc + n))) : evalGen (p + q) = evalGen p + evalGen q :=
  stepHom_injective (by
    rw [map_add, stepHom_evalGen, stepHom_evalGen, stepHom_evalGen, Bridge.toPolynomial_add,
      map_add])

theorem evalGen_sub (p q : DensePoly (K R (nc + n))) : evalGen (p - q) = evalGen p - evalGen q :=
  stepHom_injective (by
    rw [map_sub, stepHom_evalGen, stepHom_evalGen, stepHom_evalGen, Bridge.toPolynomial_sub,
      map_sub])

theorem evalGen_mul (p q : DensePoly (K R (nc + n))) : evalGen (p * q) = evalGen p * evalGen q :=
  stepHom_injective (by
    rw [map_mul, stepHom_evalGen, stepHom_evalGen, stepHom_evalGen, Bridge.toPolynomial_mul,
      map_mul])

theorem evalGen_zero : evalGen (0 : DensePoly (K R (nc + n))) = 0 :=
  stepHom_injective (by rw [map_zero, stepHom_evalGen, Bridge.toPolynomial_zero, map_zero])

theorem evalGen_one : evalGen (1 : DensePoly (K R (nc + n))) = 1 :=
  stepHom_injective (by rw [map_one, stepHom_evalGen, Bridge.toPolynomial_one, map_one])

theorem evalGen_C (a : K R (nc + n)) : evalGen (DensePoly.C a) = lift a :=
  stepHom_injective (by rw [stepHom_evalGen, Bridge.toPolynomial_C, stepHom_lift]; rfl)

/-- The value of a polynomial in the newest generator, in the model. -/
theorem val_evalGen (k : Type) [Field k] [Algebra (K R nc) k] (p : DensePoly (K R (nc + n))) :
    val k (n := n + 1) (evalGen p) =
      algebraMap (Model k n)[X] (Model k (n + 1)) ((Bridge.toPolynomial p).map (val k)) := by
  rw [← stepVal_stepHom, stepHom_evalGen, stepVal_algebraMap, algebraMap_step]

end K

section PolyVal

variable (k : Type) [Field k] [Algebra (K R nc) k]

/-- A polynomial in the newest generator over `K R (nc + n)`, in the model. -/
noncomputable def polyVal (p : DensePoly (K R (nc + n))) : (Model k n)[X] :=
  (Bridge.toPolynomial p).map (K.val k)

theorem coeff_polyVal (p : DensePoly (K R (nc + n))) (i : ℕ) :
    (polyVal k p).coeff i = K.val k (p.coeff i) := by
  rw [polyVal, coeff_map, Bridge.coeff_toPolynomial]

theorem polyVal_zero : polyVal k (0 : DensePoly (K R (nc + n))) = 0 := by
  rw [polyVal, Bridge.toPolynomial_zero, Polynomial.map_zero]

theorem polyVal_one : polyVal k (1 : DensePoly (K R (nc + n))) = 1 := by
  rw [polyVal, Bridge.toPolynomial_one, Polynomial.map_one]

theorem polyVal_add (p q : DensePoly (K R (nc + n))) : polyVal k (p + q) = polyVal k p
    + polyVal k q := by
  rw [polyVal, Bridge.toPolynomial_add, Polynomial.map_add, polyVal, polyVal]

theorem polyVal_sub (p q : DensePoly (K R (nc + n))) : polyVal k (p - q) = polyVal k p
    - polyVal k q := by
  rw [polyVal, Bridge.toPolynomial_sub, Polynomial.map_sub, polyVal, polyVal]

theorem polyVal_mul (p q : DensePoly (K R (nc + n))) : polyVal k (p * q) = polyVal k p
    * polyVal k q := by
  rw [polyVal, Bridge.toPolynomial_mul, Polynomial.map_mul, polyVal, polyVal]

theorem polyVal_monomial (i : ℕ) (c : K R (nc + n)) :
    polyVal k (DensePoly.monomial i c) = monomial i (K.val k c) := by
  rw [polyVal, Bridge.toPolynomial_monomial, Polynomial.map_monomial]

theorem polyVal_C (c : K R (nc + n)) : polyVal k (DensePoly.C c) = C (K.val k c) := by
  rw [polyVal, Bridge.toPolynomial_C, Polynomial.map_C]

theorem K.val_evalGen_polyVal (p : DensePoly (K R (nc + n))) :
    K.val k (n := n + 1) (K.evalGen p) = algebraMap (Model k n)[X] (Model k (n + 1))
        (polyVal k p) :=
  K.val_evalGen k p

end PolyVal

/-- The derivation of `F[θ]` is the derivation of the tower: on a polynomial in the newest
generator, `der (tower v m)` is `polyD v m`. -/
theorem K.der_evalGen (v : Fin n → K R (nc + n)) (m : Monomial (K R (nc + n)))
    (p : DensePoly (K R (nc + n))) :
    K.der (m.tower v) (K.evalGen p) = K.evalGen (polyD v m p) := by
  apply K.val_injective (K R nc) (n := n + 1)
  rw [K.val_der, Monomial.tower, modelDer_val_step, K.val_evalGen, K.val_evalGen,
    K.val_evalGen, stepDer_algebraMap, ← map_mul, ← map_add]
  congr 1
  rw [polyD, Bridge.toPolynomial_add, Bridge.toPolynomial_mul, Bridge.toPolynomial_derivative,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map]
  congr 1
  ext i
  rw [coeff_coeffDer, Polynomial.coeff_map, Polynomial.coeff_map,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero v), K.val_der]

end SympyProofs.Calculus.RischExpLog
