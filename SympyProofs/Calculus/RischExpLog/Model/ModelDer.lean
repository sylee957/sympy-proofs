module

public import SympyProofs.Calculus.RischExpLog.Model.ExtendFrac
public import SympyProofs.Calculus.RischExpLog.Field.Proof
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The derivation of the model: `modelDer w` is the derivation of `Model k n` that vanishes on `k`
and sends generator `i` to `w i` (`ModelDerSpec`, `modelDer_spec`), and it is the only one
(`modelDer_unique`). It is `mkDerivation` on the polynomials, extended to their field of fractions
by `extendFrac`; that body is `@[no_expose]`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section ModelDer

variable {k : Type} [Field k] {n : ℕ}

/-- **The derivation of the model with the derivatives `w`**: it vanishes on `k` and sends
generator `i` to `w i`. -/
structure ModelDerSpec (w : Fin n → Model k n) (D : Derivation ℤ (Model k n) (Model k n)) :
    Prop where
  /-- The constants `k` have derivative `0`. -/
  map_const (c : k) : D (algebraMap k (Model k n) c) = 0
  /-- Generator `i` has derivative `w i`. -/
  map_X (i : Fin n) :
    D (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i)) = w i

theorem algebraMap_C_eq (c : k) :
    algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.C c) =
      algebraMap k (Model k n) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Model k n),
    MvPolynomial.algebraMap_eq]

/-- **The derivation of the model** that vanishes on `k` and sends generator `i` to `w i`:
`mkDerivation` on the polynomials, extended to the fractions by the quotient rule. Its body is
visible only in this file; other files use `modelDer_spec`, `modelDer_unique` and the lemmas
below. -/
@[no_expose]
noncomputable def modelDer (w : Fin n → Model k n) : Derivation ℤ (Model k n) (Model k n) :=
  extendFrac (MvPolynomial.mkDerivation k w)

/-- On a polynomial `p`, `modelDer w` is `mkDerivation`. -/
theorem modelDer_algebraMap (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    modelDer w (algebraMap _ (Model k n) p) = MvPolynomial.mkDerivation k w p := by
  unfold modelDer
  exact extendFrac_algebraMap _ p

/-- **What `modelDer` is.** -/
theorem modelDer_spec (w : Fin n → Model k n) : ModelDerSpec w (modelDer w) where
  map_const c := by rw [← algebraMap_C_eq, modelDer_algebraMap, MvPolynomial.derivation_C]
  map_X i := by rw [modelDer_algebraMap, MvPolynomial.mkDerivation_X]

/-- **`modelDer` is unique.** A derivation that meets the specification is `mkDerivation` on the
polynomials, by induction, and so on the fractions by `extendFrac_unique`. -/
theorem modelDer_unique {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)}
    (h : ModelDerSpec w D) : D = modelDer w := by
  unfold modelDer
  refine extendFrac_unique _ D fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a => rw [algebraMap_C_eq, h.map_const, MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h.map_X,
      MvPolynomial.mkDerivation_X, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]

/-- `modelDer` is characterized by the specification. -/
theorem modelDerSpec_iff {w : Fin n → Model k n} {D : Derivation ℤ (Model k n) (Model k n)} :
    ModelDerSpec w D ↔ D = modelDer w :=
  ⟨modelDer_unique, fun h => h ▸ modelDer_spec w⟩

theorem modelDer_X (w : Fin n → Model k n) (i : Fin n) :
    modelDer w (algebraMap (MvPolynomial (Fin n) k) (Model k n) (MvPolynomial.X i)) = w i :=
  (modelDer_spec w).map_X i

/-- The constants `k` have derivative `0`. -/
theorem modelDer_const (w : Fin n → Model k n) (c : k) :
    modelDer w (algebraMap k (Model k n) c) = 0 :=
  (modelDer_spec w).map_const c

/-- On a polynomial, the derivation of the model is `Σᵢ ∂p/∂xᵢ · w i`. -/
theorem mkDerivation_eq_sum (w : Fin n → Model k n) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.mkDerivation k w p =
      ∑ i, algebraMap _ (Model k n) (MvPolynomial.pderiv i p) * w i := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X, hp, Algebra.smul_def, Algebra.smul_def]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    have hs : ∑ x, algebraMap (MvPolynomial (Fin n) k) (Model k n) p *
        algebraMap (MvPolynomial (Fin n) k) (Model k n)
          ((Pi.single x 1 : Fin n → MvPolynomial (Fin n) k) j) * w x =
        algebraMap (MvPolynomial (Fin n) k) (Model k n) p * w j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => by
        rw [Pi.single_eq_of_ne (Ne.symm hb), map_zero, mul_zero, zero_mul]]
      rw [Pi.single_eq_same, map_one, mul_one]
    rw [hs]
    simp only [mul_assoc]

/-- At height `0` the derivation of the model is `0`: there are no generators. -/
theorem modelDer_height_zero (w : Fin 0 → Model k 0) (x : Model k 0) : modelDer w x = 0 := by
  obtain ⟨p, q, _, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) k) x
  rw [der_div, modelDer_algebraMap, modelDer_algebraMap, mkDerivation_eq_sum,
    mkDerivation_eq_sum]
  simp

end ModelDer

end SympyProofs.Calculus.RischExpLog
