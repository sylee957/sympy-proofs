module

public import SympyProofs.Calculus.RischExpLog.Step.Proof
import all SympyProofs.Calculus.RischExpLog.Step.Program

/-! `evalGen` reads a polynomial in the newest generator `θ` over `F = K n` as an element of
`F(θ) = K (n + 1)`. Its body is `@[no_expose]`: other components see `evalGen` only through this
file, which sees the body with `import all`.

It is evaluation at `θ`: a map that adds and multiplies and takes each coefficient `a` to `lift a`
and `θ` to `gen 0` (`EvalGenSpec`), and the only one (`evalGen_unique`). Through
`toPolynomial` it is Mathlib's `eval₂ liftHom (gen 0)` (`evalGen_eq_eval₂`), so it is
`Σᵢ lift (P.coeff i) θⁱ` (`evalGen_eq_sum`), and its laws follow, stated over `K (nc + n)` as the
steps use them. It is injective (`evalGen_eq_zero`), since under `stepHom` it is the inclusion of
`F[θ]` in `F(θ)`. -/

@[expose] public section

open HexPolyTheory (eval₂_toPolynomial ofPolynomial ofPolynomial_C ofPolynomial_add
  ofPolynomial_monomial ofPolynomial_mul ofPolynomial_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_monomial toPolynomial_mul toPolynomial_neg toPolynomial_one
  toPolynomial_scale toPolynomial_sub toPolynomial_zero)

namespace SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

open Hex Polynomial

namespace K

section Spec

variable {n : ℕ}

/-- `evalGen` is Mathlib's evaluation at the newest generator, with the coefficients lifted. -/
theorem evalGen_eq_eval₂ (P : DensePoly (K n)) :
    evalGen P = (toPolynomial P).eval₂ liftHom (gen 0) :=
  (eval₂_toPolynomial liftHom P (gen 0)).symm

/-- The coefficient expansion: `evalGen P = Σᵢ lift (P.coeff i) θⁱ`. -/
theorem evalGen_eq_sum (P : DensePoly (K n)) :
    evalGen P = ∑ i ∈ Finset.range P.size, lift (P.coeff i) * gen 0 ^ i := by
  simp only [evalGen_eq_eval₂, eval₂_toPolynomial, liftHom_apply]

/-- **Evaluation at the newest generator** `θ`, from polynomials in `θ` over `F = K n` to
`F(θ) = K (n + 1)`: it adds and multiplies, takes each coefficient `a` to `lift a`, and takes `θ`
to the newest generator. -/
structure EvalGenSpec (φ : DensePoly (K n) → K (n + 1)) : Prop where
  /-- It adds. -/
  map_add (p q : DensePoly (K n)) : φ (p + q) = φ p + φ q
  /-- It multiplies. -/
  map_mul (p q : DensePoly (K n)) : φ (p * q) = φ p * φ q
  /-- It takes a coefficient `a` to `lift a`. -/
  map_C (a : K n) : φ (DensePoly.C a) = lift a
  /-- It takes `θ` to the newest generator. -/
  map_X : φ (DensePoly.monomial 1 1) = gen 0

/-- **What `evalGen` is.** `evalGen` meets the specification of evaluation at the newest
generator. -/
theorem evalGen_spec : EvalGenSpec (evalGen (n := n)) where
  map_add p q := by simp only [evalGen_eq_eval₂, toPolynomial_add, eval₂_add]
  map_mul p q := by simp only [evalGen_eq_eval₂, toPolynomial_mul, eval₂_mul]
  map_C a := by rw [evalGen_eq_eval₂, toPolynomial_C, eval₂_C, liftHom_apply]
  map_X := by
    rw [evalGen_eq_eval₂, toPolynomial_monomial, eval₂_monomial, map_one, one_mul, pow_one]

/-- **`evalGen` is unique.** A map that meets the specification is `evalGen`: the two agree on
the coefficients, and so, adding and multiplying by `θ`, on every polynomial. -/
theorem evalGen_unique {φ : DensePoly (K n) → K (n + 1)} (h : EvalGenSpec φ) : φ = evalGen := by
  have hX : ofPolynomial (X : (K n)[X]) = DensePoly.monomial 1 1 := by
    rw [← monomial_one_one_eq_X, ofPolynomial_monomial]
  funext P
  obtain ⟨p, rfl⟩ : ∃ p, ofPolynomial p = P := ⟨_, ofPolynomial_toPolynomial P⟩
  induction p using Polynomial.induction_on with
  | C a => rw [ofPolynomial_C, h.map_C, evalGen_spec.map_C]
  | add p q hp hq => rw [ofPolynomial_add, h.map_add, evalGen_spec.map_add, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, ofPolynomial_mul, h.map_mul, evalGen_spec.map_mul, ih, hX,
      h.map_X, evalGen_spec.map_X]

/-- `evalGen` is characterized by the specification. -/
theorem evalGenSpec_iff {φ : DensePoly (K n) → K (n + 1)} : EvalGenSpec φ ↔ φ = evalGen :=
  ⟨evalGen_unique, fun h => h ▸ evalGen_spec⟩

end Spec

section Laws

variable {nc n : ℕ}

theorem evalGen_add (p q : DensePoly (K (nc + n))) : evalGen (p + q) = evalGen p + evalGen q :=
  evalGen_spec.map_add p q

theorem evalGen_mul (p q : DensePoly (K (nc + n))) : evalGen (p * q) = evalGen p * evalGen q :=
  evalGen_spec.map_mul p q

theorem evalGen_C (a : K (nc + n)) : evalGen (DensePoly.C a) = lift a :=
  evalGen_spec.map_C a

theorem evalGen_zero : evalGen (0 : DensePoly (K (nc + n))) = 0 := by
  rw [evalGen_eq_eval₂, toPolynomial_zero, eval₂_zero]

theorem evalGen_one : evalGen (1 : DensePoly (K (nc + n))) = 1 := by
  rw [evalGen_eq_eval₂, toPolynomial_one, eval₂_one]

theorem evalGen_neg (p : DensePoly (K (nc + n))) : evalGen (-p) = -evalGen p := by
  simp only [evalGen_eq_eval₂, toPolynomial_neg, eval₂_neg]

theorem evalGen_sub (p q : DensePoly (K (nc + n))) : evalGen (p - q) = evalGen p - evalGen q := by
  simp only [evalGen_eq_eval₂, toPolynomial_sub, eval₂_sub]

theorem evalGen_scale (c : K (nc + n)) (p : DensePoly (K (nc + n))) :
    evalGen (DensePoly.scale c p) = lift c * evalGen p := by
  simp only [evalGen_eq_eval₂, toPolynomial_scale, eval₂_mul, eval₂_C, liftHom_apply]

theorem evalGen_monomial (k : ℕ) (c : K (nc + n)) :
    evalGen (DensePoly.monomial k c) = lift c * (gen 0 : K (nc + (n + 1))) ^ k := by
  rw [evalGen_eq_eval₂, toPolynomial_monomial, eval₂_monomial, liftHom_apply]

variable [AlphaFits pα nc]

/-- `evalGen` is injective: under `stepHom` it is the inclusion of `F[θ]` in `F(θ)`. -/
theorem evalGen_eq_zero {p : DensePoly (K (nc + n))} : evalGen p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 := congrArg stepHom h
    rw [stepHom_evalGen, map_zero] at h1
    have h2 : toPolynomial p = 0 :=
      (IsFractionRing.injective (K (nc + n))[X] (RatFunc (K (nc + n))))
          (h1.trans (map_zero _).symm)
    exact Bridge.toPolynomial_injective (h2.trans toPolynomial_zero.symm)
  · rintro rfl
    exact evalGen_zero

end Laws

end K

end SympyProofs.Calculus.RischExpLog
