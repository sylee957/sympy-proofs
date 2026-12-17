module

public import SympyProofs.Calculus.RischExpLog.Proofs.Model
public import SympyProofs.Calculus.RischExpLogDecide.Field.Program

/-! Derivations of the field of the constants.

`jacobian t` is a derivation of the polynomials that sends `p(α)` to a multiple of it, so it is
one of the representatives, and of their field of fractions by the quotient rule (`gammaDer`).
`gammaLogDer t` is its logarithmic derivative (`gammaLogDer_eq`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {Γ : Consts}

/-- `jacobian t` on Mathlib's polynomials. -/
noncomputable def jacobianDer (t : Fin Γ.m) :
    Derivation ℤ (MvPolynomial (Fin (Γ.vars 0)) ℤ) (MvPolynomial (Fin (Γ.vars 0)) ℤ) :=
  MvPolynomial.pderiv (Fin.last _) (Γ.mv 0) • MvPolynomial.pderiv t.castSucc -
    MvPolynomial.pderiv t.castSucc (Γ.mv 0) • MvPolynomial.pderiv (Fin.last _)

theorem jacobianDer_mv (t : Fin Γ.m) : jacobianDer t (Γ.mv 0) = 0 := by
  simp only [jacobianDer, sub_apply, smul_apply, smul_eq_mul]
  ring

theorem toMvPolynomial_jacobian (t : Fin Γ.m) (q : RischExpLog.Poly (Γ.vars 0)) :
    HexMvPolyTheory.toMvPolynomial (jacobian t q) =
      jacobianDer t (HexMvPolyTheory.toMvPolynomial q) := by
  simp only [jacobian, jacobianDer, HexMvPolyTheory.toMvPolynomial_sub,
    HexMvPolyTheory.toMvPolynomial_mul, Poly.toMvPolynomial_derivative, sub_apply,
    smul_apply, smul_eq_mul, Consts.mv]

theorem mk_jacobianDer (t : Fin Γ.m) (x : MvPolynomial (Fin (Γ.vars 0)) ℤ)
    (hx : (RepRing.mk Γ 0).toIntAlgHom x = 0) :
    (RepRing.mk Γ 0).toIntAlgHom (jacobianDer t x) = 0 := by
  obtain ⟨r, rfl⟩ := RepRing.mk_eq_zero.1 hx
  refine RepRing.mk_eq_zero.2 ?_
  rw [Derivation.leibniz, jacobianDer_mv, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

/-- `jacobian t` on the representatives. -/
noncomputable def repDer (t : Fin Γ.m) : Derivation ℤ (RepRing Γ 0) (RepRing Γ 0) :=
  Derivation.liftOfSurjective (f := (RepRing.mk Γ 0).toIntAlgHom) RepRing.mk_surjective
    (d := jacobianDer t) (mk_jacobianDer t)

theorem repDer_val (t : Fin Γ.m) (q : RischExpLog.Poly (Γ.vars 0)) :
    repDer t (q.val Γ) = (jacobian t q).val Γ := by
  rw [Poly.val, Poly.val, toMvPolynomial_jacobian]
  exact Derivation.liftOfSurjective_apply (f := (RepRing.mk Γ 0).toIntAlgHom)
    RepRing.mk_surjective (mk_jacobianDer t) _

/-- `jacobian t` on the model of the field. -/
noncomputable def modelDerOf (t : Fin Γ.m) : Derivation ℤ (KModel Γ 0) (KModel Γ 0) :=
  extendFrac ((Algebra.linearMap (RepRing Γ 0) (KModel Γ 0)).compDer (repDer t))

/-- `jacobian t` on the field, by the quotient rule. -/
noncomputable def gammaDer (t : Fin Γ.m) : Derivation ℤ (K Γ 0) (K Γ 0) :=
  Derivation.mk' (AddMonoidHom.mk' (fun x => K.equiv.symm (modelDerOf t (K.equiv x)))
    fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
      change K.equiv.symm (modelDerOf t (K.equiv (x * y))) =
        x • K.equiv.symm (modelDerOf t (K.equiv y)) + y • K.equiv.symm (modelDerOf t (K.equiv x))
      apply K.equiv.injective
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, RingEquiv.apply_symm_apply]

theorem gammaDer_ofPoly (t : Fin Γ.m) (q : RischExpLog.Poly (Γ.vars 0)) :
    gammaDer t (K.ofPoly q) = K.ofPoly (jacobian t q) := by
  change K.equiv.symm (modelDerOf t (K.equiv (K.ofPoly q))) = _
  rw [RingEquiv.symm_apply_eq, K.equiv_ofPoly, K.equiv_ofPoly, modelDerOf,
    extendFrac_algebraMap, ← repDer_val]
  rfl

/-- **`gammaLogDer t` is a logarithmic derivative.** -/
theorem gammaLogDer_eq (t : Fin Γ.m) {a : Frac Γ 0} (ha : K.mk a ≠ 0) :
    gammaLogDer t a = gammaDer t (K.mk a) / K.mk a := by
  rw [K.mk_eq_div] at ha ⊢
  obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 ha
  rw [der_div, gammaDer_ofPoly, gammaDer_ofPoly, gammaLogDer]
  field_simp

end SympyProofs.Calculus.RischExpLogDecide
