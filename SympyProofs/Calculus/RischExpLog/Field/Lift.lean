module

public import SympyProofs.Calculus.RischExpLog.Field.Proof

/-! `lift` puts the field `K n` inside `K (n + 1)`, below the newest generator. Its body is
`@[no_expose]` in `Field/Proof.lean`: other components see `lift` through `lift_mk`,
`toModel_lift` and this file.

It adds and
multiplies, keeps `1`, and moves each generator `gen i` up to `gen i.succ`, which leaves variable
`0` to the newest generator (`LiftSpec`, `lift_spec`). It is the only map that does
(`lift_unique`): `K n` is the field of fractions of the polynomials over `ℤ` in its generators, so
a ring homomorphism out of it is determined at the generators (`ringHom_ext`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

namespace K

variable {n : ℕ}

/-- The generator `gen i` is the variable `i` in the field of fractions of Mathlib's
polynomials. -/
theorem equiv_gen (i : Fin n) :
    equiv (gen i) = algebraMap (MvPolynomial (Fin n) ℤ) (Model ℤ n) (MvPolynomial.X i) := by
  rw [equiv_apply, gen, toModel_ofPoly, Poly.toModel, Poly.X, HexMvPolyTheory.toMvPolynomial_X]

/-- Ring homomorphisms out of `K n` are determined by their values at the generators. -/
theorem ringHom_ext {L : Type*} [Semiring L] {f g : K n →+* L}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  have hm : f.comp equiv.symm.toRingHom = g.comp equiv.symm.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) ℤ))
      (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          ← equiv_gen, RingEquiv.symm_apply_apply, h])
  ext x
  obtain ⟨y, rfl⟩ := equiv.symm.surjective x
  exact RingHom.congr_fun hm y

/-- `lift` moves the generator `i` up to `i + 1`, below the newest generator `0`. -/
theorem lift_gen (i : Fin n) : lift (gen i) = gen i.succ := by
  apply toModel_injective
  rw [toModel_lift, gen, gen, toModel_ofPoly, toModel_ofPoly, ← Poly.toModel_lift,
    Poly.toModel, Poly.toModel, Poly.toMvPolynomial_lift, Poly.X, Poly.X,
    HexMvPolyTheory.toMvPolynomial_X, HexMvPolyTheory.toMvPolynomial_X, Poly.mvLift_X]

/-- **The field `K n` inside `K (n + 1)`**, below the newest generator: a map that adds and
multiplies, keeps `1`, and moves each generator `gen i` up to `gen i.succ`. -/
structure LiftSpec (φ : K n → K (n + 1)) : Prop where
  /-- It keeps `1`. -/
  map_one : φ 1 = 1
  /-- It adds. -/
  map_add (x y : K n) : φ (x + y) = φ x + φ y
  /-- It multiplies. -/
  map_mul (x y : K n) : φ (x * y) = φ x * φ y
  /-- It moves each generator up by one. -/
  map_gen (i : Fin n) : φ (gen i) = gen i.succ

/-- **What `lift` is.** `lift` meets the specification of the field `K n` inside `K (n + 1)`. -/
theorem lift_spec : LiftSpec (@lift n) where
  map_one := map_one liftHom
  map_add := map_add liftHom
  map_mul := map_mul liftHom
  map_gen := lift_gen

/-- **`lift` is unique.** A map that meets the specification is `lift`: both are ring
homomorphisms out of `K n`, and they agree at the generators. -/
theorem lift_unique {φ : K n → K (n + 1)} (h : LiftSpec φ) : φ = lift := by
  have hφ : RingHom.mk' ⟨⟨φ, h.map_one⟩, h.map_mul⟩ h.map_add = liftHom :=
    ringHom_ext fun i => (h.map_gen i).trans (lift_gen i).symm
  funext x
  exact RingHom.congr_fun hφ x

/-- `lift` is characterized by the specification. -/
theorem liftSpec_iff {φ : K n → K (n + 1)} : LiftSpec φ ↔ φ = lift :=
  ⟨lift_unique, fun h => h ▸ lift_spec⟩

end K

end SympyProofs.Calculus.RischExpLog
