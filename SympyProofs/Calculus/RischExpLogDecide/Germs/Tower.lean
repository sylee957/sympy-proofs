module

public import SympyProofs.Calculus.RischExpLogDecide.Germs.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Tower
public import SympyProofs.Calculus.RischExpLog.Proofs.Level
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The last tower in `𝓜 y`: its model over `ℂ` maps into the germs at `y` by the values of its
variables, faithfully.

* **The structure argument** (`transcendental_of_log`, `transcendental_of_exp`). Let `L` be the
  field of fractions of `F[X]`, with a derivation over that of `F` that adds no constants, and
  `X′ = w` or `X′ = w X`. An element `θ` of a differential field over `F` with `θ′ = w`, or
  `θ ≠ 0` with `θ′ = w θ`, is transcendental over `F`. Otherwise, by the chain rule on its
  minimal polynomial `p` of degree `d` (Mathlib's `implicitDeriv`), the derivative of `p(θ)`, less
  `d w p(θ)` for an exponential, is a polynomial in `θ` of lower degree, so it is `0`. A
  coefficient of it then makes `X + c / d`, or `Xᵈ / c₀`, a constant of `L` outside `F`.
* **The map** (`IsGermMap`). A ring hom of the model of height `n` into `𝓜 y` that sends the
  constants to their germs and the variables to the germs of given functions, and commutes with
  the derivations. At height `0` the model is `ℂ` (`exists_germMap_zero`). A step extends it to
  the field of fractions of `(Model ℂ n)[X]` by `X ↦ θ` (`IsGermMap.step`), as `θ` is
  transcendental. As a homomorphism of fields it is injective.
* **Values** (`IsGermMap.val_K`). An element of `K` whose values near `y` are `f` maps to the
  germ of `f`, with the atoms at their values in `ℂ`.
* **The last tower** (`Built.Steps.exists_germMap`). By induction over the steps of `build`, with
  the generators regular on an open `U ∋ y` and each tower admissible, the model maps into `𝓜 y`
  with each variable to the germ of its values: at a generator `θ`, `θ′ = a′ θ` or
  `θ′ = a′ / a` for the germs, as the germ of `a` has the derivative of its values. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology


section Structure

open Polynomial Differential

variable {F L M : Type} [Field F] [CharZero F] [Field L] [Field M] [Differential F]
  [Differential L] [Differential M] [Algebra F L] [DifferentialAlgebra F L] [Algebra F[X] L]
  [IsScalarTower F F[X] L] [IsFractionRing F[X] L] [Algebra F M] [DifferentialAlgebra F M]

omit [CharZero F] [Differential F] [Differential L] [DifferentialAlgebra F L]
  [IsFractionRing F[X] L] in
/-- A polynomial in the newest variable of the field of fractions `L` of `F[X]`, read in `L`. -/
theorem aeval_X_step (P : F[X]) : aeval (algebraMap F[X] L X) P = algebraMap F[X] L P := by
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F F[X] L) (X : F[X]) P
  rw [aeval_X_left_apply] at h
  exact h

omit [CharZero F] [Differential F] [Differential L] [DifferentialAlgebra F L] in
/-- A polynomial of degree at least `1` in the newest variable is not in `F`. -/
theorem algebraMap_step_ne {P : F[X]} (hP : P.natDegree ≠ 0) (c : F) :
    algebraMap F[X] L P ≠ algebraMap F L c := by
  rw [IsScalarTower.algebraMap_apply F F[X] L, Polynomial.algebraMap_eq]
  refine (IsFractionRing.injective F[X] L).ne fun h => hP ?_
  rw [h, natDegree_C]

/-- **A logarithm is transcendental.** Let `L` be the field of fractions of `F[X]`, with a
derivation over that of `F` with `X′ = w` and no constants outside `F`. Then an element `θ` of a
differential field over `F` with `θ′ = w` is transcendental over `F`: from its minimal polynomial
`Xᵈ + c Xᵈ⁻¹ + …`, the derivative of `p(θ)` is a polynomial of lower degree in `θ`, so it is `0`,
and its coefficient of `Xᵈ⁻¹` makes `d X + c` a constant of `L`. -/
theorem transcendental_of_log (hk : ∀ z : L, z′ = 0 → ∃ c : F, algebraMap F L c = z) (w : F)
    (hX : (algebraMap F[X] L X)′ = algebraMap F L w) {θ : M} (hθ : θ′ = algebraMap F M w) :
    Transcendental F θ := by
  intro halg
  have hint : IsIntegral F θ := halg.isIntegral
  set p := minpoly F θ with hp
  have hm : p.Monic := minpoly.monic hint
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hint
  set q := implicitDeriv (C w) p with hq
  have hq0 : aeval θ q = 0 := by
    rw [hq, ← deriv_aeval_eq_implicitDeriv θ (C w) (by rw [aeval_C]; exact hθ) p,
      minpoly.aeval, map_zero]
  have hcoeff : ∀ i, q.coeff i = (p.coeff i)′ + w * (p.coeff (i + 1) * (i + 1)) := by
    intro i
    simp [hq, implicitDeriv, coeff_derivative]
  have hqz : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero F θ hne hq0
    rw [← hp, degree_eq_natDegree hm.ne_zero] at hle
    have hlt : q.degree < p.natDegree := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1), zero_mul,
        mul_zero, add_zero]
      rcases hi.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, hm.coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  have h1 := hcoeff (p.natDegree - 1)
  rw [hqz, coeff_zero, Nat.sub_add_cancel hd, hm.coeff_natDegree, one_mul] at h1
  set c := p.coeff (p.natDegree - 1)
  set dF : F := ((p.natDegree - 1 : ℕ) : F) + 1 with hdF
  have hd0 : dF ≠ 0 := Nat.cast_add_one_ne_zero _
  have hd' : dF′ = 0 := by simp [hdF]
  obtain ⟨c₀, hc₀⟩ := hk (algebraMap F L dF * algebraMap F[X] L X + algebraMap F L c) (by
    rw [Derivation.map_add, Derivation.leibniz, hX, deriv_algebraMap, deriv_algebraMap, hd',
      map_zero, smul_zero, add_zero, smul_eq_mul, ← map_mul, ← map_add,
      show dF * w + c′ = 0 by linear_combination -h1, map_zero])
  have hC : algebraMap F[X] L (C dF) = algebraMap F L dF := by
    rw [IsScalarTower.algebraMap_apply F F[X] L, Polynomial.algebraMap_eq]
  refine algebraMap_step_ne (L := L) (P := C dF * X)
    (by rw [natDegree_C_mul_X dF hd0]; exact one_ne_zero) (c₀ - c) ?_
  rw [map_mul, hC, map_sub, hc₀, add_sub_cancel_right]

omit [CharZero F] in
/-- **An exponential is transcendental.** Let `L` be the field of fractions of `F[X]`, with a
derivation over that of `F` with `X′ = w X` and no constants outside `F`. Then a nonzero `θ` of
a differential field over `F` with `θ′ = w θ` is transcendental over `F`: from its minimal
polynomial `p` of degree `d`, the derivative of `p(θ)` less `d w p(θ)` is a polynomial of lower
degree in `θ`, so it is `0`, and its constant coefficient `c₀ ≠ 0` makes `Xᵈ / c₀` a constant of
`L`. -/
theorem transcendental_of_exp (hk : ∀ z : L, z′ = 0 → ∃ c : F, algebraMap F L c = z) (w : F)
    (hX : (algebraMap F[X] L X)′ = algebraMap F L w * algebraMap F[X] L X) {θ : M} (hθ0 : θ ≠ 0)
    (hθ : θ′ = algebraMap F M w * θ) : Transcendental F θ := by
  intro halg
  have hint : IsIntegral F θ := halg.isIntegral
  set p := minpoly F θ with hp
  have hm : p.Monic := minpoly.monic hint
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hint
  set q := implicitDeriv (C w * X) p - C ((p.natDegree : F) * w) * p with hq
  have hq0 : aeval θ q = 0 := by
    rw [hq, map_sub, ← deriv_aeval_eq_implicitDeriv θ (C w * X)
      (by rw [map_mul, aeval_C, aeval_X]; exact hθ) p, map_mul, minpoly.aeval, map_zero,
      mul_zero, sub_zero]
  have hcoeff0 : q.coeff 0 = (p.coeff 0)′ - (p.natDegree : F) * w * p.coeff 0 := by
    simp [hq, implicitDeriv, mul_assoc]
  have hcoeff : ∀ i, q.coeff (i + 1) = (p.coeff (i + 1))′ + w * (p.coeff (i + 1) * ((i : F) + 1))
      - (p.natDegree : F) * w * p.coeff (i + 1) := by
    intro i
    simp [hq, implicitDeriv, coeff_derivative, mul_assoc]
  have hqz : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero F θ hne hq0
    rw [← hp, degree_eq_natDegree hm.ne_zero] at hle
    have hlt : q.degree < p.natDegree := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hcoeff]
      rcases hi.lt_or_eq with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
        ring
      · rw [← heq, hm.coeff_natDegree, Derivation.map_one_eq_zero, heq]
        push_cast
        ring
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  have h0 := hcoeff0
  rw [hqz, coeff_zero] at h0
  have hc0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hθ0
  set cL := algebraMap F L (p.coeff 0)
  have hcL : cL ≠ 0 := (_root_.map_ne_zero _).2 hc0
  set Y := algebraMap F[X] L X
  have hY : (Y ^ p.natDegree)′ = (p.natDegree : L) * algebraMap F L w * Y ^ p.natDegree := by
    rw [Derivation.leibniz_pow, hX, nsmul_eq_mul, smul_eq_mul]
    have : Y ^ (p.natDegree - 1) * Y = Y ^ p.natDegree := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    linear_combination ((p.natDegree : L) * algebraMap F L w) * this
  have hc' : cL′ = (p.natDegree : L) * algebraMap F L w * cL := by
    rw [deriv_algebraMap, show (p.coeff 0)′ = (p.natDegree : F) * w * p.coeff 0 by
      linear_combination -h0, map_mul, map_mul, map_natCast]
  obtain ⟨κ, hκ⟩ := hk (Y ^ p.natDegree / cL) (by
    have h := Derivation.leibniz (Differential.deriv : Derivation ℤ L L) (Y ^ p.natDegree / cL) cL
    rw [div_mul_cancel₀ _ hcL, hY, hc', smul_eq_mul, smul_eq_mul] at h
    have h2 : Y ^ p.natDegree / cL * ((p.natDegree : L) * algebraMap F L w * cL) =
        (p.natDegree : L) * algebraMap F L w * Y ^ p.natDegree := by
      field_simp
    have h3 : cL * (Y ^ p.natDegree / cL)′ = 0 := by linear_combination -h - h2
    exact (mul_eq_zero.1 h3).resolve_left hcL)
  refine algebraMap_step_ne (L := L) (P := X ^ p.natDegree)
    (by rw [natDegree_X_pow]; exact hd.ne') (κ * p.coeff 0) ?_
  rw [map_pow, map_mul, hκ, div_mul_cancel₀ _ hcL]

end Structure

section GermMap

open Polynomial Differential

variable {y : ℝ}

/-- A ring hom of fields that commutes with the derivations on `a` and `b` commutes with them on
`a / b`. -/
theorem map_deriv_div {L M : Type} [Field L] [Field M] [Differential L] [Differential M]
    (φ : L →+* M) {a b : L} (ha : φ (a′) = (φ a)′) (hb : φ (b′) = (φ b)′) :
    φ ((a / b)′) = (φ (a / b))′ := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hφb : φ b ≠ 0 := (_root_.map_ne_zero φ).2 hb0
  have h1 := Derivation.leibniz (Differential.deriv : Derivation ℤ L L) (a / b) b
  rw [div_mul_cancel₀ a hb0, smul_eq_mul, smul_eq_mul] at h1
  have h2 := Derivation.leibniz (Differential.deriv : Derivation ℤ M M) (φ (a / b)) (φ b)
  rw [← map_mul, div_mul_cancel₀ a hb0, smul_eq_mul, smul_eq_mul] at h2
  apply mul_right_cancel₀ hφb
  rw [← map_mul, show (a / b)′ * b = a′ - a / b * (b′) by linear_combination -h1, map_sub, map_mul,
    ha, hb]
  linear_combination h2

/-- **A map of the model into `𝓜 y`**, for the derivation `D` of the model of height `n` and the
functions `P` of its variables: a ring hom that sends the constants to their germs and each
variable `i` to the germ of `P i`, and commutes with the derivations. -/
structure IsGermMap (y : ℝ) {n : ℕ} (D : Derivation ℤ (Model ℂ n) (Model ℂ n))
    (P : Fin n → ℝ → ℂ) (φ : Model ℂ n →+* Mero y) : Prop where
  const (c : ℂ) : φ (algebraMap ℂ (Model ℂ n) c) = Mero.const y c
  var (i : Fin n) :
    Mero.val y (φ (algebraMap (MvPolynomial (Fin n) ℂ) (Model ℂ n) (MvPolynomial.X i))) = P i
  deriv (z : Model ℂ n) : φ (D z) = (φ z)′

/-- At height `0` the model is `ℂ`, and its map into `𝓜 y` sends it to the constants. -/
theorem exists_germMap_zero (y : ℝ) :
    ∃ φ, IsGermMap y (0 : Derivation ℤ (Model ℂ 0) (Model ℂ 0)) Fin.elim0 φ := by
  let g : MvPolynomial (Fin 0) ℂ →+* Mero y :=
    (MvPolynomial.aeval (Fin.elim0 : Fin 0 → Mero y)).toRingHom
  have hg : ∀ p, g p = Mero.const y (p.coeff 0) := by
    intro p
    conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty p]
    simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
    rfl
  have hinj : Function.Injective g := by
    intro p q h
    rw [hg, hg] at h
    rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q,
      (Mero.const y).injective h]
  refine ⟨IsFractionRing.lift hinj, ⟨fun c => ?_, fun i => i.elim0, fun z => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) (Model ℂ 0),
      IsFractionRing.lift_algebraMap, hg, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_zero_C]
  · obtain ⟨a, b, -, rfl⟩ := exists_div (A := MvPolynomial (Fin 0) ℂ) z
    rw [zero_apply, map_zero, map_div₀, IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap, hg, hg, ← map_div₀, Mero.const_deriv]

/-- **A step of the tower in `𝓜 y`.** Let the derivation `D'` of height `n + 1` extend `D` and add
no constants, with `X′ = w X` or `X′ = w` for the newest variable `X`, and let `θ` be a germ with
`θ′ = φ(w) θ`, nonzero, or `θ′ = φ(w)`. Then `φ` extends to height `n + 1` with `X ↦ θ`: `θ` is
transcendental over the image, so the map of `(Model ℂ n)[X]` is injective, and it extends to
its field of fractions. -/
theorem IsGermMap.step {n : ℕ} {D : Derivation ℤ (Model ℂ n) (Model ℂ n)}
    {P : Fin n → ℝ → ℂ} {φ : Model ℂ n →+* Mero y} (hφ : IsGermMap y D P φ)
    {D' : Derivation ℤ (Model ℂ (n + 1)) (Model ℂ (n + 1))}
    (hbelow : ∀ z, D' (algebraMap (Model ℂ n) (Model ℂ (n + 1)) z) =
      algebraMap (Model ℂ n) (Model ℂ (n + 1)) (D z))
    (hk : ConstantsAre ℂ D') (isExp : Bool) (w : Model ℂ n)
    (hX : D' (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) X) =
      if isExp then algebraMap (Model ℂ n) (Model ℂ (n + 1)) w *
        algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) X
      else algebraMap (Model ℂ n) (Model ℂ (n + 1)) w)
    {θ : Mero y} (hθ : θ′ = if isExp then φ w * θ else φ w) (hθ0 : isExp = true → θ ≠ 0)
    {P₀ : ℝ → ℂ} (hP₀ : Mero.val y θ = P₀) :
    ∃ φ', IsGermMap y D' (Fin.cons P₀ P) φ' := by
  let _ : Differential (Model ℂ n) := ⟨D⟩
  let _ : Differential (Model ℂ (n + 1)) := ⟨D'⟩
  have : DifferentialAlgebra (Model ℂ n) (Model ℂ (n + 1)) := ⟨hbelow⟩
  let _ : Algebra (Model ℂ n) (Mero y) := φ.toAlgebra
  have : DifferentialAlgebra (Model ℂ n) (Mero y) := ⟨fun z => (hφ.deriv z).symm⟩
  have : CharZero (Model ℂ n) := charZero_of_injective_ringHom (algebraMap ℂ (Model ℂ n)).injective
  have hk' : ∀ z : Model ℂ (n + 1), z′ = 0 → ∃ c : Model ℂ n, algebraMap _ _ c = z := by
    intro z hz
    obtain ⟨κ, rfl⟩ := hk z hz
    exact ⟨algebraMap ℂ (Model ℂ n) κ, liftModel_algebraMap_const κ⟩
  let v : (Model ℂ n)[X] := if isExp then C w * X else C w
  have hXv : (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) X)′ =
      aeval (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) X) v := by
    change D' _ = _
    rw [hX]
    cases isExp <;> simp [v]
  have hθv : θ′ = aeval θ v := by
    rw [hθ]
    cases isExp <;> simp only [v, Bool.false_eq_true, ↓reduceIte, map_mul, aeval_C, aeval_X] <;>
      rfl
  have htr : Transcendental (Model ℂ n) θ := by
    cases isExp
    · simp only [Bool.false_eq_true, ↓reduceIte] at hX hθ
      exact transcendental_of_log hk' w hX hθ
    · simp only [↓reduceIte] at hX hθ
      exact transcendental_of_exp hk' w hX (hθ0 rfl) hθ
  have hinj : Function.Injective (aeval θ : (Model ℂ n)[X] →ₐ[Model ℂ n] Mero y).toRingHom :=
    transcendental_iff_injective.1 htr
  let φ' : Model ℂ (n + 1) →+* Mero y := IsFractionRing.lift (A := (Model ℂ n)[X]) hinj
  have hφ'P : ∀ Q, φ' (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) Q) = aeval θ Q :=
    fun Q => IsFractionRing.lift_algebraMap _ _
  have hφ'z : ∀ z, φ' (algebraMap (Model ℂ n) (Model ℂ (n + 1)) z) = φ z := fun z => by
    rw [IsScalarTower.algebraMap_apply (Model ℂ n) (Model ℂ n)[X] (Model ℂ (n + 1)), hφ'P,
      Polynomial.algebraMap_eq, aeval_C]
    rfl
  have hpoly : ∀ Q, φ' (D' (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) Q)) =
      (φ' (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) Q))′ := fun Q => by
    have h := deriv_aeval_eq_implicitDeriv (algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) X) v hXv Q
    rw [aeval_X_step, aeval_X_step] at h
    change φ' ((algebraMap (Model ℂ n)[X] (Model ℂ (n + 1)) Q)′) = _
    rw [h, hφ'P, hφ'P, deriv_aeval_eq_implicitDeriv θ v hθv]
  refine ⟨φ', ⟨fun c => ?_, fun i => ?_, fun z => ?_⟩⟩
  · rw [← liftModel_algebraMap_const, ← algebraMap_model, hφ'z, hφ.const]
  · induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, ← stepEmbed_X, ← algebraMap_step, hφ'P, aeval_X, hP₀]
    | succ i =>
      rw [Fin.cons_succ, ← Poly.mvLift_X, ← liftModel_algebraMap, ← algebraMap_model, hφ'z,
        hφ.var]
  · obtain ⟨a, b, -, rfl⟩ := exists_div (A := (Model ℂ n)[X]) z
    exact map_deriv_div φ' (hpoly a) (hpoly b)

end GermMap

section Values

variable {y : ℝ}

/-- A nonzero germ has no zero on a punctured neighbourhood. -/
theorem Mero.eventually_ne_zero_of_val {a : Mero y} (ha : a ≠ 0) {f : ℝ → ℂ}
    (hf : Mero.val y a = f) : ∀ᶠ s in 𝓝[≠] y, f s ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := Mero.exists_of a
  rw [Mero.val_of] at hf
  filter_upwards [Mero.eventually_ne_zero ha, Germ.coe_eq.1 hf] with s hs hfs
  rwa [← hfs]

variable {pα : Hex.DensePoly ℤ} [Alpha pα] {nc N : ℕ} [AlphaFits pα nc] [Algebra (K nc) ℂ]

/-- **The map on values.** Let `φ` send each generator `i` of the model of height `N` to the germ
of `s ↦ P s i`, and let the constants of `K nc` be the values of their variables in `P`. Then an
element of `K (nc + N)` with the values `f s` at `P s` near `y` maps to the germ of `f`: on
polynomials both sides are ring homs that agree on the variables, and a quotient has the value of
the quotient where its denominator has no zero. -/
theorem IsGermMap.val_K {D : Derivation ℤ (Model ℂ N) (Model ℂ N)} {Q : Fin N → ℝ → ℂ}
    {φ : Model ℂ N →+* Mero y} (hφ : IsGermMap y D Q φ) (P : ℝ → Fin (nc + N) → ℂ)
    (hgen : ∀ (i : ℕ) (hi : i < N), Q ⟨i, hi⟩ = fun s => P s ⟨i, by omega⟩)
    (hatom : ∀ (i : Fin (nc + N)) (hi : ¬ i.val < N) (s : ℝ),
      P s i = algebraMap (K nc) ℂ (K.gen ⟨i - N, by have := i.isLt; omega⟩))
    {z : K (nc + N)} {f : ℝ → ℂ} (hz : ∀ᶠ s in 𝓝[≠] y, HasValue (P s) z (f s)) :
    Mero.val y (φ (K.val ℂ z)) = f := by
  let H1 : MvPolynomial (Fin (nc + N)) ℤ →+* Germ (𝓝[≠] y) ℂ := (Mero.val y).comp
    (φ.comp ((algebraMap (MvPolynomial (Fin N) ℂ) (Model ℂ N)).comp (mvVal ℂ)))
  let H2 : MvPolynomial (Fin (nc + N)) ℤ →+* Germ (𝓝[≠] y) ℂ := (Germ.coeRingHom _).comp
    (MvPolynomial.eval₂Hom (Int.castRingHom (ℝ → ℂ)) fun i s => P s i)
  have hH : H1 = H2 := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (H1.comp MvPolynomial.C)
        (H2.comp MvPolynomial.C)) r
    · simp only [H1, H2, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Germ.coeRingHom, mvVal_X]
      split_ifs with hi
      · rw [hφ.var, hgen i hi]
        rfl
      · rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hφ.const,
          Mero.const_apply, Mero.val_of]
        congr 1
        funext s
        rw [hatom i hi s]
  have hpoly : ∀ p : Poly (nc + N),
      Mero.val y (φ (K.val ℂ (K.ofPoly p))) = (fun s => polyAt (P s) p : ℝ → ℂ) := by
    intro p
    rw [K.val_ofPoly]
    change H1 _ = _
    rw [hH]
    change ((MvPolynomial.eval₂Hom (Int.castRingHom (ℝ → ℂ)) fun i s => P s i)
      (HexMvPolyTheory.toMvPolynomial p) : Germ (𝓝[≠] y) ℂ) = _
    congr 1
    funext s
    have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : ℝ => ℂ) s)
      (Int.castRingHom (ℝ → ℂ)) (fun i s => P s i) (HexMvPolyTheory.toMvPolynomial p)
    rw [MvPolynomial.coe_eval₂Hom]
    refine h.trans ?_
    simp only [polyAt, MvPolynomial.aeval_def, algebraMap_int_eq]
    congr 1
  obtain ⟨s₀, hs₀⟩ := hz.exists
  obtain ⟨hα, p, q, hq, rfl, -⟩ := hs₀
  have hq0 : φ (K.val ℂ (K.ofPoly q)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 (ofPoly_ne_zero hα hq))
  rw [map_div₀, map_div₀, div_eq_mul_inv, map_mul, Mero.val_inv, hpoly, hpoly, ← Germ.coe_inv,
    ← Germ.coe_mul, Germ.coe_eq]
  filter_upwards [hz, Mero.eventually_ne_zero_of_val hq0 (hpoly q)] with s hs hqs
  rw [Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv]
  exact HasValue.unique ⟨hs.alphaAt, p, q, hqs, rfl, rfl⟩ hs

end Values

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Steps

open Polynomial

variable {nc : ℕ} [AlphaFits pα nc]

/-- The derivation of a step of a tower extends the one below. -/
theorem derivation_stepTower_below (k : Type) [Field k] [Algebra (K nc) k] {m : ℕ}
    (t : Tower nc (m + 1)) (isExp : Bool) (a : K (nc + (m + 1))) (z : Model k (m + 1)) :
    (stepTower t isExp a).derivation k (algebraMap (Model k (m + 1)) (Model k (m + 2)) z) =
      algebraMap (Model k (m + 1)) (Model k (m + 2)) (t.derivation k z) := by
  cases isExp
  · exact (Tower.derivation_spec k).log_below t a z
  · exact (Tower.derivation_spec k).exp_below t a z

/-- The derivative of the newest generator of a step: `X′ = w X` for an exponential and `X′ = w`
for a logarithm, with `w = a′` or `w = a′ / a`. -/
theorem derivation_stepTower_X (k : Type) [Field k] [Algebra (K nc) k] {m : ℕ}
    (t : Tower nc (m + 1)) (isExp : Bool) (a : K (nc + (m + 1))) :
    (stepTower t isExp a).derivation k (algebraMap (Model k (m + 1))[X] (Model k (m + 2)) X) =
      if isExp then algebraMap (Model k (m + 1)) (Model k (m + 2))
          (if isExp then t.derivation k (K.val k a) else t.derivation k (K.val k a) / K.val k a) *
        algebraMap (Model k (m + 1))[X] (Model k (m + 2)) X
      else algebraMap (Model k (m + 1)) (Model k (m + 2))
          (if isExp then t.derivation k (K.val k a)
            else t.derivation k (K.val k a) / K.val k a) := by
  cases isExp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Tower.derivation_spec k).log_der t a
  · simp only [↓reduceIte]
    exact (Tower.derivation_spec k).exp_der t a

omit [AlphaFits pα nc] in
/-- Admissibility descends to the tower below a step. -/
theorem admissible_of_stepTower {m : ℕ} {t : Tower nc (m + 1)} {isExp : Bool}
    {a : K (nc + (m + 1))} (h : (stepTower t isExp a).admissible = true) :
    t.admissible = true := by
  cases isExp
  · rw [show stepTower t false a = t.log a from rfl, Tower.admissible_log, Bool.and_eq_true] at h
    exact h.1
  · rw [show stepTower t true a = t.exp a from rfl, Tower.admissible_exp, Bool.and_eq_true] at h
    exact h.1

end Steps

namespace Built

open Differential

variable {A : List Expr} [AlphaFits pα A.length] [Algebra (K A.length) ℂ] {y : ℝ}

/-- **The map on values in a tower that `build` makes**, when the atoms are their values: an
element of the field of the tower with values near `y`, the variables at their values, maps to
the germ of its values. -/
theorem Steps.germMap_val
    (hatom : ∀ (j : ℕ) (hj : j < A.length) (s : ℝ),
      A[j].val s = algebraMap (K A.length) ℂ (K.gen ⟨j, hj⟩))
    {b : Built A.length} (hb : Steps A b) {D : Derivation ℤ (Model ℂ (b.n + 1)) _}
    {φ : Model ℂ (b.n + 1) →+* Mero y}
    (hφ : IsGermMap y D (fun (i : Fin (b.n + 1)) s => pointOf (b.gens ++ [Expr.x] ++ A) s i) φ)
    {z : K (A.length + (b.n + 1))} {f : ℝ → ℂ}
    (hz : ∀ᶠ s in 𝓝[≠] y, HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) z (f s)) :
    Mero.val y (φ (K.val ℂ z)) = f :=
  hφ.val_K (fun s => pointOf (b.gens ++ [Expr.x] ++ A) s) (fun _ _ => rfl)
    (fun i hi s => by
      have hi' : i.val - (b.n + 1) < A.length := by omega
      have hget := getD_vars_atom (A := A) (gens := b.gens) ⟨i.val - (b.n + 1), hi'⟩ (.rat 0)
      rw [show (i.val - (b.n + 1)) + (b.gens.length + 1) = i.val by rw [hb.length]; omega] at hget
      simp only [pointOf]
      rw [hget, Fin.getElem_fin, hatom])
    hz

/-- **The last tower in `𝓜 y`.** Where the generators of a tower that `build` makes are regular,
on an open `U ∋ y`, and the atoms are their values, the model of the tower over `ℂ` maps into
`𝓜 y`, with each variable to the germ of its values, commuting with the derivations. Over the
steps: at `x` the germ of `x`, and at a generator `θ` the germ of its values, with
`θ′ = a′ θ` or `θ′ = a′ / a` since the derivative of the germ of `a` is that of its values. -/
theorem Steps.exists_germMap (hα : ∀ s, AlphaAt pα (atomVal A s))
    (hatom : ∀ (j : ℕ) (hj : j < A.length) (s : ℝ),
      A[j].val s = algebraMap (K A.length) ℂ (K.gen ⟨j, hj⟩))
    {U : Set ℝ} (hU : IsOpen U) (hy : y ∈ U) {b : Built A.length} (hb : Steps A b) :
    b.tower.admissible = true → (∀ s ∈ U, ∀ g ∈ b.gens, g.Regular s) →
    ∃ φ, IsGermMap y (b.tower.derivation ℂ)
      (fun (i : Fin (b.n + 1)) s => pointOf (b.gens ++ [Expr.x] ++ A) s i) φ := by
  have hU' : ∀ᶠ s in 𝓝[≠] y, s ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hy)
  induction hb with
  | x =>
    intro hadm _
    obtain ⟨φ₀, hφ₀⟩ := exists_germMap_zero y
    obtain ⟨φ, hφ⟩ := hφ₀.step (D' := Tower.derivation ℂ (Tower.x : Tower A.length 1))
      (fun z => by rw [Tower.derivation, stepDer_below]) ((Tower.admissible_iff ℂ _).1 hadm)
      false 1 (by
        simp only [Bool.false_eq_true, ↓reduceIte, map_one]
        exact (Tower.derivation_spec ℂ).x_der)
      (θ := Mero.x y) (by simp only [Bool.false_eq_true, ↓reduceIte, map_one, Mero.x_deriv])
      (fun h => absurd h (by simp)) (P₀ := fun s => (s : ℂ)) (Mero.val_of _ _)
    refine ⟨φ, ?_⟩
    convert hφ using 1
    funext i s
    obtain ⟨_ | _, hi⟩ := i
    · simp [pointOf, Expr.val]
    · exact absurd hi (by simp)
  | @push b g a hb hg _ _ ha ih =>
    intro hadm hreg
    have hregb : ∀ s ∈ U, ∀ g' ∈ b.gens, g'.Regular s := fun s hs g' h =>
      hreg s hs g' (List.mem_cons_of_mem g h)
    have hgreg : ∀ s ∈ U, g.Regular s := fun s hs => hreg s hs g List.mem_cons_self
    obtain ⟨φ, hφ⟩ := ih (admissible_of_stepTower hadm) hregb
    have harg : Mero.val y (φ (K.val ℂ a)) = (g.arg.val : ℝ → ℂ) :=
      hb.germMap_val hatom hφ (hU'.mono fun s hs =>
        evalIn_hasValue A hb.length (hα s) g.arg ha (hg.regular_arg (hgreg s hs)))
    have hdarg : Mero.val y (φ (b.tower.derivation ℂ (K.val ℂ a))) =
        (deriv g.arg.val : ℝ → ℂ) := by
      rw [hφ.deriv, Mero.val_deriv, harg, Mero.derivGerm_coe]
    have hdg : ∀ᶠ s in 𝓝[≠] y, deriv g.val s = g.dval s ∧ deriv g.arg.val s = g.arg.dval s :=
      hU'.mono fun s hs => ⟨(Expr.hasDerivAt_val g (hgreg s hs)).deriv,
        (Expr.hasDerivAt_val _ (hg.regular_arg (hgreg s hs))).deriv⟩
    have hm : MeromorphicAt g.val y := (Expr.analyticAt_val g (hgreg y hy)).meromorphicAt
    have hθ : (Mero.of g.val hm)′ = if g.isExp then
        φ (if g.isExp then b.tower.derivation ℂ (K.val ℂ a)
          else b.tower.derivation ℂ (K.val ℂ a) / K.val ℂ a) * Mero.of g.val hm
        else φ (if g.isExp then b.tower.derivation ℂ (K.val ℂ a)
          else b.tower.derivation ℂ (K.val ℂ a) / K.val ℂ a) := by
      apply Mero.val_injective
      rcases hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · simp only [Expr.isExp, ↓reduceIte]
        rw [Mero.val_deriv, Mero.val_of, Mero.derivGerm_coe, map_mul, hdarg, Mero.val_of,
          ← Germ.coe_mul, Germ.coe_eq]
        filter_upwards [hdg] with s hs
        rw [Pi.mul_apply, hs.1, hs.2]
        simp only [Expr.dval, Expr.arg, Expr.val]
        ring
      · simp only [Expr.isExp, Bool.false_eq_true, ↓reduceIte]
        rw [Mero.val_deriv, Mero.val_of, Mero.derivGerm_coe, map_div₀, div_eq_mul_inv, map_mul,
          Mero.val_inv, hdarg, harg, ← Germ.coe_inv, ← Germ.coe_mul, Germ.coe_eq]
        filter_upwards [hdg] with s hs
        rw [Pi.mul_apply, Pi.inv_apply, hs.1, hs.2]
        simp only [Expr.dval, Expr.arg]
        ring
    have hθ0 : g.isExp = true → Mero.of g.val hm ≠ 0 := by
      intro hE
      refine Mero.ne_zero_of_val (Mero.val_of _ _) ?_
      rcases hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Eventually.of_forall fun s => Complex.exp_ne_zero _
      · simp [Expr.isExp] at hE
    obtain ⟨φ', hφ'⟩ := hφ.step (D' := (stepTower b.tower g.isExp a).derivation ℂ)
      (derivation_stepTower_below ℂ b.tower g.isExp a) ((Tower.admissible_iff ℂ _).1 hadm)
      g.isExp _ (derivation_stepTower_X ℂ b.tower g.isExp a) hθ hθ0 (Mero.val_of _ _)
    refine ⟨φ', ?_⟩
    convert hφ' using 1
    funext i s
    induction i using Fin.cases with
    | zero => simp [pointOf]
    | succ j => simp only [Fin.cons_succ, pointOf, Fin.val_succ, getD_vars_succ]

end Built

end SympyProofs.Calculus.RischExpLogDecide
