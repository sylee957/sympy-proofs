module

public import SympyProofs.Calculus.RischExpLogFrontend.Grades.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Proof
public import SympyProofs.Calculus.RischExpLog.Main
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Alpha

/-! Schanuel's conjecture gives the algebraic independence over `ℚ` of the values of the atoms that
pass their checks, where the free constants have `exp(d cₖ) = λ`.

* **The statement.** `SchanuelConjecture`, with Mathlib's transcendence degree. It is not in
  Mathlib.
* **Values below.** A fraction of polynomials in the atoms before a given one (`Below`) has a
  value when those atoms are algebraically independent, in the field they generate, and only `0`
  has the value `0`. So a relation between values of such fractions is a relation in `K`.
* **Schanuel.** By induction over the graded atoms: the `z` of the atoms so far are linearly
  independent over `ℚ`, since a relation of values is a relation in `K`, which the checks rule
  out, and `ℚ(z, e^z)` lies in the field of the atoms, whose transcendence degree is then the
  number of atoms. A free constant `cₖ` has `z = d cₖ` and `e^z = λ`.
* **`π`.** The induction runs at the values with `iπ` in place of `π`, as `iπ` has `z = iπ` and
  `e^z = −1`, and the arguments of the other atoms avoid `π`; values multiplied by nonzero
  algebraic numbers stay independent (`algebraicIndependent_of_mul`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog

section Statements

/-- **Schanuel's conjecture.** For complex numbers `z₁, …, zₙ` linearly independent over `ℚ`,
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`. -/
def SchanuelConjecture : Prop :=
  ∀ (ι : Type) [Finite ι] (z : ι → ℂ), LinearIndependent ℚ z →
    Cardinal.mk ι ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end Statements

section Below

variable {m : ℕ}

/-- A polynomial of Mathlib over `ℤ` as an element of `K m`. -/
noncomputable def polyK : MvPolynomial (Fin m) ℤ →+* K m :=
  K.ofPolyHom.comp (HexMvPolyTheory.equiv : Poly m ≃+* MvPolynomial (Fin m) ℤ).symm.toRingHom

theorem polyK_injective : Function.Injective (polyK (m := m)) := fun _ _ h =>
  (HexMvPolyTheory.equiv : Poly m ≃+* MvPolynomial (Fin m) ℤ).symm.injective
    (K.ofPoly_injective_of_alphaDeg alphaDeg_none h)

theorem polyK_X (i : Fin m) : polyK (MvPolynomial.X i) = K.gen i := by
  have h : (HexMvPolyTheory.equiv : Poly m ≃+* MvPolynomial (Fin m) ℤ).symm
      (MvPolynomial.X i) = Poly.X i :=
    (RingEquiv.symm_apply_eq _).mpr (by simp [Poly.X])
  simp only [polyK, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h,
    K.ofPolyHom_apply]
  rfl

/-- A polynomial has, in `K`, its value at `v`. -/
theorem hasValue_polyK (v : Fin m → ℂ) (P : MvPolynomial (Fin m) ℤ) :
    HasValue v (polyK P) (MvPolynomial.aeval v P) := by
  have h := hasValue_ofPoly (alphaAt_none v)
    ((HexMvPolyTheory.equiv : Poly m ≃+* MvPolynomial (Fin m) ℤ).symm P)
  simpa [polyAt, polyK] using h

/-- `x` is a fraction of polynomials in the variables of `S`. -/
def Below (S : Set (Fin m)) (x : K m) : Prop :=
  ∃ P Q : MvPolynomial (Fin m) ℤ, P ∈ MvPolynomial.supported ℤ S ∧
    Q ∈ MvPolynomial.supported ℤ S ∧ Q ≠ 0 ∧ x = polyK P / polyK Q

variable {S : Set (Fin m)}

theorem polyK_ne_zero {Q : MvPolynomial (Fin m) ℤ} (h : Q ≠ 0) : polyK Q ≠ 0 := fun h0 =>
  h (polyK_injective (h0.trans (map_zero _).symm))

theorem Below.of_supported {P : MvPolynomial (Fin m) ℤ} (h : P ∈ MvPolynomial.supported ℤ S) :
    Below S (polyK P) :=
  ⟨P, 1, h, Subalgebra.one_mem _, one_ne_zero, by simp⟩

theorem Below.gen {i : Fin m} (h : i ∈ S) : Below S (K.gen i) := by
  rw [← polyK_X]
  exact Below.of_supported (MvPolynomial.X_mem_supported.mpr h)

theorem Below.intCast (k : ℤ) : Below S (k : K m) := by
  have h : (k : K m) = polyK (k : MvPolynomial (Fin m) ℤ) := by simp
  rw [h]
  exact Below.of_supported (Subalgebra.intCast_mem _ k)

theorem Below.add {x y : K m} (hx : Below S x) (hy : Below S y) : Below S (x + y) := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  obtain ⟨P', Q', hP', hQ', hQ0', rfl⟩ := hy
  refine ⟨P * Q' + P' * Q, Q * Q', Subalgebra.add_mem _ (Subalgebra.mul_mem _ hP hQ')
    (Subalgebra.mul_mem _ hP' hQ), Subalgebra.mul_mem _ hQ hQ', mul_ne_zero hQ0 hQ0', ?_⟩
  rw [div_add_div _ _ (polyK_ne_zero hQ0) (polyK_ne_zero hQ0')]
  simp only [map_add, map_mul]
  ring

theorem Below.mul {x y : K m} (hx : Below S x) (hy : Below S y) : Below S (x * y) := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  obtain ⟨P', Q', hP', hQ', hQ0', rfl⟩ := hy
  refine ⟨P * P', Q * Q', Subalgebra.mul_mem _ hP hP', Subalgebra.mul_mem _ hQ hQ',
    mul_ne_zero hQ0 hQ0', ?_⟩
  rw [div_mul_div_comm]
  simp

theorem Below.neg {x : K m} (hx : Below S x) : Below S (-x) := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  exact ⟨-P, Q, Subalgebra.neg_mem _ hP, hQ, hQ0, by rw [map_neg, neg_div]⟩

theorem Below.sub {x y : K m} (hx : Below S x) (hy : Below S y) : Below S (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Below.inv {x : K m} (hx : Below S x) : Below S x⁻¹ := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  by_cases hP0 : P = 0
  · subst hP0
    simpa using Below.intCast (S := S) 0
  · exact ⟨Q, P, hQ, hP, hP0, by rw [inv_div]⟩

theorem Below.ratCast (q : ℚ) : Below S (q : K m) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact (Below.intCast q.num).mul (by exact_mod_cast (Below.intCast (q.den : ℤ)).inv)

theorem Below.pow {x : K m} (hx : Below S x) : ∀ k : ℕ, Below S (x ^ k)
  | 0 => by simpa using Below.intCast (S := S) 1
  | k + 1 => by rw [pow_succ]; exact (hx.pow k).mul hx

theorem Below.zpow {x : K m} (hx : Below S x) : ∀ k : ℤ, Below S (x ^ k)
  | (k : ℕ) => by rw [zpow_natCast]; exact hx.pow k
  | .negSucc k => by rw [zpow_negSucc]; exact (hx.pow (k + 1)).inv

theorem Below.mono {S' : Set (Fin m)} (h : S ⊆ S') {x : K m} (hx : Below S x) : Below S' x := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  exact ⟨P, Q, MvPolynomial.supported_mono h hP, MvPolynomial.supported_mono h hQ, hQ0, rfl⟩

theorem Below.sum {ι : Type} (s : Finset ι) {f : ι → K m} (h : ∀ i ∈ s, Below S (f i)) :
    Below S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Below.intCast (S := S) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Below.prod {ι : Type} (s : Finset ι) {f : ι → K m} (h : ∀ i ∈ s, Below S (f i)) :
    Below S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Below.intCast (S := S) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Below

section Values

variable {m : ℕ} {ι : Type} {g : ι → Fin m} {α : Fin m → ℂ}

/-- A polynomial in the variables `g` vanishes at `α` only when it is `0`, when the values of
those variables are algebraically independent. -/
theorem eq_zero_of_aeval_supported (hg : Function.Injective g)
    (hai : AlgebraicIndependent ℚ (α ∘ g)) {P : MvPolynomial (Fin m) ℤ}
    (hP : P ∈ MvPolynomial.supported ℤ (Set.range g)) (h : MvPolynomial.aeval α P = 0) :
    P = 0 := by
  obtain ⟨P', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P g hg
    (MvPolynomial.mem_supported.mp hP)
  rw [MvPolynomial.aeval_rename] at h
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) P' = 0 :=
    hai (by rw [MvPolynomial.aeval_map_algebraMap ℚ, h, map_zero])
  have : P' = 0 := MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero])
  rw [this, map_zero]

/-- The value of a polynomial in the variables `g` lies in the field that their values
generate. -/
theorem aeval_mem_adjoin (hg : Function.Injective g) {P : MvPolynomial (Fin m) ℤ}
    (hP : P ∈ MvPolynomial.supported ℤ (Set.range g)) :
    MvPolynomial.aeval α P ∈ IntermediateField.adjoin ℚ (Set.range (α ∘ g)) := by
  obtain ⟨P', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P g hg
    (MvPolynomial.mem_supported.mp hP)
  rw [MvPolynomial.aeval_rename, ← MvPolynomial.aeval_map_algebraMap ℚ]
  refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

/-- **Values below.** A fraction of polynomials in the variables `g` has a value at `α`, in the
field of the values of `g`, when those are algebraically independent. -/
theorem Below.hasValue (hg : Function.Injective g) (hai : AlgebraicIndependent ℚ (α ∘ g))
    {x : K m} (hx : Below (Set.range g) x) :
    ∃ c ∈ IntermediateField.adjoin ℚ (Set.range (α ∘ g)), HasValue α x c := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  have hq : MvPolynomial.aeval α Q ≠ 0 := fun h => hQ0 (eq_zero_of_aeval_supported hg hai hQ h)
  exact ⟨_, div_mem (aeval_mem_adjoin hg hP) (aeval_mem_adjoin hg hQ),
    (hasValue_polyK α P).div (hasValue_polyK α Q) hq⟩

/-- Among those fractions, only `0` has the value `0`. -/
theorem Below.eq_zero (hg : Function.Injective g) (hai : AlgebraicIndependent ℚ (α ∘ g))
    {x : K m} (hx : Below (Set.range g) x) (h0 : HasValue α x 0) : x = 0 := by
  obtain ⟨P, Q, hP, hQ, hQ0, rfl⟩ := hx
  have hq : MvPolynomial.aeval α Q ≠ 0 := fun h => hQ0 (eq_zero_of_aeval_supported hg hai hQ h)
  have h := ((hasValue_polyK α P).div (hasValue_polyK α Q) hq).unique h0
  rw [div_eq_zero_iff, or_iff_left hq] at h
  rw [eq_zero_of_aeval_supported hg hai hP h, map_zero, zero_div]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Finitely many complex numbers are algebraically independent over `ℚ` when the field they
generate has transcendence degree at least their number. -/
theorem algebraicIndependent_of_le_trdeg {ι : Type} [Finite ι] (x : ι → ℂ)
    (h : Cardinal.mk ι ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  set B := Algebra.adjoin ℚ (Set.range x)
  have htr : Algebra.trdeg ℚ B = Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) := by
    have := trdeg_add_eq ℚ B (A := IntermediateField.adjoin ℚ (Set.range x))
    rwa [show Algebra.trdeg B (IntermediateField.adjoin ℚ (Set.range x)) = 0 from trdeg_eq_zero,
      add_zero] at this
  let y : ι → B := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hy : Algebra.adjoin ℚ (Set.range y) = ⊤ := by
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin ℚ (Set.range y) := hy ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨b, hb⟩ : Algebra.adjoin ℚ (Set.range y))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y
    (h.trans htr.ge)
  exact hb.1.map' (f := B.val) Subtype.val_injective

open MvPolynomial in
/-- Complex numbers multiplied by nonzero algebraic numbers stay algebraically independent over
`ℚ`: they are so over the algebraic closure of `ℚ` in `ℂ`, where the multiplication is an
automorphism of the polynomials. -/
theorem algebraicIndependent_of_mul {ι : Type} {v w c : ι → ℂ}
    (hc : ∀ t, IsAlgebraic ℚ (c t)) (hc0 : ∀ t, c t ≠ 0) (hv : ∀ t, v t = c t * w t)
    (hw : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v := by
  let Q := algebraicClosure ℚ ℂ
  let c' : ι → Q := fun t => ⟨c t, mem_algebraicClosure_iff.mpr (hc t)⟩
  have hc0' : ∀ t, c' t ≠ 0 := fun t h => hc0 t (congrArg Subtype.val h)
  let φ : MvPolynomial ι Q →ₐ[Q] MvPolynomial ι Q := aeval fun t => C (c' t) * X t
  let ψ : MvPolynomial ι Q →ₐ[Q] MvPolynomial ι Q := aeval fun t => C (c' t)⁻¹ * X t
  have hψφ : ψ.comp φ = AlgHom.id Q _ := by
    apply MvPolynomial.algHom_ext
    intro t
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0' t), C_1, one_mul]
  have hφ : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun p => by
    rw [← AlgHom.comp_apply, hψφ, AlgHom.id_apply]
  have hcomp : (aeval v : MvPolynomial ι Q →ₐ[Q] ℂ) = (aeval w).comp φ := by
    apply MvPolynomial.algHom_ext
    intro t
    simp [φ, hv t, c']
  have hQ : AlgebraicIndependent Q v := by
    show Function.Injective (aeval v : MvPolynomial ι Q →ₐ[Q] ℂ)
    rw [hcomp, AlgHom.coe_comp]
    exact Function.Injective.comp hw.algebraicClosure hφ
  exact hQ.restrictScalars (algebraMap ℚ Q).injective

end Values

section Checks

variable {m : ℕ}

theorem sum_zipWith_ofFn {F : Type} [Field F] :
    ∀ (zs : List F) (c : Fin zs.length → ℚ),
      (List.zipWith (fun (a : ℚ) (w : F) => (a : F) * w) (List.ofFn c) zs).sum =
        ∑ t, (c t : F) * zs[t]
  | [], _ => by simp
  | w :: zs, c => by
    have h := sum_zipWith_ofFn zs fun t => c t.succ
    simp only [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, h]
    exact (Fin.sum_univ_succ (fun t : Fin (zs.length + 1) => (c t : F) * (w :: zs)[t])).symm

/-- A row of `rowsK`, read in `ℚ` through `K 0`, is its row over `ℚ`. -/
theorem listDot_rowsK {rows : List (List ℚ)} {row : List (K 0)} (h : row ∈ rowsK rows)
    (xs : List ℚ) :
    let _ : Algebra (K 0) ℚ := K.toRatHom.toAlgebra
    ∃ r ∈ rows, listDot (row.map (algebraMap (K 0) ℚ)) xs = rowValue r xs := by
  intro _
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  refine ⟨r, hr, ?_⟩
  rw [List.map_map]
  have : (algebraMap (K 0) ℚ ∘ (Rat.cast : ℚ → K 0)) = id := funext fun q => by
    change K.toRatHom (q : K 0) = q
    exact map_ratCast K.toRatHom q
  rw [this, List.map_id]
  rfl

/-- **The span check.** When `outsideSpan z zs` holds, `z` is not a rational combination of
`zs` in `K`: such a combination would satisfy the rows, which have no solution. -/
theorem outsideSpan_spec {z : K m} {zs : List (K m)} (h : outsideSpan z zs = true)
    (c : Fin zs.length → ℚ) : z ≠ ∑ t, (c t : K m) * zs[t] := by
  intro hz
  let _ : Algebra (K 0) ℚ := K.toRatHom.toAlgebra
  have hnone : solveRows (nc := 0) (rowsK (ratRows (z :: zs))) (zs.length + 1)
      [1] = none := by
    simpa [outsideSpan] using h
  let xs : List ℚ := 1 :: List.ofFn fun t => -c t
  obtain ⟨row, hrow, hne⟩ := solveRows_none ℚ hnone (by simp) xs (by simp [xs]) (by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    simp [xs])
  obtain ⟨r, hr, hdot⟩ := listDot_rowsK hrow xs
  apply hne
  rw [hdot]
  refine (ratRows_iff_field (RingHom.id (K m)) (fun _ _ h => h) (z :: zs) xs (by simp [xs])).mpr
    ?_ r hr
  have e := sum_zipWith_ofFn zs fun t => -c t
  simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at e
  simp only [xs, List.zipWith_cons_cons, List.sum_cons, RingHom.id_apply, Rat.cast_one, one_mul,
    e, ← hz, add_neg_cancel]

theorem sum_zipWith_ofFn_map {F : Type} [Field F] (f : F → F) :
    ∀ (es : List F) (c : Fin es.length → ℚ),
      (List.zipWith (fun (a : ℚ) (w : F) => (a : F) * w) (List.ofFn c) (es.map f)).sum =
        ∑ t, (c t : F) * f es[t]
  | [], _ => by simp
  | w :: es, c => by
    have h := sum_zipWith_ofFn_map f es fun t => c t.succ
    simp only [List.ofFn_succ, List.map_cons, List.zipWith_cons_cons, List.sum_cons, h]
    exact (Fin.sum_univ_succ (fun t : Fin (es.length + 1) => (c t : F) * f (w :: es)[t])).symm

section LogDer

variable {F : Type} [Field F] (D : Derivation ℤ F F)

/-- A derivation over `ℤ` is `0` on the rationals. -/
theorem der_ratCast [CharZero F] (q : ℚ) : D (q : F) = 0 := by
  have hden : (q.den : F) ≠ 0 := by exact_mod_cast q.den_nz
  have h : (q : F) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg D h
  rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast, smul_zero, zero_add,
    smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

theorem logDer_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem logDer_inv {x : F} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem logDer_pow {x : F} (hx : x ≠ 0) : ∀ n : ℕ, D (x ^ n) / x ^ n = n * (D x / x)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, logDer_mul D (pow_ne_zero n hx) hx, logDer_pow hx n]
    push_cast
    ring

theorem logDer_zpow {x : F} (hx : x ≠ 0) : ∀ k : ℤ, D (x ^ k) / x ^ k = k * (D x / x)
  | (n : ℕ) => by rw [zpow_natCast, logDer_pow D hx n]; push_cast; ring
  | .negSucc n => by
    rw [zpow_negSucc, logDer_inv D (pow_ne_zero _ hx), logDer_pow D hx]
    push_cast
    ring

theorem logDer_prod : ∀ {n : ℕ} (e : Fin n → F), (∀ t, e t ≠ 0) → ∀ k : Fin n → ℤ,
    D (∏ t, e t ^ k t) / ∏ t, e t ^ k t = ∑ t, (k t : F) * (D (e t) / e t)
  | 0, _, _, _ => by simp
  | n + 1, e, he, k => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, logDer_mul D (zpow_ne_zero _ (he 0))
      (Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (he t.succ)),
      logDer_zpow D (he 0), logDer_prod (fun t => e t.succ) (fun t => he t.succ)]

end LogDer

/-- **The power check.** When `noPowerRelation c es` holds, no power `c^M` with `M ≥ 1` is a
rational times integer powers of the nonzero `es`: its logarithmic derivative in each atom
would be a rational combination of theirs, which the rows rule out. -/
theorem noPowerRelation_spec {c : K m} {es : List (K m)} (h : noPowerRelation c es = true)
    (hc : c ≠ 0) (hes : ∀ t : Fin es.length, es[t] ≠ 0) {M : ℕ} (hM : 0 < M) (r : ℚ)
    (k : Fin es.length → ℤ) : c ^ M ≠ (r : K m) * ∏ t, es[t] ^ k t := by
  intro hrel
  let _ : Algebra (K 0) ℚ := K.toRatHom.toAlgebra
  have hnone : solveRows (nc := 0) (rowsK (logDerRows (c :: es))) (es.length + 1) [1] = none := by
    simpa [noPowerRelation] using h
  let xs : List ℚ := 1 :: List.ofFn fun t => -(k t : ℚ) / M
  obtain ⟨row, hrow, hne⟩ := solveRows_none ℚ hnone (by simp) xs (by simp [xs]) (by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    simp [xs])
  obtain ⟨r', hr', hdot⟩ := listDot_rowsK hrow xs
  apply hne
  rw [hdot]
  obtain ⟨t', -, hrt⟩ := List.mem_flatMap.mp hr'
  refine (ratRows_iff_field (RingHom.id (K m)) (fun _ _ h => h) _ xs (by simp [xs])).mpr ?_ r' hrt
  let D := K.derivation (ng := m) fun i : Fin m => if i = t' then (1 : K m) else 0
  have hpk : ∀ v, partialK t' v = D v := fun v => rfl
  have hP : ∏ t, es[t] ^ k t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (hes t)
  have hr0 : (r : K m) ≠ 0 := fun h0 => pow_ne_zero M hc (by rw [hrel, h0, zero_mul])
  have key : (M : K m) * (D c / c) = ∑ t, (k t : K m) * (D es[t] / es[t]) := by
    have h1 := congrArg (fun y => D y / y) hrel
    rw [logDer_pow D hc M, logDer_mul D hr0 hP, logDer_prod D (fun t => es[t]) hes k,
      der_ratCast, zero_div, zero_add] at h1
    exact h1
  have e := sum_zipWith_ofFn_map (fun v => partialK t' v / v) es fun t => -(k t : ℚ) / M
  simp only [hpk] at e
  have hM' : (M : K m) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [xs, List.map_cons, List.zipWith_cons_cons, List.sum_cons, RingHom.id_apply,
    Rat.cast_one, one_mul, hpk, e]
  have e2 : ∑ t, (((-(k t : ℚ) / M) : ℚ) : K m) * (D es[t] / es[t]) =
      -(1 / (M : K m)) * ∑ t, (k t : K m) * (D es[t] / es[t]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    ring
  rw [e2, ← key]
  field_simp
  ring

end Checks

section Primes

theorem padicValRat_prod_zpow {ℓ : ℕ} [Fact ℓ.Prime] : ∀ {n : ℕ} (ρ : Fin n → ℚ),
    (∀ u, ρ u ≠ 0) → ∀ k : Fin n → ℤ,
      padicValRat ℓ (∏ u, ρ u ^ k u) = ∑ u, k u * padicValRat ℓ (ρ u)
  | 0, _, _, _ => by simp
  | n + 1, ρ, hρ, k => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, padicValRat.mul (zpow_ne_zero _ (hρ 0))
      (Finset.prod_ne_zero_iff.mpr fun u _ => zpow_ne_zero _ (hρ u.succ)), padicValRat.zpow,
      padicValRat_prod_zpow (fun u => ρ u.succ) (fun u => hρ u.succ)]

theorem padicValRat_nat_eq_zero {ℓ q : ℕ} (h : ¬ ℓ ∣ q) : padicValRat ℓ q = 0 := by
  rw [padicValRat.of_nat, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr h))]
  rfl

theorem padicValRat_nat_pos {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p ≠ 0) (h : ℓ ∣ p) :
    0 < padicValRat ℓ p := by
  rw [padicValRat.of_nat]
  have : multiplicity ℓ p ≠ 0 := fun h0 => by
    rcases Nat.multiplicity_eq_zero_iff.mp h0 with h1 | h1 | h1
    · exact hℓ.one_lt.ne' h1
    · exact hp h1
    · exact h1 h
  exact_mod_cast Nat.pos_of_ne_zero this

/-- A prime that divides `q` divides no natural coprime to `q`. -/
theorem not_dvd_of_coprime {ℓ q q' : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ q) (hc : Nat.Coprime q q') :
    ¬ ℓ ∣ q' := fun h' =>
  hℓ.one_lt.ne' (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd h h'))

theorem ne_zero_of_two_le_ratSupp {q : ℚ} (h : 2 ≤ ratSupp q) : q ≠ 0 := by
  rintro rfl
  simp [ratSupp] at h

theorem padicValRat_rat_eq_zero {ℓ : ℕ} {q : ℚ} (h : ¬ ℓ ∣ ratSupp q) : padicValRat ℓ q = 0 := by
  have hn : ¬ ℓ ∣ q.num.natAbs := fun h' => h (dvd_mul_of_dvd_left h' _)
  have hd : ¬ ℓ ∣ q.den := fun h' => h (dvd_mul_of_dvd_right h' _)
  rw [padicValRat_def, padicValInt, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hn)),
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hd))]
  rfl

theorem padicValRat_rat_ne_zero {ℓ : ℕ} (hℓ : ℓ.Prime) {q : ℚ} (hq : q ≠ 0)
    (h : ℓ ∣ ratSupp q) : padicValRat ℓ q ≠ 0 := by
  have hpos : ∀ n : ℕ, n ≠ 0 → ℓ ∣ n → multiplicity ℓ n ≠ 0 := fun n hn hdn h0 => by
    rcases Nat.multiplicity_eq_zero_iff.mp h0 with h1 | h1 | h1
    · exact hℓ.one_lt.ne' h1
    · exact hn h1
    · exact h1 hdn
  rw [padicValRat_def, padicValInt]
  rcases (Nat.Prime.dvd_mul hℓ).mp h with hn | hd
  · have hd' : ¬ ℓ ∣ q.den := fun hd =>
      hℓ.one_lt.ne' (Nat.eq_one_of_dvd_one (q.reduced ▸ Nat.dvd_gcd hn hd))
    have h1 := hpos _ (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) hn
    rw [Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hd'))]
    omega
  · have hn' : ¬ ℓ ∣ q.num.natAbs := fun hn =>
      hℓ.one_lt.ne' (Nat.eq_one_of_dvd_one (q.reduced ▸ Nat.dvd_gcd hn hd))
    have h1 := hpos _ q.den_nz hd
    rw [Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hn'))]
    omega

end Primes

section Schanuel

/-- The kind of a graded atom in the induction. -/
inductive AtomKind
  /-- `e^{1/L}` or `exp b`: the atom is `e^z`. -/
  | exp
  /-- `log b`: the atom is `z`, with `e^z` written in the earlier atoms. -/
  | log
  /-- `log p`, or a free constant with a rational `e^z`: the atom is `z`, with `e^z = q`. -/
  | rat (q : ℚ)
  /-- `iπ`: the atom is `z`, with `e^z = −1`. -/
  | iPi

/-- `e^z` of a kind with a rational `e^z`, and `1` for the others. -/
def AtomKind.ratE : AtomKind → ℚ
  | .rat q => q
  | .iPi => -1
  | _ => 1

theorem AtomKind.padicValRat_ratE {ℓ : ℕ} [Fact ℓ.Prime] (κ : AtomKind)
    (h : ∀ q, κ = .rat q → ¬ ℓ ∣ ratSupp q) : padicValRat ℓ κ.ratE = 0 := by
  cases κ with
  | exp => simp [AtomKind.ratE]
  | log => simp [AtomKind.ratE]
  | rat q => exact padicValRat_rat_eq_zero (h q rfl)
  | iPi => simp [AtomKind.ratE]

variable {m n : ℕ}

/-- The positions before `t`. -/
abbrev before (t : Fin n) : Fin t → Fin n := Fin.castLE t.isLt.le

/-- What the checks give for the graded atoms, at the values `α` of the atoms: the atom at
position `t` is the atom `g t`, with `az t` its atom of the check and `ζ t` the value of its `z`.
An exponential has `e^z` its own variable and `z` written in the atoms before it; the others have
`z` a rational multiple of their own variable and `e^z` written in the atoms before them, or
rational. The checks rule out a rational relation of the `z` of an exponential and a power
relation of `e^z`; the rational `e^z` have coprime supports, and `iπ` occurs once. -/
structure SchanuelFacts (α : Fin m → ℂ) (g : Fin n → Fin m) (az : Fin n → AtomZ m)
    (ζ : Fin n → ℂ) (kind : Fin n → AtomKind) : Prop where
  z : ∀ t, HasValue α (az t).z (ζ t)
  ez : ∀ t, HasValue α (az t).ez (Complex.exp (ζ t))
  ezGen : ∀ t, kind t = .exp → (az t).ez = K.gen (g t)
  zGen : ∀ t, kind t ≠ .exp → ∃ r : ℚ, (az t).z = (r : K m) * K.gen (g t)
  zBelow : ∀ t, kind t = .exp → Below (Set.range (g ∘ before t)) (az t).z
  ezBelow : ∀ t, kind t = .log → Below (Set.range (g ∘ before t)) (az t).ez
  ezRat : ∀ t q, kind t = .rat q → (az t).ez = (q : K m)
  ezIPi : ∀ t, kind t = .iPi → (az t).ez = -1
  lin : ∀ t, kind t = .exp → ∀ c : Fin t → ℚ,
    (az t).z ≠ ∑ u, (c u : K m) * (az (before t u)).z
  mul : ∀ t, (kind t = .exp ∨ kind t = .log) → ∀ M, 0 < M → ∀ (r : ℚ) (ks : Fin t → ℤ),
    (az t).ez ^ M ≠ (r : K m) * ∏ u, (az (before t u)).ez ^ ks u
  rat : ∀ t q, kind t = .rat q → 2 ≤ ratSupp q ∧
    ∀ u q', kind (before t u) = .rat q' → Nat.Coprime (ratSupp q) (ratSupp q')
  iPi : ∀ t, kind t = .iPi → ζ t ≠ 0 ∧ ∀ u, kind (before t u) ≠ .iPi

theorem HasValue.prod {v : Fin m → ℂ} {ι : Type} (s : Finset ι) {f : ι → K m} {g : ι → ℂ}
    (h : ∀ i ∈ s, HasValue v (f i) (g i)) : HasValue v (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValue_one (alphaAt_none _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A common denominator `D` of rationals `c u`, with the integers `D · c u`. -/
theorem exists_common_den {k : ℕ} (c : Fin k → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ kn : Fin k → ℤ, ∀ u, (kn u : ℚ) = c u * D := by
  refine ⟨∏ u, (c u).den, Finset.prod_pos fun u _ => (c u).den_pos,
    fun u => (c u).num * ((∏ w, (c w).den) / (c u).den : ℕ), fun u => ?_⟩
  obtain ⟨e, he⟩ : (c u).den ∣ ∏ w, (c w).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
  simp only [he, Nat.mul_div_cancel_left e (c u).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (c u)]
  ring

namespace SchanuelFacts

variable {α : Fin m → ℂ} {g : Fin n → Fin m} {az : Fin n → AtomZ m} {ζ : Fin n → ℂ}
  {kind : Fin n → AtomKind}

theorem ez_ne_zero (hf : SchanuelFacts α g az ζ kind) (t : Fin n) : (az t).ez ≠ 0 := fun h0 =>
  Complex.exp_ne_zero _ ((hf.ez t).unique (by rw [h0]; exact hasValue_zero (alphaAt_none _)))

theorem ratE_ne_zero (hf : SchanuelFacts α g az ζ kind) (t : Fin n) : (kind t).ratE ≠ 0 := by
  cases hk : kind t with
  | exp => simp [AtomKind.ratE]
  | log => simp [AtomKind.ratE]
  | rat q => exact ne_zero_of_two_le_ratSupp (hf.rat t q hk).1
  | iPi => simp [AtomKind.ratE]

theorem ez_ratE (hf : SchanuelFacts α g az ζ kind) (t : Fin n) (h : kind t ≠ .exp)
    (h' : kind t ≠ .log) : (az t).ez = ((kind t).ratE : K m) := by
  cases hk : kind t with
  | exp => exact absurd hk h
  | log => exact absurd hk h'
  | rat q => rw [hf.ezRat t q hk]; simp [AtomKind.ratE]
  | iPi => rw [hf.ezIPi t hk]; simp [AtomKind.ratE]

/-- **Power relations.** A product of integer powers of the `e^z` of the first `k` graded atoms
that is rational has exponent `0` on each exponential and logarithm: the last such factor would
be a power relation that its check rules out. -/
theorem mulIndep (hf : SchanuelFacts α g az ζ kind) : ∀ (k : ℕ) (hk : k ≤ n) (ks : Fin k → ℤ)
    (r : ℚ), ∏ u, (az (Fin.castLE hk u)).ez ^ ks u = (r : K m) →
      ∀ u, (kind (Fin.castLE hk u) = .exp ∨ kind (Fin.castLE hk u) = .log) → ks u = 0
  | 0, _, _, _, _, u, _ => u.elim0
  | k + 1, hk, ks, r, h, u, hu => by
    let t : Fin n := ⟨k, hk⟩
    have hc : ∀ v : Fin k, Fin.castLE hk (Fin.castSucc v) = before t v := fun v => Fin.ext rfl
    have hl : Fin.castLE hk (Fin.last k) = t := Fin.ext rfl
    rw [Fin.prod_univ_castSucc] at h
    simp only [hc, hl] at h
    have hP : ∏ v : Fin k, (az (before t v)).ez ^ ks (Fin.castSucc v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hf.ez_ne_zero _)
    have het := hf.ez_ne_zero t
    have ha : (kind t = .exp ∨ kind t = .log) → ks (Fin.last k) = 0 := by
      intro hkt
      by_contra ha
      have hr : (r : K m) ≠ 0 := by rw [← h]; exact mul_ne_zero hP (zpow_ne_zero _ het)
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · apply hf.mul t hkt (-(ks (Fin.last k))).toNat (by omega) r⁻¹
          fun v => ks (Fin.castSucc v)
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), Rat.cast_inv, ← h, zpow_neg, mul_inv,
          mul_right_comm, inv_mul_cancel₀ hP, one_mul]
      · apply hf.mul t hkt (ks (Fin.last k)).toNat (by omega) r fun v => -ks (Fin.castSucc v)
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← h]
        simp only [zpow_neg, Finset.prod_inv_distrib]
        rw [mul_right_comm, mul_inv_cancel₀ hP, one_mul]
    have hPr : ∃ r' : ℚ, ∏ v : Fin k, (az (before t v)).ez ^ ks (Fin.castSucc v) = r' := by
      by_cases hkt : kind t = .exp ∨ kind t = .log
      · refine ⟨r, ?_⟩
        rw [← h, ha hkt, zpow_zero, mul_one]
      · simp only [not_or] at hkt
        refine ⟨r / (kind t).ratE ^ ks (Fin.last k), ?_⟩
        rw [hf.ez_ratE t hkt.1 hkt.2] at h
        have hq : (((kind t).ratE : ℚ) : K m) ≠ 0 := by exact_mod_cast hf.ratE_ne_zero t
        push_cast
        rw [← h]
        field_simp
    obtain ⟨r', hr'⟩ := hPr
    have ih := mulIndep hf k (Nat.le_of_succ_le hk) (fun v => ks (Fin.castSucc v)) r' hr'
    induction u using Fin.lastCases with
    | last => exact ha (by rwa [hl] at hu)
    | cast v => exact ih v (by rwa [hc] at hu)

theorem range_before_subset (g : Fin n → Fin m) {k : ℕ} (hk : k ≤ n) {w : Fin n}
    (hw : w.val ≤ k) : Set.range (g ∘ before w) ⊆ Set.range (g ∘ Fin.castLE hk) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v, lt_of_lt_of_le v.isLt hw⟩, rfl⟩

theorem zBelow_le (hf : SchanuelFacts α g az ζ kind) {k : ℕ} (hk : k ≤ n) {w : Fin n}
    (hw : w.val ≤ k) (hkw : kind w = .exp) :
    Below (Set.range (g ∘ Fin.castLE hk)) (az w).z :=
  (hf.zBelow w hkw).mono (range_before_subset g hk hw)

theorem ezBelow_le (hf : SchanuelFacts α g az ζ kind) {k : ℕ} (hk : k ≤ n) {w : Fin n}
    (hw : w.val ≤ k) (hkw : kind w ≠ .exp) :
    Below (Set.range (g ∘ Fin.castLE hk)) (az w).ez := by
  cases hk' : kind w with
  | exp => exact absurd hk' hkw
  | log => exact (hf.ezBelow w hk').mono (range_before_subset g hk hw)
  | rat q => rw [hf.ezRat w q hk']; exact Below.ratCast q
  | iPi => rw [hf.ezIPi w hk']; exact_mod_cast Below.intCast (-1)

theorem z_below (hf : SchanuelFacts α g az ζ kind) {k : ℕ} (hk : k ≤ n) {w : Fin n}
    (hw : w.val < k) : Below (Set.range (g ∘ Fin.castLE hk)) (az w).z := by
  by_cases hkw : kind w = .exp
  · exact hf.zBelow_le hk hw.le hkw
  · obtain ⟨r, hr⟩ := hf.zGen w hkw
    rw [hr]
    exact (Below.ratCast r).mul (Below.gen ⟨⟨w, hw⟩, rfl⟩)

theorem ez_below (hf : SchanuelFacts α g az ζ kind) {k : ℕ} (hk : k ≤ n) {w : Fin n}
    (hw : w.val < k) : Below (Set.range (g ∘ Fin.castLE hk)) (az w).ez := by
  by_cases hkw : kind w = .exp
  · rw [hf.ezGen w hkw]
    exact Below.gen ⟨⟨w, hw⟩, rfl⟩
  · exact hf.ezBelow_le hk hw.le hkw

/-- **The step of the `z`.** When the first `k` graded atoms are algebraically independent, the
`z` of the next one is not a rational combination of theirs: the relation of values is one in
`K`, of the `z` for an exponential and of the `e^z` for the others, which the checks rule out,
or for `log p` and `iπ` one between primes and `−1`. -/
theorem not_mem_span (hf : SchanuelFacts α g az ζ kind) (hg : Function.Injective g) (k : ℕ)
    (hk1 : k + 1 ≤ n) (hai : AlgebraicIndependent ℚ (α ∘ g ∘ Fin.castLE (Nat.le_of_succ_le hk1))) :
    ζ ⟨k, hk1⟩ ∉ Submodule.span ℚ (Set.range (ζ ∘ Fin.castLE (Nat.le_of_succ_le hk1))) := by
  have hk := Nat.le_of_succ_le hk1
  let t : Fin n := ⟨k, hk1⟩
  have hg' : Function.Injective (g ∘ Fin.castLE hk) := hg.comp (Fin.castLE_injective hk)
  have hai' : AlgebraicIndependent ℚ (α ∘ (g ∘ Fin.castLE hk)) := hai
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  simp only [Function.comp_apply, Rat.smul_def] at hc
  obtain ⟨D, hD, kn, hkn⟩ := exists_common_den c
  have hrelD : (D : ℂ) * ζ t = ∑ u, (kn u : ℂ) * ζ (before t u) := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : (kn u : ℂ) = (c u : ℂ) * D := by exact_mod_cast hkn u
    rw [this]
    ring
  by_cases hkt : kind t = .exp
  · apply hf.lin t hkt c
    have hx : Below (Set.range (g ∘ Fin.castLE hk))
        ((az t).z - ∑ u, (c u : K m) * (az (before t u)).z) :=
      (hf.zBelow_le hk le_rfl hkt).sub
        (Below.sum _ fun u _ => (Below.ratCast (c u)).mul (hf.z_below hk u.isLt))
    have hv : HasValue α ((az t).z - ∑ u, (c u : K m) * (az (before t u)).z) 0 :=
      ((hf.z t).sub (HasValue.sum (alphaAt_none _) _ fun u _ =>
        (hasValue_ratCast (alphaAt_none _) (c u)).mul (hf.z (before t u)))).congr
          (by rw [← hc]; exact sub_self _)
    exact sub_eq_zero.mp (Below.eq_zero hg' hai' hx hv)
  · have hexp : Complex.exp (ζ t) ^ D = ∏ u, Complex.exp (ζ (before t u)) ^ kn u := by
      rw [← Complex.exp_nat_mul, hrelD, Complex.exp_sum]
      exact Finset.prod_congr rfl fun u _ => Complex.exp_int_mul _ _
    have hx : Below (Set.range (g ∘ Fin.castLE hk))
        ((az t).ez ^ D - ∏ u, (az (before t u)).ez ^ kn u) :=
      ((hf.ezBelow_le hk le_rfl hkt).pow D).sub
        (Below.prod _ fun u _ => (hf.ez_below hk u.isLt).zpow (kn u))
    have hv : HasValue α ((az t).ez ^ D - ∏ u, (az (before t u)).ez ^ kn u) 0 :=
      (((hf.ez t).pow D).sub (HasValue.prod _ fun u _ => (hf.ez (before t u)).zpow (kn u)
        fun _ => Complex.exp_ne_zero _)).congr (by rw [hexp, sub_self])
    have hform : (az t).ez ^ D = ∏ u, (az (before t u)).ez ^ kn u :=
      sub_eq_zero.mp (Below.eq_zero hg' hai' hx hv)
    by_cases hlog : kind t = .log
    · exact hf.mul t (Or.inr hlog) D hD 1 kn (by rw [hform, Rat.cast_one, one_mul])
    -- a rational `e^z`: the product is rational, so only primes and `−1` remain
    have hz := hf.mulIndep k hk kn ((kind t).ratE ^ D) (by
      rw [Rat.cast_pow, ← hf.ez_ratE t hkt hlog, hform])
    have hprod : ∏ u, (az (before t u)).ez ^ kn u =
        ∏ u, (((kind (before t u)).ratE : ℚ) : K m) ^ kn u := by
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : kind (before t u) = .exp ∨ kind (before t u) = .log
      · rw [hz u hu, zpow_zero, zpow_zero]
      · simp only [not_or] at hu
        rw [hf.ez_ratE _ hu.1 hu.2]
    have hrat : (kind t).ratE ^ D = ∏ u, (kind (before t u)).ratE ^ kn u := by
      have h1 : (((kind t).ratE ^ D : ℚ) : K m) =
          ((∏ u, (kind (before t u)).ratE ^ kn u : ℚ) : K m) := by
        push_cast
        rw [← hf.ez_ratE t hkt hlog, hform, hprod]
      exact_mod_cast h1
    have hne := fun u => hf.ratE_ne_zero (before t u)
    cases hk' : kind t with
    | exp => exact hkt hk'
    | log => exact hlog hk'
    | rat q =>
      obtain ⟨hq2, hcop⟩ := hf.rat t q hk'
      obtain ⟨ℓ, hℓ, hℓq⟩ := Nat.exists_prime_and_dvd (show ratSupp q ≠ 1 by omega)
      have : Fact ℓ.Prime := ⟨hℓ⟩
      have hv := congrArg (padicValRat ℓ) hrat
      rw [padicValRat_prod_zpow _ hne] at hv
      have h0 : ∀ u, padicValRat ℓ (kind (before t u)).ratE = 0 := fun u =>
        AtomKind.padicValRat_ratE _ fun q' hq' => not_dvd_of_coprime hℓ hℓq (hcop u q' hq')
      simp only [h0, mul_zero, Finset.sum_const_zero] at hv
      rw [hk'] at hv
      simp only [AtomKind.ratE, padicValRat.pow] at hv
      have hne0 := padicValRat_rat_ne_zero hℓ (ne_zero_of_two_le_ratSupp hq2) hℓq
      rcases mul_eq_zero.mp hv with h | h
      · exact hD.ne' (by exact_mod_cast h)
      · exact hne0 h
    | iPi =>
      have hall : ∀ u, kn u = 0 := by
        intro u
        cases hku : kind (before t u) with
        | exp => exact hz u (Or.inl hku)
        | log => exact hz u (Or.inr hku)
        | iPi => exact absurd hku ((hf.iPi t hk').2 u)
        | rat q =>
          obtain ⟨hq2, hcopq⟩ := hf.rat (before t u) q hku
          obtain ⟨ℓ, hℓ, hℓq⟩ := Nat.exists_prime_and_dvd (show ratSupp q ≠ 1 by omega)
          have : Fact ℓ.Prime := ⟨hℓ⟩
          have hcop2 : ∀ w q', w ≠ u → kind (before t w) = .rat q' →
              Nat.Coprime (ratSupp q) (ratSupp q') := by
            intro w q' hwu hw
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hwu) with hlt | hlt
            · exact hcopq ⟨w, hlt⟩ q' hw
            · exact ((hf.rat (before t w) q' hw).2 ⟨u, hlt⟩ q hku).symm
          have hv := congrArg (padicValRat ℓ) hrat
          rw [padicValRat_prod_zpow _ hne, Finset.sum_eq_single u (fun w _ hwu => by
            rw [AtomKind.padicValRat_ratE _ fun q' hq' =>
              not_dvd_of_coprime hℓ hℓq (hcop2 w q' hwu hq'), mul_zero])
            (by simp)] at hv
          simp only [hk', hku, AtomKind.ratE, padicValRat.pow, padicValRat.neg,
            padicValRat.one, mul_zero] at hv
          have hne0 := padicValRat_rat_ne_zero hℓ (ne_zero_of_two_le_ratSupp hq2) hℓq
          rcases mul_eq_zero.mp hv.symm with h | h
          · exact_mod_cast h
          · exact absurd h hne0
      have h0 : (D : ℂ) * ζ t = 0 := by
        rw [hrelD]
        simp [hall]
      exact (hf.iPi t hk').1 ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hD.ne'))

/-- **The field of the step.** `ℚ(z, e^z)` of the first `k + 1` graded atoms lies in the field of
their values, when the first `k` are algebraically independent. -/
theorem adjoin_le (hf : SchanuelFacts α g az ζ kind) (hg : Function.Injective g) (k : ℕ)
    (hk1 : k + 1 ≤ n) (hai : AlgebraicIndependent ℚ (α ∘ g ∘ Fin.castLE (Nat.le_of_succ_le hk1))) :
    IntermediateField.adjoin ℚ (Set.range (ζ ∘ Fin.castLE hk1) ∪
      Set.range (Complex.exp ∘ ζ ∘ Fin.castLE hk1)) ≤
        IntermediateField.adjoin ℚ (Set.range (α ∘ g ∘ Fin.castLE hk1)) := by
  have hk := Nat.le_of_succ_le hk1
  have hg' : Function.Injective (g ∘ Fin.castLE hk) := hg.comp (Fin.castLE_injective hk)
  have hai' : AlgebraicIndependent ℚ (α ∘ (g ∘ Fin.castLE hk)) := hai
  have hFk : IntermediateField.adjoin ℚ (Set.range (α ∘ (g ∘ Fin.castLE hk))) ≤
      IntermediateField.adjoin ℚ (Set.range (α ∘ g ∘ Fin.castLE hk1)) :=
    IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨u, rfl⟩
      exact ⟨Fin.castSucc u, rfl⟩)
  have hval : ∀ {y : K m} {c : ℂ}, Below (Set.range (g ∘ Fin.castLE hk)) y → HasValue α y c →
      c ∈ IntermediateField.adjoin ℚ (Set.range (α ∘ g ∘ Fin.castLE hk1)) := by
    intro y c hy hc
    obtain ⟨c', hc', hv⟩ := Below.hasValue hg' hai' hy
    rw [hc.unique hv]
    exact hFk hc'
  have hgen : ∀ w : Fin (k + 1), α (g (Fin.castLE hk1 w)) ∈
      IntermediateField.adjoin ℚ (Set.range (α ∘ g ∘ Fin.castLE hk1)) := fun w =>
    IntermediateField.subset_adjoin _ _ ⟨w, rfl⟩
  rw [IntermediateField.adjoin_le_iff]
  rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
  · have hw : (Fin.castLE hk1 w).val ≤ k := Nat.lt_succ_iff.mp w.isLt
    by_cases hkw : kind (Fin.castLE hk1 w) = .exp
    · exact hval (hf.zBelow_le hk hw hkw) (hf.z _)
    · have h1 := hf.z (Fin.castLE hk1 w)
      obtain ⟨r, hr⟩ := hf.zGen _ hkw
      rw [hr] at h1
      simp only [Function.comp_apply]
      rw [h1.unique ((hasValue_ratCast (alphaAt_none _) r).mul (hasValue_gen (alphaAt_none _) _))]
      exact mul_mem (SubfieldClass.ratCast_mem _ r) (hgen w)
  · have hw : (Fin.castLE hk1 w).val ≤ k := Nat.lt_succ_iff.mp w.isLt
    by_cases hkw : kind (Fin.castLE hk1 w) = .exp
    · have h1 := hf.ez (Fin.castLE hk1 w)
      rw [hf.ezGen _ hkw] at h1
      simp only [Function.comp_apply]
      rw [h1.unique (hasValue_gen (alphaAt_none _) _)]
      exact hgen w
    · exact hval (hf.ezBelow_le hk hw hkw) (hf.ez _)

/-- **Schanuel's conjecture gives the independence of the graded atoms**, by induction over
them: the `z` of the first `k + 1` are linearly independent over `ℚ` (`not_mem_span`), so
`ℚ(z, e^z)`, inside the field of their values (`adjoin_le`), has transcendence degree at least
`k + 1`, and their values are algebraically independent. -/
theorem algebraicIndependent (hf : SchanuelFacts α g az ζ kind) (hS : SchanuelConjecture)
    (hg : Function.Injective g) : AlgebraicIndependent ℚ (α ∘ g) := by
  have key : ∀ k (hk : k ≤ n), AlgebraicIndependent ℚ (α ∘ g ∘ Fin.castLE hk) ∧
      LinearIndependent ℚ (ζ ∘ Fin.castLE hk) := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨algebraicIndependent_empty_type, linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hai, hli⟩ := ih (Nat.le_of_succ_le hk1)
      have hsnoc : ζ ∘ Fin.castLE hk1 =
          Fin.snoc (ζ ∘ Fin.castLE (Nat.le_of_succ_le hk1)) (ζ ⟨k, hk1⟩) := by
        funext w
        induction w using Fin.lastCases with
        | last => rw [Fin.snoc_last]; rfl
        | cast v => rw [Fin.snoc_castSucc]; rfl
      have hli' : LinearIndependent ℚ (ζ ∘ Fin.castLE hk1) := by
        rw [hsnoc]
        exact hli.finSnoc (hf.not_mem_span hg k hk1 hai)
      refine ⟨algebraicIndependent_of_le_trdeg _ ?_, hli'⟩
      have hle := hf.adjoin_le hg k hk1 hai
      exact (hS (Fin (k + 1)) (ζ ∘ Fin.castLE hk1) hli').trans
        (trdeg_le_of_injective (IntermediateField.inclusion hle)
          (IntermediateField.inclusion hle).injective)
  exact (key n le_rfl).1

end SchanuelFacts

end Schanuel

section Glue

/-- The kind of an atom in the induction. -/
def Atom.kind : Atom → AtomKind
  | .logOf _ => .log
  | .logPrime p => .rat p
  | .iPi | .pi => .iPi
  | _ => .exp

/-- The kind of the graded atom `i` with its atom `az` of the check: `Atom.kind`, and for a free
constant a rational `e^z`, or a logarithm. -/
def kindOf (st : ConstState) (i : Fin st.atoms.size) (az : AtomZ st.atoms.size) : AtomKind :=
  match st.atoms[i] with
  | .free _ => match freeRat az with
    | some q => .rat q
    | none => .log
  | a => a.kind

variable {L : ℕ} {st : ConstState} {i : ℕ} {a : Atom} {az : AtomZ st.atoms.size}

/-- `atomZ` makes the atom its own variable: `e^z` for an exponential, and `z`, with `e^z` the
argument of the logarithm, for the others. -/
theorem atomZ_gen (h : atomZ L st i a = some az) : ∃ hi : i < st.atoms.size,
    (a.kind = .exp → az.ez = K.gen ⟨i, hi⟩ ∧ az.isExp = true) ∧
      (a.kind ≠ .exp → az.z = K.gen ⟨i, hi⟩ ∧ a.toExpr = .log az.ezExpr ∧
        az.isExp = false) := by
  unfold atomZ at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gi, hgi, h⟩ := h
  simp only [constK] at hgi
  split at hgi
  · rename_i hi
    simp only [Option.some.injEq] at hgi
    subst hgi
    refine ⟨hi, ?_⟩
    cases a with
    | ePow L' => simp only [Option.some.injEq] at h; subst h; simp [Atom.kind]
    | logPrime p => simp only [Option.some.injEq] at h; subst h; simp [Atom.kind, Atom.toExpr]
    | iPi => simp only [Option.some.injEq] at h; subst h; simp [Atom.kind, Atom.toExpr]
    | expOf b =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c, -, z, -, rfl⟩ := h
      simp [Atom.kind]
    | logOf b =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c, -, w, -, rfl⟩ := h
      simp [Atom.kind, Atom.toExpr]
    | pi | I | root _ _ | free _ => simp at h
  · cases hgi

theorem atomZ_cases (h : atomZ L st i a = some az) :
    (∃ L', a = .ePow L' ∧ az.z = ((1 / (L' : ℚ) : ℚ) : K st.atoms.size)) ∨
    (∃ b c, a = .expOf b ∧ argIn L st b = some c ∧ constK st.atoms.size c = some az.z) ∨
    (∃ b c, a = .logOf b ∧ argIn L st b = some c ∧ constK st.atoms.size c = some az.ez) ∨
    (∃ p, a = .logPrime p ∧ az.ez = (p : K st.atoms.size)) ∨
    (a = .iPi ∧ az.ez = -1 ∧ az.zExpr = Atom.iPi.toExpr) := by
  unfold atomZ at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gi, -, h⟩ := h
  cases a with
  | ePow L' =>
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inl ⟨L', rfl, rfl⟩
  | logPrime p =>
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl, rfl⟩)))
  | iPi =>
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  | expOf b =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, z, hz, rfl⟩ := h
    exact Or.inr (Or.inl ⟨b, c, rfl, hc, hz⟩)
  | logOf b =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, hc, w, hw, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨b, c, rfl, hc, hw⟩))
  | pi | I | root _ _ | free _ => simp at h

/-- A constant written in the atoms of `l` is a fraction of polynomials in them. -/
theorem constK_below {m : ℕ} {S : Set (Fin m)} {l : List ℕ}
    (hl : ∀ i (hi : i < m), i ∈ l → (⟨i, hi⟩ : Fin m) ∈ S) :
    ∀ (c : Expr) {k : K m}, constK m c = some k → c.atomsIn l = true → Below S k
  | .num n, k, h, _ => by
    simp only [constK, Option.some.injEq] at h
    subst h
    exact_mod_cast Below.intCast (S := S) (n : ℤ)
  | .atom i, k, h, hc => by
    simp only [constK] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      exact Below.gen (hl i hi (by simpa [Expr.atomsIn] using hc))
    · cases h
  | .add a b, k, h, hc => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := h
    simp only [Expr.atomsIn, Bool.and_eq_true] at hc
    exact (constK_below hl a hka hc.1).add (constK_below hl b hkb hc.2)
  | .mul a b, k, h, hc => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := h
    simp only [Expr.atomsIn, Bool.and_eq_true] at hc
    exact (constK_below hl a hka hc.1).mul (constK_below hl b hkb hc.2)
  | .neg a, k, h, hc => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ka, hka, rfl⟩ := h
    exact (constK_below hl a hka (by simpa [Expr.atomsIn] using hc)).neg
  | .inv a, k, h, hc => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, hka, h⟩ := h
    split at h
    · cases h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact (constK_below hl a hka (by simpa [Expr.atomsIn] using hc)).inv
  | .pow a j, k, h, hc => by
    simp only [constK, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, hka, h⟩ := h
    split at h
    · cases h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact (constK_below hl a hka (by simpa [Expr.atomsIn] using hc)).zpow j
  | .x, _, h, _ | .I, _, h, _ | .pi, _, h, _ | .free _, _, h, _ | .exp _, _, h, _
  | .log _, _, h, _ => by simp [constK] at h

theorem mapM_some {X Y : Type} {f : X → Option Y} : ∀ {l : List X} {ys : List Y},
    l.mapM f = some ys → ys.length = l.length ∧
      ∀ (t : ℕ) (h1 : t < l.length) (h2 : t < ys.length), f l[t] = some ys[t]
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | x :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_some hys'
    refine ⟨by simp [hlen], fun t h1 h2 => ?_⟩
    cases t with
    | zero => simpa using hy
    | succ t => simpa using hget t (by simpa using h1) (by simpa using h2)

theorem outsideSpan_spec' {m : ℕ} {z : K m} {zs : List (K m)} (h : outsideSpan z zs = true)
    {k : ℕ} (hk : zs.length = k) (f : Fin k → K m)
    (hf : ∀ u : Fin k, zs[u.val]'(hk ▸ u.isLt) = f u) (c : Fin k → ℚ) :
    z ≠ ∑ u, (c u : K m) * f u := by
  subst hk
  simpa [Fin.getElem_fin, hf] using outsideSpan_spec h c

theorem noPowerRelation_spec' {m : ℕ} {c : K m} {es : List (K m)}
    (h : noPowerRelation c es = true) (hc : c ≠ 0) {k : ℕ} (hk : es.length = k) (f : Fin k → K m)
    (hf : ∀ u : Fin k, es[u.val]'(hk ▸ u.isLt) = f u) (hfz : ∀ u, f u ≠ 0) {M : ℕ}
    (hM : 0 < M) (r : ℚ) (ks : Fin k → ℤ) : c ^ M ≠ (r : K m) * ∏ u, f u ^ ks u := by
  subst hk
  have := noPowerRelation_spec h hc (fun u => by rw [Fin.getElem_fin, hf]; exact hfz u) hM r ks
  simpa [Fin.getElem_fin, hf] using this

theorem lamOf_mem {lams : List FreeLam} {k : ℕ} {p : ℕ × Expr} (h : lamOf lams k = some p) :
    (k, p.1, p.2) ∈ lams := by
  unfold lamOf at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some hq
  have h2 := List.find?_some hq
  obtain ⟨k', d, E⟩ := q
  simp only [beq_iff_eq] at h2
  subst h2
  exact h1

/-- The atom of the check of a free constant `cₖ` with `exp(d cₖ) = λ`: `z = d cₖ` and `e^z = λ`,
written in the atoms. -/
theorem gradedAtomZ_free {lams : List FreeLam} {i : Fin st.atoms.size} {k : ℕ}
    (ha : st.atoms[i] = .free k) {az : AtomZ st.atoms.size} (h : gradedAtomZ st lams i = some az) :
    ∃ d E c w, (k, d, E) ∈ lams ∧ argIn (ePowL st.atoms) st E = some c ∧
      constK st.atoms.size c = some w ∧
      az = ⟨false, (d : K st.atoms.size) * K.gen i, w, .mul (.num d) (.free k), E⟩ := by
  unfold gradedAtomZ at h
  rw [ha] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, c, hc, w, hw, gi, hgi, h⟩ := h
  simp only [constK, i.isLt, dite_true, Option.some.injEq] at hgi
  simp only [Option.some.injEq] at h
  subst hgi h
  exact ⟨p.1, p.2, c, w, lamOf_mem hp, hc, hw, rfl⟩

theorem gradedAtomZ_of_ne {lams : List FreeLam} {i : Fin st.atoms.size}
    (ha : ∀ k, st.atoms[i] ≠ .free k) (hπ : st.atoms[i] ≠ .pi) :
    gradedAtomZ st lams i = atomZ (ePowL st.atoms) st i st.atoms[i] := by
  unfold gradedAtomZ
  revert ha hπ
  generalize st.atoms[i] = a
  intro ha hπ
  cases a with
  | free k => exact absurd rfl (ha k)
  | pi => exact absurd rfl hπ
  | _ => rfl

/-- The atom of the check of `π` is that of `iπ`: `z` its own variable and `e^z = −1`. -/
theorem gradedAtomZ_pi {lams : List FreeLam} {i : Fin st.atoms.size} (ha : st.atoms[i] = .pi) :
    gradedAtomZ st lams i = some ⟨false, K.gen i, -1, Atom.iPi.toExpr, .neg (.num 1)⟩ := by
  unfold gradedAtomZ
  rw [ha]
  simp [atomZ, constK, i.isLt]

theorem kindOf_of_ne {i : Fin st.atoms.size} (ha : ∀ k, st.atoms[i] ≠ .free k)
    (az : AtomZ st.atoms.size) : kindOf st i az = (st.atoms[i]).kind := by
  unfold kindOf
  revert ha
  generalize st.atoms[i] = a
  intro ha
  cases a with
  | free k => exact absurd rfl (ha k)
  | _ => rfl

theorem kindOf_free {i : Fin st.atoms.size} {k : ℕ} (ha : st.atoms[i] = .free k)
    (az : AtomZ st.atoms.size) :
    kindOf st i az = match freeRat az with
      | some q => .rat q
      | none => .log := by
  unfold kindOf
  rw [ha]

theorem freeRat_spec {m : ℕ} {az : AtomZ m} {q : ℚ}
    (h : freeRat az = some q) : 2 ≤ ratSupp q ∧ az.ez = (q : K m) := by
  unfold freeRat at h
  split at h
  · rename_i q' hq'
    split at h
    · rename_i h2
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨h2, ratOfC_eq hq'⟩
    · cases h
  · cases h

theorem ratAt_of_kindOf {gs : List (Fin st.atoms.size)} {azs : List (AtomZ st.atoms.size)}
    {u : ℕ} (h1 : u < gs.length) (h2 : u < azs.length) {q : ℚ}
    (h : kindOf st gs[u] azs[u] = .rat q) : ratAt st gs azs u = some q := by
  unfold ratAt
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  dsimp only
  unfold kindOf at h
  revert h
  generalize st.atoms[gs[u]] = a
  intro h
  cases a with
  | logPrime p => simpa [Atom.kind] using h
  | free k =>
    dsimp only at h ⊢
    cases hf : freeRat azs[u] with
    | none => simp [hf] at h
    | some q' => simpa [hf] using h
  | _ => simp [Atom.kind] at h

/-- What the check of the graded atom at position `k` gives. The arguments are written in the
earlier atoms other than `π`. -/
theorem gradeCheck_at {gs : List (Fin st.atoms.size)} {azs : List (AtomZ st.atoms.size)} {k : ℕ}
    (h1 : k < gs.length) (h2 : k < azs.length) (h : gradeCheck st gs azs k = true) :
    (kindOf st gs[k] azs[k] = .exp → outsideSpan azs[k].z ((azs.take k).map (·.z)) = true) ∧
    ((kindOf st gs[k] azs[k] = .exp ∨ kindOf st gs[k] azs[k] = .log) →
      noPowerRelation azs[k].ez ((azs.take k).map (·.ez)) = true) ∧
    (∀ b, (st.atoms[gs[k]] = .expOf b ∨ st.atoms[gs[k]] = .logOf b) →
      argBelow st b (((gs.take k).filter fun i => st.atoms[i] != .pi).map (·.val)) = true) ∧
    (∀ j, st.atoms[gs[k]] = .free j → kindOf st gs[k] azs[k] = .log →
      argBelow st azs[k].ezExpr (((gs.take k).filter fun i => st.atoms[i] != .pi).map (·.val)) =
        true) ∧
    (∀ q, kindOf st gs[k] azs[k] = .rat q → 2 ≤ ratSupp q ∧
      ∀ u < k, ∀ q', ratAt st gs azs u = some q' → Nat.Coprime (ratSupp q) (ratSupp q')) ∧
    ((st.atoms[gs[k]] = .iPi ∨ st.atoms[gs[k]] = .pi) →
      ∀ i ∈ gs.take k, st.atoms[i] ≠ .iPi ∧ st.atoms[i] ≠ .pi) := by
  have hcop : ∀ q : ℚ, (decide (2 ≤ ratSupp q) && (List.range k).all fun u =>
      match ratAt st gs azs u with
      | some q' => Nat.gcd (ratSupp q) (ratSupp q') == 1
      | none => true) = true → 2 ≤ ratSupp q ∧
      ∀ u < k, ∀ q', ratAt st gs azs u = some q' → Nat.Coprime (ratSupp q) (ratSupp q') := by
    intro q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hq
    refine ⟨hq.1, fun u hu q' hq' => ?_⟩
    have := hq.2 u hu
    rw [hq'] at this
    exact Nat.coprime_iff_gcd_eq_one.mpr (by simpa using this)
  have hπ : ((gs.take k).all fun i => st.atoms[i] != .iPi && st.atoms[i] != .pi) = true →
      ∀ i ∈ gs.take k, st.atoms[i] ≠ .iPi ∧ st.atoms[i] ≠ .pi := by
    intro h i hi
    have := List.all_eq_true.mp h i hi
    simpa using this
  unfold gradeCheck gradeChecks at h
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h
  dsimp only at h
  unfold kindOf
  generalize st.atoms[gs[k]] = a at h ⊢
  cases a with
  | ePow L' =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨fun _ => h.1, fun _ => h.2, ?_, ?_, ?_, ?_⟩ <;> simp [Atom.kind]
  | expOf b =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨fun _ => h.2.1, fun _ => h.2.2, ?_, ?_, ?_, ?_⟩ <;> simp_all [Atom.kind]
  | logOf b =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    refine ⟨fun hk => by simp [Atom.kind] at hk, fun _ => h.2, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [Atom.kind]
  | logPrime p =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    refine ⟨fun hk => by simp [Atom.kind] at hk, fun hk => by simp [Atom.kind] at hk, by simp,
      by simp, fun q hq => ?_, by simp⟩
    simp only [Atom.kind, AtomKind.rat.injEq] at hq
    subst hq
    exact hcop _ h
  | iPi =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    refine ⟨fun hk => by simp [Atom.kind] at hk, fun hk => by simp [Atom.kind] at hk, by simp,
      by simp, fun q hq => by simp [Atom.kind] at hq, fun _ => hπ h⟩
  | pi =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    refine ⟨fun hk => by simp [Atom.kind] at hk, fun hk => by simp [Atom.kind] at hk, by simp,
      by simp, fun q hq => by simp [Atom.kind] at hq, fun _ => hπ h⟩
  | free j =>
    dsimp only at h ⊢
    cases hf : freeRat azs[k] with
    | none =>
      rw [hf] at h
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
      refine ⟨fun hk => by simp at hk, fun _ => h.2, by simp, fun _ _ _ => h.1,
        fun q hq => by simp at hq, by simp⟩
    | some q =>
      rw [hf] at h
      simp only [List.all_cons, List.all_nil, Bool.and_true] at h
      refine ⟨fun hk => by simp at hk, fun hk => by simp at hk, by simp,
        fun _ _ hk => by simp at hk, fun q' hq' => ?_, by simp⟩
      simp only [AtomKind.rat.injEq] at hq'
      subst hq'
      exact hcop _ h
  | I | root _ _ => simp at h

/-- What the kind of an atom of the check says of it: an exponential has `e^z` its own variable
and `z` rational or written in the atoms; the others have `z` a rational multiple of their own
variable; a logarithm has `e^z` written in the atoms, from its argument or from `λ`; a rational
`e^z` is that rational; and `iπ`, or `π` as `iπ`, has `e^z = −1`. -/
theorem kindOf_cases {lams : List FreeLam} {i : Fin st.atoms.size} {az : AtomZ st.atoms.size}
    (h : gradedAtomZ st lams i = some az) :
    (kindOf st i az = .exp → az.ez = K.gen i ∧ ((∃ q : ℚ, az.z = (q : K st.atoms.size)) ∨
      ∃ b c, st.atoms[i] = .expOf b ∧ argIn (ePowL st.atoms) st b = some c ∧
        constK st.atoms.size c = some az.z)) ∧
    (kindOf st i az ≠ .exp → ∃ r : ℚ, az.z = (r : K st.atoms.size) * K.gen i) ∧
    (kindOf st i az = .log → ∃ b c, (st.atoms[i] = .logOf b ∨
      (∃ k, st.atoms[i] = .free k) ∧ b = az.ezExpr) ∧ argIn (ePowL st.atoms) st b = some c ∧
        constK st.atoms.size c = some az.ez) ∧
    (∀ q, kindOf st i az = .rat q → az.ez = (q : K st.atoms.size)) ∧
    (kindOf st i az = .iPi → (st.atoms[i] = .iPi ∨ st.atoms[i] = .pi) ∧ az.ez = -1 ∧
      az.zExpr = Atom.iPi.toExpr) := by
  by_cases hfr : ∃ k, st.atoms[i] = .free k
  · obtain ⟨k, hk⟩ := hfr
    obtain ⟨d, E, c, w, -, hc, hw, rfl⟩ := gradedAtomZ_free hk h
    rw [kindOf_free hk]
    have hz : ∃ r : ℚ, (d : K st.atoms.size) * K.gen i = (r : K st.atoms.size) * K.gen i :=
      ⟨d, by rw [Rat.cast_natCast]⟩
    split
    · rename_i q hq
      refine ⟨fun h => by simp at h, fun _ => hz, fun h => by simp at h, fun q' h => ?_,
        fun h => by simp at h⟩
      simp only [AtomKind.rat.injEq] at h
      subst h
      exact (freeRat_spec hq).2
    · exact ⟨fun h => by simp at h, fun _ => hz, fun _ => ⟨E, c, Or.inr ⟨⟨k, hk⟩, rfl⟩, hc, hw⟩,
        fun q h => by simp at h, fun h => by simp at h⟩
  push Not at hfr
  by_cases hπ : st.atoms[i] = .pi
  · obtain rfl := Option.some.inj ((gradedAtomZ_pi hπ).symm.trans h)
    rw [kindOf_of_ne hfr, hπ]
    exact ⟨fun hk => by simp [Atom.kind] at hk, fun _ => ⟨1, by rw [Rat.cast_one, one_mul]⟩,
      fun hk => by simp [Atom.kind] at hk, fun q hk => by simp [Atom.kind] at hk,
      fun _ => ⟨Or.inr rfl, rfl, rfl⟩⟩
  · have ha := (gradedAtomZ_of_ne hfr hπ).symm.trans h
    rw [kindOf_of_ne hfr]
    obtain ⟨hi, hexp, hlog⟩ := atomZ_gen ha
    have hcs := atomZ_cases ha
    refine ⟨fun hk => ⟨(hexp hk).1, ?_⟩,
      fun hk => ⟨1, by rw [(hlog hk).1, Rat.cast_one, one_mul]⟩, fun hk => ?_, fun q hk => ?_,
      fun hk => ?_⟩
    · rcases hcs with ⟨L', -, hzq⟩ | ⟨b, c, ha', hc, hk'⟩ | ⟨b, c, ha', -⟩ | ⟨p, ha', -⟩ |
        ⟨ha', -⟩
      · exact Or.inl ⟨_, hzq⟩
      · exact Or.inr ⟨b, c, ha', hc, hk'⟩
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
    · rcases hcs with ⟨L', ha', -⟩ | ⟨b, c, ha', -⟩ | ⟨b, c, ha', hc, hk'⟩ | ⟨p, ha', -⟩ |
        ⟨ha', -⟩
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact ⟨b, c, Or.inl ha', hc, hk'⟩
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
    · rcases hcs with ⟨L', ha', -⟩ | ⟨b, c, ha', -⟩ | ⟨b, c, ha', -⟩ | ⟨p, ha', hp⟩ |
        ⟨ha', -⟩
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · have hk' := (congrArg Atom.kind ha').symm.trans hk
        simp only [Atom.kind, AtomKind.rat.injEq] at hk'
        rw [hp, ← hk', Rat.cast_natCast]
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
    · rcases hcs with ⟨L', ha', -⟩ | ⟨b, c, ha', -⟩ | ⟨b, c, ha', -⟩ | ⟨p, ha', -⟩ |
        ⟨ha', hI⟩
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact absurd ((congrArg Atom.kind ha').symm.trans hk) (by simp [Atom.kind])
      · exact ⟨Or.inl ha', hI⟩

end Glue

namespace Expr

/-- The values of an expression depend only on the atoms that it mentions. -/
theorem val_congr_atomsIn {ρ ρ' : Values} {l : List ℕ} (ha : ∀ j ∈ l, ρ'.atom j = ρ.atom j)
    (hf : ρ'.free = ρ.free) : ∀ e : Expr, e.atomsIn l = true → ∀ s, e.val ρ' s = e.val ρ s
  | .atom i, h, _ => ha i (by simpa [atomsIn] using h)
  | .free k, _, _ => by simp [val, hf]
  | .x, _, _ | .num _, _, _ | .I, _, _ | .pi, _, _ => rfl
  | .add a b, h, s => by
    simp only [atomsIn, Bool.and_eq_true] at h
    simp only [val, val_congr_atomsIn ha hf a h.1 s, val_congr_atomsIn ha hf b h.2 s]
  | .mul a b, h, s => by
    simp only [atomsIn, Bool.and_eq_true] at h
    simp only [val, val_congr_atomsIn ha hf a h.1 s, val_congr_atomsIn ha hf b h.2 s]
  | .neg a, h, s => by simp only [val, val_congr_atomsIn ha hf a h s]
  | .inv a, h, s => by simp only [val, val_congr_atomsIn ha hf a h s]
  | .pow a _, h, s => by simp only [val, val_congr_atomsIn ha hf a h s]
  | .exp a, h, s => by simp only [val, val_congr_atomsIn ha hf a h s]
  | .log a, h, s => by simp only [val, val_congr_atomsIn ha hf a h s]

/-- The regular points of an expression depend only on the atoms that it mentions. -/
theorem regular_congr_atomsIn {ρ ρ' : Values} {l : List ℕ} (ha : ∀ j ∈ l, ρ'.atom j = ρ.atom j)
    (hf : ρ'.free = ρ.free) : ∀ e : Expr, e.atomsIn l = true → ∀ s, e.Regular ρ' s ↔ e.Regular ρ s
  | .free _, _, _ | .atom _, _, _ | .x, _, _ | .num _, _, _ | .I, _, _ | .pi, _, _ => Iff.rfl
  | .add a b, h, s => by
    simp only [atomsIn, Bool.and_eq_true] at h
    simp only [Regular, regular_congr_atomsIn ha hf a h.1 s, regular_congr_atomsIn ha hf b h.2 s]
  | .mul a b, h, s => by
    simp only [atomsIn, Bool.and_eq_true] at h
    simp only [Regular, regular_congr_atomsIn ha hf a h.1 s, regular_congr_atomsIn ha hf b h.2 s]
  | .neg a, h, s => by simp only [Regular, regular_congr_atomsIn ha hf a h s]
  | .inv a, h, s => by
    simp only [Regular, regular_congr_atomsIn ha hf a h s, val_congr_atomsIn ha hf a h s]
  | .pow a _, h, s => by
    simp only [Regular, regular_congr_atomsIn ha hf a h s, val_congr_atomsIn ha hf a h s]
  | .exp a, h, s => by simp only [Regular, regular_congr_atomsIn ha hf a h s]
  | .log a, h, s => by
    have hv : a.val ρ' = a.val ρ := funext (val_congr_atomsIn ha hf a h)
    simp only [Regular, regular_congr_atomsIn ha hf a h s, hv]

end Expr

section Grades

variable {e e' : Expr} {st : ConstState}

/-- The values of the graded atoms of `st`, in order. -/
noncomputable def gradedPoint (ρ : Values) (st : ConstState) :
    Fin (gradedAtoms st.atoms).length → ℂ :=
  fun t => atomPoint ρ st (gradedAtoms st.atoms)[t]

theorem gradedAtoms_injective (atoms : Array Atom) :
    Function.Injective fun t : Fin (gradedAtoms atoms).length => (gradedAtoms atoms)[t] := by
  refine List.nodup_iff_injective_getElem.mp ?_
  refine ((List.nodup_finRange _).filter _).append ((List.nodup_finRange _).filter _) ?_
  intro i h1 h2
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  rw [h1.2.1] at h2
  cases h2.2

/-- The free constants of the rewrites have `exp(d cₖ) = λ` at the values `ρ`, with `λ` regular
at `s`. -/
def LamsAt (ρ : Values) (s : ℝ) (lams : List FreeLam) : Prop :=
  ∀ q ∈ lams, q.2.2.Regular ρ s ∧ Complex.exp (q.2.1 * ρ.free q.1) = q.2.2.val ρ s

/-- **The atoms of the check other than `π` have their values**: `z` and `e^z = exp z` have the
values of their expressions at the values of the atoms of an integrand regular at `s`, when the
free constants have `exp(d cₖ) = λ` there. -/
theorem gradedAtomZ_spec (he : e.AtomFree) (hw : withAtoms e = .ok (e', st))
    {lams : List FreeLam} {i : Fin st.atoms.size} {az : AtomZ st.atoms.size}
    (h : gradedAtomZ st lams i = some az) (ρ : Values) {s : ℝ} (hreg : e.Regular ρ s)
    (hlam : LamsAt ρ s lams) (hπ : st.atoms[i] ≠ .pi) :
    HasValue (atomPoint ρ st) az.z (az.zExpr.val ρ s) ∧
      HasValue (atomPoint ρ st) az.ez (Complex.exp (az.zExpr.val ρ s)) := by
  by_cases hfr : ∃ k, st.atoms[i] = .free k
  · obtain ⟨k, hk⟩ := hfr
    obtain ⟨d, E, c, w, hmem, hc, hw', rfl⟩ := gradedAtomZ_free hk h
    obtain ⟨hL, hLA⟩ := ePowL_spec he hw
    obtain ⟨hcv, hcr⟩ := argIn_spec hL hLA hc ρ
    obtain ⟨hEr, hEv⟩ := hlam _ hmem
    have hval : atomPoint ρ st i = ρ.free k :=
      withAtoms_atom_val he hw ρ (i := i) (a := .free k)
        (by rw [Array.getElem?_eq_getElem i.isLt]; exact congrArg some hk) s
    refine ⟨?_, ?_⟩
    · simp only [Expr.val]
      rw [← hval]
      exact (hasValue_natCast (alphaAt_none _) d).mul (hasValue_gen (alphaAt_none _) i)
    · simp only [Expr.val]
      rw [hEv, ← hcv s]
      exact constK_hasValue (ρ.withAtoms st.atoms) c hw' (hcr s hEr)
  · push Not at hfr
    have ha := (gradedAtomZ_of_ne hfr hπ).symm.trans h
    obtain ⟨hi, hexp, hlog⟩ := atomZ_gen ha
    obtain ⟨hzv, hev, -, -, hE, hL⟩ :=
      atomZ_spec he hw (i := i) (a := st.atoms[i]) (by simp) ha ρ hreg
    refine ⟨hzv, ?_⟩
    by_cases hk : (st.atoms[i]).kind = .exp
    · rw [← hE (hexp hk).2]
      exact hev
    · obtain ⟨-, htoE, hisExp⟩ := hlog hk
      have hra := withAtoms_atoms_regular he hw st.atoms[i] (Array.getElem_mem i.isLt) ρ s hreg
      rw [htoE] at hra
      have hne : az.ezExpr.val ρ s ≠ 0 := LogRegularAt.ne_zero hra.2
      rw [hL hisExp, Complex.exp_log hne]
      exact hev

/-- The values `ρ` with the atom `π` at `iπ`. -/
noncomputable def Values.piAtoms (ρ : Values) (A : Array Atom) : Values where
  atom j := if A[j]? = some .pi then Complex.I * (ρ.withAtoms A).atom j
    else (ρ.withAtoms A).atom j
  free := ρ.free

/-- The values of the atoms of `st` with `iπ` in place of `π`, the point of the induction. -/
noncomputable def piPoint (ρ : Values) (st : ConstState) : Fin st.atoms.size → ℂ :=
  fun i => (ρ.piAtoms st.atoms).atom i

theorem piAtoms_atom_of_ne {ρ : Values} {A : Array Atom} {j : ℕ} (h : A[j]? ≠ some .pi) :
    (ρ.piAtoms A).atom j = (ρ.withAtoms A).atom j := by
  simp [Values.piAtoms, h]

/-- A constant written in atoms other than `π` has the same value at the point with `iπ` in
place of `π`. -/
theorem constK_hasValue_piPoint {ρ : Values} {c : Expr} {x : K st.atoms.size}
    (hx : constK st.atoms.size c = some x) {l : List ℕ} (hl : c.atomsIn l = true)
    (hlπ : ∀ j ∈ l, st.atoms[j]? ≠ some .pi) {s : ℝ}
    (hreg : c.Regular (ρ.withAtoms st.atoms) s) {v : ℂ} (hv : HasValue (atomPoint ρ st) x v) :
    HasValue (piPoint ρ st) x v := by
  have hag : ∀ j ∈ l, (ρ.piAtoms st.atoms).atom j = (ρ.withAtoms st.atoms).atom j :=
    fun j hj => piAtoms_atom_of_ne (hlπ j hj)
  rw [hv.unique (constK_hasValue (ρ.withAtoms st.atoms) c hx hreg),
    ← Expr.val_congr_atomsIn hag rfl c hl s]
  exact constK_hasValue (ρ.piAtoms st.atoms) c hx
    ((Expr.regular_congr_atomsIn hag rfl c hl s).mpr hreg)

/-- The variable of an atom other than `π` has the same value at the point with `iπ` in place
of `π`. -/
theorem hasValue_gen_piPoint {ρ : Values} {i : Fin st.atoms.size} (hπ : st.atoms[i] ≠ .pi)
    {v : ℂ} (hv : HasValue (atomPoint ρ st) (K.gen i) v) :
    HasValue (piPoint ρ st) (K.gen i) v := by
  have : piPoint ρ st i = atomPoint ρ st i := piAtoms_atom_of_ne (by
    rw [Array.getElem?_eq_getElem i.isLt]
    exact fun h => hπ (Option.some.inj h))
  rw [hv.unique (hasValue_gen (alphaAt_none _) i), ← this]
  exact hasValue_gen (alphaAt_none _) i

theorem hasValue_ratCast_piPoint {ρ : Values} (q : ℚ) {v : ℂ}
    (hv : HasValue (atomPoint ρ st) (q : K st.atoms.size) v) :
    HasValue (piPoint ρ st) (q : K st.atoms.size) v := by
  rw [hv.unique (hasValue_ratCast (alphaAt_none _) q)]
  exact hasValue_ratCast (alphaAt_none _) q

/-- **The atoms of the check have their values at the point with `iπ` in place of `π`**: `z` and
`e^z = exp z`, when the arguments that their checks write in the atoms `l` avoid `π`. -/
theorem gradedAtomZ_piPoint (he : e.AtomFree) (hw : withAtoms e = .ok (e', st))
    {lams : List FreeLam} {i : Fin st.atoms.size} {az : AtomZ st.atoms.size}
    (h : gradedAtomZ st lams i = some az) (ρ : Values) {s : ℝ} (hreg : e.Regular ρ s)
    (hlam : LamsAt ρ s lams) {l : List ℕ} (hl : ∀ j ∈ l, st.atoms[j]? ≠ some .pi)
    (hb : ∀ b, (st.atoms[i] = .expOf b ∨ st.atoms[i] = .logOf b) → argBelow st b l = true)
    (hf : ∀ k, st.atoms[i] = .free k → freeRat az = none → argBelow st az.ezExpr l = true) :
    HasValue (piPoint ρ st) az.z (az.zExpr.val ρ s) ∧
      HasValue (piPoint ρ st) az.ez (Complex.exp (az.zExpr.val ρ s)) := by
  have hget : st.atoms[(i : ℕ)]? = some st.atoms[i] := Array.getElem?_eq_getElem i.isLt
  by_cases hπ : st.atoms[i] = .pi
  · obtain rfl := Option.some.inj ((gradedAtomZ_pi hπ).symm.trans h)
    have hz : Atom.iPi.toExpr.val ρ s = Real.pi * Complex.I := by
      simp [Atom.toExpr, Expr.val, Complex.log_neg_one]
    have hval : piPoint ρ st i = Real.pi * Complex.I := by
      rw [hπ] at hget
      show (ρ.piAtoms st.atoms).atom i = _
      simp only [Values.piAtoms, hget, ite_true, Values.withAtoms_atom hget]
      simp [Atom.toExpr, Expr.val, mul_comm]
    refine ⟨?_, ?_⟩
    · show HasValue _ (K.gen i) (Atom.iPi.toExpr.val ρ s)
      rw [hz, ← hval]
      exact hasValue_gen (alphaAt_none _) i
    · show HasValue _ (-1) (Complex.exp (Atom.iPi.toExpr.val ρ s))
      rw [hz, Complex.exp_pi_mul_I]
      exact (hasValue_one (alphaAt_none _)).neg
  obtain ⟨hzv, hezv⟩ := gradedAtomZ_spec he hw h ρ hreg hlam hπ
  obtain ⟨hL, hLA⟩ := ePowL_spec he hw
  -- an argument written in the atoms `l`, regular at the values, keeps its value
  have harg : ∀ b c x, argIn (ePowL st.atoms) st b = some c → constK st.atoms.size c = some x →
      argBelow st b l = true → b.Regular ρ s → ∀ v, HasValue (atomPoint ρ st) x v →
        HasValue (piPoint ρ st) x v := by
    intro b c x hc hx hbl hbr v hv
    unfold argBelow at hbl
    rw [hc] at hbl
    exact constK_hasValue_piPoint hx hbl hl ((argIn_spec hL hLA hc ρ).2 s hbr) hv
  by_cases hfr : ∃ k, st.atoms[i] = .free k
  · obtain ⟨k, hk⟩ := hfr
    obtain ⟨d, E, c, w, hmem, hc, hw', haz⟩ := gradedAtomZ_free hk h
    have hz' : az.z = (d : K st.atoms.size) * K.gen i := by rw [haz]
    have hez' : az.ez = w := by rw [haz]
    have hE : az.ezExpr = E := by rw [haz]
    refine ⟨?_, ?_⟩
    · have hg := hasValue_gen_piPoint (ρ := ρ) (by rw [hk]; simp)
        (hasValue_gen (alphaAt_none (atomPoint ρ st)) i)
      rw [hz'] at hzv ⊢
      rw [hzv.unique ((hasValue_natCast (alphaAt_none _) d).mul (hasValue_gen (alphaAt_none _) i))]
      exact (hasValue_natCast (alphaAt_none _) d).mul hg
    · cases hq : freeRat az with
      | some q =>
        rw [(freeRat_spec hq).2] at hezv ⊢
        exact hasValue_ratCast_piPoint q hezv
      | none =>
        rw [hez'] at hezv ⊢
        exact harg E c w hc hw' (hE ▸ hf k hk hq) (hlam _ hmem).1 _ hezv
  · push Not at hfr
    have ha := (gradedAtomZ_of_ne hfr hπ).symm.trans h
    obtain ⟨hi, hexp, hlog⟩ := atomZ_gen ha
    have hra := withAtoms_atoms_regular he hw st.atoms[i] (Array.getElem_mem i.isLt) ρ s hreg
    rcases atomZ_cases ha with ⟨L', ha', hzq⟩ | ⟨b, c, ha', hc, hzc⟩ | ⟨b, c, ha', hc, hec⟩ |
      ⟨p, ha', hp⟩ | ⟨ha', hI, -⟩
    · have hk : (st.atoms[i]).kind = .exp := by simp [ha', Atom.kind]
      refine ⟨?_, ?_⟩
      · rw [hzq] at hzv ⊢
        exact hasValue_ratCast_piPoint _ hzv
      · rw [(hexp hk).1] at hezv ⊢
        exact hasValue_gen_piPoint hπ hezv
    · have hk : (st.atoms[i]).kind = .exp := by simp [ha', Atom.kind]
      rw [ha'] at hra
      refine ⟨harg b c _ hc hzc (hb b (Or.inl ha')) hra _ hzv, ?_⟩
      rw [(hexp hk).1] at hezv ⊢
      exact hasValue_gen_piPoint hπ hezv
    · have hk : (st.atoms[i]).kind ≠ .exp := by simp [ha', Atom.kind]
      rw [ha'] at hra
      refine ⟨?_, harg b c _ hc hec (hb b (Or.inr ha')) hra.1 _ hezv⟩
      rw [(hlog hk).1] at hzv ⊢
      exact hasValue_gen_piPoint hπ hzv
    · have hk : (st.atoms[i]).kind ≠ .exp := by simp [ha', Atom.kind]
      refine ⟨?_, ?_⟩
      · rw [(hlog hk).1] at hzv ⊢
        exact hasValue_gen_piPoint hπ hzv
      · rw [hp, ← Rat.cast_natCast] at hezv ⊢
        exact hasValue_ratCast_piPoint _ hezv
    · have hk : (st.atoms[i]).kind ≠ .exp := by simp [ha', Atom.kind]
      refine ⟨?_, ?_⟩
      · rw [(hlog hk).1] at hzv ⊢
        exact hasValue_gen_piPoint hπ hzv
      · have e1 : (((-1 : ℚ)) : K st.atoms.size) = -1 := by push_cast; rfl
        rw [hI, ← e1] at hezv ⊢
        exact hasValue_ratCast_piPoint _ hezv

/-- **The checks give the facts of the induction**: the atoms of the check of the graded atoms,
their values with `iπ` in place of `π`, and their checks, when the free constants have
`exp(d cₖ) = λ`. -/
theorem schanuelFacts_of_checks (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) (ρ : Values)
    {s : ℝ} (hreg : e.Regular ρ s) {lams : List FreeLam} (hlam : LamsAt ρ s lams)
    {gs : List (Fin st.atoms.size)} {azs : List (AtomZ st.atoms.size)}
    (hz : gradedZ st lams gs = some azs) (hc : ∀ k < gs.length, gradeCheck st gs azs k = true) :
    ∃ (az : Fin gs.length → AtomZ st.atoms.size) (ζ : Fin gs.length → ℂ),
      SchanuelFacts (piPoint ρ st) (fun t => gs[t]) az ζ
        (fun t => kindOf st gs[t] (az t)) := by
  obtain ⟨hlen, hget⟩ := mapM_some hz
  let az : Fin gs.length → AtomZ st.atoms.size := fun t => azs[t.val]'(by rw [hlen]; exact t.isLt)
  have hat : ∀ t : Fin gs.length, gradedAtomZ st lams gs[t] = some (az t) := fun t =>
    hget t t.isLt _
  have hkc := fun t : Fin gs.length => kindOf_cases (hat t)
  have hchk := fun t : Fin gs.length =>
    gradeCheck_at t.isLt (by rw [hlen]; exact t.isLt) (hc t t.isLt)
  -- the arguments are written in the earlier atoms other than `π`
  have hargs : ∀ t : Fin gs.length,
      ∀ j ∈ ((gs.take t).filter fun i => st.atoms[i] != .pi).map (·.val),
        st.atoms[j]? ≠ some .pi := by
    intro t j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := (List.mem_filter.mp hi).2
    rw [Array.getElem?_eq_getElem i.isLt]
    simpa using this
  have hspec := fun t : Fin gs.length => gradedAtomZ_piPoint he hw (hat t) ρ hreg hlam
    (hargs t) (fun b hb => (hchk t).2.2.1 b hb) (fun k hk hq => (hchk t).2.2.2.1 k hk (by
      have := kindOf_free hk (az t)
      rw [hq] at this
      exact this))
  -- the earlier lists of the checks are those of the positions before `t`
  have hzs : ∀ (t : Fin gs.length) (u : Fin t),
      ((azs.take t).map (·.z))[u.val]'(by simp; omega) = (az (before t u)).z := fun t u => by
    simp [az]
  have hes : ∀ (t : Fin gs.length) (u : Fin t),
      ((azs.take t).map (·.ez))[u.val]'(by simp; omega) = (az (before t u)).ez := fun t u => by
    simp [az]
  have hlenz : ∀ t : Fin gs.length, ((azs.take t).map (·.z)).length = t := fun t => by
    simp; omega
  have hlene : ∀ t : Fin gs.length, ((azs.take t).map (·.ez)).length = t := fun t => by
    simp; omega
  have hez0 : ∀ t : Fin gs.length, (az t).ez ≠ 0 := fun t h0 =>
    Complex.exp_ne_zero _ ((hspec t).2.unique (by rw [h0]; exact hasValue_zero (alphaAt_none _)))
  -- an argument written in the graded atoms before `t` is a fraction in them
  have hbelow : ∀ (t : Fin gs.length) (b c : Expr) (k : K st.atoms.size),
      argBelow st b (((gs.take t).filter fun i => st.atoms[i] != .pi).map (·.val)) = true →
      argIn (ePowL st.atoms) st b = some c → constK st.atoms.size c = some k →
      Below (Set.range ((fun t => gs[t]) ∘ before t)) k := by
    intro t b c k harg hc hk
    unfold argBelow at harg
    rw [hc] at harg
    refine constK_below (fun i hi hil => ?_) c hk harg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hil
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hj).1
    exact ⟨⟨u, lt_of_lt_of_le hu (List.length_take_le _ _)⟩, by simp [before]⟩
  have hmem : ∀ (t : Fin gs.length) (u : Fin t), gs[before t u] ∈ gs.take t := fun t u =>
    List.mem_iff_getElem.mpr ⟨u, by simp, by simp [before]⟩
  refine ⟨az, fun t => (az t).zExpr.val ρ s, ⟨fun t => (hspec t).1, fun t => (hspec t).2,
    fun t hk => ((hkc t).1 hk).1, fun t hk => (hkc t).2.1 hk, ?_, ?_,
    fun t q hk => (hkc t).2.2.2.1 q hk, fun t hk => ((hkc t).2.2.2.2 hk).2.1, ?_, ?_, ?_, ?_⟩⟩
  · intro t hk
    rcases ((hkc t).1 hk).2 with ⟨q, hq⟩ | ⟨b, c, ha, hc', hk'⟩
    · rw [hq]
      exact Below.ratCast q
    · exact hbelow t b c _ ((hchk t).2.2.1 b (Or.inl ha)) hc' hk'
  · intro t hk
    obtain ⟨b, c, hb, hc', hk'⟩ := (hkc t).2.2.1 hk
    rcases hb with ha | ⟨⟨j, hj⟩, rfl⟩
    · exact hbelow t b c _ ((hchk t).2.2.1 b (Or.inr ha)) hc' hk'
    · exact hbelow t _ c _ ((hchk t).2.2.2.1 j hj hk) hc' hk'
  · intro t hk c
    exact outsideSpan_spec' ((hchk t).1 hk) (hlenz t) _ (hzs t) c
  · intro t hk M hM r ks
    exact noPowerRelation_spec' ((hchk t).2.1 hk) (hez0 t) (hlene t) _ (hes t)
      (fun u => hez0 _) hM r ks
  · intro t q hk
    obtain ⟨hq, hcop⟩ := (hchk t).2.2.2.2.1 q hk
    exact ⟨hq, fun u q' hu => hcop u.val u.isLt q' (ratAt_of_kindOf
      (lt_trans u.isLt t.isLt) (by rw [hlen]; exact lt_trans u.isLt t.isLt) hu)⟩
  · intro t hk
    obtain ⟨ha, -, hzE⟩ := (hkc t).2.2.2.2 hk
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [hzE, Atom.toExpr, Expr.val, Nat.cast_one, Complex.log_neg_one]
      exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    · obtain ⟨h1, h2⟩ := (hchk t).2.2.2.2.2 ha _ (hmem t u)
      rcases ((hkc (before t u)).2.2.2.2 hu).1 with hb | hb
      · exact h1 hb
      · exact h2 hb

theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 1,
    Polynomial.Monic.ne_zero (Polynomial.monic_X_pow_add_C 1 two_ne_zero), ?_⟩
  simp [Complex.I_sq]

/-- **Schanuel's conjecture gives the algebraic independence over `ℚ` of the values of the graded
atoms** when they pass their checks, for the atoms that `withAtoms` makes of an integrand regular
at a point where the free constants of the rewrites have `exp(d cₖ) = λ`: by induction over the
atoms at their values with `iπ` in place of `π` (`SchanuelFacts.algebraicIndependent`), and then
at their values, as `i` is algebraic (`algebraicIndependent_of_mul`). With no atom it is empty. -/
theorem noGrade_spec (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) (ρ : Values) {s : ℝ}
    (hreg : e.Regular ρ s) {lams : List FreeLam} (hlam : LamsAt ρ s lams)
    (hg : noGrade st lams = none) (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ (gradedPoint ρ st) := by
  unfold noGrade at hg
  dsimp only at hg
  split at hg
  · cases hg
  · rename_i azs hz
    split at hg
    · rename_i hfind
      have hall : ∀ k < (gradedAtoms st.atoms).length,
          gradeCheck st (gradedAtoms st.atoms) azs k = true := by
        intro k hk
        have := List.find?_eq_none.mp hfind k (List.mem_range.mpr hk)
        simpa using this
      obtain ⟨az, ζ, hf⟩ := schanuelFacts_of_checks he hw ρ hreg hlam hz hall
      refine algebraicIndependent_of_mul
        (c := fun t => if st.atoms[(gradedAtoms st.atoms)[t]] = .pi then -Complex.I else 1)
        (fun t => ?_) (fun t => ?_) (fun t => ?_)
        (hf.algebraicIndependent hS (gradedAtoms_injective st.atoms))
      · split
        · exact isAlgebraic_I.neg
        · exact isAlgebraic_one
      · split
        · exact neg_ne_zero.mpr Complex.I_ne_zero
        · exact one_ne_zero
      · have hget : st.atoms[((gradedAtoms st.atoms)[t] : ℕ)]? =
            some st.atoms[(gradedAtoms st.atoms)[t]] :=
          Array.getElem?_eq_getElem ((gradedAtoms st.atoms)[t]).isLt
        show atomPoint ρ st (gradedAtoms st.atoms)[t] =
          _ * (ρ.piAtoms st.atoms).atom (gradedAtoms st.atoms)[t]
        by_cases hπ : st.atoms[(gradedAtoms st.atoms)[t]] = .pi
        · simp only [hπ, ↓reduceIte]
          rw [hπ] at hget
          simp only [Values.piAtoms, hget, ite_true]
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          rfl
        · simp only [hπ, ↓reduceIte, one_mul]
          exact (piAtoms_atom_of_ne (by rw [hget]; exact fun h => hπ (Option.some.inj h))).symm
    · cases hg

end Grades

end SympyProofs.Calculus.RischExpLogFrontend
