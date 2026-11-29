module

public import SympyProofs.Calculus.RischExpLog.ParamRde.Program
public import SympyProofs.Calculus.RischExpLog.Special.Proof

/-! `solve` at a step is exact: in an admissible tower, when the level below meets its
specification, `solveStep` describes exactly the solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model.

* A solution `y` gives `z = h q y`, a polynomial over a power of `θ` with `a z′ + b z = Σⱼ cⱼ Gⱼ`,
  and then `a z′ + b z` is a polynomial over a power of `θ` too, so the rows for the proper
  fractions hold. `r = θˢ z` is a polynomial with `A r′ + B r = Σⱼ cⱼ Hⱼ`, of degree at most `N`,
  so SPDE writes it `Σₗ dₗ rₗ` with the rows at `(c, d)`, and the coefficients above `N` vanish.
* Conversely the rows give a polynomial `r = Σₗ dₗ rₗ` of degree at most `N` with
  `A r′ + B r = Σⱼ cⱼ Hⱼ`, and each reduction is an equivalence. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Parts

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- `A r′ + B r` for `r ∈ F[θ]` is `modelLA` in the model. -/
theorem val_modelLA (A B : DensePoly (K R (nc + n))) (ρ : (Model k n)[X]) :
    K.val k (n := n + 1) (K.evalGen A) * modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
        (algebraMap (Model k n)[X] (Model k (n + 1)) ρ) +
      K.val k (n := n + 1) (K.evalGen B) * algebraMap (Model k n)[X] (Model k (n + 1)) ρ =
      algebraMap (Model k n)[X] (Model k (n + 1)) (modelLA k v m A B ρ) := by
  rw [modelLA, map_add, map_mul, map_mul, modelDer_tower_algebraMap, K.val_evalGen_polyVal,
    K.val_evalGen_polyVal]

/-- A combination with constant coefficients of polynomials in `θ`, in the model. -/
theorem listDot_algebraMap_polyVal (cs : List k) (Hs : List (DensePoly (K R (nc + n)))) :
    listDot (cs.map (algebraMap k (Model k (n + 1)))) (Hs.map fun H => K.val k (n := n + 1)
        (K.evalGen H)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
        (listDot (cs.map fun c => C (algebraMap k (Model k n) c)) (Hs.map (polyVal k))) := by
  rw [← listDot_map, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => (algebraMap_const k c).trans rfl
  · exact List.map_congr_left fun H _ => K.val_evalGen_polyVal k H

/-- The basis `rₗ / den` in the model. -/
theorem listDot_join (ds : List k) (rs : List (DensePoly (K R (nc + n))))
    (den : DensePoly (K R (nc + n))) :
    listDot (ds.map (algebraMap k (Model k (n + 1)))) ((rs.map (K.join · den)).map (K.val k)) =
      algebraMap (Model k n)[X] (Model k (n + 1))
          (listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (rs.map (polyVal k))) /
        K.val k (n := n + 1) (K.evalGen den) := by
  rw [← listDot_algebraMap_polyVal, ← listDot_div', List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => by
    rw [Function.comp_apply, K.join, map_div₀]

/-- For `z = p / θᵀ`, `(a z′ + b z) θ^{2T + k}` is a polynomial, for `b = bₙ / θᵏ`. -/
theorem lhs_laurent (a bNum : DensePoly (K R (nc + n))) (bExp : ℕ) (p : (Model k n)[X]) (T : ℕ) :
    ∃ P : (Model k n)[X],
      (K.val k (n := n + 1) (K.evalGen a) * modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
          (algebraMap (Model k n)[X] (Model k (n + 1)) p /
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T) +
        K.val k (n := n + 1) (K.join bNum (DensePoly.monomial bExp 1)) *
          (algebraMap (Model k n)[X] (Model k (n + 1)) p /
            algebraMap (Model k n)[X] (Model k (n + 1)) X ^ T)) *
        algebraMap (Model k n)[X] (Model k (n + 1)) X ^ (2 * T + bExp) =
      algebraMap (Model k n)[X] (Model k (n + 1)) P := by
  set δ := polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) with hδ
  refine ⟨polyVal k a * (δ p * X ^ T - p * δ (X ^ T)) * X ^ bExp + polyVal k bNum * p * X ^ T, ?_⟩
  have hX : algebraMap (Model k n)[X] (Model k (n + 1)) X ≠ 0 := algebraMap_ne_zero X_ne_zero
  rw [← map_pow (algebraMap (Model k n)[X] (Model k (n + 1))) X T, der_div,
    modelDer_tower_algebraMap, modelDer_tower_algebraMap, K.val_evalGen_polyVal,
    val_join_monomial]
  simp only [map_add, map_mul, map_sub, map_pow]
  field_simp
  ring

omit [Field k] [Algebra (K R nc) k] in
theorem normalReduce_bExp_prim [RationalRelations (K R nc)] {w₀ : K R (nc + n)}
    (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) : (normalReduce (nc := nc) v (.prim w₀) f gs).bExp = 0 := rfl

omit [Field k] [Algebra (K R nc) k] in
theorem normalReduce_a_ne_zero [RationalRelations (K R nc)] (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) : (normalReduce (nc := nc) v m f gs).a ≠ 0 := by
  simp only [normalReduce]
  refine toPolynomial_ne_zero.mp ?_
  rw [Bridge.toPolynomial_mul]
  exact mul_ne_zero (toPolynomial_ne_zero.mpr (normalPart_ne_zero m (split_snd_ne_zero _)))
    (toPolynomial_ne_zero.mpr (normalDen_ne_zero m _ _))

omit [Field k] [Algebra (K R nc) k] in
theorem specialReduce_A_ne_zero (B : Below R nc (nc + n)) {a : DensePoly (K R (nc + n))}
    (ha : a ≠ 0)
    (bNum : DensePoly (K R (nc + n))) (bExp : ℕ) (Gs : List (K R (nc + (n + 1)))) :
    Bridge.toPolynomial (specialReduce B m a bNum bExp Gs).A ≠ 0 := by
  simp only [specialReduce]
  rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
    one_mul]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (toPolynomial_ne_zero.mpr ha)

omit [Field k] [Algebra (K R nc) k] in
theorem specialReduce_Hs_length (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n)))
    (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) : (specialReduce B m a bNum bExp Gs).Hs.length
        = Gs.length := by
  simp [specialReduce]

omit [Field k] [Algebra (K R nc) k] in
theorem specialReduce_rows_length (B : Below R nc (nc + n)) (a bNum : DensePoly (K R (nc + n)))
    (bExp : ℕ)
    (Gs : List (K R (nc + (n + 1)))) :
    ∀ row ∈ (specialReduce B m a bNum bExp Gs).rows, row.length = Gs.length := by
  rw [specialReduce_rows_eq]
  intro row hrow
  rw [constRows_length (n + 1) _ row hrow]
  simp

end Parts


section Exact

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

/-- The rows for the proper fractions hold at every solution. -/
theorem special_rows_of_solution [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] (B : Below R nc (nc + n))
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hcs : cs.length = gs.length)
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∀ row ∈ (specialReduce B m (normalReduce (nc := nc) v m f gs).a
        (normalReduce (nc := nc) v m f gs).bNum
      (normalReduce (nc := nc) v m f gs).bExp (normalReduce (nc := nc) v m f gs).Gs).rows,
      listDot (row.map (algebraMap (K R nc) k)) cs = 0 := by
  have hz' := (normalReduce_iff k v m f gs y cs).mp hy
  have hcsG : cs.length = (normalReduce (nc := nc) v m f gs).Gs.length := by
    rw [normalReduce_Gs_length]
    exact hcs
  cases m with
  | prim w₀ =>
    obtain ⟨p, hp⟩ := normalReduce_prim k v hk f gs hy
    obtain ⟨P, hP⟩ := lhs_laurent k v (.prim w₀) (normalReduce (nc := nc) v (.prim w₀) f gs).a
      (normalReduce (nc := nc) v (.prim w₀) f gs).bNum (normalReduce (nc := nc) v (.prim w₀)
          f gs).bExp p 0
    rw [pow_zero, div_one, ← hp, hz'] at hP
    exact specialReduce_rows k (.prim w₀) B _ _ _ _ hcsG
      (Or.inl (by rw [normalReduce_bExp_prim])) hP
  | hexp w₀ =>
    obtain ⟨p, T, hp⟩ := normalReduce_hexp k v hk f gs hy
    obtain ⟨P, hP⟩ := lhs_laurent k v (.hexp w₀) (normalReduce (nc := nc) v (.hexp w₀) f gs).a
      (normalReduce (nc := nc) v (.hexp w₀) f gs).bNum (normalReduce (nc := nc) v (.hexp w₀)
          f gs).bExp p T
    rw [← hp, hz'] at hP
    exact specialReduce_rows k (.hexp w₀) B _ _ _ _ hcsG (Or.inr ⟨w₀, rfl⟩) hP

/-- Every solution is within the denominator `θˢ h q`: `θˢ h q y` is a polynomial. -/
theorem special_poly_of_solution [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀)
    (f : K R (nc + (n + 1))) (gs : List (K R (nc + (n + 1)))) {y : Model k (n + 1)} {cs : List k}
    (hcs : cs.length = gs.length)
    (hy : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) y + K.val k f * y =
      listDot (cs.map (algebraMap k (Model k (n + 1)))) (gs.map (K.val k))) :
    ∃ ρ : (Model k n)[X], algebraMap (Model k n)[X] (Model k (n + 1)) X ^
        (specialReduce B m (normalReduce (nc := nc) v m f gs).a
            (normalReduce (nc := nc) v m f gs).bNum
          (normalReduce (nc := nc) v m f gs).bExp (normalReduce (nc := nc) v m f gs).Gs).s *
        (K.val k (n := n + 1) (K.evalGen
            ((normalReduce (nc := nc) v m f gs).h * (normalReduce (nc := nc) v m f gs).q)) * y) =
      algebraMap (Model k n)[X] (Model k (n + 1)) ρ := by
  cases m with
  | prim w₀ =>
    obtain ⟨p, hp⟩ := normalReduce_prim k v hk f gs hy
    exact ⟨p, by rw [specialReduce_s_prim, pow_zero, one_mul, hp]⟩
  | hexp w₀ => exact solution_special_hexp hB hk (hw w₀ rfl) f gs hcs hy

/-- `solve` at a step is exact: in an admissible tower, when the level below meets its
specification and `u` is a derivative for `θ = exp u`, `solveStep` describes exactly the
solutions of `y′ + f y = Σⱼ cⱼ gⱼ` in the model. -/
theorem solveStep_exact [CharZero R] [RationalRelations (K R nc)]
    [LawfulRationalRelations (K R nc)] {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    (hw : ∀ w₀, m = .hexp w₀ → ∃ u, K.der v u = w₀) (f : K R (nc + (n + 1)))
    (gs : List (K R (nc + (n + 1)))) : (solveStep B v m f gs).Exact k (m.tower v) f gs := by
  intro y cs hcs
  simp only [solveStep]
  set nr := normalReduce (nc := nc) v m f gs with hnr
  set sr := specialReduce B m nr.a nr.bNum nr.bExp nr.Gs with hsr
  set N := degreeBound B m sr.A sr.B sr.Hs with hN
  set ps := polyRdeA B.solve v m sr.A sr.B sr.Hs N with hps
  set θ := algebraMap (Model k n)[X] (Model k (n + 1)) X with hθ
  have hθ0 : θ ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hcsG : cs.length = nr.Gs.length := by
    rw [hnr, normalReduce_Gs_length]
    exact hcs
  have hcsH : cs.length = sr.Hs.length := by
    rw [hsr, specialReduce_Hs_length]
    exact hcsG
  have hA0 : Bridge.toPolynomial sr.A ≠ 0 :=
    specialReduce_A_ne_zero m B (normalReduce_a_ne_zero v m f gs) _ _ _
  have hex := polyRdeA_exact k v m hB.solve_exact hA0 sr.B sr.Hs N
  have hhq : K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) ≠ 0 :=
    val_evalGen_ne_zero k (toPolynomial_ne_zero.mp (by
      rw [Bridge.toPolynomial_mul]
      exact mul_ne_zero (toPolynomial_ne_zero.mpr (normalDen_ne_zero m _ _))
        (toPolynomial_ne_zero.mpr (weakNormalizer_ne_zero v m f))))
  have hdenv : K.val k (n := n + 1) (K.evalGen (DensePoly.monomial sr.s 1 * (nr.h * nr.q))) =
      θ ^ sr.s * K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) := by
    rw [K.evalGen_mul, map_mul, K.val_evalGen_polyVal k (DensePoly.monomial _ _),
      polyVal_monomial_one, map_pow]
  have htop : ∀ (ds : List k) (row : List (K R nc)),
      listDot ((List.replicate gs.length 0 ++ row).map (algebraMap (K R nc) k)) (cs ++ ds) =
        listDot (row.map (algebraMap (K R nc) k)) ds := by
    intro ds row
    rw [List.map_append, listDot_append (by simp [hcs]), List.map_replicate, map_zero,
      listDot_of_forall_zero (fun a ha => List.eq_of_mem_replicate ha), zero_add]
  have hrows₁_len : ∀ row ∈ sr.rows, (row.map (algebraMap (K R nc) k)).length ≤ cs.length :=
    fun row hrow => by
      rw [List.length_map, specialReduce_rows_length m B _ _ _ _ row hrow, hcsG]
  constructor
  · intro hy
    have hz := (normalReduce_iff k v m f gs y cs).mp hy
    have hrows₁ := special_rows_of_solution k v m B hk f gs hcs hy
    obtain ⟨ρ, hρ⟩ := special_poly_of_solution k v m hB hk hw f gs hcs hy
    simp only [← hnr] at hz hrows₁ hρ
    simp only [← hsr, ← hθ] at hrows₁ hρ
    have hr := (specialReduce_iff k v m B nr.a nr.bNum nr.bExp nr.Gs
      (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) cs hcsG hrows₁).mp hz
    rw [hρ, val_modelLA, listDot_algebraMap_polyVal] at hr
    have hpoly := IsFractionRing.injective (Model k n)[X] (Model k (n + 1)) hr
    have hdeg : ρ.natDegree ≤ N := degreeBound_spec hB m hk hw hA0 sr.B sr.Hs hpoly
    obtain ⟨ds, hds, hρds, hrows₂⟩ := (hex ρ cs hcsH hdeg).mp hpoly
    refine ⟨ds, by rw [List.length_map]; exact hds, ?_, ?_⟩
    · rw [listDot_join, ← hρds, ← hρ, hdenv]
      field_simp
    · intro row hrow
      rcases List.mem_append.mp hrow with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rw [listDot_append_right (hrows₁_len row h1)]
          exact hrows₁ row h1
        · exact hrows₂ row h2
      · obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp h3
        rw [htop]
        refine (topRows_spec k ps.basis N ds hds).mp (fun j hj => ?_) row' hrow'
        rw [← hρds]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)
  · rintro ⟨ds, hds, hyds, hrows⟩
    rw [List.length_map] at hds
    set ρ := listDot (ds.map fun d => C (algebraMap k (Model k n) d)) (ps.basis.map (polyVal k))
      with hρ
    have hdeg : ρ.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      refine (topRows_spec k ps.basis N ds hds).mpr fun row hrow => ?_
      have := hrows _ (List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩))
      rwa [htop] at this
    have hpoly := (hex ρ cs hcsH hdeg).mpr ⟨ds, hds, rfl, fun row hrow =>
      hrows row (List.mem_append_left _ (List.mem_append_right _ hrow))⟩
    have hrows₁ : ∀ row ∈ sr.rows, listDot (row.map (algebraMap (K R nc) k)) cs = 0 :=
      fun row hrow => by
        have := hrows row (List.mem_append_left _ (List.mem_append_left _ hrow))
        rwa [listDot_append_right (hrows₁_len row hrow)] at this
    have hρy : θ ^ sr.s * (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) =
        algebraMap (Model k n)[X] (Model k (n + 1)) ρ := by
      rw [hyds, listDot_join, ← hρ, hdenv]
      field_simp
    have hr : K.val k (n := n + 1) (K.evalGen sr.A) * modelDer
        (fun i => K.val k (n := n + 1) (m.tower v i))
          (θ ^ sr.s * (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y)) +
        K.val k (n := n + 1) (K.evalGen sr.B) * (θ ^ sr.s *
            (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y)) =
        listDot (cs.map (algebraMap k (Model k (n + 1))))
          (sr.Hs.map fun H => K.val k (n := n + 1) (K.evalGen H)) := by
      rw [hρy, val_modelLA, listDot_algebraMap_polyVal, hpoly]
    have hz := (specialReduce_iff k v m B nr.a nr.bNum nr.bExp nr.Gs
      (K.val k (n := n + 1) (K.evalGen (nr.h * nr.q)) * y) cs hcsG hrows₁).mpr hr
    exact (normalReduce_iff k v m f gs y cs).mpr hz

end Exact

end SympyProofs.Calculus.RischExpLog
