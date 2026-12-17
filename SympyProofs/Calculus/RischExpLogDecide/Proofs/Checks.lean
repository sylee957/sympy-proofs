module

public import SympyProofs.Calculus.RischExpLog.Proofs.Linear
public import SympyProofs.Calculus.RischExpLog.Proofs.Model
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Constants

/-! The checks of the constants find every relation in the field.

* **Derivations.** `jacobian t` is a derivation of the polynomials that sends `p(α)` to a multiple
  of it, so it is one of the representatives, and of their field of fractions by the quotient rule
  (`gammaDer`). `gammaLogDer t` is its logarithmic derivative (`gammaLogDer_eq`).
* **Exponentials.** When `expCheck` finds no relation, `z` is not a rational combination of the
  `zᵢ` (`expCheck_atom`).
* **Logarithms.** When `logCheck` finds none, no power of `w` is a constant times a product of
  powers of the `wᵢ`, by their logarithmic derivatives (`logCheck_atom`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory ConstField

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

/-- When `solveRows` finds no solution of rational rows with first coordinate `1`, every
rational vector with first coordinate `1` fails some row. -/
theorem solveRows_rat_none {rows : List (List ℚ)} {n : ℕ}
    (h : solveRows rows (n + 1) [1] = none) (a : List ℚ) (ha : a.length = n) :
    ∃ r ∈ rows, rowValue r (1 :: a) ≠ 0 := by
  obtain ⟨r, hr, hne⟩ := solveRows_none ℚ h (by simp) (1 :: a) (by simp [ha])
    fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp
  refine ⟨r, hr, fun h0 => hne ?_⟩
  rw [show r.map (algebraMap ℚ ℚ) = r by simp]
  exact h0

/-- A product of integer powers of nonzero elements is nonzero. -/
theorem prod_zpow_ne_zero : ∀ (xs : List (K Γ 0)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
    (List.zipWith (fun x k => x ^ k) xs ks).prod ≠ 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, k :: ks, h => by
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact mul_ne_zero (zpow_ne_zero k (h x List.mem_cons_self))
      (prod_zpow_ne_zero xs ks fun y hy => h y (List.mem_cons_of_mem x hy))

theorem zipWith_neg_sum (qs : List ℚ) (zs : List (K Γ 0)) :
    (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c) (qs.map fun q => -q) zs).sum =
      -(List.zipWith (fun (q : ℚ) (v : K Γ 0) => (q : K Γ 0) * v) qs zs).sum := by
  induction qs generalizing zs with
  | nil => simp
  | cons q qs ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, Rat.cast_neg]
      ring

/-- **No rational relation.** When `ratRelation` finds none, `z` is outside the `ℚ`-span of the
`zᵢ` in `K`. -/
theorem ratRelation_none {z : K Γ 0} {zs : List (K Γ 0)} (h : ratRelation z zs = none)
    (qs : List ℚ) (hq : qs.length = zs.length) :
    z ≠ (List.zipWith (fun (q : ℚ) (v : K Γ 0) => (q : K Γ 0) * v) qs zs).sum := by
  intro hz
  unfold ratRelation at h
  obtain ⟨r, hr, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h)
    (qs.map fun q => -q) (by simp [hq])
  have hall := (ratRows_iff_field (RingHom.id (K Γ 0)) (z :: zs)
    (1 :: qs.map fun q => -q) (by simp [hq])).2 (by
      simp only [List.zipWith_cons_cons, List.sum_cons, Rat.cast_one, one_mul, RingHom.id_apply]
      rw [zipWith_neg_sum, ← hz, add_neg_cancel])
  exact hne (hall r hr)

/-- The logarithmic derivative of `x^k`. -/
theorem logDer_zpow (D : Derivation ℤ (K Γ 0) (K Γ 0)) {x : K Γ 0} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rw [Derivation.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ hx]
  field_simp

/-- The logarithmic derivative of `Πᵢ xᵢ^{kᵢ}`. -/
theorem logDer_prod (D : Derivation ℤ (K Γ 0) (K Γ 0)) :
    ∀ (xs : List (K Γ 0)) (ks : List ℤ), (∀ x ∈ xs, x ≠ 0) →
      D (List.zipWith (fun x k => x ^ k) xs ks).prod /
          (List.zipWith (fun x k => x ^ k) xs ks).prod =
        (List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) xs ks).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, k :: ks, h => by
    have hx := h x List.mem_cons_self
    have hrest := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hp := prod_zpow_ne_zero xs ks hrest
    simp only [List.zipWith_cons_cons, List.prod_cons, List.sum_cons]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← logDer_prod D xs ks hrest,
      ← logDer_zpow D hx k]
    field_simp
    ring

/-- A rational constant has derivative `0`. -/
theorem der_ratCast (D : Derivation ℤ (K Γ 0) (K Γ 0)) (q : ℚ) : D (q : K Γ 0) = 0 := by
  have hq : ((q.den : ℤ) : K Γ 0) * (q : K Γ 0) = (q.num : K Γ 0) := by
    rw [Int.cast_natCast]
    exact_mod_cast Rat.den_mul_eq_num q
  have h := congrArg D hq
  rw [Derivation.leibniz, Derivation.map_intCast, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast q.den_ne_zero)

/-- `Σᵢ (−kᵢ / M) uᵢ = −(Σᵢ kᵢ uᵢ) / M`, for the logarithmic derivatives `uᵢ = D wᵢ / wᵢ`. -/
theorem zipWith_logCoeffs_sum (D : K Γ 0 → K Γ 0) {M : ℕ} (hM : (M : K Γ 0) ≠ 0) :
    ∀ (ks : List ℤ) (ws : List (K Γ 0)),
      (List.zipWith (fun (a : ℚ) (c : K Γ 0) => (a : K Γ 0) * c)
          (ks.map fun k : ℤ => -((k : ℚ) / M)) (ws.map fun v => D v / v)).sum =
        -(List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) ws ks).sum / M
  | [], _ => by simp
  | _ :: _, [] => by simp
  | k :: ks, v :: ws => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [zipWith_logCoeffs_sum D hM ks ws]
    push_cast
    field_simp
    ring

/-- **No multiplicative relation.** When `logRelation` finds none, no power `w^M` is a rational
times a product of integer powers of the `wᵢ` in the field. -/
theorem logRelation_none {w : Frac Γ 0} {ws : List (Frac Γ 0)} (h : logRelation w ws = none)
    (hw : K.mk w ≠ 0) (hws : ∀ v ∈ ws, K.mk v ≠ 0) {M : ℕ} (hM : M ≠ 0) (r : ℚ) (ks : List ℤ)
    (hks : ks.length = ws.length) :
    K.mk w ^ M ≠ (r : K Γ 0) * (List.zipWith (fun x k => x ^ k) (ws.map K.mk) ks).prod := by
  intro he
  unfold logRelation at h
  obtain ⟨row, hrow, hne⟩ := solveRows_rat_none (Option.map_eq_none_iff.1 h)
    (ks.map fun k : ℤ => -((k : ℚ) / M)) (by simp [hks])
  obtain ⟨t, -, hrow⟩ := List.mem_flatMap.1 hrow
  have hM' : (M : K Γ 0) ≠ 0 := by exact_mod_cast hM
  set D := gammaDer t
  have hD : ws.map (gammaLogDer t) = (ws.map K.mk).map fun v => D v / v := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => gammaLogDer_eq t (hws v hv)
  have hr0 : (r : K Γ 0) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact pow_ne_zero M hw he
  have hws' : ∀ v ∈ ws.map K.mk, v ≠ 0 := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hws u hu
  -- the logarithmic derivatives of the two sides
  have hlog : (M : K Γ 0) * (D (K.mk w) / K.mk w) =
      (List.zipWith (fun x (k : ℤ) => (k : K Γ 0) * (D x / x)) (ws.map K.mk) ks).sum := by
    have h1 := logDer_zpow D hw (M : ℤ)
    rw [zpow_natCast, he, Derivation.leibniz, der_ratCast, smul_zero, add_zero, smul_eq_mul,
      mul_div_mul_left _ _ hr0, logDer_prod D (ws.map K.mk) ks hws'] at h1
    rw [h1, Int.cast_natCast]
  have hall := (ratRows_iff_field (RingHom.id (K Γ 0))
    ((w :: ws).map (gammaLogDer t)) (1 :: ks.map fun k : ℤ => -((k : ℚ) / M)) (by simp [hks])).2 (by
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Rat.cast_one,
        one_mul, RingHom.id_apply, hD, gammaLogDer_eq t hw]
      rw [zipWith_logCoeffs_sum (fun v => D v) hM' ks (ws.map K.mk), ← hlog]
      field_simp
      ring)
  exact hne (hall row hrow)

/-- **A passing exponential.** Its `z` is outside the `ℚ`-span of the `z` of the earlier atoms
in the field. -/
theorem expCheck_atom {c : Expr} {z : K C.Γ 0} (h : expCheck C c z = .atom) :
    ∃ ts, terms C C.A = some ts ∧ ∀ qs : List ℚ, qs.length = ts.length →
      z ≠ (List.zipWith (fun (q : ℚ) (v : K C.Γ 0) => (q : K C.Γ 0) * v) qs
        (ts.map (·.zK))).sum := by
  unfold expCheck at h
  split at h
  · cases h
  rename_i ts hts
  split at h
  · rename_i hrel
    exact ⟨ts, hts, fun qs hq => ratRelation_none hrel qs (by simp [hq])⟩
  · dsimp only at h
    split_ifs at h

/-- **A passing logarithm.** No power of its argument is a rational times a product of integer
powers of the `e^z` of the earlier atoms that are not rational, in the field. -/
theorem logCheck_atom (hC : C.Valid) {a : Expr} {w : Frac C.Γ 0} (hw : K.mk w ≠ 0)
    (h : logCheck C a w = .atom) :
    ∃ ts, terms C C.A = some ts ∧ ∀ {M : ℕ}, M ≠ 0 → ∀ (r : ℚ) (ks : List ℤ),
      ks.length = (ts.filter fun t => (ratOfC t.wK).isNone).length →
      K.mk w ^ M ≠ (r : K C.Γ 0) * (List.zipWith (fun x k => x ^ k)
        ((ts.filter fun t => (ratOfC t.wK).isNone).map (·.wK)) ks).prod := by
  unfold logCheck at h
  split at h
  · cases h
  rename_i ts hts
  unfold logCheckOver at h
  dsimp only at h
  split at h
  · rename_i hrel
    refine ⟨ts, hts, fun hM r ks hks => ?_⟩
    have := logRelation_none hrel hw (fun v hv => ?_) hM r ks (by simpa using hks)
    · rwa [List.map_map] at this
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hg, hval⟩ := terms_good hC hts (List.mem_filter.1 ht).1
    intro h0
    have h1 := (hval 0).2
    rw [Term.wK, h0] at h1
    exact hg.w_ne 0 (h1.unique (hasValue_zero h1.alphaAt))
  · split at h
    · cases h
    · split_ifs at h
      split at h <;> cases h

end SympyProofs.Calculus.RischExpLogDecide
