module

public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Tower
public import SympyProofs.Calculus.RischExpLog.Proofs.Constants

/-! Elements of the field written back as expressions have their values.

* **Polynomials** (`polyE_hasValue`). `Σᵢ Pᵢ gⁱ` has the value of `P` at `g`, when its
  coefficients have theirs.
* **Elements** (`exprOfK_hasValue`). `exprOfK` has the value of the element where it is regular,
  when the expressions of the constants do.
* **Constants** (`constE_hasValue`). A constant is a polynomial in `α` over `ℚ(γ₁, …, γₘ)`, whose
  elements keep their values in the field of the constants (`HasValue.gammaEmbed`). So `constE`
  has the value of the constant, at every point of a tower too (`ofBase_hasValue_constE`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

namespace Expr

theorem regular_of_addE {a b : Expr} {s : ℝ} (h : (addE a b).Regular s) :
    a.Regular s ∧ b.Regular s := by
  unfold addE at h
  split_ifs at h with ha hb
  · subst ha; exact ⟨trivial, h⟩
  · subst hb; exact ⟨h, trivial⟩
  · exact h

theorem regular_of_mulE {a b : Expr} {s : ℝ} (h : (mulE a b).Regular s) :
    a.Regular s ∧ b.Regular s := by
  unfold mulE at h
  split_ifs at h with ha hb
  · subst ha; exact ⟨trivial, h⟩
  · subst hb; exact ⟨h, trivial⟩
  · exact h

theorem regular_of_scaleE {q : ℚ} {a : Expr} {s : ℝ} (hq : q ≠ 0) (h : (scaleE q a).Regular s) :
    a.Regular s := by
  unfold scaleE at h
  split_ifs at h with h0 h1
  · exact absurd h0 hq
  · exact h
  · split at h
    · trivial
    · split_ifs at h
      · exact ⟨trivial, h⟩
      · exact ⟨trivial, h.2⟩
    · exact h.2

theorem regular_of_sumE {es : List Expr} {s : ℝ} (h : (sumE es).Regular s) :
    ∀ e ∈ es, e.Regular s := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h' := regular_of_addE (by simpa [sumE] using h)
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h'.1
    · exact ih (by simpa [sumE] using h'.2) e' he'

theorem regular_of_powE {a : Expr} {k : ℤ} {s : ℝ} (hk : k ≠ 0) (h : (powE a k).Regular s) :
    a.Regular s ∧ (k < 0 → a.val s ≠ 0) := by
  unfold powE at h
  split_ifs at h with h0 h1
  · exact absurd h0 hk
  · subst h1; exact ⟨h, by omega⟩
  · exact h

end Expr

theorem pointOf_succ (as : List Expr) {N : ℕ} (s : ℝ) (i : Fin N) :
    pointOf as s i.succ = pointOf as.tail (N := N) s i := by
  cases as <;> simp [pointOf, List.getD_eq_getElem?_getD]

section PolyE

variable {Γ Γ' : Consts} {n n' : ℕ}

/-- **The value of `polyE`** where it is regular: that of the polynomial at `g`, with the
coefficients taken by `φ`. -/
theorem polyE_hasValue {v : Fin (Γ'.vars n') → ℂ} {φ : K Γ n →+* K Γ' n'} {θ : K Γ' n'}
    {coeffE : K Γ n → Expr} {g : Expr} {s : ℝ} (hθ : HasValue v θ (g.val s))
    (hc : ∀ c, (coeffE c).Regular s → HasValue v (φ c) ((coeffE c).val s))
    (Q : Hex.DensePoly (K Γ n)) (h : (polyE coeffE g Q).Regular s) :
    HasValue v ((toPolynomial Q).eval₂ φ θ) ((polyE coeffE g Q).val s) := by
  rw [eval₂_toPolynomial, polyE, Expr.val_sumE]
  have key : ∀ m, (∀ e ∈ (List.range m).filterMap (fun i => if Q.coeff i = 0 then none else
      some (Expr.mulE (coeffE (Q.coeff i)) (Expr.powE g i))), e.Regular s) →
      HasValue v (∑ i ∈ Finset.range m, φ (Q.coeff i) * θ ^ i)
        (((List.range m).filterMap (fun i => if Q.coeff i = 0 then none else
          some (Expr.mulE (coeffE (Q.coeff i)) (Expr.powE g i)))).map fun e => e.val s).sum := by
    intro m
    induction m with
    | zero => intro _; simpa using hasValue_zero hθ.alphaAt
    | succ m ihm =>
      intro hr
      rw [Finset.sum_range_succ, List.range_succ, List.filterMap_append, List.map_append,
        List.sum_append]
      rw [List.range_succ, List.filterMap_append] at hr
      refine (ihm fun e he => hr e (List.mem_append_left _ he)).add ?_
      by_cases hq : Q.coeff m = 0
      · simp only [hq, map_zero, zero_mul, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.map_nil, List.sum_nil]
        exact hasValue_zero hθ.alphaAt
      · have hm := hr (Expr.mulE (coeffE (Q.coeff m)) (Expr.powE g m))
          (List.mem_append_right _ (by simp [hq]))
        simp only [List.filterMap_cons, List.filterMap_nil, hq, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Expr.val_mulE, Expr.val_powE]
        exact (hc _ (Expr.regular_of_mulE hm).1).mul ((hθ.pow m).congr (zpow_natCast _ m).symm)
  exact key _ (Expr.regular_of_sumE h)

theorem hasX_polyE {coeffE : K Γ n → Expr} {g : Expr} (hc : ∀ c, (coeffE c).hasX = false)
    (hg : g.hasX = false) (Q : Hex.DensePoly (K Γ n)) : (polyE coeffE g Q).hasX = false := by
  refine Expr.hasX_sumE fun e he => ?_
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 he
  split_ifs at hi
  cases hi
  exact Expr.hasX_mulE (hc _) (Expr.hasX_powE hg)

end PolyE

section Elements

variable {Γ : Consts} {base : K Γ 0 → Expr}

/-- **Values of `exprOfK`.** Where the expression of an element is regular, it has its value, when
the expressions of the constants do. -/
theorem exprOfK_hasValue {s : ℝ} : ∀ (n : ℕ) (as : List Expr) (c : K Γ n),
    AlphaAt Γ (pointOf as s : Fin (Γ.vars n) → ℂ) →
      (∀ c, (base c).Regular s → HasValue (n := 0) (pointOf (as.drop n) s) c ((base c).val s)) →
      (exprOfK base n as c).Regular s → HasValue (pointOf as s) c ((exprOfK base n as c).val s)
  | 0, _, c, _, hb, h => hb c h
  | n + 1, as, c, hα, hb, h => by
    have ht : Fin.tail (pointOf as s : Fin (Γ.vars (n + 1)) → ℂ) = pointOf as.tail s :=
      funext fun i => pointOf_succ as s i
    have ih : ∀ c, (exprOfK base n as.tail c).Regular s → HasValue (n := n + 1) (pointOf as s)
        (K.liftHom c) ((exprOfK base n as.tail c).val s) := fun c hc => by
      rw [K.liftHom_apply]
      refine HasValue.lift (ht ▸ exprOfK_hasValue n as.tail c (ht ▸ alphaAt_succ.1 hα) ?_ hc)
      rwa [List.drop_tail]
    have hθ : HasValue (n := n + 1) (pointOf as s) (K.gen 0) ((as.headD (.rat 0)).val s) :=
      (hasValue_gen hα 0).congr (by cases as <;> simp [pointOf])
    have hc := K.join_split c
    rw [K.join, K.evalGen_eq_eval₂, K.evalGen_eq_eval₂] at hc
    unfold exprOfK at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1
    · have hv := polyE_hasValue hθ ih _ h
      rw [h1, toPolynomial_one, Polynomial.eval₂_one, div_one] at hc
      rwa [hc] at hv
    · have hv := (polyE_hasValue hθ ih _ h.1).div (polyE_hasValue hθ ih _ h.2.1) h.2.2
      rw [hc] at hv
      exact hv

/-- `exprOfK` over constants has no `x`. -/
theorem hasX_exprOfK (hb : ∀ c, (base c).hasX = false) : ∀ (n : ℕ) (as : List Expr),
    (∀ a ∈ as, a.hasX = false) → ∀ c : K Γ n, (exprOfK base n as c).hasX = false
  | 0, _, _, c => hb c
  | n + 1, as, has, c => by
    have hhead : (as.headD (.rat 0)).hasX = false := by
      cases as with
      | nil => rfl
      | cons a as => exact has a List.mem_cons_self
    have hpoly := hasX_polyE (hasX_exprOfK hb n as.tail fun a ha =>
      has a (List.mem_of_mem_tail ha)) hhead
    unfold exprOfK
    dsimp only
    split_ifs
    · exact hpoly _
    · simp only [Expr.hasX, hpoly, Bool.or_self]

end Elements

section Constants

variable {Γ : Consts}

/-- The value of `polyEmbed`. -/
theorem hasValue_polyEmbed {n : ℕ} {v : Fin (Γ.vars n) → ℂ} (hv : AlphaAt Γ v)
    (P : MvPolynomial (Fin (Γ.vars n)) ℤ) :
    HasValue v (K.polyEmbed P) (MvPolynomial.aeval v P) := by
  obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
  have h := RingHom.congr_fun (K.polyEmbed_comp (Γ := Γ) (n := n)) p
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, K.ofPolyHom_apply] at h
  rw [h]
  exact hasValue_ofPoly hv p

/-- **`ℚ(γ₁, …, γₘ)` keeps its values** in the field of the constants, at a point with the same
values of the `γ`s. -/
theorem HasValue.gammaEmbed {v : Fin ((Consts.free 0).vars Γ.m) → ℂ} {x : K (.free 0) Γ.m} {z : ℂ}
    (h : HasValue v x z) {w : Fin (Γ.vars 0) → ℂ} (hw : AlphaAt Γ (n := 0) w)
    (hvw : ∀ i : Fin Γ.m, v ((i.cast (Nat.zero_add Γ.m).symm).castSucc : Fin (0 + Γ.m + 1)) =
      w (i.castSucc : Fin (Γ.m + 0 + 1))) :
    HasValue (n := 0) w (gammaEmbed Γ x) z := by
  obtain ⟨hv, p, q, hq, rfl, rfl⟩ := h
  have key : ∀ p, HasValue (n := 0) w (RischExpLog.gammaEmbed Γ (K.ofPoly p)) (polyAt v p) := by
    intro p
    obtain ⟨P, hP⟩ := exists_gammaHom (HexMvPolyTheory.toMvPolynomial p)
    have h := RingHom.congr_fun (K.polyEmbed_comp (Γ := .free 0) (n := Γ.m)) p
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      HexMvPolyTheory.equiv_apply, K.ofPolyHom_apply] at h
    have h1 := hasValue_polyEmbed hv (MvPolynomial.rename (fun i =>
      ((i.cast (Nat.zero_add Γ.m).symm).castSucc : Fin (0 + Γ.m + 1))) P)
    have h2 := hasValue_polyEmbed hw (MvPolynomial.rename
      (fun i => (i.castSucc : Fin (Γ.m + 0 + 1))) P)
    have h3 := hasValue_ofPoly hv p
    rw [← h, ← hP] at h3
    rw [← h, ← hP, gammaEmbed_gammaHom, ← (h1.unique h3)]
    refine h2.congr ?_
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    exact congrArg (fun f => MvPolynomial.aeval f P) (funext fun i => (hvw i).symm)
  rw [map_div₀]
  exact (key p).div (key q) hq

/-- The point `0` of the constants of `free 0`. -/
theorem alphaAt_free {v : Fin ((Consts.free 0).vars 0) → ℂ} (hv : v 0 = 0) :
    AlphaAt (.free 0) (n := 0) v := by
  rw [alphaAt_zero_iff]
  simp only [toPolynomial_monomial, Polynomial.eval₂_monomial, pow_one]
  exact mul_eq_zero_of_right _ hv

variable {C : ConstField}

theorem ConstField.Valid.names_hasX (hC : C.Valid) : ∀ a ∈ C.names, a.hasX = false :=
  fun a h => (hC.const a h).1

/-- **Values of the constants as expressions.** Where `constE` of a constant is regular, it has
its value. -/
theorem constE_hasValue (hC : C.Valid) {s : ℝ} (c : K C.Γ 0) (h : (constE C c).Regular s) :
    HasValue (n := 0) (C.point s) c ((constE C c).val s) := by
  have h0 : ∀ i : Fin ((Consts.free 0).vars 0), (pointOf (C.A.drop C.Γ.m) s : _ → ℂ) i = 0 :=
    fun i => by simp [← hC.length, pointOf, Expr.val]
  have hα0 := alphaAt_free (h0 0)
  have hα : AlphaAt (.free 0) (pointOf C.A s : Fin ((Consts.free 0).vars C.Γ.m) → ℂ) :=
    hα0.ofBase fun i => by
      rw [h0]
      simp [pointOf, constVar, List.getD_eq_getElem?_getD, hC.length, Expr.val]
  have hv := polyE_hasValue (φ := gammaEmbed C.Γ) (θ := K.alpha)
    ((hasValue_gen (hC.alpha s) (Fin.last C.Γ.m)).congr (hC.point_last s))
    (fun c hc => ((exprOfK_hasValue C.Γ.m C.A c hα (fun c _ => by
      have h := hasValue_ratCast hα0 (K.toRat c)
      rwa [K.ratCast_toRat] at h) hc).gammaEmbed (hC.alpha s) fun i =>
        (congrFun (hC.point_castSucc s) i).symm)) (K.coords c) h
  rwa [(K.coords_spec c).1] at hv

/-- A constant as an expression has no `x`. -/
theorem hasX_constE (hC : ∀ a ∈ C.names, a.hasX = false) (c : K C.Γ 0) :
    (constE C c).hasX = false :=
  hasX_polyE (hasX_exprOfK (fun _ => rfl) _ _ fun a h => hC a (List.mem_append_left _ h))
    (hC _ (List.mem_append_right _ List.mem_cons_self)) _

/-- A constant in the field of a tower has the value of its expression. -/
theorem ofBase_hasValue_constE (hC : C.Valid) {gens : List Expr} {n : ℕ}
    (hlen : gens.length = n) (c : K C.Γ 0) {s : ℝ} (h : (constE C c).Regular s) :
    HasValue (pointOf (gens ++ [Expr.x] ++ C.names) s) (K.ofBase (n + 1) c)
      ((constE C c).val s) :=
  (constE_hasValue hC c h).ofBase (pointOf_constVar hlen s)

end Constants

end SympyProofs.Calculus.RischExpLogDecide
