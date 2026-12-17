module

public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Tower

/-! The rules of a dependent generator keep values on an open interval `U` around `x₀` where the
integrand and the right sides of the rules are regular.

* **Constants.** `exprOfK` of a constant has its value where it is regular
  (`exprOfK_hasValue`). A rule's constant is read in `K` as `ofBase` of a constant of the atoms,
  so its value at every point of the tower is the value of that expression.
* **Branches.** A logarithm `g` with `exp(d (g − Σⱼ cⱼ ηⱼ))` equal to a constant on `U` differs
  from `Σⱼ cⱼ ηⱼ` by a constant there (`eq_of_exp_mul_eq`): its derivative is `0`. That constant
  is its value at `x₀`, which `kappaAt` fixed. So the rules of dependent logarithms and of
  radicals hold on `U`.
* **Exponentials.** The rules of dependent exponentials hold at every point where both sides
  are regular, by `exp (a + b) = exp a exp b`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory Filter Topology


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

variable {pα : Hex.DensePoly ℤ}

section Constants

theorem pointOf_atoms (A : List Expr) (s : ℝ) :
    atomVal A s = (pointOf A s : Fin A.length → ℂ) := by
  funext i
  simp [atomVal, pointOf, List.getD_eq_getElem?_getD]

theorem pointOf_succ (as : List Expr) {N : ℕ} (s : ℝ) (i : Fin N) :
    pointOf as s i.succ = pointOf as.tail (N := N) s i := by
  cases as <;> simp [pointOf, List.getD_eq_getElem?_getD]

variable [Alpha pα]

/-- `alphaCoords` gives back the constant of `ℚ(α)`, evaluated at `α`. -/
theorem evalGen_alphaCoords (h : 0 < alphaDeg pα) (c : K 1) :
    K.evalGen (alphaCoords c) = c := by
  have := Alpha.root h
  have hP : toPolynomial (alphaCoords c) = (K.coordPoly c).map (Rat.castHom (K 0)) := by
    ext i
    rw [HexPolyTheory.coeff_toPolynomial, alphaCoords, Hex.DensePoly.coeff_ofCoeffs,
      Polynomial.coeff_map, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map]
    by_cases hi : i < alphaDeg pα
    · rw [List.getElem?_range hi, Option.map_some, Option.getD_some, K.coords_getD c hi]
      rfl
    · rw [List.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (K.coordPoly_spec c).2; omega),
        map_zero]
      rfl
  rw [K.evalGen_eq_eval₂, hP, Polynomial.eval₂_map]
  conv_rhs => rw [← (K.coordPoly_spec c).1, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext_rat _ _

/-- `splitK` gives an element back as a fraction. -/
theorem join_splitK : ∀ {n : ℕ} (c : K (n + 1)),
    K.evalGen (splitK c).1 / K.evalGen (splitK c).2 = c
  | 0, c => by
    unfold splitK
    split_ifs with h
    · rw [evalGen_alphaCoords h, show K.evalGen (1 : Hex.DensePoly (K 0)) = 1 by
        simp [K.evalGen_eq_eval₂], div_one]
    · have : AlphaFits pα 0 := ⟨Or.inl (by omega)⟩
      exact K.join_split c
  | _ + 1, c => K.join_split c

/-- The value of `polyE` of a polynomial over `K n`, at the newest generator. -/
theorem polyE_hasValue {n : ℕ} {as : List Expr} {s : ℝ}
    (hv : AlphaAt pα (pointOf as s : Fin (n + 1) → ℂ))
    (ih : ∀ c : K n, (exprOfK n as.tail c).Regular s →
      HasValue (pointOf as.tail s) c ((exprOfK n as.tail c).val s))
    (Q : Hex.DensePoly (K n)) (h : (polyE (exprOfK n as.tail) (as.headD (.rat 0)) Q).Regular s) :
    HasValue (pointOf as s) (K.evalGen Q)
      ((polyE (exprOfK n as.tail) (as.headD (.rat 0)) Q).val s) := by
  rw [K.evalGen_eq_sum, polyE, Expr.val_sumE]
  have key : ∀ m, (∀ e ∈ (List.range m).filterMap (fun i => if Q.coeff i = 0 then none else
      some (Expr.mulE (exprOfK n as.tail (Q.coeff i)) (Expr.powE (as.headD (.rat 0)) i))),
      e.Regular s) →
      HasValue (pointOf as s) (∑ i ∈ Finset.range m, K.lift (Q.coeff i) * K.gen 0 ^ i)
        (((List.range m).filterMap (fun i => if Q.coeff i = 0 then none else
          some (Expr.mulE (exprOfK n as.tail (Q.coeff i)) (Expr.powE (as.headD (.rat 0)) i)))).map
          fun e => e.val s).sum := by
    intro m
    induction m with
    | zero => intro _; simpa using hasValue_zero hv
    | succ m ihm =>
      intro hr
      rw [Finset.sum_range_succ, List.range_succ, List.filterMap_append, List.map_append,
        List.sum_append]
      rw [List.range_succ, List.filterMap_append] at hr
      refine (ihm fun e he => hr e (List.mem_append_left _ he)).add ?_
      by_cases hq : Q.coeff m = 0
      · have h0 : K.lift (0 : K n) = 0 := map_zero K.liftHom
        simp only [hq, h0, zero_mul, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.map_nil, List.sum_nil]
        exact hasValue_zero hv
      · have hm := hr (Expr.mulE (exprOfK n as.tail (Q.coeff m))
          (Expr.powE (as.headD (.rat 0)) m)) (List.mem_append_right _ (by simp [hq]))
        simp only [List.filterMap_cons, List.filterMap_nil, hq, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Expr.val_mulE, Expr.val_powE]
        have hm' := Expr.regular_of_mulE hm
        refine (HasValue.map K.liftHom Fin.succ
          (fun i => by rw [K.liftHom_apply, K.lift_gen]) (fun i => pointOf_succ as s i) hv
          (ih _ hm'.1)).mul ?_
        have hg := (hasValue_gen hv (0 : Fin (n + 1))).pow m
        refine hg.congr ?_
        cases as <;> simp [pointOf]
  exact key _ (Expr.regular_of_sumE h)

/-- **Values of `exprOfK`.** Where the expression of a constant is regular, it has its value. -/
theorem exprOfK_hasValue : ∀ (n : ℕ) (as : List Expr) (c : K n) {s : ℝ},
    AlphaAt pα (pointOf as s : Fin n → ℂ) → (exprOfK n as c).Regular s →
      HasValue (pointOf as s) c ((exprOfK n as c).val s)
  | 0, as, c, s, hv, _ => by
    simp only [exprOfK, Expr.val]
    have h := hasValue_ratCast hv (K.toRat c)
    rwa [K.ratCast_toRat] at h
  | n + 1, as, c, s, hα, h => by
    have ih := fun c => exprOfK_hasValue n as.tail c (s := s)
      (by convert hα.tail using 1; exact funext fun i => (pointOf_succ as s i).symm)
    have hc := join_splitK c
    unfold exprOfK at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1
    · have hv := polyE_hasValue hα ih _ h
      rw [h1, show K.evalGen (1 : Hex.DensePoly (K n)) = 1 by
        simp [K.evalGen_eq_eval₂], div_one] at hc
      rwa [hc] at hv
    · have hv := (polyE_hasValue hα ih _ h.1).div (polyE_hasValue hα ih _ h.2.1) h.2.2
      rw [hc] at hv
      exact hv

/-- `exprOfK` of a constant over the atoms has no `x`. -/
theorem hasX_exprOfK : ∀ (n : ℕ) (as : List Expr), (∀ a ∈ as, a.hasX = false) →
    ∀ c : K n, (exprOfK n as c).hasX = false
  | 0, _, _, _ => rfl
  | n + 1, as, has, c => by
    have hhead : (as.headD (.rat 0)).hasX = false := by
      cases as with
      | nil => rfl
      | cons a as => exact has a List.mem_cons_self
    have htail : ∀ a ∈ as.tail, a.hasX = false := fun a ha => has a (List.mem_of_mem_tail ha)
    have hpoly : ∀ Q : Hex.DensePoly (K n),
        (polyE (exprOfK n as.tail) (as.headD (.rat 0)) Q).hasX = false := by
      intro Q
      refine Expr.hasX_sumE fun e he => ?_
      obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 he
      split_ifs at hi
      cases hi
      unfold Expr.mulE Expr.powE
      split_ifs <;> simp only [Expr.hasX, hasX_exprOfK n as.tail htail, hhead, Bool.or_self]
    unfold exprOfK
    dsimp only
    split_ifs
    · exact hpoly _
    · simp only [Expr.hasX, hpoly, Bool.or_self]

/-- A constant of the atoms in the field of a tower has the value of its expression. -/
theorem ofBase_hasValue_exprOfK {A gens : List Expr} [AlphaFits pα A.length] {n : ℕ}
    (hlen : gens.length = n) (c : K A.length) {s : ℝ} (hα : AlphaAt pα (atomVal A s))
    (h : (exprOfK A.length A c).Regular s) :
    HasValue (pointOf (gens ++ [Expr.x] ++ A) s) (K.ofBase (A.length + (n + 1)) c)
      ((exprOfK A.length A c).val s) := by
  subst hlen
  refine (exprOfK_hasValue A.length A c (pointOf_atoms A s ▸ hα) h).ofBase fun i => ?_
  simp only [pointOf, Fin.val_addNat]
  rw [getD_vars_atom]
  simp [List.getD_eq_getElem?_getD]

end Constants

section Branches

/-- **Branches on an interval.** If `h` is differentiable on an open preconnected `U` and
`exp (d h)` is constant there, for some `d ≠ 0`, then `h` is constant on `U`. -/
theorem eq_of_exp_mul_eq {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U) {h : ℝ → ℂ}
    {d : ℂ} (hd : d ≠ 0) (hdiff : ∀ s ∈ U, DifferentiableAt ℝ h s) {E : ℂ}
    (hE : ∀ s ∈ U, Complex.exp (d * h s) = E) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    h s = h t := by
  refine hU.is_const_of_deriv_eq_zero hc (fun r hr => (hdiff r hr).differentiableWithinAt)
    (fun r hr => ?_) hs ht
  have h1 : HasDerivAt (fun r => Complex.exp (d * h r))
      (Complex.exp (d * h r) * (d * deriv h r)) r :=
    ((hdiff r hr).hasDerivAt.const_mul d).cexp
  have h2 : HasDerivAt (fun r => Complex.exp (d * h r)) 0 r := by
    apply (hasDerivAt_const r E).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hr] with q hq using hE q hq
  have := h1.unique h2
  simpa [Complex.exp_ne_zero, hd] using this

/-- The constant `R` of `κ` is regular where `κ` is. -/
theorem regular_of_kappaAt {x₀ : ℚ} {d : ℕ} {u R κ : Expr} (hd : d ≠ 0)
    (h : kappaAt x₀ d u R = some κ) {s : ℝ} (hκ : κ.Regular s) : R.Regular s := by
  unfold kappaAt at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold logLawRhs at hκ
  exact (Expr.regular_of_addE (Expr.regular_of_scaleE (by simpa using hd) hκ)).1

/-- **A rule fixed at `x₀`.** Let `κ` be read by `kappaAt` for `g − S`, with a constant `R`. If
`exp (d (g − S))` is `exp R` on an open preconnected `U` around `x₀`, where `g` and `S + κ` are
regular, then `g = S + κ` on `U`. -/
theorem rule_of_exp_eq {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U) {x₀ : ℚ}
    (hx₀ : (x₀ : ℝ) ∈ U) {d : ℕ} (hd : d ≠ 0) {g S R κ : Expr}
    (hκ : kappaAt x₀ d (.add g (.neg S)) R = some κ) (hR : R.hasX = false)
    (hreg : ∀ s ∈ U, g.Regular s ∧ (Expr.addE S κ).Regular s)
    (hexp : ∀ s ∈ U, Complex.exp (d * (g.val s - S.val s)) = Complex.exp (R.val x₀)) :
    ∀ s ∈ U, g.val s = (Expr.addE S κ).val s := by
  have hRr : ∀ s, R.Regular s := fun s => Expr.Regular.of_hasX R hR
    (regular_of_kappaAt hd hκ (Expr.regular_of_addE (hreg x₀ hx₀).2).2)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨-, hκv⟩ := kappaAt_spec hd hR hRr hκ (by
    simpa [Expr.val, sub_eq_add_neg] using hexp x₀ hx₀)
  intro s hs
  have hconst : (Expr.add g (.neg S)).val s = (Expr.add g (.neg S)).val x₀ := by
    refine eq_of_exp_mul_eq hU hc hd' (E := Complex.exp (R.val x₀)) (fun r hr => ?_)
      (fun r hr => ?_) hs hx₀
    · exact (Expr.hasDerivAt_val (.add g (.neg S))
        ⟨(hreg r hr).1, (Expr.regular_of_addE (hreg r hr).2).1⟩).differentiableAt
    · simpa [Expr.val, sub_eq_add_neg] using hexp r hr
  rw [Expr.val_addE, (hκv s).1, ← hconst]
  simp [Expr.val]

end Branches

section Relation

variable [Alpha pα] {A : List Expr}

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = .ok vs →
      ∀ (j : ℕ) a v, l[j]? = some a → vs[j]? = some v → f a = .ok v
  | [], vs, _, j, a, v, ha, _ => by simp at ha
  | a₀ :: l, vs, h, j, a, v, ha, hv => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i v₀ hv₀
      split at h
      · cases h
      · rename_i vs₀ hvs₀
        cases h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
          subst ha hv
          exact hv₀
        | succ j =>
          simp only [List.getElem?_cons_succ] at ha hv
          exact mapM_ok hvs₀ j a v ha hv

/-- A term of a relation over a tower: its generator is generator `j`, and `v` is the value of
its argument. -/
def RelTerm.Good (A : List Expr) (b : Built A.length) (t : RelTerm A.length b.n) : Prop :=
  b.gens[t.j]? = some t.gen ∧ evalIn A (n := b.n) b.gens t.gen.arg = .ok t.v

/-- How `extend` stops with rules: the argument read in the field below, and the rules of the
relation. -/
theorem Built.extend_rules {x₀ : ℚ} {b : Built A.length} {g : Expr} {ls : List (Expr × Expr)}
    (h : b.extend A x₀ g = .error (.rules ls)) :
    ∃ a, evalIn A (n := b.n) b.gens g.arg = .ok a ∧ b.relation A x₀ g a = .ok ls := by
  unfold Built.extend at h
  split at h
  · simp at h
  · rename_i a ha
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i rs hrs
          simp only [Except.error.injEq, Stop.rules.injEq] at h
          subst h
          exact ⟨a, ha, hrs⟩
        · simp at h

theorem Built.Steps.foldlM_rules {x₀ : ℚ} : ∀ (gs : List Expr) {b : Built A.length}
    {ls : List (Expr × Expr)}, Built.Steps A b → (∀ g ∈ gs, g.IsGen ∧ g.hasX = true) →
    gs.Nodup → (∀ g ∈ gs, g ∉ b.gens) →
    gs.foldlM (fun b g => b.extend A x₀ g) b = .error (.rules ls) →
    ∃ (b' : Built A.length) (g : Expr), Built.Steps A b' ∧
      (∀ g' ∈ b'.gens, g' ∈ b.gens ∨ g' ∈ gs) ∧ g ∈ gs ∧ b'.extend A x₀ g = .error (.rules ls)
  | [], b, ls, hb, _, _, _, h => by simp [List.foldlM, pure, Except.pure] at h
  | g :: gs, b, ls, hb, hgs, hnd, hng, h => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend A x₀ g with
    | error e =>
      simp only [hx, Except.error.injEq] at h
      subst h
      exact ⟨b, g, hb, fun g' h' => Or.inl h', List.mem_cons_self, hx⟩
    | ok b₁ =>
      simp only [hx] at h
      obtain ⟨hb₁, hg₁⟩ := hb.extend (hgs g List.mem_cons_self).1 (hgs g List.mem_cons_self).2
        (hng g List.mem_cons_self) hx
      obtain ⟨b', g', hb', hmem, hg', hx'⟩ :=
        Built.Steps.foldlM_rules gs hb₁ (fun g' h' => hgs g' (List.mem_cons_of_mem g h'))
          (List.nodup_cons.1 hnd).2 (Built.Steps.not_mem_cons hg₁ hnd hng) h
      refine ⟨b', g', hb', fun g'' h'' => ?_, List.mem_cons_of_mem g hg', hx'⟩
      rcases hmem g'' h'' with h'' | h''
      · rw [hg₁] at h''
        rcases List.mem_cons.1 h'' with rfl | h''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h''
      · exact Or.inr (List.mem_cons_of_mem g h'')

/-- **How `build` stops with rules**: a tower of generators of the integrand, a generator `g`
of it that fails its check, and the rules of its relation. -/
theorem build_rules {x₀ : ℚ} {e : Expr} {ls : List (Expr × Expr)}
    (h : build A x₀ e = .error (.rules ls)) :
    ∃ (b : Built A.length) (g : Expr) (a : K (A.length + (b.n + 1))), Built.Steps A b ∧
      (∀ g' ∈ b.gens, g'.IsGen ∧ ∀ t, e.Regular t → g'.Regular t) ∧
      g.IsGen ∧ (∀ t, e.Regular t → g.Regular t) ∧
      evalIn A (n := b.n) b.gens g.arg = .ok a ∧ b.relation A x₀ g a = .ok ls := by
  unfold build at h
  have hgen : ∀ g ∈ e.generators [], g.IsGen ∧ ∀ t, e.Regular t → g.Regular t := fun g hg =>
    (Expr.mem_generators e hg).resolve_left (by simp)
  split at h
  · rename_i s hs
    cases h
    obtain ⟨b, g, hb, hmem, hg, hx⟩ :=
      Built.Steps.foldlM_rules _ .x
        (fun g hg => ⟨(hgen g hg).1, (Expr.hasX_of_mem_generators e hg).resolve_left (by simp)⟩)
        (Expr.nodup_generators e List.nodup_nil) (fun _ _ => List.not_mem_nil) hs
    obtain ⟨a, ha, hr⟩ := Built.extend_rules hx
    refine ⟨b, g, a, hb, fun g' h' => ?_, (hgen g hg).1, (hgen g hg).2, ha, hr⟩
    rcases hmem g' h' with h' | h'
    · simp at h'
    · exact hgen g' h'
  · split at h <;> simp at h

/-- **The terms of a relation**: each is a generator of the tower with the value of its
argument; the rules are those of an exponential or of a logarithm. -/
theorem Built.relation_ok {x₀ : ℚ} {b : Built A.length} {g : Expr}
    {a : K (A.length + (b.n + 1))} {ls : List (Expr × Expr)}
    (h : b.relation A x₀ g a = .ok ls) :
    ∃ terms : List (RelTerm A.length b.n), (∀ t ∈ terms, t.Good A b) ∧
      (g.isExp = true ∧ expRules A x₀ b.gens g a terms = .ok ls ∨
        g.isExp = false ∧ logRules A x₀ g a terms = .ok ls) := by
  unfold Built.relation at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i vs hvs
    split at h
    · cases h
    · rename_i x hx
      refine ⟨List.map (fun x : (Expr × K (A.length + (b.n + 1)) × ℚ) × ℕ =>
        (⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ : RelTerm A.length b.n))
        (b.gens.zip (vs.zip (List.map (fun s => -K.toRat s) (List.drop 1 x)))).zipIdx,
        fun t ht => ?_, ?_⟩
      · obtain ⟨⟨⟨h', v, c⟩, j⟩, hp, rfl⟩ := List.mem_map.1 ht
        have hz := List.mem_zipIdx_iff_getElem?.1 hp
        obtain ⟨hz1, hz2⟩ := List.getElem?_zip_eq_some.1 hz
        obtain ⟨hz2, -⟩ := List.getElem?_zip_eq_some.1 hz2
        exact ⟨hz1, mapM_ok hvs j h' v hz1 hz2⟩
      · split_ifs at h with he hw
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨by simpa using he, h⟩

end Relation

section Terms

variable [Alpha pα] {A : List Expr} {b : Built A.length} {t : RelTerm A.length b.n} {s : ℝ}

theorem RelTerm.Good.isGen (ht : t.Good A b) (hgens : ∀ g ∈ b.gens, g.IsGen) : t.gen.IsGen :=
  hgens _ (List.mem_of_getElem? ht.1)

theorem RelTerm.Good.regular (ht : t.Good A b) (hreg : ∀ g ∈ b.gens, g.Regular s) :
    t.gen.Regular s :=
  hreg _ (List.mem_of_getElem? ht.1)

/-- The variable of a generator has its value. -/
theorem RelTerm.Good.hasValue_var [AlphaFits pα A.length] (hb : Built.Steps A b)
    (hα : AlphaAt pα (atomVal A s)) (ht : t.Good A b) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s)
      (K.gen (Fin.ofNat (A.length + b.n + 1) t.j)) (t.gen.val s) := by
  have hj : t.j < b.gens.length := (List.getElem?_eq_some_iff.1 ht.1).1
  refine (hasValue_gen (pointOf_alpha hb.length hα) _).congr ?_
  simp only [pointOf, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by have := hb.length; omega), getD_vars_gen hj]
  rw [(List.getElem?_eq_some_iff.1 ht.1).2]

theorem RelTerm.Good.hasValue_v [AlphaFits pα A.length] (hb : Built.Steps A b)
    (hα : AlphaAt pα (atomVal A s)) (ht : t.Good A b)
    (hr : t.gen.arg.Regular s) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) t.v (t.gen.arg.val s) :=
  evalIn_hasValue A hb.length hα _ ht.2 hr

/-- `η` of a term has the value of its expression. -/
theorem RelTerm.Good.hasValue_eta [AlphaFits pα A.length] (hb : Built.Steps A b)
    (hα : AlphaAt pα (atomVal A s)) (ht : t.Good A b) (hg : t.gen.IsGen)
    (hr : t.gen.Regular s) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) t.eta (t.etaE.val s) := by
  unfold RelTerm.eta RelTerm.etaE
  rcases hg with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [hu, Expr.isExp, ↓reduceIte]
    rw [← hu]
    exact ht.hasValue_v (s := s) hb hα (by rw [hu]; rw [hu] at hr; exact hr)
  · simp only [hu, Expr.isExp, Bool.false_eq_true, ↓reduceIte]
    rw [← hu]
    exact ht.hasValue_var hb hα

/-- `e^η` of a term has the value of its expression. -/
theorem RelTerm.Good.hasValue_expEta [AlphaFits pα A.length] (hb : Built.Steps A b)
    (hα : AlphaAt pα (atomVal A s)) (ht : t.Good A b)
    (hg : t.gen.IsGen) (hr : t.gen.Regular s) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) t.expEta (t.expEtaE.val s) := by
  unfold RelTerm.expEta RelTerm.expEtaE
  rcases hg with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [hu, Expr.isExp, ↓reduceIte]
    rw [← hu]
    exact ht.hasValue_var hb hα
  · simp only [hu, Expr.isExp, Bool.false_eq_true, ↓reduceIte]
    rw [← hu]
    exact ht.hasValue_v (s := s) hb hα (by rw [hu]; rw [hu] at hr; exact hr.1)

theorem RelTerm.exp_etaE (hg : t.gen.IsGen) (hr : t.gen.Regular s) :
    Complex.exp (t.etaE.val s) = t.expEtaE.val s := by
  unfold RelTerm.etaE RelTerm.expEtaE
  rcases hg with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp [hu, Expr.isExp, Expr.arg, Expr.val]
  · rw [hu] at hr
    simp only [hu, Expr.isExp, Bool.false_eq_true, ↓reduceIte, Expr.arg, Expr.val]
    exact Complex.exp_log (LogRegularAt.ne_zero hr.2)

theorem RelTerm.expEtaE_ne_zero (hg : t.gen.IsGen) (hr : t.gen.Regular s) :
    t.expEtaE.val s ≠ 0 := by
  rw [← RelTerm.exp_etaE hg hr]
  exact Complex.exp_ne_zero _

end Terms

section Den

variable [Alpha pα] {m n : ℕ}

theorem foldl_lcm_dvd : ∀ (l : List (RelTerm m n)) (acc : ℕ),
    acc ∣ l.foldl (fun l t => Nat.lcm l t.c.den) acc ∧
      ∀ t ∈ l, t.c.den ∣ l.foldl (fun l t => Nat.lcm l t.c.den) acc
  | [], acc => ⟨dvd_rfl, by simp⟩
  | t :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_lcm_dvd l (Nat.lcm acc t.c.den)
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, fun t' ht' => ?_⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 t' ht'

theorem foldl_lcm_ne_zero : ∀ (l : List (RelTerm m n)) (acc : ℕ), acc ≠ 0 →
    l.foldl (fun l t => Nat.lcm l t.c.den) acc ≠ 0
  | [], _, h => h
  | t :: l, _, h => foldl_lcm_ne_zero l _ (Nat.lcm_ne_zero h t.c.den_nz)

theorem relDen_ne_zero (terms : List (RelTerm m n)) : relDen terms ≠ 0 :=
  foldl_lcm_ne_zero terms 1 one_ne_zero

theorem den_dvd_relDen {terms : List (RelTerm m n)} {t : RelTerm m n} (ht : t ∈ terms) :
    t.c.den ∣ relDen terms :=
  (foldl_lcm_dvd terms 1).2 t ht

/-- A rational times a multiple of its denominator is an integer. -/
theorem num_mul_of_den_dvd {q : ℚ} {k : ℕ} (h : q.den ∣ k) :
    (((q * k).num : ℤ) : ℂ) = (q : ℂ) * k := by
  obtain ⟨r, rfl⟩ := h
  have hq : q * ((q.den * r : ℕ) : ℚ) = ((q.num * r : ℤ) : ℚ) := by
    nth_rewrite 1 [← Rat.num_div_den q]
    have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    push_cast
    field_simp
  rw [hq, Rat.num_intCast]
  have := congrArg (fun x : ℚ => (x : ℂ)) hq
  push_cast at this ⊢
  rw [← this]

end Den

section LogRule

variable [Alpha pα] {A : List Expr} {b : Built A.length}

/-- `exp(−d Σⱼ cⱼ ηⱼ)` is `Πⱼ (e^{ηⱼ})^{−d cⱼ}` when `d` is a common denominator. -/
theorem exp_neg_sum_terms {d : ℕ} {s : ℝ} : ∀ (l : List (RelTerm A.length b.n)),
    (∀ t ∈ l, t.c.den ∣ d ∧ t.gen.IsGen ∧ t.gen.Regular s) →
    Complex.exp (-(d * (l.map fun t => (t.c : ℂ) * t.etaE.val s).sum)) =
      (l.map fun t => t.expEtaE.val s ^ (-(t.c * (d : ℚ)).num)).prod
  | [], _ => by simp
  | t :: l, h => by
    obtain ⟨hd, hg, hr⟩ := h t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
      ← exp_neg_sum_terms l (fun t' ht' => h t' (List.mem_cons_of_mem t ht')),
      ← RelTerm.exp_etaE hg hr, ← Complex.exp_int_mul, ← Complex.exp_add, Int.cast_neg,
      num_mul_of_den_dvd hd]
    congr 1
    ring

/-- The value of a sum of terms `Σⱼ cⱼ ηⱼ`. -/
theorem val_sum_terms (l : List (RelTerm A.length b.n)) (s : ℝ) :
    (Expr.sumE (l.map fun t => Expr.scaleE t.c t.etaE)).val s =
      (l.map fun t => (t.c : ℂ) * t.etaE.val s).sum := by
  rw [Expr.val_sumE, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Expr.val_scaleE]

/-- The value of a constant `λ` of a rule: `exp R` for `R = log (exprOfK λ)`, or `0` when
`λ = 1`, where the rule is regular. -/
theorem hasValue_ofBase_const [AlphaFits pα A.length] (hA : AtomsOK pα A) (hb : Built.Steps A b)
    {lc : K A.length}
    {x₀ s : ℝ} (hR : (if lc = 1 then Expr.rat 0 else .log (exprOfK A.length A lc)).Regular x₀) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) (K.ofBase (A.length + (b.n + 1)) lc)
      (Complex.exp ((if lc = 1 then Expr.rat 0 else .log (exprOfK A.length A lc)).val x₀)) := by
  split_ifs at hR ⊢ with h1
  · subst h1
    rw [← K.ofBaseHom_apply, map_one]
    simpa [Expr.val] using hasValue_one (pointOf_alpha hb.length (hA.alpha s))
  · have hAx : ∀ a ∈ A, a.hasX = false := fun a h => (hA.const a h).1
    have hE := hasX_exprOfK A.length A hAx lc
    have hv := ofBase_hasValue_exprOfK hb.length lc (hA.alpha s)
      (Expr.Regular.of_hasX _ hE hR.1 (s := s))
    rw [Expr.val_eq_of_hasX _ hE s x₀] at hv
    simpa [Expr.val, Complex.exp_log (LogRegularAt.ne_zero hR.2)] using hv

/-- **The rule of a dependent logarithm** `log a = Σⱼ cⱼ ηⱼ + κ` holds on an open preconnected
`U` around `x₀` where the generators and the rule are regular. -/
theorem logRules_holds [AlphaFits pα A.length] (hA : AtomsOK pα A) (hb : Built.Steps A b)
    (hgens : ∀ g ∈ b.gens, g.IsGen)
    {x₀ : ℚ} {g : Expr} {a : K (A.length + (b.n + 1))} {terms : List (RelTerm A.length b.n)}
    (hterms : ∀ t ∈ terms, t.Good A b) (hg : g.isExp = false) (hgg : g.IsGen)
    (ha : evalIn A (n := b.n) b.gens g.arg = .ok a) {ls : List (Expr × Expr)}
    (h : logRules A x₀ g a terms = .ok ls) {U : Set ℝ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hx₀ : (x₀ : ℝ) ∈ U)
    (hreg : ∀ s ∈ U, (∀ g' ∈ b.gens, g'.Regular s) ∧ g.Regular s ∧ ∀ l ∈ ls, l.2.Regular s) :
    ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s := by
  obtain ⟨u, rfl⟩ : ∃ u, g = .log u := by
    rcases hgg with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp [Expr.isExp] at hg
    · exact ⟨u, rfl⟩
  unfold logRules at h
  split at h
  · cases h
  · rename_i lc hlc
    dsimp only at h
    split at h
    · cases h
    · rename_i κ hκ
      cases h
      intro l hl s hs
      simp only [List.mem_singleton] at hl
      subst hl
      have hAx : ∀ a ∈ A, a.hasX = false := fun a h => (hA.const a h).1
      have hRx : (if lc = 1 then Expr.rat 0 else .log (exprOfK A.length A lc)).hasX = false := by
        split_ifs
        · rfl
        · simpa [Expr.hasX] using hasX_exprOfK A.length A hAx lc
      have hRr := regular_of_kappaAt (relDen_ne_zero terms) hκ
        (Expr.regular_of_addE ((hreg x₀ hx₀).2.2 _ List.mem_cons_self)).2
      refine rule_of_exp_eq hU hc hx₀ (relDen_ne_zero terms) hκ hRx
        (fun r hr => ⟨(hreg r hr).2.1, (hreg r hr).2.2 _ List.mem_cons_self⟩) (fun r hr => ?_) s hs
      obtain ⟨hgr, hur, -⟩ := hreg r hr
      have hvR := hasValue_ofBase_const (s := r) hA hb hRr
      rw [constValue_some hlc] at hvR
      refine (HasValue.unique ?_ hvR)
      unfold logLam
      refine (((evalIn_hasValue A hb.length (hA.alpha r) _ ha hur.1).pow _).mul
        (HasValue.list_prod hvR.alphaAt (g := fun t =>
          t.expEtaE.val r ^ (-(t.c * (relDen terms : ℚ)).num)) fun t ht => ?_)).congr ?_
      · have hgt := (hterms t ht).isGen hgens
        have hrt := (hterms t ht).regular hgr
        exact ((hterms t ht).hasValue_expEta hb (hA.alpha r) hgt hrt).zpow _
          fun _ => RelTerm.expEtaE_ne_zero hgt hrt
      · rw [val_sum_terms, ← exp_neg_sum_terms terms fun t ht =>
          ⟨den_dvd_relDen ht, (hterms t ht).isGen hgens, (hterms t ht).regular hgr⟩,
          show ((relDen terms : ℕ) : ℂ) * ((Expr.log u).val r -
            (terms.map fun t => (t.c : ℂ) * t.etaE.val r).sum) =
            (relDen terms : ℕ) * Complex.log (u.val r) +
            -((relDen terms : ℕ) * (terms.map fun t => (t.c : ℂ) * t.etaE.val r).sum) by
          simp only [Expr.val]; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log (LogRegularAt.ne_zero hur.2)]
        rfl

end LogRule

section RadicalRule

variable [Alpha pα] {A : List Expr} {b : Built A.length}

/-- A product of powers is regular where the factors with nonzero exponents are regular and
nonzero. -/
theorem regular_prodPow' {fs : List (Expr × ℤ)} {s : ℝ}
    (h : ∀ f ∈ fs, f.2 ≠ 0 → f.1.Regular s ∧ f.1.val s ≠ 0) : (Expr.prodPow fs).Regular s := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    refine Expr.regular_mulE ?_ (ih fun f' hf' => h f' (List.mem_cons_of_mem f hf'))
    by_cases h0 : f.2 = 0
    · simp only [Expr.powE, h0, ↓reduceIte]
      trivial
    · have hf := h f List.mem_cons_self h0
      exact Expr.regular_powE hf.1 hf.2

theorem signAt_spec {x₀ : ℚ} {f z : Expr} {neg : Bool} (h : signAt x₀ f = some (z, neg)) :
    (neg = false ∧ z = f) ∨ (neg = true ∧ z = .neg f) := by
  obtain ⟨B, -, h⟩ := Option.map_eq_some_iff.1 h
  split_ifs at h
  · exact Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
  · exact Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩

/-- The factors of a radical against the logarithms of their multiples `ζᵢ fᵢ`, `ζᵢ = ±1`:
`Πᵢ fᵢ^{kᵢ} exp(−Σᵢ kᵢ log(ζᵢ fᵢ))` is `−1` to the number of odd `kᵢ` with `ζᵢ = −1`. A factor
with `kᵢ ≠ 0` is regular and nonzero where its logarithm is regular. -/
theorem radical_prod {x₀ : ℚ} {s : ℝ} : ∀ (L : List (Expr × ℤ)) (Z : List ((Expr × Bool) × ℤ)),
    L.mapM (fun p => (signAt x₀ p.1).map fun z => (z, p.2)) = some Z →
    (∀ z ∈ Z, z.2 ≠ 0 → (Expr.log z.1.1).Regular s) →
    (∀ p ∈ L, p.2 ≠ 0 → p.1.Regular s ∧ p.1.val s ≠ 0) ∧
    (L.map fun p => p.1.val s ^ p.2).prod *
      Complex.exp (-(Z.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val s)).sum) =
      (-1) ^ (Z.filter fun z => z.1.2 && z.2 % 2 != 0).length
  | [], Z, h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | p :: L, Z, h, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨⟨z, neg⟩, hz, rfl⟩, Z', hZ', rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := radical_prod L Z' hZ' fun z' hz' => hr z' (List.mem_cons_of_mem _ hz')
    have hsign := signAt_spec hz
    have hp : p.2 ≠ 0 → p.1.Regular s ∧ p.1.val s ≠ 0 := by
      intro h0
      have hl := hr _ List.mem_cons_self h0
      have hne := LogRegularAt.ne_zero hl.2
      rcases hsign with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨hl.1, hne⟩
      · exact ⟨hl.1, fun h => hne (by simp [Expr.val, h])⟩
    refine ⟨fun p' hp' => ?_, ?_⟩
    · rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hp
      · exact ih1 p' hp'
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, neg_add, Complex.exp_add,
        List.filter_cons]
      have key : p.1.val s ^ p.2 * Complex.exp (-((p.2 : ℂ) * Complex.log (z.val s))) =
          if (neg && p.2 % 2 != 0) = true then -1 else 1 := by
        by_cases h0 : p.2 = 0
        · simp [h0]
        · have hne := (hp h0).2
          rw [← neg_mul, ← Int.cast_neg, Complex.exp_int_mul]
          rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Complex.exp_log hne, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hne)]
            simp
          · have hne' : -p.1.val s ≠ 0 := neg_ne_zero.2 hne
            simp only [Expr.val]
            rw [Complex.exp_log hne', zpow_neg, neg_eq_neg_one_mul, mul_zpow, mul_inv,
              ← mul_assoc, mul_comm (p.1.val s ^ p.2), mul_assoc,
              mul_inv_cancel₀ (zpow_ne_zero _ hne), mul_one]
            rcases Int.emod_two_eq_zero_or_one p.2 with he | he
            · simp [he, Even.neg_one_zpow (Int.even_iff.2 he)]
            · simp [he, Odd.neg_one_zpow (Int.odd_iff.2 he)]
      calc p.1.val s ^ p.2 * (L.map fun p => p.1.val s ^ p.2).prod *
            (Complex.exp (-((p.2 : ℂ) * Complex.log (z.val s))) *
              Complex.exp (-(Z'.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val s)).sum))
          = (p.1.val s ^ p.2 * Complex.exp (-((p.2 : ℂ) * Complex.log (z.val s)))) *
            ((L.map fun p => p.1.val s ^ p.2).prod *
              Complex.exp (-(Z'.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val s)).sum)) := by
            ring
        _ = _ := by
            rw [key, ih2]
            split_ifs <;> simp [pow_succ]

/-- **The rule of a radical** `log a = Σᵢ kᵢ log(ζᵢ fᵢ) + Σⱼ eⱼ uⱼ + κ` holds on an open
preconnected `U` around `x₀` where `log a` and the rule are regular. -/
theorem radicalRule_holds [AlphaFits pα A.length] (hA : AtomsOK pα A) (hb : Built.Steps A b)
    {x₀ : ℚ} {u : Expr}
    {v : K (A.length + (b.n + 1))} (hv : evalIn A (n := b.n) b.gens u = .ok v)
    {l : Expr × Expr} (h : radicalRule A x₀ (n := b.n) b.gens (.log u) v = .ok l) {U : Set ℝ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hx₀ : (x₀ : ℝ) ∈ U)
    (hreg : ∀ s ∈ U, (Expr.log u).Regular s ∧ l.2.Regular s) :
    ∀ s ∈ U, l.1.val s = l.2.val s := by
  unfold radicalRule at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · rename_i F hF
    split at h
    · rename_i w hw
      split_ifs at h with hcheck
      split at h
      · rename_i zs hzs
        split at h
        · cases h
        · rename_i κ hκ
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hAx : ∀ a ∈ A, a.hasX = false := fun a h => (hA.const a h).1
          have hRr := regular_of_kappaAt one_ne_zero hκ (Expr.regular_of_addE (hreg x₀ hx₀).2).2
          refine rule_of_exp_eq hU hc hx₀ one_ne_zero hκ ?_ (fun r hr => hreg r hr)
            (fun r hr => ?_)
          · split_ifs
            · rfl
            · simpa [Expr.hasX] using hasX_exprOfK A.length A hAx _
          obtain ⟨hur, hlr⟩ := hreg r hr
          have hS := (Expr.regular_of_addE hlr).1
          have hS1 := Expr.regular_of_sumE (Expr.regular_of_addE hS).1
          have hS2 := Expr.regular_of_sumE (Expr.regular_of_addE hS).2
          have hzreg : ∀ z ∈ zs, z.2 ≠ 0 → (Expr.log z.1.1).Regular r := fun z hz h0 =>
            Expr.regular_of_scaleE (by exact_mod_cast h0) (hS1 _ (List.mem_map_of_mem hz))
          obtain ⟨hL, hprod⟩ := radical_prod F.logs zs hzs hzreg
          have hE : ∀ p ∈ F.exps, p.2 ≠ 0 → p.1.Regular r := fun p hp h0 =>
            Expr.regular_of_scaleE (by exact_mod_cast h0) (hS2 _ (List.mem_map_of_mem hp))
          have hback : (Expr.prodPow (F.logs ++ F.exps.map fun p => (Expr.exp p.1, p.2))).Regular
              r := by
            refine regular_prodPow' fun f hf h0 => ?_
            rcases List.mem_append.1 hf with hf | hf
            · exact hL f hf h0
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
              exact ⟨hE p hp h0, Complex.exp_ne_zero _⟩
          have hw' := evalIn_hasValue A hb.length (hA.alpha r) _ hw hback
          have hv' := evalIn_hasValue A hb.length (hA.alpha r) _ hv hur.1
          have hc' := hasValue_ofBase_const (s := r) hA hb hRr
          set neg := (zs.filter fun z => z.1.2 && z.2 % 2 != 0).length
          have hsq : ((-1 : K A.length) ^ neg) * (-1) ^ neg = 1 := by
            rw [← mul_pow]; simp
          have hFc : K.ofBase (A.length + (b.n + 1)) F.c =
              K.ofBase (A.length + (b.n + 1)) (F.c * (-1) ^ neg) * (-1) ^ neg := by
            rw [← K.ofBaseHom_apply, ← K.ofBaseHom_apply,
              show (-1 : K (A.length + (b.n + 1))) = K.ofBaseHom (b.n + 1) (-1) by simp,
              ← map_pow, ← map_mul, mul_assoc, hsq, mul_one]
          have hm1 : HasValue (pointOf (b.gens ++ [Expr.x] ++ A) r)
              ((-1 : K (A.length + (b.n + 1))) ^ neg) ((-1) ^ neg) := by
            simpa using (hasValue_intCast hw'.alphaAt (-1)).pow neg
          rw [hFc] at hcheck
          have hu := hv'.unique (hcheck ▸ (hc'.mul hm1).mul hw')
          rw [Expr.val_prodPow, List.map_append, List.prod_append, List.map_map] at hu
          simp only [Expr.val_addE, Expr.val, Expr.val_sumE, List.map_map]
          have hS1v : List.map ((fun e => e.val r) ∘ fun z => Expr.scaleE (z.2 : ℚ) z.1.1.log) zs =
              zs.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val r) := by
            apply List.map_congr_left
            intro z _
            simp [Expr.val_scaleE, Expr.val]
          have hS2v : List.map ((fun e => e.val r) ∘ fun p => Expr.scaleE (p.2 : ℚ) p.1) F.exps =
              F.exps.map fun p => (p.2 : ℂ) * p.1.val r := by
            apply List.map_congr_left
            intro p _
            simp [Expr.val_scaleE]
          set PL := (List.map (fun f => f.1.val r ^ f.2) F.logs).prod
          set PE := (List.map ((fun f => f.1.val r ^ f.2) ∘ fun p => (p.1.exp, p.2)) F.exps).prod
          set X := Complex.exp (-(List.map (fun z => ↑z.2 * Complex.log (z.1.1.val r)) zs).sum)
          have hPE : Complex.exp (F.exps.map fun p => (p.2 : ℂ) * p.1.val r).sum = PE := by
            rw [Complex.exp_list_sum, List.map_map]
            apply congrArg
            apply List.map_congr_left
            intro p _
            simp [Expr.val, Complex.exp_int_mul]
          have hPE0 : PE ≠ 0 := by rw [← hPE]; exact Complex.exp_ne_zero _
          have hu0 : u.val r ≠ 0 := LogRegularAt.ne_zero hur.2
          rw [hS1v, hS2v, show ((1 : ℕ) : ℂ) * (Complex.log (u.val r) -
              ((zs.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val r)).sum +
                (F.exps.map fun p => (p.2 : ℂ) * p.1.val r).sum)) =
              Complex.log (u.val r) + -(zs.map fun z => (z.2 : ℂ) * Complex.log (z.1.1.val r)).sum +
                -(F.exps.map fun p => (p.2 : ℂ) * p.1.val r).sum by push_cast; ring,
            Complex.exp_add, Complex.exp_add, Complex.exp_log hu0,
            Complex.exp_neg (F.exps.map fun p => (p.2 : ℂ) * p.1.val r).sum, hPE, hu]
          have key : ∀ E : ℂ, E * (-1) ^ neg * (PL * PE) * X * PE⁻¹ = E := fun E => by
            calc _ = E * ((-1) ^ neg * (PL * X)) * (PE * PE⁻¹) := by ring
              _ = E := by rw [hprod, mul_inv_cancel₀ hPE0, ← mul_pow]; simp
          exact key _
      · cases h
    · cases h
  · cases h

end RadicalRule

section ExpRule

variable [Alpha pα]

theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = .ok vs → ∀ v ∈ vs, ∃ a ∈ l, f a = .ok v
  | [], vs, h, v, hv => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp at hv
  | a₀ :: l, vs, h, v, hv => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i v₀ hv₀
      split at h
      · cases h
      · rename_i vs₀ hvs₀
        cases h
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨a₀, List.mem_cons_self, hv₀⟩
        · obtain ⟨a, ha, hfa⟩ := mapM_ok_mem hvs₀ v hv
          exact ⟨a, List.mem_cons_of_mem a₀ ha, hfa⟩

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → ∀ v ∈ vs, ∃ a ∈ l, f a = some v
  | [], vs, h, v, hv => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp at hv
  | a₀ :: l, vs, h, v, hv => by
    simp only [List.mapM_cons, Bind.bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨v₀, hv₀, vs₀, hvs₀, rfl⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨a₀, List.mem_cons_self, hv₀⟩
    · obtain ⟨a, ha, hfa⟩ := mapM_some_mem hvs₀ v hv
      exact ⟨a, List.mem_cons_of_mem a₀ ha, hfa⟩

/-- Swapping two sums over lists. -/
theorem list_sum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (a : α → ℂ) (f : α → β → ℂ) :
    (l₁.map fun x => a x * (l₂.map fun y => f x y).sum).sum =
      (l₂.map fun y => (l₁.map fun x => a x * f x y).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons x l ih => simp [ih, List.sum_map_mul_left, List.sum_map_add]

theorem prod_map_exp {α : Type} (l : List α) (f : α → ℂ) :
    (l.map fun x => Complex.exp (f x)).prod = Complex.exp (l.map f).sum := by
  rw [Complex.exp_list_sum, List.map_map]
  rfl

/-- The sum over `l.zipIdx n` of `f` weighted by the indicator of one index is `f` there. -/
theorem sum_zipIdx_single {α : Type} (f : α → ℂ) {t : α} {j : ℕ} :
    ∀ (l : List α) (n : ℕ), (t, j) ∈ l.zipIdx n →
      ((l.zipIdx n).map fun q => (((if q.2 == j then 1 else 0 : ℚ)) : ℂ) * f q.1).sum = f t
  | [], _, h => by simp at h
  | a :: l, n, h => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [List.sum_eq_zero]
      · simp
      · intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        have := List.le_snd_of_mem_zipIdx hq
        have hne : q.2 ≠ j := by omega
        simp [hne]
    · have := List.le_snd_of_mem_zipIdx h
      have hne : (n == j) = false := by simp at this ⊢; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, zero_mul, zero_add]
      exact sum_zipIdx_single f l (n + 1) h

theorem latticeCoords_spec {L k : ℕ} {B : Array (Array ℤ)} {target : List ℤ} {e : ℕ → ℚ}
    {t : List ℤ} (hc : latticeCoords L k B target e = some t) :
    ∀ j < k, ((((B.toList.zip t).map fun p => p.2 * p.1.getD j 0).sum : ℤ) : ℚ) / L = e j := by
  unfold latticeCoords at hc
  dsimp only at hc
  split_ifs at hc with hall
  cases hc
  intro j hj
  exact beq_iff_eq.1 (List.all_eq_true.1 hall j (List.mem_range.2 hj))

theorem val_latticePsi {m n : ℕ} (L : ℕ) (frac : List (RelTerm m n)) (row : Array ℤ) (s : ℝ) :
    (latticePsi L frac row).val s = Complex.exp ((frac.zipIdx.map fun q =>
      (((row.getD q.2 0 : ℚ) / L : ℚ) : ℂ) * q.1.etaE.val s).sum) := by
  simp only [latticePsi, Expr.val, Expr.val_sumE, List.map_map]
  congr 2
  apply List.map_congr_left
  rintro ⟨t, j⟩ _
  simp [Expr.val_scaleE]

/-- A product of powers of the `ψᵢ` with coordinates checked by `latticeCoords` is
`exp(Σⱼ eⱼ uⱼ)`. -/
theorem val_latticePows {m n : ℕ} {L k : ℕ} {B : Array (Array ℤ)} {target : List ℤ}
    {e : ℕ → ℚ} {t : List ℤ} (hc : latticeCoords L k B target e = some t)
    {frac : List (RelTerm m n)} (hk : frac.length ≤ k) (s : ℝ) :
    (Expr.prodPow ((B.toList.map (latticePsi L frac)).zip t)).val s =
      Complex.exp ((frac.zipIdx.map fun q => (e q.2 : ℂ) * q.1.etaE.val s).sum) := by
  have hall := latticeCoords_spec hc
  rw [Expr.val_prodPow, List.zip_map_left, List.map_map]
  have h1 : ∀ p ∈ B.toList.zip t,
      ((fun f : Expr × ℤ => f.1.val s ^ f.2) ∘ Prod.map (latticePsi L frac) id) p =
        Complex.exp ((p.2 : ℂ) * (frac.zipIdx.map fun q =>
          (((p.1.getD q.2 0 : ℚ) / L : ℚ) : ℂ) * q.1.etaE.val s).sum) := by
    intro p _
    simp only [Function.comp, Prod.map, id, val_latticePsi, Complex.exp_int_mul]
  rw [List.map_congr_left h1, prod_map_exp, list_sum_swap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hj : q.2 < k := by
    have := List.snd_lt_of_mem_zipIdx hq
    omega
  rw [← hall q.2 hj]
  calc _ = ((B.toList.zip t).map fun p => ((p.2 * p.1.getD q.2 0 : ℤ) : ℂ)).sum *
        (q.1.etaE.val s / L) := by
        rw [← List.sum_map_mul_right]
        apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        push_cast
        ring
    _ = _ := by
        simp only [Rat.cast_div, Rat.cast_natCast, Int.cast_list_sum, Rat.cast_list_sum,
          List.map_map, Function.comp_def, Rat.cast_intCast]
        ring

/-- The rules from `latticeRules`: each exponential of `frac` is a product of powers of the `ψᵢ`
of the same value, and `g` is `eκ` times such a product of value `exp(Σⱼ cⱼ uⱼ)` times the whole
factors. -/
theorem latticeRules_spec {m n : ℕ} {g eκ : Expr} {whole : List (Expr × ℤ)}
    {frac : List (RelTerm m n)} {rs : List (Expr × Expr)}
    (h : latticeRules g eκ whole frac = some rs) (s : ℝ) :
    ∀ l ∈ rs, (∃ t ∈ frac, l.1 = t.gen ∧ l.2.val s = Complex.exp (t.etaE.val s)) ∨
      (l.1 = g ∧ ∃ P : Expr, l.2 = Expr.mulE eκ (Expr.mulE P (Expr.prodPow whole)) ∧
        P.val s = Complex.exp ((frac.map fun t => (t.c : ℂ) * t.etaE.val s).sum)) := by
  unfold latticeRules at h
  simp only [Bind.bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨rules, hrules, c, hc, rfl⟩ := h
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · left
    obtain ⟨⟨t, j⟩, hq, hl'⟩ := mapM_some_mem hrules l hl
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hl'
    obtain ⟨c, hc, rfl⟩ := hl'
    refine ⟨t, List.fst_mem_of_mem_zipIdx hq, rfl, ?_⟩
    rw [val_latticePows hc le_rfl s]
    exact congrArg Complex.exp
      (sum_zipIdx_single (fun t : RelTerm m n => t.etaE.val s) frac 0 hq)
  · right
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨rfl, _, rfl, ?_⟩
    rw [val_latticePows hc le_rfl s]
    congr 1
    conv_rhs => rw [← List.zipIdx_map_fst 0 frac, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    have : frac[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.1 hq
    simp [this]

variable {A : List Expr} {b : Built A.length}

/-- The constant `κ = u − Σⱼ cⱼ ηⱼ` of a dependent exponential: its exponential is `e^κ`, where
`e^κ` and the generators are regular. -/
theorem exp_kappa [AlphaFits pα A.length] (hb : Built.Steps A b) (hgens : ∀ g ∈ b.gens, g.IsGen)
    {terms : List (RelTerm A.length b.n)} (hterms : ∀ t ∈ terms, t.Good A b) {g : Expr}
    {a : K (A.length + (b.n + 1))} (ha : evalIn A (n := b.n) b.gens g.arg = .ok a)
    {κc : K A.length} (hκ : constValue (nc := A.length) (relKappa a terms) = some κc) {s : ℝ}
    (hα : AlphaAt pα (atomVal A s))
    (hgr : ∀ g' ∈ b.gens, g'.Regular s) (hur : g.arg.Regular s)
    (heκ : (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).Regular s) :
    Complex.exp (g.arg.val s - (terms.map fun t => (t.c : ℂ) * t.etaE.val s).sum) =
      (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).val s := by
  have hv : HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) (relKappa a terms)
      (g.arg.val s - (terms.map fun t => (t.c : ℂ) * t.etaE.val s).sum) :=
    (evalIn_hasValue A hb.length hα _ ha hur).sub (HasValue.list_sum (pointOf_alpha hb.length hα)
      fun t ht => (hasValue_ratCast (pointOf_alpha hb.length hα) t.c).mul
        ((hterms t ht).hasValue_eta hb hα ((hterms t ht).isGen hgens)
        ((hterms t ht).regular hgr)))
  rw [← constValue_some hκ] at hv
  split_ifs at heκ ⊢ with h0
  · subst h0
    have h0' : K.ofBase (A.length + (b.n + 1)) (0 : K A.length) = 0 := by
      rw [← K.ofBaseHom_apply, map_zero]
    rw [h0'] at hv
    rw [hv.unique (hasValue_zero hv.alphaAt)]
    simp [Expr.val]
  · rw [hv.unique (ofBase_hasValue_exprOfK hb.length κc hα heκ)]
    rfl

/-- `exp (Σⱼ cⱼ ηⱼ)` is `Πⱼ (e^{ηⱼ})^{cⱼ}` for integer coefficients. -/
theorem exp_sum_whole {s : ℝ} : ∀ (l : List (RelTerm A.length b.n)),
    (∀ t ∈ l, t.c.den = 1 ∧ t.gen.IsGen ∧ t.gen.Regular s) →
    Complex.exp (l.map fun t => (t.c : ℂ) * t.etaE.val s).sum =
      (l.map fun t => t.expEtaE.val s ^ t.c.num).prod
  | [], _ => by simp
  | t :: l, h => by
    obtain ⟨hd, hg, hr⟩ := h t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, Complex.exp_add,
      exp_sum_whole l (fun t' ht' => h t' (List.mem_cons_of_mem t ht')),
      ← RelTerm.exp_etaE hg hr, ← Complex.exp_int_mul]
    rw [show ((t.c.num : ℤ) : ℂ) = ((t.c : ℚ) : ℂ) by
      rw [← Rat.cast_intCast, Rat.intCast_num_of_den_eq_one hd]]

/-- The value of a dependent exponential `exp u`: `e^κ` times `exp(Σⱼ cⱼ ηⱼ)` over the
fractional coefficients times the whole factors. -/
theorem exp_dep_val [AlphaFits pα A.length] (hb : Built.Steps A b) (hgens : ∀ g ∈ b.gens, g.IsGen)
    {terms : List (RelTerm A.length b.n)} (hterms : ∀ t ∈ terms, t.Good A b) {u : Expr}
    {a : K (A.length + (b.n + 1))} (ha : evalIn A (n := b.n) b.gens u = .ok a)
    {κc : K A.length} (hκ : constValue (nc := A.length) (relKappa a terms) = some κc) {s : ℝ}
    (hα : AlphaAt pα (atomVal A s))
    (hgr : ∀ g' ∈ b.gens, g'.Regular s) (hur : u.Regular s)
    (heκ : (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).Regular s) :
    Complex.exp (u.val s) =
      (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).val s *
        (Complex.exp (((terms.filter fun t => t.c.den ≠ 1).map
          fun t => (t.c : ℂ) * t.etaE.val s).sum) * (Expr.prodPow (wholeFactors terms)).val s) := by
  have hw : (Expr.prodPow (wholeFactors terms)).val s = Complex.exp (((terms.filter
      fun t => t.c.den = 1).map fun t => (t.c : ℂ) * t.etaE.val s).sum) := by
    rw [exp_sum_whole _ fun t ht => ⟨of_decide_eq_true (List.mem_filter.1 ht).2,
      (hterms t (List.mem_filter.1 ht).1).isGen hgens,
      (hterms t (List.mem_filter.1 ht).1).regular hgr⟩, Expr.val_prodPow, wholeFactors,
      List.map_map]
    rfl
  rw [hw, ← exp_kappa (g := .exp u) hb hgens hterms ha hκ hα hgr hur heκ, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [add_comm (List.sum _), List.sum_map_filter_add_sum_map_filter_not]
  simp [Expr.arg]

/-- **The rules of a dependent exponential** hold on `U`: the radicals by `radicalRule_holds`,
and the others at every point where they are regular. -/
theorem expRules_holds [AlphaFits pα A.length] (hA : AtomsOK pα A) (hb : Built.Steps A b)
    (hgens : ∀ g ∈ b.gens, g.IsGen)
    {x₀ : ℚ} {g : Expr} {a : K (A.length + (b.n + 1))} {terms : List (RelTerm A.length b.n)}
    (hterms : ∀ t ∈ terms, t.Good A b) (hg : g.isExp = true) (hgg : g.IsGen)
    (ha : evalIn A (n := b.n) b.gens g.arg = .ok a) {ls : List (Expr × Expr)}
    (h : expRules A x₀ b.gens g a terms = .ok ls) {U : Set ℝ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hx₀ : (x₀ : ℝ) ∈ U)
    (hreg : ∀ s ∈ U, (∀ g' ∈ b.gens, g'.Regular s) ∧ g.Regular s ∧ ∀ l ∈ ls, l.2.Regular s) :
    ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s := by
  obtain ⟨u, rfl⟩ : ∃ u, g = .exp u := by
    rcases hgg with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨u, rfl⟩
    · simp [Expr.isExp] at hg
  unfold expRules at h
  split at h
  · cases h
  rename_i κc hκ
  dsimp only at h
  split at h
  · -- radicals
    rename_i t rest hfrac
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    rename_i rs hrs
    have hls : ∀ l ∈ ls, l ∈ rs := by
      intro l hl
      split at h
      · cases h
      · cases h
        exact (List.mem_filter.1 hl).1
    intro l hl s hs
    obtain ⟨t', ht', hr'⟩ := mapM_ok_mem hrs l (hls l hl)
    have ht'm : t' ∈ terms ∧ t'.gen.isExp = false := by
      have := hfrac ▸ ht'
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      exact ⟨this.1.1, this.2⟩
    have hgood := hterms t' ht'm.1
    obtain ⟨w, hw⟩ : ∃ w, t'.gen = .log w := by
      rcases hgood.isGen hgens with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [hw] at ht'm; simp [Expr.isExp] at ht'm
      · exact ⟨w, hw⟩
    have hv : evalIn A (n := b.n) b.gens w = .ok t'.v := by
      have := hgood.2
      rw [hw] at this
      exact this
    have hr'' : radicalRule A x₀ (n := b.n) b.gens (.log w) t'.v = .ok l := by
      rw [← hw]
      exact hr'
    refine radicalRule_holds hA hb hv hr'' hU hc hx₀ (fun r hr => ⟨?_, (hreg r hr).2.2 l hl⟩) s hs
    rw [← hw]
    exact hgood.regular (hreg r hr).1
  · rename_i hfrac
    have hfe : ∀ t ∈ terms.filter (fun t => t.c.den ≠ 1), t.gen.isExp = true := by
      intro t ht
      by_contra hne
      have : t ∈ (terms.filter fun t => t.c.den ≠ 1).filter fun t => !t.gen.isExp :=
        List.mem_filter.2 ⟨ht, by simpa using hne⟩
      rw [hfrac] at this
      simp at this
    have hval : ∀ s ∈ U,
        (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).Regular s →
        (Expr.exp u).val s =
          (if κc = 0 then Expr.rat 1 else .exp (exprOfK A.length A κc)).val s *
            (Complex.exp (((terms.filter fun t => t.c.den ≠ 1).map
              fun t => (t.c : ℂ) * t.etaE.val s).sum) *
              (Expr.prodPow (wholeFactors terms)).val s) :=
      fun s hs heκ => exp_dep_val hb hgens hterms ha hκ (hA.alpha s) (hreg s hs).1 (hreg s hs).2.1
        heκ
    by_cases hempty : (terms.filter fun t => t.c.den ≠ 1).isEmpty = true
    · rw [ite_eq_left hempty] at h
      cases h
      intro l hl s hs
      rw [List.mem_singleton] at hl
      subst hl
      have hlr := (hreg s hs).2.2 _ List.mem_cons_self
      dsimp only at hlr ⊢
      rw [Expr.val_mulE, hval s hs (Expr.regular_of_mulE hlr).1, List.isEmpty_iff.1 hempty]
      simp
    · rw [ite_eq_right hempty] at h
      split at h
      · rename_i rs hrs
        cases h
        intro l hl s hs
        rcases latticeRules_spec hrs s l hl with ⟨t, ht, h1, h2⟩ | ⟨h1, P, h2, hP⟩
        · rw [h1, h2]
          obtain ⟨w, hw⟩ : ∃ w, t.gen = .exp w := by
            rcases (hterms t (List.mem_filter.1 ht).1).isGen hgens with ⟨w, hw⟩ | ⟨w, hw⟩
            · exact ⟨w, hw⟩
            · have := hfe t ht
              rw [hw] at this
              simp [Expr.isExp] at this
          simp [hw, RelTerm.etaE, Expr.val, Expr.isExp, Expr.arg]
        · have hlr := (hreg s hs).2.2 l hl
          rw [h2] at hlr ⊢
          rw [h1, Expr.val_mulE, Expr.val_mulE, hP]
          exact hval s hs (Expr.regular_of_mulE hlr).1
      · cases h

end ExpRule

section Build

variable [Alpha pα] {A : List Expr}

/-- **The rules of a dependent generator hold**: every rule that `build` returns holds on an
open preconnected `U ∋ x₀` where the integrand and the right sides of the rules are regular. -/
theorem build_rules_hold [AlphaFits pα A.length] (hA : AtomsOK pα A) {x₀ : ℚ} {e : Expr}
    {ls : List (Expr × Expr)}
    (h : build A x₀ e = .error (.rules ls)) {U : Set ℝ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hx₀ : (x₀ : ℝ) ∈ U)
    (hreg : ∀ s ∈ U, e.Regular s ∧ ∀ l ∈ ls, l.2.Regular s) :
    ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s := by
  obtain ⟨b, g, a, hb, hgens, hgg, hgr, ha, hrel⟩ := build_rules h
  obtain ⟨terms, hterms, hcase⟩ := Built.relation_ok hrel
  have hreg' : ∀ s ∈ U, (∀ g' ∈ b.gens, g'.Regular s) ∧ g.Regular s ∧
      ∀ l ∈ ls, l.2.Regular s := fun s hs =>
    ⟨fun g' hg' => (hgens g' hg').2 s (hreg s hs).1, hgr s (hreg s hs).1, (hreg s hs).2⟩
  have hgens' : ∀ g' ∈ b.gens, g'.IsGen := fun g' hg' => (hgens g' hg').1
  rcases hcase with ⟨hexp, hr⟩ | ⟨hlog, hr⟩
  · exact expRules_holds hA hb hgens' hterms hexp hgg ha hr hU hc hx₀ hreg'
  · exact logRules_holds hA hb hgens' hterms hlog hgg ha hr hU hc hx₀ hreg'

end Build

section Rewrite

namespace Expr

/-- Replacing `l` by `r` keeps the value at a point where they have equal values. -/
theorem val_subst_at {l r : Expr} {s : ℝ} (h : l.val s = r.val s) :
    ∀ e : Expr, (subst l r e).val s = e.val s := by
  intro e
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs with he <;> [rw [he, h]; rfl]
  | add a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | mul a b iha ihb =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, iha, ihb]
  | neg a ih | inv a ih | pow a k ih | exp a ih | log a ih =>
    unfold subst; split_ifs with he
    · rw [he, h]
    · simp only [val, ih]

/-- Replacing `l` by an `r` that is regular with equal values on an open `U` keeps the regular
points in `U`. -/
theorem regular_subst_on {l r : Expr} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ s ∈ U, l.val s = r.val s ∧ r.Regular s) :
    ∀ (e : Expr) {s : ℝ}, s ∈ U → e.Regular s → (subst l r e).Regular s := by
  intro e s hs he
  induction e with
  | x | rat | I | pi => unfold subst; split_ifs <;> [exact (h s hs).2; exact he]
  | add a b iha ihb =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · exact ⟨iha he.1, ihb he.2⟩
  | mul a b iha ihb =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · exact ⟨iha he.1, ihb he.2⟩
  | neg a ih | exp a ih =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · exact ih he
  | inv a ih =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · exact ⟨ih he.1, by rw [val_subst_at (h s hs).1]; exact he.2⟩
  | pow a k ih =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · exact ⟨ih he.1, by rw [val_subst_at (h s hs).1]; exact he.2⟩
  | log a ih =>
    unfold subst; split_ifs
    · exact (h s hs).2
    · refine ⟨ih he.1, he.2.congr ?_⟩
      filter_upwards [hU.mem_nhds hs] with s' hs'
      exact (val_subst_at (h s' hs').1 a).symm

/-- Rules that hold on `U` keep the values in `U`. -/
theorem val_rewrite_on {ls : List (Expr × Expr)} {U : Set ℝ}
    (hl : ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s) (e : Expr) {s : ℝ} (hs : s ∈ U) :
    (rewrite ls e).val s = e.val s := by
  induction ls generalizing e with
  | nil => rfl
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    rw [ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl')),
      val_subst_at (hl l List.mem_cons_self s hs)]

/-- Rules that hold on an open `U`, with right sides regular there, keep the regular points in
`U`. -/
theorem regular_rewrite_on {ls : List (Expr × Expr)} {U : Set ℝ} (hU : IsOpen U)
    (hl : ∀ l ∈ ls, ∀ s ∈ U, l.1.val s = l.2.val s ∧ l.2.Regular s) {e : Expr} {s : ℝ}
    (hs : s ∈ U) (he : e.Regular s) : (rewrite ls e).Regular s := by
  induction ls generalizing e with
  | nil => exact he
  | cons l ls ih =>
    simp only [rewrite, List.foldl_cons] at ih ⊢
    exact ih (fun l' hl' => hl l' (List.mem_cons_of_mem l hl'))
      (regular_subst_on hU (hl l List.mem_cons_self) e hs he)

end Expr

end Rewrite

end SympyProofs.Calculus.RischExpLogDecide
