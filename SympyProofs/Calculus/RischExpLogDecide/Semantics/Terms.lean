module

public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Tower
public import SympyProofs.Calculus.RischExpLogDecide.Tower.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Elem.Proof

/-! The generators of a tower that `build` makes, in its field.

* **Pushing a generator** (`evalIn_cons`). A value that `evalIn` reads in the field below is
  read again, lifted, in the field with one more generator.
* **The generators** (`Built.Steps.gen_der`). Generator `j` is `exp u` or `log a`, its argument
  has a value `w` in the field of the tower, and its derivative is `w′ θⱼ` or `w′ / w`. The
  variable `x` has derivative `1` (`Built.Steps.der_x`).
* **Distinct generators** (`Built.Steps.gen_unique`). In the model, over a `k` that is all the
  constants, two generators of one kind with arguments of one value would make `θ / θ'` or
  `θ − θ'` a constant, which a variable of `MvPolynomial` is not. Likewise no logarithm has the
  argument `0` (`Built.Steps.log_arg_ne_zero`).
* **Terms** (`Built.Steps.toElemAt_spec`). An expression that `evalIn` reads is a term with the
  atoms as constants of `k`, valid under the valuation by values of the generators, with the
  value that `evalIn` gives.
* **Answers as terms** (`answerTerm_spec`). An element of the model is a quotient of
  polynomials in the terms of the variables (`fracTerm`), and an answer
  `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` that integrates `f` is a valid term (`answerTerm`), with
  the roots `β` as constants of `k`, whose symbolic derivative has the value `f`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

section Cons

variable {A : List Expr}

/-- **Pushing a generator.** A value that `evalIn` reads in the field below is read again,
lifted, after a generator `g` that is neither a generator below nor an atom. -/
theorem evalIn_cons {n : ℕ} {gens : List Expr} (hlen : gens.length = n) {g : Expr}
    (hg : g ∉ gens) (hgA : g ∉ A) : ∀ (e : Expr) {v : K (A.length + (n + 1))},
      evalIn A gens e = .ok v → evalIn A (n := n + 1) (g :: gens) e = .ok (K.lift v) := by
  subst hlen
  have hother : ∀ (e : Expr) {v : K (A.length + (gens.length + 1))},
      (match gens.idxOf? e with
        | some j => (pure (K.gen (Fin.ofNat (A.length + gens.length + 1) j)) :
            Except String (K (A.length + (gens.length + 1))))
        | none =>
          match A.finIdxOf? e with
          | some i => pure (K.ofBase (A.length + (gens.length + 1)) (K.gen i))
          | none => throw s!"a constant that is not an atom, {e.toStr}") = .ok v →
      (match (g :: gens).idxOf? e with
        | some j => (pure (K.gen (Fin.ofNat (A.length + (gens.length + 1) + 1) j)) :
            Except String (K (A.length + (gens.length + 1 + 1))))
        | none =>
          match A.finIdxOf? e with
          | some i => pure (K.ofBase (A.length + (gens.length + 1 + 1)) (K.gen i))
          | none => throw s!"a constant that is not an atom, {e.toStr}") =
        .ok (K.lift v) := by
    intro e v h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨hjl, hje, -⟩ := List.idxOf?_eq_some_iff.1 hj
      have hge : g ≠ e := fun h => hg (h ▸ hje ▸ List.getElem_mem hjl)
      rw [List.idxOf?_cons, beq_false_of_ne hge]
      simp only [Bool.false_eq_true, ↓reduceIte, hj, Option.map_some, pure, Except.pure,
        Except.ok.injEq]
      rw [K.lift_gen]
      congr 1
      ext
      simp only [Fin.val_ofNat, Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · split at h
      · rename_i _ hj _ i hi
        cases h
        have hie := (List.finIdxOf?_eq_some_iff.1 hi).1
        have hge : g ≠ e := fun h => hgA (h ▸ hie ▸ List.getElem_mem _)
        rw [List.idxOf?_cons, beq_false_of_ne hge]
        simp only [Bool.false_eq_true, ↓reduceIte, hj, Option.map_none, pure, Except.pure,
          Except.ok.injEq]
        exact K.ofBase_succ (nc := A.length) _ (gens.length + 1)
      · cases h
  intro e
  induction e with
  | x =>
    intro v h
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h
    rw [K.lift_gen]
    congr 1
    ext
    simp only [Fin.val_ofNat, Fin.val_succ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | rat q =>
    intro v h
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h
    exact (map_ratCast K.liftHom q).symm
  | I => intro v h; exact hother _ h
  | pi => intro v h; exact hother _ h
  | exp a _ => intro v h; exact hother _ h
  | log a _ => intro v h; exact hother _ h
  | add a b iha ihb =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        rw [iha hx, ihb hy]
        exact congrArg Except.ok (map_add K.liftHom x y).symm
  | mul a b iha ihb =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        rw [iha hx, ihb hy]
        exact congrArg Except.ok (map_mul K.liftHom x y).symm
  | neg a ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    · rename_i x hx
      cases h
      rw [ih hx]
      exact congrArg Except.ok (map_neg K.liftHom x).symm
  | inv a ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h with h0
      cases h
      have h0' : K.lift x ≠ 0 := fun h' => h0 (K.liftHom.injective (h'.trans (map_zero _).symm))
      simp only [ih hx, h0', ↓reduceIte]
      exact congrArg Except.ok (map_inv₀ K.liftHom x).symm
  | pow a k ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h with h0
      cases h
      have h0' : ¬(K.lift x = 0 ∧ k < 0) := fun h' =>
        h0 ⟨K.liftHom.injective (h'.1.trans (map_zero _).symm), h'.2⟩
      simp only [ih hx, h0', ↓reduceIte]
      exact congrArg Except.ok (map_zpow₀ K.liftHom x k).symm

end Cons

namespace Built

variable {A : List Expr}

/-- The derivation of a step extends the one below. -/
theorem der_stepTower_lift [AlphaFits pα A.length] {k : ℕ} (t : Tower A.length (k + 1))
    (isExp : Bool)
    (a y : K (A.length + (k + 1))) :
    K.der (stepTower t isExp a).der (K.lift y) = K.lift (K.der t.der y) := by
  unfold stepTower
  split
  · exact Tower.der_exp_lift t a y
  · exact Tower.der_log_lift t a y

/-- The derivative of the new generator of a step: `u′ θ` or `a′ / a`. -/
theorem der_stepTower_zero {k : ℕ} (t : Tower A.length (k + 1)) (isExp : Bool)
    (a : K (A.length + (k + 1))) :
    (stepTower t isExp a).der 0 =
      if isExp then K.lift (K.der t.der a) * K.gen 0 else K.lift (K.der t.der a / a) := by
  cases isExp
  · simp only [stepTower, Bool.false_eq_true, ↓reduceIte]
    exact Tower.der_spec.log_der t a
  · simp only [stepTower, ↓reduceIte]
    exact Tower.der_spec.exp_der t a

/-- Below the new generator of a step, the generators keep their derivatives. -/
theorem der_stepTower_succ {k : ℕ} (t : Tower A.length (k + 1)) (isExp : Bool)
    (a : K (A.length + (k + 1))) (i : Fin (k + 1)) :
    (stepTower t isExp a).der i.succ = K.lift (t.der i) := by
  unfold stepTower
  split
  · exact Tower.der_spec.exp_below _ _ i
  · exact Tower.der_spec.log_below _ _ i

/-- The generators of a tower that `build` makes are distinct. -/
theorem Steps.nodup {b : Built A.length} (hb : Steps A b) : b.gens.Nodup := by
  induction hb with
  | x => exact List.nodup_nil
  | push _ _ _ hn _ ih => exact List.nodup_cons.2 ⟨hn, ih⟩

/-- The generators of a tower that `build` makes are in `x`. -/
theorem Steps.hasX {b : Built A.length} (hb : Steps A b) : ∀ g ∈ b.gens, g.hasX = true := by
  induction hb with
  | x => exact fun _ h => absurd h List.not_mem_nil
  | push _ _ hx _ _ ih =>
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact hx
    · exact ih g' hg'

/-- In a tower that `build` makes, `x` has derivative `1`. -/
theorem Steps.der_x {b : Built A.length} (hb : Steps A b) :
    b.tower.der ⟨b.n, by omega⟩ = 1 := by
  induction hb with
  | x => exact Tower.der_spec.x_der
  | @push b g a _ _ _ _ _ ih =>
    change (stepTower b.tower g.isExp a).der (⟨b.n, by omega⟩ : Fin (b.n + 1)).succ = 1
    rw [der_stepTower_succ, ih]
    exact map_one K.liftHom

/-- **The generators of a tower that `build` makes.** Generator `j` is `exp u` or `log a`, the
value `w` of its argument is read by `evalIn`, and its derivative is `w′ θⱼ` or `w′ / w`. -/
theorem Steps.gen_der [AlphaFits pα A.length] (hA : AtomsConst A) {b : Built A.length}
    (hb : Steps A b) :
    ∀ (j : ℕ) (g : Expr), b.gens[j]? = some g → ∃ (hj : j < b.n) (w : K (A.length + (b.n + 1))),
      g.IsGen ∧ evalIn A (n := b.n) b.gens g.arg = .ok w ∧
      b.tower.der ⟨j, by omega⟩ = if g.isExp then K.der b.tower.der w * K.gen ⟨j, by omega⟩
        else K.der b.tower.der w / w := by
  induction hb with
  | x => intro j g h; simp at h
  | @push b g a hb hg hx hn ha ih =>
    have hlen := hb.length
    have hgA : g ∉ A := fun h => by simp [hA g h] at hx
    intro j g' hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨Nat.succ_pos _, K.lift a, hg, evalIn_cons hlen hn hgA _ ha, ?_⟩
      change (stepTower b.tower g.isExp a).der 0 =
        if g.isExp then K.der (stepTower b.tower g.isExp a).der (K.lift a) * K.gen 0
        else K.der (stepTower b.tower g.isExp a).der (K.lift a) / K.lift a
      rw [der_stepTower_lift, der_stepTower_zero]
      split_ifs
      · rfl
      · exact map_div₀ K.liftHom _ _
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨hj', w, hg', hw, hd⟩ := ih j g' hj
      refine ⟨Nat.succ_lt_succ hj', K.lift w, hg', evalIn_cons hlen hn hgA _ hw, ?_⟩
      change (stepTower b.tower g.isExp a).der (⟨j, by omega⟩ : Fin (b.n + 1)).succ = _
      rw [der_stepTower_succ, hd, der_stepTower_lift]
      split_ifs
      · rw [show ∀ x y : K (A.length + (b.n + 1)), K.lift (x * y) = K.lift x * K.lift y from
          map_mul K.liftHom, K.lift_gen]
        rfl
      · exact map_div₀ K.liftHom _ _

end Built

section Model

open MvPolynomial

variable {k : Type} [Field k] {nc N : ℕ}

theorem model_X_ne_const (i : Fin N) (c : k) :
    algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i) ≠ algebraMap k (Model k N) c := by
  rw [← algebraMap_C_eq]
  intro h
  have h' := congrArg (fun p => p.coeff (Finsupp.single i 1))
    (IsFractionRing.injective (MvPolynomial (Fin N) k) (Model k N) h)
  have h0 : (0 : Fin N →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  simp [coeff_X, coeff_C, h0] at h'

theorem model_X_ne_const_mul_X {i i' : Fin N} (hi : i ≠ i') (c : k) :
    algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i) ≠
      algebraMap k (Model k N) c * algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i') := by
  rw [← algebraMap_C_eq, ← map_mul]
  intro h
  have h' := congrArg (fun p => p.coeff (Finsupp.single i 1))
    (IsFractionRing.injective (MvPolynomial (Fin N) k) (Model k N) h)
  simp [coeff_X, coeff_C_mul, Finsupp.single_left_inj one_ne_zero, Ne.symm hi] at h'

theorem model_X_sub_X_ne_const {i i' : Fin N} (hi : i ≠ i') (c : k) :
    algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i) -
      algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i') ≠ algebraMap k (Model k N) c := by
  rw [← algebraMap_C_eq, ← map_sub]
  intro h
  have h' := congrArg (fun p => p.coeff (Finsupp.single i 1))
    (IsFractionRing.injective (MvPolynomial (Fin N) k) (Model k N) h)
  have h0 : (0 : Fin N →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  simp [coeff_X, coeff_C, Finsupp.single_left_inj one_ne_zero, Ne.symm hi, h0] at h'

variable (k) [AlphaFits pα nc] [Algebra (K nc) k]

/-- A generator of the tower is its variable of the model. -/
theorem K.val_gen_lt (j : ℕ) (hj : j < N) :
    K.val k (n := N) (K.gen (⟨j, by omega⟩ : Fin (nc + N))) =
      algebraMap (MvPolynomial (Fin N) k) (Model k N) (X ⟨j, hj⟩) := by
  rw [K.val_gen, mvVal_X]
  simp only [hj, ↓reduceDIte]

end Model

namespace Built

open MvPolynomial

variable {A : List Expr} [AlphaFits pα A.length] (k : Type) [Field k] [Algebra (K A.length) k]

/-- The derivation of the tower on a value is the value of the derivation in `K`. -/
theorem derivation_val (b : Built A.length) (y : K (A.length + (b.n + 1))) :
    b.tower.derivation k (K.val k y) = K.val k (K.der b.tower.der y) := by
  rw [Tower.derivation_eq_modelDer, K.val_der]

/-- The derivation of the tower on a generator is its derivative in `K`. -/
theorem derivation_gen (b : Built A.length) (j : ℕ) (hj : j < b.n + 1) :
    b.tower.derivation k (K.val k (K.gen (⟨j, by omega⟩ : Fin (A.length + (b.n + 1))))) =
      K.val k (b.tower.der ⟨j, hj⟩) := by
  rw [derivation_val, K.der_gen, K.varDer_of_lt _ _ hj (isAlphaVar_of_lt _ hj)]

variable {k}

/-- **Generators are distinct.** In a tower that `build` makes, two generators of the same kind
with arguments of the same value are the same: otherwise their quotient or difference would be a
new constant. -/
theorem Steps.gen_unique (hA : AtomsConst A) {b : Built A.length} (hb : Steps A b)
    (hk : ConstantsAre k (b.tower.derivation k)) {j j' : ℕ} {g g' : Expr}
    {w : K (A.length + (b.n + 1))} (h : b.gens[j]? = some g) (h' : b.gens[j']? = some g')
    (hw : evalIn A (n := b.n) b.gens g.arg = .ok w)
    (hw' : evalIn A (n := b.n) b.gens g'.arg = .ok w) (hE : g.isExp = g'.isExp) : j = j' := by
  obtain ⟨hj, w₁, -, hw₁, hd⟩ := hb.gen_der hA j g h
  obtain ⟨hj', w₂, -, hw₂, hd'⟩ := hb.gen_der hA j' g' h'
  rw [hw] at hw₁
  rw [hw'] at hw₂
  cases hw₁
  cases hw₂
  by_contra hne
  have hne' : (⟨j, by omega⟩ : Fin (b.n + 1)) ≠ ⟨j', by omega⟩ := fun h => hne (Fin.mk.inj h)
  have hθ := derivation_gen k b j (by omega)
  have hθ' := derivation_gen k b j' (by omega)
  rw [hd] at hθ
  rw [hd', ← hE] at hθ'
  rw [K.val_gen_lt k j (by omega)] at hθ
  rw [K.val_gen_lt k j' (by omega)] at hθ'
  set D := b.tower.derivation k
  set θ := algebraMap (MvPolynomial (Fin (b.n + 1)) k) (Model k (b.n + 1)) (X ⟨j, by omega⟩)
  set θ' := algebraMap (MvPolynomial (Fin (b.n + 1)) k) (Model k (b.n + 1)) (X ⟨j', by omega⟩)
  have hθ0 : θ' ≠ 0 := by
    have := model_X_ne_const (k := k) (⟨j', by omega⟩ : Fin (b.n + 1)) 0
    rwa [map_zero] at this
  split_ifs at hθ hθ' with hx
  · rw [map_mul, K.val_gen_lt k j (by omega), ← derivation_val] at hθ
    rw [map_mul, K.val_gen_lt k j' (by omega), ← derivation_val] at hθ'
    have hq : D (θ / θ') = 0 := by
      rw [Derivation.leibniz_div, hθ, hθ', smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨c, hc⟩ := hk _ hq
    refine model_X_ne_const_mul_X hne' c ?_
    rw [hc, div_mul_cancel₀ _ hθ0]
  · rw [map_div₀, ← derivation_val] at hθ hθ'
    have hq : D (θ - θ') = 0 := by rw [map_sub, hθ, hθ', sub_self]
    obtain ⟨c, hc⟩ := hk _ hq
    exact model_X_sub_X_ne_const hne' c hc.symm

/-- **A logarithm of `0` is not a generator**: its derivative would be `0`. -/
theorem Steps.log_arg_ne_zero (hA : AtomsConst A) {b : Built A.length} (hb : Steps A b)
    (hk : ConstantsAre k (b.tower.derivation k)) {j : ℕ} {g : Expr}
    {w : K (A.length + (b.n + 1))} (h : b.gens[j]? = some g)
    (hw : evalIn A (n := b.n) b.gens g.arg = .ok w) (hE : g.isExp = false) : w ≠ 0 := by
  obtain ⟨hj, w₁, -, hw₁, hd⟩ := hb.gen_der hA j g h
  rw [hw] at hw₁
  cases hw₁
  intro h0
  have hθ := derivation_gen k b j (by omega)
  rw [hd, hE, h0, K.val_gen_lt k j (by omega)] at hθ
  simp only [Bool.false_eq_true, ↓reduceIte, div_zero, map_zero] at hθ
  obtain ⟨c, hc⟩ := hk _ hθ
  exact model_X_ne_const _ c hc.symm

end Built

namespace Built

open MvPolynomial Differential

variable {A : List Expr} [AlphaFits pα A.length] (k : Type) [Field k] [Algebra (K A.length) k]

/-- The atoms as constants of `k`: atom `i` is variable `i` of `K A.length`. -/
noncomputable def atomOf (A : List Expr) [Algebra (K A.length) k] : Expr → Option k :=
  fun e => (A.finIdxOf? e).map fun i => algebraMap (K A.length) k (K.gen i)

/-- The value of `x` in the model of a tower. -/
noncomputable def xVal (b : Built A.length) : Model k (b.n + 1) :=
  K.val k (K.gen (Fin.ofNat (A.length + b.n + 1) b.n) : K (A.length + (b.n + 1)))

/-- The value of the argument of generator `j`, read by `evalIn`, in the model of a tower. -/
noncomputable def genArg (b : Built A.length) (j : ℕ) : Model k (b.n + 1) :=
  match evalIn A (n := b.n) b.gens (b.gens.getD j (.rat 0)).arg with
  | .ok w => K.val k w
  | .error _ => 0

/-- The generators of a tower in a field `E` over its model. -/
noncomputable def genVals (b : Built A.length) {E : Type} [Field E]
    (φ : Model k (b.n + 1) →+* E) : Elem.GenVals E b.n where
  isExp j := (b.gens.getD j (.rat 0)).isExp
  arg j := φ (b.genArg k j)
  θ j := φ (K.val k (K.gen (⟨j, by omega⟩ : Fin (A.length + (b.n + 1)))))

/-- The valuation by values of the terms of a tower in `E`, with `lg` for other logarithms. -/
noncomputable def valuation (b : Built A.length) {E : Type} [Field E]
    (φ : Model k (b.n + 1) →+* E) (lg : E → E) : Elem k → E :=
  Elem.valOf (φ.comp (algebraMap k _)) (φ (b.xVal k)) (b.genVals k φ) lg

variable {k}

theorem genArg_eq {b : Built A.length} {j : ℕ} {w : K (A.length + (b.n + 1))}
    (h : evalIn A (n := b.n) b.gens (b.gens.getD j (.rat 0)).arg = .ok w) :
    b.genArg k j = K.val k w := by
  rw [genArg, h]

/-- The constants of `k` have derivative `0` in the model of a tower. -/
theorem derivation_algebraMap (b : Built A.length) (a : k) :
    b.tower.derivation k (algebraMap k (Model k (b.n + 1)) a) = 0 := by
  rw [Tower.derivation_eq_modelDer, modelDer_const]

/-- `x′ = 1` in the model of a tower that `build` makes. -/
theorem Steps.derivation_xVal {b : Built A.length} (hb : Steps A b) :
    b.tower.derivation k (b.xVal k) = 1 := by
  have hx : Fin.ofNat (A.length + b.n + 1) b.n = ⟨b.n, by omega⟩ := by
    ext
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [xVal, hx, derivation_gen k b b.n (by omega), hb.der_x, map_one]

variable {E : Type} [Field E] [Differential E]

/-- **The generators of a tower solve their equations** in a differential field over its model
that adds no constants. -/
theorem Steps.genVals_spec (hA : AtomsConst A) {b : Built A.length} (hb : Steps A b)
    (hk : ConstantsAre k (b.tower.derivation k)) (φ : Model k (b.n + 1) →+* E)
    (hφ : ∀ y, (φ y)′ = φ (b.tower.derivation k y)) : (b.genVals k φ).Spec := by
  have hget : ∀ j : Fin b.n, b.gens[(j : ℕ)]? = some (b.gens.getD j (.rat 0)) := fun j => by
    have hj : (j : ℕ) < b.gens.length := by rw [hb.length]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j hE => ?_, fun j j' hE ha => ?_⟩
  · simp only [genVals]
    rw [K.val_gen_lt (nc := A.length) (N := b.n + 1) k j (by omega)]
    have := model_X_ne_const (k := k) (⟨j, by omega⟩ : Fin (b.n + 1)) 0
    rw [map_zero] at this
    exact (map_ne_zero φ).2 this
  · obtain ⟨hj, w, -, hw, hd⟩ := hb.gen_der hA j _ (hget j)
    simp only [genVals]
    rw [hφ, derivation_gen k b j (by omega), hd, genArg_eq hw, hφ, derivation_val]
    by_cases hE : (b.gens.getD j (.rat 0)).isExp = true
    · simp only [hE, ↓reduceIte, map_mul]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, map_div₀]
  · obtain ⟨hj, w, -, hw, hd⟩ := hb.gen_der hA j _ (hget j)
    simp only [genVals]
    rw [genArg_eq hw]
    exact (map_ne_zero φ).2 ((map_ne_zero (K.val k)).2 (hb.log_arg_ne_zero hA hk (hget j) hw hE))
  · obtain ⟨-, w, -, hw, -⟩ := hb.gen_der hA j _ (hget j)
    obtain ⟨-, w', -, hw', -⟩ := hb.gen_der hA j' _ (hget j')
    simp only [genVals] at hE ha
    rw [genArg_eq hw, genArg_eq hw'] at ha
    have hww := K.val_injective k (φ.injective ha)
    subst hww
    exact Fin.ext (hb.gen_unique hA hk (hget j) (hget j') hw hw' hE)

/-- **The terms of a tower.** An expression that `evalIn` reads in the field of a tower that
`build` makes is a term, with the atoms as constants, for which the valuation by values is
valid, and its value is the value in the model. -/
theorem Steps.toElemAt_spec (hA : AtomsConst A) {b : Built A.length} (hb : Steps A b)
    (hk : ConstantsAre k (b.tower.derivation k)) (φ : Model k (b.n + 1) →+* E)
    (hφ : ∀ y, (φ y)′ = φ (b.tower.derivation k y)) (lg : E → E) :
    ∀ (e : Expr) {v : K (A.length + (b.n + 1))}, evalIn A (n := b.n) b.gens e = .ok v →
      (e.toElemAt (atomOf k A)).Valid (φ.comp (algebraMap k _)) (φ (b.xVal k))
        (b.valuation k φ lg) ∧
      b.valuation k φ lg (e.toElemAt (atomOf k A)) = φ (K.val k v) := by
  have hγ := hb.genVals_spec hA hk φ hφ
  have hlen := hb.length
  -- an atom is a constant
  have hatom : ∀ (e : Expr) {i : Fin A.length}, A.finIdxOf? e = some i →
      atomOf k A e = some (algebraMap (K A.length) k (K.gen i)) := fun e i h => by
    rw [atomOf, h, Option.map_some]
  have hconst : ∀ i : Fin A.length,
      b.valuation k φ lg (.const (algebraMap (K A.length) k (K.gen i))) =
        φ (K.val k (K.ofBase (A.length + (b.n + 1)) (K.gen i))) := fun i => by
    rw [valuation, Elem.valOf, RingHom.comp_apply, K.val_ofBase]
  -- a generator is not an atom
  have hgen : ∀ (e : Expr) {j : ℕ}, b.gens.idxOf? e = some j →
      ∃ hj : j < b.n, b.gens[j]? = some e ∧ atomOf k A e = none := fun e j h => by
    obtain ⟨hjl, hje, -⟩ := List.idxOf?_eq_some_iff.1 h
    refine ⟨hlen ▸ hjl, hje ▸ List.getElem?_eq_getElem hjl, ?_⟩
    rw [atomOf, Option.map_eq_none_iff, List.finIdxOf?_eq_none_iff]
    intro hm
    have h1 := hA e hm
    rw [hb.hasX e (hje ▸ List.getElem_mem hjl)] at h1
    cases h1
  have hval : ∀ {e : Expr} {j : ℕ} (hj : j < b.n), b.gens[j]? = some e →
      φ (K.val k (K.gen (Fin.ofNat (A.length + b.n + 1) j) : K (A.length + (b.n + 1)))) =
        (b.genVals k φ).θ ⟨j, hj⟩ := fun {e j} hj _ => by
    simp only [genVals]
    congr 3
    ext
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  intro e
  induction e with
  | x =>
    intro v h
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  | rat q =>
    intro v h
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨trivial, ?_⟩
    simp only [Expr.toElemAt, valuation, Elem.valOf, map_ratCast]
  | I =>
    intro v h
    change (match b.gens.idxOf? Expr.I with
      | some j => (pure (K.gen (Fin.ofNat (A.length + b.n + 1) j)) :
          Except String (K (A.length + (b.n + 1))))
      | none =>
        match A.finIdxOf? Expr.I with
        | some i => pure (K.ofBase (A.length + (b.n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {Expr.I.toStr}") = .ok v at h
    split at h
    · rename_i j hj
      obtain ⟨hj', hg, -⟩ := hgen _ hj
      obtain ⟨-, -, hG, -⟩ := hb.gen_der hA j _ hg
      rcases hG with ⟨u, hu⟩ | ⟨u, hu⟩ <;> cases hu
    · split at h
      · rename_i i hi
        cases h
        refine ⟨trivial, ?_⟩
        simp only [Expr.toElemAt, hatom _ hi, Option.getD_some]
        exact hconst i
      · cases h
  | pi =>
    intro v h
    change (match b.gens.idxOf? Expr.pi with
      | some j => (pure (K.gen (Fin.ofNat (A.length + b.n + 1) j)) :
          Except String (K (A.length + (b.n + 1))))
      | none =>
        match A.finIdxOf? Expr.pi with
        | some i => pure (K.ofBase (A.length + (b.n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {Expr.pi.toStr}") = .ok v at h
    split at h
    · rename_i j hj
      obtain ⟨hj', hg, -⟩ := hgen _ hj
      obtain ⟨-, -, hG, -⟩ := hb.gen_der hA j _ hg
      rcases hG with ⟨u, hu⟩ | ⟨u, hu⟩ <;> cases hu
    · split at h
      · rename_i i hi
        cases h
        refine ⟨trivial, ?_⟩
        simp only [Expr.toElemAt, hatom _ hi, Option.getD_some]
        exact hconst i
      · cases h
  | exp a ih =>
    intro v h
    change (match b.gens.idxOf? (Expr.exp a) with
      | some j => (pure (K.gen (Fin.ofNat (A.length + b.n + 1) j)) :
          Except String (K (A.length + (b.n + 1))))
      | none =>
        match A.finIdxOf? (Expr.exp a) with
        | some i => pure (K.ofBase (A.length + (b.n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {(Expr.exp a).toStr}") = .ok v at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨hj', hg, hn⟩ := hgen _ hj
      obtain ⟨-, w, -, hw, -⟩ := hb.gen_der hA j _ hg
      obtain ⟨ihv, ihe⟩ := ih hw
      have hgd : b.gens.getD j (.rat 0) = .exp a := by
        rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
      have hE : (b.genVals k φ).isExp ⟨j, hj'⟩ = true := by simp only [genVals, hgd]; rfl
      have ha : (b.genVals k φ).arg ⟨j, hj'⟩ = b.valuation k φ lg (a.toElemAt (atomOf k A)) := by
        simp only [genVals]
        rw [genArg_eq (by rw [hgd]; exact hw), ihe]
      simp only [Expr.toElemAt, hn]
      exact ⟨Elem.valid_exp_valOf hγ ihv hE ha,
        (Elem.valOf_exp hγ hE ha).trans (hval hj' hg).symm⟩
    · split at h
      · rename_i i hi
        cases h
        simp only [Expr.toElemAt, hatom _ hi]
        exact ⟨trivial, hconst i⟩
      · cases h
  | log a ih =>
    intro v h
    change (match b.gens.idxOf? (Expr.log a) with
      | some j => (pure (K.gen (Fin.ofNat (A.length + b.n + 1) j)) :
          Except String (K (A.length + (b.n + 1))))
      | none =>
        match A.finIdxOf? (Expr.log a) with
        | some i => pure (K.ofBase (A.length + (b.n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {(Expr.log a).toStr}") = .ok v at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨hj', hg, hn⟩ := hgen _ hj
      obtain ⟨-, w, -, hw, -⟩ := hb.gen_der hA j _ hg
      obtain ⟨ihv, ihe⟩ := ih hw
      have hgd : b.gens.getD j (.rat 0) = .log a := by
        rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
      have hE : (b.genVals k φ).isExp ⟨j, hj'⟩ = false := by simp only [genVals, hgd]; rfl
      have ha : (b.genVals k φ).arg ⟨j, hj'⟩ = b.valuation k φ lg (a.toElemAt (atomOf k A)) := by
        simp only [genVals]
        rw [genArg_eq (by rw [hgd]; exact hw), ihe]
      simp only [Expr.toElemAt, hn]
      refine ⟨Elem.valid_log_valOf hγ ihv ?_ fun h => absurd ⟨_, hE, ha⟩ h,
        (Elem.valOf_log hγ hE ha).trans (hval hj' hg).symm⟩
      have h0 := hγ.arg_ne_zero _ hE
      rw [ha] at h0
      exact h0
    · split at h
      · rename_i i hi
        cases h
        simp only [Expr.toElemAt, hatom _ hi]
        exact ⟨trivial, hconst i⟩
      · cases h
  | add a c iha ihc =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        obtain ⟨h1, h2⟩ := iha hx
        obtain ⟨h3, h4⟩ := ihc hy
        refine ⟨⟨h1, h3⟩, ?_⟩
        simp only [Expr.toElemAt, valuation, Elem.valOf] at h2 h4 ⊢
        rw [h2, h4, map_add, map_add]
  | mul a c iha ihc =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        obtain ⟨h1, h2⟩ := iha hx
        obtain ⟨h3, h4⟩ := ihc hy
        refine ⟨⟨h1, h3⟩, ?_⟩
        simp only [Expr.toElemAt, valuation, Elem.valOf] at h2 h4 ⊢
        rw [h2, h4, map_mul, map_mul]
  | neg a ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      cases h
      obtain ⟨h1, h2⟩ := ih hx
      refine ⟨h1, ?_⟩
      simp only [Expr.toElemAt, valuation, Elem.valOf] at h2 ⊢
      rw [h2, map_neg, map_neg]
  | inv a ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h with h0
      cases h
      obtain ⟨h1, h2⟩ := ih hx
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · simp only [valuation] at h2 ⊢
        rw [Elem.eval_valOf, h2]
        exact (map_ne_zero φ).2 ((map_ne_zero (K.val k)).2 h0)
      · simp only [Expr.toElemAt, valuation, Elem.valOf] at h2 ⊢
        rw [h2, map_inv₀, map_inv₀]
  | pow a m ih =>
    intro v h
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h with h0
      cases h
      obtain ⟨h1, h2⟩ := ih hx
      have hnp : ∀ n, (Elem.npow (a.toElemAt (atomOf k A)) n).Valid (φ.comp (algebraMap k _))
          (φ (b.xVal k)) (b.valuation k φ lg) ∧
          b.valuation k φ lg (Elem.npow (a.toElemAt (atomOf k A)) n) =
            φ (K.val k x) ^ n := fun n =>
        ⟨Elem.valid_npow h1 n, by simp only [valuation] at h2 ⊢; rw [Elem.valOf_npow, h2]⟩
      rw [map_zpow₀, map_zpow₀]
      simp only [Expr.toElemAt]
      split_ifs with hm
      · refine ⟨(hnp _).1, ?_⟩
        rw [(hnp _).2, ← zpow_natCast, Int.natAbs_of_nonneg hm]
      · have hx0 : x ≠ 0 := fun hx0 => h0 ⟨hx0, by omega⟩
        have hp0 : φ (K.val k x) ^ m.natAbs ≠ 0 :=
          pow_ne_zero _ ((map_ne_zero φ).2 ((map_ne_zero (K.val k)).2 hx0))
        refine ⟨⟨(hnp _).1, ?_⟩, ?_⟩
        · simp only [valuation] at hnp ⊢
          rw [Elem.eval_valOf, (hnp _).2]
          exact hp0
        · simp only [valuation, Elem.valOf] at hnp ⊢
          rw [(hnp _).2, ← zpow_natCast, ← zpow_neg]
          congr 1
          omega

end Built

namespace Built

variable {A : List Expr}

/-- `evalIn` reads a generator as its variable. -/
theorem evalIn_of_idxOf {n : ℕ} {gens : List Expr} {e : Expr} (he : e.IsGen) {j : ℕ}
    (h : gens.idxOf? e = some j) :
    evalIn A (n := n) gens e = .ok (K.gen (Fin.ofNat (A.length + n + 1) j)) := by
  rcases he with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · change (match gens.idxOf? (Expr.exp u) with
      | some j => (pure (K.gen (Fin.ofNat (A.length + n + 1) j)) :
          Except String (K (A.length + (n + 1))))
      | none =>
        match A.finIdxOf? (Expr.exp u) with
        | some i => pure (K.ofBase (A.length + (n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {(Expr.exp u).toStr}") = _
    rw [h]
    rfl
  · change (match gens.idxOf? (Expr.log u) with
      | some j => (pure (K.gen (Fin.ofNat (A.length + n + 1) j)) :
          Except String (K (A.length + (n + 1))))
      | none =>
        match A.finIdxOf? (Expr.log u) with
        | some i => pure (K.ofBase (A.length + (n + 1)) (K.gen i))
        | none => throw s!"a constant that is not an atom, {(Expr.log u).toStr}") = _
    rw [h]
    rfl

/-- `evalIn` reads the variables of a tower, the generators and `x`, as its variables. -/
theorem Steps.evalIn_var [AlphaFits pα A.length] (hA : AtomsConst A) {b : Built A.length}
    (hb : Steps A b)
    (i : Fin (b.n + 1)) :
    evalIn A (n := b.n) b.gens ((b.gens ++ [Expr.x]).getD i (.rat 0)) =
      .ok (K.gen (⟨i, by omega⟩ : Fin (A.length + (b.n + 1)))) := by
  have hlen := hb.length
  by_cases hi : (i : ℕ) < b.n
  · have hi' : (i : ℕ) < b.gens.length := by omega
    have hget : b.gens[(i : ℕ)]? = some b.gens[(i : ℕ)] := List.getElem?_eq_getElem hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', hget, Option.getD_some]
    have hidx : b.gens.idxOf? b.gens[(i : ℕ)] = some i :=
      List.idxOf?_eq_some_iff.2 ⟨hi', rfl, fun j hj h => by
        have := (List.Nodup.getElem_inj_iff hb.nodup).1 h
        omega⟩
    have hval : (K.gen (Fin.ofNat (A.length + b.n + 1) i) : K (A.length + (b.n + 1))) =
        K.gen ⟨i, by omega⟩ := by
      congr 1
      ext
      simp only [Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨-, -, hG, -⟩ := hb.gen_der hA i _ hget
    rw [evalIn_of_idxOf hG hidx, hval]
  · have hi' : (i : ℕ) = b.n := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
      show (i : ℕ) - b.n = 0 by omega]
    simp only [List.getElem?_cons_zero, Option.getD_some, evalIn, pure, Except.pure,
      Except.ok.injEq]
    congr 1
    ext
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), hi']

end Built

section Answers

open MvPolynomial Differential

variable {k : Type} [Field k] {N : ℕ}

/-- A polynomial over `k` as a term in the variables `var i`: `Σₘ cₘ Πᵢ (var i)^{mᵢ}`. -/
noncomputable def mvTerm (var : Fin N → Elem k) (p : MvPolynomial (Fin N) k) : Elem k :=
  Elem.sum (p.support.toList.map fun m =>
    .mul (.const (p.coeff m)) (Elem.prod (List.ofFn fun i => (var i).npow (m i))))

/-- An element of the model as a term in the variables `var i`: a quotient of polynomials. -/
noncomputable def fracTerm (var : Fin N → Elem k) (v : Model k N) : Elem k :=
  .mul (mvTerm var (IsFractionRing.div_surjective (A := MvPolynomial (Fin N) k) v).choose)
    (.inv (mvTerm var
      (IsFractionRing.div_surjective (A := MvPolynomial (Fin N) k) v).choose_spec.choose))

/-- An element `β` of a field over `k` as an element of `k`, when it is one. -/
noncomputable def kOf {F : Type} [Field F] [Algebra k F] (β : F) : k := by
  classical exact if h : ∃ c, algebraMap k F c = β then h.choose else 0

theorem algebraMap_kOf {F : Type} [Field F] [Algebra k F] {β : F}
    (h : β ∈ Set.range (algebraMap k F)) : algebraMap k F (kOf β) = β := by
  have h' : ∃ c, algebraMap k F c = β := h
  rw [kOf, dite_eq_left h']
  exact h'.choose_spec

/-- **An answer as a term**: `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)`, in the variables `var i`, with
the roots `β` as constants of `k`. -/
noncomputable def answerTerm (var : Fin N → Elem k) (a : ElementaryForm (Model k N)) : Elem k :=
  .add (fracTerm var a.rational) (Elem.sum (a.logs.map fun RS =>
    Elem.sum (RS.1.roots.toList.map fun β =>
      .mul (.const (kOf β)) (.log (fracTerm var (RS.2.eval β))))))

variable {E : Type} [Field E] [Differential E] {ι : k →+* E} {ξ : E} {ρ : Elem k → E}

/-- The term of a polynomial has its value, when the variables do. -/
theorem mvTerm_spec (φ : Model k N →+* E) (hι : ι = φ.comp (algebraMap k _))
    {var : Fin N → Elem k}
    (hvar : ∀ i, (var i).Valid ι ξ ρ ∧
      (var i).eval ι ξ ρ = φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i)))
    (p : MvPolynomial (Fin N) k) :
    (mvTerm var p).Valid ι ξ ρ ∧
      (mvTerm var p).eval ι ξ ρ = φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) p) := by
  refine ⟨Elem.valid_sum fun G hG => ?_, ?_⟩
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hG
    exact ⟨trivial, Elem.valid_prod fun H hH => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hH
      exact Elem.valid_npow (hvar i).1 _⟩
  · have hp : φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) p) =
        eval₂ ι (fun i => φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i))) p := by
      induction p using MvPolynomial.induction_on with
      | C a => rw [eval₂_C, algebraMap_C_eq, hι, RingHom.comp_apply]
      | add p q hp hq => rw [map_add, map_add, hp, hq, eval₂_add]
      | mul_X p i hp => rw [map_mul, map_mul, hp, eval₂_mul, eval₂_X]
    rw [hp, eval₂_eq', mvTerm, Elem.eval_sum, List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Function.comp_apply, Elem.eval, Elem.eval_prod, List.map_ofFn, List.prod_ofFn,
      Elem.eval_npow, (hvar _).2]

/-- The term of an element of the model has its value, when the variables do. -/
theorem fracTerm_spec (φ : Model k N →+* E) (hι : ι = φ.comp (algebraMap k _))
    {var : Fin N → Elem k}
    (hvar : ∀ i, (var i).Valid ι ξ ρ ∧
      (var i).eval ι ξ ρ = φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i)))
    (v : Model k N) : (fracTerm var v).Valid ι ξ ρ ∧ (fracTerm var v).eval ι ξ ρ = φ v := by
  have h := IsFractionRing.div_surjective (A := MvPolynomial (Fin N) k) v
  obtain ⟨hq, hv⟩ := h.choose_spec.choose_spec
  have hp := mvTerm_spec φ hι hvar h.choose
  have hq' := mvTerm_spec φ hι hvar h.choose_spec.choose
  have h0 : φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) h.choose_spec.choose) ≠ 0 :=
    (map_ne_zero φ).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)
  refine ⟨⟨hp.1, hq'.1, by rw [hq'.2]; exact h0⟩, ?_⟩
  simp only [fracTerm, Elem.eval]
  rw [hp.2, hq'.2, ← map_inv₀, ← map_mul, ← div_eq_mul_inv, hv]

theorem sum_map_toList {X Y : Type} [AddCommMonoid Y] (s : Multiset X) (f : X → Y) :
    (s.toList.map f).sum = (s.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

/-- **An answer as a term.** For an answer that integrates `f` over the model, with its
derivation `D` and constants `k`, and a valuation by values with generators that solve their
equations and logarithms `lg` of the `Sⱼ(β)`, the answer's term is valid and its symbolic
derivative has the value `f`, when the variables have their values. -/
theorem answerTerm_spec {n : ℕ} {γ : Elem.GenVals E n} {lg : E → E} (hγ : γ.Spec)
    (D : Derivation ℤ (Model k N) (Model k N)) (hk : ConstantsAre k D)
    (hD0 : ∀ c, D (algebraMap k (Model k N) c) = 0) (φ : Model k N →+* E)
    (hφ : ∀ y, (φ y)′ = φ (D y)) (hξ : ξ′ = 1) {var : Fin N → Elem k}
    (hvar : ∀ i, (var i).Valid (φ.comp (algebraMap k _)) ξ
        (Elem.valOf (φ.comp (algebraMap k _)) ξ γ lg) ∧
      Elem.valOf (φ.comp (algebraMap k _)) ξ γ lg (var i) =
        φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i)))
    {a : ElementaryForm (Model k N)} {f : Model k N} (ha : a.Integrates D f)
    (hlg : ∀ R S, (R, S) ∈ a.logs → ∀ β ∈ R.roots,
      (lg (φ (S.eval β)))′ = (φ (S.eval β))′ / φ (S.eval β)) :
    (answerTerm var a).Valid (φ.comp (algebraMap k _)) ξ
        (Elem.valOf (φ.comp (algebraMap k _)) ξ γ lg) ∧
      (answerTerm var a).deriv.eval (φ.comp (algebraMap k _)) ξ
        (Elem.valOf (φ.comp (algebraMap k _)) ξ γ lg) = φ f := by
  set ι := φ.comp (algebraMap k (Model k N))
  have hvar' : ∀ i, (var i).Valid ι ξ (Elem.valOf ι ξ γ lg) ∧
      (var i).eval ι ξ (Elem.valOf ι ξ γ lg) =
        φ (algebraMap (MvPolynomial (Fin N) k) (Model k N) (X i)) :=
    fun i => ⟨(hvar i).1, (Elem.eval_valOf _).trans (hvar i).2⟩
  have hfrac := fun v => fracTerm_spec φ rfl hvar' v
  have hι : ∀ c, (ι c)′ = 0 := fun c => by rw [RingHom.comp_apply, hφ, hD0, map_zero]
  have hnode : ∀ RS ∈ a.logs, ∀ β ∈ RS.1.roots,
      (Elem.mul (.const (kOf β)) (.log (fracTerm var (RS.2.eval β)))).Valid ι ξ
        (Elem.valOf ι ξ γ lg) ∧
      ((Elem.mul (.const (kOf β)) (.log (fracTerm var (RS.2.eval β)))).eval ι ξ
        (Elem.valOf ι ξ γ lg))′ =
        φ (β * D (RS.2.eval β) / RS.2.eval β) := by
    intro RS hRS β hβ
    have hβk : algebraMap k _ (kOf β) = β :=
      algebraMap_kOf (hk β (ha.root_const RS.1 RS.2 hRS β hβ))
    have hS := ha.eval_ne_zero RS.1 RS.2 hRS β hβ
    obtain ⟨hG, hGe⟩ := hfrac (RS.2.eval β)
    have hGV : (Elem.valOf ι ξ γ lg) (fracTerm var (RS.2.eval β)) = φ (RS.2.eval β) :=
      (Elem.eval_valOf _).symm.trans hGe
    have hlog : (Elem.log (fracTerm var (RS.2.eval β))).Valid ι ξ (Elem.valOf ι ξ γ lg) :=
      Elem.valid_log_valOf hγ hG (by rw [hGV]; exact (map_ne_zero φ).2 hS)
        (fun _ => by rw [hGV]; exact hlg RS.1 RS.2 hRS β hβ)
    refine ⟨⟨trivial, hlog⟩, ?_⟩
    simp only [Elem.eval]
    rw [Derivation.leibniz, hι, smul_zero, add_zero, smul_eq_mul, hlog.2.2, hGe, hφ,
      RingHom.comp_apply, hβk, map_div₀, map_mul]
    ring
  have hvalid : (answerTerm var a).Valid ι ξ (Elem.valOf ι ξ γ lg) :=
    ⟨(hfrac _).1, Elem.valid_sum fun T hT => by
      obtain ⟨RS, hRS, rfl⟩ := List.mem_map.1 hT
      exact Elem.valid_sum fun T' hT' => by
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hT'
        exact (hnode RS hRS β (Multiset.mem_toList.1 hβ)).1⟩
  refine ⟨hvalid, ?_⟩
  rw [(Elem.valid_deriv hι hξ _ hvalid).2, ← ha.deriv_eq, ElementaryForm.deriv]
  simp only [answerTerm, Elem.eval, Elem.eval_sum, map_add, map_list_sum, List.map_map]
  congr 1
  · exact (congrArg _ (hfrac _).2).trans (hφ _)
  · refine congrArg List.sum (List.map_congr_left fun RS hRS => ?_)
    simp only [Function.comp_apply, Elem.eval_sum, map_list_sum, List.map_map]
    rw [← sum_map_toList, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun β hβ => ?_)
    exact (hnode RS hRS β (Multiset.mem_toList.1 hβ)).2

end Answers

end SympyProofs.Calculus.RischExpLogDecide
