module

public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Tower
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Elem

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
  leaves of the constants as constants of `k`, valid under the valuation by values of the
  generators, with the value that `evalIn` gives.
* **Answers as terms** (`answerTerm_spec`). An element of the model is a quotient of
  polynomials in the terms of the variables (`fracTerm`), and an answer
  `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` that integrates `f` is a valid term (`answerTerm`), with
  the roots `β` as constants of `k`, whose symbolic derivative has the value `f`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

section Cons

variable {C : ConstField}

/-- A leaf read in the field below is read again, lifted, after a generator `g` in `x` that is not
a generator below. -/
theorem evalLeaf_cons (hC : C.IsConst) {n : ℕ} {gens : List Expr} (hlen : gens.length = n)
    {g : Expr} (hg : g ∉ gens) (hgen : g.IsGen) (hx : g.hasX = true) {e : Expr} {v : K C.Γ (n + 1)}
    (h : evalLeaf C gens e = some v) :
    evalLeaf C (n := n + 1) (g :: gens) e = some (K.lift v) := by
  subst hlen
  unfold evalLeaf at h ⊢
  rw [List.cons_append, List.idxOf?_cons]
  split at h
  · rename_i j hj
    cases h
    obtain ⟨hjl, hje, -⟩ := List.idxOf?_eq_some_iff.1 hj
    have hge : g ≠ e := fun h => by
      rcases List.mem_append.1 (hje ▸ List.getElem_mem hjl) with h' | h'
      · exact hg (h ▸ h')
      · rw [List.mem_singleton.1 h'] at h
        rcases h ▸ hgen with ⟨u, hu⟩ | ⟨u, hu⟩ <;> cases hu
    rw [List.length_append, List.length_singleton] at hjl
    rw [beq_false_of_ne hge]
    simp only [Bool.false_eq_true, ↓reduceIte, hj, Option.map_some, Option.some.injEq]
    rw [K.lift_gen]
    congr 1
    ext
    simp only [Fin.val_ofNat, Fin.val_succ]
    rw [Nat.mod_eq_of_lt (by unfold Consts.vars; omega),
      Nat.mod_eq_of_lt (by unfold Consts.vars; omega)]
  · rename_i hj
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hge : g ≠ e := fun h => by simp [h, hC.leaf hc] at hx
    rw [beq_false_of_ne hge]
    simp only [Bool.false_eq_true, ↓reduceIte, hj, Option.map_none, hc, Option.map_some]
    rfl

/-- **Pushing a generator.** A value that `evalIn` reads in the field below is read again,
lifted, after a generator `g` in `x` that is not a generator below. -/
theorem evalIn_cons (hC : C.IsConst) {n : ℕ} {gens : List Expr} (hlen : gens.length = n)
    {g : Expr} (hg : g ∉ gens) (hgen : g.IsGen) (hgx : g.hasX = true) {e : Expr}
    {v : K C.Γ (n + 1)} (h : evalIn C gens e = some v) :
    evalIn C (n := n + 1) (g :: gens) e = some (K.lift v) := by
  have hadd : ∀ x y : K C.Γ (n + 1), K.lift (x + y) = K.lift x + K.lift y := map_add K.liftHom
  have hmul : ∀ x y : K C.Γ (n + 1), K.lift (x * y) = K.lift x * K.lift y := map_mul K.liftHom
  have hneg : ∀ x : K C.Γ (n + 1), K.lift (-x) = -K.lift x := map_neg K.liftHom
  have hinv : ∀ x : K C.Γ (n + 1), K.lift x⁻¹ = (K.lift x)⁻¹ := map_inv₀ K.liftHom
  have hpow : ∀ (x : K C.Γ (n + 1)) (k : ℤ), K.lift (x ^ k) = K.lift x ^ k := map_zpow₀ K.liftHom
  have hrat : ∀ q : ℚ, K.lift (q : K C.Γ (n + 1)) = q := map_ratCast K.liftHom
  have hzero : ∀ x : K C.Γ (n + 1), K.lift x = 0 ↔ x = 0 := fun _ => map_eq_zero K.liftHom
  refine Expr.evalBy_rec (W := fun e v => evalIn C (n := n + 1) (g :: gens) e = some (K.lift v)) h
    (fun q => ?_) (fun ha hb => ?_) (fun ha hb => ?_) (fun ha => ?_) (fun ha h0 => ?_)
    (fun ha h0 => ?_) (fun hl h _ => ?_)
  all_goals try simp only [evalIn] at ha hb
  all_goals try simp only [evalIn] at ha
  all_goals try simp only [decide_eq_false_iff_not] at h0
  · simp [evalIn, Expr.evalBy, hrat]
  · simp [evalIn, Expr.evalBy, ha, hb, hadd]
  · simp [evalIn, Expr.evalBy, ha, hb, hmul]
  · simp [evalIn, Expr.evalBy, ha, hneg]
  · simp [evalIn, Expr.evalBy, ha, h0, hinv, hzero]
  · simp [evalIn, Expr.evalBy, ha, hpow, hzero]
    exact fun hx => not_lt.1 fun hk => h0 hk hx
  · rename_i e v _
    have := evalLeaf_cons hC hlen hg hgen hgx h
    cases e <;> first | exact this | cases hl

end Cons

namespace Built

variable {C : ConstField}

/-- The derivation of a step extends the one below. -/
theorem der_stepTower_lift {k : ℕ} (t : Tower C.Γ (k + 1)) (isExp : Bool)
    (a y : K C.Γ (k + 1)) :
    K.der (stepTower t isExp a).der (K.lift y) = K.lift (K.der t.der y) := by
  unfold stepTower
  split
  · exact Tower.der_exp_lift t a y
  · exact Tower.der_log_lift t a y

/-- The derivative of the new generator of a step: `u′ θ` or `a′ / a`. -/
theorem der_stepTower_zero {k : ℕ} (t : Tower C.Γ (k + 1)) (isExp : Bool)
    (a : K C.Γ (k + 1)) :
    (stepTower t isExp a).der 0 =
      if isExp then K.lift (K.der t.der a) * K.gen 0 else K.lift (K.der t.der a / a) := by
  cases isExp
  · simp only [stepTower, Bool.false_eq_true, ↓reduceIte]
    exact Tower.der_spec.log_der t a
  · simp only [stepTower, ↓reduceIte]
    exact Tower.der_spec.exp_der t a

/-- Below the new generator of a step, the generators keep their derivatives. -/
theorem der_stepTower_succ {k : ℕ} (t : Tower C.Γ (k + 1)) (isExp : Bool)
    (a : K C.Γ (k + 1)) (i : Fin (k + 1)) :
    (stepTower t isExp a).der i.succ = K.lift (t.der i) := by
  unfold stepTower
  split
  · exact Tower.der_spec.exp_below _ _ i
  · exact Tower.der_spec.log_below _ _ i

/-- The generators of a tower that `build` makes are distinct. -/
theorem Steps.nodup {b : Built C.Γ} (hb : Steps C b) : b.gens.Nodup := by
  induction hb with
  | x => exact List.nodup_nil
  | push _ _ _ hn _ ih => exact List.nodup_cons.2 ⟨hn, ih⟩

/-- The generators of a tower that `build` makes are exponentials and logarithms. -/
theorem Steps.isGen {b : Built C.Γ} (hb : Steps C b) : ∀ g ∈ b.gens, g.IsGen := by
  induction hb with
  | x => exact fun _ h => absurd h List.not_mem_nil
  | push _ hg _ _ _ ih => exact List.forall_mem_cons.2 ⟨hg, ih⟩

/-- The generators of a tower that `build` makes are in `x`. -/
theorem Steps.hasX {b : Built C.Γ} (hb : Steps C b) : ∀ g ∈ b.gens, g.hasX = true := by
  induction hb with
  | x => exact fun _ h => absurd h List.not_mem_nil
  | push _ _ hx _ _ ih =>
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact hx
    · exact ih g' hg'

/-- In a tower that `build` makes, `x` has derivative `1`. -/
theorem Steps.der_x {b : Built C.Γ} (hb : Steps C b) :
    b.tower.der ⟨b.n, by omega⟩ = 1 := by
  induction hb with
  | x => exact Tower.der_spec.x_der
  | @push b g a _ _ _ _ _ ih =>
    change (stepTower b.tower g.isExp a).der (⟨b.n, by omega⟩ : Fin (b.n + 1)).succ = 1
    rw [der_stepTower_succ, ih]
    exact map_one K.liftHom

/-- **The generators of a tower that `build` makes.** Generator `j` is `exp u` or `log a`, the
value `w` of its argument is read by `evalIn`, and its derivative is `w′ θⱼ` or `w′ / w`. -/
theorem Steps.gen_der (hC : C.IsConst) {b : Built C.Γ}
    (hb : Steps C b) :
    ∀ (j : ℕ) (g : Expr), b.gens[j]? = some g → ∃ (hj : j < b.n) (w : K C.Γ (b.n + 1)),
      g.IsGen ∧ evalIn C (n := b.n) b.gens g.arg = some w ∧
      b.tower.der ⟨j, by omega⟩ = if g.isExp then K.der b.tower.der w *
        K.gen ⟨j, by unfold Consts.vars; omega⟩ else K.der b.tower.der w / w := by
  induction hb with
  | x => intro j g h; simp at h
  | @push b g a hb hg hx hn ha ih =>
    have hlen := hb.length
    intro j g' hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨Nat.succ_pos _, K.lift a, hg, evalIn_cons hC hlen hn hg hx ha, ?_⟩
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
      refine ⟨Nat.succ_lt_succ hj', K.lift w, hg', evalIn_cons hC hlen hn hg hx hw, ?_⟩
      change (stepTower b.tower g.isExp a).der (⟨j, by omega⟩ : Fin (b.n + 1)).succ = _
      rw [der_stepTower_succ, hd, der_stepTower_lift]
      split_ifs
      · rw [show ∀ x y : K C.Γ (b.n + 1), K.lift (x * y) = K.lift x * K.lift y from
          map_mul K.liftHom, K.lift_gen]
        rfl
      · exact map_div₀ K.liftHom _ _

end Built

section Model

open MvPolynomial

variable {k : Type} [Field k] {Γ : Consts} {N : ℕ}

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

variable (k) [Algebra (K Γ 0) k]

/-- A generator of the tower is its variable of the model. -/
theorem K.val_gen_lt (j : ℕ) (hj : j < N) :
    K.val k (n := N) (K.gen (⟨j, by unfold Consts.vars; omega⟩ : Fin (Γ.vars N))) =
      algebraMap (MvPolynomial (Fin N) k) (Model k N) (X ⟨j, hj⟩) := by
  rw [K.val_gen, mvVal_X]
  simp only [hj, ↓reduceDIte]

end Model

namespace Built

open MvPolynomial

variable {C : ConstField} (k : Type) [Field k] [Algebra (K C.Γ 0) k]

/-- The derivation of the tower on a value is the value of the derivation in `K`. -/
theorem derivation_val (b : Built C.Γ) (y : K C.Γ (b.n + 1)) :
    b.tower.derivation k (K.val k y) = K.val k (K.der b.tower.der y) := by
  rw [Tower.derivation_eq_modelDer, K.val_der]

/-- The derivation of the tower on a generator is its derivative in `K`. -/
theorem derivation_gen (b : Built C.Γ) (j : ℕ) (hj : j < b.n + 1) :
    b.tower.derivation k (K.val k
        (K.gen (⟨j, by unfold Consts.vars; omega⟩ : Fin (C.Γ.vars (b.n + 1))))) =
      K.val k (b.tower.der ⟨j, hj⟩) := by
  rw [derivation_val]
  exact congrArg _ (K.der_gen b.tower.der ⟨j, hj⟩)

variable {k}

/-- **Generators are distinct.** In a tower that `build` makes, two generators of the same kind
with arguments of the same value are the same: otherwise their quotient or difference would be a
new constant. -/
theorem Steps.gen_unique (hC : C.IsConst) {b : Built C.Γ} (hb : Steps C b)
    (hk : ConstantsAre k (b.tower.derivation k)) {j j' : ℕ} {g g' : Expr}
    {w : K C.Γ (b.n + 1)} (h : b.gens[j]? = some g) (h' : b.gens[j']? = some g')
    (hw : evalIn C (n := b.n) b.gens g.arg = some w)
    (hw' : evalIn C (n := b.n) b.gens g'.arg = some w) (hE : g.isExp = g'.isExp) : j = j' := by
  obtain ⟨hj, w₁, -, hw₁, hd⟩ := hb.gen_der hC j g h
  obtain ⟨hj', w₂, -, hw₂, hd'⟩ := hb.gen_der hC j' g' h'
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
theorem Steps.log_arg_ne_zero (hC : C.IsConst) {b : Built C.Γ} (hb : Steps C b)
    (hk : ConstantsAre k (b.tower.derivation k)) {j : ℕ} {g : Expr}
    {w : K C.Γ (b.n + 1)} (h : b.gens[j]? = some g)
    (hw : evalIn C (n := b.n) b.gens g.arg = some w) (hE : g.isExp = false) : w ≠ 0 := by
  obtain ⟨hj, w₁, -, hw₁, hd⟩ := hb.gen_der hC j g h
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

variable {C : ConstField} (k : Type) [Field k] [Algebra (K C.Γ 0) k]

/-- The leaves of the constants as constants of `k`. -/
noncomputable def atomOf (C : ConstField) [Algebra (K C.Γ 0) k] : Expr → Option k :=
  fun e => (C.leaf e).map fun c => algebraMap (K C.Γ 0) k (K.mk c)

/-- The value of `x` in the model of a tower. -/
noncomputable def xVal (b : Built C.Γ) : Model k (b.n + 1) :=
  K.val k (K.gen (Fin.ofNat _ b.n) : K C.Γ (b.n + 1))

/-- The value of the argument of generator `j`, read by `evalIn`, in the model of a tower. -/
noncomputable def genArg (b : Built C.Γ) (j : ℕ) : Model k (b.n + 1) :=
  match evalIn C (n := b.n) b.gens (b.gens.getD j (.rat 0)).arg with
  | some w => K.val k w
  | none => 0

/-- The generators of a tower in a field `E` over its model. -/
noncomputable def genVals (b : Built C.Γ) {E : Type} [Field E]
    (φ : Model k (b.n + 1) →+* E) : Elem.GenVals E b.n where
  isExp j := (b.gens.getD j (.rat 0)).isExp
  arg j := φ (b.genArg k j)
  θ j := φ (K.val k (K.gen (⟨j, by unfold Consts.vars; omega⟩ : Fin (C.Γ.vars (b.n + 1)))))

/-- The valuation by values of the terms of a tower in `E`, with `lg` for other logarithms. -/
noncomputable def valuation (b : Built C.Γ) {E : Type} [Field E]
    (φ : Model k (b.n + 1) →+* E) (lg : E → E) : Elem k → E :=
  Elem.valOf (φ.comp (algebraMap k _)) (φ (b.xVal k)) (b.genVals k φ) lg

variable {k}

theorem genArg_eq {b : Built C.Γ} {j : ℕ} {w : K C.Γ (b.n + 1)}
    (h : evalIn C (n := b.n) b.gens (b.gens.getD j (.rat 0)).arg = some w) :
    b.genArg k j = K.val k w := by
  rw [genArg, h]

/-- The constants of `k` have derivative `0` in the model of a tower. -/
theorem derivation_algebraMap (b : Built C.Γ) (a : k) :
    b.tower.derivation k (algebraMap k (Model k (b.n + 1)) a) = 0 := by
  rw [Tower.derivation_eq_modelDer, modelDer_const]

/-- `x′ = 1` in the model of a tower that `build` makes. -/
theorem Steps.derivation_xVal {b : Built C.Γ} (hb : Steps C b) :
    b.tower.derivation k (b.xVal k) = 1 := by
  have hx : (Fin.ofNat _ b.n : Fin (C.Γ.vars (b.n + 1))) =
      ⟨b.n, by unfold Consts.vars; omega⟩ := by
    ext
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by unfold Consts.vars; omega)
  rw [xVal, hx, derivation_gen k b b.n (by omega), hb.der_x, map_one]

variable {E : Type} [Field E] [Differential E]

/-- **The generators of a tower solve their equations** in a differential field over its model
that adds no constants. -/
theorem Steps.genVals_spec (hC : C.IsConst) {b : Built C.Γ} (hb : Steps C b)
    (hk : ConstantsAre k (b.tower.derivation k)) (φ : Model k (b.n + 1) →+* E)
    (hφ : ∀ y, (φ y)′ = φ (b.tower.derivation k y)) : (b.genVals k φ).Spec := by
  have hget : ∀ j : Fin b.n, b.gens[(j : ℕ)]? = some (b.gens.getD j (.rat 0)) := fun j => by
    have hj : (j : ℕ) < b.gens.length := by rw [hb.length]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  refine ⟨fun j => ?_, fun j => ?_, fun j hE => ?_, fun j j' hE ha => ?_⟩
  · simp only [genVals]
    rw [K.val_gen_lt (Γ := C.Γ) (N := b.n + 1) k j (by omega)]
    have := model_X_ne_const (k := k) (⟨j, by omega⟩ : Fin (b.n + 1)) 0
    rw [map_zero] at this
    exact (map_ne_zero φ).2 this
  · obtain ⟨hj, w, -, hw, hd⟩ := hb.gen_der hC j _ (hget j)
    simp only [genVals]
    rw [hφ, derivation_gen k b j (by omega), hd, genArg_eq hw, hφ, derivation_val]
    by_cases hE : (b.gens.getD j (.rat 0)).isExp = true
    · simp only [hE, ↓reduceIte, map_mul]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, map_div₀]
  · obtain ⟨hj, w, -, hw, hd⟩ := hb.gen_der hC j _ (hget j)
    simp only [genVals]
    rw [genArg_eq hw]
    exact (map_ne_zero φ).2 ((map_ne_zero (K.val k)).2 (hb.log_arg_ne_zero hC hk (hget j) hw hE))
  · obtain ⟨-, w, -, hw, -⟩ := hb.gen_der hC j _ (hget j)
    obtain ⟨-, w', -, hw', -⟩ := hb.gen_der hC j' _ (hget j')
    simp only [genVals] at hE ha
    rw [genArg_eq hw, genArg_eq hw'] at ha
    have hww := K.val_injective k (φ.injective ha)
    subst hww
    exact Fin.ext (hb.gen_unique hC hk (hget j) (hget j') hw hw' hE)

/-- **The terms of a tower.** An expression that `evalIn` reads in the field of a tower that
`build` makes is a term, with the leaves of the constants as constants, for which the valuation by
values is valid, and its value is the value in the model. -/
theorem Steps.toElemAt_spec (hC : C.IsConst) {b : Built C.Γ} (hb : Steps C b)
    (hk : ConstantsAre k (b.tower.derivation k)) (φ : Model k (b.n + 1) →+* E)
    (hφ : ∀ y, (φ y)′ = φ (b.tower.derivation k y)) (lg : E → E) {e : Expr}
    {v : K C.Γ (b.n + 1)} (h : evalIn C (n := b.n) b.gens e = some v) :
    (e.toElemAt (atomOf k C)).Valid (φ.comp (algebraMap k _)) (φ (b.xVal k))
      (b.valuation k φ lg) ∧
    b.valuation k φ lg (e.toElemAt (atomOf k C)) = φ (K.val k v) := by
  have hγ := hb.genVals_spec hC hk φ hφ
  have hlen := hb.length
  refine Expr.evalBy_rec (W := fun e v => (e.toElemAt (atomOf k C)).Valid
      (φ.comp (algebraMap k _)) (φ (b.xVal k)) (b.valuation k φ lg) ∧
      b.valuation k φ lg (e.toElemAt (atomOf k C)) = φ (K.val k v)) h
    (fun q => ⟨trivial, ?_⟩) (fun {_ _ x y} ha hb => ⟨⟨ha.1, hb.1⟩, ?_⟩)
    (fun {_ _ x y} ha hb => ⟨⟨ha.1, hb.1⟩, ?_⟩) (fun {_ x} ha => ⟨ha.1, ?_⟩)
    (fun {a x} ha h0 => ?_) (fun {a x m} ha h0 => ?_) (fun {e v} hl h ih => ?_)
  · simp only [Expr.toElemAt, valuation, Elem.valOf, map_ratCast]
  · simp only [Expr.toElemAt, valuation, Elem.valOf] at ha hb ⊢
    rw [ha.2, hb.2, map_add, map_add]
  · simp only [Expr.toElemAt, valuation, Elem.valOf] at ha hb ⊢
    rw [ha.2, hb.2, map_mul, map_mul]
  · simp only [Expr.toElemAt, valuation, Elem.valOf] at ha ⊢
    rw [ha.2, map_neg, map_neg]
  · have h0 : x ≠ 0 := of_decide_eq_false h0
    refine ⟨⟨ha.1, ?_⟩, ?_⟩
    · have h2 := ha.2
      simp only [valuation] at h2 ⊢
      rw [Elem.eval_valOf, h2]
      exact (map_ne_zero φ).2 ((map_ne_zero (K.val k)).2 h0)
    · simp only [Expr.toElemAt, valuation, Elem.valOf] at ha ⊢
      rw [ha.2, map_inv₀, map_inv₀]
  · obtain ⟨h1, h2⟩ := ha
    have hnp : ∀ n, (Elem.npow (a.toElemAt (atomOf k C)) n).Valid (φ.comp (algebraMap k _))
        (φ (b.xVal k)) (b.valuation k φ lg) ∧
        b.valuation k φ lg (Elem.npow (a.toElemAt (atomOf k C)) n) = φ (K.val k x) ^ n := fun n =>
      ⟨Elem.valid_npow h1 n, by simp only [valuation] at h2 ⊢; rw [Elem.valOf_npow, h2]⟩
    rw [map_zpow₀, map_zpow₀]
    simp only [Expr.toElemAt]
    split_ifs with hm
    · refine ⟨(hnp _).1, ?_⟩
      rw [(hnp _).2, ← zpow_natCast, Int.natAbs_of_nonneg hm]
    · have hx0 : x ≠ 0 := of_decide_eq_false (h0 (by omega))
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
  · have hcl : ∀ c, C.leaf e = some c → e.hasX = false := fun c hc => hC.leaf hc
    unfold evalLeaf at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨hjl, hje, -⟩ := List.idxOf?_eq_some_iff.1 hj
      rw [List.length_append, List.length_singleton] at hjl
      by_cases hjn : j < b.gens.length
      · -- a generator, which is not a constant
        have hg : b.gens[j]? = some e := by
          rw [← hje, List.getElem_append_left hjn, List.getElem?_eq_getElem hjn]
        have hj' : j < b.n := hlen ▸ hjn
        have hn : atomOf k C e = none := by
          rw [atomOf, Option.map_eq_none_iff]
          by_contra hm
          obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hm
          have := hb.hasX e (List.mem_of_getElem? hg)
          rw [hcl c hc] at this
          cases this
        obtain ⟨-, w, hG, hw, -⟩ := hb.gen_der hC j _ hg
        obtain ⟨ihv, ihe⟩ := ih (a := e.arg)
          (by rcases hG with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> simp [Expr.arg]) hw
        have hgd : b.gens.getD j (.rat 0) = e := by
          rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
        have ha : (b.genVals k φ).arg ⟨j, hj'⟩ =
            b.valuation k φ lg (e.arg.toElemAt (atomOf k C)) := by
          simp only [genVals]
          rw [genArg_eq (by rw [hgd]; exact hw), ihe]
        have hval : φ (K.val k (K.gen (Fin.ofNat _ j) : K C.Γ (b.n + 1))) =
            (b.genVals k φ).θ ⟨j, hj'⟩ := by
          simp only [genVals]
          congr 3
          ext
          simp only [Fin.val_ofNat]
          exact Nat.mod_eq_of_lt (by unfold Consts.vars; omega)
        rcases hG with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · have hE : (b.genVals k φ).isExp ⟨j, hj'⟩ = true := by simp only [genVals, hgd]; rfl
          simp only [Expr.toElemAt, hn]
          exact ⟨Elem.valid_exp_valOf hγ ihv hE ha, (Elem.valOf_exp hγ hE ha).trans hval.symm⟩
        · have hE : (b.genVals k φ).isExp ⟨j, hj'⟩ = false := by simp only [genVals, hgd]; rfl
          simp only [Expr.toElemAt, hn]
          refine ⟨Elem.valid_log_valOf hγ ihv ?_ fun h => absurd ⟨_, hE, ha⟩ h,
            (Elem.valOf_log hγ hE ha).trans hval.symm⟩
          have h0 := hγ.arg_ne_zero _ hE
          rw [ha] at h0
          exact h0
      · -- the variable `x`
        have hjn' : j = b.n := by omega
        subst hjn'
        have he : e = .x := by
          rw [← hje, List.getElem_append_right (by omega)]
          simp
        subst he
        exact ⟨trivial, rfl⟩
    · -- a constant
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      have ha : atomOf k C e = some (algebraMap (K C.Γ 0) k (K.mk c)) := by
        rw [atomOf, hc, Option.map_some]
      have hconst : e.toElemAt (atomOf k C) = .const (algebraMap (K C.Γ 0) k (K.mk c)) := by
        have := hcl c hc
        cases e <;> first | (simp [Expr.isLeaf] at hl; done) | (simp [Expr.hasX] at this; done) |
          simp [Expr.toElemAt, ha]
      rw [hconst]
      exact ⟨trivial, by rw [valuation, Elem.valOf, RingHom.comp_apply, K.val_ofBase]⟩

end Built

namespace Built

variable {C : ConstField}

/-- `evalIn` reads the variables of a tower, the generators and `x`, as its variables. -/
theorem Steps.evalIn_var {b : Built C.Γ} (hb : Steps C b) (i : Fin (b.n + 1)) :
    evalIn C (n := b.n) b.gens ((b.gens ++ [Expr.x]).getD i (.rat 0)) =
      some (K.gen (⟨i, by unfold Consts.vars; omega⟩ : Fin (C.Γ.vars (b.n + 1)))) := by
  have hi : (i : ℕ) < (b.gens ++ [Expr.x]).length := by
    rw [List.length_append, hb.length]; exact i.isLt
  have hmem : ∀ g ∈ b.gens ++ [Expr.x], g.IsGen ∨ g = .x := fun g hg =>
    (List.mem_append.1 hg).imp (hb.isGen g) List.mem_singleton.1
  have hnd : (b.gens ++ [Expr.x]).Nodup := List.nodup_append.2 ⟨hb.nodup, List.nodup_singleton _,
    fun g hg g' hg' h => by
      rw [List.mem_singleton.1 hg'] at h
      rcases h ▸ hb.isGen g hg with ⟨u, hu⟩ | ⟨u, hu⟩ <;> cases hu⟩
  have hidx : (b.gens ++ [Expr.x]).idxOf? (b.gens ++ [Expr.x])[(i : ℕ)] = some (i : ℕ) :=
    List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj h => by
      have := (List.Nodup.getElem_inj_iff hnd).1 h
      omega⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hleaf : evalLeaf C (n := b.n) b.gens (b.gens ++ [Expr.x])[(i : ℕ)] =
      some (K.gen (⟨i, by unfold Consts.vars; omega⟩ : Fin (C.Γ.vars (b.n + 1)))) := by
    unfold evalLeaf
    rw [hidx]
    simp only [Option.some.injEq]
    congr 1
    ext
    exact Nat.mod_eq_of_lt (by unfold Consts.vars; omega)
  rcases hmem _ (List.getElem_mem hi) with (⟨u, hu⟩ | ⟨u, hu⟩) | hu <;>
    rw [hu] at hleaf ⊢ <;> exact hleaf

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
