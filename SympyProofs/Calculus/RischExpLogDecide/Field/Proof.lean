module

public import SympyProofs.Calculus.RischExpLogDecide.Field.Program
public import SympyProofs.Calculus.RischExpLogDecide.Field.Values
public import SympyProofs.Calculus.RischExpLogDecide.Interval.Proof
public import SympyProofs.Calculus.RischExpLogDecide.Rewrite.Proof

/-! The field of the constants is right: its atoms, its algebraic constant and its keys have the
values that it gives them (`ConstField.Valid`).

* A constant has the value of its fraction (`ConstField.constK_hasValue`).
* A new atom keeps the values (`ConstField.Valid.addAtom`).
* A new radical `β = a ^ (1/n)` keeps the values (`ConstField.Valid.addRadical`). An identity
  that holds modulo `tⁿ − G` over the representatives holds at `t = b β`, since `(b β)ⁿ` is the
  value of `G` (`evalMod_sound`). So `θ` is a root of the new polynomial, and `α` has the value of
  its fraction in `θ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog HexPolyTheory

/-- The values at `s` of the variables `vs` of a field: variable `i` is `vs[i]`. -/
noncomputable def pointOf (vs : List Expr) {N : ℕ} (s : ℝ) : Fin N → ℂ :=
  fun i => (vs.getD i (.rat 0)).val s

section PolyExpr

theorem getD_prop {P : Expr → Prop} {es : List Expr} (h0 : P (.rat 0)) (h : ∀ e ∈ es, P e)
    (i : ℕ) : P (es.getD i (.rat 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : es[i]? with
  | none => exact h0
  | some e => exact h e (List.mem_of_getElem? hi)

/-- The value of a polynomial by its first variable. -/
theorem polyAt_first {n : ℕ} (v : Fin (n + 1) → ℂ) (p : RischExpLog.Poly (n + 1)) :
    polyAt v p = (toPolynomial p.toUni).eval₂ (polyAtHom (Fin.tail v)) (v 0) := by
  have h : (MvPolynomial.aeval (R := ℤ) v).toRingHom =
      (Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℤ) (Fin.tail v)).toRingHom (v 0)).comp
        (MvPolynomial.finSuccEquiv ℤ n).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ, Fin.tail]
  have h1 := RingHom.congr_fun h (HexMvPolyTheory.toMvPolynomial p)
  refine h1.trans ?_
  change Polynomial.eval₂ _ _ (MvPolynomial.finSuccEquiv ℤ n (HexMvPolyTheory.toMvPolynomial p)) = _
  rw [← HexMvPolyTheory.recursiveMap_toUnivariate (cmp' := lexArray), Bridge.recursiveMap_eq,
    Polynomial.eval₂_map]
  refine congrArg (fun φ => Polynomial.eval₂ φ _ _) (RingHom.ext fun q => ?_)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    HexMvPolyTheory.equiv_apply, polyAtHom_apply]
  rfl

theorem eval₂_eq_sum_list {R : Type} [CommRing R] [DecidableEq R] (φ : R →+* ℂ) (x : ℂ)
    (p : Hex.DensePoly R) : (toPolynomial p).eval₂ φ x =
      ((List.range p.size).map fun i => φ (p.coeff i) * x ^ i).sum := by
  have hs : ∀ (n : ℕ) (f : ℕ → ℂ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
    fun _ _ => rfl
  rw [hs]
  by_cases h0 : p.size = 0
  · have : toPolynomial p = 0 := by
      ext i
      rw [coeff_toPolynomial, Hex.DensePoly.coeff_eq_zero_of_size_le p (by omega),
        Polynomial.coeff_zero]
      rfl
    simp [this, h0]
  · rw [Polynomial.eval₂_eq_sum_range' φ (n := p.size) (by
      rw [natDegree_toPolynomial, Hex.DensePoly.natDegree_eq_size_sub_one]; omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_toPolynomial]

/-- **The value of a polynomial as an expression.** -/
theorem val_polyExpr (s : ℝ) : ∀ {n : ℕ} (es : List Expr) (p : RischExpLog.Poly n),
    (polyExpr es p).val s = polyAt (pointOf es s) p
  | 0, _, p => by
    have hp : HexMvPolyTheory.toMvPolynomial p = MvPolynomial.C p.const := by
      ext d
      obtain ⟨m, rfl⟩ := HexMvPolyTheory.monoEquiv.surjective d
      have hm : m = Hex.Mono.zero := HexMvPolyTheory.monoEquiv.injective (Subsingleton.elim _ _)
      subst hm
      rw [HexMvPolyTheory.coeff_toMvPolynomial, MvPolynomial.coeff_C,
        ite_eq_left (Subsingleton.elim _ _)]
      rfl
    simp [polyExpr, polyAt, hp, Expr.val]
  | n + 1, es, p => by
    have ht : Fin.tail (pointOf es s : Fin (n + 1) → ℂ) = pointOf es.tail s := by
      funext i
      simp [Fin.tail, pointOf, List.getD_eq_getElem?_getD]
    unfold polyExpr
    rw [Expr.val_sumE, List.map_map, polyAt_first, eval₂_eq_sum_list]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, Expr.val_mulE, Expr.val_powE, val_polyExpr s es.tail, zpow_natCast,
      polyAtHom_apply, ht]
    rfl

theorem Expr.hasX_mulE {a b : Expr} (ha : a.hasX = false) (hb : b.hasX = false) :
    (Expr.mulE a b).hasX = false := by
  unfold Expr.mulE
  split_ifs
  · exact hb
  · exact ha
  · simp [Expr.hasX, ha, hb]

theorem Expr.hasX_powE {a : Expr} {k : ℤ} (ha : a.hasX = false) :
    (Expr.powE a k).hasX = false := by
  unfold Expr.powE
  split_ifs
  · rfl
  · exact ha
  · exact ha

theorem Expr.regular_powE_nat {a : Expr} {k : ℕ} {s : ℝ} (ha : a.Regular s) :
    (Expr.powE a k).Regular s := by
  unfold Expr.powE
  split_ifs
  · trivial
  · exact ha
  · exact ⟨ha, fun h => absurd h (by omega)⟩

/-- A polynomial in constants is one. -/
theorem hasX_polyExpr : ∀ {n : ℕ} {es : List Expr} (p : RischExpLog.Poly n),
    (∀ e ∈ es, e.hasX = false) → (polyExpr es p).hasX = false
  | 0, _, _, _ => rfl
  | n + 1, es, p, h => by
    unfold polyExpr
    refine Expr.hasX_sumE fun e he => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact Expr.hasX_mulE (hasX_polyExpr (es := es.tail) (n := n) _
      fun e he => h e (List.mem_of_mem_tail he))
      (Expr.hasX_powE (getD_prop (P := fun e => e.hasX = false) rfl h 0))

/-- A polynomial in constants, regular everywhere, is one. -/
theorem polyExpr_const : ∀ {n : ℕ} {es : List Expr} (p : RischExpLog.Poly n),
    (∀ e ∈ es, e.hasX = false ∧ ∀ s, e.Regular s) →
      (polyExpr es p).hasX = false ∧ ∀ s, (polyExpr es p).Regular s
  | 0, _, _, _ => ⟨rfl, fun _ => trivial⟩
  | n + 1, es, p, h => by
    have ih := fun q => polyExpr_const (es := es.tail) (n := n) q
      fun e he => h e (List.mem_of_mem_tail he)
    have h0 := getD_prop (P := fun e => e.hasX = false ∧ ∀ s, e.Regular s)
      ⟨rfl, fun _ => trivial⟩ h 0
    unfold polyExpr
    refine ⟨Expr.hasX_sumE fun e he => ?_, fun s => Expr.regular_sumE fun e he => ?_⟩
    all_goals obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    · exact Expr.hasX_mulE (ih _).1 (Expr.hasX_powE h0.1)
    · exact Expr.regular_mulE ((ih _).2 s) (Expr.regular_powE_nat (h0.2 s))

theorem refine_mem_of_hasX {e : Expr} (he : e.hasX = false) {good : Box → Bool}
    (h : (e.refine 0 good 64 7).isSome = true) (s : ℝ) : ∃ B : Box, B.Mem (e.val s) ∧ good B := by
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h1, h2⟩ := Expr.refine_mem hB
  exact ⟨B, by rwa [Expr.val_eq_of_hasX e he s (0 : ℚ)], h2⟩

/-- **An enclosure away from `0`.** -/
theorem polyNonzero_spec {n : ℕ} {es : List Expr} {p : RischExpLog.Poly n}
    (hes : ∀ e ∈ es, e.hasX = false ∧ ∀ s, e.Regular s) (h : polyNonzero es p = true) (s : ℝ) :
    polyAt (pointOf es s) p ≠ 0 := by
  unfold polyNonzero at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rw [Poly.isOne_iff.1 h]
    simp
  · obtain ⟨B, hB, hn⟩ := refine_mem_of_hasX (polyExpr_const p hes).1 h s
    rw [← val_polyExpr]
    exact Box.ne_zero_of_nonzero hB hn

/-- **A real form has a real value.** -/
theorem Expr.isReal_spec : ∀ (e : Expr), e.isReal = true → e.hasX = false →
    ∀ s, (e.val s).im = 0
  | .x, h, _, _ | .I, h, _, _ => by cases h
  | .rat _, _, _, _ => by simp [Expr.val]
  | .pi, _, _, _ => by simp [Expr.val]
  | .add a b, h, hx, s => by
    simp only [Expr.isReal, Bool.and_eq_true] at h
    simp only [Expr.hasX, Bool.or_eq_false_iff] at hx
    simp [Expr.val, isReal_spec a h.1 hx.1 s, isReal_spec b h.2 hx.2 s]
  | .mul a b, h, hx, s => by
    simp only [Expr.isReal, Bool.and_eq_true] at h
    simp only [Expr.hasX, Bool.or_eq_false_iff] at hx
    simp [Expr.val, isReal_spec a h.1 hx.1 s, isReal_spec b h.2 hx.2 s]
  | .neg a, h, hx, s => by simp [Expr.val, isReal_spec a h hx s]
  | .inv a, h, hx, s => by simp [Expr.val, isReal_spec a h hx s]
  | .pow a k, h, hx, s => by
    have ha : a.val s = ((a.val s).re : ℂ) := Complex.ext rfl (isReal_spec a h hx s)
    rw [Expr.val, ha, ← Complex.ofReal_zpow, Complex.ofReal_im]
  | .exp a, h, hx, s => by
    have ha : a.val s = ((a.val s).re : ℂ) := Complex.ext rfl (isReal_spec a h hx s)
    rw [Expr.val, ha, ← Complex.ofReal_exp, Complex.ofReal_im]
  | .log a, h, hx, s => by
    simp only [Expr.isReal, Bool.and_eq_true] at h
    have ha : a.val s = ((a.val s).re : ℂ) := Complex.ext rfl (isReal_spec a h.1 hx s)
    obtain ⟨B, hr, hp⟩ := (Option.any_eq_true _ _).1 h.2
    have hB := (Expr.refine_mem hr).1
    rw [← Expr.val_eq_of_hasX a hx s (0 : ℚ)] at hB
    rw [Expr.val, ha, ← Complex.ofReal_log (Ival.pos_spec hp hB.1).le, Complex.ofReal_im]

end PolyExpr

/-! The value of a fraction: the quotient of the values of its parts, with a denominator that is
not `0`. -/

section FracVal

variable {Γ : Consts} {n : ℕ} {v : Fin (Γ.vars n) → ℂ}

variable (v) in
/-- A fraction has the value `z` at `v`, with a denominator that is not `0` there. -/
def FracVal (f : Frac Γ n) (z : ℂ) : Prop :=
  polyAt v f.den ≠ 0 ∧ polyAt v f.num / polyAt v f.den = z

theorem FracVal.hasValue {f : Frac Γ n} {z : ℂ} (h : FracVal v f z) (hv : AlphaAt Γ v) :
    HasValue v (K.mk f) z :=
  (hasValue_mk hv h.1).congr h.2

theorem fracVal_of_hasValue {f : Frac Γ n} {z : ℂ} (h : HasValue v (K.mk f) z)
    (hd : polyAt v f.den ≠ 0) : FracVal v f z :=
  ⟨hd, (hasValue_mk h.alphaAt hd).unique h⟩

theorem fracVal_X (i : Fin (Γ.vars n)) : FracVal v (⟨Poly.X i, Poly.C 1⟩ : Frac Γ n) (v i) :=
  ⟨by simp, by simp⟩

end FracVal

namespace ConstField

/-- The values at `s` of the constants of the field. -/
noncomputable def point (C : ConstField) (s : ℝ) : Fin (C.Γ.vars 0) → ℂ := pointOf C.names s

/-- The constants of the field are constants, regular everywhere, with the values that the field
gives them. -/
structure Valid (C : ConstField) : Prop where
  /-- One atom for each independent constant. -/
  length : C.A.length = C.Γ.m
  /-- The atoms and the algebraic constant are constants, regular everywhere. -/
  const : ∀ b ∈ C.names, b.hasX = false ∧ ∀ s, b.Regular s
  /-- `α` is a root of its polynomial. -/
  alpha : ∀ s, AlphaAt C.Γ (n := 0) (C.point s)
  /-- The keys are constants, regular everywhere. -/
  keys_const : ∀ k ∈ C.keys, k.1.hasX = false ∧ ∀ s, k.1.Regular s
  /-- The keys have their values. -/
  keys : ∀ k ∈ C.keys, ∀ s, FracVal (Γ := C.Γ) (n := 0) (C.point s) k.2 (k.1.val s)

variable {C : ConstField}

theorem Valid.mem_A (hC : C.Valid) : ∀ b ∈ C.A, b.hasX = false ∧ ∀ s, b.Regular s :=
  fun b hb => hC.const b (List.mem_append_left _ hb)

theorem Valid.point_castSucc (hC : C.Valid) (s : ℝ) :
    (fun i : Fin C.Γ.m => C.point s i.castSucc) = pointOf C.A s := by
  funext i
  simp only [point, names, pointOf, Fin.val_castSucc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hC.length]; exact i.isLt),
    List.getD_eq_getElem?_getD]

theorem Valid.point_last (hC : C.Valid) (s : ℝ) : C.point s (Fin.last C.Γ.m) = C.α.val s := by
  simp [point, names, pointOf, List.getD_eq_getElem?_getD, hC.length]

/-- The constants have the same values at every point. -/
theorem Valid.point_eq (hC : C.Valid) (s t : ℝ) : C.point s = C.point t := funext fun _ =>
  Expr.val_eq_of_hasX _
    (getD_prop (P := fun e => e.hasX = false) rfl (fun e he => (hC.const e he).1) _) s t

theorem point_of_names {C : ConstField} {i : ℕ} (hi : i < C.Γ.vars 0) {e : Expr}
    (h : C.names[i]? = some e) (s : ℝ) : C.point s ⟨i, hi⟩ = e.val s := by
  simp [point, pointOf, List.getD_eq_getElem?_getD, h]

/-- The constants of the field are constants, and so are its keys. -/
def IsConst (C : ConstField) : Prop :=
  (∀ b ∈ C.names, b.hasX = false) ∧ ∀ k ∈ C.keys, k.1.hasX = false

theorem mem_of_find {e : Expr} {f : Frac C.Γ 0} (h : C.find e = some f) : (e, f) ∈ C.keys := by
  unfold find at h
  obtain ⟨⟨k, g⟩, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hk
  simp only [decide_eq_true_eq] at this
  exact this ▸ List.mem_of_find?_eq_some hk

/-- A leaf is a constant. -/
theorem IsConst.leaf (hC : C.IsConst) {e : Expr} {f : Frac C.Γ 0} (h : C.leaf e = some f) :
    e.hasX = false := by
  have hatom : ∀ {f}, (C.A.idxOf? e).map (fun i =>
      (⟨Poly.X (Fin.ofNat _ i), Poly.C 1⟩ : Frac C.Γ 0)) = some f → e.hasX = false := by
    intro f h
    obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hil, hie, -⟩ := List.idxOf?_eq_some_iff.1 hi
    exact hC.1 e (List.mem_append_left _ (hie ▸ List.getElem_mem hil))
  unfold ConstField.leaf at h
  split at h
  · exact hC.2 _ (mem_of_find ‹_›)
  · dsimp only at h
    split at h
    · split at h
      · have := hC.2 _ (mem_of_find ‹_›)
        simpa [Expr.radicalKey, Expr.hasX] using this
      · exact hatom h
    · exact hatom h

/-- **The leaves** have their values. -/
theorem leaf_hasValue (hC : C.Valid) {e : Expr} {f : Frac C.Γ 0} (h : C.leaf e = some f) (s : ℝ) :
    HasValue (n := 0) (C.point s) (K.mk f) (e.val s) := by
  have ha := hC.alpha s
  have hatom : ∀ {f}, (C.A.idxOf? e).map (fun i =>
      (⟨Poly.X (Fin.ofNat _ i), Poly.C 1⟩ : Frac C.Γ 0)) = some f →
      HasValue (n := 0) (C.point s) (K.mk f) (e.val s) := by
    intro f h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hil, hie, -⟩ := List.idxOf?_eq_some_iff.1 hi
    have hlt : i < C.Γ.vars 0 := by have := hC.length; simp only [Consts.vars]; omega
    refine ((fracVal_X (v := C.point s) _).hasValue ha).congr ?_
    have : (Fin.ofNat (C.Γ.vars 0) i) = ⟨i, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [this]
    exact point_of_names hlt (by rw [names, List.getElem?_append_left hil,
      List.getElem?_eq_getElem hil, hie]) s
  unfold leaf at h
  split at h
  · rename_i g hg
    cases h
    exact (hC.keys _ (mem_of_find hg) s).hasValue ha
  · dsimp only at h
    split at h
    · rename_i q a _
      split at h
      · rename_i g hg
        cases h
        have hk := (hC.keys _ (mem_of_find hg) s).hasValue ha
        refine (hk.zpow q.num fun _ => Complex.exp_ne_zero _).congr ?_
        simp only [Expr.radicalKey, Expr.val, ← Complex.exp_int_mul]
        congr 1
        have hq : (q : ℂ) = q.num / q.den := Rat.cast_def q
        have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        rw [hq]
        push_cast
        field_simp
      · exact hatom h
    · exact hatom h

/-- **Constants in the field.** A constant regular at `s` has the value of its fraction there. -/
theorem constF_hasValue (hC : C.Valid) {s : ℝ} : ∀ (e : Expr) {f : Frac C.Γ 0},
    C.constF e = some f → e.Regular s → HasValue (n := 0) (C.point s) (K.mk f) (e.val s) := by
  intro e
  induction e with
  | x => intro k h _; exact leaf_hasValue hC h s
  | I => intro k h _; exact leaf_hasValue hC h s
  | pi => intro k h _; exact leaf_hasValue hC h s
  | exp a _ => intro k h _; exact leaf_hasValue hC h s
  | log a _ => intro k h _; exact leaf_hasValue hC h s
  | rat q =>
    intro k h _
    simp only [constF, Option.some.injEq] at h
    subst h
    exact hasValue_ratCast (hC.alpha s) q
  | add a b iha ihb =>
    intro k h hr
    simp only [constF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact (iha hx hr.1).add (ihb hy hr.2)
  | mul a b iha ihb =>
    intro k h hr
    simp only [constF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact (iha hx hr.1).mul (ihb hy hr.2)
  | neg a ih =>
    intro k h hr
    simp only [constF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact (ih hx hr).neg
  | inv a ih =>
    intro k h hr
    simp only [constF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h
    cases h
    exact (ih hx hr.1).inv hr.2
  | pow a j ih =>
    intro k h hr
    simp only [constF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split_ifs at h
    cases h
    exact (ih hx hr.1).zpow j hr.2

/-- **Constants in the field**, as elements of `K Γ 0`. -/
theorem constK_hasValue (hC : C.Valid) {s : ℝ} (e : Expr) {k : K C.Γ 0}
    (h : C.constK e = some k) (hr : e.Regular s) :
    HasValue (n := 0) (C.point s) k (e.val s) := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  exact constF_hasValue hC e hf hr

/-- **One algebraic key** gives a valid field, when it is a root of the polynomial. -/
theorem valid_ofAlgebraic {k : Expr} {p : Hex.DensePoly (RischExpLog.Poly 0)}
    (h : Consts.irreducibleCheck p = true) (hk : k.hasX = false ∧ ∀ s, k.Regular s)
    (hp : ∀ s, (toPolynomial p).eval₂ (polyAtHom fun i : Fin 0 => i.elim0) (k.val s) = 0) :
    (ofAlgebraic k p h).Valid where
  length := rfl
  const b hb := by
    rw [List.mem_singleton.1 hb]
    exact hk
  alpha s := by
    rw [alphaAt_zero_iff]
    refine Eq.trans ?_ (hp s)
    congr 2
    funext i
    exact i.elim0
  keys_const q hq := by
    rw [List.mem_singleton.1 hq]
    exact hk
  keys q hq s := by
    rw [List.mem_singleton.1 hq]
    exact fracVal_X _

/-- `ℚ` is valid. -/
theorem valid_rat : rat.Valid where
  length := rfl
  const b hb := by
    rw [List.mem_singleton.1 hb]
    exact ⟨rfl, fun _ => trivial⟩
  alpha s := by
    rw [alphaAt_zero_iff]
    have h1 : toPolynomial (rat.Γ.p) = Polynomial.monomial 1 1 :=
      HexPolyTheory.toPolynomial_monomial 1 1
    rw [h1, Polynomial.eval₂_monomial]
    simp [point, names, rat, pointOf, Expr.val]
  keys_const k hk := absurd hk List.not_mem_nil
  keys k hk := absurd hk List.not_mem_nil

end ConstField

end SympyProofs.Calculus.RischExpLogDecide
