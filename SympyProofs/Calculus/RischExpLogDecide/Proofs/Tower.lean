module

public import SympyProofs.Calculus.RischExpLogDecide.Programs.Tower
public import SympyProofs.Calculus.RischExpLog.Proofs.Main
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SympyProofs.Calculus.RischExpLog.Programs.Fraction
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Values
public import SympyProofs.Calculus.RischExpLogDecide.Proofs.Point

/-! The towers that `build` makes, and the values in their fields.

* **Admissible** (`build_sound`, `build_complete`). Each step is added only after its check from
  the level below. So over every algebraically closed `k` that contains the constants, the core's
  integration of the integrand in the tower is sound and complete.
* **The point.** The variables of the field are the generators, newest first, `x`, and the
  constants of the field. At `s`, each has its value there (`pointOf`). No independence is
  needed: an identity in `K` holds at every point where its denominators are nonzero.
* **Steps** (`Built.Steps`). A tower that `build` makes is `x` with the generators pushed one at a
  time, each a new exponential or logarithm in `x` whose argument `evalIn` reads in the field
  below (`build_steps`). Each generator is regular where the integrand is.
* **Values** (`evalIn_hasValue`). Where an expression is regular, `evalIn` gives it its value.
* **Derivatives** (`Built.Steps.der_hasValue`). Where the generators are regular, the derivative
  of each generator in the tower has the value of its derivative, by induction over the steps;
  so the derivation of the tower is the derivative of values (`Built.Steps.hasDerivAt`), and an
  element with a value at a point has the value of its derivation as the derivative of its value
  there (`Built.Steps.hasDerivAt_valueAt`). -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog

section Build

variable {Γ : Consts} {C : ConstField}

/-- The check of `stepTower`: the check of `t` and of the step, with its monomial. -/
theorem stepTower_admissible {k : ℕ} (t : Tower Γ (k + 1)) (isExp : Bool)
    (a : K Γ (k + 1)) : (stepTower t isExp a).admissible =
      (t.admissible && stepAdmissible t.level (stepMonomial t.der isExp a)) := by
  cases isExp
  · simp only [stepTower, stepMonomial, Bool.false_eq_true, ↓reduceIte, Tower.admissible_log]
  · simp only [stepTower, stepMonomial, ↓reduceIte, Tower.admissible_exp]

/-- A step that passes its check keeps the tower admissible. -/
theorem Built.push_admissible (b : Built Γ) (a : K Γ (b.n + 1)) (g : Expr)
    {b' : Built Γ}
    (hb : b.tower.admissible = true) (h : b.push a g = some b') :
    b'.tower.admissible = true := by
  unfold Built.push at h
  dsimp only at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    subst h
    simp only [Tower.derArray_fn] at hs
    simp [stepTower_admissible, hb, hs]
  · simp at h

/-- A step that `extend` adds keeps the tower admissible. -/
theorem Built.extend_admissible (C : ConstField) (x₀ : ℚ)
    (b : Built C.Γ) (g : Expr)
    {b' : Built C.Γ} (hb : b.tower.admissible = true) (h : b.extend C x₀ g = .ok b') :
    b'.tower.admissible = true := by
  unfold Built.extend at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hp
        simp only [Except.ok.injEq] at h
        subst h
        exact b.push_admissible _ g hb hp
      · split at h <;> simp at h

/-- Steps that `extend` adds, one generator at a time, keep the tower admissible. -/
theorem Built.foldlM_extend_admissible (C : ConstField) (x₀ : ℚ) :
    ∀ (gs : List Expr) (b : Built C.Γ) {b' : Built C.Γ}, b.tower.admissible = true →
      gs.foldlM (fun b g => b.extend C x₀ g) b = .ok b' → b'.tower.admissible = true
  | [], b, b', hb, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hb
  | g :: gs, b, b', hb, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hx : b.extend C x₀ g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      exact Built.foldlM_extend_admissible C x₀ gs b₁ (b.extend_admissible C x₀ g hb hx) h

/-- The tower of `x` passes its check. -/
theorem tower_x_admissible : (Tower.x : Tower Γ 1).admissible = true :=
  (Tower.admissible_iff (AlgebraicClosure (K Γ 0)) Tower.x).mpr
    (Tower.admissible_x (AlgebraicClosure (K Γ 0)))

/-- **Every tower built is admissible:** it passes the core's check. -/
theorem build_admissible_check {x₀ : ℚ} {e : Expr}
    {b : Built C.Γ} {f : K C.Γ (b.n + 1)} (h : build C x₀ e = .ok ⟨b, f⟩) :
    b.tower.admissible = true := by
  unfold build at h
  split at h
  · simp at h
  · rename_i b₀ hb₀
    split at h
    · simp at h
    · simp only [Except.ok.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Built.foldlM_extend_admissible C x₀ _ _ tower_x_admissible hb₀

end Build

section Integrate

variable {C : ConstField} (k : Type) [Field k] [Algebra (K C.Γ 0) k]
  [IsAlgClosed k]

/-- **Every tower built is admissible** over every algebraically closed `k` that contains the
constants: its constants are exactly `k`. -/
theorem build_admissible {x₀ : ℚ} {e : Expr} {b : Built C.Γ}
    {f : K C.Γ (b.n + 1)} (h : build C x₀ e = .ok ⟨b, f⟩) : Admissible k b.tower :=
  (Tower.admissible_iff k b.tower).mp (build_admissible_check h)

/-- **Soundness in the tower.** After `elementary`, the answer integrates the integrand in the
tower that `build` makes, over every algebraically closed `k` that contains the constants. -/
theorem build_sound {x₀ : ℚ} {e : Expr} {b : Built C.Γ} {f : K C.Γ (b.n + 1)}
    (h : build C x₀ e = .ok ⟨b, f⟩) {a : Elementary C.Γ (b.n + 1)}
    (hi : b.tower.integrate f = .elementary a) :
    (a.toModel k).Integrates (b.tower.derivation k) (K.val k f) :=
  Tower.integrate_sound k b.tower (build_admissible k h) hi

/-- **Completeness in the tower.** After `nonelementary`, the integrand has no antiderivative
in an elementary extension of the tower that `build` makes, over every algebraically closed `k`
that contains the constants. -/
theorem build_complete {x₀ : ℚ} {e : Expr} {b : Built C.Γ} {f : K C.Γ (b.n + 1)}
    (h : build C x₀ e = .ok ⟨b, f⟩) (hi : b.tower.integrate f = .nonelementary) :
    ¬ HasElementaryIntegral (b.tower.derivation k) (K.val k f) :=
  Tower.integrate_complete k b.tower (build_admissible k h) hi

end Integrate

open SympyProofs.Calculus.RischExpLog Filter Topology

namespace Expr

/-- A generator of `e` is an exponential or a logarithm in `x`, regular where `e` is. -/
theorem mem_generators {e g : Expr} (h : g ∈ e.generators) :
    g.IsGen ∧ g.hasX = true ∧ ∀ t, e.Regular t → g.Regular t := by
  obtain ⟨h, hg⟩ := List.mem_filter.1 (List.mem_eraseDups.1 h)
  rw [Bool.and_eq_true] at hg
  exact ⟨isGen_iff.1 hg.1, hg.2, fun _ => regular_of_mem_subs h⟩

end Expr

section Vars

variable {cs gens : List Expr}

theorem getD_vars_gen {j : ℕ} (h : j < gens.length) (d : Expr) :
    (gens ++ [Expr.x] ++ cs).getD j d = gens[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

theorem getD_vars_x (d : Expr) : (gens ++ [Expr.x] ++ cs).getD gens.length d = .x := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_vars_const (i : ℕ) (d : Expr) :
    (gens ++ [Expr.x] ++ cs).getD (i + (gens.length + 1)) d = cs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
    List.getD_eq_getElem?_getD]
  simp [show i + (gens.length + 1) - gens.length = i + 1 by omega]

theorem getD_vars_succ (g : Expr) (i : ℕ) (d : Expr) :
    (g :: gens ++ [Expr.x] ++ cs).getD (i + 1) d = (gens ++ [Expr.x] ++ cs).getD i d := by
  simp [List.getD_eq_getElem?_getD]

end Vars

section Point

variable {C : ConstField} {gens : List Expr}

/-- The last variables of a tower are the constants. -/
theorem pointOf_constVar {n : ℕ} (hlen : gens.length = n) (s : ℝ) (i : Fin (C.Γ.vars 0)) :
    (pointOf (gens ++ [Expr.x] ++ C.names) s : Fin (C.Γ.vars (n + 1)) → ℂ)
      (constVar (n + 1) i) = C.point s i := by
  subst hlen
  simp only [pointOf, constVar, getD_vars_const, ConstField.point]

/-- The variables of a tower send `α` to a root. -/
theorem pointOf_alpha (hC : C.Valid) {n : ℕ} (hlen : gens.length = n) (s : ℝ) :
    AlphaAt C.Γ (pointOf (gens ++ [Expr.x] ++ C.names) s : Fin (C.Γ.vars (n + 1)) → ℂ) :=
  (hC.alpha s).ofBase (pointOf_constVar hlen s)

/-- **Values of the leaves** of `evalIn`. -/
theorem evalLeaf_hasValue (hC : C.Valid) {n : ℕ} (hlen : gens.length = n) {s : ℝ} {e : Expr}
    {f : K C.Γ (n + 1)} (h : evalLeaf C gens e = some f) :
    HasValue (pointOf (gens ++ [Expr.x] ++ C.names) s) f (e.val s) := by
  unfold evalLeaf at h
  split at h
  · rename_i j hj
    cases h
    obtain ⟨hjl, hje, -⟩ := List.idxOf?_eq_some_iff.1 hj
    refine (hasValue_gen (pointOf_alpha hC hlen s) _).congr ?_
    simp only [List.length_append, List.length_singleton] at hjl
    simp only [pointOf, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold Consts.vars; omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hjl), List.getElem?_eq_getElem (by simpa using hjl),
      hje, Option.getD_some]
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (ConstField.leaf_hasValue hC hc s).ofBase (pointOf_constVar hlen s)

end Point

/-- **Values of `evalIn`.** Where an expression is regular, its value in the field of a tower has
its value, at the point of the values of the variables. -/
theorem evalIn_hasValue {C : ConstField} (hC : C.Valid) {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n) {s : ℝ} (e : Expr) {f : K C.Γ (n + 1)}
    (h : evalIn C gens e = some f) (hr : e.Regular s) :
    HasValue (pointOf (gens ++ [Expr.x] ++ C.names) s) f (e.val s) :=
  Expr.evalBy_rec (W := fun e f => e.Regular s →
      HasValue (pointOf (gens ++ [Expr.x] ++ C.names) s) f (e.val s))
    h (fun q _ => hasValue_ratCast (pointOf_alpha hC hlen s) q)
    (fun ha hb hr => (ha hr.1).add (hb hr.2)) (fun ha hb hr => (ha hr.1).mul (hb hr.2))
    (fun ha hr => (ha hr).neg) (fun ha _ hr => (ha hr.1).inv hr.2)
    (fun ha _ hr => (ha hr.1).zpow _ hr.2) (fun _ h _ _ => evalLeaf_hasValue hC hlen h) hr

namespace Built

variable {C : ConstField}

/-- A tower that `build` makes: `x`, with the generators pushed one at a time, each a new
exponential or logarithm in `x` whose argument `evalIn` reads in the field below. -/
inductive Steps (C : ConstField) : Built C.Γ → Prop
  /-- The tower of `x`. -/
  | x : Steps C ⟨0, .x, []⟩
  /-- A generator pushed. -/
  | push {b : Built C.Γ} {g : Expr} {a : K C.Γ (b.n + 1)} (hb : Steps C b)
      (hg : g.IsGen) (hx : g.hasX = true) (hn : g ∉ b.gens)
      (ha : evalIn C (n := b.n) b.gens g.arg = some a) :
      Steps C ⟨b.n + 1, stepTower b.tower g.isExp a, g :: b.gens⟩

theorem Steps.length {b : Built C.Γ} (hb : Steps C b) : b.gens.length = b.n := by
  induction hb with
  | x => rfl
  | push _ _ _ _ _ ih => simp [ih]

/-- A generator that `extend` adds is pushed. -/
theorem Steps.extend {x₀ : ℚ} {b b' : Built C.Γ} {g : Expr} (hb : Steps C b)
    (hg : g.IsGen) (hx : g.hasX = true) (hn : g ∉ b.gens) (h : b.extend C x₀ g = .ok b') :
    Steps C b' ∧ b'.gens = g :: b.gens := by
  unfold Built.extend at h
  split at h
  · simp at h
  · rename_i a ha
    split at h
    · simp at h
    · split at h
      · rename_i hp
        simp only [Except.ok.injEq] at h
        subst h
        unfold Built.push at hp
        dsimp only at hp
        split at hp
        · simp only [Option.some.injEq] at hp
          subst hp
          exact ⟨hb.push hg hx hn ha, rfl⟩
        · simp at hp
      · split at h <;> simp at h

theorem Steps.not_mem_cons {b b₁ : Built C.Γ} {g : Expr} {gs : List Expr}
    (hg₁ : b₁.gens = g :: b.gens) (hnd : (g :: gs).Nodup) (hng : ∀ g' ∈ g :: gs, g' ∉ b.gens) :
    ∀ g' ∈ gs, g' ∉ b₁.gens := fun g' h' hm => by
  rw [hg₁] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact (List.nodup_cons.1 hnd).1 h'
  · exact hng g' (List.mem_cons_of_mem g h') hm

/-- Generators that `extend` adds one at a time are pushed. -/
theorem Steps.foldlM {x₀ : ℚ} : ∀ (gs : List Expr) {b b' : Built C.Γ}, Steps C b →
    (∀ g ∈ gs, g.IsGen ∧ g.hasX = true) → gs.Nodup → (∀ g ∈ gs, g ∉ b.gens) →
    gs.foldlM (fun b g => b.extend C x₀ g) b = .ok b' →
    Steps C b' ∧ ∀ g ∈ b'.gens, g ∈ b.gens ∨ g ∈ gs
  | [], b, b', hb, _, _, _, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hb, fun g hg => Or.inl hg⟩
  | g :: gs, b, b', hb, hgs, hnd, hng, h => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend C x₀ g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      obtain ⟨hb₁, hg₁⟩ := hb.extend (hgs g List.mem_cons_self).1 (hgs g List.mem_cons_self).2
        (hng g List.mem_cons_self) hx
      obtain ⟨hb', hg'⟩ := Steps.foldlM gs hb₁ (fun g' h' => hgs g' (List.mem_cons_of_mem g h'))
        (List.nodup_cons.1 hnd).2 (Steps.not_mem_cons hg₁ hnd hng) h
      refine ⟨hb', fun g' h' => ?_⟩
      rcases hg' g' h' with h' | h'
      · rw [hg₁] at h'
        rcases List.mem_cons.1 h' with rfl | h'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem g h')

end Built

/-- **The tower that `build` makes**: its steps, the integrand's value read by `evalIn`, and
generators that are exponentials or logarithms, regular where the integrand is. -/
theorem build_steps {C : ConstField} {x₀ : ℚ} {e : Expr} {b : Built C.Γ}
    {f : K C.Γ (b.n + 1)} (h : build C x₀ e = .ok ⟨b, f⟩) :
    Built.Steps C b ∧ evalIn C (n := b.n) b.gens e = some f ∧
      ∀ g ∈ b.gens, g.IsGen ∧ ∀ t, e.Regular t → g.Regular t := by
  unfold build at h
  split at h
  · simp at h
  · rename_i b₀ hb₀
    have hgen : ∀ g ∈ e.generators, g.IsGen ∧ ∀ t, e.Regular t → g.Regular t := fun g hg =>
      ⟨(Expr.mem_generators hg).1, (Expr.mem_generators hg).2.2⟩
    obtain ⟨hs, hmem⟩ := Built.Steps.foldlM _ .x
      (fun g hg => ⟨(hgen g hg).1, (Expr.mem_generators hg).2.1⟩)
      (nodup_eraseDups _) (fun _ _ => List.not_mem_nil) hb₀
    split at h
    · simp at h
    · rename_i f₀ hf₀
      simp only [Except.ok.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      refine ⟨hs, hf₀, fun g hg => ?_⟩
      rcases hmem g hg with h | h
      · simp at h
      · exact hgen g h

section Derivatives

variable {C : ConstField}

/-- Each variable is regular where the generators are. -/
theorem vars_regular (hC : C.Valid) {gens : List Expr} {t : ℝ}
    (hreg : ∀ g ∈ gens, g.Regular t) (i : ℕ) :
    ((gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).Regular t := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (gens ++ [Expr.x] ++ C.names)[i]? with
  | none => trivial
  | some e =>
    have he := List.mem_of_getElem? h
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl | he
    · exact hreg e he
    · trivial
    · exact (hC.const e he).2 t

/-- The derivatives of the variables of a field of generators: if those `D i` of the generators
and `x` have the values of their derivatives, so do all, as the others are constants. -/
theorem der_gen_hasValue (hC : C.Valid) {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n)
    {D : Fin (n + 1) → K C.Γ (n + 1)} {t : ℝ}
    (hD : ∀ i : Fin (n + 1), HasValue (pointOf (gens ++ [Expr.x] ++ C.names) t) (D i)
      (((gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t)) (i : Fin (C.Γ.vars (n + 1))) :
    HasValue (pointOf (gens ++ [Expr.x] ++ C.names) t) (K.der D (K.gen i))
      (((gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t) := by
  by_cases hi : i.val < n + 1
  · have h := hD ⟨i, hi⟩
    rwa [← K.der_gen D ⟨i, hi⟩] at h
  · rw [K.der_gen_of_le D i (by omega)]
    have hget := getD_vars_const (cs := C.names) (gens := gens) (i.val - (n + 1)) (.rat 0)
    rw [show i.val - (n + 1) + (gens.length + 1) = i.val by omega] at hget
    rw [hget, Expr.dval_eq_zero]
    · exact hasValue_zero (pointOf_alpha hC hlen t)
    · exact getD_prop (P := fun e => e.hasX = false) rfl (fun e he => (hC.const e he).1) _

/-- **Derivatives in a field of generators.** Where the generators are regular, if the
derivatives `D i` of the generators and `x` have the values of their derivatives, then `K.der D`
is the derivative of values. -/
theorem hasDerivAt_of_der (hC : C.Valid) {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n)
    {D : Fin (n + 1) → K C.Γ (n + 1)} {t : ℝ} (hreg : ∀ g ∈ gens, g.Regular t)
    (hD : ∀ i : Fin (n + 1), HasValue (pointOf (gens ++ [Expr.x] ++ C.names) t) (D i)
      (((gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t))
    {y : K C.Γ (n + 1)} {φ : ℝ → ℂ}
    (hy : ∀ᶠ s in 𝓝 t, HasValue (pointOf (gens ++ [Expr.x] ++ C.names) s) y (φ s)) :
    ∃ z, HasValue (pointOf (gens ++ [Expr.x] ++ C.names) t) (K.der D y) z ∧ HasDerivAt φ z t :=
  HasValue.hasDerivAt (γ' := fun i => ((gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t)
    (fun i => Expr.hasDerivAt_val _ (vars_regular hC hreg i)) (der_gen_hasValue hC hlen hD) hy

namespace Built

/-- **Derivatives of the generators.** Where the generators of a tower that `build` makes are
regular, the derivative of each generator, and of `x`, has the value of its derivative. -/
theorem Steps.der_hasValue (hC : C.Valid) {b : Built C.Γ}
    (hb : Steps C b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) (i : Fin (b.n + 1)) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ C.names) t) (b.tower.der i)
      (((b.gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t) := by
  induction hb with
  | x =>
    obtain ⟨_ | k, hk⟩ := i
    · exact (Tower.der_spec (Γ := C.Γ)).x_der ▸ hasValue_one (pointOf_alpha hC rfl t)
    · exact absurd hk (by simp)
  | @push b g a hb hg _ _ ha ih =>
    have hlen := hb.length
    have hregb : ∀ g' ∈ b.gens, g'.Regular t := fun g' h => hreg g' (List.mem_cons_of_mem g h)
    have hgt : g.Regular t := hreg g List.mem_cons_self
    have hsucc : ∀ j : Fin (C.Γ.vars (b.n + 1)),
        pointOf (g :: b.gens ++ [Expr.x] ++ C.names) t j.succ =
          pointOf (b.gens ++ [Expr.x] ++ C.names) t j :=
      fun j => by simp only [pointOf, Fin.val_succ, getD_vars_succ]
    induction i using Fin.cases with
    | zero =>
      have hu : ∀ᶠ s in 𝓝 t,
          HasValue (pointOf (b.gens ++ [Expr.x] ++ C.names) s) a (g.arg.val s) :=
        (Expr.regular_eventually _ (hg.regular_arg hgt)).mono fun s hs =>
          evalIn_hasValue hC hlen _ ha hs
      obtain ⟨z, hz, hd⟩ := hasDerivAt_of_der hC hlen hregb (ih hregb) hu
      have hz' := hd.unique (Expr.hasDerivAt_val _ (hg.regular_arg hgt))
      subst hz'
      rcases hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · change HasValue _ ((b.tower.exp a).der 0) _
        rw [Tower.der_spec.exp_der]
        refine ((hz.lift_of hsucc).mul (hasValue_gen (pointOf_alpha hC (by simp [hlen]) t)
          0)).congr ?_
        simp only [pointOf, Fin.val_zero, List.cons_append, List.getD_cons_zero, Expr.dval,
          Expr.arg, Expr.val]
        ring
      · change HasValue _ ((b.tower.log a).der 0) _
        rw [Tower.der_spec.log_der]
        refine ((hz.div (evalIn_hasValue hC hlen _ ha hgt.1)
          (LogRegularAt.ne_zero hgt.2)).lift_of
          hsucc).congr ?_
        simp only [List.cons_append, Fin.val_zero, List.getD_cons_zero, Expr.dval, Expr.arg]
    | succ j =>
      have hj : (stepTower b.tower g.isExp a).der j.succ = K.lift (b.tower.der j) := by
        unfold stepTower
        split
        · exact Tower.der_spec.exp_below _ _ j
        · exact Tower.der_spec.log_below _ _ j
      rw [hj]
      refine ((ih hregb j).lift_of hsucc).congr ?_
      simp only [Fin.val_succ, getD_vars_succ]

/-- **The derivation of a tower is the derivative of values**, as functions of the point: where
the generators of a tower that `build` makes are regular, an element with a value has values
nearby, and its derivation has the value of the derivative of its value. -/
theorem Steps.hasDerivAt_valueAt (hC : C.Valid) {b : Built C.Γ}
    (hb : Steps C b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) {y : K C.Γ (b.n + 1)} {z : ℂ}
    (hy : HasValue (pointOf (b.gens ++ [Expr.x] ++ C.names) t) y z) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ C.names) t) (K.der b.tower.der y)
        (valueAt (pointOf (b.gens ++ [Expr.x] ++ C.names) t) (K.der b.tower.der y)) ∧
      HasDerivAt (fun s => valueAt (pointOf (b.gens ++ [Expr.x] ++ C.names) s) y)
        (valueAt (pointOf (b.gens ++ [Expr.x] ++ C.names) t) (K.der b.tower.der y)) t :=
  hy.hasDerivAt_valueAt (γ := fun s => pointOf (b.gens ++ [Expr.x] ++ C.names) s)
    (γ' := fun i => ((b.gens ++ [Expr.x] ++ C.names).getD i (.rat 0)).dval t)
    (Eventually.of_forall fun s => pointOf_alpha hC hb.length s)
    (fun i => Expr.hasDerivAt_val _ (vars_regular hC hreg i))
    (der_gen_hasValue hC hb.length (hb.der_hasValue hC hreg))

end Built

end Derivatives

end SympyProofs.Calculus.RischExpLogDecide
