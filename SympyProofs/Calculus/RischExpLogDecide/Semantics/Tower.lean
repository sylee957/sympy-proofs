module

public import SympyProofs.Calculus.RischExpLogDecide.Semantics.Values
public import SympyProofs.Calculus.RischExpLogDecide.Point.Proof

/-! Values in the field of a tower that `build` makes.

* **The point.** The variables of the field are the generators, newest first, `x` and the atoms.
  At `s`, each has its value there (`pointOf`). No independence is needed: an identity in `K`
  holds at every point where its denominators are nonzero.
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

open SympyProofs.Calculus.RischExpLog Filter Topology

namespace Expr

/-- An exponential or a logarithm. -/
def IsGen (g : Expr) : Prop := (∃ u, g = .exp u) ∨ ∃ a, g = .log a

theorem IsGen.regular_arg {g : Expr} (hg : g.IsGen) {t : ℝ} (h : g.Regular t) :
    g.arg.Regular t := by
  rcases hg with ⟨u, rfl⟩ | ⟨a, rfl⟩
  · exact h
  · exact h.1

/-- A generator of `e` is an exponential or a logarithm, regular where `e` is. -/
theorem mem_generators : ∀ (e : Expr) {acc : List Expr} {g : Expr}, g ∈ e.generators acc →
    g ∈ acc ∨ (g.IsGen ∧ ∀ t, e.Regular t → g.Regular t)
  | .x, _, _, h => Or.inl h
  | .rat _, _, _, h => Or.inl h
  | .I, _, _, h => Or.inl h
  | .pi, _, _, h => Or.inl h
  | .add b c, acc, g, h => by
    rcases mem_generators c h with h | h
    · rcases mem_generators b h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.2⟩
  | .mul b c, acc, g, h => by
    rcases mem_generators c h with h | h
    · rcases mem_generators b h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.2⟩
  | .neg b, acc, g, h => mem_generators b h
  | .inv b, acc, g, h => by
    rcases mem_generators b h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
  | .pow b _, acc, g, h => by
    rcases mem_generators b h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, fun t ht => h.2 t ht.1⟩
  | .exp b, acc, g, h => by
    simp only [generators] at h
    have hb : g ∈ b.generators acc → g ∈ acc ∨ (g.IsGen ∧ ∀ t, (exp b).Regular t →
        g.Regular t) := fun h => (mem_generators b h).imp_right fun h => ⟨h.1, h.2⟩
    split_ifs at h
    · rcases List.mem_append.1 h with h | h
      · exact hb h
      · rw [List.mem_singleton.1 h]
        exact Or.inr ⟨Or.inl ⟨b, rfl⟩, fun _ ht => ht⟩
    · exact hb h
  | .log b, acc, g, h => by
    simp only [generators] at h
    have hb : g ∈ b.generators acc → g ∈ acc ∨ (g.IsGen ∧ ∀ t, (log b).Regular t →
        g.Regular t) := fun h =>
      (mem_generators b h).imp_right fun h => ⟨h.1, fun t ht => h.2 t ht.1⟩
    split_ifs at h
    · rcases List.mem_append.1 h with h | h
      · exact hb h
      · rw [List.mem_singleton.1 h]
        exact Or.inr ⟨Or.inr ⟨b, rfl⟩, fun _ ht => ht⟩
    · exact hb h

/-- A generator of `e` has `x`. -/
theorem hasX_of_mem_generators : ∀ (e : Expr) {acc : List Expr} {g : Expr},
    g ∈ e.generators acc → g ∈ acc ∨ g.hasX = true
  | .x, _, _, h | .rat _, _, _, h | .I, _, _, h | .pi, _, _, h => Or.inl h
  | .add b c, _, _, h | .mul b c, _, _, h => by
    rcases hasX_of_mem_generators c h with h | h
    · exact hasX_of_mem_generators b h
    · exact Or.inr h
  | .neg b, _, _, h | .inv b, _, _, h | .pow b _, _, _, h => hasX_of_mem_generators b h
  | .exp b, acc, g, h | .log b, acc, g, h => by
    simp only [generators] at h
    split_ifs at h with hc
    · rcases List.mem_append.1 h with h | h
      · exact hasX_of_mem_generators b h
      · rw [List.mem_singleton.1 h]
        simp only [Bool.and_eq_true] at hc
        exact Or.inr (by simpa [hasX] using hc.1)
    · exact hasX_of_mem_generators b h

/-- The generators of `e` are distinct. -/
theorem nodup_generators : ∀ (e : Expr) {acc : List Expr}, acc.Nodup → (e.generators acc).Nodup
  | .x, _, h | .rat _, _, h | .I, _, h | .pi, _, h => h
  | .add b c, _, h | .mul b c, _, h => nodup_generators c (nodup_generators b h)
  | .neg b, _, h | .inv b, _, h | .pow b _, _, h => nodup_generators b h
  | .exp b, acc, h | .log b, acc, h => by
    simp only [generators]
    split_ifs with hc
    · refine List.Nodup.append (nodup_generators b h) (List.nodup_singleton _) ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [List.disjoint_singleton]
      simpa using hc.2
    · exact nodup_generators b h

end Expr

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- The values at `s` of the variables `vs` of a field: variable `i` is `vs[i]`. -/
noncomputable def pointOf (vs : List Expr) {N : ℕ} (s : ℝ) : Fin N → ℂ :=
  fun i => (vs.getD i (.rat 0)).val s

section Vars

variable {A gens : List Expr}

theorem getD_vars_gen {j : ℕ} (h : j < gens.length) (d : Expr) :
    (gens ++ [Expr.x] ++ A).getD j d = gens[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

theorem getD_vars_x (d : Expr) : (gens ++ [Expr.x] ++ A).getD gens.length d = .x := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_vars_atom (i : Fin A.length) (d : Expr) :
    (gens ++ [Expr.x] ++ A).getD (i + (gens.length + 1)) d = A[i] := by
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega)]
  simp [show i + (gens.length + 1) - gens.length = i + 1 by omega]

theorem getD_vars_succ (g : Expr) (i : ℕ) (d : Expr) :
    (g :: gens ++ [Expr.x] ++ A).getD (i + 1) d = (gens ++ [Expr.x] ++ A).getD i d := by
  simp [List.getD_eq_getElem?_getD]

omit [Alpha pα] in
/-- The variables of a field send `α` to a root when the atoms do. -/
theorem pointOf_alpha [AlphaFits pα A.length] {n : ℕ} (hlen : gens.length = n) {s : ℝ}
    (h : AlphaAt pα (atomVal A s)) : AlphaAt pα
      (pointOf (gens ++ [Expr.x] ++ A) s : Fin (A.length + (n + 1)) → ℂ) := by
  subst hlen
  exact h.ofBase fun i => by simp only [pointOf, Fin.val_addNat, getD_vars_atom, atomVal]

end Vars

/-- **Values of `evalIn`.** Where an expression is regular, its value in the field of a tower has
its value, at the point of the values of the variables. -/
theorem evalIn_hasValue (A : List Expr) [AlphaFits pα A.length] {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n) {s : ℝ} (hα : AlphaAt pα (atomVal A s)) : ∀ (e : Expr)
    {f : K (A.length + (n + 1))}, evalIn A gens e = .ok f →
      e.Regular s → HasValue (pointOf (gens ++ [Expr.x] ++ A) s) f (e.val s) := by
  have hv := pointOf_alpha hlen hα
  subst hlen
  have hother : ∀ (e : Expr) {f : K (A.length + (gens.length + 1))},
      (match gens.idxOf? e with
        | some j => (pure (K.gen (Fin.ofNat (A.length + gens.length + 1) j)) :
            Except String (K (A.length + (gens.length + 1))))
        | none =>
          match A.finIdxOf? e with
          | some i => pure (K.ofBase (A.length + (gens.length + 1)) (K.gen i))
          | none => throw s!"a constant that is not an atom, {e.toStr}") = .ok f →
      HasValue (pointOf (gens ++ [Expr.x] ++ A) s) f (e.val s) := by
    intro e f h
    split at h
    · rename_i j hj
      cases h
      have hj' := List.idxOf?_eq_some_iff.1 hj
      obtain ⟨hjl, hje, -⟩ := hj'
      refine (hasValue_gen hv _).congr ?_
      simp only [pointOf, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), getD_vars_gen hjl, hje]
    · split at h
      · rename_i i hi
        cases h
        have hie := (List.finIdxOf?_eq_some_iff.1 hi).1
        refine (hasValue_gen hα i).ofBase (fun i' => ?_) |>.congr ?_
        · simp only [pointOf, Fin.val_addNat, atomVal]
          rw [getD_vars_atom]
        · rw [atomVal, hie]
      · cases h
  intro e
  induction e with
  | x =>
    intro f h _
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine (hasValue_gen hv _).congr ?_
    simp only [pointOf, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), getD_vars_x]
  | rat q =>
    intro f h _
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hasValue_ratCast hv q
  | I => intro f h _; exact hother _ h
  | pi => intro f h _; exact hother _ h
  | exp a _ => intro f h _; exact hother _ h
  | log a _ => intro f h _; exact hother _ h
  | add a b iha ihb =>
    intro f h hr
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        exact (iha hx hr.1).add (ihb hy hr.2)
  | mul a b iha ihb =>
    intro f h hr
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i y hy
        cases h
        exact (iha hx hr.1).mul (ihb hy hr.2)
  | neg a ih =>
    intro f h hr
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      cases h
      exact (ih hx hr).neg
  | inv a ih =>
    intro f h hr
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h
      cases h
      exact (ih hx hr.1).inv hr.2
  | pow a k ih =>
    intro f h hr
    simp only [evalIn, Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i x hx
      split_ifs at h
      cases h
      exact (ih hx hr.1).zpow k hr.2

namespace Built

variable {A : List Expr}

/-- A tower that `build` makes: `x`, with the generators pushed one at a time, each a new
exponential or logarithm in `x` whose argument `evalIn` reads in the field below. -/
inductive Steps (A : List Expr) : Built A.length → Prop
  /-- The tower of `x`. -/
  | x : Steps A ⟨0, .x, []⟩
  /-- A generator pushed. -/
  | push {b : Built A.length} {g : Expr} {a : K (A.length + (b.n + 1))} (hb : Steps A b)
      (hg : g.IsGen) (hx : g.hasX = true) (hn : g ∉ b.gens)
      (ha : evalIn A (n := b.n) b.gens g.arg = .ok a) :
      Steps A ⟨b.n + 1, stepTower b.tower g.isExp a, g :: b.gens⟩

theorem Steps.length {b : Built A.length} (hb : Steps A b) : b.gens.length = b.n := by
  induction hb with
  | x => rfl
  | push _ _ _ _ _ ih => simp [ih]

/-- A generator that `extend` adds is pushed. -/
theorem Steps.extend {x₀ : ℚ} {b b' : Built A.length} {g : Expr} (hb : Steps A b)
    (hg : g.IsGen) (hx : g.hasX = true) (hn : g ∉ b.gens) (h : b.extend A x₀ g = .ok b') :
    Steps A b' ∧ b'.gens = g :: b.gens := by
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

theorem Steps.not_mem_cons {b b₁ : Built A.length} {g : Expr} {gs : List Expr}
    (hg₁ : b₁.gens = g :: b.gens) (hnd : (g :: gs).Nodup) (hng : ∀ g' ∈ g :: gs, g' ∉ b.gens) :
    ∀ g' ∈ gs, g' ∉ b₁.gens := fun g' h' hm => by
  rw [hg₁] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact (List.nodup_cons.1 hnd).1 h'
  · exact hng g' (List.mem_cons_of_mem g h') hm

/-- Generators that `extend` adds one at a time are pushed. -/
theorem Steps.foldlM {x₀ : ℚ} : ∀ (gs : List Expr) {b b' : Built A.length}, Steps A b →
    (∀ g ∈ gs, g.IsGen ∧ g.hasX = true) → gs.Nodup → (∀ g ∈ gs, g ∉ b.gens) →
    gs.foldlM (fun b g => b.extend A x₀ g) b = .ok b' →
    Steps A b' ∧ ∀ g ∈ b'.gens, g ∈ b.gens ∨ g ∈ gs
  | [], b, b', hb, _, _, _, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hb, fun g hg => Or.inl hg⟩
  | g :: gs, b, b', hb, hgs, hnd, hng, h => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend A x₀ g with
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
theorem build_steps {A : List Expr} {x₀ : ℚ} {e : Expr} {b : Built A.length}
    {f : K (A.length + (b.n + 1))} (h : build A x₀ e = .ok ⟨b, f⟩) :
    Built.Steps A b ∧ evalIn A (n := b.n) b.gens e = .ok f ∧
      ∀ g ∈ b.gens, g.IsGen ∧ ∀ t, e.Regular t → g.Regular t := by
  unfold build at h
  split at h
  · simp at h
  · rename_i b₀ hb₀
    have hgen : ∀ g ∈ e.generators [], g.IsGen ∧ ∀ t, e.Regular t → g.Regular t := fun g hg =>
      (Expr.mem_generators e hg).resolve_left (by simp)
    obtain ⟨hs, hmem⟩ := Built.Steps.foldlM _ .x
      (fun g hg => ⟨(hgen g hg).1, (Expr.hasX_of_mem_generators e hg).resolve_left (by simp)⟩)
      (Expr.nodup_generators e List.nodup_nil) (fun _ _ => List.not_mem_nil) hb₀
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

variable {A : List Expr}

omit [Alpha pα] in
/-- Each variable is regular where the generators are, when the atoms are constants regular
everywhere. -/
theorem vars_regular (hA : AtomsOK pα A) {gens : List Expr} {t : ℝ}
    (hreg : ∀ g ∈ gens, g.Regular t) (i : ℕ) :
    ((gens ++ [Expr.x] ++ A).getD i (.rat 0)).Regular t := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (gens ++ [Expr.x] ++ A)[i]? with
  | none => trivial
  | some e =>
    have he := List.mem_of_getElem? h
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl | he
    · exact hreg e he
    · trivial
    · exact (hA.const e he).2 t

/-- The derivatives of the variables of a field of generators: if those `D i` of the generators
and `x` have the values of their derivatives, so do all, as the atoms are constants. -/
theorem der_gen_hasValue [AlphaFits pα A.length] (hA : AtomsOK pα A) {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n)
    {D : Fin (n + 1) → K (A.length + (n + 1))} {t : ℝ}
    (hD : ∀ i : Fin (n + 1), HasValue (pointOf (gens ++ [Expr.x] ++ A) t) (D i)
      (((gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t)) (i : Fin (A.length + (n + 1))) :
    HasValue (pointOf (gens ++ [Expr.x] ++ A) t) (K.der D (K.gen i))
      (((gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t) := by
  rw [K.der_gen]
  by_cases hi : i.val < n + 1
  · rw [K.varDer_of_lt D i hi (isAlphaVar_of_lt i hi)]
    exact hD ⟨i, hi⟩
  · rw [K.varDer_of_le D i (by omega)]
    have hi' : i.val - (n + 1) < A.length := by omega
    have hget := getD_vars_atom (A := A) (gens := gens) ⟨i.val - (n + 1), hi'⟩ (.rat 0)
    rw [show (i.val - (n + 1)) + (gens.length + 1) = i.val by omega] at hget
    rw [hget, Fin.getElem_fin, Expr.dval_eq_zero _ (hA.const _ (List.getElem_mem _)).1]
    exact hasValue_zero (pointOf_alpha hlen (hA.alpha t))

/-- **Derivatives in a field of generators.** Where the generators are regular, if the
derivatives `D i` of the generators and `x` have the values of their derivatives, then `K.der D`
is the derivative of values. -/
theorem hasDerivAt_of_der [AlphaFits pα A.length] (hA : AtomsOK pα A) {n : ℕ} {gens : List Expr}
    (hlen : gens.length = n)
    {D : Fin (n + 1) → K (A.length + (n + 1))} {t : ℝ} (hreg : ∀ g ∈ gens, g.Regular t)
    (hD : ∀ i : Fin (n + 1), HasValue (pointOf (gens ++ [Expr.x] ++ A) t) (D i)
      (((gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t))
    {y : K (A.length + (n + 1))} {φ : ℝ → ℂ}
    (hy : ∀ᶠ s in 𝓝 t, HasValue (pointOf (gens ++ [Expr.x] ++ A) s) y (φ s)) :
    ∃ z, HasValue (pointOf (gens ++ [Expr.x] ++ A) t) (K.der D y) z ∧ HasDerivAt φ z t :=
  HasValue.hasDerivAt (γ' := fun i => ((gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t)
    (fun i => Expr.hasDerivAt_val _ (vars_regular hA hreg i)) (der_gen_hasValue hA hlen hD) hy

namespace Built

/-- **Derivatives of the generators.** Where the generators of a tower that `build` makes are
regular, the derivative of each generator, and of `x`, has the value of its derivative. -/
theorem Steps.der_hasValue [AlphaFits pα A.length] (hA : AtomsOK pα A) {b : Built A.length}
    (hb : Steps A b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) (i : Fin (b.n + 1)) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) t) (b.tower.der i)
      (((b.gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t) := by
  induction hb with
  | x =>
    obtain ⟨_ | k, hk⟩ := i
    · exact (Tower.der_spec (nc := A.length)).x_der ▸ hasValue_one (pointOf_alpha rfl (hA.alpha t))
    · exact absurd hk (by simp)
  | @push b g a hb hg _ _ ha ih =>
    have hlen := hb.length
    have hregb : ∀ g' ∈ b.gens, g'.Regular t := fun g' h => hreg g' (List.mem_cons_of_mem g h)
    have hgt : g.Regular t := hreg g List.mem_cons_self
    have hsucc : ∀ j : Fin (A.length + (b.n + 1)),
        pointOf (g :: b.gens ++ [Expr.x] ++ A) t j.succ = pointOf (b.gens ++ [Expr.x] ++ A) t j :=
      fun j => by simp only [pointOf, Fin.val_succ, getD_vars_succ]
    induction i using Fin.cases with
    | zero =>
      have hu : ∀ᶠ s in 𝓝 t, HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) a (g.arg.val s) :=
        (Expr.regular_eventually _ (hg.regular_arg hgt)).mono fun s hs =>
          evalIn_hasValue A hlen (hA.alpha s) _ ha hs
      obtain ⟨z, hz, hd⟩ := hasDerivAt_of_der hA hlen hregb (ih hregb) hu
      have hz' := hd.unique (Expr.hasDerivAt_val _ (hg.regular_arg hgt))
      subst hz'
      rcases hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · change HasValue _ ((b.tower.exp a).der 0) _
        rw [Tower.der_spec.exp_der]
        refine ((hz.lift hsucc).mul (hasValue_gen (pointOf_alpha (by simp [hlen]) (hA.alpha t))
          0)).congr ?_
        simp only [pointOf, Fin.val_zero, List.cons_append, List.getD_cons_zero, Expr.dval,
          Expr.arg, Expr.val]
        ring
      · change HasValue _ ((b.tower.log a).der 0) _
        rw [Tower.der_spec.log_der]
        refine ((hz.div (evalIn_hasValue A hlen (hA.alpha t) _ ha hgt.1)
          (LogRegularAt.ne_zero hgt.2)).lift
          hsucc).congr ?_
        simp only [List.cons_append, Fin.val_zero, List.getD_cons_zero, Expr.dval, Expr.arg]
    | succ j =>
      have hj : (stepTower b.tower g.isExp a).der j.succ = K.lift (b.tower.der j) := by
        unfold stepTower
        split
        · exact Tower.der_spec.exp_below _ _ j
        · exact Tower.der_spec.log_below _ _ j
      rw [hj]
      refine ((ih hregb j).lift hsucc).congr ?_
      simp only [Fin.val_succ, getD_vars_succ]

/-- **The derivation of a tower is the derivative of values**, where the generators of a tower
that `build` makes are regular. -/
theorem Steps.hasDerivAt [AlphaFits pα A.length] (hA : AtomsOK pα A) {b : Built A.length}
    (hb : Steps A b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) {y : K (A.length + (b.n + 1))} {φ : ℝ → ℂ}
    (hy : ∀ᶠ s in 𝓝 t, HasValue (pointOf (b.gens ++ [Expr.x] ++ A) s) y (φ s)) :
    ∃ z, HasValue (pointOf (b.gens ++ [Expr.x] ++ A) t) (K.der b.tower.der y) z ∧
      HasDerivAt φ z t :=
  hasDerivAt_of_der hA hb.length hreg (hb.der_hasValue hA hreg) hy

/-- **The derivation of a tower is the derivative of values**, as functions of the point: where
the generators of a tower that `build` makes are regular, an element with a value has values
nearby, and its derivation has the value of the derivative of its value. -/
theorem Steps.hasDerivAt_valueAt [AlphaFits pα A.length] (hA : AtomsOK pα A) {b : Built A.length}
    (hb : Steps A b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) {y : K (A.length + (b.n + 1))} {z : ℂ}
    (hy : HasValue (pointOf (b.gens ++ [Expr.x] ++ A) t) y z) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) t) (K.der b.tower.der y)
        (valueAt (pointOf (b.gens ++ [Expr.x] ++ A) t) (K.der b.tower.der y)) ∧
      HasDerivAt (fun s => valueAt (pointOf (b.gens ++ [Expr.x] ++ A) s) y)
        (valueAt (pointOf (b.gens ++ [Expr.x] ++ A) t) (K.der b.tower.der y)) t :=
  hy.hasDerivAt_valueAt (γ := fun s => pointOf (b.gens ++ [Expr.x] ++ A) s)
    (γ' := fun i => ((b.gens ++ [Expr.x] ++ A).getD i (.rat 0)).dval t)
    (Eventually.of_forall fun s => pointOf_alpha hb.length (hA.alpha s))
    (fun i => Expr.hasDerivAt_val _ (vars_regular hA hreg i))
    (der_gen_hasValue hA hb.length (hb.der_hasValue hA hreg))

/-- The derivation of a tower on the value of a regular expression has the value of its
derivative. -/
theorem Steps.der_evalIn [AlphaFits pα A.length] (hA : AtomsOK pα A) {b : Built A.length}
    (hb : Steps A b) {t : ℝ}
    (hreg : ∀ g ∈ b.gens, g.Regular t) {e : Expr} {y : K (A.length + (b.n + 1))}
    (he : evalIn A (n := b.n) b.gens e = .ok y) (hr : e.Regular t) :
    HasValue (pointOf (b.gens ++ [Expr.x] ++ A) t) (K.der b.tower.der y) (e.dval t) := by
  obtain ⟨z, hz, hd⟩ := hb.hasDerivAt hA hreg
    ((Expr.regular_eventually e hr).mono fun s hs => evalIn_hasValue A hb.length (hA.alpha s) e he
      hs)
  rwa [hd.unique (Expr.hasDerivAt_val e hr)] at hz

end Built

end Derivatives

end SympyProofs.Calculus.RischExpLogDecide
