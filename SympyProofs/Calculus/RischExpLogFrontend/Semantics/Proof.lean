module

public import SympyProofs.Calculus.RischExpLogFrontend.Tower.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Expr.Proof
public import SympyProofs.Calculus.RischExpLog.Tower.Proof
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Values in the field of a tower at a real point `t`, with the principal logarithm.

* **Values.** A polynomial has its value at a point of `ℂ` through Mathlib's polynomials. An
  element of `K` has a value at a point when it is a fraction `p / q` with `q` nonzero there,
  and any two such fractions give the same value, `p / q` at the point.
* **The point of a tower** at `t` holds the values of its generators, `exp a` or the principal
  `log a` of the values of their arguments, newest first, then `t` for `x`, then the values of
  the constants. `evalIn` of an expression regular at `t` has there the value of the expression.
* **Derivatives.** Where the generators are regular, the derivative of each generator in the
  tower has the value of the derivative of its expression, from `(exp u)′ = u′ exp u` and
  `(log a)′ = a′ / a`, so the derivation of `evalIn` of an expression regular at `t` has the
  value of its derivative `dval`. And an element of `K` with a value at the point of `t` has,
  as a function of `t`, the value of its derivation as its derivative, by the chain rule.
* **Answers.** The value of an answer `u + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is that of `u` plus
  the sums over the roots in `ℂ` of each `Rⱼ` at the point, with multiplicity. Where it is
  regular, its derivative is the value of its check `Elementary.deriv`: the elements with a
  value form a local ring, where the resultant of `Rⱼ` and `Sⱼ` is a unit, so `Sⱼ` has an inverse
  modulo `Rⱼ` there, and `coeff_{m−1}(h R′ mod R) = Σ_{R(α) = 0} h(α)` over `ℂ`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog Filter Topology

section Values

variable {m : ℕ}

/-- The value of a polynomial at a point `v`, through Mathlib's polynomials. -/
noncomputable def polyAt (v : Fin m → ℂ) (p : Poly m) : ℂ :=
  MvPolynomial.aeval v (HexMvPolyTheory.toMvPolynomial p)

variable {v : Fin m → ℂ}

@[simp] theorem polyAt_zero : polyAt v 0 = 0 := by simp [polyAt]

@[simp] theorem polyAt_add (p q : Poly m) : polyAt v (p + q) = polyAt v p + polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_mul (p q : Poly m) : polyAt v (p * q) = polyAt v p * polyAt v q := by
  simp [polyAt]

@[simp] theorem polyAt_neg (p : Poly m) : polyAt v (-p) = -polyAt v p := by simp [polyAt]

@[simp] theorem polyAt_C (k : ℤ) : polyAt v (Poly.C k) = k := by simp [polyAt, Poly.C]

@[simp] theorem polyAt_X (i : Fin m) : polyAt v (Poly.X i) = v i := by simp [polyAt, Poly.X]

theorem polyAt_intCast (k : ℤ) : polyAt v (k : Poly m) = k := by simp [polyAt]

theorem polyAt_derivative (i : Fin m) (p : Poly m) :
    polyAt v (Hex.MvPoly.derivative i p) =
      MvPolynomial.aeval v (MvPolynomial.pderiv i (HexMvPolyTheory.toMvPolynomial p)) := by
  rw [polyAt, Poly.toMvPolynomial_derivative]

theorem aeval_mvLift (v : Fin (m + 1) → ℂ) (q : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.aeval v (Poly.mvLift q) = MvPolynomial.aeval (Fin.tail v) q := by
  have h : (MvPolynomial.aeval v).toRingHom.comp (Poly.mvLift (R := ℤ) (n := m)) =
      (MvPolynomial.aeval (Fin.tail v)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((MvPolynomial.aeval v).toRingHom.comp
        (Poly.mvLift (R := ℤ) (n := m))).comp MvPolynomial.C)
        ((MvPolynomial.aeval (Fin.tail v)).toRingHom.comp MvPolynomial.C)) r
    · have hX : Poly.mvLift (R := ℤ) (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) =
          MvPolynomial.X i.succ := by
        rw [Poly.mvLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          ← MvPolynomial.finSuccEquiv_X_succ]
        exact (MvPolynomial.finSuccEquiv ℤ m).symm_apply_apply _
      simp [hX, Fin.tail]
  exact RingHom.congr_fun h q

/-- A lifted polynomial has, at a point, the value of the polynomial at the point without its
first coordinate. -/
theorem polyAt_lift (v : Fin (m + 1) → ℂ) (p : Poly m) :
    polyAt v (Poly.lift p) = polyAt (Fin.tail v) p := by
  rw [polyAt, Poly.toMvPolynomial_lift, aeval_mvLift, polyAt]

theorem ofPoly_ne_zero {q : Poly m} (h : polyAt v q ≠ 0) : K.ofPoly q ≠ 0 := by
  rw [Ne, K.ofPoly_eq_zero]
  rintro rfl
  exact h polyAt_zero

theorem lift_ofPoly (p : Poly m) : K.lift (K.ofPoly p) = K.ofPoly (Poly.lift p) :=
  K.toModel_injective (by rw [K.toModel_lift, K.toModel_ofPoly, K.toModel_ofPoly,
    Poly.toModel_lift])

variable (v) in
/-- `x` has the value `z` at `v`: it is a fraction `p / q` of polynomials with `q(v) ≠ 0`, and
`z = p(v) / q(v)`. -/
def HasValue (x : K m) (z : ℂ) : Prop :=
  ∃ p q : Poly m, polyAt v q ≠ 0 ∧ x = K.ofPoly p / K.ofPoly q ∧ z = polyAt v p / polyAt v q

variable (v) in
/-- The value of `x` at `v`, when it has one. -/
noncomputable def valueAt (x : K m) : ℂ := Classical.epsilon (HasValue v x)

variable {x y : K m} {z w : ℂ}

/-- **The value of an element of `K`.** Any two fractions with denominators that are nonzero
at `v` give the same value. -/
theorem HasValue.unique (hz : HasValue v x z) (hw : HasValue v x w) : z = w := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hz
  obtain ⟨p', q', hq', he, rfl⟩ := hw
  rw [div_eq_div_iff (ofPoly_ne_zero hq) (ofPoly_ne_zero hq'), ← K.ofPoly_mul,
    ← K.ofPoly_mul] at he
  have h := congrArg (polyAt v) (K.ofPoly_injective he)
  rw [polyAt_mul, polyAt_mul] at h
  rw [div_eq_div_iff hq hq', h]

theorem HasValue.valueAt_eq (h : HasValue v x z) : valueAt v x = z :=
  (Classical.epsilon_spec ⟨z, h⟩).unique h

theorem HasValue.congr (h : HasValue v x z) (hz : z = w) : HasValue v x w := hz ▸ h

/-- A fraction with a denominator that is nonzero at `v` has the value of its quotient. -/
theorem hasValue_mk (a : Frac m) (h : polyAt v a.den ≠ 0) :
    HasValue v (K.mk a) (polyAt v a.num / polyAt v a.den) :=
  ⟨a.num, a.den, h, K.mk_eq_div a, rfl⟩

theorem hasValue_ofPoly (p : Poly m) : HasValue v (K.ofPoly p) (polyAt v p) :=
  ⟨p, Poly.C 1, by simp, by rw [K.ofPoly_C_one, div_one], by simp⟩

theorem hasValue_gen (i : Fin m) : HasValue v (K.gen i) (v i) :=
  (hasValue_ofPoly (Poly.X i)).congr (polyAt_X i)

theorem hasValue_intCast (k : ℤ) : HasValue v (k : K m) k := by
  have h := hasValue_ofPoly (v := v) (k : Poly m)
  rwa [polyAt_intCast, ← K.ofPolyHom_apply, map_intCast] at h

theorem hasValue_natCast (k : ℕ) : HasValue v (k : K m) k := by
  simpa using hasValue_intCast (v := v) (k : ℤ)

theorem hasValue_zero : HasValue v (0 : K m) 0 := by simpa using hasValue_intCast (v := v) 0

theorem hasValue_one : HasValue v (1 : K m) 1 := by simpa using hasValue_intCast (v := v) 1

theorem HasValue.add (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x + y) (z + w) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨p', q', hq', rfl, rfl⟩ := hy
  refine ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', ?_, ?_⟩
  · rw [K.ofPoly_add, K.ofPoly_mul, K.ofPoly_mul, K.ofPoly_mul,
      div_add_div _ _ (ofPoly_ne_zero hq) (ofPoly_ne_zero hq')]
  · rw [polyAt_add, polyAt_mul, polyAt_mul, polyAt_mul, div_add_div _ _ hq hq']

theorem HasValue.mul (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x * y) (z * w) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨p', q', hq', rfl, rfl⟩ := hy
  refine ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', ?_, ?_⟩
  · rw [K.ofPoly_mul, K.ofPoly_mul, div_mul_div_comm]
  · rw [polyAt_mul, polyAt_mul, div_mul_div_comm]

theorem HasValue.neg (hx : HasValue v x z) : HasValue v (-x) (-z) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  refine ⟨-p, q, hq, ?_, by rw [polyAt_neg, neg_div]⟩
  rw [← neg_div]
  exact congrArg (· / K.ofPoly q) (map_neg K.ofPolyHom p).symm

theorem HasValue.sub (hx : HasValue v x z) (hy : HasValue v y w) :
    HasValue v (x - y) (z - w) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem HasValue.inv (hx : HasValue v x z) (hz : z ≠ 0) : HasValue v x⁻¹ z⁻¹ := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  have hp : polyAt v p ≠ 0 := fun h => hz (by rw [h, zero_div])
  exact ⟨q, p, hp, inv_div _ _, inv_div _ _⟩

theorem HasValue.div (hx : HasValue v x z) (hy : HasValue v y w) (hw : w ≠ 0) :
    HasValue v (x / y) (z / w) := by
  simpa [div_eq_mul_inv] using hx.mul (hy.inv hw)

theorem HasValue.pow (hx : HasValue v x z) : ∀ k : ℕ, HasValue v (x ^ k) (z ^ k)
  | 0 => by simpa using hasValue_one
  | k + 1 => by simpa [pow_succ] using (hx.pow k).mul hx

theorem HasValue.zpow (hx : HasValue v x z) (k : ℤ) (hk : k < 0 → z ≠ 0) :
    HasValue v (x ^ k) (z ^ k) := by
  cases k with
  | ofNat k => simpa using hx.pow k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact (hx.pow (k + 1)).inv (pow_ne_zero _ (hk (Int.negSucc_lt_zero k)))

theorem HasValue.sum {ι : Type} (s : Finset ι) {f : ι → K m} {g : ι → ℂ}
    (h : ∀ i ∈ s, HasValue v (f i) (g i)) : HasValue v (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValue_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A lifted element has the value of the element at the point without its first coordinate. -/
theorem HasValue.lift {v : Fin (m + 1) → ℂ} (h : HasValue (Fin.tail v) x z) :
    HasValue v (K.lift x) z := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := h
  refine ⟨Poly.lift p, Poly.lift q, by rwa [polyAt_lift], ?_, by rw [polyAt_lift, polyAt_lift]⟩
  rw [← K.liftHom_apply, map_div₀, K.liftHom_apply, K.liftHom_apply, lift_ofPoly, lift_ofPoly]

end Values

section Tower

variable {nc : ℕ}

/-- The expression of a generator: `exp a` or `log a`, for its argument `a` with atoms. -/
def GenArg.expr (g : GenArg) : Expr := if g.isExp then .exp g.arg else .log g.arg

/-- A point of the field of a tower with `n + 1` generators: `f g` for each generator `g` of
`gens`, newest first, then `x₀` for `x`, then `c` for the constants. -/
noncomputable def towerPoint (f : GenArg → ℂ) (x₀ : ℂ) (c : Fin nc → ℂ) :
    (n : ℕ) → List GenArg → Fin (nc + (n + 1)) → ℂ
  | 0, _ => Fin.cons x₀ c
  | n + 1, gs => Fin.cons (gs.head?.elim 0 f) (towerPoint f x₀ c n gs.tail)

/-- The point of a tower at `t`: the values of its generators `gens`, newest first, then `t` for
`x`, then the values `c` of the constants. -/
noncomputable def genPoint (ρ : Values) (c : Fin nc → ℂ) (t : ℝ) (n : ℕ) (gens : List GenArg) :
    Fin (nc + (n + 1)) → ℂ :=
  towerPoint (fun g => g.expr.val ρ t) t c n gens

/-- The derivatives at `t` of the coordinates of `genPoint`: those of the generators, `1` for
`x`, and `0` for the constants. -/
noncomputable def genDer (ρ : Values) (t : ℝ) (n : ℕ) (gens : List GenArg) :
    Fin (nc + (n + 1)) → ℂ :=
  towerPoint (fun g => g.expr.dval ρ t) 1 0 n gens

theorem towerPoint_cons (f : GenArg → ℂ) (x₀ : ℂ) (c : Fin nc → ℂ) (n : ℕ) (g : GenArg)
    (gs : List GenArg) :
    towerPoint f x₀ c (n + 1) (g :: gs) = Fin.cons (f g) (towerPoint f x₀ c n gs) := rfl

theorem genPoint_cons (ρ : Values) (c : Fin nc → ℂ) (t : ℝ) (n : ℕ) (g : GenArg)
    (gens : List GenArg) :
    genPoint ρ c t (n + 1) (g :: gens) = Fin.cons (g.expr.val ρ t) (genPoint ρ c t n gens) :=
  rfl

theorem genDer_cons (ρ : Values) (t : ℝ) (n : ℕ) (g : GenArg) (gens : List GenArg) :
    genDer (nc := nc) ρ t (n + 1) (g :: gens) = Fin.cons (g.expr.dval ρ t) (genDer ρ t n gens) :=
  rfl

theorem HasValue.lift_cons {m : ℕ} {a : ℂ} {w : Fin m → ℂ} {x : K m} {z : ℂ}
    (h : HasValue w x z) : HasValue (Fin.cons a w : Fin (m + 1) → ℂ) (K.lift x) z :=
  HasValue.lift (by rwa [Fin.tail_cons])

theorem towerPoint_gen (f : GenArg → ℂ) (x₀ : ℂ) (c : Fin nc → ℂ) :
    ∀ (n : ℕ) (gs : List GenArg) (k : Fin (nc + (n + 1))) (j : ℕ) (hj : j < gs.length),
      k.val = j → j < n → towerPoint f x₀ c n gs k = f gs[j]
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, gs, k, j, hj, hk, hn => by
    cases gs with
    | nil => simp at hj
    | cons g gs =>
      cases k using Fin.cases with
      | zero => subst hk; rfl
      | succ i =>
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hk; omega⟩
        rw [towerPoint_cons, Fin.cons_succ]
        exact towerPoint_gen f x₀ c n gs i j (by simpa using hj) (by simpa using hk)
          (by omega)

theorem towerPoint_x (f : GenArg → ℂ) (x₀ : ℂ) (c : Fin nc → ℂ) :
    ∀ (n : ℕ) (gs : List GenArg) (k : Fin (nc + (n + 1))), k.val = n →
      towerPoint f x₀ c n gs k = x₀
  | 0, _, k, hk => by
    cases k using Fin.cases with
    | zero => rfl
    | succ i => simp at hk
  | n + 1, gs, k, hk => by
    cases k using Fin.cases with
    | zero => simp at hk
    | succ i =>
      rw [towerPoint, Fin.cons_succ]
      exact towerPoint_x f x₀ c n gs.tail i (by simp at hk; omega)

/-- The coordinates of the point of a tower have the derivatives `genDer` where the generators
are regular. -/
theorem hasDerivAt_genPoint (ρ : Values) (c : Fin nc → ℂ) {t : ℝ} :
    ∀ (n : ℕ) (gens : List GenArg), (∀ g ∈ gens, g.expr.Regular ρ t) →
      ∀ k : Fin (nc + (n + 1)),
        HasDerivAt (fun s => genPoint ρ c s n gens k) (genDer ρ t n gens k) t
  | 0, _, _, k => by
    cases k using Fin.cases with
    | zero => simpa [genPoint, genDer, towerPoint] using (hasDerivAt_id t).ofReal_comp
    | succ i => simpa [genPoint, genDer, towerPoint] using hasDerivAt_const t (c i)
  | n + 1, gens, hreg, k => by
    cases k using Fin.cases with
    | zero =>
      cases gens with
      | nil => simpa [genPoint, genDer, towerPoint] using hasDerivAt_const t (0 : ℂ)
      | cons g gs =>
        simpa [genPoint, genDer, towerPoint] using
          Expr.hasDerivAt_val ρ g.expr (hreg g List.mem_cons_self)
    | succ i =>
      simpa [genPoint, genDer, towerPoint] using hasDerivAt_genPoint ρ c n gens.tail
        (fun g hg => hreg g (List.mem_of_mem_tail hg)) i

/-- A constant of `K nc` has, at the point of a tower, the value it has at the constants. -/
theorem HasValue.ofBase {ρ : Values} {c : Fin nc → ℂ} {t : ℝ} {y : K nc} {z : ℂ}
    (h : HasValue c y z) :
    ∀ (n : ℕ) (gens : List GenArg), HasValue (genPoint ρ c t n gens) (K.ofBase (nc + (n + 1)) y) z
  | 0, _ => by
    rw [K.ofBase_succ]
    exact HasValue.lift (by rw [show K.ofBase (nc + 0) y = y from K.ofBase_self y]; exact h)
  | n + 1, gens => by
    rw [K.ofBase_succ]
    exact HasValue.lift (h.ofBase n gens.tail)

theorem except_bind_ok {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem expr_of_findIdx_exp {gens : List GenArg} {a : Expr} {j : ℕ}
    (h : gens.findIdx? (fun g => g.isExp && g.arg == a) = some j) :
    ∃ hj : j < gens.length, gens[j].expr = .exp a := by
  obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hj, by simp [GenArg.expr, hp.1, hp.2]⟩

theorem expr_of_findIdx_log {gens : List GenArg} {a : Expr} {j : ℕ}
    (h : gens.findIdx? (fun g => !g.isExp && g.arg == a) = some j) :
    ∃ hj : j < gens.length, gens[j].expr = .log a := by
  obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hp
  exact ⟨hj, by simp [GenArg.expr, hp.1, hp.2]⟩

/-- **Values.** `evalIn` of an expression regular at `t` has, at the point of `t`, the value of
the expression, with `c` the values of the constants and `atom i` of value `ρ.atom i` there. -/
theorem evalIn_hasValue {n : ℕ} {gens : List GenArg} {atom : ℕ → K nc} {ρ : Values}
    {c : Fin nc → ℂ} (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (hn : gens.length = n)
    (t : ℝ) :
    ∀ (e : Expr) {f : K (nc + (n + 1))}, evalIn (n := n) gens atom e = .ok f → e.Regular ρ t →
      HasValue (genPoint ρ c t n gens) f (e.val ρ t)
  | .x, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine (hasValue_gen _).congr ?_
    rw [genPoint, towerPoint_x _ _ _ n gens _ (Nat.mod_eq_of_lt (by omega)), Expr.val]
  | .num k, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hasValue_natCast k
  | .atom i, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact (hatom i).ofBase n gens
  | .I, f, h, _ => by simp [evalIn] at h
  | .pi, f, h, _ => by simp [evalIn] at h
  | .free _, f, h, _ => by simp [evalIn] at h
  | .add a b, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    obtain ⟨fb, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact (evalIn_hasValue hatom hn t a ha hr.1).add (evalIn_hasValue hatom hn t b hb hr.2)
  | .mul a b, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    obtain ⟨fb, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact (evalIn_hasValue hatom hn t a ha hr.1).mul (evalIn_hasValue hatom hn t b hb hr.2)
  | .neg a, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact (evalIn_hasValue hatom hn t a ha hr).neg
  | .inv a, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact (evalIn_hasValue hatom hn t a ha hr.1).inv hr.2
  | .pow a k, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact (evalIn_hasValue hatom hn t a ha hr.1).zpow k hr.2
  | .exp a, f, h, _ => by
    simp only [evalIn] at h
    split at h
    · rename_i j hj
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hjl, hg⟩ := expr_of_findIdx_exp hj
      refine (hasValue_gen _).congr ?_
      rw [genPoint, towerPoint_gen _ _ _ n gens _ j hjl (Nat.mod_eq_of_lt (by omega)) (by omega),
        hg]
    · cases h
  | .log a, f, h, _ => by
    simp only [evalIn] at h
    split at h
    · rename_i j hj
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hjl, hg⟩ := expr_of_findIdx_log hj
      refine (hasValue_gen _).congr ?_
      rw [genPoint, towerPoint_gen _ _ _ n gens _ j hjl (Nat.mod_eq_of_lt (by omega)) (by omega),
        hg]
    · cases h

/-- The derivatives `v` of the variables of a tower have, at the point of `t`, the values
`genDer` of the derivatives of the coordinates. -/
def DerValues (ρ : Values) (c : Fin nc → ℂ) (t : ℝ) (n : ℕ) (gens : List GenArg)
    (v : Fin (n + 1) → K (nc + (n + 1))) : Prop :=
  ∀ k, HasValue (genPoint ρ c t n gens) (K.varDer v k) (genDer ρ t n gens k)

/-- **Derivatives.** Where the derivatives of the variables have the values of the derivatives
of the coordinates, the derivation of `evalIn` of an expression regular at `t` has the value of
its derivative `dval`. -/
theorem der_evalIn_hasValue {n : ℕ} {gens : List GenArg} {atom : ℕ → K nc} {ρ : Values}
    {c : Fin nc → ℂ} (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (hn : gens.length = n)
    {t : ℝ} {v : Fin (n + 1) → K (nc + (n + 1))} (hv : DerValues ρ c t n gens v) :
    ∀ (e : Expr) {f : K (nc + (n + 1))}, evalIn (n := n) gens atom e = .ok f → e.Regular ρ t →
      HasValue (genPoint ρ c t n gens) (K.der v f) (e.dval ρ t)
  | .x, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [K.der_gen]
    refine (hv _).congr ?_
    rw [genDer, towerPoint_x _ _ _ n gens _ (Nat.mod_eq_of_lt (by omega)), Expr.dval]
  | .num k, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [← K.derivation_apply, Derivation.map_natCast]
    exact hasValue_zero
  | .atom i, f, h, _ => by
    simp only [evalIn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [K.der_ofBase]
    exact hasValue_zero
  | .I, f, h, _ => by simp [evalIn] at h
  | .pi, f, h, _ => by simp [evalIn] at h
  | .free _, f, h, _ => by simp [evalIn] at h
  | .add a b, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    obtain ⟨fb, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [K.der_add]
    exact (der_evalIn_hasValue hatom hn hv a ha hr.1).add
      (der_evalIn_hasValue hatom hn hv b hb hr.2)
  | .mul a b, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    obtain ⟨fb, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [K.der_mul]
    exact ((der_evalIn_hasValue hatom hn hv a ha hr.1).mul
      (evalIn_hasValue hatom hn t b hb hr.2)).add
      ((evalIn_hasValue hatom hn t a ha hr.1).mul (der_evalIn_hasValue hatom hn hv b hb hr.2))
  | .neg a, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [← K.derivation_apply, map_neg, K.derivation_apply]
    exact (der_evalIn_hasValue hatom hn hv a ha hr).neg
  | .inv a, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [← K.derivation_apply, Derivation.leibniz_inv, K.derivation_apply, smul_eq_mul]
      refine (((((evalIn_hasValue hatom hn t a ha hr.1).inv hr.2).pow 2).neg).mul
        (der_evalIn_hasValue hatom hn hv a ha hr.1)).congr ?_
      simp only [Expr.dval]
      ring
  | .pow a k, f, h, hr => by
    simp only [evalIn] at h
    obtain ⟨fa, ha, h⟩ := except_bind_ok h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      by_cases hk : k = 0
      · subst hk
        rw [zpow_zero, ← K.derivation_apply, Derivation.map_one_eq_zero]
        exact hasValue_zero.congr (by simp [Expr.dval])
      · rw [← K.derivation_apply, Derivation.leibniz_zpow, K.derivation_apply, zsmul_eq_mul,
          smul_eq_mul]
        refine ((hasValue_intCast k).mul (((evalIn_hasValue hatom hn t a ha hr.1).zpow (k - 1)
          fun hk1 => hr.2 (by omega)).mul (der_evalIn_hasValue hatom hn hv a ha hr.1))).congr ?_
        simp only [Expr.dval]
        ring
  | .exp a, f, h, _ => by
    simp only [evalIn] at h
    split at h
    · rename_i j hj
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hjl, hg⟩ := expr_of_findIdx_exp hj
      rw [K.der_gen]
      refine (hv _).congr ?_
      rw [genDer, towerPoint_gen _ _ _ n gens _ j hjl (Nat.mod_eq_of_lt (by omega)) (by omega),
        hg]
    · cases h
  | .log a, f, h, _ => by
    simp only [evalIn] at h
    split at h
    · rename_i j hj
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hjl, hg⟩ := expr_of_findIdx_log hj
      rw [K.der_gen]
      refine (hv _).congr ?_
      rw [genDer, towerPoint_gen _ _ _ n gens _ j hjl (Nat.mod_eq_of_lt (by omega)) (by omega),
        hg]
    · cases h

theorem varDer_zero {m ng : ℕ} (w : Fin (ng + 1) → K (m + 1)) : K.varDer w 0 = w 0 :=
  K.varDer_of_lt w 0 (Nat.succ_pos ng)

theorem varDer_tower_succ {m ng : ℕ} (u : Fin ng → K m) (mo : Monomial (K m)) (i : Fin m) :
    K.varDer (mo.tower u) i.succ = K.lift (K.varDer u i) := by
  by_cases hi : i.val < ng
  · rw [K.varDer_of_lt _ _ (by simp; omega), K.varDer_of_lt _ _ hi]
    have e : (⟨i.succ.val, by simp; omega⟩ : Fin (ng + 1)) = Fin.succ ⟨i.val, hi⟩ :=
      Fin.ext (by simp)
    rw [e, Monomial.tower_succ]
  · rw [K.varDer_of_le _ _ (by simp; omega), K.varDer_of_le _ _ (by omega), ← K.liftHom_apply,
      map_zero]

/-- The tower of `x`: `x′ = 1`, and the constants have derivative `0`. -/
theorem derValues_x (ρ : Values) (c : Fin nc → ℂ) (t : ℝ) :
    DerValues ρ c t 0 [] (Tower.x : Tower nc 1).der := by
  intro k
  cases k using Fin.cases with
  | zero =>
    rw [varDer_zero]
    simp only [Tower.der_x, Monomial.tower_zero, Monomial.deriv,
      K.evalGen_C (nc := nc) (n := 0), ← K.liftHom_apply, map_one]
    exact hasValue_one.congr rfl
  | succ i =>
    rw [Tower.der_x, varDer_tower_succ, K.varDer_of_le _ _ (Nat.zero_le _), ← K.liftHom_apply,
      map_zero]
    exact hasValue_zero.congr rfl

/-- The tower `stepTower t isExp a` has the derivatives of `stepMonomial` over those of `t`. -/
theorem stepTower_der {m : ℕ} (t : Tower nc (m + 1)) (isExp : Bool) (a : K (nc + (m + 1))) :
    (stepTower t isExp a).der = (stepMonomial t.der isExp a).tower t.der := by
  cases isExp
  · simp only [stepTower, stepMonomial, Bool.false_eq_true, ↓reduceIte, Tower.der_log]
  · simp only [stepTower, stepMonomial, ↓reduceIte, Tower.der_exp]

/-- A generator that the frontend adds: its derivative in the tower has the value of the
derivative of its expression, where its expression is regular. -/
theorem DerValues.step {n : ℕ} {gens : List GenArg} {atom : ℕ → K nc} {ρ : Values}
    {c : Fin nc → ℂ} (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (hn : gens.length = n)
    {t : ℝ} {v : Fin (n + 1) → K (nc + (n + 1))} (hv : DerValues ρ c t n gens v) {g : GenArg}
    {a : K (nc + (n + 1))} (ha : evalIn (n := n) gens atom g.arg = .ok a)
    (hreg : g.expr.Regular ρ t) :
    DerValues ρ c t (n + 1) (g :: gens) ((stepMonomial v g.isExp a).tower v) := by
  intro k
  rw [genPoint_cons, genDer_cons]
  cases k using Fin.cases with
  | zero =>
    rw [varDer_zero, Fin.cons_zero, Monomial.tower_zero]
    cases hexp : g.isExp
    · have hr : g.arg.Regular ρ t ∧ LogRegularAt (g.arg.val ρ) t := by
        simpa [GenArg.expr, hexp, Expr.Regular] using hreg
      have hz : g.arg.val ρ t ≠ 0 := by
        rcases hr.2 with h | h
        · exact Complex.slitPlane_ne_zero h
        · exact fun h0 => by have := h.self_of_nhds.2; rw [h0] at this; simp at this
      simp only [stepMonomial, Bool.false_eq_true, ↓reduceIte]
      rw [Monomial.deriv, K.evalGen_C]
      refine (HasValue.lift_cons ((der_evalIn_hasValue hatom hn hv g.arg ha hr.1).div
        (evalIn_hasValue hatom hn t g.arg ha hr.1) hz)).congr ?_
      simp only [GenArg.expr, hexp, Bool.false_eq_true, ↓reduceIte, Expr.dval]
    · have hr : g.arg.Regular ρ t := by simpa [GenArg.expr, hexp, Expr.Regular] using hreg
      simp only [stepMonomial, ↓reduceIte]
      rw [Monomial.deriv, K.evalGen_monomial, pow_one]
      refine ((HasValue.lift_cons (der_evalIn_hasValue hatom hn hv g.arg ha hr)).mul
        (hasValue_gen 0)).congr ?_
      simp only [Fin.cons_zero, GenArg.expr, hexp, ↓reduceIte, Expr.dval, Expr.val, mul_comm]
  | succ i =>
    rw [Fin.cons_succ, varDer_tower_succ]
    exact HasValue.lift_cons (hv i)

end Tower

section ChainRule

variable {m : ℕ}

/-- **The chain rule** for a polynomial along a path `P` whose coordinates have the derivatives
`P'` at `t`. -/
theorem hasDerivAt_aeval {P : ℝ → Fin m → ℂ} {P' : Fin m → ℂ} {t : ℝ}
    (hP : ∀ k, HasDerivAt (fun s => P s k) (P' k) t) (q : MvPolynomial (Fin m) ℤ) :
    HasDerivAt (fun s => MvPolynomial.aeval (P s) q)
      (∑ k, MvPolynomial.aeval (P t) (MvPolynomial.pderiv k q) * P' k) t := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t ((a : ℤ) : ℂ)
  | add p q hp hq =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    have e : ∀ k, MvPolynomial.aeval (P t) (MvPolynomial.pderiv k (p * MvPolynomial.X i)) =
        MvPolynomial.aeval (P t) (MvPolynomial.pderiv k p) * P t i +
          if i = k then MvPolynomial.aeval (P t) p else 0 := by
      intro k
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp [add_comm, mul_comm]
    simp only [e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, map_mul, MvPolynomial.aeval_X]
    convert hp.fun_mul (hP i) using 1
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The chain rule for a polynomial of `Poly`. -/
theorem hasDerivAt_polyAt {P : ℝ → Fin m → ℂ} {P' : Fin m → ℂ} {t : ℝ}
    (hP : ∀ k, HasDerivAt (fun s => P s k) (P' k) t) (p : Poly m) :
    HasDerivAt (fun s => polyAt (P s) p)
      (∑ k, polyAt (P t) (Hex.MvPoly.derivative k p) * P' k) t := by
  simp only [polyAt_derivative]
  exact hasDerivAt_aeval hP _

theorem hasValue_polyDer {ng : ℕ} {w : Fin m → ℂ} {v : Fin ng → K m} {P' : Fin m → ℂ}
    (hv : ∀ k, HasValue w (K.varDer v k) (P' k)) (p : Poly m) :
    HasValue w (K.polyDer v p) (∑ k, polyAt w (Hex.MvPoly.derivative k p) * P' k) := by
  rw [K.polyDer_eq_sum]
  exact HasValue.sum _ fun k _ => (hasValue_ofPoly _).mul (hv k)

/-- **Derivatives of values.** On a path `P` whose coordinates have the derivatives `P'` at
`t`, for a derivation `v` that sends each variable to an element with the value of the
derivative of its coordinate, an element with a value at `P t` has, as a function along the
path, the value of its derivation as its derivative there. -/
theorem hasDerivAt_valueAt {ng : ℕ} {P : ℝ → Fin m → ℂ} {P' : Fin m → ℂ} {t : ℝ}
    {v : Fin ng → K m} (hP : ∀ k, HasDerivAt (fun s => P s k) (P' k) t)
    (hv : ∀ k, HasValue (P t) (K.varDer v k) (P' k)) {x : K m} {z : ℂ}
    (hx : HasValue (P t) x z) :
    HasValue (P t) (K.der v x) (valueAt (P t) (K.der v x)) ∧
      HasDerivAt (fun s => valueAt (P s) x) (valueAt (P t) (K.der v x)) t := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  have hp' := hasDerivAt_polyAt hP p
  have hq' := hasDerivAt_polyAt hP q
  have hD : HasValue (P t) (K.der v (K.ofPoly p / K.ofPoly q))
      (((∑ k, polyAt (P t) (Hex.MvPoly.derivative k p) * P' k) * polyAt (P t) q -
        polyAt (P t) p * ∑ k, polyAt (P t) (Hex.MvPoly.derivative k q) * P' k) /
          polyAt (P t) q ^ 2) := by
    rw [K.der_div_ofPoly, K.fracDer_eq_quotient]
    exact (((hasValue_polyDer hv p).mul (hasValue_ofPoly q)).sub
      ((hasValue_ofPoly p).mul (hasValue_polyDer hv q))).div ((hasValue_ofPoly q).pow 2)
      (pow_ne_zero 2 hq)
  rw [hD.valueAt_eq]
  refine ⟨hD, (hp'.fun_div hq' hq).congr_of_eventuallyEq ?_⟩
  filter_upwards [hq'.continuousAt.eventually_ne hq] with s hs
  exact HasValue.valueAt_eq ⟨p, q, hs, rfl, rfl⟩

end ChainRule

section Build

variable {nc : ℕ}

/-- **Derivatives in a tower.** Where the generators are regular and the derivatives of the
variables have the values of the derivatives of their coordinates, an element of the field of
the tower with a value at the point of `t` has, as a function of `t`, the value of its
derivation as its derivative. -/
theorem DerValues.hasDerivAt {n : ℕ} {gens : List GenArg} {ρ : Values} {c : Fin nc → ℂ}
    {t : ℝ} {v : Fin (n + 1) → K (nc + (n + 1))} (hv : DerValues ρ c t n gens v)
    (hreg : ∀ g ∈ gens, g.expr.Regular ρ t) {x : K (nc + (n + 1))} {z : ℂ}
    (hx : HasValue (genPoint ρ c t n gens) x z) :
    HasValue (genPoint ρ c t n gens) (K.der v x) (valueAt (genPoint ρ c t n gens) (K.der v x)) ∧
      HasDerivAt (fun s => valueAt (genPoint ρ c s n gens) x)
        (valueAt (genPoint ρ c t n gens) (K.der v x)) t :=
  hasDerivAt_valueAt (P := fun s => genPoint ρ c s n gens) (hasDerivAt_genPoint ρ c n gens hreg)
    hv hx

variable {atom : ℕ → K nc} {cExpr : K nc → Option Expr}

theorem Built.extend_ok {b : Built nc} {g : GenArg} {b' : Built nc}
    (h : b.extend atom cExpr g = .ok b') :
    ∃ a, evalIn (n := b.n) b.gens atom g.arg = .ok a ∧
      b' = ⟨b.n + 1, stepTower b.tower g.isExp a, g :: b.gens⟩ := by
  unfold Built.extend at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · split at h
      · rename_i b'' hp
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨a, ha, ?_⟩
        unfold Built.push at hp
        dsimp only at hp
        split at hp
        · simp only [Option.some.injEq] at hp
          exact hp.symm
        · cases hp
      · cases h

/-- The generators that the frontend adds, one at a time, come first, newest first. -/
theorem Built.foldlM_extend_gens :
    ∀ (gs : List GenArg) (b : Built nc) {b' : Built nc},
      gs.foldlM (fun b g => b.extend atom cExpr g) b = .ok b' →
      b'.gens = gs.reverse ++ b.gens ∧ (b.gens.length = b.n → b'.gens.length = b'.n)
  | [], b, b', h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, id⟩
  | g :: gs, b, b', h => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend atom cExpr g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      obtain ⟨a, -, rfl⟩ := Built.extend_ok hx
      obtain ⟨h1, h2⟩ := Built.foldlM_extend_gens gs _ h
      exact ⟨by simp [h1], fun hn => h2 (by simp [hn])⟩

/-- The generators that the frontend adds keep the derivatives of the variables at the values of
the derivatives of their coordinates, where the generators are regular. -/
theorem Built.foldlM_extend_derValues {ρ : Values} {c : Fin nc → ℂ} {t : ℝ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) :
    ∀ (gs : List GenArg) (b : Built nc) {b' : Built nc},
      gs.foldlM (fun b g => b.extend atom cExpr g) b = .ok b' → b.gens.length = b.n →
      ((∀ g ∈ b.gens, g.expr.Regular ρ t) → DerValues ρ c t b.n b.gens b.tower.der) →
      (∀ g ∈ b'.gens, g.expr.Regular ρ t) → DerValues ρ c t b'.n b'.gens b'.tower.der
  | [], b, b', h, _, hd => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hd
  | g :: gs, b, b', h, hn, hd => by
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
    cases hx : b.extend atom cExpr g with
    | error e => simp [hx] at h
    | ok b₁ =>
      simp only [hx] at h
      obtain ⟨a, ha, rfl⟩ := Built.extend_ok hx
      refine Built.foldlM_extend_derValues hatom gs _ h (by simp [hn]) fun hr => ?_
      have hs := DerValues.step hatom hn (hd fun g' hg' => hr g' (List.mem_cons_of_mem g hg'))
        ha (hr g List.mem_cons_self)
      rw [← stepTower_der] at hs
      exact hs

/-- The generators of an expression regular at `t`, as `exp a` or `log a`, are regular there. -/
theorem generators_regular {ρ : Values} {t : ℝ} :
    ∀ (e : Expr) (acc : List (Bool × Expr)), e.Regular ρ t →
      (∀ p ∈ acc, (if p.1 then Expr.exp p.2 else .log p.2).Regular ρ t) →
      ∀ p ∈ generators e acc, (if p.1 then Expr.exp p.2 else .log p.2).Regular ρ t
  | .exp a, acc, he, hacc => by
    have ih := generators_regular a acc he hacc
    simp only [generators]
    split
    · exact ih
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact he
  | .log a, acc, he, hacc => by
    have ih := generators_regular a acc he.1 hacc
    simp only [generators]
    split
    · exact ih
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact he
  | .add a b, acc, he, hacc =>
    generators_regular b _ he.2 (generators_regular a acc he.1 hacc)
  | .mul a b, acc, he, hacc =>
    generators_regular b _ he.2 (generators_regular a acc he.1 hacc)
  | .neg a, acc, he, hacc => generators_regular a acc he hacc
  | .inv a, acc, he, hacc => generators_regular a acc he.1 hacc
  | .pow a _, acc, he, hacc => generators_regular a acc he.1 hacc
  | .x, _, _, hacc => hacc
  | .num _, _, _, hacc => hacc
  | .atom _, _, _, hacc => hacc
  | .free _, _, _, hacc => hacc
  | .I, _, _, hacc => hacc
  | .pi, _, _, hacc => hacc

variable {raw : List ((Bool × Expr) × Expr)} {e : Expr} {b : Built nc} {f : K (nc + (b.n + 1))}

theorem mem_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some ys =>
        simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := mem_of_mapM_some hl z hz
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- The tower that `buildIn` builds: its generators are those of `e` with their arguments as
parsed, newest first, and `f` is `evalIn` of `e`. -/
theorem buildIn_spec (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩) :
    ∃ gs : List GenArg, (generators e []).mapM (fun g => (raw.lookup g).map fun r =>
        (⟨g.1, g.2, r⟩ : GenArg)) = some gs ∧
      b.gens = gs.reverse ∧ b.gens.length = b.n ∧ evalIn (n := b.n) b.gens atom e = .ok f ∧
      gs.foldlM (fun b g => b.extend atom cExpr g) (⟨0, .x, []⟩ : Built nc) = .ok b := by
  unfold buildIn at h
  split at h
  · cases h
  · rename_i gs hgs
    split at h
    · cases h
    · rename_i b₀ hb₀
      split at h
      · cases h
      · rename_i f₀ hf₀
        simp only [Except.ok.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, hf⟩ := h
        obtain rfl := eq_of_heq hf
        obtain ⟨h1, h2⟩ := Built.foldlM_extend_gens _ _ hb₀
        exact ⟨gs, hgs, by simpa using h1, h2 rfl, hf₀, hb₀⟩

/-- The generators that `buildIn` reads from `e`, with their arguments as parsed, are regular
where `e` is. -/
theorem gens_regular_of_mapM {ρ : Values} {t : ℝ} {gs : List GenArg}
    (hgs : (generators e []).mapM (fun g => (raw.lookup g).map fun r =>
        (⟨g.1, g.2, r⟩ : GenArg)) = some gs)
    (he : e.Regular ρ t) : ∀ g ∈ gs, g.expr.Regular ρ t := by
  intro g hg
  obtain ⟨p, hp, hpg⟩ := mem_of_mapM_some hgs g hg
  simp only [Option.map_eq_some_iff] at hpg
  obtain ⟨r, -, rfl⟩ := hpg
  simpa [GenArg.expr] using generators_regular e [] he (by simp) p hp

/-- The generators of the tower that `buildIn` builds are regular where `e` is. -/
theorem buildIn_gens_regular {ρ : Values} {t : ℝ} (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (he : e.Regular ρ t) : ∀ g ∈ b.gens, g.expr.Regular ρ t := by
  obtain ⟨gs, hgs, hb, -⟩ := buildIn_spec h
  rw [hb]
  exact fun g hg => gens_regular_of_mapM hgs he g (List.mem_reverse.mp hg)

/-- In the tower that `buildIn` builds, the derivatives of the variables have, where the
generators are regular, the values of the derivatives of their coordinates. -/
theorem buildIn_derValues {ρ : Values} {c : Fin nc → ℂ} {t : ℝ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (hreg : ∀ g ∈ b.gens, g.expr.Regular ρ t) : DerValues ρ c t b.n b.gens b.tower.der := by
  obtain ⟨gs, -, -, -, -, hfold⟩ := buildIn_spec h
  exact Built.foldlM_extend_derValues hatom gs _ hfold rfl (fun _ => derValues_x ρ c t) hreg

/-- **Values.** The integrand that `buildIn` evaluates in its tower has, at the point of `t`,
the value of `e` where `e` is regular. -/
theorem buildIn_hasValue {ρ : Values} {c : Fin nc → ℂ} {t : ℝ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (he : e.Regular ρ t) : HasValue (genPoint ρ c t b.n b.gens) f (e.val ρ t) := by
  obtain ⟨gs, -, -, hn, hf, -⟩ := buildIn_spec h
  exact evalIn_hasValue hatom hn t e hf he

/-- **Derivatives.** The derivation of the integrand that `buildIn` evaluates has, at the point
of `t`, the value of the derivative `dval` of `e` where `e` is regular. -/
theorem buildIn_der_hasValue {ρ : Values} {c : Fin nc → ℂ} {t : ℝ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (he : e.Regular ρ t) :
    HasValue (genPoint ρ c t b.n b.gens) (K.der b.tower.der f) (e.dval ρ t) := by
  obtain ⟨gs, -, -, hn, hf, -⟩ := buildIn_spec h
  exact der_evalIn_hasValue hatom hn (buildIn_derValues hatom h (buildIn_gens_regular h he)) e
    hf he

/-- **Derivatives of values.** In the tower that `buildIn` builds, where its generators are
regular, an element with a value at the point of `t` has, as a function of `t`, the value of
its derivation as its derivative. -/
theorem buildIn_hasDerivAt {ρ : Values} {c : Fin nc → ℂ} {t : ℝ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    (hreg : ∀ g ∈ b.gens, g.expr.Regular ρ t) {x : K (nc + (b.n + 1))} {z : ℂ}
    (hx : HasValue (genPoint ρ c t b.n b.gens) x z) :
    HasValue (genPoint ρ c t b.n b.gens) (K.der b.tower.der x)
        (valueAt (genPoint ρ c t b.n b.gens) (K.der b.tower.der x)) ∧
      HasDerivAt (fun s => valueAt (genPoint ρ c s b.n b.gens) x)
        (valueAt (genPoint ρ c t b.n b.gens) (K.der b.tower.der x)) t :=
  (buildIn_derValues hatom h hreg).hasDerivAt hreg hx

end Build

theorem LogRegularAt.ne_zero {f : ℝ → ℂ} {t : ℝ} (h : LogRegularAt f t) : f t ≠ 0 := by
  rcases h with h | h
  · exact Complex.slitPlane_ne_zero h
  · intro h0
    have := h.self_of_nhds.2
    rw [h0] at this
    simp at this

section ValueRing

open Polynomial

variable {m : ℕ} (v : Fin m → ℂ)

/-- The elements of `K m` with a value at `v`: a local subring, on which the value is a ring
hom. -/
def valueSubring : Subring (K m) where
  carrier := {x | ∃ z, HasValue v x z}
  mul_mem' := fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z * w, hz.mul hw⟩
  one_mem' := ⟨1, hasValue_one⟩
  add_mem' := fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, hz.add hw⟩
  zero_mem' := ⟨0, hasValue_zero⟩
  neg_mem' := fun ⟨z, hz⟩ => ⟨-z, hz.neg⟩

/-- The value at `v`, a ring hom on the elements with a value. -/
noncomputable def valueHom : valueSubring v →+* ℂ where
  toFun x := valueAt v x
  map_one' := hasValue_one.valueAt_eq
  map_mul' x y := by
    obtain ⟨z, hz⟩ := x.2
    obtain ⟨w, hw⟩ := y.2
    rw [Subring.coe_mul, (hz.mul hw).valueAt_eq, hz.valueAt_eq, hw.valueAt_eq]
  map_zero' := hasValue_zero.valueAt_eq
  map_add' x y := by
    obtain ⟨z, hz⟩ := x.2
    obtain ⟨w, hw⟩ := y.2
    rw [Subring.coe_add, (hz.add hw).valueAt_eq, hz.valueAt_eq, hw.valueAt_eq]

theorem valueHom_apply (x : valueSubring v) : valueHom v x = valueAt v x := rfl

theorem valueAt_zero : valueAt v (0 : K m) = 0 := hasValue_zero.valueAt_eq

/-- An element with a nonzero value is a unit among the elements with a value. -/
theorem isUnit_of_valueHom_ne_zero {x : valueSubring v} (h : valueHom v x ≠ 0) : IsUnit x := by
  obtain ⟨z, hz⟩ := x.2
  rw [valueHom_apply, hz.valueAt_eq] at h
  have hx : (x : K m) ≠ 0 := fun h0 => h (by rw [h0] at hz; exact (hasValue_zero.unique hz).symm)
  refine IsUnit.of_mul_eq_one (⟨(x : K m)⁻¹, ⟨z⁻¹, hz.inv h⟩⟩ : valueSubring v) (Subtype.ext ?_)
  rw [Subring.coe_mul, Subring.coe_one]
  exact mul_inv_cancel₀ hx

/-- The polynomial over `ℂ` of the values at `v` of the coefficients of `Q`. -/
noncomputable def zValue (Q : (K m)[X]) : ℂ[X] :=
  ∑ j ∈ Q.support, monomial j (valueAt v (Q.coeff j))

theorem coeff_zValue (Q : (K m)[X]) (j : ℕ) : (zValue v Q).coeff j = valueAt v (Q.coeff j) := by
  rw [zValue, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valueAt_zero]

theorem zValue_map (Q : (valueSubring v)[X]) :
    zValue v (Q.map (valueSubring v).subtype) = Q.map (valueHom v) := by
  ext j
  rw [coeff_zValue, coeff_map, coeff_map]
  rfl

theorem exists_lift {Q : (K m)[X]} (h : ∀ j, ∃ z, HasValue v (Q.coeff j) z) :
    ∃ Q' : (valueSubring v)[X], Q'.map (valueSubring v).subtype = Q :=
  (mem_lifts Q).mp ((lifts_iff_coeff_lifts Q).mpr fun j => ⟨⟨Q.coeff j, h j⟩, rfl⟩)

/-- **Inverses modulo a monic polynomial.** Among the elements with a value at `v`, a monic `P`
and `S` are coprime when `S` vanishes at no root of `P` at `v`: their resultant has a nonzero
value, so it is a unit. -/
theorem isCoprime_of_roots {P S : (valueSubring v)[X]} (hP : P.Monic)
    (hne : ∀ α ∈ (P.map (valueHom v)).roots, (S.map (valueHom v)).eval α ≠ 0) :
    IsCoprime P S := by
  have hPm : (P.map (valueHom v)).Monic := hP.map _
  have hcop : IsCoprime (P.map (valueHom v)) (S.map (valueHom v)) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    simp only [coe_aeval_eq_eval]
    by_cases ha : (P.map (valueHom v)).eval a = 0
    · exact Or.inr (hne a ((mem_roots hPm.ne_zero).mpr ha))
    · exact Or.inl ha
  have hres := (isUnit_resultant_iff_isCoprime hPm).mpr hcop
  rw [← isUnit_resultant_iff_isCoprime hP]
  apply isUnit_of_valueHom_ne_zero
  rw [← resultant_map_map]
  have hdeg : (P.map (valueHom v)).natDegree = P.natDegree := hP.natDegree_map _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := valueHom v) (p := S))
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hdeg, hPm.coeff_natDegree, one_pow,
    one_mul]
  exact hres.ne_zero

theorem lift_monic {P' : (K m)[X]} {PR : (valueSubring v)[X]}
    (h : PR.map (valueSubring v).subtype = P') (hm : P'.Monic) : PR.Monic := by
  have hl := leadingCoeff_map_of_injective (valueSubring v).subtype_injective PR
  rw [h, hm.leadingCoeff] at hl
  exact Subtype.ext hl.symm

end ValueRing

section LogDeriv

open Polynomial

/-- **The check of a log term at a point.** Where the coefficients of `P` and `S`, and the
derivatives of those of `S`, have values, and `S` vanishes at no root of `P`, `logDerivAt` has
the value `Σ_{P(α) = 0} α S′(α) / S(α)`, over the roots in `ℂ` with multiplicity. -/
theorem logDerivAt_hasValue {nc n' : ℕ} (w : Fin n' → K (nc + n')) (v : Fin (nc + n') → ℂ)
    {P S : Hex.DensePoly (K (nc + n'))} {x : K (nc + n')} (h : logDerivAt (K.der w) P S = some x)
    (hP : ∀ j, ∃ z, HasValue v (P.coeff j) z) (hS : ∀ j, ∃ z, HasValue v (S.coeff j) z)
    (hDS : ∀ j, ∃ z, HasValue v (K.der w (S.coeff j)) z)
    (hne : ∀ α ∈ (zValue v (Bridge.toPolynomial P)).roots,
      (zValue v (Bridge.toPolynomial S)).eval α ≠ 0) :
    HasValue v x (((zValue v (Bridge.toPolynomial P)).roots.map fun α =>
      α * (zValue v (Bridge.toPolynomial
        (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))))).eval α /
        (zValue v (Bridge.toPolynomial S)).eval α).sum) := by
  obtain ⟨hsize, hlc, -, Sinv, hinv, rfl⟩ := logDerivAt_eq_some w h
  set ι := (valueSubring v).subtype
  set φ := valueHom v
  set P' := Bridge.toPolynomial P with hP'
  set S' := Bridge.toPolynomial S with hS'
  set DS' := Bridge.toPolynomial (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))) with hDS'
  set Sinv' := Bridge.toPolynomial Sinv
  have hPm : P'.Monic := by rw [Monic, hP', Bridge.leadingCoeff_toPolynomial, hlc]
  obtain ⟨PR, hPR⟩ := exists_lift v (Q := P') fun j => by
    rw [hP', Bridge.coeff_toPolynomial]; exact hP j
  obtain ⟨SR, hSR⟩ := exists_lift v (Q := S') fun j => by
    rw [hS', Bridge.coeff_toPolynomial]; exact hS j
  obtain ⟨DR, hDR⟩ := exists_lift v (Q := DS') fun j => by
    rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), Bridge.coeff_toPolynomial]
    exact hDS j
  have hPRm : PR.Monic := lift_monic v hPR hPm
  have hzP : zValue v P' = PR.map φ := by rw [← hPR, zValue_map]
  have hzS : zValue v S' = SR.map φ := by rw [← hSR, zValue_map]
  have hzD : zValue v DS' = DR.map φ := by rw [← hDR, zValue_map]
  rw [hzP, hzS] at hne
  obtain ⟨a, b, hab⟩ := isCoprime_of_roots v hPRm hne
  -- in `K[X]`, `Sinv ≡ b` modulo `P`, as both are inverses of `S`
  have hmodK : (S' * Sinv') %ₘ P' = 1 := by
    have h1 := congrArg Bridge.toPolynomial hinv
    rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_mul, Bridge.toPolynomial_one, mod_def,
      hPm.leadingCoeff, inv_one, C_1, mul_one] at h1
    exact h1
  have hcopK : IsCoprime P' S' := by
    have := (isCoprime_of_roots v hPRm hne).map (mapRingHom ι)
    rwa [coe_mapRingHom, hPR, hSR] at this
  have hdvd : P' ∣ Sinv' - b.map ι := by
    have h1 := modByMonic_add_div (S' * Sinv') P'
    rw [hmodK] at h1
    have h2 := congrArg (Polynomial.map ι) hab
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, hPR,
      hSR] at h2
    refine hcopK.dvd_of_dvd_mul_left ⟨(S' * Sinv') /ₘ P' + a.map ι, ?_⟩
    linear_combination -h1 - h2
  -- the computation of the check, with `b` for `Sinv`, among the elements with a value
  have hdvd' : P' ∣ X * DS' * Sinv' * derivative P' - X * DS' * b.map ι * derivative P' := by
    obtain ⟨r, hr⟩ := hdvd
    exact ⟨X * DS' * derivative P' * r, by linear_combination (X * DS' * derivative P') * hr⟩
  have hx : Bridge.toPolynomial ((Hex.DensePoly.monomial 1 1 *
      Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w)) * Sinv * P.derivative) % P) =
      ((X * DR * b * derivative PR) %ₘ PR).map ι := by
    rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_mul, Bridge.toPolynomial_mul,
      Bridge.toPolynomial_mul, Bridge.toPolynomial_monomial, Bridge.toPolynomial_derivative,
      monomial_one_one_eq_X, ← hP', ← hDS', mod_def, hPm.leadingCoeff, inv_one, C_1, mul_one,
      modByMonic_eq_of_dvd_sub hPm hdvd', map_modByMonic ι hPRm, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, hDR, ← derivative_map, hPR]
  rw [← Bridge.coeff_toPolynomial, hx, coeff_map]
  obtain ⟨z, hz⟩ := (((X * DR * b * derivative PR) %ₘ PR).coeff (P.size - 2)).2
  refine hz.congr ?_
  rw [← hz.valueAt_eq]
  change φ (((X * DR * b * derivative PR) %ₘ PR).coeff (P.size - 2)) = _
  rw [← coeff_map, map_modByMonic φ hPRm, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_X, ← derivative_map, hzP, hzS, hzD]
  have hdeg : (PR.map φ).natDegree - 1 = P.size - 2 := by
    rw [hPRm.natDegree_map, ← hPRm.natDegree_map ι, hPR, hP',
      natDegree_toPolynomial_eq (by omega)]
    omega
  have hsr := sum_roots_eval_eq_coeff (IsAlgClosed.splits (PR.map φ)) (hPRm.map φ)
    (X * DR.map φ * b.map φ)
  rw [hdeg] at hsr
  rw [← hsr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun α hα => ?_)
  have hroot : (PR.map φ).eval α = 0 := (mem_roots (hPRm.map φ).ne_zero).mp hα
  have hb : (b.map φ).eval α * (SR.map φ).eval α = 1 := by
    have h3 := congrArg (fun q => (q.map φ).eval α) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, hroot, mul_zero, zero_add] at h3
    exact h3
  have hSne : (SR.map φ).eval α ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hb
    exact zero_ne_one hb
  simp only [eval_mul, eval_X]
  rw [eq_div_iff hSne]
  linear_combination (α * (DR.map φ).eval α) * hb

end LogDeriv

section Answers

open Polynomial

variable {m : ℕ}

/-- The value at `v` of a log term `Σ_{R(α) = 0} α log S(α)`, over the roots of `R` at `v` in
`ℂ`, with multiplicity. -/
noncomputable def logTermValue (v : Fin m → ℂ)
    (p : Hex.DensePoly (K m) × Hex.DensePoly (K m)) : ℂ :=
  ((zValue v (Bridge.toPolynomial p.1)).roots.map fun α =>
    α * Complex.log ((zValue v (Bridge.toPolynomial p.2)).eval α)).sum

/-- The value at `v` of an answer `u + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)`. -/
noncomputable def answerValue (v : Fin m → ℂ) (e : Elementary m) : ℂ :=
  valueAt v e.rational + (e.logs.map (logTermValue v)).sum

/-- An answer is regular at `t` on a path `P`: its rational part and the coefficients of its log
terms have values at `P t`, and each logarithm `log S(α)`, at each root `α` of `R` there, is
regular at `t`. -/
structure AnswerRegularAt (P : ℝ → Fin m → ℂ) (e : Elementary m) (t : ℝ) : Prop where
  rational : ∃ z, HasValue (P t) e.rational z
  coeffs : ∀ p ∈ e.logs, ∀ j, (∃ z, HasValue (P t) (p.1.coeff j) z) ∧
    ∃ z, HasValue (P t) (p.2.coeff j) z
  log : ∀ p ∈ e.logs, ∀ α ∈ (zValue (P t) (Bridge.toPolynomial p.1)).roots,
    LogRegularAt (fun s => (zValue (P s) (Bridge.toPolynomial p.2)).eval α) t

theorem eval_zValue (v : Fin m → ℂ) (Q : (K m)[X]) (α : ℂ) {N : ℕ} (hN : Q.natDegree < N) :
    (zValue v Q).eval α = ∑ j ∈ Finset.range N, valueAt v (Q.coeff j) * α ^ j := by
  have hd : (zValue v Q).natDegree < N := by
    have hle : (zValue v Q).natDegree ≤ N - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_zValue, coeff_eq_zero_of_natDegree_lt (by omega), valueAt_zero]
    omega
  rw [eval_eq_sum_range' hd]
  simp only [coeff_zValue]

theorem zValue_congr {v v' : Fin m → ℂ} {Q : (K m)[X]}
    (h : ∀ j, valueAt v (Q.coeff j) = valueAt v' (Q.coeff j)) : zValue v Q = zValue v' Q := by
  ext j
  rw [coeff_zValue, coeff_zValue, h]

theorem hasDerivAt_multiset_sum {α : Type} (M : Multiset α) {g : α → ℝ → ℂ} {g' : α → ℂ}
    {t : ℝ} (h : ∀ a ∈ M, HasDerivAt (g a) (g' a) t) :
    HasDerivAt (fun s => (M.map fun a => g a s).sum) (M.map g').sum t := by
  induction M using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | cons a M ih =>
    simpa using (h a (Multiset.mem_cons_self a M)).fun_add
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem hasDerivAt_list_sum {α : Type} (l : List α) {f : α → ℝ → ℂ} {f' : α → ℂ} {t : ℝ}
    (h : ∀ x ∈ l, HasDerivAt (f x) (f' x) t) :
    HasDerivAt (fun s => (l.map fun x => f x s).sum) (l.map f').sum t := by
  induction l with
  | nil => simpa using hasDerivAt_const t (0 : ℂ)
  | cons x l ih =>
    simpa using (h x List.mem_cons_self).fun_add (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem logsDeriv_some_mem {m : ℕ} {D : K m → K m} :
    ∀ (ts : List (Hex.DensePoly (K m) × Hex.DensePoly (K m))) {y : K m}, logsDeriv D ts = some y →
      ∀ p ∈ ts, ∃ x, logDerivAt D p.1 p.2 = some x
  | [], _, _, p, hp => absurd hp (by simp)
  | (P, S) :: ts, y, h, p, hp => by
    simp only [logsDeriv] at h
    split at h
    · rename_i x y' hx hy
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨x, hx⟩
      · exact logsDeriv_some_mem ts hy p hp
    · cases h

variable {nc n' : ℕ} (w : Fin n' → K (nc + n'))

/-- The sum of the checks of log terms, at a point: the sum over their roots. -/
theorem logsDeriv_hasValue (v : Fin (nc + n') → ℂ)
    (hder : ∀ x z, HasValue v x z → ∃ z', HasValue v (K.der w x) z') :
    ∀ (ts : List (Hex.DensePoly (K (nc + n')) × Hex.DensePoly (K (nc + n')))) {y : K (nc + n')},
      logsDeriv (K.der w) ts = some y →
      (∀ p ∈ ts, ∀ j, (∃ z, HasValue v (p.1.coeff j) z) ∧ ∃ z, HasValue v (p.2.coeff j) z) →
      (∀ p ∈ ts, ∀ α ∈ (zValue v (Bridge.toPolynomial p.1)).roots,
        (zValue v (Bridge.toPolynomial p.2)).eval α ≠ 0) →
      HasValue v y ((ts.map fun p => ((zValue v (Bridge.toPolynomial p.1)).roots.map fun α =>
        α * (zValue v (Bridge.toPolynomial
          (Hex.DensePoly.ofCoeffs (p.2.toArray.map (K.der w))))).eval α /
          (zValue v (Bridge.toPolynomial p.2)).eval α).sum).sum)
  | [], y, h, _, _ => by
    simp only [logsDeriv, Option.some.injEq] at h
    subst h
    simpa using hasValue_zero
  | (P, S) :: ts, y, h, hc, hne => by
    simp only [logsDeriv] at h
    split at h
    · rename_i x y' hx hy
      simp only [Option.some.injEq] at h
      subst h
      have hc0 := hc (P, S) List.mem_cons_self
      have h1 := logDerivAt_hasValue w v hx (fun j => (hc0 j).1) (fun j => (hc0 j).2)
        (fun j => by
          obtain ⟨z, hz⟩ := (hc0 j).2
          exact hder _ _ hz) (hne (P, S) List.mem_cons_self)
      have h2 := logsDeriv_hasValue v hder ts hy (fun p hp => hc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      rw [List.map_cons, List.sum_cons]
      exact h1.add h2
    · cases h

/-- **The derivative of a log term.** On an open interval where its coefficients have values,
a log term whose check passes has the same roots everywhere, and where its logarithms are
regular its value has the derivative `Σ_{R(α) = 0} α S′(α) / S(α)`. -/
theorem logTerm_hasDerivAt {P : ℝ → Fin (nc + n') → ℂ} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, ∀ x z, HasValue (P s) x z →
      HasValue (P s) (K.der w x) (valueAt (P s) (K.der w x)) ∧
        HasDerivAt (fun r => valueAt (P r) x) (valueAt (P s) (K.der w x)) s)
    {R S : Hex.DensePoly (K (nc + n'))} {x : K (nc + n')} (hx : logDerivAt (K.der w) R S = some x)
    (hc : ∀ s ∈ I, ∀ j, (∃ z, HasValue (P s) (R.coeff j) z) ∧ ∃ z, HasValue (P s) (S.coeff j) z)
    {t : ℝ} (ht : t ∈ I)
    (hlog : ∀ α ∈ (zValue (P t) (Bridge.toPolynomial R)).roots,
      LogRegularAt (fun s => (zValue (P s) (Bridge.toPolynomial S)).eval α) t) :
    HasDerivAt (fun s => logTermValue (P s) (R, S))
      (((zValue (P t) (Bridge.toPolynomial R)).roots.map fun α =>
        α * (zValue (P t) (Bridge.toPolynomial
          (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))))).eval α /
          (zValue (P t) (Bridge.toPolynomial S)).eval α).sum) t := by
  obtain ⟨-, -, hR0, -⟩ := logDerivAt_eq_some w hx
  -- the coefficients of `R` are constant on `I`
  have hconst : ∀ s ∈ I,
      zValue (P s) (Bridge.toPolynomial R) = zValue (P t) (Bridge.toPolynomial R) := by
    intro s hs
    refine zValue_congr fun j => ?_
    rw [Bridge.coeff_toPolynomial]
    refine eq_of_hasDerivAt_zero hIo hIc (f := fun r => valueAt (P r) (R.coeff j))
      (fun r hr => ?_) hs ht
    obtain ⟨z, hz⟩ := (hc r hr j).1
    have h1 := (hder r hr _ _ hz).2
    rwa [hR0 j, valueAt_zero] at h1
  set S' := Bridge.toPolynomial S with hS'
  set DS' := Bridge.toPolynomial (Hex.DensePoly.ofCoeffs (S.toArray.map (K.der w))) with hDS'
  -- `S` at each root, as a function of the point
  have hS : ∀ α : ℂ,
      HasDerivAt (fun s => (zValue (P s) S').eval α) ((zValue (P t) DS').eval α) t := by
    intro α
    have hN : S'.natDegree < S'.natDegree + 1 := Nat.lt_succ_self _
    have hND : DS'.natDegree < S'.natDegree + 1 := by
      have hle : DS'.natDegree ≤ S'.natDegree := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w),
          coeff_eq_zero_of_natDegree_lt hj, K.der_zero]
      omega
    simp only [eval_zValue _ _ α hN, eval_zValue _ _ α hND]
    refine HasDerivAt.fun_sum fun j _ => ?_
    rw [hDS', Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), hS',
      Bridge.coeff_toPolynomial]
    obtain ⟨z, hz⟩ := (hc t ht j).2
    exact (hder t ht _ _ hz).2.mul_const _
  -- the log term near `t`, over the roots at `t`
  have hev : (fun s => logTermValue (P s) (R, S)) =ᶠ[𝓝 t] fun s =>
      ((zValue (P t) (Bridge.toPolynomial R)).roots.map fun α =>
        α * Complex.log ((zValue (P s) S').eval α)).sum := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    rw [logTermValue, hconst s hs]
  refine (hasDerivAt_multiset_sum _ fun α hα => ?_).congr_of_eventuallyEq hev
  have h2 := ((hlog α hα).hasDerivAt (hS α)).const_mul α
  convert h2 using 1
  ring

/-- **The derivative of an answer.** On an open interval where the derivation agrees with the
derivative of values and the answer `e` is regular, `e.deriv D = some f` gives `f` a value, and
the value of `e` has, along the path, the value of `f` as its derivative. -/
theorem answerValue_hasDerivAt {P : ℝ → Fin (nc + n') → ℂ} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I)
    (hder : ∀ s ∈ I, ∀ x z, HasValue (P s) x z →
      HasValue (P s) (K.der w x) (valueAt (P s) (K.der w x)) ∧
        HasDerivAt (fun r => valueAt (P r) x) (valueAt (P s) (K.der w x)) s)
    {e : Elementary (nc + n')} (he : ∀ s ∈ I, AnswerRegularAt P e s) {f : K (nc + n')}
    (hf : e.deriv (K.der w) = some f) {t : ℝ} (ht : t ∈ I) :
    HasValue (P t) f (valueAt (P t) f) ∧
      HasDerivAt (fun s => answerValue (P s) e) (valueAt (P t) f) t := by
  unfold Elementary.deriv at hf
  split at hf
  · rename_i y hy
    simp only [Option.some.injEq] at hf
    subst hf
    obtain ⟨z, hz⟩ := (he t ht).rational
    obtain ⟨hDv, hderv⟩ := hder t ht _ _ hz
    have hne : ∀ p ∈ e.logs, ∀ α ∈ (zValue (P t) (Bridge.toPolynomial p.1)).roots,
        (zValue (P t) (Bridge.toPolynomial p.2)).eval α ≠ 0 := fun p hp α hα =>
      LogRegularAt.ne_zero ((he t ht).log p hp α hα)
    have hy' := logsDeriv_hasValue w (P t) (fun x z hz => ⟨_, (hder t ht x z hz).1⟩) e.logs hy
      (he t ht).coeffs hne
    have hfv := hDv.add hy'
    refine ⟨hfv.congr hfv.valueAt_eq.symm, ?_⟩
    have hlogs := hasDerivAt_list_sum e.logs (f := fun p s => logTermValue (P s) p) fun p hp => by
      obtain ⟨x, hx⟩ := logsDeriv_some_mem e.logs hy p hp
      exact logTerm_hasDerivAt w hIo hIc hder hx (fun s hs j => (he s hs).coeffs p hp j) ht
        ((he t ht).log p hp)
    rw [hfv.valueAt_eq]
    exact hderv.fun_add hlogs
  · cases hf

end Answers

section BuildAnswers

variable {nc : ℕ}

/-- **The derivative of an answer in a tower.** On an open interval where the generators are
regular and the derivatives of the variables have the values of the derivatives of their
coordinates, an answer regular there whose check gives `f` has, as a function of the point, the
value of `f` as the derivative of its value. -/
theorem DerValues.answer_hasDerivAt {n : ℕ} {gens : List GenArg} {ρ : Values} {c : Fin nc → ℂ}
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I) {v : Fin (n + 1) → K (nc + (n + 1))}
    (hv : ∀ s ∈ I, DerValues ρ c s n gens v) (hreg : ∀ s ∈ I, ∀ g ∈ gens, g.expr.Regular ρ s)
    {e : Elementary (nc + (n + 1))}
    (he : ∀ s ∈ I, AnswerRegularAt (fun s => genPoint ρ c s n gens) e s) {f : K (nc + (n + 1))}
    (hf : e.deriv (K.der v) = some f) {t : ℝ} (ht : t ∈ I) :
    HasValue (genPoint ρ c t n gens) f (valueAt (genPoint ρ c t n gens) f) ∧
      HasDerivAt (fun s => answerValue (genPoint ρ c s n gens) e)
        (valueAt (genPoint ρ c t n gens) f) t :=
  answerValue_hasDerivAt v hIo hIc (fun s hs _ _ hx => (hv s hs).hasDerivAt (hreg s hs) hx) he
    hf ht

variable {atom : ℕ → K nc} {cExpr : K nc → Option Expr}
  {raw : List ((Bool × Expr) × Expr)} {e : Expr} {b : Built nc} {f : K (nc + (b.n + 1))}

/-- **The derivative of an answer in the tower that `buildIn` builds.** On an open interval where
the integrand `e` is regular, an answer regular there whose check gives `g` has, as a function of
the point, the value of `g` as the derivative of its value. -/
theorem buildIn_answer_hasDerivAt {ρ : Values} {c : Fin nc → ℂ}
    (hatom : ∀ i, HasValue c (atom i) (ρ.atom i)) (h : buildIn atom cExpr raw e = .ok ⟨b, f⟩)
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I) (he : ∀ s ∈ I, e.Regular ρ s)
    {G : Elementary (nc + (b.n + 1))}
    (hG : ∀ s ∈ I, AnswerRegularAt (fun s => genPoint ρ c s b.n b.gens) G s)
    {g : K (nc + (b.n + 1))} (hg : G.deriv (K.der b.tower.der) = some g) {t : ℝ} (ht : t ∈ I) :
    HasValue (genPoint ρ c t b.n b.gens) g (valueAt (genPoint ρ c t b.n b.gens) g) ∧
      HasDerivAt (fun s => answerValue (genPoint ρ c s b.n b.gens) G)
        (valueAt (genPoint ρ c t b.n b.gens) g) t :=
  DerValues.answer_hasDerivAt hIo hIc
    (fun s hs => buildIn_derValues hatom h (buildIn_gens_regular h (he s hs)))
    (fun s hs => buildIn_gens_regular h (he s hs)) hG hg ht

end BuildAnswers

end SympyProofs.Calculus.RischExpLogFrontend
