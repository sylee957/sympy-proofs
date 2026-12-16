import SympyProofs.PIDStability.Isolation

/-!
# The inequalities of the program

`atRoot_holds` gives the meaning of an inequality at a named root, and `positiveAt_holds` says that
the inequalities of the program are conditions on the sign of the real part.
-/

namespace PIDStability
open Hex HexRealRootsTheory Polynomial

theorem RealRoot.rootIn_spec {a : RealRoot} (h : a.Named) :
    (toPolyℝ a.poly).IsRoot (rootIn a.poly a.interval) ∧
      Literal.InInterval a.interval (rootIn a.poly a.interval) := by
  have h' := h.exists
  rw [rootIn, dite_eq_left h']
  exact h'.choose_spec

theorem RealRoot.eq_rootIn {a : RealRoot} (h : a.Named) {x : ℝ} (hx : (toPolyℝ a.poly).IsRoot x)
    (hx' : Literal.InInterval a.interval x) : x = rootIn a.poly a.interval :=
  h.unique ⟨hx, hx'⟩ (RealRoot.rootIn_spec h)

theorem ratToReal_toRatPoly (p : ZPoly) : ratToReal (ZPoly.toRatPoly p) = toPolyℝ p := by
  rw [ratToReal, HexPolyZTheory.toPolynomial_toRatPoly, toPolyℝ_eq_map_toPolyℚ]

theorem ratToReal_scale (e : ℤ) (p : DensePoly ℚ) :
    ratToReal (DensePoly.scale (e : ℚ) p) = C (e : ℝ) * ratToReal p := by
  simp [ratToReal, HexPolyTheory.toPolynomial_scale]

theorem eval_ratCast (p : DensePoly ℚ) (q : ℚ) :
    ((p.eval q : ℚ) : ℝ) = (ratToReal p).eval (q : ℝ) := by
  rw [← HexPolyTheory.eval_toPolynomial, ratToReal, ← eq_ratCast (algebraMap ℚ ℝ) q,
    eval_map_algebraMap, aeval_algebraMap_apply, eq_ratCast, coe_aeval_eq_eval]

theorem Inequality.Named.scale {i : Inequality} (h : i.Named) (e : ℤ) : (i.scale e).Named := by
  cases i <;> exact h

theorem RealRoot.rational?_sound {a : RealRoot} (h : a.Named) {q : ℚ} (hq : a.rational? = some q) :
    (q : ℝ) = rootIn a.poly a.interval := by
  simp only [rational?] at hq
  split_ifs at hq with hc
  obtain ⟨hlo, hhi, hroot⟩ := hc
  rw [Option.some.injEq] at hq
  rw [hq] at hlo hhi hroot
  refine RealRoot.eq_rootIn h ?_ ⟨?_, ?_⟩
  · rw [IsRoot, ← ratToReal_toRatPoly, ← eval_ratCast, hroot, Rat.cast_zero]
  · rw [toReal_eq_cast_toRat]
    exact_mod_cast hlo
  · rw [toReal_eq_cast_toRat]
    exact_mod_cast hhi

/-- The remainder by the polynomial of a root has the same value at the root. -/
theorem eval_mod {c : ZPoly} {u : ℝ} (hu : (toPolyℝ c).eval u = 0) (p : ZPoly) :
    (ratToReal (ZPoly.toRatPoly p % ZPoly.toRatPoly c)).eval u = (toPolyℝ p).eval u := by
  rw [← ratToReal_toRatPoly] at hu
  rw [← ratToReal_toRatPoly p]
  have hdiv := congrArg (fun f : ℚ[X] => (f.map (algebraMap ℚ ℝ)).eval u)
    (EuclideanDomain.div_add_mod (HexPolyTheory.toPolynomial (ZPoly.toRatPoly p))
      (HexPolyTheory.toPolynomial (ZPoly.toRatPoly c)))
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at hdiv
  rw [ratToReal] at hu
  rw [hu, zero_mul, zero_add] at hdiv
  rw [ratToReal, HexPolyTheory.toPolynomial_mod, hdiv, ratToReal]

theorem coeff_zero_of_size_le {m : DensePoly ℚ} (h : m.size ≤ 1) (u : ℝ) :
    ((m.coeff 0 : ℚ) : ℝ) = (ratToReal m).eval u := by
  have hm : HexPolyTheory.toPolynomial m = C (m.coeff 0) := by
    ext k
    rw [HexPolyTheory.coeff_toPolynomial, coeff_C]
    split_ifs with hk
    · rw [hk]
    · exact DensePoly.coeff_eq_zero_of_size_le m (by omega)
  rw [ratToReal, hm, map_C, eval_C, eq_ratCast]

theorem rational_holds (e : ℤ) (c a b : ℚ) (ki kd : ℝ) :
    ((Inequality.rational c a b).scale e).Holds ki kd ↔ 0 < e * (c + a * ki + b * kd : ℝ) := by
  rw [Inequality.scale, Inequality.Holds]
  push_cast
  rw [show (e * c + e * a * ki + e * b * kd : ℝ) = e * (c + a * ki + b * kd) by ring]

/-- `atRoot` is the inequality between the values of the polynomials at the root. -/
theorem atRoot_holds {root : RealRoot} (h : root.Named) (c a b : ZPoly) (e : ℤ) (ki kd : ℝ) :
    ((atRoot root c a b).scale e).Holds ki kd ↔
      0 < e * ((toPolyℝ c).eval (rootIn root.poly root.interval) +
        (toPolyℝ a).eval (rootIn root.poly root.interval) * ki +
        (toPolyℝ b).eval (rootIn root.poly root.interval) * kd) := by
  have hspec := RealRoot.rootIn_spec h
  simp only [atRoot]
  split
  next q hq =>
    simp only [rational_holds, eval_ratCast, ratToReal_toRatPoly, RealRoot.rational?_sound h hq]
  next =>
    split_ifs with hsize
    · rw [rational_holds, coeff_zero_of_size_le hsize.1 (rootIn root.poly root.interval),
        coeff_zero_of_size_le hsize.2.1 (rootIn root.poly root.interval),
        coeff_zero_of_size_le hsize.2.2 (rootIn root.poly root.interval),
        eval_mod hspec.1, eval_mod hspec.1, eval_mod hspec.1]
    · have hsum (u : ℝ) (hu : (toPolyℝ root.poly).eval u = 0) :
          (ratToReal (DensePoly.scale (e : ℚ)
                (ZPoly.toRatPoly c % ZPoly.toRatPoly root.poly))).eval u
            + (ratToReal (DensePoly.scale (e : ℚ)
                (ZPoly.toRatPoly a % ZPoly.toRatPoly root.poly))).eval u * ki
            + (ratToReal (DensePoly.scale (e : ℚ)
                (ZPoly.toRatPoly b % ZPoly.toRatPoly root.poly))).eval u * kd =
          e * ((toPolyℝ c).eval u + (toPolyℝ a).eval u * ki + (toPolyℝ b).eval u * kd) := by
        simp only [ratToReal_scale, eval_mul, eval_C, eval_mod hu]
        ring
      rw [Inequality.scale, Inequality.Holds]
      constructor
      · rintro ⟨u, hmem, hu, hpos⟩
        rw [hsum u hu, RealRoot.eq_rootIn h hu hmem] at hpos
        exact hpos
      · intro hpos
        exact ⟨_, hspec.2, hspec.1, by rwa [hsum _ hspec.1]⟩

theorem atRoot_named {root : RealRoot} (h : root.Named) (c a b : ZPoly) :
    (atRoot root c a b).Named := by
  simp only [atRoot]
  split
  · trivial
  · split_ifs
    · trivial
    · exact h

/-- The real part on the imaginary axis, as a polynomial in `u = ω²`. -/
noncomputable def realPart (constant gain : ZPoly) (ki kd : ℝ) : ℝ[X] :=
  toPolyℝ constant + (C ki - C kd * X) * toPolyℝ gain

/-- The value of the real part at each kind of point. -/
noncomputable def pointValue (L : ℝ[X]) (core : ZPoly) (order : ℕ) : Point → ℝ
  | .zero => L.eval 0
  | .root I => L.eval (rootIn core I)
  | .infinity => L.coeff order

/-- The inequality of a point, with a sign, is a condition on the value of the real part there. -/
theorem positiveAt_holds (constant gain core : ZPoly) (order : ℕ) (ki kd : ℝ) {p : Point}
    (hp : ∀ I, p = .root I → RealRoot.Named ⟨core, I⟩) (e : ℤ) :
    ((positiveAt constant gain core order p).scale e).Holds ki kd ↔
      0 < e * pointValue (realPart constant gain ki kd) core order p := by
  have hpart : realPart constant gain ki kd = toPolyℝ constant + toPolyℝ gain * C ki +
      toPolyℝ (DensePoly.scale (-1) (DensePoly.shift 1 gain)) * C kd := by
    rw [realPart, toPolyℝ_scale, toPolyℝ_shift]
    push_cast
    rw [C_neg, C_1]
    ring
  rw [hpart]
  cases p with
  | zero =>
    rw [positiveAt, rational_holds, pointValue, ← coeff_zero_eq_eval_zero]
    simp only [coeff_add, coeff_mul_C, coeff_toPolyℝ, Rat.cast_intCast]
  | infinity =>
    rw [positiveAt, rational_holds, pointValue]
    simp only [coeff_add, coeff_mul_C, coeff_toPolyℝ, Rat.cast_intCast]
  | root I =>
    rw [positiveAt, atRoot_holds (hp I rfl), pointValue]
    simp only [eval_add, eval_mul, eval_C]

/-- On the intervals to the right of zero, the squarefree part of `r` names the same roots. -/
theorem named_core {r : ZPoly} (hr : toPolyℝ r ≠ 0) (H : Isolates
      (ZPoly.squareFreeCore (DensePoly.shift 1 r))
      (isolate (ZPoly.squareFreeCore (DensePoly.shift 1 r)))) {I : DyadicInterval}
    (hI : I ∈ (isolate (ZPoly.squareFreeCore (DensePoly.shift 1 r))).filter fun I => 0 ≤ I.lower) :
    RealRoot.Named ⟨ZPoly.squareFreeCore r, I⟩ ∧ rootIn (ZPoly.squareFreeCore r) I =
      rootIn (ZPoly.squareFreeCore (DensePoly.shift 1 r)) I := by
  have hroot {p : ZPoly} (hp : toPolyℝ p ≠ 0) (x : ℝ) :
      (toPolyℝ (ZPoly.squareFreeCore p)).IsRoot x ↔ (toPolyℝ p).eval x = 0 := by
    have h := aevalIff_squareFreeCore (fun h => hp (toPolyℝ_eq_zero_iff.mpr h)) x
    rwa [aeval_eq_eval_toPolyℝ, aeval_eq_eval_toPolyℝ] at h
  have hshift : toPolyℝ (DensePoly.shift 1 r) = X * toPolyℝ r := by rw [toPolyℝ_shift, pow_one]
  have hs0 : toPolyℝ (DensePoly.shift 1 r) ≠ 0 := by
    rw [hshift]
    exact mul_ne_zero X_ne_zero hr
  simp only [List.mem_filter, decide_eq_true_eq] at hI
  have hspec := H.rootIn_spec hI.1
  set x := rootIn (ZPoly.squareFreeCore (DensePoly.shift 1 r)) I
  have hx : 0 < x := by
    have h0 : 0 ≤ Dyadic.toReal I.lower := by simpa using toReal_le_toReal hI.2
    exact h0.trans_lt hspec.2.1
  have hrx : (toPolyℝ (ZPoly.squareFreeCore r)).IsRoot x := by
    have h := (hroot hs0 x).mp hspec.1
    rw [hshift, eval_mul, eval_X] at h
    exact (hroot hr x).mpr ((mul_eq_zero.mp h).resolve_left hx.ne')
  have hnamed : RealRoot.Named ⟨ZPoly.squareFreeCore r, I⟩ := by
    refine ⟨x, ⟨hrx, hspec.2⟩, fun y hy => H.eq_rootIn hI.1 ?_ hy.2⟩
    rw [hroot hs0, hshift, eval_mul, (hroot hr y).mp hy.1, mul_zero]
  exact ⟨hnamed, (RealRoot.eq_rootIn hnamed hrx hspec.2).symm⟩

theorem positiveAt_named (constant gain core : ZPoly) (order : ℕ) {p : Point}
    (hp : ∀ I, p = .root I → RealRoot.Named ⟨core, I⟩) :
    (positiveAt constant gain core order p).Named := by
  cases p with
  | zero => trivial
  | infinity => trivial
  | root I => exact atRoot_named (hp I rfl) _ _ _

end PIDStability
