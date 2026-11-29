module

public import SympyProofs.Calculus.RischExpLog.Hermite.Program
public import SympyProofs.Calculus.RischExpLog.Monomial.Proof
public import SympyProofs.Calculus.RischExpLog.Normal.Proof
public import SympyProofs.Calculus.RischExpLog.Squarefree.Proof

/-! Hermite reduction is sound: whenever `hermiteReduce` gives a result,
`f = D g + num / den + poly + special / θᵏ`, with `den` squarefree and normal and
`deg num < deg den`. Each step is an identity in `K R (nc + (n + 1))`, through `evalGen` and
`der_evalGen`.

It is complete: when every squarefree normal polynomial is coprime to its derivative, every check
passes. Yun's factors give the multiplicities of the denominator, and the factor of multiplicity
`i` divides it `i` times and is coprime to the rest. In an admissible tower the step adds no
constants, and `Normal/` gives the coprimality in the model. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Hex Polynomial

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

namespace K

theorem evalGen_neg (p : DensePoly (K R (nc + n))) : evalGen (-p) = -evalGen p :=
  stepHom_injective (by
    rw [map_neg, stepHom_evalGen, stepHom_evalGen, Bridge.toPolynomial_neg, map_neg])

theorem evalGen_scale (c : K R (nc + n)) (p : DensePoly (K R (nc + n))) :
    evalGen (DensePoly.scale c p) = lift c * evalGen p := by
  rw [← evalGen_C, ← evalGen_mul]
  exact stepHom_injective (by
    rw [stepHom_evalGen, stepHom_evalGen, Bridge.toPolynomial_scale, Bridge.toPolynomial_mul,
      Bridge.toPolynomial_C])

theorem evalGen_monomial (k : ℕ) (c : K R (nc + n)) :
    evalGen (DensePoly.monomial k c) = lift c * (gen 0 : K R (nc + (n + 1))) ^ k :=
  stepHom_injective (by
    rw [stepHom_evalGen, Bridge.toPolynomial_monomial, map_mul, map_pow, stepHom_lift,
      stepHom_gen_zero, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl)

theorem evalGen_polyPow (v : DensePoly (K R (nc + n))) (i : ℕ) :
    evalGen (polyPow v i) = evalGen v ^ i := by
  induction i with
  | zero => rw [polyPow, pow_zero, evalGen_one]
  | succ i ih => rw [polyPow, evalGen_mul, ih, pow_succ]

theorem evalGen_eq_zero {p : DensePoly (K R (nc + n))} : evalGen p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 := congrArg stepHom h
    rw [stepHom_evalGen, map_zero] at h1
    have h2 : Bridge.toPolynomial p = 0 :=
      (IsFractionRing.injective (K R (nc + n))[X] (RatFunc (K R (nc + n))))
          (h1.trans (map_zero _).symm)
    exact Bridge.toPolynomial_injective (h2.trans Bridge.toPolynomial_zero.symm)
  · rintro rfl
    exact evalGen_zero

theorem lift_natCast (j : ℕ) : lift (j : K R (nc + n)) = (j : K R (nc + (n + 1)))
    := map_natCast liftHom j

end K

/-- A check that passes by `==` gives an equality. -/
theorem eq_of_beq_poly {p q : DensePoly (K R (nc + n))} (h : (p == q) = true) : p = q :=
  beq_iff_eq.mp h

/-- The first Bézout coefficient of `solveBezout` is reduced modulo `q`. -/
theorem solveBezout_fst_degree {p q r b c : DensePoly (K R (nc + n))}
    (h : solveBezout p q r = some (b, c)) (hq : Bridge.toPolynomial q ≠ 0) :
    (Bridge.toPolynomial b).degree < (Bridge.toPolynomial q).degree := by
  unfold solveBezout at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [Bridge.toPolynomial_mod]
  exact degree_mod_lt _ hq

/-- A polynomial of size `1` is a nonzero constant. -/
theorem toPolynomial_of_size_one {p : DensePoly (K R (nc + n))} (h : p.size = 1) :
    Bridge.toPolynomial p = Polynomial.C (p.coeff 0) ∧ p.coeff 0 ≠ 0 := by
  have hne : p.coeff 0 ≠ 0 := by
    have := DensePoly.coeff_last_ne_zero_of_pos_size p (by omega)
    rwa [h] at this
  refine ⟨?_, hne⟩
  ext i
  rw [Bridge.coeff_toPolynomial, Polynomial.coeff_C]
  split_ifs with hi
  · rw [hi]
  · exact DensePoly.coeff_eq_zero_of_size_le p (by omega)

/-- The Bézout step: `u p + t q = g` for the constant gcd `g`, so `q` divides `r − b p` for
`b = u r / g mod q`. -/
theorem solveBezout_spec {p q r b c : DensePoly (K R (nc + n))}
    (h : solveBezout p q r = some (b, c)) :
    b * p + c * q = r := by
  unfold solveBezout at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := DensePoly.xgcdLeftMonic_bezout p q
  obtain ⟨hC, hne⟩ := toPolynomial_of_size_one (beq_iff_eq.mp hg)
  set g₀ := (DensePoly.xgcdLeftMonic p q).gcd.coeff 0
  set u := (DensePoly.xgcdLeftMonic p q).left
  set b := DensePoly.scale g₀⁻¹ (u * r) % q
  have hbez := congrArg Bridge.toPolynomial ht
  rw [Bridge.toPolynomial_add, Bridge.toPolynomial_mul, Bridge.toPolynomial_mul, hC] at hbez
  have hTb : Bridge.toPolynomial b =
      (C g₀⁻¹ * (Bridge.toPolynomial u * Bridge.toPolynomial r)) % Bridge.toPolynomial q := by
    rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_scale, Bridge.toPolynomial_mul]
  have hg : C g₀⁻¹ * C g₀ = (1 : (K R (nc + n))[X]) := by rw [← C_mul, inv_mul_cancel₀ hne, C_1]
  have hdvd : Bridge.toPolynomial q ∣ Bridge.toPolynomial (r - b * p) := by
    rw [Bridge.toPolynomial_sub, Bridge.toPolynomial_mul, hTb, EuclideanDomain.mod_eq_sub_mul_div]
    refine ⟨C g₀⁻¹ * Bridge.toPolynomial r * Bridge.toPolynomial t +
      C g₀⁻¹ * (Bridge.toPolynomial u * Bridge.toPolynomial r) / Bridge.toPolynomial q *
        Bridge.toPolynomial p, ?_⟩
    linear_combination (-(C g₀⁻¹ * Bridge.toPolynomial r)) * hbez - Bridge.toPolynomial r * hg
  have hspec := congrArg Bridge.toPolynomial (Bridge.field_divMod_spec (r - b * p) q)
  have hrem : Bridge.toPolynomial (DensePoly.divMod (r - b * p) q).2 = 0 := by
    change Bridge.toPolynomial ((r - b * p) % q) = 0
    rw [Bridge.toPolynomial_mod, EuclideanDomain.mod_eq_zero.mpr hdvd]
  rw [Bridge.toPolynomial_add, Bridge.toPolynomial_mul, hrem, add_zero] at hspec
  apply Bridge.toPolynomial_injective
  rw [Bridge.toPolynomial_add, Bridge.toPolynomial_mul, Bridge.toPolynomial_mul]
  change _ + Bridge.toPolynomial (DensePoly.divMod (r - b * p) q).1 * _ = _
  rw [hspec, Bridge.toPolynomial_sub, Bridge.toPolynomial_mul]
  ring

theorem coprime_spec {p q : DensePoly (K R (nc + n))} (h : coprime p q = true) :
    IsCoprime (Bridge.toPolynomial p) (Bridge.toPolynomial q) := by
  unfold coprime at h
  obtain ⟨hC, hne⟩ := toPolynomial_of_size_one (eq_of_beq h)
  refine EuclideanDomain.gcd_isUnit_iff.mp ((toPolynomial_gcdMonic_associated p q).isUnit_iff.mp ?_)
  rw [hC]
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne)

section Reduction

variable [CharZero R] (w : Fin n → K R (nc + n)) (m : Monomial (K R (nc + n)))

/-- One Hermite step: `a / (u vʲ⁺²) = D (b / vʲ⁺¹) + a' / (u vʲ⁺¹)`. -/
theorem hermiteStep_spec {u v a b a' : DensePoly (K R (nc + n))} {j : ℕ}
    (h : hermiteStep w m u v a (j + 1) = some (b, a'))
    (hu : K.evalGen u ≠ 0) (hv : K.evalGen v ≠ 0) :
    K.evalGen a / (K.evalGen u * K.evalGen v ^ (j + 2)) =
      K.der (m.tower w) (K.evalGen b / K.evalGen v ^ (j + 1)) +
        K.evalGen a' / (K.evalGen u * K.evalGen v ^ (j + 1)) := by
  unfold hermiteStep at h
  split at h
  · exact absurd h (by simp)
  · rename_i b₀ c₀ hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e := congrArg K.evalGen (solveBezout_spec hs)
    have hl : K.lift ((-((j + 1 : ℕ) : K R (nc + n)))⁻¹) =
        (-((j + 1 : ℕ) : K R (nc + (n + 1))))⁻¹ := by
      rw [← K.liftHom_apply, map_inv₀, map_neg, map_natCast]
    rw [K.evalGen_add, K.evalGen_mul, K.evalGen_mul, K.evalGen_mul, K.evalGen_scale, hl] at e
    have hj : ((j + 1 : ℕ) : K R (nc + (n + 1))) ≠ 0 := K.natCast_ne_zero (Nat.succ_ne_zero j)
    have hA : K.evalGen a = -((j + 1 : ℕ) : K R (nc + (n + 1))) *
        (K.evalGen b₀ * (K.evalGen u * K.evalGen (polyD w m v)) + K.evalGen c₀ * K.evalGen v) := by
      rw [e]
      field_simp
    have hdiv := der_div (K.derivation (m.tower w)) (K.evalGen b₀) (K.evalGen v ^ (j + 1))
    simp only [K.derivation_apply] at hdiv
    have hpow : K.der (m.tower w) (K.evalGen v ^ (j + 1)) =
        ((j + 1 : ℕ) : K R (nc + (n + 1))) * K.evalGen v ^ j * K.evalGen (polyD w m v) := by
      rw [← K.derivation_apply, Derivation.leibniz_pow, K.derivation_apply, K.der_evalGen,
        nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, mul_assoc]
    rw [hdiv, hpow, K.der_evalGen, K.evalGen_sub, K.evalGen_neg, K.evalGen_scale,
      K.evalGen_mul, K.lift_natCast, hA]
    field_simp
    ring

/-- The Hermite steps for one factor keep `D g + a / (u vʲ⁺¹)`, down to multiplicity `1`. -/
theorem hermiteInner_spec {u v : DensePoly (K R (nc + n))} (hu : K.evalGen u ≠ 0)
    (hv : K.evalGen v ≠ 0) : ∀ (j : ℕ) (g : K R (nc + (n + 1))) (a : DensePoly (K R (nc + n)))
      (g' : K R (nc + (n + 1))) (a' : DensePoly (K R (nc + n))),
      hermiteInner w m u v j g a = some (g', a') →
        K.der (m.tower w) g + K.evalGen a / (K.evalGen u * K.evalGen v ^ (j + 1)) =
          K.der (m.tower w) g' + K.evalGen a' / (K.evalGen u * K.evalGen v) := by
  intro j
  induction j with
  | zero =>
    intro g a g' a' h
    simp only [hermiteInner, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [zero_add, pow_one]
  | succ j ih =>
    intro g a g' a' h
    unfold hermiteInner at h
    split at h
    · exact absurd h (by simp)
    · rename_i b a₁ hs
      rw [hermiteStep_spec w m hs hu hv, ← add_assoc, ← K.der_add, ← ih _ _ _ _ h, K.join,
        K.evalGen_polyPow]

/-- The Hermite steps over all factors keep `D g + a / d`, with `d` nonzero. -/
theorem hermiteOuter_spec : ∀ (vs : List (DensePoly (K R (nc + n)))) (i : ℕ)
    (g : K R (nc + (n + 1)))
    (a d : DensePoly (K R (nc + n))) (g' : K R (nc + (n + 1))) (a' d' : DensePoly (K R (nc + n))),
    hermiteOuter w m vs i g a d = some (g', a', d') → K.evalGen d ≠ 0 →
      K.der (m.tower w) g + K.evalGen a / K.evalGen d =
        K.der (m.tower w) g' + K.evalGen a' / K.evalGen d' ∧ K.evalGen d' ≠ 0 := by
  intro vs
  induction vs with
  | nil =>
    intro i g a d g' a' d' h hd
    simp only [hermiteOuter, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, hd⟩
  | cons v vs ih =>
    intro i g a d g' a' d' h hd
    unfold hermiteOuter at h
    split at h
    · exact ih _ _ _ _ _ _ _ h hd
    · rename_i hi
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hi
      dsimp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i hud
        have hud : d / polyPow v i * polyPow v i = d := by simpa using hud
        split at h
        · exact absurd h (by simp)
        · rename_i g₁ a₁ hin
          have hD : K.evalGen d = K.evalGen (d / polyPow v i) * K.evalGen v ^ i := by
            rw [← K.evalGen_polyPow, ← K.evalGen_mul, hud]
          have hu : K.evalGen (d / polyPow v i) ≠ 0 := fun h0 => hd (by rw [hD, h0, zero_mul])
          have hv : K.evalGen v ≠ 0 := fun h0 => hd (by
            rw [hD, h0, zero_pow (by omega), mul_zero])
          have hi' : i - 1 + 1 = i := by omega
          have inner := hermiteInner_spec w m hu hv (i - 1) g a g₁ a₁ hin
          rw [hi'] at inner
          have hd₁ : K.evalGen (d / polyPow v i * v) ≠ 0 := by
            rw [K.evalGen_mul]
            exact mul_ne_zero hu hv
          obtain ⟨e, hd'⟩ := ih _ _ _ _ _ _ _ h hd₁
          refine ⟨?_, hd'⟩
          rw [hD, inner, ← K.evalGen_mul, e]

/-- Hermite reduction of `a / d`: `a / d = D g + a' / d'`, with `d'` nonzero. -/
theorem hermite_spec {a d a' d' : DensePoly (K R (nc + n))} {g : K R (nc + (n + 1))}
    (h : hermite w m a d = some (g, a', d')) (hd : K.evalGen d ≠ 0) :
    K.evalGen a / K.evalGen d = K.der (m.tower w) g + K.evalGen a' / K.evalGen d' ∧
      K.evalGen d' ≠ 0 := by
  obtain ⟨e, hd'⟩ := hermiteOuter_spec w m _ _ _ _ _ _ _ _ h hd
  rw [K.der_zero, zero_add] at e
  exact ⟨e, hd'⟩

omit [CharZero R] in
/-- The canonical representation: `N / D = p + s / θᵏ + c / e`, with `e` nonzero. -/
theorem canonicalRep_spec {N D : DensePoly (K R (nc + n))} {c : Canonical R (nc + n)}
    (h : canonicalRep m N D = some c) :
    K.join N D = K.evalGen c.poly + K.join c.special (DensePoly.monomial c.k 1) +
      K.join c.num c.den ∧ K.evalGen c.den ≠ 0 := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hchk
    obtain ⟨⟨hD, he⟩, hqr⟩ := hchk
    have hDe : K.evalGen D ≠ 0 := fun h0 => hD (K.evalGen_eq_zero.mp h0)
    have hE : K.evalGen (divTheta k D) * K.evalGen (DensePoly.monomial k (1 : K R (nc + n))) =
        K.evalGen D := by rw [← K.evalGen_mul, he]
    have hEne : K.evalGen (divTheta k D) ≠ 0 := fun h0 => hDe (by rw [← hE, h0, zero_mul])
    have hTne : K.evalGen (DensePoly.monomial k (1 : K R (nc + n))) ≠ 0 := fun h0 =>
      hDe (by rw [← hE, h0, mul_zero])
    have hN : K.evalGen N = K.evalGen (DensePoly.divMod N D).1 * K.evalGen D +
        K.evalGen (DensePoly.divMod N D).2 := by rw [← K.evalGen_mul, ← K.evalGen_add, hqr]
    split at h
    · rename_i hk0
      simp only [Option.some.injEq] at h
      subst h
      have hk0 : k = 0 := by simpa using hk0
      subst hk0
      refine ⟨?_, hEne⟩
      have h1 : K.evalGen (DensePoly.monomial 0 (1 : K R (nc + n))) = 1 := by
        rw [K.evalGen_monomial, pow_zero, mul_one, ← K.liftHom_apply, map_one]
      rw [h1, mul_one] at hE
      simp only [K.join]
      rw [hN, K.evalGen_zero, zero_div, add_zero, hE]
      field_simp
    · split at h
      · exact absurd h (by simp)
      · rename_i b c' hs
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, hEne⟩
        have e := congrArg K.evalGen (solveBezout_spec hs)
        rw [K.evalGen_add, K.evalGen_mul, K.evalGen_mul] at e
        simp only [K.join]
        rw [hN, ← e, ← hE]
        field_simp
        ring

end Reduction

/-- Hermite reduction is sound: `f = D g + num / den + poly + special / θᵏ`, where `den` is
nonzero, squarefree and normal, and `deg num < deg den`. -/
theorem hermiteReduce_spec [CharZero R] (w : Fin n → K R (nc + n)) (m : Monomial (K R (nc + n)))
    {f : K R (nc + (n + 1))} {r : HermiteResult R (nc + n)} (h : hermiteReduce w m f = some r) :
    f = K.der (m.tower w) r.g + K.join r.num r.den + K.evalGen r.poly +
        K.join r.special (DensePoly.monomial r.k 1) ∧
      r.den ≠ 0 ∧
      IsCoprime (Bridge.toPolynomial r.den) (Bridge.toPolynomial r.den).derivative ∧
      IsCoprime (Bridge.toPolynomial r.den) (Bridge.toPolynomial (polyD w m r.den)) ∧
      (Bridge.toPolynomial r.num).degree < (Bridge.toPolynomial r.den).degree := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · rename_i g a d hh
      split at h
      · rename_i hchk
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hd0, hqr⟩, hsimple⟩ := hchk
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        obtain ⟨hcan, hden⟩ := canonicalRep_spec m hc
        obtain ⟨hher, hd'⟩ := hermite_spec w m hh hden
        unfold isSimple at hsimple
        simp only [Bool.and_eq_true] at hsimple
        refine ⟨?_, hd0, ?_, coprime_spec hsimple.2, ?_⟩
        · have ha : K.evalGen a = K.evalGen (DensePoly.divMod a d).1 * K.evalGen d +
              K.evalGen (DensePoly.divMod a d).2 := by
            rw [← K.evalGen_mul, ← K.evalGen_add, hqr]
          conv_lhs => rw [← K.join_split f]
          rw [hcan]
          simp only [K.join] at hher ⊢
          rw [hher, ha, K.evalGen_add]
          field_simp
          ring
        · have := coprime_spec hsimple.1
          rwa [Bridge.toPolynomial_derivative] at this
        · change (Bridge.toPolynomial (a % d)).degree < _
          rw [Bridge.toPolynomial_mod]
          refine Polynomial.degree_mod_lt _ fun h0 => hd0 ?_
          exact Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm)
      · exact absurd h (by simp)

section Completeness

/-- `v` is prime to `θ` when `θ` is hyperexponential: the condition for `v` to be normal. -/
def NormalFor : Monomial (K R (nc + n)) → DensePoly (K R (nc + n)) → Prop
  | .prim _, _ => True
  | .hexp _, v => v.coeff 0 ≠ 0

theorem toPolynomial_polyPow {N : ℕ} (v : DensePoly (K R N)) (i : ℕ) :
    Bridge.toPolynomial (polyPow v i) = Bridge.toPolynomial v ^ i := by
  induction i with
  | zero => rw [polyPow, Bridge.toPolynomial_one, pow_zero]
  | succ i ih => rw [polyPow, Bridge.toPolynomial_mul, ih, pow_succ]

/-- A polynomial that is a unit has size `1`. -/
theorem size_eq_one_of_isUnit {p : DensePoly (K R (nc + n))} (h : IsUnit (Bridge.toPolynomial p)) :
    p.size = 1 := by
  have hle := size_le_one_iff.mpr (natDegree_eq_zero_of_isUnit h)
  have hpos : p.size ≠ 0 := fun h' => h.ne_zero (by
    rw [(DensePoly.size_eq_zero_iff p).mp h', Bridge.toPolynomial_zero])
  omega

/-- The gcd of `xgcdLeftMonic` has size `1` for coprime inputs: it divides both, so it is a
unit. -/
theorem xgcdLeftMonic_size_eq_one {p q : DensePoly (K R (nc + n))}
    (h : IsCoprime (Bridge.toPolynomial p) (Bridge.toPolynomial q)) :
    (DensePoly.xgcdLeftMonic p q).gcd.size = 1 :=
  size_eq_one_of_isUnit
    (h.isUnit_of_dvd' (Bridge.toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd p q).1)
      (Bridge.toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd p q).2))

/-- The Bézout identity of `xgcdLeftMonic`, with its second coefficient. -/
theorem toPolynomial_xgcdLeftMonic_bezout (p q : DensePoly (K R (nc + n))) :
    ∃ t, Bridge.toPolynomial (DensePoly.xgcdLeftMonic p q).left * Bridge.toPolynomial p +
      t * Bridge.toPolynomial q = Bridge.toPolynomial (DensePoly.xgcdLeftMonic p q).gcd := by
  obtain ⟨t, ht⟩ := DensePoly.xgcdLeftMonic_bezout p q
  exact ⟨Bridge.toPolynomial t, by
    rw [← Bridge.toPolynomial_mul, ← Bridge.toPolynomial_mul, ← Bridge.toPolynomial_add, ht]⟩

/-- `coprime` holds for coprime polynomials. -/
theorem coprime_eq_true {p q : DensePoly (K R (nc + n))}
    (h : IsCoprime (Bridge.toPolynomial p) (Bridge.toPolynomial q)) : coprime p q = true := by
  unfold coprime
  rw [size_eq_one_of_isUnit ((toPolynomial_gcdMonic_associated p q).isUnit_iff.mpr
    (EuclideanDomain.gcd_isUnit_iff.mpr h))]
  rfl

/-- `solveBezout` succeeds for coprime `p` and `q`: the gcd divides both, so it is a unit. -/
theorem solveBezout_isSome {p q : DensePoly (K R (nc + n))} (r : DensePoly (K R (nc + n)))
    (h : IsCoprime (Bridge.toPolynomial p) (Bridge.toPolynomial q)) :
    ∃ b c, solveBezout p q r = some (b, c) := by
  have hu : IsUnit (Bridge.toPolynomial (DensePoly.xgcdLeftMonic p q).gcd) :=
    h.isUnit_of_dvd' (Bridge.toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd p q).1)
      (Bridge.toPolynomial_dvd (DensePoly.xgcdLeftMonic_dvd p q).2)
  unfold solveBezout
  simp only [size_eq_one_of_isUnit hu, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl⟩

theorem coeff_divTheta (k : ℕ) (D : DensePoly (K R (nc + n))) (j : ℕ) :
    (divTheta k D).coeff j = D.coeff (k + j) := by
  unfold divTheta
  rw [DensePoly.coeff_ofCoeffs, ← DensePoly.toArray_getD]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, DensePoly.toArray_size]
  split_ifs with h
  · rfl
  · rw [Array.getElem?_eq_none (by simp; omega)]

/-- The order of `θ` in a nonzero `D`: the lowest nonzero coefficient. -/
theorem ordTheta_spec {D : DensePoly (K R (nc + n))} (hD : D ≠ 0) :
    D.coeff (ordTheta D) ≠ 0 ∧ ∀ i < ordTheta D, D.coeff i = 0 := by
  have hpos : 0 < D.size := by
    by_contra h0
    exact hD ((DensePoly.size_eq_zero_iff D).mp (by omega))
  have hlast : D.coeff (D.size - 1) ≠ 0 := DensePoly.coeff_last_ne_zero_of_pos_size D hpos
  unfold ordTheta
  cases hfind : (List.range D.size).find? (fun i => D.coeff i != 0) with
  | none =>
    rw [List.find?_range_eq_none] at hfind
    exact absurd (hfind (D.size - 1) (by omega)) (by simpa using hlast)
  | some i =>
    rw [List.find?_range_eq_some] at hfind
    obtain ⟨hi, -, hlt⟩ := hfind
    simp only [Option.getD_some]
    exact ⟨by simpa using hi, fun j hj => by simpa using hlt j hj⟩

theorem divTheta_mul_monomial {k : ℕ} {D : DensePoly (K R (nc + n))} (h : ∀ i < k, D.coeff i = 0) :
    divTheta k D * DensePoly.monomial k 1 = D := by
  apply Bridge.toPolynomial_injective
  ext i
  rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
    one_mul, coeff_mul_X_pow', Bridge.coeff_toPolynomial, Bridge.coeff_toPolynomial]
  split_ifs with hki
  · rw [coeff_divTheta, Nat.add_sub_cancel' hki]
  · exact (h i (by omega)).symm

theorem specialOrder_low (m : Monomial (K R (nc + n))) {D : DensePoly (K R (nc + n))} (hD : D ≠ 0) :
    ∀ i < specialOrder m D, D.coeff i = 0 := by
  cases m with
  | prim w => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | hexp w => exact (ordTheta_spec hD).2

/-- The normal part of a nonzero denominator is nonzero and normal. -/
theorem normalPart_spec (m : Monomial (K R (nc + n))) {D : DensePoly (K R (nc + n))} (hD : D ≠ 0) :
    Bridge.toPolynomial (divTheta (specialOrder m D) D) ≠ 0 ∧
      NormalFor m (divTheta (specialOrder m D) D) := by
  refine ⟨fun h0 => hD ?_, ?_⟩
  · rw [← divTheta_mul_monomial (specialOrder_low m hD),
      Bridge.toPolynomial_injective (h0.trans Bridge.toPolynomial_zero.symm), DensePoly.zero_mul]
  · cases m with
    | prim w => trivial
    | hexp w =>
      change (divTheta (ordTheta D) D).coeff 0 ≠ 0
      rw [coeff_divTheta, add_zero]
      exact (ordTheta_spec hD).1

/-- The canonical representation exists for a nonzero denominator, with the normal part as its
denominator. -/
theorem canonicalRep_isSome (m : Monomial (K R (nc + n))) (N : DensePoly (K R (nc + n)))
    {D : DensePoly (K R (nc + n))} (hD : D ≠ 0) :
    ∃ c, canonicalRep m N D = some c ∧ c.den = divTheta (specialOrder m D) D := by
  have he := divTheta_mul_monomial (specialOrder_low m hD)
  obtain ⟨he0, hen⟩ := normalPart_spec m hD
  unfold canonicalRep
  dsimp only
  split
  · rename_i hbad
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
    exfalso
    rcases hbad with (h | h) | h
    · exact hD h
    · exact h he
    · exact h (Bridge.field_divMod_spec N D)
  · split
    · exact ⟨_, rfl, rfl⟩
    · rename_i hk
      have hk : specialOrder m D ≠ 0 := by simpa using hk
      have hcop : IsCoprime (Bridge.toPolynomial (divTheta (specialOrder m D) D))
          (Bridge.toPolynomial (DensePoly.monomial (specialOrder m D) (1 : K R (nc + n)))) := by
        rw [Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul]
        refine IsCoprime.pow_right (IsCoprime.symm ((irreducible_X.coprime_iff_not_dvd).mpr ?_))
        rw [X_dvd_iff, Bridge.coeff_toPolynomial]
        cases m with
        | prim w => exact absurd rfl hk
        | hexp w => exact hen
      obtain ⟨b, c, hs⟩ := solveBezout_isSome (DensePoly.divMod N D).2 hcop
      rw [hs]
      exact ⟨_, rfl, rfl⟩

/-- `0` is a root of `p` exactly when its constant coefficient is `0`. -/
theorem mult_zero_eq_zero_iff {p : DensePoly (K R (nc + n))} (hp : Bridge.toPolynomial p ≠ 0) :
    mult 0 (Bridge.toPolynomial p) = 0 ↔ p.coeff 0 ≠ 0 := by
  have hmap := Polynomial.map_ne_zero (f := algebraMap (K R (nc + n))
      (AlgebraicClosure (K R (nc + n)))) hp
  have key : ((Bridge.toPolynomial p).map
      (algebraMap (K R (nc + n)) (AlgebraicClosure (K R (nc + n))))).IsRoot 0 ↔ p.coeff 0 = 0 := by
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, map_eq_zero, Bridge.coeff_toPolynomial]
  unfold mult
  rw [ne_eq, ← key, ← rootMultiplicity_pos hmap]
  omega

theorem normalFor_of_mult_le (m : Monomial (K R (nc + n))) {e v : DensePoly (K R (nc + n))}
    (hn : NormalFor m e) (he : Bridge.toPolynomial e ≠ 0) (hv : Bridge.toPolynomial v ≠ 0)
    (h : ∀ t, mult t (Bridge.toPolynomial v) ≤ mult t (Bridge.toPolynomial e)) :
    NormalFor m v := by
  cases m with
  | prim w₀ => trivial
  | hexp w₀ =>
    have he0 := (mult_zero_eq_zero_iff he).mpr hn
    exact (mult_zero_eq_zero_iff hv).mp (Nat.eq_zero_of_le_zero (he0 ▸ h 0))

variable [CharZero R] (w : Fin n → K R (nc + n)) (m : Monomial (K R (nc + n)))

omit [CharZero R] in
/-- `hermiteInner` succeeds when `u D v` and `v` are coprime. -/
theorem hermiteInner_isSome {u v : DensePoly (K R (nc + n))}
    (hcop : IsCoprime (Bridge.toPolynomial (u * polyD w m v)) (Bridge.toPolynomial v)) :
    ∀ (j : ℕ) (g : K R (nc + (n + 1))) (a : DensePoly (K R (nc + n))),
      ∃ g' a', hermiteInner w m u v j g a = some (g', a') := by
  intro j
  induction j with
  | zero => exact fun g a => ⟨g, a, rfl⟩
  | succ j ih =>
    intro g a
    obtain ⟨b, c, hs⟩ := solveBezout_isSome (DensePoly.scale (-((j + 1 : ℕ) : K R (nc + n)))⁻¹ a)
        hcop
    simp only [hermiteInner, hermiteStep, hs]
    exact ih _ _

/-- The Hermite steps over Yun's factors succeed, and leave a denominator whose roots are those of
the original one, each simple. At index `i`, the denominator `d` has the roots of multiplicity
at least `i` unchanged and the others simple. -/
theorem hermiteOuter_isSome
    (hnormal : ∀ v : DensePoly (K R (nc + n)), Bridge.toPolynomial v ≠ 0 →
      Squarefree (Bridge.toPolynomial v) → NormalFor m v →
        IsCoprime (Bridge.toPolynomial v) (Bridge.toPolynomial (polyD w m v)))
    {e : DensePoly (K R (nc + n))} (he : Bridge.toPolynomial e ≠ 0) (hen : NormalFor m e) :
    ∀ (vs : List (DensePoly (K R (nc + n)))) (i : ℕ) (g : K R (nc + (n + 1)))
        (a d : DensePoly (K R (nc + n))),
      1 ≤ i →
      (∀ j (hj : j < vs.length), Bridge.toPolynomial vs[j] ≠ 0 ∧
        ∀ t, mult t (Bridge.toPolynomial vs[j]) =
          if mult t (Bridge.toPolynomial e) = i + j then 1 else 0) →
      (∀ t, mult t (Bridge.toPolynomial e) < i + vs.length) →
      Bridge.toPolynomial d ≠ 0 →
      (∀ t, mult t (Bridge.toPolynomial d) = if i ≤ mult t (Bridge.toPolynomial e)
        then mult t (Bridge.toPolynomial e) else min (mult t (Bridge.toPolynomial e)) 1) →
      ∃ g' a' d', hermiteOuter w m vs i g a d = some (g', a', d') ∧
        Bridge.toPolynomial d' ≠ 0 ∧
        ∀ t, mult t (Bridge.toPolynomial d') = min (mult t (Bridge.toPolynomial e)) 1 := by
  intro vs
  induction vs with
  | nil =>
    intro i g a d _ _ hlen hd hdm
    refine ⟨g, a, d, rfl, hd, fun t => ?_⟩
    have := hlen t
    rw [hdm t]
    simp only [List.length_nil, add_zero] at this
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  | cons v vs ih =>
    intro i g a d hi hvs hlen hd hdm
    have hvs' : ∀ j (hj : j < vs.length), Bridge.toPolynomial vs[j] ≠ 0 ∧
        ∀ t, mult t (Bridge.toPolynomial vs[j]) =
          if mult t (Bridge.toPolynomial e) = (i + 1) + j then 1 else 0 := by
      intro j hj
      obtain ⟨h1, h2⟩ := hvs (j + 1) (by simpa using hj)
      refine ⟨by simpa using h1, fun t => ?_⟩
      have := h2 t
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have hlen' : ∀ t, mult t (Bridge.toPolynomial e) < (i + 1) + vs.length := fun t => by
      have := hlen t
      simp only [List.length_cons] at this
      omega
    obtain ⟨hv0, hvm⟩ := hvs 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hv0 hvm
    unfold hermiteOuter
    by_cases hskip : (i ≤ 1 || v.size ≤ 1) = true
    · rw [ite_eq_left hskip]
      refine ih (i + 1) g a d (by omega) hvs' hlen' hd fun t => ?_
      have hvt := hvm t
      rw [hdm t]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      by_cases hti : mult t (Bridge.toPolynomial e) = i
      · rcases hskip with hskip | hskip
        · split_ifs <;> omega
        · exfalso
          rw [mult_eq_zero_of_natDegree_eq_zero (size_le_one_iff.mp hskip), ite_eq_left hti] at hvt
          exact absurd hvt (by norm_num)
      · split_ifs <;> omega
    · rw [ite_eq_right hskip]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
      obtain ⟨hi2, -⟩ := hskip
      have hpow0 : Bridge.toPolynomial (polyPow v i) ≠ 0 := by
        rw [toPolynomial_polyPow]
        exact pow_ne_zero _ hv0
      obtain ⟨U, hU⟩ : Bridge.toPolynomial (polyPow v i) ∣ Bridge.toPolynomial d := by
        rw [toPolynomial_polyPow]
        refine (dvd_iff_mult_le (pow_ne_zero _ hv0) hd).mpr fun t => ?_
        rw [mult_pow hv0, hvm t, hdm t]
        split_ifs <;> omega
      have hTu : Bridge.toPolynomial (d / polyPow v i) = U := by
        rw [toPolynomial_div hpow0 ⟨U, hU⟩, hU, mul_div_cancel_left₀ _ hpow0]
      have hU0 : U ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hU
        exact hd hU
      have hcheck : (d / polyPow v i * polyPow v i != d) = false := by
        rw [bne_eq_false_iff_eq]
        apply Bridge.toPolynomial_injective
        rw [Bridge.toPolynomial_mul, hTu, hU, mul_comm]
      simp only [hcheck, Bool.false_eq_true, ↓reduceIte]
      have hUm : ∀ t, mult t U = mult t (Bridge.toPolynomial d) -
          i * (if mult t (Bridge.toPolynomial e) = i then 1 else 0) := by
        intro t
        have := mult_mul hpow0 hU0 t
        rw [← hU, toPolynomial_polyPow, mult_pow hv0, hvm t] at this
        omega
      have hcopu : IsCoprime U (Bridge.toPolynomial v) := by
        rw [isCoprime_iff_mult hU0 hv0]
        intro t
        rw [hUm t, hvm t, hdm t]
        split_ifs <;> omega
      have hsq : Squarefree (Bridge.toPolynomial v) :=
        (squarefree_iff_mult hv0).mpr fun t => by rw [hvm t]; split_ifs <;> omega
      have hnv : NormalFor m v := normalFor_of_mult_le m hen he hv0 fun t => by
        rw [hvm t]
        split_ifs <;> omega
      have hcop : IsCoprime (Bridge.toPolynomial (d / polyPow v i * polyD w m v))
          (Bridge.toPolynomial v) := by
        rw [Bridge.toPolynomial_mul, hTu]
        exact hcopu.mul_left (hnormal v hv0 hsq hnv).symm
      obtain ⟨g₁, a₁, hin⟩ := hermiteInner_isSome w m hcop (i - 1) g a
      simp only [hin]
      refine ih (i + 1) g₁ a₁ _ (by omega) hvs' hlen' ?_ fun t => ?_
      · rw [Bridge.toPolynomial_mul, hTu]
        exact mul_ne_zero hU0 hv0
      · rw [Bridge.toPolynomial_mul, hTu, mult_mul hU0 hv0, hUm t, hvm t, hdm t]
        split_ifs <;> omega

/-- Hermite reduction of `a / d` succeeds for a nonzero normal `d`, and leaves the squarefree
part of `d`. -/
theorem hermite_isSome
    (hnormal : ∀ v : DensePoly (K R (nc + n)), Bridge.toPolynomial v ≠ 0 →
      Squarefree (Bridge.toPolynomial v) → NormalFor m v →
        IsCoprime (Bridge.toPolynomial v) (Bridge.toPolynomial (polyD w m v)))
    (a : DensePoly (K R (nc + n))) {d : DensePoly (K R (nc + n))} (hd : Bridge.toPolynomial d ≠ 0)
    (hdn : NormalFor m d) :
    ∃ g a' d', hermite w m a d = some (g, a', d') ∧ Bridge.toPolynomial d' ≠ 0 ∧
      ∀ t, mult t (Bridge.toPolynomial d') = min (mult t (Bridge.toPolynomial d)) 1 := by
  obtain ⟨hy1, hy2⟩ := yun_spec hd
  exact hermiteOuter_isSome w m hnormal hd hdn (yun d) 1 0 a d le_rfl
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hy1 j hj
      exact ⟨h1, fun t => by rw [h2 t, add_comm j 1]⟩)
    (fun t => by have := hy2 t; omega) hd (fun t => by split_ifs <;> omega)

/-- Hermite reduction succeeds when every nonzero squarefree normal polynomial is coprime to its
derivative. -/
theorem hermiteReduce_isSome
    (hnormal : ∀ v : DensePoly (K R (nc + n)), Bridge.toPolynomial v ≠ 0 →
      Squarefree (Bridge.toPolynomial v) → NormalFor m v →
        IsCoprime (Bridge.toPolynomial v) (Bridge.toPolynomial (polyD w m v)))
    (f : K R (nc + (n + 1))) : ∃ r, hermiteReduce w m f = some r := by
  have hD : (K.split f).2 ≠ 0 := fun h0 =>
    (K.split_snd_monic f).ne_zero (by rw [h0, Bridge.toPolynomial_zero])
  obtain ⟨c, hc, hcden⟩ := canonicalRep_isSome m (K.split f).1 hD
  obtain ⟨he0, hen⟩ := normalPart_spec m hD
  rw [← hcden] at he0 hen
  obtain ⟨g, a, d, hh, hd0, hdm⟩ := hermite_isSome w m hnormal c.num he0 hen
  have hdsq : Squarefree (Bridge.toPolynomial d) :=
    (squarefree_iff_mult hd0).mpr fun t => by rw [hdm t]; exact min_le_right _ _
  have hdn : NormalFor m d := normalFor_of_mult_le m hen he0 hd0 fun t => by
    rw [hdm t]
    exact min_le_left _ _
  have hcheck : (d != 0 && (DensePoly.divMod a d).1 * d + (DensePoly.divMod a d).2 == a &&
      isSimple w m d) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨fun h0 => hd0 (by rw [h0, Bridge.toPolynomial_zero]),
      Bridge.field_divMod_spec a d⟩, ?_⟩
    unfold isSimple
    rw [Bool.and_eq_true]
    refine ⟨coprime_eq_true ?_, coprime_eq_true (hnormal d hd0 hdsq hdn)⟩
    rw [Bridge.toPolynomial_derivative]
    exact PerfectField.separable_iff_squarefree.mpr hdsq
  unfold hermiteReduce
  simp only [hc, hh, hcheck, ↓reduceIte]
  exact ⟨_, rfl⟩

omit [CharZero R] in
/-- `polyD` read in the model is the step derivation `polyDelta` of `F[θ]`. -/
theorem map_val_polyD (k : Type) [Field k] [Algebra (K R nc) k] (p : DensePoly (K R (nc + n))) :
    (Bridge.toPolynomial (polyD w m p)).map (K.val k) =
      polyDelta (modelDer fun i => K.val k (w i)) ((Bridge.toPolynomial m.deriv).map (K.val k))
        ((Bridge.toPolynomial p).map (K.val k)) := by
  rw [polyDelta_apply, polyD, Bridge.toPolynomial_add, Bridge.toPolynomial_mul,
    Bridge.toPolynomial_derivative, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.derivative_map]
  congr 1
  ext i
  rw [coeff_coeffDer, Polynomial.coeff_map, Polynomial.coeff_map,
    Bridge.coeff_toPolynomial_ofCoeffs_map _ (K.der_zero w), K.val_der]

omit [CharZero R] in
/-- The derivation of the tower in the model is the step derivation with `θ′ = m.deriv`. -/
theorem modelDer_tower (k : Type) [Field k] [Algebra (K R nc) k] :
    modelDer (fun i => K.val k (n := n + 1) (m.tower w i)) =
      stepDer (modelDer fun i => K.val k (w i))
        (algebraMap (Model k n)[X] (Model k (n + 1))
          ((Bridge.toPolynomial m.deriv).map (K.val k))) := by
  rw [Monomial.tower, modelDer_val_step, K.val_evalGen]

omit [CharZero R] in
/-- In an admissible tower the step adds no constants. -/
theorem noNewConstants_of_admissible (k : Type) [Field k] [Algebra (K R nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) :
    NoNewConstants (Model k n) (stepDer (modelDer fun i => K.val k (w i))
      (algebraMap (Model k n)[X] (Model k (n + 1))
        ((Bridge.toPolynomial m.deriv).map (K.val k)))) := by
  intro x hx
  rw [← modelDer_tower] at hx
  obtain ⟨c, rfl⟩ := hk x hx
  exact ⟨algebraMap k (Model k n) c, by
    rw [algebraMap_step, stepEmbed_C, liftModel_algebraMap_const]⟩

omit [CharZero R] in
/-- In an admissible tower the constants of the field below are `k` as well. -/
theorem constantsAre_of_admissible (k : Type) [Field k] [Algebra (K R nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i))) :
    ConstantsAre k (modelDer fun i => K.val k (w i)) := by
  intro c hc
  obtain ⟨c₀, hc₀⟩ := hk (algebraMap (Model k n)[X] (Model k (n + 1)) (C c)) (by
    rw [modelDer_tower, stepDer_C, hc, C_0, map_zero])
  refine ⟨c₀, ?_⟩
  rw [← liftModel_algebraMap_const, ← stepEmbed_C, ← algebraMap_step] at hc₀
  exact C_injective (IsFractionRing.injective (Model k n)[X] (Model k (n + 1)) hc₀)

/-- In an admissible tower, a nonzero squarefree normal polynomial is coprime to its derivative:
in the model the step adds no constants, so `Normal/` applies there, and coprimality comes back
from the model. -/
theorem coprime_polyD_of_admissible (k : Type) [Field k] [Algebra (K R nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
        (p : DensePoly (K R (nc + n)))
    (hsq : Squarefree (Bridge.toPolynomial p)) (hpn : NormalFor m p) :
    IsCoprime (Bridge.toPolynomial p) (Bridge.toPolynomial (polyD w m p)) := by
  have hmap := map_val_polyD w m k p
  have hc := noNewConstants_of_admissible w m k hk
  rw [← Polynomial.isCoprime_map (K.val k), hmap]
  have hsep : ((Bridge.toPolynomial p).map (K.val k)).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsq).map
  refine isCoprime_der_of_squarefree _ hsep.squarefree fun Q hQ hQd => ?_
  have hdeg : 0 < Q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hQ)
  cases m with
  | prim w₀ =>
    have ht : (Bridge.toPolynomial (Monomial.prim w₀).deriv).map (K.val k) = C (K.val k w₀) := by
      rw [Monomial.deriv, Bridge.toPolynomial_C, Polynomial.map_C]
    rw [ht] at hc ⊢
    exact prim_normal hc hdeg
  | hexp w₀ =>
    have ht : (Bridge.toPolynomial (Monomial.hexp w₀).deriv).map (K.val k) =
        C (K.val k w₀) * X := by
      rw [Monomial.deriv, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, pow_one]
    rw [ht] at hc ⊢
    refine hexp_normal hc hdeg fun h0 => hpn ?_
    have hX : X ∣ (Bridge.toPolynomial p).map (K.val k) := (X_dvd_iff.mpr h0).trans hQd
    rwa [X_dvd_iff, Polynomial.coeff_map, Bridge.coeff_toPolynomial, map_eq_zero] at hX

omit [CharZero R] in
/-- For a primitive `θ` the canonical representation has no special part. -/
theorem canonicalRep_k_prim {w₀ : K R (nc + n)} {N D : DensePoly (K R (nc + n))}
    {c : Canonical R (nc + n)}
    (h : canonicalRep (.prim w₀) N D = some c) : c.k = 0 := by
  unfold canonicalRep at h
  simp only [specialOrder, beq_self_eq_true, ↓reduceIte] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  rw [← h]

omit [CharZero R] in
/-- For a primitive `θ` Hermite reduction leaves no special part. -/
theorem hermiteReduce_k_prim {w₀ : K R (nc + n)} {f : K R (nc + (n + 1))}
    {r : HermiteResult R (nc + n)}
    (h : hermiteReduce w (.prim w₀) f = some r) : r.k = 0 := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        exact canonicalRep_k_prim hc
      · exact absurd h (by simp)

omit [CharZero R] in
/-- The special part of the canonical representation has degree below `k`. -/
theorem canonicalRep_special_size {N D : DensePoly (K R (nc + n))} {c : Canonical R (nc + n)}
    (h : canonicalRep m N D = some c) : c.special.size ≤ c.k := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · simp only [Option.some.injEq] at h
      rw [← h]
      simp
    · split at h
      · exact absurd h (by simp)
      · rename_i hk0 b c' hs
        simp only [Option.some.injEq] at h
        rw [← h]
        dsimp only
        have hq : Bridge.toPolynomial (DensePoly.monomial k (1 : K R (nc + n))) ≠ 0 := by
          rw [Bridge.toPolynomial_monomial]
          exact fun h0 => one_ne_zero ((monomial_eq_zero_iff (1 : K R (nc + n)) k).mp h0)
        have hdeg := solveBezout_fst_degree hs hq
        rw [Bridge.toPolynomial_monomial, degree_monomial _ one_ne_zero] at hdeg
        by_cases hb : b = 0
        · rw [hb]
          simp
        · have hb0 : Bridge.toPolynomial b ≠ 0 := toPolynomial_ne_zero.mpr hb
          have hnat := (natDegree_lt_iff_degree_lt hb0).mpr hdeg
          rw [Bridge.natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one] at hnat
          have hpos : 0 < b.size := Nat.pos_of_ne_zero fun h0 =>
            hb ((DensePoly.size_eq_zero_iff b).mp h0)
          omega

omit [CharZero R] in
/-- The normal part `c / e` of the canonical representation is a proper fraction. -/
theorem canonicalRep_num_degree {N D : DensePoly (K R (nc + n))} {c : Canonical R (nc + n)}
    (h : canonicalRep m N D = some c) :
    (Bridge.toPolynomial c.num).degree < (Bridge.toPolynomial c.den).degree := by
  unfold canonicalRep at h
  dsimp only at h
  generalize specialOrder m D = k at h
  split at h
  · exact absurd h (by simp)
  · rename_i hchk
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hchk
    obtain ⟨⟨hD, he⟩, -⟩ := hchk
    have hTD : Bridge.toPolynomial D ≠ 0 := toPolynomial_ne_zero.mpr hD
    have hT : Bridge.toPolynomial D = Bridge.toPolynomial (divTheta k D) * X ^ k := by
      conv_lhs => rw [← he]
      rw [Bridge.toPolynomial_mul, Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1,
        one_mul]
    have hr : (Bridge.toPolynomial (DensePoly.divMod N D).2).degree <
        (Bridge.toPolynomial D).degree := by
      change (Bridge.toPolynomial (N % D)).degree < _
      rw [Bridge.toPolynomial_mod]
      exact degree_mod_lt _ hTD
    have hE : Bridge.toPolynomial (divTheta k D) ≠ 0 := fun h0 => hTD (by rw [hT, h0, zero_mul])
    split at h
    · rename_i hk0
      simp only [Option.some.injEq] at h
      subst h
      have hk0 : k = 0 := by simpa using hk0
      subst hk0
      rw [hT, pow_zero, mul_one] at hr
      exact hr
    · split at h
      · exact absurd h (by simp)
      · rename_i b c' hs
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        have hq : Bridge.toPolynomial (DensePoly.monomial k (1 : K R (nc + n))) ≠ 0 := by
          rw [Bridge.toPolynomial_monomial]
          exact fun h0 => one_ne_zero ((monomial_eq_zero_iff (1 : K R (nc + n)) k).mp h0)
        have hb := solveBezout_fst_degree hs hq
        rw [Bridge.toPolynomial_monomial, degree_monomial _ one_ne_zero] at hb
        have hbez := congrArg Bridge.toPolynomial (solveBezout_spec hs)
        rw [Bridge.toPolynomial_add, Bridge.toPolynomial_mul, Bridge.toPolynomial_mul,
          Bridge.toPolynomial_monomial, ← C_mul_X_pow_eq_monomial, C_1, one_mul] at hbez
        set E := Bridge.toPolynomial (divTheta k D)
        set B := Bridge.toPolynomial b
        set Cc := Bridge.toPolynomial c'
        have hEbot : E.degree ≠ ⊥ := degree_ne_bot.mpr hE
        have hrE : (Bridge.toPolynomial (DensePoly.divMod N D).2).degree < E.degree + k := by
          rw [hT, degree_mul, degree_X_pow] at hr
          exact hr
        have hBE : (B * E).degree < E.degree + k := by
          rw [degree_mul, add_comm]
          exact WithBot.add_lt_add_left hEbot hb
        have hCX : Cc * X ^ k = Bridge.toPolynomial (DensePoly.divMod N D).2 - B * E := by
          rw [← hbez]
          ring
        by_contra hge
        replace hge := not_lt.mp hge
        have hlt : (Cc * X ^ k).degree < E.degree + k := by
          rw [hCX]
          exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hrE hBE)
        rw [degree_mul, degree_X_pow] at hlt
        exact absurd (lt_of_le_of_lt (add_le_add hge le_rfl) hlt) (lt_irrefl _)

omit [CharZero R] in
/-- The special part of Hermite reduction has degree below `k`. -/
theorem hermiteReduce_special_size {f : K R (nc + (n + 1))} {r : HermiteResult R (nc + n)}
    (h : hermiteReduce w m f = some r) : r.special.size ≤ r.k := by
  unfold hermiteReduce at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i c hc
    split at h
    · exact absurd h (by simp)
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        exact canonicalRep_special_size m hc
      · exact absurd h (by simp)

/-- In an admissible tower, Hermite reduction never fails. -/
theorem hermiteReduce_isSome_of_admissible (k : Type) [Field k] [Algebra (K R nc) k]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower w i)))
        (f : K R (nc + (n + 1))) :
    ∃ r, hermiteReduce w m f = some r :=
  hermiteReduce_isSome w m (fun p _ hsq hpn => coprime_polyD_of_admissible w m k hk p hsq hpn) f

end Completeness

end SympyProofs.Calculus.RischExpLog
