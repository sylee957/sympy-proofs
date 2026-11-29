module

public import SympyProofs.Calculus.RischExpLog.LogRecursion.Program
public import SympyProofs.Calculus.RischExpLog.LogResidue.Proof

/-! `logRelations` at a step is correct, in the model.

* **Up.** Where the residue rows hold at integers `(1, e, λ)`, `x(λ)` minus its polynomial part `κ`
  is a logarithmic derivative up to an integer multiple of `θ′/θ`, which is one itself. So `x(λ)`
  is one when `κ` plus such a multiple is one below. This gives soundness, whatever the level
  below answers.
* **Down.** An element of `F` that is a logarithmic derivative in `F(θ)` is one in `F` up to an
  integer multiple of `θ′/θ`: `D z / z` is `D l / l + e θ′/θ` plus a proper fraction. So a
  solution above meets the shape rows and the residue rows, and gives a solution below.
* **The problem below is well formed** at `log a` and `exp u`. In an admissible tower
  `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ = D y` has no normal pole, so `y` has none. The polynomial part of `D y` is
  `D y₀ + c a′/a` with `c` a constant at `log a`, as `y = y₀ + c θ`, and `D y₀` at `exp u`, for
  the coefficient `y₀` of `θ⁰`. The polynomial part of `ℓ′/ℓ` is `(lc ℓ)′/lc ℓ` plus an integer
  multiple of `θ′/θ`. So `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ` is a derivative plus `c a′/a` at `log a`,
  which limited integration below finds, and a derivative plus a constant multiple of `u′ = D u`
  at `exp u`, which the Risch equation below finds.
* **Uniqueness.** Every solution above goes down to a solution below, which the level below
  decides.
* **Directions.** When the solution above is unique, so is the one below. From two solutions
  below, a multiple of their difference that clears the denominators of both back substitutions
  gives a second solution above, unless they agree. The residue rows fix the residue unknowns,
  and the new unknown at `exp u` is unique since `θ` is a new monomial.
* **Completeness.** For a well-formed problem with a solution the reduction goes through, and the
  level below finds the solution below. At `x` the constants decide every problem. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Affine

variable {A : Type}

/-- `x + c (x′ − x)` at an index. -/
theorem getD_zipWith_aff [Ring A] {x x' : List A} (hx : x.length = x'.length) (c : A) (j : ℕ) :
    (List.zipWith (fun a b => a + c * (b - a)) x x').getD j 0 =
      x.getD j 0 + c * (x'.getD j 0 - x.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith]
  rcases lt_or_ge j x.length with hj | hj
  · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hx ▸ hj)]
    rfl
  · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (hx ▸ hj)]
    simp

/-- `Σⱼ qⱼ xⱼ` is affine in `q`. -/
theorem ratDot_aff [Field A] [CharZero A] {x x' : List ℚ} (hx : x.length = x'.length) (c : ℚ)
    (ws : List A) :
    ratDot (List.zipWith (fun a b => a + c * (b - a)) x x') ws =
      ratDot x ws + c * (ratDot x' ws - ratDot x ws) := by
  rw [ratDot_eq_sum, ratDot_eq_sum, ratDot_eq_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_zipWith_aff hx]
  push_cast
  ring

/-- `λ₀ + Σₗ μₗ Nₗ` is affine in `μ`. -/
theorem combo_aff (e : Elim) {x x' : List ℚ} (hx : x.length = x'.length) (c : ℚ) :
    e.combo (List.zipWith (fun a b => a + c * (b - a)) x x') =
      List.zipWith (fun a b => a + c * (b - a)) (e.combo x) (e.combo x') := by
  refine List.ext_getElem (by simp [combo_length]) fun j h1 h2 => ?_
  rw [List.getElem_zipWith]
  simp only [Elim.combo, List.getElem_map, List.getElem_range]
  rw [ratDot_aff hx, Rat.cast_id]
  ring

theorem map_intCast_zipWith_aff (c : ℤ) (x x' : List ℤ) :
    (List.zipWith (fun a b => a + c * (b - a)) x x').map (fun a : ℤ => (a : ℚ)) =
      List.zipWith (fun a b => a + (c : ℚ) * (b - a)) (x.map fun a : ℤ => (a : ℚ))
        (x'.map fun a : ℤ => (a : ℚ)) := by
  rw [List.map_zipWith, List.zipWith_map]
  congr 1
  funext a b
  push_cast
  ring

end Affine

section PolyPartMore

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- The polynomial part is unique. -/
theorem PolyPart.unique {x : L} {κ₁ κ₂ : F} (h₁ : PolyPart x κ₁) (h₂ : PolyPart x κ₂) :
    κ₁ = κ₂ := by
  have h := h₁.sub h₂
  rw [sub_self, ← map_zero (algebraMap F[X] L)] at h
  exact sub_eq_zero.mp (C_eq_zero.mp (PolyPart.eq_C h).symm)

omit [IsFractionRing F[X] L] in
theorem PolyPart.intCast_mul {x : L} {κ : F} (h : PolyPart x κ) (j : ℤ) :
    PolyPart ((j : L) * x) ((j : F) * κ) := by
  have h' := h.mul_C (j : F)
  rwa [C_eq_intCast, map_intCast] at h'

/-- `D a / a` for a nonzero `a` is `D (lc a) / lc a + (deg a) t₁` plus a proper fraction, for
`θ′ = t` of degree at most `1`. -/
theorem PolyPart.logDer_poly (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1) {a : F[X]}
    (ha : a ≠ 0) :
    PolyPart (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L a) / algebraMap F[X] L a)
      (D a.leadingCoeff / a.leadingCoeff + a.natDegree * t.coeff 1) := by
  obtain ⟨c, A, hc, hAm, rfl⟩ := exists_C_mul_monic ha
  have hCL : algebraMap F[X] L (C c) ≠ 0 := algebraMap_ne_zero (C_ne_zero.mpr hc)
  have hAL : algebraMap F[X] L A ≠ 0 := algebraMap_ne_zero hAm.ne_zero
  rw [leadingCoeff_mul, leadingCoeff_C, hAm.leadingCoeff, mul_one, natDegree_C_mul hc, map_mul,
    logDer_mul _ hCL hAL, stepDer_C, ← algebraMap_C_div]
  exact (PolyPart.of_C _).add (PolyPart.logDer_monic D ht hAm)

/-- A Laurent polynomial `T / θᵏ` that is `κ` plus a proper fraction has `Tₖ = κ`. -/
theorem PolyPart.coeff_of_div_X_pow {T : F[X]} {k : ℕ} {κ : F}
    (h : PolyPart (algebraMap F[X] L T / algebraMap F[X] L X ^ k) κ) : T.coeff k = κ := by
  have hm : (X ^ k : F[X]).Monic := monic_X_pow k
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have hsplit : algebraMap F[X] L T / algebraMap F[X] L X ^ k =
      algebraMap F[X] L (T /ₘ X ^ k) +
        algebraMap F[X] L (T %ₘ X ^ k) / algebraMap F[X] L (X ^ k) := by
    conv_lhs => rw [← modByMonic_add_div T (X ^ k)]
    rw [map_add, map_mul, map_pow]
    field_simp
    ring
  have hlow : PolyPart (algebraMap F[X] L (T %ₘ X ^ k) / algebraMap F[X] L (X ^ k)) (0 : F) :=
    ⟨T %ₘ X ^ k, X ^ k, hm.ne_zero, degree_modByMonic_lt T hm, by simp⟩
  rw [hsplit] at h
  have hq := PolyPart.eq_C (by simpa using h.sub hlow)
  have hT := congrArg (·.coeff k) (modByMonic_add_div T (X ^ k))
  simp only [coeff_add] at hT
  rw [hq, coeff_eq_zero_of_degree_lt (by simpa using degree_modByMonic_lt T hm), mul_comm,
    coeff_C_mul_X_pow, ite_eq_left rfl, zero_add] at hT
  exact hT.symm

/-- For `θ = exp u`, the polynomial part of `D (s / θᵏ)` is `D sₖ`. -/
theorem PolyPart.der_hexp_eq (D : Derivation ℤ F F) (w : F) {s : F[X]} {k : ℕ} {κ : F}
    (h : PolyPart (stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k)) κ) : κ = D (s.coeff k) := by
  have hX : algebraMap F[X] L X ≠ 0 := algebraMap_ne_zero X_ne_zero
  have e : stepDer D (algebraMap F[X] L (C w * X))
      (algebraMap F[X] L s / algebraMap F[X] L X ^ k) =
      algebraMap F[X] L (polyDelta D (C w * X) s - C (k * w) * s) /
        algebraMap F[X] L X ^ k := by
    rw [der_div, ← map_pow, stepDer_algebraMap_delta, stepDer_algebraMap_delta,
      polyDelta_hexp_X_pow]
    simp only [map_sub, map_mul, map_pow]
    field_simp
  rw [e] at h
  have h' := PolyPart.coeff_of_div_X_pow h
  rw [coeff_sub, coeff_polyDelta_hexp, coeff_C_mul] at h'
  rw [← h']
  ring

end PolyPartMore

section Descent

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F}

/-- A logarithmic derivative below is one above. -/
theorem IsLogDeriv.algebraMap_C (θ' : L) {y : F} (h : IsLogDeriv D y) :
    IsLogDeriv (stepDer D θ') (algebraMap F[X] L (C y)) := by
  obtain ⟨z, hz, hDz⟩ := h
  refine ⟨algebraMap F[X] L (C z), algebraMap_ne_zero (C_ne_zero.mpr hz), ?_⟩
  rw [stepDer_C, hDz, C_mul, map_mul]

/-- For a primitive `θ`, an element of `F` that is a logarithmic derivative in `F(θ)` is one in
`F`. -/
theorem isLogDeriv_of_prim {w y : F}
    (h : IsLogDeriv (stepDer D (algebraMap F[X] L (C w))) (algebraMap F[X] L (C y))) :
    IsLogDeriv D y := by
  obtain ⟨z, hz, hDz⟩ := h
  obtain ⟨l, hl, hp⟩ := exists_logDer_prim (L := L) (D := D) (w := w) z
  rw [hDz, mul_div_cancel_right₀ _ hz, ← map_sub, ← C_sub] at hp
  have h0 := C_eq_zero.mp (eq_zero_of_isProperWith hp)
  exact ⟨l, hl, by rw [sub_eq_zero.mp h0, div_mul_cancel₀ _ hl]⟩

/-- For `θ = exp u`, an element `y` of `F` that is a logarithmic derivative in `F(θ)` makes some
`y + j w` one in `F`. -/
theorem isLogDeriv_of_hexp {w y : F}
    (h : IsLogDeriv (stepDer D (algebraMap F[X] L (C w * X))) (algebraMap F[X] L (C y))) :
    ∃ j : ℤ, IsLogDeriv D (y + j * w) := by
  obtain ⟨z, hz, hDz⟩ := h
  obtain ⟨l, e, hl, hp⟩ := exists_logDer_hexp (L := L) (D := D) (w := w) z
  rw [hDz, mul_div_cancel_right₀ _ hz, ← map_sub, ← C_sub] at hp
  have h0 := C_eq_zero.mp (eq_zero_of_isProperWith hp)
  refine ⟨-e, l, hl, ?_⟩
  rw [sub_eq_zero.mp h0]
  push_cast
  field_simp
  ring

/-- `θ′ / θ = w` for `θ = exp u`. -/
theorem isLogDeriv_hexp_w (w : F) :
    IsLogDeriv (stepDer D (algebraMap F[X] L (C w * X))) (algebraMap F[X] L (C w)) :=
  ⟨algebraMap F[X] L X, algebraMap_ne_zero X_ne_zero, by rw [stepDer_X, map_mul]⟩

end Descent

section DerPoly

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]
  {D : Derivation ℤ F F} {w : F}

/-- For a primitive `θ` with no new constants, when `D q ∈ F` for a polynomial `q`, `q` is
`q₀ + c θ` with `c` a constant, so `D q = D q₀ + c w`. -/
theorem prim_delta_eq_C (hc : NoNewConstants F (stepDer D (algebraMap F[X] L (C w))))
    {q : F[X]} {κ : F} (h : polyDelta D (C w) q = C κ) :
    ∃ c : F, D c = 0 ∧ κ = D (q.coeff 0) + c * w := by
  have hcoeff : ∀ i, D (q.coeff i) + q.coeff (i + 1) * (i + 1) * w = if i = 0 then κ else 0 := by
    intro i
    rw [← coeff_polyDelta_prim, h, coeff_C]
  have hq : q.natDegree ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    set M := q.natDegree with hMdef
    have hM : q.coeff M ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hlt)
    have cM := hcoeff M
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < M + 1), ite_eq_right (by omega)]
      at cM
    have cM1 := hcoeff (M - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), ite_eq_right (by omega)] at cM1
    have hMc : ((M - 1 : ℕ) : F) + 1 = M := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hM0 : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply prim_not_der hc (-(q.coeff (M - 1)) / ((M : F) * q.coeff M))
    have hDM : D ((M : F) * q.coeff M) = 0 := by
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
      linear_combination (M : F) * cM
    rw [hMc] at cM1
    rw [Derivation.leibniz_div_const _ _ _ hDM, map_neg, smul_eq_mul]
    field_simp
    linear_combination -cM1
  refine ⟨q.coeff 1, ?_, ?_⟩
  · have c1 := hcoeff 1
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < 1 + 1), ite_eq_right one_ne_zero]
      at c1
    linear_combination c1
  · have c0 := hcoeff 0
    rw [ite_eq_left rfl] at c0
    rw [← c0]
    push_cast
    ring

end DerPoly

section Quot

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

/-- `g = Q / d` with `deg Q ≤ deg d`, in the model. -/
def QuotRel (dd : (Model k n)[X]) (g : K R (nc + (n + 1))) (Q : DensePoly (K R (nc + n))) : Prop :=
  K.val k g * algebraMap (Model k n)[X] (Model k (n + 1)) dd =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q) ∧
    (polyVal k Q).natDegree ≤ dd.natDegree

variable {k}

theorem QuotRel.zero (dd : (Model k n)[X]) : QuotRel k dd (0 : K R (nc + (n + 1))) 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_zero, zero_mul, polyVal_zero, map_zero]
  · rw [polyVal_zero, natDegree_zero]
    exact Nat.zero_le _

theorem QuotRel.add {dd : (Model k n)[X]} {g₁ g₂ : K R (nc + (n + 1))}
    {Q₁ Q₂ : DensePoly (K R (nc + n))}
    (h₁ : QuotRel k dd g₁ Q₁) (h₂ : QuotRel k dd g₂ Q₂) : QuotRel k dd (g₁ + g₂) (Q₁ + Q₂) := by
  refine ⟨?_, ?_⟩
  · rw [map_add, add_mul, h₁.1, h₂.1, polyVal_add, map_add]
  · rw [polyVal_add]
    exact (natDegree_add_le _ _).trans (max_le h₁.2 h₂.2)

theorem QuotRel.ratCast_mul {dd : (Model k n)[X]} {g : K R (nc + (n + 1))}
    {Q : DensePoly (K R (nc + n))}
    (h : QuotRel k dd g Q) (q : ℚ) :
    QuotRel k dd ((q : K R (nc + (n + 1))) * g) (DensePoly.scale (q : K R (nc + n)) Q) := by
  refine ⟨?_, ?_⟩
  · have hq : algebraMap (Model k n)[X] (Model k (n + 1)) (C (q : Model k n)) =
        (q : Model k (n + 1)) :=
      map_ratCast ((algebraMap (Model k n)[X] (Model k (n + 1))).comp C) q
    rw [map_mul, mul_assoc, h.1, polyVal_scale, map_mul, map_ratCast, map_ratCast, hq]
  · rw [polyVal_scale]
    exact natDegree_C_mul_le _ _ |>.trans h.2

theorem quotRel_ratDot {dd : (Model k n)[X]} : ∀ {ws : List (K R (nc + (n + 1)))}
    {Qs : List (DensePoly (K R (nc + n)))}, List.Forall₂ (QuotRel k dd) ws Qs → ∀ N : List ℚ,
      QuotRel k dd (ratDot N ws) (ratComb N Qs)
  | [], [], _, N => by cases N <;> simpa [ratDot, ratComb] using QuotRel.zero dd
  | w :: ws, Q :: Qs, List.Forall₂.cons hwQ h, N => by
    cases N with
    | nil => simpa [ratDot, ratComb] using QuotRel.zero dd
    | cons q N =>
      have ih := quotRel_ratDot h N
      simp only [ratDot, ratComb] at ih
      simp only [ratDot, ratComb, List.zipWith_cons_cons, List.sum_cons, List.foldr_cons]
      exact (hwQ.ratCast_mul q).add ih

/-- The substitution combines the quotients like the elements. -/
theorem forall₂_subst {dd : (Model k n)[X]} {p : LogProblem R nc (nc + (n + 1))}
    {qs : List (DensePoly (K R (nc + n)))} (h : List.Forall₂ (QuotRel k dd) (p.b :: p.ws) qs)
    (e : Elim) :
    List.Forall₂ (QuotRel k dd) ((p.subst e).b :: (p.subst e).ws) (substQuots e qs) := by
  cases h with
  | cons hb hws =>
    simp only [LogProblem.subst, substQuots]
    refine List.Forall₂.cons (hb.add (quotRel_ratDot hws e.point)) ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun N _ => quotRel_ratDot hws N

/-- The extension puts zeros among the quotients. -/
theorem forall₂_extend {dd : (Model k n)[X]} {p : LogProblem R nc (nc + (n + 1))}
    {qs : List (DensePoly (K R (nc + n)))} (h : List.Forall₂ (QuotRel k dd) (p.b :: p.ws) qs)
    (E : ℕ) :
    List.Forall₂ (QuotRel k dd) ((p.extend E).b :: (p.extend E).ws) (extendQuots E qs) := by
  cases h with
  | cons hb hws =>
    simp only [LogProblem.extend, extendQuots, List.headD_cons, List.tail_cons]
    refine List.Forall₂.cons hb ?_
    induction E with
    | zero => simpa using hws
    | succ E ih => simpa [List.replicate_succ] using List.Forall₂.cons (QuotRel.zero dd) ih

/-- `Q / d` is `Q_{deg d} / lc d` plus a proper fraction. -/
theorem polyPart_of_quotRel {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) {g : K R (nc + (n + 1))}
    {Q : DensePoly (K R (nc + n))} (h : QuotRel k (polyVal k d) g Q) :
    PolyPart (K.val k g) (K.val k (polyPartQ d Q)) := by
  have hdd := polyVal_ne_zero k hd
  have hdL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1)) hdd
  have hg : K.val k g = algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q) /
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k d) := by
    rw [← h.1, mul_div_cancel_right₀ _ hdL]
  rw [hg, polyPartQ, map_div₀, ← coeff_polyVal k, ← natDegree_polyVal k,
    ← leadingCoeff_polyVal k]
  exact PolyPart.of_div hdd h.2

theorem polyPart_intDot {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) : ∀
    {ws : List (K R (nc + (n + 1)))}
    {Qs : List (DensePoly (K R (nc + n)))}, List.Forall₂ (QuotRel k (polyVal k d)) ws Qs →
      ∀ μ : List ℤ, PolyPart (K.val k (intDot μ ws)) (K.val k (intDot μ (Qs.map (polyPartQ d))))
  | [], [], _, μ => by
    cases μ <;> simpa [intDot] using PolyPart.of_C (L := Model k (n + 1)) (0 : Model k n)
  | w :: ws, Q :: Qs, List.Forall₂.cons hwQ h, μ => by
    cases μ with
    | nil => simpa [intDot] using PolyPart.of_C (L := Model k (n + 1)) (0 : Model k n)
    | cons a μ =>
      have ih := polyPart_intDot hd h μ
      simp only [intDot] at ih
      simp only [intDot, List.zipWith_cons_cons, List.sum_cons, List.map_cons, map_add, map_mul,
        map_intCast]
      exact ((polyPart_of_quotRel hd hwQ).intCast_mul a).add ih

/-- The polynomial part of `b + Σⱼ μⱼ wⱼ` from the quotients. -/
theorem polyPart_value {d : DensePoly (K R (nc + n))} (hd : d ≠ 0)
    {p : LogProblem R nc (nc + (n + 1))}
    {qs : List (DensePoly (K R (nc + n)))} (h : List.Forall₂ (QuotRel k (polyVal k d))
        (p.b :: p.ws) qs)
    (μ : List ℤ) :
    PolyPart (K.val k (p.b + intDot μ p.ws))
      (K.val k (polyPartQ d (qs.headD 0) + intDot μ (qs.tail.map (polyPartQ d)))) := by
  cases h with
  | cons hb hws =>
    rw [map_add, map_add]
    exact (polyPart_of_quotRel hd hb).add (polyPart_intDot hd hws μ)

end Quot

section Lists

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} {Q : β → Prop}
    (hPQ : ∀ a b, P a b → Q b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, Q b
  | [], [], _, b, hb => absurd hb List.not_mem_nil
  | _ :: _, _ :: _, List.Forall₂.cons h hl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hPQ _ _ h
    · exact forall₂_mem_right hPQ hl b hb

/-- Unknowns with `w = 0` add nothing to the element. -/
theorem intDot_replicate_append (E : ℕ) (ws : List (K R (nc + n))) :
    ∀ es : List ℤ, intDot es (List.replicate E 0 ++ ws) = intDot (es.drop E) ws := by
  induction E with
  | zero => intro es; rfl
  | succ E ih =>
    intro es
    cases es with
    | nil => simp [intDot]
    | cons a es =>
      have h := ih es
      simp only [intDot] at h
      simp only [intDot, List.replicate_succ, List.cons_append, List.zipWith_cons_cons,
        List.sum_cons, mul_zero, zero_add, List.drop_succ_cons, h]

theorem intDot_append (ws ws' : List (K R (nc + n))) :
    ∀ μ : List ℤ,
      intDot μ (ws ++ ws') = intDot (μ.take ws.length) ws + intDot (μ.drop ws.length) ws' := by
  induction ws with
  | nil => intro μ; simp [intDot]
  | cons w ws ih =>
    intro μ
    cases μ with
    | nil => simp [intDot]
    | cons a μ =>
      have h := ih μ
      simp only [intDot] at h
      simp only [intDot, List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons, h]
      ring

/-- The extended problem has the same elements. -/
theorem extend_value (p : LogProblem R nc (nc + n)) (E : ℕ) (es : List ℤ) :
    (p.extend E).b + intDot es (p.extend E).ws = p.b + intDot (es.drop E) p.ws := by
  simp only [LogProblem.extend]
  rw [intDot_replicate_append]

end Lists

section Unpack

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc n : ℕ} [RationalRelations (K R nc)] (v : Fin n → K R (nc + n)) (m : Monomial (K R (nc + n)))

open Hex

/-- The steps of a reduction to the level below, with the residue rows `rows`. -/
structure LogDown.Spec (p : LogProblem R nc (nc + (n + 1))) (dn : LogDown R nc (nc + n))
    (rows : List (List (K R nc))) : Prop where
  /-- The shape rows are eliminated. -/
  shape : shapeElim m p = some dn.shape
  /-- The logarithm arguments pass their check after the shape rows. -/
  check : logArgsOk v m (p.subst dn.shape) = true
  /-- The residue rows. -/
  residue : residueRows (nc := nc) v m (stepShape m (p.b :: p.ws)).d
    (substQuots dn.shape (stepShape m (p.b :: p.ws)).quots) (p.subst dn.shape).logs = some rows
  /-- One residue unknown for each row. -/
  nres : dn.nres = rows.length
  /-- The residue rows are eliminated, with their unknowns first. -/
  elim : eliminate (qRows rows) (rows.length + (p.subst dn.shape).ws.length) = some dn.residue
  /-- The problem below: the polynomial parts. -/
  below : dn.below = ⟨polyPartQ (stepShape m (p.b :: p.ws)).d
      ((substQuots dn.residue (extendQuots rows.length
        (substQuots dn.shape (stepShape m (p.b :: p.ws)).quots))).headD 0),
    (substQuots dn.residue (extendQuots rows.length
        (substQuots dn.shape (stepShape m (p.b :: p.ws)).quots))).tail.map
      (polyPartQ (stepShape m (p.b :: p.ws)).d),
    (p.subst dn.shape).logs.map leadCoeffK,
    (((p.subst dn.shape).extend rows.length).subst dn.residue).coeffs⟩

/-- A reduction to the level below went through its steps. -/
theorem logDown_spec {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    (h : logDown v m p = some dn) :
    ∃ rows, dn.Spec v m p rows := by
  unfold logDown at h
  split at h
  · exact absurd h (by simp)
  · rename_i e₁ he₁
    dsimp only at h
    cases hc : logArgsOk v m (p.subst e₁)
    · simp [hc] at h
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      · rename_i rows hrows
        split at h
        · exact absurd h (by simp)
        · rename_i e₂ he₂
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨rows, ⟨he₁, hc, hrows, rfl, he₂, rfl⟩⟩

/-- A reduction to the level below goes through when its steps do. -/
theorem logDown_isSome {p : LogProblem R nc (nc + (n + 1))} {e₁ e₂ : Elim}
    {rows : List (List (K R nc))}
    (h₁ : shapeElim m p = some e₁) (hc : logArgsOk v m (p.subst e₁) = true)
    (hr : residueRows (nc := nc) v m (stepShape m (p.b :: p.ws)).d
      (substQuots e₁ (stepShape m (p.b :: p.ws)).quots) (p.subst e₁).logs = some rows)
    (h₂ : eliminate (qRows rows) (rows.length + (p.subst e₁).ws.length) = some e₂) :
    ∃ dn, logDown v m p = some dn := by
  unfold logDown
  simp only [h₁, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr, h₂]
  exact ⟨_, rfl⟩

omit [RationalRelations (K R nc)] in
theorem pieceResidues_length [RationalRelations (K R nc)] {d Qb : DensePoly (K R (nc + n))}
    {Qs : List (DensePoly (K R (nc + n)))} {P : DensePoly (K R (nc + n))}
        {r : K R nc × List (K R nc)}
    (h : pieceResidues (nc := nc) v m d Qb Qs P = some r) : r.2.length = Qs.length := by
  unfold pieceResidues at h
  dsimp only at h
  split_ifs at h
  split at h
  · exact absurd h (by simp)
  · rename_i γs hγs
    split at h
    · exact absurd h (by simp)
    · rename_i ss hss
      obtain ⟨ρ, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (mapM_option_forall₂ hγs).length_eq.symm

/-- Each residue row is at `(1, e, λ)`. -/
theorem residueRows_length {d : DensePoly (K R (nc + n))} {quots : List (DensePoly (K R (nc + n)))}
    {logs : List (K R (nc + (n + 1)))} {rows : List (List (K R nc))}
    (hr : residueRows (nc := nc) v m d quots logs = some rows) :
    ∀ row ∈ rows, row.length = 1 + (rows.length + quots.tail.length) := by
  unfold residueRows at hr
  dsimp only at hr
  split at hr
  · exact absurd hr (by simp)
  · rename_i rs hrs
    simp only [Option.some.injEq] at hr
    intro row hrow
    rw [← hr] at hrow ⊢
    obtain ⟨⟨i, r⟩, hir, rfl⟩ := List.mem_map.mp hrow
    have hf := mapM_option_forall₂ hrs
    have hr2 : r.2.length = quots.tail.length :=
      forall₂_mem_right (Q := fun r : K R nc × List (K R nc) => r.2.length = quots.tail.length)
        (fun P r (h : pieceResidues (nc := nc) v m d (quots.headD 0) quots.tail P = some r) =>
          pieceResidues_length v m h) hf r (List.of_mem_zip hir).2
    simp only [List.length_append, List.length_cons, List.length_map, unitRow, List.length_range,
      List.length_zip, min_self, hr2]
    omega

end Unpack

section Facts

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

/-- After the shape rows, the elements are their quotients over `d`. -/
theorem forall₂_shape {p : LogProblem R nc (nc + (n + 1))} {e : Elim}
    (he : shapeElim m p = some e) :
    List.Forall₂ (QuotRel k (polyVal k (stepShape m (p.b :: p.ws)).d))
      ((p.subst e).b :: (p.subst e).ws) (substQuots e (stepShape m (p.b :: p.ws)).quots) := by
  obtain ⟨qb, qs, hq, hqs⟩ := stepShape_quots_cons m p
  refine List.forall₂_iff_zip.mpr ⟨?_, fun {a b} hab => shapeElim_simple k m p he (a, b) hab⟩
  rw [hq]
  simp [LogProblem.subst, substQuots]

/-- After both eliminations, the elements are their quotients over `d`. -/
theorem forall₂_residue {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))} (hs : dn.Spec v m p rows) :
    List.Forall₂ (QuotRel k (polyVal k (stepShape m (p.b :: p.ws)).d))
      ((((p.subst dn.shape).extend rows.length).subst dn.residue).b ::
        (((p.subst dn.shape).extend rows.length).subst dn.residue).ws)
      (substQuots dn.residue (extendQuots rows.length
        (substQuots dn.shape (stepShape m (p.b :: p.ws)).quots))) :=
  forall₂_subst (forall₂_extend (forall₂_shape k m hs.shape) _) _

/-- The value below is the polynomial part of the value after both eliminations. -/
theorem polyPart_below {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))} (hs : dn.Spec v m p rows) (μ : List ℤ) :
    PolyPart (K.val k ((((p.subst dn.shape).extend rows.length).subst dn.residue).b +
        intDot μ (((p.subst dn.shape).extend rows.length).subst dn.residue).ws))
      (K.val k (dn.below.b + intDot μ dn.below.ws)) := by
  rw [hs.below]
  exact polyPart_value (stepShape_parts k m (p.b :: p.ws)).2.1 (forall₂_residue k v m hs) μ

omit [LawfulRationalRelations (K R nc)] in
/-- Back substitution through the residue elimination keeps the element. -/
theorem residue_back_value {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))} (hs : dn.Spec v m p rows) {μ eμ : List ℤ}
    (hb : dn.residue.back μ = some eμ) :
    (((p.subst dn.shape).extend rows.length).subst dn.residue).b +
        intDot μ (((p.subst dn.shape).extend rows.length).subst dn.residue).ws =
      (p.subst dn.shape).b + intDot (eμ.drop rows.length) (p.subst dn.shape).ws := by
  have hlen : ((p.subst dn.shape).extend rows.length).ws.length =
      rows.length + (p.subst dn.shape).ws.length := by
    simp [LogProblem.extend]
  have he : eliminate (qRows rows) ((p.subst dn.shape).extend rows.length).ws.length =
      some dn.residue := by
    rw [hlen]
    exact hs.elim
  rw [subst_back he hb, extend_value]

omit [LawfulRationalRelations (K R nc)] in
/-- Back substitution through the shape elimination keeps the element. -/
theorem shape_back_value {p : LogProblem R nc (nc + (n + 1))} {e : Elim}
    (he : shapeElim m p = some e)
    {μ ls : List ℤ} (hb : e.back μ = some ls) :
    (p.subst e).b + intDot μ (p.subst e).ws = p.b + intDot ls p.ws :=
  subst_back (rows := qRows (stepShape m (p.b :: p.ws)).rows) he hb

omit [CharZero R] [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)] in
theorem map_cast_k (xs : List ℤ) :
    (1 :: xs.map fun a : ℤ => (a : ℚ)).map (fun a : ℚ => algebraMap (K R nc) k (a : K R nc)) =
      (1 :: xs).map fun a : ℤ => (a : k) := by
  simp only [List.map_cons, List.map_map, Rat.cast_one, map_one, Int.cast_one]
  congr 1
  exact List.map_congr_left fun a _ => by simp

/-- The rows over `C` at an integer point from the rows over `ℚ`. -/
theorem rows_of_qRows {rows : List (List (K R nc))} {xs : List ℤ}
    (hlen : ∀ r ∈ rows, r.length = 1 + xs.length)
    (h : ∀ ρ ∈ qRows rows, rowValue ρ (1 :: xs.map fun a : ℤ => (a : ℚ)) = 0) :
    ∀ r ∈ rows, listDot (r.map (algebraMap (K R nc) k)) ((1 :: xs).map fun a : ℤ => (a : k)) =
      0 := by
  have h' := (qRows_iff k rows _ fun r hr => by
    rw [hlen r hr, List.length_cons, List.length_map, add_comm]).mp h
  intro r hr
  rw [← map_cast_k (R := R) (nc := nc) k]
  exact h' r hr

/-- The rows over `ℚ` at an integer point from the rows over `C`. -/
theorem qRows_of_rows {rows : List (List (K R nc))} {xs : List ℤ}
    (hlen : ∀ r ∈ rows, r.length = 1 + xs.length)
    (h : ∀ r ∈ rows, listDot (r.map (algebraMap (K R nc) k))
      ((1 :: xs).map fun a : ℤ => (a : k)) = 0) :
    ∀ ρ ∈ qRows rows, rowValue ρ (1 :: xs.map fun a : ℤ => (a : ℚ)) = 0 :=
  (qRows_iff k rows _ fun r hr => by
    rw [hlen r hr, List.length_cons, List.length_map, add_comm]).mpr fun r hr => by
      rw [map_cast_k (R := R) k]
      exact h r hr

omit [CharZero R] [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)] in
/-- The quotients after the shape rows are one for `b` and one for each `w`. -/
theorem shape_quots_tail_length (p : LogProblem R nc (nc + (n + 1))) (e : Elim) :
    (substQuots e (stepShape m (p.b :: p.ws)).quots).tail.length = (p.subst e).ws.length := by
  obtain ⟨qb, qs, hq, -⟩ := stepShape_quots_cons m p
  rw [hq]
  simp [substQuots, LogProblem.subst]

/-- The residue rows hold at a back substitution. -/
theorem residue_rows_back {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))} (hs : dn.Spec v m p rows) {μ eμ : List ℤ}
    (hμ : μ.length = dn.residue.basis.length) (hb : dn.residue.back μ = some eμ) :
    eμ.length = rows.length + (p.subst dn.shape).ws.length ∧
      ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
        ((1 :: eμ).map fun a : ℤ => (a : k)) = 0 := by
  have hc := back_some hb
  have hlen : eμ.length = rows.length + (p.subst dn.shape).ws.length := by
    have := congrArg List.length hc
    rw [List.length_map, combo_length, (eliminate_length hs.elim).1] at this
    exact this
  refine ⟨hlen, rows_of_qRows k (fun r hr => ?_) ?_⟩
  · rw [residueRows_length v m hs.residue r hr, shape_quots_tail_length m p dn.shape, hlen]
  · rw [hc]
    exact eliminate_sound hs.elim (by simpa using hμ)

omit [CharZero R] [LawfulRationalRelations (K R nc)] in
theorem below_ws_length {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))} (hs : dn.Spec v m p rows) :
    dn.below.ws.length = dn.residue.basis.length := by
  rw [hs.below]
  simp [substQuots, extendQuots]

end Facts

section Up

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
/-- `θ′ / θ` is a logarithmic derivative: `u′` for `θ = exp u`, and `0` for a primitive `θ`. -/
theorem isLogDeriv_tower_logDer :
    IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k m.logDer))) := by
  cases m with
  | prim w₀ =>
    rw [show (Monomial.prim w₀).logDer = 0 from rfl, map_zero, C_0, map_zero]
    exact isLogDeriv_zero _
  | hexp w₀ =>
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    rw [modelDer_tower v _ k]
    change IsLogDeriv (stepDer _ (algebraMap _ _ (polyVal k _))) _
    rw [e]
    exact isLogDeriv_hexp_w _

omit [CharZero R] in
/-- An element of `F` that is a logarithmic derivative at the step is, plus an integer multiple
of `θ′/θ`, one below. -/
theorem isLogDeriv_of_tower {y : Model k n}
    (h : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (algebraMap (Model k n)[X] (Model k (n + 1)) (C y))) :
    ∃ t : ℤ, IsLogDeriv (modelDer fun i => K.val k (v i)) (y + t * K.val k m.logDer) := by
  rw [modelDer_tower v m k] at h
  cases m with
  | prim w₀ =>
    have e : polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) := polyVal_C k w₀
    change IsLogDeriv (stepDer _ (algebraMap _ _ (polyVal k _))) _ at h
    rw [e] at h
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero]
    exact isLogDeriv_of_prim h
  | hexp w₀ =>
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    change IsLogDeriv (stepDer _ (algebraMap _ _ (polyVal k _))) _ at h
    rw [e] at h
    exact isLogDeriv_of_hexp h

omit [CharZero R] in
/-- `x = b + Σⱼ λⱼ wⱼ` is its quotient over `d`. -/
theorem val_eq_comboPoly {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0)
    {p : LogProblem R nc (nc + (n + 1))}
    {qs : List (DensePoly (K R (nc + n)))} (hq : List.Forall₂ (QuotRel k (polyVal k d))
        (p.b :: p.ws) qs)
    (ls : List ℤ) :
    K.val k (p.b + intDot ls p.ws) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (comboPoly k qs ls) /
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k d) := by
  have hdL := algebraMap_ne_zero (A := (Model k n)[X]) (F := Model k (n + 1))
    (polyVal_ne_zero k hd0)
  cases hq with
  | cons hb hws =>
    rw [eq_div_iff hdL, map_add, add_mul, hb.1, val_intDot_mul k (hws.imp fun _ _ h => h.1) ls,
      comboPoly, List.headD_cons, List.tail_cons, map_add]

/-- **Up.** Where the residue rows hold at integers `(1, e, λ)`, `x(λ)` is a logarithmic
derivative when its polynomial part plus an integer multiple of `θ′/θ` is one below: `x(λ)`
minus its polynomial part is one up to such a multiple. -/
theorem isLogDeriv_up [RationalRelations (K R nc)] {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0)
    (hd : Squarefree (polyVal k d)) {p : LogProblem R nc (nc + (n + 1))}
        {qs : List (DensePoly (K R (nc + n)))}
    (hq : List.Forall₂ (QuotRel k (polyVal k d)) (p.b :: p.ws) qs)
    {rows : List (List (K R nc))} (hr : residueRows (nc := nc) v m d qs p.logs = some rows)
    (es ls : List ℤ) (hes : es.length = rows.length)
    (hrows : ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
      ((1 :: es ++ ls).map fun a : ℤ => (a : k)) = 0)
    {κ : Model k n} (hκ : PolyPart (K.val k (p.b + intDot ls p.ws)) κ) (t : ℤ)
    (h : IsLogDeriv (modelDer fun i => K.val k (v i)) (κ + t * K.val k m.logDer)) :
    IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
        (K.val k (p.b + intDot ls p.ws)) := by
  have hdd := polyVal_ne_zero k hd0
  have hdeg : ∀ Q ∈ qs, (polyVal k Q).natDegree ≤ (polyVal k d).natDegree :=
    forall₂_mem_right (fun _ _ h => h.2) hq
  obtain ⟨E, hE⟩ := residueRows_sound k v m hd0 hd hr hdeg es ls hes hrows
  have hx := val_eq_comboPoly k hd0 hq ls
  have hpp := PolyPart.of_div (L := Model k (n + 1)) hdd (natDegree_comboPoly_le k ls hdeg)
  rw [← hx] at hpp
  have hκ' := hκ.unique hpp
  set κ' := (comboPoly k qs ls).coeff (polyVal k d).natDegree / (polyVal k d).leadingCoeff
  set alg := algebraMap (Model k n)[X] (Model k (n + 1))
  rw [← hx] at hE
  have e : K.val k (p.b + intDot ls p.ws) =
      (K.val k (p.b + intDot ls p.ws) - alg (C κ') +
        (E : Model k (n + 1)) * alg (C (K.val k m.logDer))) +
      alg (C (κ + t * K.val k m.logDer)) +
      ((-(E + t) : ℤ) : Model k (n + 1)) * alg (C (K.val k m.logDer)) := by
    rw [hκ']
    simp only [map_add, map_mul, map_intCast]
    push_cast
    ring
  rw [e]
  refine (hE.add ?_).add ((isLogDeriv_tower_logDer k v m).intCast_mul _)
  rw [modelDer_tower v m k]
  exact h.algebraMap_C _

/-- **Down.** Where the residue rows hold at integers `(1, e, λ)` and `x(λ)` is a logarithmic
derivative, so is its polynomial part plus an integer multiple of `θ′/θ` below. -/
theorem isLogDeriv_down [RationalRelations (K R nc)] {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0)
    (hd : Squarefree (polyVal k d)) {p : LogProblem R nc (nc + (n + 1))}
        {qs : List (DensePoly (K R (nc + n)))}
    (hq : List.Forall₂ (QuotRel k (polyVal k d)) (p.b :: p.ws) qs)
    {rows : List (List (K R nc))} (hr : residueRows (nc := nc) v m d qs p.logs = some rows)
    (es ls : List ℤ) (hes : es.length = rows.length)
    (hrows : ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
      ((1 :: es ++ ls).map fun a : ℤ => (a : k)) = 0)
    {κ : Model k n} (hκ : PolyPart (K.val k (p.b + intDot ls p.ws)) κ)
    (h : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
        (K.val k (p.b + intDot ls p.ws))) :
    ∃ t : ℤ, IsLogDeriv (modelDer fun i => K.val k (v i)) (κ + t * K.val k m.logDer) := by
  have hdd := polyVal_ne_zero k hd0
  have hdeg : ∀ Q ∈ qs, (polyVal k Q).natDegree ≤ (polyVal k d).natDegree :=
    forall₂_mem_right (fun _ _ h => h.2) hq
  obtain ⟨E, hE⟩ := residueRows_sound k v m hd0 hd hr hdeg es ls hes hrows
  have hx := val_eq_comboPoly k hd0 hq ls
  have hpp := PolyPart.of_div (L := Model k (n + 1)) hdd (natDegree_comboPoly_le k ls hdeg)
  rw [← hx] at hpp
  have hκ' := hκ.unique hpp
  set κ' := (comboPoly k qs ls).coeff (polyVal k d).natDegree / (polyVal k d).leadingCoeff
  set alg := algebraMap (Model k n)[X] (Model k (n + 1))
  rw [← hx] at hE
  have hb : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (alg (C (κ + (-E : ℤ) * K.val k m.logDer))) := by
    have e : alg (C (κ + (-E : ℤ) * K.val k m.logDer)) = K.val k (p.b + intDot ls p.ws) -
        (K.val k (p.b + intDot ls p.ws) - alg (C κ') +
          (E : Model k (n + 1)) * alg (C (K.val k m.logDer))) := by
      rw [hκ']
      simp only [map_add, map_mul, map_intCast]
      push_cast
      ring
    rw [e]
    exact h.sub hE
  obtain ⟨t, ht⟩ := isLogDeriv_of_tower k v m hb
  refine ⟨-E + t, ?_⟩
  convert ht using 1
  push_cast
  ring

end Up

section Gen

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

/-- The new unknown of the generator: one at `exp u`, none at a primitive `θ`. -/
def genTail (m : Monomial (K R (nc + n))) (t : ℤ) : List ℤ :=
  match m with
  | .prim _ => []
  | .hexp _ => [t]

theorem intDot_eq_take (ws : List (K R (nc + n))) (μ : List ℤ) :
    intDot μ ws = intDot (μ.take ws.length) ws := by
  have h := intDot_append ws [] μ
  rw [List.append_nil] at h
  rw [h]
  simp [intDot]

theorem intDot_singleton (μ : List ℤ) (w : K R (nc + n)) : intDot μ [w] = (μ.headD 0 : K R (nc + n))
    * w := by
  cases μ <;> simp [intDot]

theorem headD_drop (μ : List ℤ) (L : ℕ) : (μ.drop L).headD 0 = μ.getD L 0 := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

/-- The problem below with the generator: its value at `μ` is the value of the polynomial parts
at the first coordinates plus the new unknown times `θ′/θ`. -/
theorem withGen_spec {B : Below R nc (nc + n)} {arg : Option (K R (nc + n))}
    {q₀ q : LogProblem R nc (nc + n)}
    (h : withGen B v m arg q₀ = some q) :
    q.b = q₀.b ∧ q.ws.length = q₀.ws.length + (genTail m 0).length ∧
      ∀ μ : List ℤ, K.val k (q.b + intDot μ q.ws) =
        K.val k (q₀.b + intDot (μ.take q₀.ws.length) q₀.ws) +
          ((μ.getD q₀.ws.length 0 : ℤ) : Model k n) * K.val k m.logDer := by
  cases m with
  | hexp w =>
    simp only [withGen, Option.some.injEq] at h
    subst h
    refine ⟨rfl, by simp [genTail], fun μ => ?_⟩
    rw [intDot_append, intDot_singleton, headD_drop, ← add_assoc, map_add, map_mul, map_intCast]
    rfl
  | prim w =>
    have hbw : q.b = q₀.b ∧ q.ws = q₀.ws := by
      cases arg with
      | none =>
        simp only [withGen, Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl⟩
      | some a =>
        simp only [withGen] at h
        split at h
        · exact absurd h (by simp)
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl⟩
    obtain ⟨hb, hw⟩ := hbw
    refine ⟨hb, by simp [hw, genTail], fun μ => ?_⟩
    rw [hb, hw, show (Monomial.prim w).logDer = 0 from rfl, map_zero, mul_zero, add_zero,
      ← intDot_eq_take]

omit [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem take_append_genTail {μ : List ℤ} {L : ℕ} (hμ : μ.length = L) (t : ℤ) :
    (μ ++ genTail m t).take L = μ := by
  rw [← hμ, List.take_left]

omit [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem length_append_genTail (μ : List ℤ) (t : ℤ) :
    (μ ++ genTail m t).length = μ.length + (genTail m 0).length := by
  cases m <;> simp [genTail]

theorem getD_append_genTail {μ : List ℤ} {L : ℕ} (hμ : μ.length = L) (t : ℤ) :
    (((μ ++ genTail m t).getD L 0 : ℤ) : Model k n) * K.val k m.logDer =
      (t : Model k n) * K.val k m.logDer := by
  cases m with
  | prim w => simp [Monomial.logDer]
  | hexp w =>
    subst hμ
    simp [genTail, List.getD_eq_getElem?_getD]

end Gen

section Sound

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

/-- **Soundness.** An answer of `logRelations` at a step makes `b + Σⱼ λⱼ wⱼ` a logarithmic
derivative when the answers below are sound: the residue rows hold at the back substitution, and
the polynomial part plus the new unknown times `θ′/θ` is a logarithmic derivative below. -/
theorem logRelationsStep_sound {B : Below R nc (nc + n)} (hB : B.Spec k v)
    {arg : Option (K R (nc + n))}
    {p : LogProblem R nc (nc + (n + 1))} {ls : List ℤ} (h : logRelationsStep B v m arg p
        = some ls) :
    ls.length = p.ws.length ∧
      IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ls) := by
  unfold logRelationsStep at h
  split at h
  · exact absurd h (by simp)
  rename_i dn hdn
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  split at h
  · exact absurd h (by simp)
  rename_i μ hμ
  obtain ⟨rows, hs⟩ := logDown_spec v m hdn
  obtain ⟨hμl, hμd⟩ := hB.logRelations_sound hμ
  obtain ⟨-, hql, hqv⟩ := withGen_spec k v m hq
  unfold LogDown.back at h
  split at h
  · exact absurd h (by simp)
  rename_i eμ heμ
  rw [hs.nres] at h
  have hL := below_ws_length v m hs
  have hμ₂ : (μ.take dn.below.ws.length).length = dn.residue.basis.length := by
    rw [List.length_take, hμl, hql, hL]
    omega
  obtain ⟨hlen, hrows⟩ := residue_rows_back k v m hs hμ₂ heμ
  have hpp := polyPart_below k v m hs (μ.take dn.below.ws.length)
  rw [residue_back_value v m hs heμ] at hpp
  rw [LogProblem.value_eq, hqv μ] at hμd
  have hup := isLogDeriv_up k v m (stepShape_parts k m (p.b :: p.ws)).2.1
    (squarefree_polyVal_stepShape_d k m _) (forall₂_shape k m hs.shape) hs.residue
    (eμ.take rows.length) (eμ.drop rows.length) (by rw [List.length_take]; omega)
    (by rw [List.cons_append, List.take_append_drop]; exact hrows) hpp _ hμd
  rw [shape_back_value m hs.shape h] at hup
  refine ⟨?_, by rw [LogProblem.value_eq]; exact hup⟩
  have := congrArg List.length (back_some h)
  rw [List.length_map, combo_length,
    (eliminate_length (rows := qRows (stepShape m (p.b :: p.ws)).rows) hs.shape).1] at this
  exact this

end Sound

section LogCombo

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ}

theorem logCombo_cons (v : Fin n → K R (nc + n)) (c : K R nc) (cs : List (K R nc))
    (ℓ : K R (nc + n))
    (ls : List (K R (nc + n))) :
    logCombo v (c :: cs) (ℓ :: ls) = K.ofBase (nc + n) c * (K.der v ℓ / ℓ) + logCombo v cs ls := by
  simp [logCombo]

theorem K.ofBase_zero (n : ℕ) : K.ofBase (nc + n) (0 : K R nc) = 0 := by
  rw [← K.ofBaseHom_apply, map_zero]

theorem logCombo_replicate_zero (v : Fin n → K R (nc + n)) :
    ∀ (L : ℕ) (ls : List (K R (nc + n))), logCombo v (List.replicate L (0 : K R nc)) ls = 0
  | 0, _ => by simp [logCombo]
  | L + 1, [] => by simp [logCombo]
  | L + 1, ℓ :: ls => by
    rw [List.replicate_succ, logCombo_cons, logCombo_replicate_zero v L ls, K.ofBase_zero, zero_mul,
      add_zero]

theorem logCombo_append_single (v : Fin n → K R (nc + n)) :
    ∀ {cs : List (K R nc)} {ls : List (K R (nc + n))}, cs.length = ls.length → ∀ (c : K R nc)
        (ℓ : K R (nc + n)),
      logCombo v (cs ++ [c]) (ls ++ [ℓ]) = logCombo v cs ls + K.ofBase (nc + n) c * (K.der v ℓ / ℓ)
  | [], [], _, c, ℓ => by simp [logCombo]
  | c' :: cs, ℓ' :: ls, h, c, ℓ => by
    rw [List.cons_append, List.cons_append, logCombo_cons, logCombo_cons,
      logCombo_append_single v (by simpa using h) c ℓ]
    ring

theorem getD_replicate_append_lt {α : Type} {a d : α} {E j : ℕ} (l : List α) (h : j < E) :
    (List.replicate E a ++ l).getD j d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
    List.getElem?_replicate, ite_eq_left h]
  rfl

theorem getD_replicate_append_ge {α : Type} {a d : α} {E j : ℕ} (l : List α) (h : E ≤ j) :
    (List.replicate E a ++ l).getD j d = l.getD (j - E) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simpa using h), List.length_replicate]

/-- The extension of a well-formed problem is well formed: its new `w` are `0`. -/
theorem LogProblem.WellFormed.extend {v : Fin n → K R (nc + n)} {p : LogProblem R nc (nc + n)}
    (hp : p.WellFormed v)
    (E : ℕ) : (p.extend E).WellFormed v where
  length_coeffs := by simp [LogProblem.extend, hp.length_coeffs]
  length_row c hc := by
    simp only [LogProblem.extend, List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨-, rfl⟩ | hc
    · simp [LogProblem.extend]
    · exact hp.length_row c hc
  logs_ne_zero := hp.logs_ne_zero
  derivative j hj := by
    simp only [LogProblem.extend, List.length_append, List.length_replicate] at hj ⊢
    by_cases hjE : j < E
    · refine ⟨0, ?_⟩
      rw [getD_replicate_append_lt _ hjE, getD_replicate_append_lt _ hjE, K.der_zero, zero_add,
        logCombo_replicate_zero]
    · obtain ⟨u, hu⟩ := hp.derivative (j - E) (by omega)
      refine ⟨u, ?_⟩
      rw [getD_replicate_append_ge _ (by omega), getD_replicate_append_ge _ (by omega)]
      exact hu

theorem forall₂_mem_left {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | [], [], _, a, ha => absurd ha List.not_mem_nil
  | _ :: _, b :: _, List.Forall₂.cons h hl, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_mem_left hl a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- A nonzero `ℓ` has a nonzero numerator. -/
theorem split_fst_ne_zero {ℓ : K R (nc + (n + 1))} (hℓ : ℓ ≠ 0) : (K.split ℓ).1 ≠ 0 := by
  intro h0
  apply hℓ
  apply K.val_injective (K R nc)
  rw [val_eq_split, h0, polyVal_zero, map_zero, zero_div, map_zero]

/-- A nonzero `ℓ` has a nonzero leading coefficient. -/
theorem leadCoeffK_ne_zero {ℓ : K R (nc + (n + 1))} (hℓ : ℓ ≠ 0) : leadCoeffK ℓ ≠ 0 := by
  unfold leadCoeffK
  rw [← Bridge.leadingCoeff_toPolynomial]
  exact leadingCoeff_ne_zero.mpr (toPolynomial_ne_zero.mpr (split_fst_ne_zero hℓ))

end LogCombo

section Down

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

/-- In an admissible tower the residue rows exist and hold at a solution after the shape rows. -/
theorem residueRows_at_solution (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {e : Elim} (he : shapeElim m p = some e)
    (hc : logArgsOk v m (p.subst e) = true) {μ : List ℤ}
    (hsol : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
        ((p.subst e).value k μ)) :
    ∃ rows, residueRows (nc := nc) v m (stepShape m (p.b :: p.ws)).d
        (substQuots e (stepShape m (p.b :: p.ws)).quots) (p.subst e).logs = some rows ∧
      ∃ es : List ℤ, es.length = rows.length ∧ ∀ row ∈ rows,
        listDot (row.map (algebraMap (K R nc) k)) ((1 :: es ++ μ).map fun a : ℤ => (a : k)) = 0 :=
  residueRows_complete k v m hk (stepShape_parts k m _).2.1 (squarefree_stepShape_d m _)
    (normalFor_stepShape_d m _) (p.subst e) ((forall₂_shape k m he).imp fun _ _ h => h.1)
    (logArgsOk_spec k v m _ hc).1 (integralAt_of_logArgsOk k v m _ hc) hsol

/-- **Down.** At a solution of the problem, the back substitution of some integral `μ` gives it,
and the value below at `μ` plus a multiple of `θ′/θ` is a logarithmic derivative. -/
theorem exists_below (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) {ms : List ℤ} (hms : ms.length = p.ws.length)
    (hsol : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ms)) :
    ∃ μ eμ : List ℤ, μ.length = dn.residue.basis.length ∧ dn.residue.back μ = some eμ ∧
      dn.shape.back (eμ.drop rows.length) = some ms ∧ ∃ t : ℤ,
        IsLogDeriv (modelDer fun i => K.val k (v i))
          (K.val k (dn.below.b + intDot μ dn.below.ws) + t * K.val k m.logDer) := by
  obtain ⟨μ₁, hμ₁l, hb₁, hv₁⟩ := elim_solution (rows := qRows (stepShape m (p.b :: p.ws)).rows)
    hs.shape hms (shapeRows_of_isLogDeriv k v m p hms hsol)
  have hsol₁ : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      ((p.subst dn.shape).value k μ₁) := by
    rw [LogProblem.value_eq, hv₁, ← LogProblem.value_eq]
    exact hsol
  obtain ⟨rows', hr', es, hes, hres⟩ := residueRows_at_solution k v m hk hs.shape hs.check hsol₁
  rw [hs.residue, Option.some.injEq] at hr'
  subst hr'
  have hμ₁ : μ₁.length = (p.subst dn.shape).ws.length := by
    rw [hμ₁l]
    simp [LogProblem.subst]
  have hext : ((p.subst dn.shape).extend rows.length).ws.length =
      rows.length + (p.subst dn.shape).ws.length := by
    simp [LogProblem.extend]
  have he₂ : eliminate (qRows rows) ((p.subst dn.shape).extend rows.length).ws.length =
      some dn.residue := by
    rw [hext]
    exact hs.elim
  have hq₂ : ∀ ρ ∈ qRows rows, rowValue ρ (1 :: (es ++ μ₁).map fun a : ℤ => (a : ℚ)) = 0 :=
    qRows_of_rows k (fun r hr => by
      rw [residueRows_length v m hs.residue r hr, shape_quots_tail_length m p dn.shape,
        List.length_append, hes, hμ₁]) (by rw [← List.cons_append]; exact hres)
  obtain ⟨μ₂, hμ₂l, hb₂, hv₂⟩ := elim_solution he₂ (by rw [hext, List.length_append, hes, hμ₁]) hq₂
  refine ⟨μ₂, es ++ μ₁, hμ₂l, hb₂, by rw [List.drop_left' hes]; exact hb₁, ?_⟩
  have hpp := polyPart_below k v m hs μ₂
  rw [hv₂, extend_value, List.drop_left' hes] at hpp
  exact isLogDeriv_down k v m (stepShape_parts k m _).2.1 (squarefree_polyVal_stepShape_d k m _)
    (forall₂_shape k m hs.shape) hs.residue es μ₁ hes hres hpp
    (by rw [← LogProblem.value_eq]; exact hsol₁)

end Down

section BelowWF

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
/-- When the constants of the model are `k`, a constant of `K R (nc + n)` is one of `C`, and
`constValue` finds it. -/
theorem constValue_of_der (hk0 : ConstantsAre k (modelDer fun i => K.val k (v i)))
    {c : K R (nc + n)}
    (hc : K.der v c = 0) : ∃ c₀, constValue (nc := nc) c = some c₀ := by
  obtain ⟨κ, hκ⟩ := hk0 (K.val k c) (by rw [← K.val_der, hc, map_zero])
  cases h : constValue (nc := nc) c with
  | some c₀ => exact ⟨c₀, rfl⟩
  | none =>
    exfalso
    unfold constValue at h
    split at h
    · exact absurd h (by simp)
    · rename_i hsr
      have hrows := (constRows_spec k n [c, 1] [1, -κ] rfl).mp (by
        simp [listDot, hκ])
      obtain ⟨row, hrow, hne⟩ := solveRows_none k hsr (by simp) [1, -κ] rfl (by
        intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        obtain rfl : i = 0 := by omega
        simp)
      exact hne (hrows row hrow)

omit [CharZero R] in
/-- `ℓ′/ℓ` is `(lc ℓ)′/lc ℓ + j θ′/θ` plus a proper fraction, for the leading coefficient `lc ℓ`
of `ℓ` in `θ` and an integer `j`. -/
theorem polyPart_logDer_val {ℓ : K R (nc + (n + 1))} (hℓ : ℓ ≠ 0) :
    ∃ j : ℤ, PolyPart (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k ℓ)
        / K.val k ℓ)
      (modelDer (fun i => K.val k (v i)) (K.val k (leadCoeffK ℓ)) / K.val k (leadCoeffK ℓ) +
        j * K.val k m.logDer) := by
  set alg := algebraMap (Model k n)[X] (Model k (n + 1))
  have hN0 : polyVal k (K.split ℓ).1 ≠ 0 := polyVal_ne_zero k (split_fst_ne_zero hℓ)
  have hDm : (polyVal k (K.split ℓ).2).Monic := (K.split_snd_monic ℓ).map _
  have hNL : alg (polyVal k (K.split ℓ).1) ≠ 0 := algebraMap_ne_zero hN0
  have hDL : alg (polyVal k (K.split ℓ).2) ≠ 0 := algebraMap_ne_zero hDm.ne_zero
  have ht := natDegree_polyVal_deriv_le k m
  have htow : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) =
      stepDer (modelDer fun i => K.val k (v i)) (alg (polyVal k m.deriv)) := modelDer_tower v m k
  have h := (PolyPart.logDer_poly (L := Model k (n + 1)) (modelDer fun i => K.val k (v i)) ht
    hN0).sub (PolyPart.logDer_monic (L := Model k (n + 1)) (modelDer fun i => K.val k (v i)) ht
    hDm)
  rw [← logDer_div _ hNL hDL, ← val_eq_split k ℓ, ← htow, leadingCoeff_polyVal,
    coeff_one_polyVal_deriv] at h
  refine ⟨((polyVal k (K.split ℓ).1).natDegree : ℤ) - (polyVal k (K.split ℓ).2).natDegree, ?_⟩
  unfold leadCoeffK
  convert h using 1
  push_cast
  ring

omit [CharZero R] in
theorem val_ofBase_succ (c : K R nc) :
    K.val k (K.ofBase (nc + (n + 1)) c) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k (K.ofBase (nc + n) c))) := by
  rw [K.val_ofBase, K.val_ofBase, algebraMap_const]

omit [CharZero R] in
/-- `Σₖ cₖ ℓₖ′/ℓₖ` is `Σₖ cₖ (lc ℓₖ)′/lc ℓₖ + S θ′/θ` plus a proper fraction, for a constant
`S`. -/
theorem polyPart_logCombo : ∀ (cs : List (K R nc)) (ls : List (K R (nc + (n + 1)))),
    (∀ ℓ ∈ ls, ℓ ≠ 0) →
    ∃ S : Model k n, modelDer (fun i => K.val k (v i)) S = 0 ∧
      PolyPart (K.val k (n := n + 1) (logCombo (m.tower v) cs ls))
        (K.val k (logCombo v cs (ls.map leadCoeffK)) + S * K.val k m.logDer)
  | [], ls, _ => ⟨0, map_zero _, by
      simpa [logCombo] using PolyPart.of_C (L := Model k (n + 1)) (0 : Model k n)⟩
  | c :: cs, [], _ => ⟨0, map_zero _, by
      simpa [logCombo] using PolyPart.of_C (L := Model k (n + 1)) (0 : Model k n)⟩
  | c :: cs, ℓ :: ls, hl => by
    obtain ⟨S, hS, hpp⟩ := polyPart_logCombo cs ls fun x hx => hl x (List.mem_cons_of_mem ℓ hx)
    obtain ⟨j, hj⟩ := polyPart_logDer_val k v m (hl ℓ List.mem_cons_self)
    refine ⟨K.val k (K.ofBase (nc + n) c) * j + S, ?_, ?_⟩
    · rw [map_add, Derivation.leibniz, Derivation.map_intCast, ← K.val_der, K.der_ofBase,
        map_zero, smul_zero, smul_zero, zero_add, hS, add_zero]
    · rw [List.map_cons, logCombo_cons, logCombo_cons, map_add, map_add, map_mul, map_mul,
        val_ofBase_succ, map_div₀, map_div₀, K.val_der, K.val_der]
      have h' := (hj.mul_C (K.val k (K.ofBase (nc + n) c))).add hpp
      convert h' using 1
      ring

end BelowWF

section BelowDer

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

/-- **The problem below.** In an admissible tower, after both eliminations of a well-formed
problem, the polynomial part `κⱼ` of each `wⱼ` has `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ = D y + c w₀` in
the model, for the leading coefficients `lc ℓₖ` and a constant `c`, where `θ′ = w₀` or
`θ′ = w₀ θ`: `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ = D z` has no normal pole, so `z` has none, and the polynomial
part of `D z` is `D z₀ + c w₀` for a primitive `θ` and `D z₀` for `θ = exp u`. -/
theorem below_derivative (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) {w₀ : K R (nc + n)}
    (hw₀ : m = .prim w₀ ∨ m = .hexp w₀) {j : ℕ} (hj : j < dn.below.ws.length) :
    ∃ y c : Model k n, modelDer (fun i => K.val k (v i)) c = 0 ∧
      K.val k (dn.below.ws.getD j 0 - logCombo v (dn.below.coeffs.getD j []) dn.below.logs) =
        modelDer (fun i => K.val k (v i)) y + c * K.val k w₀ := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  set p₂ := ((p.subst dn.shape).extend rows.length).subst dn.residue with hp₂def
  have hp₂ : p₂.WellFormed (m.tower v) :=
    ((hp.subst dn.shape).extend rows.length).subst dn.residue
  have hd0 := (stepShape_parts k m (p.b :: p.ws)).2.1
  have hdsq := squarefree_polyVal_stepShape_d k m (p.b :: p.ws)
  have hF := forall₂_residue k v m hs
  obtain ⟨Q₀, Qs, -, hQs, hL⟩ := List.forall₂_cons_left_iff.mp hF
  have hws : dn.below.ws = Qs.map (polyPartQ (stepShape m (p.b :: p.ws)).d) := by
    rw [hs.below]
    dsimp only
    rw [hL]
    rfl
  have hj₂ : j < p₂.ws.length := by
    rw [hQs.length_eq, ← List.length_map (polyPartQ (stepShape m (p.b :: p.ws)).d), ← hws]
    exact hj
  have hκ := polyPart_of_quotRel hd0 (forall₂_getD (a := 0) (b := 0) hQs j hj₂)
  have hκj : dn.below.ws.getD j 0 = polyPartQ (stepShape m (p.b :: p.ws)).d (Qs.getD j 0) := by
    rw [hws, getD_map_of_zero _ 0 _ (by simp [polyPartQ])]
  obtain ⟨U, hU⟩ := hp₂.derivative j hj₂
  obtain ⟨S, hS, hpl⟩ := polyPart_logCombo k v m (p₂.coeffs.getD j []) p₂.logs hp₂.logs_ne_zero
  have hY : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k U) =
      K.val k (p₂.ws.getD j 0 - logCombo (m.tower v) (p₂.coeffs.getD j []) p₂.logs) := by
    rw [← K.val_der, ← hU, add_sub_cancel_right]
  have hYp : PolyPart (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k U))
      (K.val k (polyPartQ (stepShape m (p.b :: p.ws)).d (Qs.getD j 0)) -
        (K.val k (logCombo v (p₂.coeffs.getD j []) (p₂.logs.map leadCoeffK)) +
          S * K.val k m.logDer)) := by
    rw [hY, map_sub]
    exact hκ.sub hpl
  have hchk₂ : logArgsOk v m p₂ = true :=
    logArgsOk_of_wellFormed k v m hk p₂ hp₂ fun w hw P hP _ => by
    obtain ⟨Q, -, hQw⟩ := forall₂_mem_left hF w (List.mem_cons_of_mem _ hw)
    exact integralAt_mul_of_mul_eq hdsq hQw.1 hP
  have hnp := integralAt_of_logArgsOk k v m p₂ hchk₂ j hj₂
  have hD := modelDer_tower_algebraMap k v m
  have hUint : ∀ P : (Model k n)[X], Irreducible P →
      ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P →
        IntegralAt P (K.val k U) := by
    intro P hP hn
    have h1 : IntegralAt P (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
        (K.val k U)) := by
      rw [hY]
      exact hnp P hP hn
    exact integralAt_of_mul_der hD hP hn ((integralAt_algebraMap hP.prime P).mul hP.prime h1)
  have hcs : dn.below.coeffs = p₂.coeffs := by
    rw [hs.below]
  have hlg : dn.below.logs = p₂.logs.map leadCoeffK := by
    rw [hs.below]
    rfl
  rw [hκj, hcs, hlg, map_sub]
  rcases hw₀ with rfl | rfl
  · have hc := noNewConstants_of_admissible v (.prim w₀) k hk
    have e : polyVal k (Monomial.prim w₀).deriv = C (K.val k w₀) := polyVal_C k w₀
    change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
    rw [e] at hc
    obtain ⟨q', hq'⟩ := exists_eq_algebraMap (L := Model k (n + 1)) fun P hP => hUint P hP (by
      rw [e]
      exact prim_normal hc (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP)))
    rw [hq', hD, e] at hYp
    obtain ⟨c, hc0, hcκ⟩ := prim_delta_eq_C hc (PolyPart.eq_C hYp)
    refine ⟨q'.coeff 0, c, hc0, ?_⟩
    have h0 : K.val k (Monomial.prim w₀).logDer = 0 := by
      rw [show (Monomial.prim w₀).logDer = 0 from rfl, map_zero]
    rw [h0, mul_zero, add_zero] at hcκ
    exact hcκ
  · have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
    rw [e] at hc
    obtain ⟨s', k', hsk⟩ := exists_eq_div_X_pow (L := Model k (n + 1)) fun P hP hX =>
      hUint P hP (by
        rw [e]
        exact hexp_normal hc (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP))
          fun h0 => hX (X_dvd_iff.mpr h0))
    rw [hsk, modelDer_tower v _ k] at hYp
    change PolyPart (stepDer _ (algebraMap _ _ (polyVal k _)) _) _ at hYp
    rw [e] at hYp
    have h' := PolyPart.der_hexp_eq _ _ hYp
    refine ⟨s'.coeff k', S, hS, ?_⟩
    rw [← h']
    change _ = _ - (_ + S * K.val k w₀) + S * K.val k w₀
    ring

end BelowDer

section Exact

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))

/-- `logRelations` of a level decides every problem, well formed or not, as at the constants. -/
def Below.LogExact (B : Below R nc (nc + n)) : Prop :=
  ∀ (p : LogProblem R nc (nc + n)) (ls : List ℤ), B.logRelations p = some ls ↔
    ls.length = p.ws.length ∧ IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ls) ∧
      ∀ ms : List ℤ, ms.length = p.ws.length →
        IsLogDeriv (modelDer fun i => K.val k (v i)) (p.value k ms) → ms = ls

/-- The constants decide every problem. -/
theorem Below.base_logExact [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (w : Fin 0 → K R nc) : (Below.base : Below R nc nc).LogExact k w := by
  intro p ls
  change logRelationsBase p = some ls ↔ _
  rw [logRelationsBase_iff]
  constructor
  · rintro ⟨hl, hs, hu⟩
    exact ⟨hl, (isLogDeriv_value_height_zero k w p ls).mpr hs, fun ms hms h =>
      hu ms hms ((isLogDeriv_value_height_zero k w p ms).mp h)⟩
  · rintro ⟨hl, hs, hu⟩
    exact ⟨hl, (isLogDeriv_value_height_zero k w p ls).mp hs, fun ms hms h =>
      hu ms hms ((isLogDeriv_value_height_zero k w p ms).mpr h)⟩

/-- What `logRelations` at a step needs of its generator: `θ = exp u`; `θ = log a`, with
`arg = some a`; or a primitive `θ`, with `arg = none`, over a level that decides every problem,
as the constants do for `x`. -/
def LogGen (B : Below R nc (nc + n)) (m : Monomial (K R (nc + n))) (arg : Option (K R (nc + n)))
    : Prop :=
  match m, arg with
  | .hexp w₀, _ => ∃ u, K.der v u = w₀
  | .prim w₀, some a => a ≠ 0 ∧ K.der v a = w₀ * a
  | .prim _, none => B.LogExact k v

end Exact

section Decide

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

theorem getD_append_of_lt {α : Type} {l l' : List α} {d : α} {j : ℕ} (h : j < l.length) :
    (l ++ l').getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_length {α : Type} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem getD_mem {α : Type} {l : List α} {d : α} {j : ℕ} (h : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

omit [LawfulRationalRelations (K R nc)] in
/-- The problem below has one row of constants for each unknown, one constant for each argument,
and nonzero arguments. -/
theorem below_parts {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)}
    {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) :
    dn.below.coeffs.length = dn.below.ws.length ∧
      (∀ c ∈ dn.below.coeffs, c.length = dn.below.logs.length) ∧
      ∀ ℓ ∈ dn.below.logs, ℓ ≠ 0 := by
  have hp₂ := ((hp.subst dn.shape).extend rows.length).subst dn.residue
  have hL := below_ws_length v m hs
  rw [hs.below] at hL ⊢
  refine ⟨?_, fun c hc => ?_, fun ℓ hℓ => ?_⟩
  · rw [hp₂.length_coeffs, hL]
    simp [LogProblem.subst]
  · rw [hp₂.length_row c hc, List.length_map]
    rfl
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := List.mem_map.mp hℓ
    exact leadCoeffK_ne_zero (hp.logs_ne_zero ℓ₀ hℓ₀)

/-- At `exp u` the problem below is well formed: each `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ = D y + c u′` is a
derivative, which the Risch equation below finds, and `u′ = D u`. -/
theorem withGen_wellFormed_hexp {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) {w₀ : K R (nc + n)}
        (hm : m = .hexp w₀)
    (hu : ∃ u, K.der v u = w₀) {arg : Option (K R (nc + n))} {q : LogProblem R nc (nc + n)}
    (hq : withGen B v m arg dn.below = some q) : q.WellFormed v := by
  obtain ⟨hcl, hrl, hln⟩ := below_parts v m hs hp
  have hder := fun {j : ℕ} (hj : j < dn.below.ws.length) =>
    below_derivative k v m hk hs hp (Or.inr hm) hj
  subst hm
  obtain ⟨u, hu⟩ := hu
  simp only [withGen, Option.some.injEq] at hq
  subst hq
  refine ⟨by simp [hcl], fun c hc => ?_, hln, fun j hj => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hrl c hc
    · simp
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨y, c, hc0, hyc⟩ := hder hj
      have hmod : modelDer (fun i => K.val k (v i)) (y + c * K.val k u) +
          K.val k (0 : K R (nc + n)) * (y + c * K.val k u) =
          K.val k (dn.below.ws.getD j 0 -
            logCombo v (dn.below.coeffs.getD j []) dn.below.logs) := by
        rw [map_zero, zero_mul, add_zero, hyc, map_add, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, hc0, mul_zero, add_zero, ← K.val_der, hu]
      cases hr : B.risch 0
          (dn.below.ws.getD j 0 - logCombo v (dn.below.coeffs.getD j []) dn.below.logs) with
      | none => exact absurd hmod (hB.risch_complete hr _)
      | some U =>
        have hU := hB.risch_sound hr
        rw [zero_mul, add_zero] at hU
        refine ⟨U, ?_⟩
        rw [getD_append_of_lt hj, getD_append_of_lt (by rw [hcl]; exact hj), hU, sub_add_cancel]
    · refine ⟨u, ?_⟩
      rw [getD_append_length, ← hcl, getD_append_length, logCombo_replicate_zero, add_zero, hu]

omit [LawfulRationalRelations (K R nc)] in
/-- At `log a` the problem below is well formed: the multiple of `a′/a` from limited integration
makes each `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ` a derivative. -/
theorem withGen_wellFormed_log {B : Below R nc (nc + n)} (hB : B.Spec k v)
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) {w₀ a : K R (nc + n)}
    (hm : m = .prim w₀) (ha0 : a ≠ 0) (hda : K.der v a = w₀ * a) {q : LogProblem R nc (nc + n)}
    (hq : withGen B v m (some a) dn.below = some q) : q.WellFormed v := by
  obtain ⟨hcl, hrl, hln⟩ := below_parts v m hs hp
  subst hm
  simp only [withGen] at hq
  split at hq
  · exact absurd hq (by simp)
  rename_i cs hcs
  simp only [Option.some.injEq] at hq
  subst hq
  have hf := mapM_option_forall₂ hcs
  have hgetD : ∀ j < dn.below.ws.length,
      ((List.range dn.below.ws.length).map fun j =>
        dn.below.coeffs.getD j [] ++ [cs.getD j 0]).getD j [] =
        dn.below.coeffs.getD j [] ++ [cs.getD j 0] := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
  refine ⟨by simp, fun c hc => ?_, fun ℓ hℓ => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton,
      hrl _ (getD_mem (by rw [hcl]; exact hj))]
  · rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact hln ℓ hℓ
    · rw [List.mem_singleton.mp hℓ]
      exact ha0
  · have hlm := forall₂_getD (a := 0) (b := 0) hf j (by simpa using hj)
    have hr : (List.range dn.below.ws.length).getD j 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_range hj, Option.getD_some]
    rw [hr] at hlm
    unfold logMultiple at hlm
    split at hlm
    · rename_i b c hli
      obtain ⟨hli1, -⟩ := hB.limitedIntegrate_sound hli
      have hc0 := constValue_some hlm
      refine ⟨b, ?_⟩
      rw [hgetD j hj, logCombo_append_single v (hrl _ (getD_mem (by rw [hcl]; exact hj))) _ _,
        hc0, hda, mul_div_cancel_right₀ _ ha0]
      linear_combination -hli1
    · exact absurd hlm (by simp)

/-- At `log a` the problem below is formed: limited integration below finds the multiples of
`a′/a`, which are constants of `C`. -/
theorem withGen_isSome_log {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) {w₀ a : K R (nc + n)}
    (hm : m = .prim w₀) : ∃ q, withGen B v m (some a) dn.below = some q := by
  have hk0 := constantsAre_of_admissible v m k hk
  have hder := fun {j : ℕ} (hj : j < dn.below.ws.length) =>
    below_derivative k v m hk hs hp (Or.inl hm) hj
  subst hm
  simp only [withGen]
  obtain ⟨cs, hcs⟩ := mapM_isSome_of_forall (l := List.range dn.below.ws.length)
    (f := fun j => logMultiple B v w₀ (dn.below.ws.getD j 0) (dn.below.coeffs.getD j [])
      dn.below.logs) fun j hj => by
    rw [List.mem_range] at hj
    obtain ⟨y, c, hc0, hyc⟩ := hder hj
    unfold logMultiple
    cases hli : B.limitedIntegrate
        (dn.below.ws.getD j 0 - logCombo v (dn.below.coeffs.getD j []) dn.below.logs) w₀ with
    | none => exact absurd hyc (hB.limitedIntegrate_complete hli y c hc0)
    | some bc =>
      obtain ⟨b, c'⟩ := bc
      obtain ⟨-, hc'⟩ := hB.limitedIntegrate_sound hli
      obtain ⟨c₀, hc₀⟩ := constValue_of_der k v hk0 hc'
      exact ⟨c₀, hc₀⟩
  rw [hcs]
  exact ⟨_, rfl⟩

/-- The level below decides the problem below: by its specification at `exp u` and `log a`,
where the problem below is well formed, and by deciding every problem at `x`. -/
theorem below_decides {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {arg : Option (K R (nc + n))} (hgen : LogGen k v B m arg)
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) {q : LogProblem R nc (nc + n)}
    (hq : withGen B v m arg dn.below = some q) :
    (∀ μ, B.logRelations q = some μ → ∀ μ' : List ℤ, μ'.length = q.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k μ') → μ' = μ) ∧
    (∀ μ : List ℤ, μ.length = q.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k μ) →
      (∀ μ' : List ℤ, μ'.length = q.ws.length →
        IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k μ') → μ' = μ) →
      B.logRelations q = some μ) := by
  have hwf : q.WellFormed v ∨ B.LogExact k v := by
    cases m with
    | hexp w₀ => exact Or.inl (withGen_wellFormed_hexp k v _ hB hk hs hp rfl hgen hq)
    | prim w₀ =>
      cases arg with
      | none => exact Or.inr hgen
      | some a => exact Or.inl (withGen_wellFormed_log k v _ hB hs hp rfl hgen.1 hgen.2 hq)
  rcases hwf with hwf | hex
  · exact ⟨fun μ hμ μ' hl h => hB.logRelations_unique hwf hμ μ' hl h,
      fun μ hl h hu => hB.logRelations_complete hwf hl h hu⟩
  · exact ⟨fun μ hμ μ' hl h => ((hex q μ).mp hμ).2.2 μ' hl h,
      fun μ hl h hu => (hex q μ).mpr ⟨hl, h, hu⟩⟩

/-- **Uniqueness.** In an admissible tower, an answer of `logRelations` at a step to a well-formed
problem is its only solution: every solution goes down to a solution of the problem below, which
the level below decides. -/
theorem logRelationsStep_unique {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {arg : Option (K R (nc + n))} (hgen : LogGen k v B m arg) {p : LogProblem R nc (nc + (n + 1))}
    (hp : p.WellFormed (m.tower v)) {ls : List ℤ} (h : logRelationsStep B v m arg p = some ls) :
    ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ms) → ms
          = ls := by
  intro ms hms hsol
  unfold logRelationsStep at h
  split at h
  · exact absurd h (by simp)
  rename_i dn hdn
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  split at h
  · exact absurd h (by simp)
  rename_i μ hμ
  obtain ⟨rows, hs⟩ := logDown_spec v m hdn
  obtain ⟨μ₂, eμ, hμ₂l, hb₂, hb₁, t, ht⟩ := exists_below k v m hk hs hms hsol
  obtain ⟨-, hql, hqv⟩ := withGen_spec k v m hq
  have hμ₂L : μ₂.length = dn.below.ws.length := hμ₂l.trans (below_ws_length v m hs).symm
  have hμ₃l : (μ₂ ++ genTail m t).length = q.ws.length := by
    rw [length_append_genTail, hql, hμ₂L]
  have hμ₃ : IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k (μ₂ ++ genTail m t)) := by
    rw [LogProblem.value_eq, hqv, take_append_genTail m hμ₂L, getD_append_genTail k m hμ₂L]
    exact ht
  have heq := (below_decides k v m hB hk hgen hs hp hq).1 μ hμ _ hμ₃l hμ₃
  rw [← heq, take_append_genTail m hμ₂L] at h
  unfold LogDown.back at h
  rw [hb₂] at h
  dsimp only at h
  rw [hs.nres, hb₁] at h
  exact Option.some.inj h

end Decide

section Direction

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

theorem getD_zipWith_sub {x y : List ℚ} (h : x.length = y.length) (j : ℕ) :
    (List.zipWith (· - ·) x y).getD j 0 = x.getD j 0 - y.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith]
  rcases lt_or_ge j x.length with hj | hj
  · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h ▸ hj)]
    rfl
  · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (h ▸ hj)]
    simp

theorem exists_getD_of_mem {l : List ℚ} {a : ℚ} (h : a ∈ l) : ∃ j < l.length, l.getD j 0 = a := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]⟩

theorem map_num_cast {l : List ℚ} (h : ∀ a ∈ l, a.den = 1) :
    (l.map (·.num)).map (fun a : ℤ => (a : ℚ)) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun q hq => (Rat.den_eq_one_iff q).mp (h q hq)

/-- `x + M (q − x)` is integral for an integral `x` when `M` is a multiple of a denominator of
`q − x`. -/
theorem den_aff {xs : List ℤ} {Q : List ℚ} (hl : xs.length = Q.length) {M₁ : ℕ} {z : List ℤ}
    (hz : z.map (fun a : ℤ => (a : ℚ)) =
      (List.zipWith (· - ·) Q (xs.map fun a : ℤ => (a : ℚ))).map (· * (M₁ : ℚ))) (M₂ : ℕ) :
    ∀ a ∈ List.zipWith (fun a b => a + ((M₁ * M₂ : ℕ) : ℚ) * (b - a))
      (xs.map fun a : ℤ => (a : ℚ)) Q, a.den = 1 := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := exists_getD_of_mem ha
  have hl' : (xs.map fun a : ℤ => (a : ℚ)).length = Q.length := by rw [List.length_map, hl]
  rw [getD_zipWith_aff hl', getD_map_of_zero _ 0 _ (by simp)]
  have hzj := congrArg (·.getD j 0) hz
  rw [getD_map_of_zero _ 0 _ (by simp), getD_map_of_zero _ 0 (· * (M₁ : ℚ)) (by simp),
    getD_zipWith_sub hl'.symm, getD_map_of_zero _ 0 _ (by simp)] at hzj
  have e : ((xs.getD j 0 : ℤ) : ℚ) + ((M₁ * M₂ : ℕ) : ℚ) * (Q.getD j 0 - (xs.getD j 0 : ℚ)) =
      ((xs.getD j 0 + (M₂ : ℤ) * z.getD j 0 : ℤ) : ℚ) := by
    push_cast
    rw [hzj]
    ring
  rw [e]
  exact Rat.den_intCast _

/-- `x + c (x′ − x) = x` with `c ≠ 0` forces `x′ = x`. -/
theorem eq_of_aff_eq {x x' : List ℚ} (hx : x.length = x'.length) {c : ℚ} (hc : c ≠ 0)
    (h : List.zipWith (fun a b => a + c * (b - a)) x x' = x) : x' = x := by
  refine List.ext_getElem hx.symm fun j h1 h2 => ?_
  have h3 := congrArg (·.getD j 0) h
  rw [getD_zipWith_aff hx] at h3
  have h4 : x'.getD j 0 = x.getD j 0 := by
    have h5 : c * (x'.getD j 0 - x.getD j 0) = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h0 | h0
    · exact absurd h0 hc
    · linarith
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at h4

omit [CharZero R] [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)] in
/-- A residue row at `(1, Y)`: `ρ − Yᵢ + Σⱼ γⱼ Y_{L+j}`. -/
theorem listDot_residueRow_gen {L i : ℕ} (hi : i < L) (ρ : K R nc) (γs : List (K R nc))
    (Y : List k) (hY : L ≤ Y.length) :
    listDot ((ρ :: (unitRow (nc := nc) L i).map (- ·) ++ γs).map (algebraMap (K R nc) k)) (1 :: Y) =
      algebraMap (K R nc) k ρ - Y.getD i 0 +
        listDot (γs.map (algebraMap (K R nc) k)) (Y.drop L) := by
  conv_lhs => rw [← List.take_append_drop L Y, ← List.cons_append]
  rw [List.map_append, listDot_append (by simp [unitRow, hY]), List.map_cons, listDot_cons,
    listDot_neg_left, listDot_unitRow hi _ (by simp [hY]), mul_one, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  ring

omit [Div R] [NormalizedGCDMonoid R] [PolyGcd R] [CharZero R] [RationalRelations (K R nc)]
  [LawfulRationalRelations (K R nc)] in
theorem eq_take_append_genTail {μ : List ℤ} {L : ℕ} (hμ : μ.length = L + (genTail m 0).length) :
    μ = μ.take L ++ genTail m (μ.getD L 0) := by
  cases m with
  | prim w =>
    simp only [genTail, List.length_nil, add_zero, List.append_nil] at hμ ⊢
    rw [List.take_of_length_le hμ.le]
  | hexp w =>
    simp only [genTail, List.length_singleton] at hμ ⊢
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
      (by rw [List.length_drop]; omega : (μ.drop L).length = 1)
    conv_lhs => rw [← List.take_append_drop L μ, ha]
    rw [← headD_drop, ha]
    rfl

omit [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)] in
theorem intDot_aff {μ μ' : List ℤ} (hμ : μ.length = μ'.length) (c : ℤ) (ws : List (K R (nc + n))) :
    intDot (List.zipWith (fun a b => a + c * (b - a)) μ μ') ws =
      intDot μ ws + (c : K R (nc + n)) * (intDot μ' ws - intDot μ ws) := by
  rw [← ratDot_intCast, ← ratDot_intCast μ, ← ratDot_intCast μ', map_intCast_zipWith_aff,
    ratDot_aff (by simpa using hμ)]
  push_cast
  ring

omit [CharZero R] in
/-- The residue rows fix the residue unknowns from the others: two rational solutions that
agree after the first `E` coordinates agree. -/
theorem residue_eq_of_drop [CharZero R] {d : DensePoly (K R (nc + n))}
    {quots : List (DensePoly (K R (nc + n)))}
    {logs : List (K R (nc + (n + 1)))} {rows : List (List (K R nc))}
    (hr : residueRows (nc := nc) v m d quots logs = some rows) {Y Y' : List ℚ}
    (hY : Y.length = rows.length + quots.tail.length) (hY' : Y'.length = Y.length)
    (h : ∀ ρ ∈ qRows rows, rowValue ρ (1 :: Y) = 0)
    (h' : ∀ ρ ∈ qRows rows, rowValue ρ (1 :: Y') = 0)
    (hd : Y.drop rows.length = Y'.drop rows.length) : Y = Y' := by
  have hlen := residueRows_length v m hr
  have hk := (qRows_iff (K R nc) rows (1 :: Y) fun r hr' => by
    rw [hlen r hr', List.length_cons, hY]
    ring).mp h
  have hk' := (qRows_iff (K R nc) rows (1 :: Y') fun r hr' => by
    rw [hlen r hr', List.length_cons, hY', hY]
    ring).mp h'
  unfold residueRows at hr
  dsimp only at hr
  split at hr
  · exact absurd hr (by simp)
  rename_i rs hrs
  simp only [Option.some.injEq] at hr
  have hE : rows.length = rs.length := by
    rw [← hr, List.length_map, List.length_zip, List.length_range, min_self]
  set f : ℚ → K R nc := fun a => algebraMap (K R nc) (K R nc) (a : K R nc) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hfinj : Function.Injective f := fun a b hab => by simpa [hf] using hab
  have hmap : ∀ Z : List ℚ, (1 :: Z).map f = 1 :: Z.map f := fun Z => by simp [hf]
  refine List.ext_getElem hY'.symm fun i hi hi' => ?_
  by_cases hiE : i < rows.length
  · have hi_rs : i < rs.length := hE ▸ hiE
    have hmem : rs[i].1 :: (unitRow (nc := nc) rs.length i).map (- ·) ++ rs[i].2 ∈ rows := by
      rw [← hr]
      exact List.mem_map.mpr
        ⟨(i, rs[i]), List.mem_iff_getElem.mpr ⟨i, by simp [hi_rs], by simp⟩, rfl⟩
    have e1 := hk _ hmem
    have e2 := hk' _ hmem
    rw [hmap, listDot_residueRow_gen (K R nc) hi_rs _ _ _ (by rw [List.length_map]; omega)]
      at e1 e2
    have hdrop : (Y.map f).drop rs.length = (Y'.map f).drop rs.length := by
      rw [← List.map_drop, ← List.map_drop, ← hE, hd]
    rw [hdrop] at e1
    have h3 : (Y.map f).getD i 0 = (Y'.map f).getD i 0 := by linear_combination e2 - e1
    rw [getD_map_of_zero _ 0 _ hf0, getD_map_of_zero _ 0 _ hf0] at h3
    have h4 := hfinj h3
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some] at h4
  · have h3 := congrArg (fun l => l[i - rows.length]?) hd
    simp only [List.getElem?_drop] at h3
    rw [Nat.add_sub_cancel' (by omega)] at h3
    rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.some.injEq] at h3

/-- **Directions.** When the problem has a unique solution, so has the problem below: from two
solutions below, a multiple of their difference that clears the denominators of both back
substitutions gives a second solution above, unless they agree. The new unknown at `exp u` is
unique since `θ` is a new monomial. -/
theorem below_unique (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) {ls : List ℤ}
    (huniq : ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ms) → ms = ls)
    {μ eμ : List ℤ} (hμl : μ.length = dn.residue.basis.length)
    (hb₂ : dn.residue.back μ = some eμ) (hb₁ : dn.shape.back (eμ.drop rows.length) = some ls)
    {t : ℤ} (ht : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k (dn.below.b + intDot μ dn.below.ws) + t * K.val k m.logDer))
    {μ' : List ℤ} (hμ'l : μ'.length = dn.residue.basis.length) {t' : ℤ}
    (ht' : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k (dn.below.b + intDot μ' dn.below.ws) + t' * K.val k m.logDer)) :
    μ' = μ ∧ genTail m t' = genTail m t := by
  have he₁ : eliminate (qRows (stepShape m (p.b :: p.ws)).rows) p.ws.length = some dn.shape :=
    hs.shape
  obtain ⟨hpt₁, -⟩ := eliminate_length he₁
  obtain ⟨hpt₂, -⟩ := eliminate_length hs.elim
  have hp₁l : (p.subst dn.shape).ws.length = dn.shape.basis.length := by
    simp [LogProblem.subst]
  set E := rows.length with hEdef
  set X₂ : List ℚ := eμ.map fun a : ℤ => (a : ℚ) with hX₂def
  set X₀ : List ℚ := ls.map fun a : ℤ => (a : ℚ) with hX₀def
  set Q : List ℚ := dn.residue.combo (μ'.map fun a : ℤ => (a : ℚ)) with hQdef
  set Q₀ : List ℚ := dn.shape.combo (Q.drop E) with hQ₀def
  have hX₂ : X₂ = dn.residue.combo (μ.map fun a : ℤ => (a : ℚ)) := back_some hb₂
  have hX₀ : X₀ = dn.shape.combo ((eμ.drop E).map fun a : ℤ => (a : ℚ)) := back_some hb₁
  have hQl : Q.length = E + (p.subst dn.shape).ws.length := by
    rw [hQdef, combo_length, hpt₂]
  have heμl : eμ.length = E + (p.subst dn.shape).ws.length := by
    rw [← List.length_map (fun a : ℤ => (a : ℚ)), ← hX₂def, hX₂, combo_length, hpt₂]
  have hQ₀l : Q₀.length = p.ws.length := by rw [hQ₀def, combo_length, hpt₁]
  have hlsl : ls.length = p.ws.length := by
    rw [← List.length_map (fun a : ℤ => (a : ℚ)), ← hX₀def, hX₀, combo_length, hpt₁]
  obtain ⟨M₁, z₁, hM₁, -, hz₁⟩ := exists_intVector (List.zipWith (· - ·) Q X₂)
  obtain ⟨M₂, z₂, hM₂, -, hz₂⟩ := exists_intVector (List.zipWith (· - ·) Q₀ X₀)
  set M : ℕ := M₁ * M₂ with hMdef
  have hM : (M : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero hM₁ hM₂
  set μ'' : List ℤ := List.zipWith (fun a b => a + (M : ℤ) * (b - a)) μ μ' with hμ''def
  have hμ''l : μ''.length = dn.residue.basis.length := by simp [hμ''def, hμl, hμ'l]
  have hc₂ : dn.residue.combo (μ''.map fun a : ℤ => (a : ℚ)) =
      List.zipWith (fun a b => a + (M : ℚ) * (b - a)) X₂ Q := by
    rw [hμ''def, map_intCast_zipWith_aff, combo_aff _ (by simp [hμl, hμ'l]), ← hX₂, ← hQdef]
    simp only [Int.cast_natCast]
  have hden₂ : ∀ a ∈ dn.residue.combo (μ''.map fun a : ℤ => (a : ℚ)), a.den = 1 := by
    rw [hc₂]
    exact den_aff (by rw [heμl, hQl]) hz₁ M₂
  set eμ'' : List ℤ := (dn.residue.combo (μ''.map fun a : ℤ => (a : ℚ))).map (·.num)
    with heμ''def
  have hceμ'' : eμ''.map (fun a : ℤ => (a : ℚ)) =
      List.zipWith (fun a b => a + (M : ℚ) * (b - a)) X₂ Q := by
    rw [heμ''def, map_num_cast hden₂, hc₂]
  have hb₂'' : dn.residue.back μ'' = some eμ'' :=
    back_of_eq (by rw [heμ''def, map_num_cast hden₂])
  have hc₁ : dn.shape.combo ((eμ''.drop E).map fun a : ℤ => (a : ℚ)) =
      List.zipWith (fun a b => a + (M : ℚ) * (b - a)) X₀ Q₀ := by
    rw [List.map_drop, hceμ'', List.drop_zipWith,
      combo_aff _ (by simp [hX₂def, heμl, hQl]), hX₂def, ← List.map_drop, ← hX₀, ← hQ₀def]
  have hden₁ : ∀ a ∈ dn.shape.combo ((eμ''.drop E).map fun a : ℤ => (a : ℚ)), a.den = 1 := by
    rw [hc₁, show (M : ℚ) = ((M₂ * M₁ : ℕ) : ℚ) by rw [hMdef, mul_comm]]
    exact den_aff (by rw [hlsl, hQ₀l]) hz₂ M₁
  set lsn : List ℤ := (dn.shape.combo ((eμ''.drop E).map fun a : ℤ => (a : ℚ))).map (·.num)
    with hlsndef
  have hb₁'' : dn.shape.back (eμ''.drop E) = some lsn :=
    back_of_eq (by rw [hlsndef, map_num_cast hden₁])
  have hval : K.val k (dn.below.b + intDot μ'' dn.below.ws) +
      ((t + (M : ℤ) * (t' - t) : ℤ) : Model k n) * K.val k m.logDer =
      (K.val k (dn.below.b + intDot μ dn.below.ws) + t * K.val k m.logDer) +
        ((M : ℤ) : Model k n) *
          ((K.val k (dn.below.b + intDot μ' dn.below.ws) + t' * K.val k m.logDer) -
            (K.val k (dn.below.b + intDot μ dn.below.ws) + t * K.val k m.logDer)) := by
    rw [hμ''def, intDot_aff (by rw [hμl, hμ'l])]
    simp only [map_add, map_mul, map_sub, map_intCast]
    push_cast
    ring
  have hlog'' : IsLogDeriv (modelDer fun i => K.val k (v i))
      (K.val k (dn.below.b + intDot μ'' dn.below.ws) +
        ((t + (M : ℤ) * (t' - t) : ℤ) : Model k n) * K.val k m.logDer) := by
    rw [hval]
    exact ht.add ((ht'.sub ht).intCast_mul _)
  obtain ⟨hlen'', hrows''⟩ := residue_rows_back k v m hs hμ''l hb₂''
  have hpp := polyPart_below k v m hs μ''
  rw [residue_back_value v m hs hb₂''] at hpp
  have hup := isLogDeriv_up k v m (stepShape_parts k m (p.b :: p.ws)).2.1
    (squarefree_polyVal_stepShape_d k m _) (forall₂_shape k m hs.shape) hs.residue
    (eμ''.take E) (eμ''.drop E) (by rw [List.length_take]; omega)
    (by rw [List.cons_append, List.take_append_drop]; exact hrows'') hpp _ hlog''
  rw [shape_back_value m hs.shape hb₁''] at hup
  have hlsn : lsn.length = p.ws.length := by
    rw [hlsndef, List.length_map, combo_length, hpt₁]
  have heq := huniq lsn hlsn (by rw [LogProblem.value_eq]; exact hup)
  have hQ₀X₀ : Q₀ = X₀ := by
    have h1 : List.zipWith (fun a b => a + (M : ℚ) * (b - a)) X₀ Q₀ = X₀ := by
      rw [← hc₁, ← map_num_cast hden₁, ← hlsndef, heq]
    exact eq_of_aff_eq (by rw [hX₀def, List.length_map, hlsl, hQ₀l]) hM h1
  have hdrop : Q.drop E = X₂.drop E := by
    have h2 : dn.shape.combo (Q.drop E) = dn.shape.combo (X₂.drop E) := by
      rw [← hQ₀def, hQ₀X₀, hX₀, hX₂def, List.map_drop]
    exact eliminate_combo_injective he₁ (by simp [hQl, hp₁l]) (by simp [hX₂def, heμl, hp₁l]) h2
  have hQX₂ : Q = X₂ := by
    refine residue_eq_of_drop v m hs.residue
      (by rw [hQl, shape_quots_tail_length m p dn.shape])
      (by rw [hX₂def, List.length_map, heμl, hQl]) ?_ ?_ hdrop
    · rw [hQdef]
      exact eliminate_sound hs.elim (by simpa using hμ'l)
    · rw [hX₂]
      exact eliminate_sound hs.elim (by simpa using hμl)
  have hμ'μ : μ' = μ := by
    have h3 : dn.residue.combo (μ'.map fun a : ℤ => (a : ℚ)) =
        dn.residue.combo (μ.map fun a : ℤ => (a : ℚ)) := by
      rw [← hQdef, hQX₂, hX₂]
    exact List.map_injective_iff.mpr Int.cast_injective
      (eliminate_combo_injective hs.elim (by simpa using hμ'l) (by simpa using hμl) h3)
  refine ⟨hμ'μ, ?_⟩
  cases m with
  | prim w₀ => rfl
  | hexp w₀ =>
    have hc := noNewConstants_of_admissible v (.hexp w₀) k hk
    have e : polyVal k (Monomial.hexp w₀).deriv = C (K.val k w₀) * X := by
      change polyVal k (DensePoly.monomial 1 w₀) = _
      rw [polyVal_monomial, C_mul_X_eq_monomial]
    change NoNewConstants (Model k n) (stepDer _ (algebraMap _ _ (polyVal k _))) at hc
    rw [e] at hc
    rw [hμ'μ] at ht'
    have h4 := hexp_isLogDeriv_unique hc ht' ht
    simp [genTail, h4]

end Direction

section Complete

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n))) [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

open Hex

/-- In an admissible tower the reduction of a well-formed problem with a solution goes through:
the shape rows and the residue rows have a rational solution, and the check of the logarithm
arguments passes. -/
theorem logDown_succeeds (hk : ConstantsAre k
    (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} (hp : p.WellFormed (m.tower v)) {ls : List ℤ}
    (hls : ls.length = p.ws.length)
    (hsol : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ls)) :
    ∃ dn, logDown v m p = some dn := by
  have hrows₁ := shapeRows_of_isLogDeriv k v m p hls hsol
  obtain ⟨e₁, he₁⟩ : ∃ e₁, shapeElim m p = some e₁ := by
    cases h : shapeElim m p with
    | some e => exact ⟨e, rfl⟩
    | none => exact absurd hrows₁ (eliminate_none h (by simp [hls]))
  have hF₁ := forall₂_shape k m he₁
  have hd := squarefree_polyVal_stepShape_d k m (p.b :: p.ws)
  have hc : logArgsOk v m (p.subst e₁) = true :=
    logArgsOk_of_wellFormed k v m hk _ (hp.subst e₁) fun w hw P hP _ => by
      obtain ⟨Q, -, hQ⟩ := forall₂_mem_left hF₁ w (List.mem_cons_of_mem _ hw)
      exact integralAt_mul_of_mul_eq hd hQ.1 hP
  obtain ⟨μ₁, hμ₁l, -, hv₁⟩ := elim_solution (rows := qRows (stepShape m (p.b :: p.ws)).rows)
    he₁ hls hrows₁
  have hsol₁ : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      ((p.subst e₁).value k μ₁) := by
    rw [LogProblem.value_eq, hv₁, ← LogProblem.value_eq]
    exact hsol
  obtain ⟨rows, hr, es, hes, hres⟩ := residueRows_at_solution k v m hk he₁ hc hsol₁
  have hμ₁ : μ₁.length = (p.subst e₁).ws.length := by
    rw [hμ₁l]
    simp [LogProblem.subst]
  have hq₂ : ∀ ρ ∈ qRows rows, rowValue ρ (1 :: (es ++ μ₁).map fun a : ℤ => (a : ℚ)) = 0 :=
    qRows_of_rows k (fun r hr' => by
      rw [residueRows_length v m hr r hr', shape_quots_tail_length m p e₁, List.length_append,
        hes, hμ₁]) (by rw [← List.cons_append]; exact hres)
  obtain ⟨e₂, he₂⟩ : ∃ e₂, eliminate (qRows rows) (rows.length + (p.subst e₁).ws.length) =
      some e₂ := by
    cases h : eliminate (qRows rows) (rows.length + (p.subst e₁).ws.length) with
    | some e => exact ⟨e, rfl⟩
    | none => exact absurd hq₂ (eliminate_none h (by simp [hes, hμ₁]))
  exact logDown_isSome v m he₁ hc hr he₂

/-- The problem below is formed: at `exp u` and at `x` at once, and at `log a` by limited
integration below. -/
theorem withGen_isSome {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {p : LogProblem R nc (nc + (n + 1))} {dn : LogDown R nc (nc + n)} {rows : List (List (K R nc))}
    (hs : dn.Spec v m p rows) (hp : p.WellFormed (m.tower v)) (arg : Option (K R (nc + n))) :
    ∃ q, withGen B v m arg dn.below = some q := by
  cases m with
  | hexp w₀ => exact ⟨_, rfl⟩
  | prim w₀ =>
    cases arg with
    | none => exact ⟨_, rfl⟩
    | some a => exact withGen_isSome_log k v _ hB hk hs hp rfl

/-- **Completeness.** In an admissible tower, when a well-formed problem at a step has exactly one
solution, `logRelations` at the step finds it: the reduction goes through, the solution goes
down to a solution of the problem below, which is the only one there, and the level below finds
it. -/
theorem logRelationsStep_complete {B : Below R nc (nc + n)} (hB : B.Spec k v)
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {arg : Option (K R (nc + n))} (hgen : LogGen k v B m arg) {p : LogProblem R nc (nc + (n + 1))}
    (hp : p.WellFormed (m.tower v)) {ls : List ℤ} (hls : ls.length = p.ws.length)
    (hsol : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ls))
    (huniq : ∀ ms : List ℤ, ms.length = p.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i)) (p.value k ms) → ms = ls) :
    logRelationsStep B v m arg p = some ls := by
  obtain ⟨dn, hdn⟩ := logDown_succeeds k v m hk hp hls hsol
  obtain ⟨rows, hs⟩ := logDown_spec v m hdn
  obtain ⟨q, hq⟩ := withGen_isSome k v m hB hk hs hp arg
  obtain ⟨μ₂, eμ, hμ₂l, hb₂, hb₁, t, ht⟩ := exists_below k v m hk hs hls hsol
  obtain ⟨-, hql, hqv⟩ := withGen_spec k v m hq
  have hμ₂L : μ₂.length = dn.below.ws.length := hμ₂l.trans (below_ws_length v m hs).symm
  have hμ₃l : (μ₂ ++ genTail m t).length = q.ws.length := by
    rw [length_append_genTail, hql, hμ₂L]
  have hμ₃ : IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k (μ₂ ++ genTail m t)) := by
    rw [LogProblem.value_eq, hqv, take_append_genTail m hμ₂L, getD_append_genTail k m hμ₂L]
    exact ht
  have hu₃ : ∀ μ' : List ℤ, μ'.length = q.ws.length →
      IsLogDeriv (modelDer fun i => K.val k (v i)) (q.value k μ') → μ' = μ₂ ++ genTail m t := by
    intro μ' hl' h'
    rw [hql] at hl'
    rw [LogProblem.value_eq, hqv] at h'
    obtain ⟨h1, h2⟩ := below_unique k v m hk hs huniq hμ₂l hb₂ hb₁ ht
      (μ' := μ'.take dn.below.ws.length)
      (by rw [List.length_take, ← below_ws_length v m hs]; omega) h'
    rw [eq_take_append_genTail m hl', h1, h2]
  have hB₃ := (below_decides k v m hB hk hgen hs hp hq).2 _ hμ₃l hμ₃ hu₃
  unfold logRelationsStep
  rw [hdn]
  dsimp only
  rw [hq]
  dsimp only
  rw [hB₃]
  dsimp only
  rw [take_append_genTail m hμ₂L]
  unfold LogDown.back
  rw [hb₂]
  dsimp only
  rw [hs.nres, hb₁]

end Complete

end SympyProofs.Calculus.RischExpLog
