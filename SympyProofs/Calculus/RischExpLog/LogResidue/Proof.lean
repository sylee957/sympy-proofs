module

public import SympyProofs.Calculus.RischExpLog.LogResidue.Program
public import SympyProofs.Calculus.RischExpLog.LogStep.Proof
public import SympyProofs.Calculus.RischExpLog.Simple.Proof

/-! The integer residues are correct, in the model.

* **Representative.** `T(N σ + s_{N−1}) = N^N S(σ)` by Horner's rule. When `T ∣ ∏ (z − t)^N`
  over integers `t ≡ t₀ (mod N)`, every root `σ` of `S` has `N σ + s_{N−1} = t`, so
  `σ − ρ_Q = (t − t₀) / N` is an integer. When the roots of `S` are constants differing by
  integers, the check passes.
* **Pieces.** They divide `d` and cover its roots. On a piece every `ℓₖ` has a single order: the
  `gcd`s with the chains `p, gcd(p, ∂p), …` fix every multiplicity.
* **Soundness.** At a root `β` of a piece the checks give `(D d)(β) ≠ 0`, `Qⱼ(β) = γⱼ (D d)(β)`
  and `Q_b(β) = (ρ_Q + z) (D d)(β)` for an integer `z`. Where the rows hold at integers, every
  residue of `x = Q_x / d` is an integer, so `x` minus its polynomial part is a logarithmic
  derivative up to an integer multiple of `θ′/θ`.
* **Completeness.** In an admissible tower the residue of a logarithmic derivative at a root of `d`
  is an integer, and the residue of `wⱼ` there is `Σₖ cⱼₖ νₖ` when `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` has no
  normal pole, as the check of the logarithm arguments gives. So every piece passes its checks
  and every solution meets the rows. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

open Polynomial

section Rho

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} {Ω : Type} [Field Ω] (ι : K R nc →+* Ω)

open Hex

theorem toPolynomial_linFactor (c : K R nc) : Bridge.toPolynomial (linFactor c) = X - C c := by
  rw [linFactor, Bridge.toPolynomial_sub, Bridge.toPolynomial_monomial, Bridge.toPolynomial_C,
    ← C_mul_X_pow_eq_monomial, C_1, one_mul, pow_one]

/-- Horner's rule from index `a`: the coefficients `cⱼ N^{N−(a+j)}` in powers of `z − s`, at
`z = N σ + s`, give `N^{N−a} Σⱼ cⱼ σʲ`. -/
theorem eval_shift_aux (s : K R nc) (N : ℕ) (σ : Ω) :
    ∀ (cs : List (K R nc)) (a : ℕ), a + cs.length ≤ N + 1 →
      ((Bridge.toPolynomial (((List.range' a cs.length).zip cs).foldr (fun ic acc =>
          acc * linFactor s + DensePoly.C (ic.2 * (N : K R nc) ^ (N - ic.1))) 0)).map ι).eval
        ((N : Ω) * σ + ι s) =
        (N : Ω) ^ (N - a) * ((listPoly cs).map ι).eval σ
  | [], a, _ => by simp [listPoly]
  | c :: cs, a, h => by
    have ih := eval_shift_aux s N σ cs (a + 1) (by simp at h; omega)
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldr_cons,
      Bridge.toPolynomial_add, Bridge.toPolynomial_mul, Bridge.toPolynomial_C,
      toPolynomial_linFactor, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, ih]
    simp only [Polynomial.map_C, eval_C, Polynomial.map_sub, Polynomial.map_X, eval_sub, eval_X,
      listPoly, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
    rw [map_mul ι, map_pow ι, map_natCast ι]
    by_cases ha : a < N
    · obtain ⟨b, rfl⟩ : ∃ b, N = a + 1 + b := ⟨N - a - 1, by omega⟩
      rw [show a + 1 + b - a = b + 1 by omega, show a + 1 + b - (a + 1) = b by omega, pow_succ]
      ring
    · have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp at h; omega)
      subst hcs
      simp only [listPoly, Polynomial.map_zero, eval_zero, mul_zero, zero_mul, zero_add, add_zero]
      ring

/-- `T(N σ + s_{N−1}) = N^N S(σ)` for `T = shiftRoots S`. -/
theorem eval_shiftRoots (ss : List (K R nc)) (σ : Ω) :
    ((Bridge.toPolynomial (shiftRoots ss)).map ι).eval
        (((ss.length - 1 : ℕ) : Ω) * σ + ι (ss.getD (ss.length - 1 - 1) 0)) =
      ((ss.length - 1 : ℕ) : Ω) ^ (ss.length - 1) * ((listPoly ss).map ι).eval σ := by
  have h := eval_shift_aux ι (ss.getD (ss.length - 1 - 1) 0) (ss.length - 1) σ ss 0 (by omega)
  rw [Nat.sub_zero] at h
  rw [← h, shiftRoots, List.range_eq_range']

theorem toPolynomial_foldr_mul (l : List (DensePoly (K R nc))) :
    Bridge.toPolynomial (l.foldr (· * ·) 1) = (l.map Bridge.toPolynomial).prod := by
  induction l with
  | nil => simp [Bridge.toPolynomial_one]
  | cons a l ih => rw [List.foldr_cons, Bridge.toPolynomial_mul, ih, List.map_cons, List.prod_cons]

/-- Every root of `S` is `ρ_Q` plus an integer, for `ρ_Q` from `rhoRep`. -/
theorem rhoRep_sound [RationalRelations (K R nc)] [CharZero Ω] {ss : List (K R nc)} {ρ : K R nc}
    (h : rhoRep ss = some ρ) {σ : Ω} (hσ : ((listPoly ss).map ι).eval σ = 0) :
    ∃ z : ℤ, σ = ι ρ + z := by
  unfold rhoRep at h
  dsimp only at h
  split_ifs at h with h0
  generalize hT : shiftRoots ss = T at h
  split at h
  · exact absurd h (by simp)
  · rename_i t₀ ts _
    split_ifs at h with hP
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at h0 hP
    set N := ss.length - 1 with hN
    set s := ss.getD (N - 1) 0
    have hN0 : (N : Ω) ≠ 0 := Nat.cast_ne_zero.mpr h0.1
    set rs := (t₀ :: ts).filter fun t => (t - t₀) % (N : ℤ) == 0
    have hdvd : Bridge.toPolynomial T ∣ Bridge.toPolynomial
        ((rs.map fun t => polyPow (linFactor ((t : ℤ) : K R nc)) N).foldr (· * ·) 1) := by
      rw [← EuclideanDomain.mod_eq_zero, ← Bridge.toPolynomial_mod, hP, Bridge.toPolynomial_zero]
    have hTe : ((Bridge.toPolynomial T).map ι).eval ((N : Ω) * σ + ι s) = 0 := by
      rw [← hT, eval_shiftRoots, hσ, mul_zero]
    obtain ⟨U, hU⟩ := hdvd
    have hPe := congrArg (fun p => (p.map ι).eval ((N : Ω) * σ + ι s)) hU
    simp only [Polynomial.map_mul, eval_mul, hTe, zero_mul, toPolynomial_foldr_mul, List.map_map,
      Polynomial.map_list_prod, eval_list_prod] at hPe
    obtain ⟨t, ht, hx0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hPe)
    simp only [Function.comp_apply, toPolynomial_polyPow, toPolynomial_linFactor,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, eval_pow, eval_sub, eval_X,
      map_intCast, Polynomial.map_intCast, eval_intCast] at hx0
    have hτ := sub_eq_zero.mp (pow_eq_zero_iff h0.1 |>.mp hx0)
    have hcong := (List.mem_filter.mp ht).2
    simp only [beq_iff_eq] at hcong
    obtain ⟨j, hj⟩ := Int.dvd_of_emod_eq_zero hcong
    refine ⟨j, ?_⟩
    rw [map_div₀, map_sub, map_intCast, map_natCast]
    field_simp
    have hj' : (t : Ω) - t₀ = N * j := by exact_mod_cast hj
    linear_combination hτ + hj'

end Rho

section Pieces

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

/-- A nonzero polynomial with a root is not constant. -/
theorem one_lt_size_of_aeval {P : DensePoly (K R (nc + n))} (hP : P ≠ 0)
    {β : AlgebraicClosure (Model k n)} (hβ : aeval β (polyVal k P) = 0) : 1 < P.size := by
  by_contra h
  have hP' := polyVal_ne_zero k hP
  rw [polyVal_of_size_le_one k (not_lt.mp h)] at hP' hβ
  rw [aeval_C, map_eq_zero_iff _ (algebraMap (Model k n) _).injective] at hβ
  exact hP' (by rw [hβ, C_0])

/-- A refinement keeps the pieces nonzero divisors of `D`, and a root of a piece is a root of one
of its parts. -/
theorem refineBy_spec (a D : DensePoly (K R (nc + n))) (Ps : List (DensePoly (K R (nc + n))))
    (hPs : ∀ P ∈ Ps, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial D) :
    (∀ P ∈ refineBy a Ps, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial D) ∧
    ∀ β : AlgebraicClosure (Model k n), (∃ P ∈ Ps, aeval β (polyVal k P) = 0) →
      ∃ P ∈ refineBy a Ps, aeval β (polyVal k P) = 0 := by
  constructor
  · intro P hP
    simp only [refineBy, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false] at hP
    obtain ⟨Q, hQ, hPQ, -⟩ := hP
    obtain ⟨hQ0, hQD⟩ := hPs Q hQ
    have hg0 := gcd_ne_zero_left (q := a) hQ0
    have hgQ := toPolynomial_gcd_dvd_left Q a
    rcases hPQ with rfl | rfl
    · exact ⟨hg0, hgQ.trans hQD⟩
    · exact ⟨div_ne_zero_of_dvd hQ0 hg0 hgQ, (toPolynomial_div_dvd hg0 hgQ).trans hQD⟩
  · rintro β ⟨Q, hQ, hβ⟩
    obtain ⟨hQ0, -⟩ := hPs Q hQ
    have hg0 := gcd_ne_zero_left (q := a) hQ0
    have hgQ := toPolynomial_gcd_dvd_left Q a
    have hq0 := div_ne_zero_of_dvd hQ0 hg0 hgQ
    rw [← polyVal_mul_div k hg0 hgQ, map_mul] at hβ
    have hmem : ∀ P, (P = gcdMonic Q a ∨ P = Q / gcdMonic Q a) → P ≠ 0 →
        aeval β (polyVal k P) = 0 → P ∈ refineBy a Ps := fun P hP hP0 hPβ =>
      List.mem_flatMap.mpr ⟨Q, hQ, List.mem_filter.mpr ⟨by
        rcases hP with rfl | rfl <;> simp, decide_eq_true (one_lt_size_of_aeval k hP0 hPβ)⟩⟩
    rcases mul_eq_zero.mp hβ with h | h
    · exact ⟨_, hmem _ (Or.inl rfl) hg0 h, h⟩
    · exact ⟨_, hmem _ (Or.inr rfl) hq0 h, h⟩

/-- Refinements keep the pieces nonzero divisors of `D` and the roots of the start. -/
theorem foldr_refineBy_spec (D : DensePoly (K R (nc + n))) (init : List (DensePoly (K R (nc + n))))
    (hinit : ∀ P ∈ init, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial D) :
    ∀ as : List (DensePoly (K R (nc + n))),
      (∀ P ∈ as.foldr refineBy init, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial D) ∧
      ∀ β : AlgebraicClosure (Model k n), (∃ P ∈ init, aeval β (polyVal k P) = 0) →
        ∃ P ∈ as.foldr refineBy init, aeval β (polyVal k P) = 0
  | [] => ⟨hinit, fun _ h => h⟩
  | a :: as => by
    obtain ⟨h1, h2⟩ := foldr_refineBy_spec D init hinit as
    obtain ⟨h3, h4⟩ := refineBy_spec k a D _ h1
    exact ⟨h3, fun β hβ => h4 β (h2 β hβ)⟩

/-- The pieces are nonzero divisors of `d`, and every root of `d` is a root of a piece. -/
theorem pieces_spec {d : DensePoly (K R (nc + n))} (hd : d ≠ 0) (logs : List (K R (nc + (n + 1)))) :
    (∀ P ∈ pieces d logs, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial d) ∧
    ∀ β : AlgebraicClosure (Model k n), aeval β (polyVal k d) = 0 →
      ∃ P ∈ pieces d logs, aeval β (polyVal k P) = 0 := by
  have hinit : ∀ P ∈ [d].filter (fun P => 1 < P.size),
      P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial d := by
    intro P hP
    rw [(List.mem_singleton.mp (List.mem_filter.mp hP).1)]
    exact ⟨hd, dvd_rfl⟩
  obtain ⟨h1, h2⟩ := foldr_refineBy_spec k d _ hinit (refiners logs)
  refine ⟨h1, fun β hβ => h2 β ⟨d, List.mem_filter.mpr ⟨List.mem_singleton_self d,
    decide_eq_true (one_lt_size_of_aeval k hd hβ)⟩, hβ⟩⟩

end Pieces

section Checks

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
      (m : Monomial (K R (nc + n)))

open Hex

theorem mapM_option_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases h
    exact List.Forall₂.nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some bs =>
        simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact List.Forall₂.cons hfa (mapM_option_forall₂ hl)

omit [Field k] [Algebra (K R nc) k] in
theorem forall₂_getD {α β : Type} {P : α → β → Prop} {a : α} {b : β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → ∀ j < l.length, P (l.getD j a) (l'.getD j b)
  | [], [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: l, y :: l', List.Forall₂.cons hxy h, j, hj => by
    cases j with
    | zero => exact hxy
    | succ j => exact forall₂_getD h j (by simpa using hj)

/-- The constants `C` in an algebraic closure of the model. -/
noncomputable def cVal (n : ℕ) : K R nc →+* AlgebraicClosure (Model k n) :=
  (algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
    ((algebraMap k (Model k n)).comp (algebraMap (K R nc) k))

theorem closureVal_ofBase (c : K R nc) : closureVal k (K.ofBase (nc + n) c) = cVal k n c := by
  simp only [closureVal, cVal, RingHom.comp_apply, K.val_ofBase]

theorem aeval_mod {x Q : DensePoly (K R (nc + n))} {β : AlgebraicClosure (Model k n)}
    (hβ : aeval β (polyVal k Q) = 0) : aeval β (polyVal k (x % Q)) = aeval β (polyVal k x) := by
  have hdm := EuclideanDomain.div_add_mod (polyVal k x) (polyVal k Q)
  rw [polyVal_mod]
  conv_rhs => rw [← hdm]
  rw [map_add, map_mul, hβ, zero_mul, zero_add]

theorem constOf_some {p : DensePoly (K R (nc + n))} {c : K R nc}
    (h : constOf (nc := nc) p = some c) :
    polyVal k p = C (algebraMap k (Model k n) (algebraMap (K R nc) k c)) := by
  unfold constOf at h
  split_ifs at h with hs
  rw [polyVal_of_size_le_one k hs, ← constValue_some h, K.val_ofBase]

/-- At a root `β` of `Q` with `A(β) = z B(β)`, `res_θ(Q, A − z B)` vanishes at `z`. -/
theorem eval_resultant_root [CharZero R] {Q A B : DensePoly (K R (nc + n))} (hQ : Q ≠ 0)
    {β : AlgebraicClosure (Model k n)} (hβ : aeval β (polyVal k Q) = 0)
    {z : AlgebraicClosure (Model k n)} (hz : aeval β (polyVal k A) = z * aeval β (polyVal k B)) :
    ((Bridge.toPolynomial (DensePoly.resultant (constZ Q) (subZMul A B))).map
      (closureVal k)).eval z = 0 := by
  rw [map_resultant k Q A B, eval_mul, eval_multiset_prod, Multiset.prod_eq_zero, mul_zero]
  rw [Multiset.map_map]
  refine Multiset.mem_map.mpr ⟨β, ?_, ?_⟩
  · rw [mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hQ)), IsRoot, closureVal_eval]
    exact hβ
  · simp only [Function.comp_apply, eval_sub, eval_C, eval_mul, eval_X, closureVal_eval, hz]
    ring

/-- What the checks of a piece give at a root `β` of `Q`: `(D d)(β) ≠ 0`,
`Qⱼ(β) = γⱼ (D d)(β)`, and `Q_b(β) = (ρ + z) (D d)(β)` for an integer `z`. -/
theorem pieceResidues_sound [CharZero R] [RationalRelations (K R nc)]
    {d Qb Q : DensePoly (K R (nc + n))} {Qs : List (DensePoly (K R (nc + n)))} {ρ : K R nc}
        {γs : List (K R nc)}
    (h : pieceResidues (nc := nc) v m d Qb Qs Q = some (ρ, γs)) (hQ : Q ≠ 0)
    {β : AlgebraicClosure (Model k n)} (hβ : aeval β (polyVal k Q) = 0) :
    aeval β (polyVal k (polyD v m d)) ≠ 0 ∧
    List.Forall₂ (fun Qj γ => aeval β (polyVal k Qj) =
      cVal k n γ * aeval β (polyVal k (polyD v m d))) Qs γs ∧
    ∃ z : ℤ, aeval β (polyVal k Qb) = (cVal k n ρ + z) * aeval β (polyVal k (polyD v m d)) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have : CharZero (AlgebraicClosure (Model k n)) :=
    charZero_of_injective_algebraMap (algebraMap (Model k n) _).injective
  unfold pieceResidues at h
  dsimp only at h
  split_ifs at h with h1 h2
  simp only [bne_iff_ne, ne_eq, not_not] at h2
  set Dd := polyD v m d
  set inv := DensePoly.scale ((DensePoly.xgcdLeftMonic Dd Q).gcd.coeff 0)⁻¹
    (DensePoly.xgcdLeftMonic Dd Q).left
  have hinv : aeval β (polyVal k Dd) * aeval β (polyVal k inv) = 1 := by
    rw [← map_mul, ← polyVal_mul, ← aeval_mod k hβ, h2, polyVal_one, map_one]
  have hD0 : aeval β (polyVal k Dd) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  split at h
  · exact absurd h (by simp)
  · rename_i γs' hγ
    split at h
    · exact absurd h (by simp)
    · rename_i ss hss
      obtain ⟨ρ', hρ', hpair⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      refine ⟨hD0, ?_, ?_⟩
      · refine (mapM_option_forall₂ hγ).imp fun Qj γ hQj => ?_
        have h3 := congrArg (aeval β) (constOf_some k hQj)
        rw [aeval_mod k hβ, polyVal_mul, map_mul, aeval_C] at h3
        have h3' : aeval β (polyVal k Qj) * aeval β (polyVal k inv) = cVal k n γ := h3
        linear_combination (-aeval β (polyVal k Qj)) * hinv + aeval β (polyVal k Dd) * h3'
      · set S := monicRes Q Qb Dd
        have hS : (listPoly ss).map (cVal k n) = (Bridge.toPolynomial S).map (closureVal k) := by
          have hf := mapM_option_forall₂ hss
          ext i
          rw [coeff_map, coeff_map, coeff_listPoly, Bridge.coeff_toPolynomial]
          by_cases hi : i < S.size
          · have h4 := forall₂_getD (a := (0 : K R (nc + n))) (b := (0 : K R nc)) hf i
              (by simpa using hi)
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
              Option.map_some, Option.getD_some] at h4
            rw [← constValue_some h4, closureVal_ofBase]
          · have hl : ss.length = S.size := by rw [← hf.length_eq]; simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
              DensePoly.coeff_eq_zero_of_size_le S (not_lt.mp hi), map_zero]
            exact (map_zero (closureVal k)).symm
        have hz : aeval β (polyVal k Qb) =
            aeval β (polyVal k Qb) / aeval β (polyVal k Dd) * aeval β (polyVal k Dd) :=
          (div_mul_cancel₀ _ hD0).symm
        have h5 : ((listPoly ss).map (cVal k n)).eval
            (aeval β (polyVal k Qb) / aeval β (polyVal k Dd)) = 0 := by
          rw [hS]
          simp only [S, monicRes, resZ_eq]
          rw [Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C,
            eval_resultant_root k hQ hβ hz, mul_zero]
        obtain ⟨z, hz'⟩ := rhoRep_sound (cVal k n) hρ' h5
        exact ⟨z, by rw [← hz', div_mul_cancel₀ _ hD0]⟩

end Checks

section PolyPart

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- `x` is `κ` plus a proper fraction. -/
def PolyPart (x : L) (κ : F) : Prop :=
  ∃ R E : F[X], E ≠ 0 ∧ R.degree < E.degree ∧
    x = algebraMap F[X] L (C κ) + algebraMap F[X] L R / algebraMap F[X] L E

omit [IsFractionRing F[X] L] in
theorem PolyPart.of_C (c : F) : PolyPart (algebraMap F[X] L (C c)) c :=
  ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem PolyPart.add {x y : L} {κ₁ κ₂ : F} (h₁ : PolyPart x κ₁) (h₂ : PolyPart y κ₂) :
    PolyPart (x + y) (κ₁ + κ₂) := by
  obtain ⟨R₁, E₁, hE₁, hd₁, rfl⟩ := h₁
  obtain ⟨R₂, E₂, hE₂, hd₂, rfl⟩ := h₂
  refine ⟨R₁ * E₂ + R₂ * E₁, E₁ * E₂, mul_ne_zero hE₁ hE₂, ?_, ?_⟩
  · have h1 : (R₁ * E₂).degree < (E₁ * E₂).degree := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hE₂) hd₁
    have h2 : (R₂ * E₁).degree < (E₁ * E₂).degree := by
      rw [degree_mul, degree_mul, add_comm E₁.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hE₁) hd₂
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)
  · have hE₁L := algebraMap_ne_zero (A := F[X]) (F := L) hE₁
    have hE₂L := algebraMap_ne_zero (A := F[X]) (F := L) hE₂
    rw [C_add, map_add, map_add, map_mul, map_mul, map_mul]
    field_simp
    ring

omit [IsFractionRing F[X] L] in
theorem PolyPart.mul_C {x : L} {κ : F} (h : PolyPart x κ) (c : F) :
    PolyPart (algebraMap F[X] L (C c) * x) (c * κ) := by
  obtain ⟨R, E, hE, hd, rfl⟩ := h
  have hdeg : (C c * R).degree < E.degree := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [C_0, zero_mul, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hE)
    · rw [degree_C_mul hc]
      exact hd
  refine ⟨C c * R, E, hE, hdeg, ?_⟩
  rw [C_mul, map_mul, map_mul, mul_add, mul_div_assoc]

theorem PolyPart.sub {x y : L} {κ₁ κ₂ : F} (h₁ : PolyPart x κ₁) (h₂ : PolyPart y κ₂) :
    PolyPart (x - y) (κ₁ - κ₂) := by
  have h := h₁.add (h₂.mul_C (-1))
  rw [C_neg, C_1, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, neg_one_mul,
    ← sub_eq_add_neg] at h
  exact h

theorem PolyPart.sum {ι : Type} (s : Finset ι) {x : ι → L} {κ : ι → F}
    (h : ∀ i ∈ s, PolyPart (x i) (κ i)) : PolyPart (∑ i ∈ s, x i) (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyPart.of_C (L := L) (0 : F)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A polynomial that is `κ` plus a proper fraction is `κ`. -/
theorem PolyPart.eq_C {p : F[X]} {κ : F} (h : PolyPart (algebraMap F[X] L p) κ) : p = C κ := by
  obtain ⟨R, E, hE, hd, he⟩ := h
  have hEL := algebraMap_ne_zero (A := F[X]) (F := L) hE
  have h' : (p - C κ) * E = R := IsFractionRing.injective F[X] L (by
    rw [map_mul, map_sub, he]
    field_simp
    ring)
  by_contra hne
  have hq : p - C κ ≠ 0 := sub_ne_zero.mpr hne
  have := congrArg degree h'
  rw [degree_mul] at this
  have h1 : E.degree ≤ (p - C κ).degree + E.degree :=
    le_add_of_nonneg_left (zero_le_degree_iff.mpr hq)
  rw [this] at h1
  exact absurd hd (not_lt.mpr h1)

/-- `x = Q / d` with `deg Q ≤ deg d` is `Q_{deg d} / lc d` plus a proper fraction. -/
theorem PolyPart.of_div {Q d : F[X]} (hd : d ≠ 0) (hQ : Q.natDegree ≤ d.natDegree) :
    PolyPart (algebraMap F[X] L Q / algebraMap F[X] L d)
      (Q.coeff d.natDegree / d.leadingCoeff) := by
  have hlc : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  refine ⟨Q - C (Q.coeff d.natDegree / d.leadingCoeff) * d, d, hd, ?_, ?_⟩
  · rw [degree_eq_natDegree hd, degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub, coeff_C_mul]
    rcases hj.eq_or_lt with rfl | hlt
    · rw [← leadingCoeff, div_mul_cancel₀ _ hlc, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hlt), coeff_eq_zero_of_natDegree_lt hlt,
        mul_zero, sub_zero]
  · have hdL := algebraMap_ne_zero (A := F[X]) (F := L) hd
    rw [map_sub, map_mul]
    field_simp
    ring

end PolyPart

section Abstract

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- For a monic `G` of degree `N` and `θ′ = t` of degree at most `1`, `D G − N t₁ G` has degree
below `N`, for the coefficient `t₁` of `X` in `t`. -/
theorem degree_delta_monic_sub (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1) {G : F[X]}
    (hG : G.Monic) :
    (polyDelta D t G - C (G.natDegree * t.coeff 1) * G).degree < G.degree := by
  set N := G.natDegree
  have ht' := eq_X_add_C_of_natDegree_le_one ht
  have hle : (polyDelta D t G).natDegree ≤ N := by
    rw [polyDelta_apply]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_coeffDer, coeff_eq_zero_of_natDegree_lt hi, map_zero]
    · rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [derivative_of_natDegree_zero h0, zero_mul, natDegree_zero]
        exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le G
        omega
  have hcoeff : (polyDelta D t G).coeff N = N * t.coeff 1 := by
    rw [polyDelta_apply, coeff_add, coeff_coeffDer, ← leadingCoeff, hG.leadingCoeff,
      Derivation.map_one_eq_zero, zero_add]
    conv_lhs => rw [ht']
    rw [mul_add, mul_comm (C _) X, ← mul_assoc,
      coeff_add, coeff_mul_C, coeff_mul_C, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : N < N + 1), zero_mul, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, coeff_mul_X_zero, zero_mul, Nat.cast_zero, zero_mul]
    · obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [hM, coeff_mul_X, coeff_derivative, ← hM, ← leadingCoeff, hG.leadingCoeff, one_mul, hM]
      push_cast
      ring
  rw [degree_eq_natDegree hG.ne_zero, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub, coeff_C_mul]
  rcases hj.eq_or_lt with rfl | hlt
  · rw [hcoeff, ← leadingCoeff, hG.leadingCoeff, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hle.trans_lt hlt), coeff_eq_zero_of_natDegree_lt hlt,
      mul_zero, sub_zero]

/-- `D G / G` for a monic `G` of degree `N` is `N t₁` plus a proper fraction. -/
theorem PolyPart.logDer_monic (D : Derivation ℤ F F) {t : F[X]} (ht : t.natDegree ≤ 1)
    {G : F[X]} (hG : G.Monic) :
    PolyPart (stepDer D (algebraMap F[X] L t) (algebraMap F[X] L G) / algebraMap F[X] L G)
      (G.natDegree * t.coeff 1) := by
  refine ⟨polyDelta D t G - C (G.natDegree * t.coeff 1) * G, G, hG.ne_zero,
    degree_delta_monic_sub D ht hG, ?_⟩
  have hGL := algebraMap_ne_zero (A := F[X]) (F := L) hG.ne_zero
  rw [stepDer_algebraMap_delta, map_sub, map_mul]
  field_simp
  simp only [map_mul]
  ring

omit [IsFractionRing F[X] L] in
/-- Polynomials with no common root in an algebraic closure are coprime. -/
theorem isCoprime_of_forall_aeval {p q : F[X]} (hp : p ≠ 0)
    (h : ∀ β : AlgebraicClosure F, aeval β p = 0 → aeval β q ≠ 0) : IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  by_contra hu
  have hg0 : EuclideanDomain.gcd p q ≠ 0 := fun h0 =>
    hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) _
    (degree_pos_of_ne_zero_of_nonunit hg0 hu).ne'
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right p q
  refine h β ?_ ?_
  · rw [ha, map_mul, hβ, zero_mul]
  · rw [hb, map_mul, hβ, zero_mul]

end Abstract

section LogDerivInt

variable {F : Type} [Field F] {D : Derivation ℤ F F}

theorem IsLogDeriv.intCast_mul {x : F} (hx : IsLogDeriv D x) (j : ℤ) :
    IsLogDeriv D ((j : F) * x) := by
  rcases Int.eq_nat_or_neg j with ⟨a, rfl | rfl⟩
  · exact_mod_cast hx.natCast_mul a
  · rw [Int.cast_neg, neg_mul, Int.cast_natCast]
    exact (hx.natCast_mul a).neg

theorem IsLogDeriv.sum {ι : Type} (s : Finset ι) {x : ι → F} (h : ∀ i ∈ s, IsLogDeriv D (x i)) :
    IsLogDeriv D (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLogDeriv_zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isLogDeriv_logDer {z : F} (hz : z ≠ 0) : IsLogDeriv D (D z / z) :=
  ⟨z, hz, by rw [div_mul_cancel₀ _ hz]⟩

end LogDerivInt

section Sound

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
theorem forall₂_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b => f a = g b) l l' → l.map f = l'.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h hl => by
    rw [List.map_cons, List.map_cons, h, forall₂_map_eq hl]

omit [CharZero R] in
theorem coeff_one_polyVal_deriv : (polyVal k m.deriv).coeff 1 = K.val k m.logDer := by
  cases m with
  | prim w₀ =>
    change (polyVal k (DensePoly.C w₀)).coeff 1 = K.val k 0
    rw [polyVal_C, coeff_C_succ, map_zero]
  | hexp w₀ =>
    change (polyVal k (DensePoly.monomial 1 w₀)).coeff 1 = K.val k w₀
    rw [polyVal_monomial, coeff_monomial_same]

/-- `Q_b + Σⱼ λⱼ Qⱼ` in the model, for `quots = Q_b :: Q₁ :: …`. -/
noncomputable def comboPoly (quots : List (DensePoly (K R (nc + n)))) (ls : List ℤ) :
    (Model k n)[X] :=
  polyVal k (quots.headD 0) +
    listDot (ls.map fun a : ℤ => C (a : Model k n)) (quots.tail.map (polyVal k))

omit [CharZero R] in
theorem aeval_comboPoly (quots : List (DensePoly (K R (nc + n)))) (ls : List ℤ)
    (β : AlgebraicClosure (Model k n)) :
    aeval β (comboPoly k quots ls) = aeval β (polyVal k (quots.headD 0)) +
      listDot (ls.map fun a : ℤ => (a : AlgebraicClosure (Model k n)))
        (quots.tail.map fun Q => aeval β (polyVal k Q)) := by
  rw [comboPoly, map_add]
  congr 1
  have h := listDot_map (aeval β : (Model k n)[X] →ₐ[Model k n] _).toRingHom
    (ls.map fun a : ℤ => C (a : Model k n)) (quots.tail.map (polyVal k))
  change (aeval β).toRingHom _ = _
  rw [← h, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp

omit [CharZero R] in
theorem natDegree_comboPoly_le {quots : List (DensePoly (K R (nc + n)))} (ls : List ℤ) {N : ℕ}
    (hdeg : ∀ Q ∈ quots, (polyVal k Q).natDegree ≤ N) : (comboPoly k quots ls).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hQ : ∀ Q ∈ quots, (polyVal k Q).coeff j = 0 := fun Q hQ =>
    coeff_eq_zero_of_natDegree_lt ((hdeg Q hQ).trans_lt hj)
  have hz : (quots.tail.map (polyVal k)).map (·.coeff j) =
      (quots.tail.map (polyVal k)).map fun _ => (0 : Model k n) := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨Q, hQt, rfl⟩ := List.mem_map.mp hp
    exact hQ Q (List.mem_of_mem_tail hQt)
  have hcoeff : ∀ (cs : List (Model k n)) (ps : List (Model k n)[X]),
      (listDot (cs.map C) ps).coeff j = listDot cs (ps.map (·.coeff j)) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro ps
      cases ps with
      | nil => simp
      | cons p ps => simp [ih, coeff_C_mul]
  have hb : (polyVal k (quots.headD 0)).coeff j = 0 := by
    cases quots with
    | nil => simp [polyVal_zero]
    | cons Q qs => exact hQ Q List.mem_cons_self
  rw [comboPoly, coeff_add, hb, zero_add, show (ls.map fun a : ℤ => C (a : Model k n)) =
    (ls.map fun a : ℤ => (a : Model k n)).map C by rw [List.map_map]; rfl, hcoeff, hz,
    listDot_map_zero]

/-- Where the residue rows hold at integers, every residue at a root `β` of `d` is an integer. -/
theorem residueRows_residues [RationalRelations (K R nc)] {d : DensePoly (K R (nc + n))}
    (hd0 : d ≠ 0)
    {quots : List (DensePoly (K R (nc + n)))} {logs : List (K R (nc + (n + 1)))}
        {rows : List (List (K R nc))}
    (hr : residueRows (nc := nc) v m d quots logs = some rows) (es ls : List ℤ)
    (hes : es.length = rows.length)
    (hrows : ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
      ((1 :: es ++ ls).map fun a : ℤ => (a : k)) = 0)
    {β : AlgebraicClosure (Model k n)} (hβ : aeval β (polyVal k d) = 0) :
    aeval β (polyVal k (polyD v m d)) ≠ 0 ∧ ∃ r : ℤ,
      aeval β (comboPoly k quots ls) = r * aeval β (polyVal k (polyD v m d)) := by
  unfold residueRows at hr
  dsimp only at hr
  split at hr
  · exact absurd hr (by simp)
  · rename_i rs hrs
    simp only [Option.some.injEq] at hr
    subst hr
    obtain ⟨P, hP, hPβ⟩ := (pieces_spec k hd0 logs).2 β hβ
    have hf := mapM_option_forall₂ hrs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    have hlen := hf.length_eq
    have hi' : i < rs.length := hlen ▸ hi
    have hpr : pieceResidues (nc := nc) v m d (quots.headD 0) quots.tail (pieces d logs)[i] =
        some (rs[i].1, rs[i].2) := (List.forall₂_iff_get.mp hf).2 i hi hi'
    obtain ⟨hD0, hγ, z, hz⟩ := pieceResidues_sound k v m hpr
      ((pieces_spec k hd0 logs).1 _ (List.getElem_mem hi)).1 hPβ
    refine ⟨hD0, es.getD i 0 + z, ?_⟩
    have hmem : rs[i].1 :: (unitRow (nc := nc) rs.length i).map (- ·) ++ rs[i].2 ∈
        ((List.range rs.length).zip rs).map fun irs =>
          irs.2.1 :: (unitRow (nc := nc) rs.length irs.1).map (- ·) ++ irs.2.2 :=
      List.mem_map.mpr ⟨(i, rs[i]), List.mem_iff_getElem.mpr ⟨i, by simp [hi'], by simp⟩, rfl⟩
    have hrow := hrows _ hmem
    have hesl : es.length = rs.length := by rw [hes]; simp
    rw [List.map_append, List.map_append, listDot_append (by simp [hesl, unitRow]), List.map_cons,
      List.map_cons, listDot_cons, listDot_neg_left, listDot_unitRow hi' _ (by simp [hesl]),
      Int.cast_one, mul_one] at hrow
    set ψ := (algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
      (algebraMap k (Model k n))
    have hrow' := congrArg ψ hrow
    rw [map_add, map_add, map_neg, ← listDot_map, map_zero, List.map_map, List.map_map,
      getD_map_of_zero _ 0 _ (by simp), map_intCast] at hrow'
    have hψ : ∀ c : K R nc, ψ (algebraMap (K R nc) k c) = cVal k n c := fun c => rfl
    have hγs : (rs[i].2.map (ψ ∘ algebraMap (K R nc) k)) = rs[i].2.map (cVal k n) :=
      List.map_congr_left fun c _ => hψ c
    have hls : (ls.map (ψ ∘ fun a : ℤ => (a : k))) =
        ls.map fun a : ℤ => (a : AlgebraicClosure (Model k n)) :=
      List.map_congr_left fun a _ => by simp [ψ]
    rw [hγs, hls, hψ] at hrow'
    rw [aeval_comboPoly, hz, forall₂_map_eq (f := fun Q => aeval β (polyVal k Q))
      (g := fun γ => cVal k n γ * aeval β (polyVal k (polyD v m d))) hγ, listDot_map_mul_left,
      listDot_comm]
    push_cast
    linear_combination aeval β (polyVal k (polyD v m d)) * hrow'

/-- **Soundness of the integer residues.** Where the residue rows hold at integers `(1, e, λ)`,
`x = (Q_b + Σⱼ λⱼ Qⱼ) / d` is `x₀` plus a logarithmic derivative, up to an integer multiple of
`θ′/θ`: its residues are integers, so `x − Σ_r r G_r′/G_r` is a polynomial for `G_r = gcd(d,
Q_x − r D d)` made monic, and comparing polynomial parts gives `x₀ − E θ′/θ`. -/
theorem residueRows_sound [RationalRelations (K R nc)] {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0)
    (hd : Squarefree (polyVal k d)) {quots : List (DensePoly (K R (nc + n)))}
        {logs : List (K R (nc + (n + 1)))}
    {rows : List (List (K R nc))} (hr : residueRows (nc := nc) v m d quots logs = some rows)
    (hdeg : ∀ Q ∈ quots, (polyVal k Q).natDegree ≤ (polyVal k d).natDegree)
    (es ls : List ℤ) (hes : es.length = rows.length)
    (hrows : ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
      ((1 :: es ++ ls).map fun a : ℤ => (a : k)) = 0) :
    ∃ E : ℤ, IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
      (algebraMap (Model k n)[X] (Model k (n + 1)) (comboPoly k quots ls) /
          algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k d) -
        algebraMap (Model k n)[X] (Model k (n + 1))
          (C ((comboPoly k quots ls).coeff (polyVal k d).natDegree / (polyVal k d).leadingCoeff)) +
        (E : Model k (n + 1)) *
          algebraMap (Model k n)[X] (Model k (n + 1)) (C (K.val k m.logDer))) := by
  classical
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  set Qx := comboPoly k quots ls with hQx
  set dd := polyVal k d with hdd
  set δ := polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv)
  set alg := algebraMap (Model k n)[X] (Model k (n + 1))
  have hdd0 : dd ≠ 0 := polyVal_ne_zero k hd0
  have hres : ∀ β : AlgebraicClosure (Model k n), aeval β dd = 0 →
      aeval β (δ dd) ≠ 0 ∧ ∃ r : ℤ, aeval β Qx = r * aeval β (δ dd) := by
    intro β hβ
    obtain ⟨h1, r, h2⟩ := residueRows_residues k v m hd0 hr es ls hes hrows hβ
    rw [polyVal_polyD] at h1 h2
    exact ⟨h1, r, h2⟩
  have hcop : IsCoprime dd (δ dd) := isCoprime_of_forall_aeval hdd0 fun β hβ => (hres β hβ).1
  choose! rfun hrfun using fun β hβ => (hres β hβ).2
  set g : ℤ → (Model k n)[X] := fun r => EuclideanDomain.gcd dd (Qx - C (r : Model k n) * δ dd)
  set G : ℤ → (Model k n)[X] := fun r => g r * C (g r).leadingCoeff⁻¹
  have hg0 : ∀ r, g r ≠ 0 := fun r h0 => hdd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hGm : ∀ r, (G r).Monic := fun r => monic_mul_leadingCoeff_inv (hg0 r)
  have hGg : ∀ r, G r ∣ g r := fun r => ⟨C (g r).leadingCoeff, by
    simp only [G]
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr (hg0 r)), C_1, mul_one]⟩
  set Zs : Finset ℤ :=
    (dd.map (algebraMap (Model k n) (AlgebraicClosure (Model k n)))).roots.toFinset.image rfun
  set s : Finset (Model k n × (Model k n)[X]) := Zs.image fun r : ℤ => ((r : Model k n), G r)
  have hfinj : Function.Injective fun r : ℤ => ((r : Model k n), G r) := fun r r' h =>
    Int.cast_injective (congrArg Prod.fst h)
  have hinj : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hy
    rw [Int.cast_injective hxy]
  have hdvd : ∀ x ∈ s, x.2 ∣ dd ∧ x.2 ∣ Qx - C x.1 * δ dd := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hGg r).trans (EuclideanDomain.gcd_dvd_left _ _),
      (hGg r).trans (EuclideanDomain.gcd_dvd_right _ _)⟩
  have hcover : ∀ β : AlgebraicClosure (Model k n), aeval β dd = 0 →
      ∃ x ∈ s, aeval β x.2 = 0 := by
    intro β hβ
    refine ⟨((rfun β : Model k n), G (rfun β)), Finset.mem_image.mpr ⟨rfun β,
      Finset.mem_image.mpr ⟨β, ?_, rfl⟩, rfl⟩, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hdd0), IsRoot, eval_map,
        ← aeval_def]
      exact hβ
    · have hq : aeval β (Qx - C (rfun β : Model k n) * δ dd) = 0 := by
        rw [map_sub, map_mul, aeval_C, hrfun β hβ, map_intCast, sub_self]
      have hgb : aeval β (g (rfun β)) = 0 := by
        simp only [g]
        rw [EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul, hβ, hq, zero_mul,
          zero_mul, add_zero]
      simp only [G]
      rw [map_mul, hgb, zero_mul]
  obtain ⟨q, hq⟩ := exists_poly_of_residues (L := Model k (n + 1))
    (D := modelDer fun i => K.val k (v i)) (t := polyVal k m.deriv) hd hcop s hinj hdvd hcover
  set Y := ∑ x ∈ s, alg (C x.1) * (stepDer (modelDer fun i => K.val k (v i))
    (alg (polyVal k m.deriv)) (alg x.2) / alg x.2) with hY
  have ht := natDegree_polyVal_deriv_le k m
  have hXp := PolyPart.of_div (L := Model k (n + 1)) hdd0 (natDegree_comboPoly_le k ls hdeg)
  have hYp : PolyPart Y (∑ x ∈ s, x.1 * (x.2.natDegree * (polyVal k m.deriv).coeff 1)) := by
    refine PolyPart.sum s fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact (PolyPart.logDer_monic _ ht (hGm r)).mul_C _
  have hqC := PolyPart.eq_C (by rw [← hq]; exact hXp.sub hYp)
  set E : ℤ := ∑ r ∈ Zs, r * (G r).natDegree
  have hE : (∑ x ∈ s, x.1 * (x.2.natDegree * (polyVal k m.deriv).coeff 1)) =
      (E : Model k n) * K.val k m.logDer := by
    rw [Finset.sum_image fun r _ r' _ h => hfinj h, coeff_one_polyVal_deriv]
    simp only [E]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  refine ⟨E, ?_⟩
  have hYeq : alg Qx / alg dd - alg (C (Qx.coeff dd.natDegree / dd.leadingCoeff)) +
      (E : Model k (n + 1)) * alg (C (K.val k m.logDer)) = Y := by
    have h1 := congrArg alg hqC
    rw [← hq, hE, C_sub, map_sub] at h1
    rw [← hQx] at h1
    rw [← map_intCast alg, ← map_intCast (C : Model k n →+* (Model k n)[X]), ← map_mul alg,
      ← C_mul]
    linear_combination h1
  rw [hYeq, hY, modelDer_tower v m k]
  refine IsLogDeriv.sum s fun x hx => ?_
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
  have hGL : alg (G r) ≠ 0 := algebraMap_ne_zero (hGm r).ne_zero
  simp only [map_intCast]
  exact (isLogDeriv_logDer hGL).intCast_mul r

end Sound

section IntRoots

variable {M : Type} [CommRing M]

theorem eval_listPoly_sum (cs : List M) (x : M) :
    (listPoly cs).eval x = ∑ i ∈ Finset.range cs.length, cs.getD i 0 * x ^ i := by
  induction cs with
  | nil => simp [listPoly]
  | cons c cs ih =>
    rw [listPoly, eval_add, eval_C, eval_mul, eval_X, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The coefficients with alternating signs: the polynomial at `−x`. -/
theorem eval_listPoly_alt (cs : List M) (x : M) :
    (listPoly ((List.range cs.length).map fun i => (-1) ^ i * cs.getD i 0)).eval x =
      (listPoly cs).eval (-x) := by
  rw [eval_listPoly_sum, eval_listPoly_sum, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hi),
    Option.map_some, Option.getD_some, neg_pow]
  ring

theorem listPoly_alt_ne_zero {cs : List M} (h : listPoly cs ≠ 0) :
    listPoly ((List.range cs.length).map fun i => (-1) ^ i * cs.getD i 0) ≠ 0 := by
  intro h0
  apply h
  ext i
  have h1 := congrArg (·.coeff i) h0
  simp only [coeff_listPoly, coeff_zero] at h1 ⊢
  by_cases hil : i < cs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hil, Option.map_some, Option.getD_some] at h1
    exact ((isUnit_neg_one (α := M)).pow i).mul_right_eq_zero.mp h1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hil), Option.getD_none]

end IntRoots

section IntRootsK

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} [CharZero R] [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]

/-- `intRoots` finds exactly the integer roots of a nonzero `Σᵢ cᵢ zⁱ`. -/
theorem mem_intRoots {cs : List (K R nc)} (hcs : listPoly cs ≠ 0) (t : ℤ) :
    t ∈ intRoots cs ↔ (listPoly cs).eval (t : K R nc) = 0 := by
  have halt := listPoly_alt_ne_zero hcs
  unfold intRoots
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [natRoots_mem hcs, ← eval_listPoly] at ha
      exact_mod_cast ha
    · rw [natRoots_mem halt, ← eval_listPoly, eval_listPoly_alt] at ha
      push_cast
      exact ha
  · intro h
    rcases le_or_gt 0 t with h0 | h0
    · refine Or.inl ⟨t.toNat, ?_, Int.toNat_of_nonneg h0⟩
      rw [natRoots_mem hcs, ← eval_listPoly]
      have : ((t.toNat : ℕ) : K R nc) = (t : K R nc) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [this]
      exact h
    · refine Or.inr ⟨(-t).toNat, ?_, by omega⟩
      rw [natRoots_mem halt, ← eval_listPoly, eval_listPoly_alt]
      have : -(((-t).toNat : ℕ) : K R nc) = (t : K R nc) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [this]
      exact h

/-- `rhoRep` finds a root of `S = ∏_{a ∈ M} (z − a)` when the roots differ by integers: the roots
`N a + s_{N−1}` of `T` are integers, all found and congruent modulo `N`, and `T` divides
`∏ (z − t)^N` over them. -/
theorem rhoRep_complete {M : Multiset (K R nc)} (hM : M ≠ 0)
    (hcong : ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, a - b = z) {ss : List (K R nc)}
    (hss : listPoly ss = (M.map fun a => X - C a).prod)
    (hlen : ss.length = Multiset.card M + 1) :
    ∃ ρ ∈ M, rhoRep ss = some ρ := by
  classical
  set N := Multiset.card M with hN
  have hN0 : N ≠ 0 := fun h => hM (Multiset.card_eq_zero.mp h)
  have hNK : (N : K R nc) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  set Pc := (M.map fun a => X - C a).prod with hPc
  have hPm : Pc.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hPdeg : Pc.natDegree = N := natDegree_multiset_prod_X_sub_C_eq_card M
  have hcoeff : ∀ i, ss.getD i 0 = Pc.coeff i := fun i => by rw [← hss, coeff_listPoly]
  have hlast : ss.getLast? = some 1 := by
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.some.injEq, ← hPm.leadingCoeff, leadingCoeff,
      hPdeg, ← hcoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have hs : ss.getD (N - 1) 0 = -M.sum := by
    rw [hcoeff, ← hPdeg, ← nextCoeff_of_natDegree_pos (by omega), hPc,
      multiset_prod_X_sub_C_nextCoeff]
  choose! zf hzf using hcong
  set tf : K R nc → ℤ := fun a => (M.map (zf a)).sum with htfdef
  have htf : ∀ a ∈ M, (N : K R nc) * a + ss.getD (N - 1) 0 = tf a := by
    intro a ha
    have h1 : (N : K R nc) * a = (M.map fun _ => a).sum := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have h2 : (M.map fun b => a - b).sum = ((M.map (zf a)).sum : K R nc) := by
      rw [Int.cast_multiset_sum, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => hzf a ha b hb)
    have h3 : (M.map fun b => a - b).sum = (M.map fun _ => a).sum - M.sum := by
      rw [Multiset.sum_map_sub, Multiset.map_id']
    rw [hs, h1, ← sub_eq_add_neg, ← h3, h2]
  set T := shiftRoots ss with hT
  have hTpoly : Bridge.toPolynomial T = (M.map fun a => X - C ((tf a : ℤ) : K R nc)).prod := by
    apply Polynomial.funext
    intro τ
    have h := eval_shiftRoots (RingHom.id (K R nc)) ss ((τ - ss.getD (N - 1) 0) / N)
    have hτ : (N : K R nc) * ((τ - ss.getD (N - 1) 0) / N) + ss.getD (N - 1) 0 = τ := by
      field_simp
      ring
    rw [Polynomial.map_id, Polynomial.map_id, hlen, Nat.add_sub_cancel, hss,
      RingHom.id_apply, hτ] at h
    rw [hT, h, eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    rw [← htf a ha]
    field_simp
    ring
  have hT0 : Bridge.toPolynomial T ≠ 0 := by
    rw [hTpoly]
    exact (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C _).ne_zero
  set cs := (List.range T.size).map T.coeff
  have hcsT : listPoly cs = Bridge.toPolynomial T := listPoly_coeffs T
  have hroots : ∀ t : ℤ, t ∈ intRoots cs ↔ ∃ a ∈ M, t = tf a := by
    intro t
    rw [mem_intRoots (hcsT ▸ hT0) t, hcsT, hTpoly, eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map, Multiset.mem_map]
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero, Int.cast_inj]
  obtain ⟨a₁, ha₁⟩ := Multiset.exists_mem_of_ne_zero hM
  obtain ⟨t₀, ts, hcons⟩ : ∃ t₀ ts, intRoots cs = t₀ :: ts := by
    cases h : intRoots cs with
    | nil => exact absurd (h ▸ (hroots (tf a₁)).mpr ⟨a₁, ha₁, rfl⟩) List.not_mem_nil
    | cons t₀ ts => exact ⟨t₀, ts, rfl⟩
  obtain ⟨a₀, ha₀, ht₀⟩ := (hroots t₀).mp (hcons ▸ List.mem_cons_self)
  set rs := (t₀ :: ts).filter fun t => (t - t₀) % (N : ℤ) == 0
  have hrs : ∀ a ∈ M, tf a ∈ rs := by
    intro a ha
    refine List.mem_filter.mpr ⟨hcons ▸ (hroots _).mpr ⟨a, ha, rfl⟩, ?_⟩
    have h1 : ((tf a - t₀ : ℤ) : K R nc) = ((N * zf a a₀ : ℤ) : K R nc) := by
      push_cast
      rw [ht₀, ← htf a ha, ← htf a₀ ha₀, ← hzf a ha a₀ ha₀]
      ring
    rw [Int.cast_inj.mp h1, Int.mul_emod_right]
    rfl
  have hdvd : Bridge.toPolynomial T ∣ Bridge.toPolynomial
      ((rs.map fun t => polyPow (linFactor ((t : ℤ) : K R nc)) N).foldr (· * ·) 1) := by
    set Mt := M.map fun a => ((tf a : ℤ) : K R nc)
    have hle : Mt ≤ N • Mt.dedup := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_nsmul, Multiset.count_dedup]
      split_ifs with hx
      · rw [mul_one]
        exact (Multiset.count_le_card x Mt).trans (by simp [Mt, N])
      · rw [Multiset.count_eq_zero.mpr hx]
        exact Nat.zero_le _
    have hsub : Mt.dedup ≤ ((rs.map fun t : ℤ => (t : K R nc) : List (K R nc)) : Multiset _) := by
      rw [Multiset.le_iff_subset (Multiset.nodup_dedup Mt)]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_dedup.mp hx)
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨tf a, hrs a ha, rfl⟩)
    rw [hTpoly, toPolynomial_foldr_mul, List.map_map]
    have h1 : (M.map fun a => X - C ((tf a : ℤ) : K R nc)).prod =
        (Mt.map fun c => X - C c).prod := by
      rw [Multiset.map_map]
      rfl
    have h2 :
        ((rs.map (Bridge.toPolynomial ∘ fun t : ℤ => polyPow (linFactor (t : K R nc)) N)).prod) =
        (((rs.map fun t : ℤ => (t : K R nc) : List (K R nc)) : Multiset _).map
          fun c => X - C c).prod ^ N := by
      have hpow : ∀ l : List ℤ, ((l.map fun t : ℤ => X - C (t : K R nc)).prod) ^ N =
          (l.map fun t : ℤ => (X - C (t : K R nc)) ^ N).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
            mul_pow, ih]
      rw [Multiset.map_coe, Multiset.prod_coe, List.map_map]
      simp only [Function.comp_def]
      rw [hpow]
      refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
      simp [toPolynomial_polyPow, toPolynomial_linFactor]
    rw [h1, h2]
    refine (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans ?_
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
    exact pow_dvd_pow_of_dvd (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)) N
  refine ⟨a₀, ha₀, ?_⟩
  have hmod :
      (rs.map fun t => polyPow (linFactor ((t : ℤ) : K R nc)) N).foldr (· * ·) 1 % T = 0 := by
    apply Bridge.toPolynomial_injective
    rw [Bridge.toPolynomial_mod, Bridge.toPolynomial_zero]
    exact EuclideanDomain.mod_eq_zero.mpr hdvd
  unfold rhoRep
  simp only [hlen, Nat.add_sub_cancel, hlast, bne_self_eq_false, Bool.or_false, beq_iff_eq, hN0,
    ite_false, ← hT]
  rw [hcons]
  dsimp only
  have hc : (List.foldr (· * ·) 1 (List.map (fun t => polyPow (linFactor ((t : ℤ) : K R nc)) N)
      ((t₀ :: ts).filter fun t => (t - t₀) % (N : ℤ) == 0)) % T != 0) = false :=
    bne_eq_false_iff_eq.mpr hmod
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [ht₀, ← htf a₀ ha₀]
  field_simp
  ring

end IntRootsK

section Chain

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R] {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k]

open Hex

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem mult_pos_iff {F : Type} [Field F] {p : F[X]} (hp : p ≠ 0) (t : AlgebraicClosure F) :
    0 < mult t p ↔ aeval t p = 0 := by
  unfold mult
  rw [rootMultiplicity_pos (Polynomial.map_ne_zero hp), IsRoot, eval_map, ← aeval_def]

theorem size_gcd_derivative_lt {p : DensePoly (K R (nc + n))} (hp : p ≠ 0) (h1 : 1 < p.size) :
    (gcdMonic p p.derivative).size < p.size := by
  have hp0 := toPolynomial_ne_zero.mpr hp
  have hd0 : p.derivative ≠ 0 := by
    intro h0
    have h2 := congrArg Bridge.toPolynomial h0
    rw [Bridge.toPolynomial_derivative, Bridge.toPolynomial_zero] at h2
    have h3 := derivative_eq_zero.mp h2
    have h4 := size_eq_natDegree_add_one hp0
    omega
  have hg0 := toPolynomial_gcd_ne_zero_right (p := p) hd0
  have hgd := toPolynomial_gcd_dvd_right p p.derivative
  have h5 := natDegree_le_of_dvd hgd (toPolynomial_ne_zero.mpr hd0)
  rw [Bridge.toPolynomial_derivative] at h5
  have h6 := natDegree_derivative_le (Bridge.toPolynomial p)
  have h7 := size_eq_natDegree_add_one hp0
  rw [size_eq_natDegree_add_one hg0]
  omega

/-- Two points that agree on the roots of the chain of `p` have the same multiplicity in `p`. -/
theorem mult_eq_of_multChain [CharZero (Model k n)] :
    ∀ (fuel : ℕ) (p : DensePoly (K R (nc + n))), p ≠ 0 → p.size ≤ fuel →
      ∀ t t' : AlgebraicClosure (Model k n), (∀ A ∈ multChain fuel p,
        (aeval t (polyVal k A) = 0 ↔ aeval t' (polyVal k A) = 0)) →
        mult t (polyVal k p) = mult t' (polyVal k p)
  | 0, p, hp, hs, _, _, _ => absurd ((DensePoly.size_eq_zero_iff p).mp (by omega)) hp
  | fuel + 1, p, hp, hs, t, t', h => by
    unfold multChain at h
    split_ifs at h with h1
    · have hdeg : (polyVal k p).natDegree = 0 := by rw [natDegree_polyVal]; omega
      rw [mult_eq_zero_of_natDegree_eq_zero hdeg, mult_eq_zero_of_natDegree_eq_zero hdeg]
    · have hg := gcd_ne_zero_left (q := p.derivative) hp
      have hgs := size_gcd_derivative_lt hp (by omega)
      have ih := mult_eq_of_multChain fuel _ hg (by omega) t t'
        fun A hA => h A (List.mem_cons_of_mem _ hA)
      rw [mult_polyVal_gcd_derivative k hp, mult_polyVal_gcd_derivative k hp] at ih
      have hroot := h p List.mem_cons_self
      rw [← mult_pos_iff (polyVal_ne_zero k hp), ← mult_pos_iff (polyVal_ne_zero k hp)] at hroot
      omega

omit [CharZero R] in
/-- After a refinement by `a` of squarefree pieces, the roots of each part are all roots of `a`
or none. -/
theorem refineBy_split (a : DensePoly (K R (nc + n))) (Ps : List (DensePoly (K R (nc + n))))
    (hPs : ∀ Q ∈ Ps, Q ≠ 0 ∧ ∀ t, mult t (polyVal k Q) ≤ 1) {P : DensePoly (K R (nc + n))}
    (hP : P ∈ refineBy a Ps) :
    (∃ Q ∈ Ps, polyVal k P ∣ polyVal k Q) ∧
      ∀ t t' : AlgebraicClosure (Model k n), aeval t (polyVal k P) = 0 →
        aeval t' (polyVal k P) = 0 → (aeval t (polyVal k a) = 0 ↔ aeval t' (polyVal k a) = 0) := by
  simp only [refineBy, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false] at hP
  obtain ⟨Q, hQ, hPQ, -⟩ := hP
  obtain ⟨hQ0, hQm⟩ := hPs Q hQ
  have hg0 := gcd_ne_zero_left (q := a) hQ0
  have hgQ := toPolynomial_gcd_dvd_left Q a
  rcases hPQ with rfl | rfl
  · refine ⟨⟨Q, hQ, Polynomial.map_dvd _ hgQ⟩, fun t t' ht ht' => ?_⟩
    have hga := Polynomial.map_dvd (K.val k) (toPolynomial_gcd_dvd_right Q a)
    obtain ⟨c, hc⟩ := hga
    change aeval t (polyVal k a) = 0 ↔ aeval t' (polyVal k a) = 0
    rw [show polyVal k a = polyVal k (gcdMonic Q a) * c from hc, map_mul, map_mul, ht, ht',
      zero_mul, zero_mul]
  · refine ⟨⟨Q, hQ, Polynomial.map_dvd _ (toPolynomial_div_dvd hg0 hgQ)⟩, ?_⟩
    by_cases ha : a = 0
    · intro t t' _ _
      rw [ha, polyVal_zero, map_zero, map_zero]
    · have hnot : ∀ t : AlgebraicClosure (Model k n),
          aeval t (polyVal k (Q / gcdMonic Q a)) = 0 → aeval t (polyVal k a) ≠ 0 := by
        intro t ht hat
        have hq0 := div_ne_zero_of_dvd hQ0 hg0 hgQ
        rw [← mult_pos_iff (polyVal_ne_zero k hq0), mult_polyVal_div k hQ0 hg0 hgQ,
          mult_polyVal_gcd k hQ0 ha] at ht
        rw [← mult_pos_iff (polyVal_ne_zero k ha)] at hat
        have := hQm t
        omega
      intro t t' ht ht'
      exact ⟨fun h => absurd h (hnot t ht), fun h => absurd h (hnot t' ht')⟩

theorem mult_le_of_dvd' {p q : (Model k n)[X]} (hp : p ≠ 0) (hq : q ≠ 0) (h : p ∣ q)
    (t : AlgebraicClosure (Model k n)) : mult t p ≤ mult t q :=
  (dvd_iff_mult_le hp hq).mp h t

omit [CharZero R] in
/-- Refinements of squarefree pieces: every piece has its roots all roots of each refiner, or
none. -/
theorem foldr_refineBy_split [CharZero (Model k n)] (D : DensePoly (K R (nc + n))) (hD0 : D ≠ 0)
    (hD : Squarefree (polyVal k D)) (init : List (DensePoly (K R (nc + n))))
    (hinit : ∀ P ∈ init, P ≠ 0 ∧ Bridge.toPolynomial P ∣ Bridge.toPolynomial D) :
    ∀ as : List (DensePoly (K R (nc + n))), ∀ P ∈ as.foldr refineBy init, ∀ a ∈ as,
      ∀ t t' : AlgebraicClosure (Model k n), aeval t (polyVal k P) = 0 →
        aeval t' (polyVal k P) = 0 → (aeval t (polyVal k a) = 0 ↔ aeval t' (polyVal k a) = 0)
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | b :: as, P, hP, a, ha => by
    have hmD := (squarefree_iff_mult (polyVal_ne_zero k hD0)).mp hD
    have hPs : ∀ Q ∈ as.foldr refineBy init, Q ≠ 0 ∧ ∀ t, mult t (polyVal k Q) ≤ 1 := by
      intro Q hQ
      obtain ⟨hQ0, hQD⟩ := (foldr_refineBy_spec k D init hinit as).1 Q hQ
      exact ⟨hQ0, fun t => (mult_le_of_dvd' k (polyVal_ne_zero k hQ0) (polyVal_ne_zero k hD0)
        (Polynomial.map_dvd _ hQD) t).trans (hmD t)⟩
    rw [List.foldr_cons] at hP
    obtain ⟨⟨Q, hQ, hPQ⟩, hsplit⟩ := refineBy_split k b _ hPs hP
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hsplit
    · intro t t' ht ht'
      obtain ⟨c, hc⟩ := hPQ
      have hroot : ∀ s : AlgebraicClosure (Model k n), aeval s (polyVal k P) = 0 →
          aeval s (polyVal k Q) = 0 := fun s hs => by rw [hc, map_mul, hs, zero_mul]
      exact foldr_refineBy_split D hD0 hD init hinit as Q hQ a ha' t t' (hroot t ht) (hroot t' ht')

/-- On a piece, every `ℓₖ` has a single order: its numerator and denominator have the same
multiplicity at all the roots. -/
theorem mult_split_const {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0)
    (hd : Squarefree (polyVal k d))
    {logs : List (K R (nc + (n + 1)))} {P : DensePoly (K R (nc + n))} (hP : P ∈ pieces d logs)
    {ℓ : K R (nc + (n + 1))} (hℓ : ℓ ∈ logs) (hℓ0 : ℓ ≠ 0) {t t' : AlgebraicClosure (Model k n)}
    (ht : aeval t (polyVal k P) = 0) (ht' : aeval t' (polyVal k P) = 0) :
    mult t (polyVal k (K.split ℓ).1) = mult t' (polyVal k (K.split ℓ).1) ∧
      mult t (polyVal k (K.split ℓ).2) = mult t' (polyVal k (K.split ℓ).2) := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hinit : ∀ Q ∈ [d].filter (fun P => 1 < P.size),
      Q ≠ 0 ∧ Bridge.toPolynomial Q ∣ Bridge.toPolynomial d := by
    intro Q hQ
    rw [List.mem_singleton.mp (List.mem_filter.mp hQ).1]
    exact ⟨hd0, dvd_rfl⟩
  have hsplit := foldr_refineBy_split k d hd0 hd _ hinit (refiners logs) P hP
  have hN0 : (K.split ℓ).1 ≠ 0 := by
    intro h0
    apply hℓ0
    apply K.val_injective k
    rw [val_eq_split, h0, polyVal_zero, map_zero, zero_div, map_zero]
  have hmem : ∀ A, A ∈ multChain (K.split ℓ).1.size (K.split ℓ).1 ∨
      A ∈ multChain (K.split ℓ).2.size (K.split ℓ).2 → A ∈ refiners logs := fun A hA =>
    List.mem_flatMap.mpr ⟨ℓ, hℓ, List.mem_append.mpr hA⟩
  exact ⟨mult_eq_of_multChain k _ _ hN0 le_rfl t t' fun A hA =>
      hsplit A (hmem A (Or.inl hA)) t t' ht ht',
    mult_eq_of_multChain k _ _ (split_snd_ne_zero ℓ) le_rfl t t' fun A hA =>
      hsplit A (hmem A (Or.inr hA)) t t' ht ht'⟩

end Chain

section Local

variable {F L : Type} [Field F] [Field L] [Algebra F[X] L] [IsFractionRing F[X] L]

/-- At a root `t` of an irreducible factor `P` of a squarefree `d`: if `x d = Q` and
`x − c D P / P` is integral at `P`, then `Q(t) = c (D d)(t)`. -/
theorem aeval_eq_of_integralAt (D₀ : Derivation ℤ F F) (θ' : F[X]) {x : L} {dd Qx P : F[X]}
    (hdd : Squarefree dd) (hx : x * algebraMap F[X] L dd = algebraMap F[X] L Qx)
    (hP : Irreducible P) (hPd : P ∣ dd) {c : F}
    (h : IntegralAt P (x - algebraMap F[X] L (C c) *
      (stepDer D₀ (algebraMap F[X] L θ') (algebraMap F[X] L P) / algebraMap F[X] L P)))
    {t : AlgebraicClosure F} (ht : aeval t P = 0) :
    aeval t Qx = algebraMap F (AlgebraicClosure F) c * aeval t (polyDelta D₀ θ' dd) := by
  obtain ⟨d', rfl⟩ := hPd
  have hd' : ¬ P ∣ d' := fun ⟨e, he⟩ => hP.not_isUnit (hdd P ⟨e, by rw [he, mul_assoc]⟩)
  have hd0 : P * d' ≠ 0 := hdd.ne_zero
  have hPL := algebraMap_ne_zero (A := F[X]) (F := L) hP.ne_zero
  have hd'L := algebraMap_ne_zero (A := F[X]) (F := L) (right_ne_zero_of_mul hd0)
  have hv := vanishesAt_mul_self h
  have hx' : x = algebraMap F[X] L Qx / (algebraMap F[X] L P * algebraMap F[X] L d') := by
    rw [← hx, map_mul]
    field_simp
  have heq : algebraMap F[X] L P * (x - algebraMap F[X] L (C c) *
      (stepDer D₀ (algebraMap F[X] L θ') (algebraMap F[X] L P) / algebraMap F[X] L P)) =
      algebraMap F[X] L (Qx - C c * d' * polyDelta D₀ θ' P) / algebraMap F[X] L d' := by
    rw [hx', stepDer_algebraMap_delta, map_sub, map_mul, map_mul]
    field_simp
  rw [heq] at hv
  obtain ⟨e, he⟩ := dvd_of_vanishesAt_div hP.prime hd' hv
  have h1 := congrArg (aeval t) he
  rw [map_sub, map_mul, map_mul, map_mul, ht, zero_mul, aeval_C, sub_eq_zero] at h1
  rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ht, zero_mul,
    zero_add]
  ring

/-- At an irreducible `P` with root `t`, `ℓ′/ℓ − ν D P / P` is integral at `P` for
`ℓ = N / M` and the order `ν = mult_t N − mult_t M`. -/
theorem integralAt_logDer_sub_mult [CharZero F] (D₀ : Derivation ℤ F F) (θ' : F[X])
    {N M P : F[X]} (hN : N ≠ 0) (hM : M ≠ 0) (hP : Irreducible P) {t : AlgebraicClosure F}
    (ht : aeval t P = 0) :
    IntegralAt P (stepDer D₀ (algebraMap F[X] L θ')
        (algebraMap F[X] L N / algebraMap F[X] L M) /
          (algebraMap F[X] L N / algebraMap F[X] L M) -
      (((mult t N : ℤ) - mult t M : ℤ) : L) *
        (stepDer D₀ (algebraMap F[X] L θ') (algebraMap F[X] L P) / algebraMap F[X] L P)) := by
  set D := stepDer D₀ (algebraMap F[X] L θ')
  have hD : ∀ p, D (algebraMap F[X] L p) = algebraMap F[X] L (polyDelta D₀ θ' p) :=
    stepDer_algebraMap_delta D₀ θ'
  obtain ⟨N', hN', hNe⟩ := eq_pow_mult_mul hP ht hN
  obtain ⟨M', hM', hMe⟩ := eq_pow_mult_mul hP ht hM
  have hPL := algebraMap_ne_zero (A := F[X]) (F := L) hP.ne_zero
  have hN'L := algebraMap_ne_zero_of_not_dvd (L := L) hN'
  have hM'L := algebraMap_ne_zero_of_not_dvd (L := L) hM'
  have hpow : ∀ j : ℕ, algebraMap F[X] L P ^ j ≠ 0 := fun j => pow_ne_zero j hPL
  have hNL : algebraMap F[X] L N ≠ 0 := algebraMap_ne_zero hN
  have hML : algebraMap F[X] L M ≠ 0 := algebraMap_ne_zero hM
  have hlog : ∀ (j : ℕ) (Y : F[X]), algebraMap F[X] L Y ≠ 0 →
      D (algebraMap F[X] L (P ^ j * Y)) / algebraMap F[X] L (P ^ j * Y) =
        j * (D (algebraMap F[X] L P) / algebraMap F[X] L P) +
          D (algebraMap F[X] L Y) / algebraMap F[X] L Y := fun j Y hY => by
    rw [map_mul, map_pow, logDer_mul D (hpow j) hY, logDer_pow D hPL]
  have h1 : IntegralAt P (D (algebraMap F[X] L N') / algebraMap F[X] L N') :=
    ⟨_, N', hN', by rw [hD]⟩
  have h2 : IntegralAt P (D (algebraMap F[X] L M') / algebraMap F[X] L M') :=
    ⟨_, M', hM', by rw [hD]⟩
  set a := mult t N
  set b := mult t M
  have key : D (algebraMap F[X] L N) / algebraMap F[X] L N -
      D (algebraMap F[X] L M) / algebraMap F[X] L M -
      (((a : ℤ) - b : ℤ) : L) * (D (algebraMap F[X] L P) / algebraMap F[X] L P) =
      D (algebraMap F[X] L N') / algebraMap F[X] L N' -
        D (algebraMap F[X] L M') / algebraMap F[X] L M' := by
    rw [hNe, hMe, hlog _ _ hN'L, hlog _ _ hM'L]
    push_cast
    ring
  rw [logDer_div D hNL hML, key]
  exact h1.sub hP.prime h2

end Local

section PieceComplete

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem mapM_isSome_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ l', l.mapM f = some l'
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := mapM_isSome_of_forall fun x hx => h x (List.mem_cons_of_mem a hx)
    exact ⟨b :: l', by rw [List.mapM_cons, hb, hl']; rfl⟩

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem mapM_eq_some_map {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_eq_some_map fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
/-- A squarefree `p` divides every `q` that vanishes at its roots. -/
theorem dvd_of_forall_root {F : Type} [Field F] [CharZero F] {p q : F[X]} (hp : Squarefree p)
    (h : ∀ t : AlgebraicClosure F, aeval t p = 0 → aeval t q = 0) : p ∣ q := by
  by_cases hq : q = 0
  · rw [hq]
    exact dvd_zero p
  have hp0 := hp.ne_zero
  refine (dvd_iff_mult_le hp0 hq).mpr fun t => ?_
  have h1 := (squarefree_iff_mult hp0).mp hp t
  rcases Nat.eq_zero_or_pos (mult t p) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hq' := (mult_pos_iff hq t).mpr (h t ((mult_pos_iff hp0 t).mp hpos))
    omega

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem listPoly_range_coeff {F : Type} [Field F] (P : F[X]) {N : ℕ} (hN : P.natDegree < N) :
    listPoly ((List.range N).map P.coeff) = P := by
  ext i
  rw [coeff_listPoly]
  by_cases hi : i < N
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The monic `res_θ(Q, A − z B)` in an algebraic closure of the model is
`∏_{Q(t) = 0} (z − A(t) / B(t))`, when `B` does not vanish at the roots of `Q`. -/
theorem map_monicRes {Q A B : DensePoly (K R (nc + n))} (hQ : Q ≠ 0)
    (hb0 : ∀ t ∈ ((Bridge.toPolynomial Q).map (closureVal k)).roots,
      ((Bridge.toPolynomial B).map (closureVal k)).eval t ≠ 0) :
    (Bridge.toPolynomial (monicRes Q A B)).map (closureVal k) =
      (((Bridge.toPolynomial Q).map (closureVal k)).roots.map fun t =>
        X - C (((Bridge.toPolynomial A).map (closureVal k)).eval t /
          ((Bridge.toPolynomial B).map (closureVal k)).eval t)).prod := by
  have hres := map_resultant k Q A B
  have hQΩ0 : (Bridge.toPolynomial Q).map (closureVal k) ≠ 0 :=
    Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hQ)
  simp only [monicRes, resZ_eq]
  generalize (Bridge.toPolynomial Q).map (closureVal k) = dΩ at hres hQΩ0 hb0 ⊢
  generalize (Bridge.toPolynomial A).map (closureVal k) = aΩ at hres ⊢
  generalize (Bridge.toPolynomial B).map (closureVal k) = bΩ at hres hb0 ⊢
  have hfactor : ∀ β ∈ dΩ.roots, C (aΩ.eval β) - X * C (bΩ.eval β) =
      C (-bΩ.eval β) * (X - C (aΩ.eval β / bΩ.eval β)) := by
    intro β hβ
    rw [mul_sub, ← C_mul, neg_mul, mul_div_cancel₀ _ (hb0 β hβ), C_neg, C_neg]
    ring
  have hC : (dΩ.roots.map fun β => C (-bΩ.eval β)).prod =
      C ((dΩ.roots.map fun β => -bΩ.eval β).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [Multiset.map_congr rfl hfactor, Multiset.prod_map_mul, ← mul_assoc, hC, ← C_mul] at hres
  generalize hMdef : (dΩ.roots.map fun β => X - C (aΩ.eval β / bΩ.eval β)).prod = M at hres ⊢
  have hκ0 : dΩ.leadingCoeff ^ (subZMul A B).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hQΩ0))
      (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
        exact hb0 β hβ (neg_eq_zero.mp h))
  generalize dΩ.leadingCoeff ^ (subZMul A B).natDegree *
      (dΩ.roots.map (fun β => -bΩ.eval β)).prod = κ at hres hκ0
  have hMm : M.Monic := by
    rw [← hMdef]
    exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  generalize DensePoly.resultant (constZ Q) (subZMul A B) = r at hres ⊢
  have hlc : closureVal k r.leadingCoeff = κ := by
    rw [← Bridge.leadingCoeff_toPolynomial, ← leadingCoeff_map, hres, leadingCoeff_mul,
      leadingCoeff_C, hMm.leadingCoeff, mul_one]
  rw [Bridge.toPolynomial_scale, Polynomial.map_mul, Polynomial.map_C, hres, map_inv₀, hlc,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ0, C_1, one_mul]

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem mapM_map_eq_some {α β γ : Type} {h : α → γ} {f : γ → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f (h a) = some (g a)) → (l.map h).mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, H => by
    rw [List.map_cons, List.mapM_cons, H a List.mem_cons_self,
      mapM_map_eq_some fun x hx => H x (List.mem_cons_of_mem a hx)]
    rfl

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem mod_eq_of_dvd_sub {F : Type} [Field F] {a b q : F[X]} (hq : q ≠ 0) (h : q ∣ a - b)
    (hb : b.degree < q.degree) : a % q = b := by
  have h1 : q ∣ a % q - b := by
    have := EuclideanDomain.mod_add_div a q
    obtain ⟨c, hc⟩ := h
    exact ⟨c - a / q, by linear_combination hc + this⟩
  have h2 : (a % q - b).degree < q.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_mod_lt _ hq) hb)
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt h1 h2)

/-- **Completeness of a piece.** When `D d` is coprime to the squarefree piece `Q`, each `Qⱼ` is a
constant `γ` of `C` times `D d` at the roots of `Q`, and `Q_b` is `ρ(t) D d` with `ρ(t)` in `C`
differing by integers, the checks of the piece pass. -/
theorem pieceResidues_isSome [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    {d Qb Q : DensePoly (K R (nc + n))} {Qs : List (DensePoly (K R (nc + n)))} (hQ1 : 1 < Q.size)
    (hQsq : Squarefree (polyVal k Q))
    (hcop : IsCoprime (Bridge.toPolynomial (polyD v m d)) (Bridge.toPolynomial Q))
    (hγ : ∀ Qj ∈ Qs, ∃ γ : K R nc, ∀ t : AlgebraicClosure (Model k n),
      aeval t (polyVal k Q) = 0 →
        aeval t (polyVal k Qj) = cVal k n γ * aeval t (polyVal k (polyD v m d)))
    (ρc : AlgebraicClosure (Model k n) → K R nc)
    (hρ : ∀ t : AlgebraicClosure (Model k n), aeval t (polyVal k Q) = 0 →
      aeval t (polyVal k Qb) = cVal k n (ρc t) * aeval t (polyVal k (polyD v m d)))
    (hρz : ∀ t t' : AlgebraicClosure (Model k n), aeval t (polyVal k Q) = 0 →
      aeval t' (polyVal k Q) = 0 → ∃ z : ℤ, ρc t - ρc t' = z) :
    ∃ r, pieceResidues (nc := nc) v m d Qb Qs Q = some r := by
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  have hQ0 : Q ≠ 0 := fun h => by
    rw [h] at hQ1
    exact absurd hQ1 (by simp)
  obtain ⟨hsz, hmod⟩ := xgcd_inv hcop hQ1
  set Dd := polyD v m d
  set inv := DensePoly.scale ((DensePoly.xgcdLeftMonic Dd Q).gcd.coeff 0)⁻¹
    (DensePoly.xgcdLeftMonic Dd Q).left
  have hinv : ∀ t : AlgebraicClosure (Model k n), aeval t (polyVal k Q) = 0 →
      aeval t (polyVal k Dd) * aeval t (polyVal k inv) = 1 := by
    intro t ht
    rw [← map_mul, ← polyVal_mul, ← aeval_mod k ht, hmod, polyVal_one, map_one]
  have hQdeg : 0 < (Bridge.toPolynomial Q).degree := by
    rw [← natDegree_pos_iff_degree_pos]
    have := size_eq_natDegree_add_one (toPolynomial_ne_zero.mpr hQ0)
    omega
  -- the residues of the `wⱼ`
  obtain ⟨γs, hγs⟩ : ∃ γs, Qs.mapM (fun Qj => constOf (nc := nc) ((Qj * inv) % Q)) = some γs := by
    refine mapM_isSome_of_forall fun Qj hQj => ?_
    obtain ⟨γ, hγ'⟩ := hγ Qj hQj
    refine ⟨γ, ?_⟩
    have hdvd : Bridge.toPolynomial Q ∣
        Bridge.toPolynomial (Qj * inv) - Bridge.toPolynomial
            (DensePoly.C (K.ofBase (nc + n) γ)) := by
      apply (map_dvd_map' (K.val k)).mp
      rw [Polynomial.map_sub]
      change polyVal k Q ∣ polyVal k (Qj * inv) - polyVal k (DensePoly.C (K.ofBase (nc + n) γ))
      refine dvd_of_forall_root hQsq fun t ht => ?_
      rw [map_sub, polyVal_mul, map_mul, polyVal_C, aeval_C, hγ' t ht, mul_assoc, hinv t ht,
        mul_one, K.val_ofBase, sub_eq_zero]
      rfl
    have hC : (Qj * inv) % Q = DensePoly.C (K.ofBase (nc + n) γ) := by
      apply Bridge.toPolynomial_injective
      rw [Bridge.toPolynomial_mod]
      refine mod_eq_of_dvd_sub (toPolynomial_ne_zero.mpr hQ0) hdvd ?_
      rw [Bridge.toPolynomial_C]
      exact degree_C_le.trans_lt hQdeg
    unfold constOf
    rw [hC]
    simp only [DensePoly.size_C_le_one, ↓reduceIte, DensePoly.coeff_C, constValue_ofBase]
  -- the residues of `b`
  have hroots : ∀ t, t ∈ ((Bridge.toPolynomial Q).map (closureVal k)).roots ↔
      aeval t (polyVal k Q) = 0 := by
    intro t
    rw [mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hQ0)), IsRoot, closureVal_eval]
  have hb0 : ∀ t ∈ ((Bridge.toPolynomial Q).map (closureVal k)).roots,
      ((Bridge.toPolynomial Dd).map (closureVal k)).eval t ≠ 0 := by
    intro t ht
    rw [closureVal_eval]
    exact left_ne_zero_of_mul_eq_one (hinv t ((hroots t).mp ht))
  set M := ((Bridge.toPolynomial Q).map (closureVal k)).roots.map ρc
  set Pc := (M.map fun a => X - C a).prod
  have hSP : (Bridge.toPolynomial (monicRes Q Qb Dd)).map (closureVal k) = Pc.map (cVal k n) := by
    rw [map_monicRes k hQ0 hb0, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun t ht => ?_)
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      closureVal_eval]
    rw [hρ t ((hroots t).mp ht), mul_div_cancel_right₀ _ (by
      rw [← closureVal_eval]
      exact hb0 t ht)]
  have hcoeffS : ∀ i, (monicRes Q Qb Dd).coeff i = K.ofBase (nc + n) (Pc.coeff i) := by
    intro i
    apply closureVal_injective k
    rw [closureVal_ofBase, ← Bridge.coeff_toPolynomial, ← coeff_map, hSP, coeff_map]
  have hPm : Pc.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hS0 : monicRes Q Qb Dd ≠ 0 := by
    intro h0
    have := hSP
    rw [h0, Bridge.toPolynomial_zero, Polynomial.map_zero] at this
    exact (hPm.map (cVal k n)).ne_zero this.symm
  have hsize : (monicRes Q Qb Dd).size = Multiset.card M + 1 := by
    rw [size_eq_natDegree_add_one (toPolynomial_ne_zero.mpr hS0),
      ← natDegree_map_eq_of_injective (closureVal_injective k), hSP,
      natDegree_map_eq_of_injective (cVal (R := R) (nc := nc) k n).injective,
      natDegree_multiset_prod_X_sub_C_eq_card]
  have hss : ((List.range (monicRes Q Qb Dd).size).map (monicRes Q Qb Dd).coeff).mapM constValue =
      some ((List.range (monicRes Q Qb Dd).size).map Pc.coeff) :=
    mapM_map_eq_some fun i _ => by rw [hcoeffS, constValue_ofBase]
  -- the representative
  have hM : M ≠ 0 := by
    have hdeg : ((Bridge.toPolynomial Q).map (closureVal k)).degree ≠ 0 := by
      rw [degree_map]
      exact hQdeg.ne'
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    have hmem : ρc t ∈ M := Multiset.mem_map_of_mem ρc
      ((mem_roots (Polynomial.map_ne_zero (toPolynomial_ne_zero.mpr hQ0))).mpr ht)
    intro h0
    rw [h0] at hmem
    simp at hmem
  have hcong : ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, a - b = z := by
    intro a ha b hb
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨t', ht', rfl⟩ := Multiset.mem_map.mp hb
    exact hρz t t' ((hroots t).mp ht) ((hroots t').mp ht')
  obtain ⟨ρ, -, hρ'⟩ := rhoRep_complete hM hcong
    (listPoly_range_coeff Pc (N := (monicRes Q Qb Dd).size)
      (by rw [natDegree_multiset_prod_X_sub_C_eq_card, hsize]; omega))
    (by rw [List.length_map, List.length_range, hsize])
  refine ⟨(ρ, γs), ?_⟩
  unfold pieceResidues
  dsimp only
  have h1 : ((DensePoly.xgcdLeftMonic (polyD v m d) Q).gcd.size != 1) = false :=
    bne_eq_false_iff_eq.mpr hsz
  have h2 : (polyD v m d *
      DensePoly.scale ((DensePoly.xgcdLeftMonic (polyD v m d) Q).gcd.coeff 0)⁻¹
        (DensePoly.xgcdLeftMonic (polyD v m d) Q).left % Q != 1) = false :=
    bne_eq_false_iff_eq.mpr hmod
  have h3 : Qs.mapM (fun Qj => constOf (nc := nc) ((Qj * DensePoly.scale
      ((DensePoly.xgcdLeftMonic (polyD v m d) Q).gcd.coeff 0)⁻¹
        (DensePoly.xgcdLeftMonic (polyD v m d) Q).left) % Q)) = some γs := hγs
  have h4 : ((List.range (monicRes Q Qb (polyD v m d)).size).map
      (monicRes Q Qb (polyD v m d)).coeff).mapM constValue =
      some ((List.range (monicRes Q Qb (polyD v m d)).size).map Pc.coeff) := hss
  have h5 : rhoRep ((List.range (monicRes Q Qb (polyD v m d)).size).map Pc.coeff) = some ρ := hρ'
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, h3, h4, h5]
  rfl

end PieceComplete

section CompleteHelpers

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
/-- A residue row at `(1, e, λ)`: `ρ − e_i + Σⱼ γⱼ λⱼ`. -/
theorem listDot_residueRow {L i : ℕ} (hi : i < L) (ρ : K R nc) (γs : List (K R nc))
    (es ls : List ℤ) (hes : es.length = L) :
    listDot ((ρ :: (unitRow (nc := nc) L i).map (- ·) ++ γs).map (algebraMap (K R nc) k))
        ((1 :: es ++ ls).map fun a : ℤ => (a : k)) =
      algebraMap (K R nc) k ρ - (es.getD i 0 : k) +
        listDot (γs.map (algebraMap (K R nc) k)) (ls.map fun a : ℤ => (a : k)) := by
  rw [List.map_append, List.map_append, listDot_append (by simp [hes, unitRow]),
    List.map_cons, List.map_cons, listDot_cons, listDot_neg_left,
    listDot_unitRow hi _ (by simp [hes]), Int.cast_one, mul_one,
    getD_map_of_zero _ 0 _ (by simp)]
  ring

omit [CharZero R] in
/-- The pieces are not constant. -/
theorem pieces_size (d : DensePoly (K R (nc + n))) (logs : List (K R (nc + (n + 1)))) :
    ∀ P ∈ pieces d logs, 1 < P.size := by
  unfold pieces
  generalize refiners logs = as
  induction as with
  | nil =>
    intro P hP
    exact of_decide_eq_true (List.mem_filter.mp hP).2
  | cons a as ih =>
    intro P hP
    rw [List.foldr_cons] at hP
    simp only [refineBy, List.mem_flatMap, List.mem_filter] at hP
    obtain ⟨Q, -, -, hP⟩ := hP
    exact of_decide_eq_true hP

omit [CharZero R] in
/-- `x = b + Σⱼ λⱼ wⱼ` times `d` from the quotients of its terms. -/
theorem val_intDot_mul {dd : (Model k n)[X]} :
    ∀ {ws : List (K R (nc + (n + 1)))} {Qs : List (DensePoly (K R (nc + n)))},
      List.Forall₂ (fun w Q => K.val k w * algebraMap (Model k n)[X] (Model k (n + 1)) dd =
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q)) ws Qs →
      ∀ ls : List ℤ, K.val k (intDot ls ws) * algebraMap (Model k n)[X] (Model k (n + 1)) dd =
        algebraMap (Model k n)[X] (Model k (n + 1))
          (listDot (ls.map fun a : ℤ => C (a : Model k n)) (Qs.map (polyVal k)))
  | [], [], _, ls => by cases ls <;> simp [intDot]
  | w :: ws, Q :: Qs, List.Forall₂.cons hwQ h, ls => by
    cases ls with
    | nil => simp [intDot]
    | cons a ls =>
      have ih := val_intDot_mul h ls
      simp only [intDot] at ih ⊢
      rw [List.zipWith_cons_cons, List.sum_cons, map_add, add_mul, ih, map_mul, mul_assoc, hwQ,
        List.map_cons, List.map_cons, listDot_cons, map_add, map_mul, map_intCast,
        show (C (a : Model k n) : (Model k n)[X]) = ((a : ℤ) : (Model k n)[X]) from
          map_intCast C a, map_intCast]

/-- The order `mult_t N − mult_t M` of `ℓ = N / M` at `t`, in `C`. -/
noncomputable def ordAt (t : AlgebraicClosure (Model k n)) (ℓ : K R (nc + (n + 1))) : K R nc :=
  (((mult t (polyVal k (K.split ℓ).1) : ℤ) - mult t (polyVal k (K.split ℓ).2) : ℤ) : K R nc)

/-- `Σₖ cₖ ordₜ(ℓₖ)`, the residue of `Σₖ cₖ ℓₖ′/ℓₖ` at `t`. -/
noncomputable def resAt (t : AlgebraicClosure (Model k n)) (cs : List (K R nc))
    (ls : List (K R (nc + (n + 1)))) : K R nc :=
  (List.zipWith (fun c ℓ => c * ordAt k t ℓ) cs ls).sum

omit [CharZero R] in
/-- Points with the same orders of the `ℓₖ` give the same residue. -/
theorem resAt_congr {t t' : AlgebraicClosure (Model k n)} :
    ∀ (cs : List (K R nc)) (ls : List (K R (nc + (n + 1)))),
        (∀ ℓ ∈ ls, ordAt k t ℓ = ordAt k t' ℓ) →
      resAt k t cs ls = resAt k t' cs ls
  | [], _, _ => by simp [resAt]
  | _ :: _, [], _ => by simp [resAt]
  | c :: cs, ℓ :: ls, h => by
    have ih := resAt_congr cs ls fun x hx => h x (List.mem_cons_of_mem ℓ hx)
    simp only [resAt] at ih ⊢
    rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons, ih,
      h ℓ List.mem_cons_self]

/-- At an irreducible `P` with root `t`, `Σₖ cₖ ℓₖ′/ℓₖ` is `resAt t` times `D P / P` up to an
integral term. -/
theorem integralAt_logCombo_sub {P : (Model k n)[X]} (hP : Irreducible P)
    {t : AlgebraicClosure (Model k n)} (ht : aeval t P = 0) :
    ∀ (cs : List (K R nc)) (ls : List (K R (nc + (n + 1)))), (∀ ℓ ∈ ls, ℓ ≠ 0) →
      IntegralAt P (K.val k (n := n + 1) (logCombo (m.tower v) cs ls) -
        algebraMap (Model k n)[X] (Model k (n + 1))
          (C (algebraMap k (Model k n) (algebraMap (K R nc) k (resAt k t cs ls)))) *
          (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
            (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
              algebraMap (Model k n)[X] (Model k (n + 1)) P))
  | [], ls, _ => by
    simp only [logCombo, resAt, List.zipWith_nil_left, List.sum_nil, map_zero, zero_mul,
      sub_zero]
    exact IntegralAt.zero hP.prime
  | c :: cs, [], _ => by
    simp only [logCombo, resAt, List.zipWith_nil_right, List.sum_nil, map_zero, zero_mul,
      sub_zero]
    exact IntegralAt.zero hP.prime
  | c :: cs, ℓ :: ls, hℓ => by
    have : CharZero (Model k n) :=
      charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
    have ih := integralAt_logCombo_sub hP ht cs ls fun x hx => hℓ x (List.mem_cons_of_mem ℓ hx)
    have hℓ0 := hℓ ℓ List.mem_cons_self
    have hN0 : polyVal k (K.split ℓ).1 ≠ 0 := by
      refine polyVal_ne_zero k fun h0 => hℓ0 (K.val_injective k ?_)
      rw [val_eq_split, h0, polyVal_zero, map_zero, zero_div, map_zero]
    have hM0 := polyVal_ne_zero k (split_snd_ne_zero ℓ)
    have hlog := integralAt_logDer_sub_mult (L := Model k (n + 1))
      (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) hN0 hM0 hP ht
    have htow : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) =
        stepDer (modelDer fun i => K.val k (v i))
          (algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k m.deriv)) := modelDer_tower v m k
    rw [← htow, ← val_eq_split] at hlog
    have hc : IntegralAt P (K.val k (K.ofBase (nc + (n + 1)) c)) := by
      rw [K.val_ofBase, algebraMap_const k]
      exact integralAt_algebraMap hP.prime _
    have e : K.val k (n := n + 1) (logCombo (m.tower v) (c :: cs) (ℓ :: ls)) -
        algebraMap (Model k n)[X] (Model k (n + 1))
          (C (algebraMap k (Model k n) (algebraMap (K R nc) k (resAt k t (c :: cs) (ℓ :: ls))))) *
          (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
            (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
              algebraMap (Model k n)[X] (Model k (n + 1)) P) =
        K.val k (K.ofBase (nc + (n + 1)) c) *
          (modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) (K.val k ℓ) / K.val k ℓ -
            (((mult t (polyVal k (K.split ℓ).1) : ℤ) - mult t (polyVal k (K.split ℓ).2) : ℤ) :
              Model k (n + 1)) *
            (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
              (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
                algebraMap (Model k n)[X] (Model k (n + 1)) P)) +
        (K.val k (n := n + 1) (logCombo (m.tower v) cs ls) -
          algebraMap (Model k n)[X] (Model k (n + 1))
            (C (algebraMap k (Model k n) (algebraMap (K R nc) k (resAt k t cs ls)))) *
            (modelDer (fun i => K.val k (n := n + 1) (m.tower v i))
              (algebraMap (Model k n)[X] (Model k (n + 1)) P) /
                algebraMap (Model k n)[X] (Model k (n + 1)) P)) := by
      simp only [logCombo, resAt, ordAt, List.zipWith_cons_cons, List.sum_cons, map_add,
        map_mul, map_div₀, K.val_der, map_intCast]
      rw [K.val_ofBase, algebraMap_const k]
      ring
    rw [e]
    exact (hc.mul hP.prime hlog).add hP.prime ih

end CompleteHelpers

section Complete

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R]
  [PolyGcd R]
  {nc : ℕ} [CharZero R] {n : ℕ} (k : Type) [Field k] [Algebra (K R nc) k] (v : Fin n → K R (nc + n))
  (m : Monomial (K R (nc + n)))

open Hex

omit [CharZero R] in
/-- A polynomial of positive degree has a root in an algebraic closure of the model. -/
theorem exists_root_of_one_lt_size {P : DensePoly (K R (nc + n))} (hP : 1 < P.size) :
    ∃ t : AlgebraicClosure (Model k n), aeval t (polyVal k P) = 0 :=
  IsAlgClosed.exists_aeval_eq_zero _ _
    (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_polyVal]; omega)).ne'

omit [CharZero R] [DecidableEq R] [IsDomain R] [Div R] [NormalizedGCDMonoid R] [PolyGcd R] in
theorem map_intCast_list {A B : Type} [Ring A] [Ring B] (f : A →+* B) (ls : List ℤ) :
    (ls.map fun a : ℤ => (a : A)).map f = ls.map fun a : ℤ => (a : B) := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => map_intCast f a

omit [CharZero R] in
/-- What the check of the logarithm arguments gives at a normal irreducible `P`: each
`wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` is integral there, as a polynomial over a power of `θ`. -/
theorem integralAt_of_logArgsOk (p : LogProblem R nc (nc + (n + 1))) (h : logArgsOk v m p = true) :
    ∀ j < p.ws.length, ∀ P : (Model k n)[X], Irreducible P →
      ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P →
        IntegralAt P
          (K.val k (p.ws.getD j 0 - logCombo (m.tower v) (p.coeffs.getD j []) p.logs)) := by
  intro j hj P hP hn
  obtain ⟨A, s, hs, hA⟩ := (logArgsOk_spec k v m p h).2 j hj
  rw [hA, ← map_pow]
  refine ⟨A, X ^ s, fun hdvd => ?_, rfl⟩
  rcases hs with rfl | ⟨w₀, rfl⟩
  · rw [pow_zero] at hdvd
    exact hP.not_isUnit (isUnit_of_dvd_one hdvd)
  · obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (Model k n)) P
      (degree_pos_of_irreducible hP).ne'
    obtain ⟨c, hc⟩ := hdvd
    have h0 := congrArg (aeval β) hc
    rw [map_pow, aeval_X, map_mul, hβ, zero_mul] at h0
    exact root_ne_zero_of_normal_hexp k v hP hn hβ (eq_zero_of_pow_eq_zero h0)

/-- **Completeness of the integer residues.** In an admissible tower, let `b` and the `wⱼ` be
`Q / d` for a squarefree normal `d`, with every `ℓₖ` nonzero and no `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` with a
normal pole. When `b + Σⱼ λⱼ wⱼ` is a logarithmic derivative, the residue rows are computed and hold
at `(1, e, λ)` for integers `e`: its residues are integers, and on each piece the residue of `wⱼ`
is the constant `Σₖ cⱼₖ νₖ`. -/
theorem residueRows_complete [RationalRelations (K R nc)] [LawfulRationalRelations (K R nc)]
    (hk : ConstantsAre k (modelDer fun i => K.val k (n := n + 1) (m.tower v i)))
    {d : DensePoly (K R (nc + n))} (hd0 : d ≠ 0) (hdsq : Squarefree (Bridge.toPolynomial d))
    (hdn : NormalFor m d) (p : LogProblem R nc (nc + (n + 1)))
        {quots : List (DensePoly (K R (nc + n)))}
    (hq : List.Forall₂ (fun g Q => K.val k g *
        algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k d) =
      algebraMap (Model k n)[X] (Model k (n + 1)) (polyVal k Q)) (p.b :: p.ws) quots)
    (hl : ∀ ℓ ∈ p.logs, ℓ ≠ 0)
    (hnp : ∀ j < p.ws.length, ∀ P : (Model k n)[X], Irreducible P →
      ¬ P ∣ polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) P →
        IntegralAt P
          (K.val k (p.ws.getD j 0 - logCombo (m.tower v) (p.coeffs.getD j []) p.logs)))
    {ls : List ℤ} (hsol : IsLogDeriv (modelDer fun i => K.val k (n := n + 1) (m.tower v i))
        (p.value k ls)) :
    ∃ rows, residueRows (nc := nc) v m d quots p.logs = some rows ∧ ∃ es : List ℤ,
      es.length = rows.length ∧ ∀ row ∈ rows, listDot (row.map (algebraMap (K R nc) k))
        ((1 :: es ++ ls).map fun a : ℤ => (a : k)) = 0 := by
  classical
  have : CharZero (Model k n) :=
    charZero_of_injective_ringHom (K.val_injective (R := R) (nc := nc) (n := n) k)
  set alg := algebraMap (Model k n)[X] (Model k (n + 1))
  set dd := polyVal k d with hdd
  set Dd := polyVal k (polyD v m d) with hDd
  have hdsq' : Squarefree dd :=
    ((PerfectField.separable_iff_squarefree.mpr hdsq).map (f := K.val k)).squarefree
  have htow : modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) =
      stepDer (modelDer fun i => K.val k (v i)) (alg (polyVal k m.deriv)) := modelDer_tower v m k
  have hDdδ : Dd = polyDelta (modelDer fun i => K.val k (v i)) (polyVal k m.deriv) dd :=
    polyVal_polyD k v m d
  have hcopd := coprime_polyD_of_admissible v m k hk d hdsq hdn
  -- the quotients
  obtain ⟨Qb, Qs, rfl, hbQ, hwQ⟩ : ∃ Qb Qs, quots = Qb :: Qs ∧
      K.val k p.b * alg dd = alg (polyVal k Qb) ∧
      List.Forall₂ (fun g Q => K.val k g * alg dd = alg (polyVal k Q)) p.ws Qs := by
    cases hq with
    | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  have hQsl : Qs.length = p.ws.length := hwQ.length_eq.symm
  set Qx := comboPoly k (Qb :: Qs) ls with hQx
  have hx : p.value k ls * alg dd = alg Qx := by
    rw [LogProblem.value_eq, map_add, add_mul, hbQ, val_intDot_mul k hwQ ls, hQx, comboPoly,
      map_add]
    rfl
  -- the minimal polynomial of a root of `d`
  have hmin : ∀ t : AlgebraicClosure (Model k n), aeval t dd = 0 →
      Irreducible (minpoly (Model k n) t) ∧ minpoly (Model k n) t ∣ dd ∧
        aeval t (minpoly (Model k n) t) = 0 := by
    intro t ht
    have hti : IsIntegral (Model k n) t := Algebra.IsIntegral.isIntegral t
    exact ⟨minpoly.irreducible hti, minpoly.dvd _ _ ht, minpoly.aeval _ _⟩
  -- the residues of `x` are integers
  obtain ⟨u, hu0, hu⟩ := hsol
  have hxu : p.value k ls = modelDer (fun i => K.val k (n := n + 1) (m.tower v i)) u / u :=
    eq_div_of_mul_eq hu0 hu.symm
  have hres : ∀ t : AlgebraicClosure (Model k n), aeval t dd = 0 →
      ∃ e : ℤ, aeval t Qx = e * aeval t Dd := by
    intro t ht
    obtain ⟨hP, hPd, htP⟩ := hmin t ht
    obtain ⟨e, he⟩ := exists_logDer_sub (modelDer_tower_algebraMap k v m) hP u
    rw [← hxu, htow] at he
    refine ⟨e, ?_⟩
    have h := aeval_eq_of_integralAt (L := Model k (n + 1)) (modelDer fun i => K.val k (v i))
      (polyVal k m.deriv) hdsq' hx hP hPd (c := (e : Model k n))
      (by rwa [map_intCast, map_intCast]) htP
    rw [h, map_intCast, hDdδ]
  choose! rfun hrfun using hres
  -- the residues of the `wⱼ`
  have hγt : ∀ j < p.ws.length, ∀ t : AlgebraicClosure (Model k n), aeval t dd = 0 →
      aeval t (polyVal k (Qs.getD j 0)) =
        cVal k n (resAt k t (p.coeffs.getD j []) p.logs) * aeval t Dd := by
    intro j hj t ht
    obtain ⟨hP, hPd, htP⟩ := hmin t ht
    have hn := not_dvd_delta_of_dvd k v m hk hdn hP hPd
    have h3 := (hnp j hj _ hP hn).add hP.prime
      (integralAt_logCombo_sub k v m hP htP (p.coeffs.getD j []) p.logs hl)
    rw [map_sub, sub_add_sub_cancel, htow] at h3
    have h := aeval_eq_of_integralAt (L := Model k (n + 1)) (modelDer fun i => K.val k (v i))
      (polyVal k m.deriv) hdsq' (forall₂_getD (a := 0) (b := 0) hwQ j hj) hP hPd h3 htP
    rw [h, hDdδ]
    rfl
  -- the pieces
  have hPs := pieces_spec k hd0 p.logs
  have hPdd : ∀ P ∈ pieces d p.logs, polyVal k P ∣ dd := fun P hP =>
    Polynomial.map_dvd (K.val k) (hPs.1 P hP).2
  have hroot : ∀ P ∈ pieces d p.logs, ∀ t : AlgebraicClosure (Model k n),
      aeval t (polyVal k P) = 0 → aeval t dd = 0 := by
    intro P hP t ht
    obtain ⟨c, hc⟩ := hPdd P hP
    rw [hc, map_mul, ht, zero_mul]
  have hconst : ∀ P ∈ pieces d p.logs, ∀ t t' : AlgebraicClosure (Model k n),
      aeval t (polyVal k P) = 0 → aeval t' (polyVal k P) = 0 →
        ∀ cs, resAt k t cs p.logs = resAt k t' cs p.logs := by
    intro P hP t t' ht ht' cs
    refine resAt_congr k cs p.logs fun ℓ hℓ => ?_
    obtain ⟨h1, h2⟩ := mult_split_const k hd0 hdsq' hP hℓ (hl ℓ hℓ) ht ht'
    simp only [ordAt, h1, h2]
  set resL : AlgebraicClosure (Model k n) → List (K R nc) := fun t =>
    (List.range p.ws.length).map fun j => resAt k t (p.coeffs.getD j []) p.logs with hresL
  have hQsres : ∀ t : AlgebraicClosure (Model k n), aeval t dd = 0 →
      Qs.map (fun Q => aeval t (polyVal k Q)) = (resL t).map fun γ => cVal k n γ * aeval t Dd := by
    intro t ht
    refine List.ext_getElem (by simp [resL, hQsl]) fun j h1 h2 => ?_
    have hj : j < p.ws.length := by simpa [hQsl] using h1
    have h := hγt j hj t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
    simp only [List.getElem_map, List.getElem_range, resL]
    exact h
  have hlsc := map_intCast_list (cVal (R := R) (nc := nc) k n) ls
  -- every piece passes its checks
  have hsome : ∀ P ∈ pieces d p.logs, ∃ r, pieceResidues (nc := nc) v m d Qb Qs P = some r := by
    intro P hP
    have hP1 := pieces_size d p.logs P hP
    refine pieceResidues_isSome k v m hP1 (Squarefree.squarefree_of_dvd (hPdd P hP) hdsq')
      (hcopd.symm.of_isCoprime_of_dvd_right (hPs.1 P hP).2) ?_
      (fun t => (rfun t : K R nc) - listDot (ls.map fun a : ℤ => (a : K R nc)) (resL t)) ?_ ?_
    · intro Qj hQj
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQj
      obtain ⟨t₀, ht₀⟩ := exists_root_of_one_lt_size k hP1
      refine ⟨resAt k t₀ (p.coeffs.getD j []) p.logs, fun t ht => ?_⟩
      have h := hγt j (hQsl ▸ hj) t (hroot P hP t ht)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
      rw [h, hconst P hP t t₀ ht ht₀]
    · intro t ht
      have htd := hroot P hP t ht
      have h := aeval_comboPoly k (Qb :: Qs) ls t
      rw [← hQx, hrfun t htd] at h
      simp only [List.headD_cons, List.tail_cons] at h
      rw [hQsres t htd, listDot_map_mul_left] at h
      rw [map_sub, map_intCast, ← listDot_map, hlsc]
      linear_combination -h
    · intro t t' ht ht'
      refine ⟨rfun t - rfun t', ?_⟩
      have he : resL t = resL t' :=
        List.map_congr_left fun j _ => hconst P hP t t' ht ht' _
      rw [he]
      push_cast
      ring
  obtain ⟨rs, hrs⟩ := mapM_isSome_of_forall hsome
  have hf := mapM_option_forall₂ hrs
  have hlen := hf.length_eq
  -- the integers `e`, one for each piece
  have hpe : ∀ i, i < rs.length → ∃ e : ℤ,
      algebraMap (K R nc) k (rs.getD i (0, [])).1 - (e : k) +
        listDot ((rs.getD i (0, [])).2.map (algebraMap (K R nc) k))
          (ls.map fun a : ℤ => (a : k)) = 0 := by
    intro i hi
    have hi' : i < (pieces d p.logs).length := hlen ▸ hi
    have hPi : (pieces d p.logs)[i] ∈ pieces d p.logs := List.getElem_mem hi'
    have hpr : pieceResidues (nc := nc) v m d Qb Qs (pieces d p.logs)[i] =
        some ((rs.getD i (0, [])).1, (rs.getD i (0, [])).2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact (List.forall₂_iff_get.mp hf).2 i hi' hi
    obtain ⟨t, ht⟩ := exists_root_of_one_lt_size k (pieces_size d p.logs _ hPi)
    obtain ⟨hD0, hγ, z, hz⟩ := pieceResidues_sound k v m hpr (hPs.1 _ hPi).1 ht
    have htd := hroot _ hPi t ht
    refine ⟨rfun t - z, ?_⟩
    have h := aeval_comboPoly k (Qb :: Qs) ls t
    rw [← hQx, hrfun t htd] at h
    simp only [List.headD_cons, List.tail_cons] at h
    rw [hz, forall₂_map_eq (f := fun Q => aeval t (polyVal k Q))
      (g := fun γ => cVal k n γ * aeval t Dd) hγ, listDot_map_mul_left] at h
    set ψ := (algebraMap (Model k n) (AlgebraicClosure (Model k n))).comp
      (algebraMap k (Model k n))
    have hψ : ∀ c : K R nc, ψ (algebraMap (K R nc) k c) = cVal k n c := fun c => rfl
    apply ψ.injective
    rw [map_add, map_sub, map_zero, hψ, map_intCast, ← listDot_map, List.map_map, List.map_map]
    have h1 : (rs.getD i (0, [])).2.map (ψ ∘ algebraMap (K R nc) k) =
        (rs.getD i (0, [])).2.map (cVal k n) := List.map_congr_left fun c _ => hψ c
    have h2 : ls.map (ψ ∘ fun a : ℤ => (a : k)) =
        ls.map fun a : ℤ => (a : AlgebraicClosure (Model k n)) :=
      List.map_congr_left fun a _ => by simp [ψ]
    rw [h1, h2, listDot_comm]
    apply mul_right_cancel₀ hD0
    push_cast
    linear_combination -h
  choose! efun hefun using hpe
  refine ⟨((List.range rs.length).zip rs).map fun irs =>
      irs.2.1 :: (unitRow (nc := nc) rs.length irs.1).map (- ·) ++ irs.2.2, ?_,
    (List.range rs.length).map efun, by simp, ?_⟩
  · unfold residueRows
    simp only [List.headD_cons, List.tail_cons, hrs]
  · intro row hrow
    obtain ⟨irs, hirs, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hirs
    have hi' : i < rs.length := by simpa using hi
    simp only [List.getElem_zip, List.getElem_range]
    rw [listDot_residueRow k hi' _ _ _ _ (by simp)]
    have h := hefun i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Option.getD_some]
    exact h

end Complete

end SympyProofs.Calculus.RischExpLog
