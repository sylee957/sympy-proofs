module

public import SympyProofs.Calculus.RischExpLog.Programs.Fraction
public import SympyProofs.Calculus.RischExpLog.Proofs.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The field `K n`: the values of representatives, the quotient with its `Field` instance, and its
inclusion in `K (n + 1)`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLog

/-! The value of a representative. `ZAlpha p` is `ℤ[α] = ℤ[t]/(p)`, a domain: `p` is `0`, or
irreducible in `ℤ[t]`, which factors uniquely.

* A polynomial in `n + 1` variables, `α` last, has its value `alphaVal` in Mathlib's polynomials
  in `n` variables over `ℤ[α]` (`alphaEval`). For a minimal polynomial `p` (`AlphaRoot`),
  `reduceLast` keeps the value, and leaves at most `e` coefficients in `α`
  (`reduceLast_spec`). A polynomial with at most `e` coefficients in `α` is `0` when its value
  is: the powers `1, α, …, α^{e−1}` are independent over `ℤ`, since `p` divides no nonzero
  polynomial of degree below `e` (`Poly.eq_of_alphaVal`).
* A representative of `K n`, a polynomial in its `n` variables, has its value in `RepRing p n`,
  the polynomials over `ℤ` modulo the kernel of `repEval`, which sends `α`, the last variable
  when there is an algebraic constant, to `α`, and fixes the others. `RepRing p n` is a domain,
  and `isZeroAlpha` decides whether a value is `0` (`isZeroAlpha_iff`).
* `repEval` commutes with the operations that leave `α` alone: the new variable `0` of `lift`
  (`repEval_mvLift`), the partial derivative in another variable (`repEval_pderiv`), and
  variable `0` taken out first when it is not `α` (`finSuccEquiv_repEval`). -/

section RepPart

open HexPolyTheory (coeff_toPolynomial natDegree_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_mul toPolynomial_scale)

open Hex
open scoped HexMvPolyTheory

/-- `ℤ[α] = ℤ[t]/(p)`: the integers with the algebraic constant `α`, a root of `p`. -/
def ZAlpha (pα : DensePoly ℤ) : Type := AdjoinRoot (toPolynomial pα)

namespace ZAlpha

variable {pα : DensePoly ℤ}

noncomputable instance : CommRing (ZAlpha pα) := inferInstanceAs (CommRing (AdjoinRoot _))

instance [AlphaRoot pα] : IsDomain (ZAlpha pα) :=
  AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (AlphaRoot.irreducible (p := pα)))

/-- `ℤ` inside `ℤ[α]`. -/
noncomputable def ofInt : ℤ →+* ZAlpha pα := AdjoinRoot.of (toPolynomial pα)

/-- `α`. -/
noncomputable def root : ZAlpha pα := AdjoinRoot.root (toPolynomial pα)

/-- A polynomial over `ℤ` at `α`. -/
theorem eval₂_root (g : Polynomial ℤ) :
    Polynomial.eval₂ (ofInt (pα := pα)) root g = AdjoinRoot.mk (toPolynomial pα) g := by
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rfl

/-- `α` is a root of `p`. -/
theorem eval₂_root_self : Polynomial.eval₂ (ofInt (pα := pα)) root (toPolynomial pα) = 0 :=
  (eval₂_root _).trans AdjoinRoot.mk_self

/-- `ℤ[α]` into a ring with a root `x` of `p`, sending `α` to `x`. -/
noncomputable def lift {S : Type} [CommRing S] (x : S)
    (h : Polynomial.eval₂ (Int.castRingHom S) x (toPolynomial pα) = 0) : ZAlpha pα →+* S :=
  AdjoinRoot.lift (Int.castRingHom S) x h

@[simp] theorem lift_ofInt {S : Type} [CommRing S] (x : S)
    (h : Polynomial.eval₂ (Int.castRingHom S) x (toPolynomial pα) = 0) (c : ℤ) :
    lift x h (ofInt c) = c :=
  (AdjoinRoot.lift_of h).trans (eq_intCast _ c)

@[simp] theorem lift_root {S : Type} [CommRing S] (x : S)
    (h : Polynomial.eval₂ (Int.castRingHom S) x (toPolynomial pα) = 0) :
    lift x h (root (pα := pα)) = x :=
  AdjoinRoot.lift_root h

theorem natDegree_pos [AlphaRoot pα] : 0 < (toPolynomial pα).natDegree :=
  (AlphaRoot.monic (p := pα)).natDegree_pos.mpr fun h =>
    (AlphaRoot.irreducible (p := pα)).not_isUnit (h ▸ isUnit_one)

theorem natDegree_eq : (toPolynomial pα).natDegree = alphaDeg pα := by
  rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one, alphaDeg]

theorem alphaDeg_pos [AlphaRoot pα] : 0 < alphaDeg pα := natDegree_eq (pα := pα) ▸ natDegree_pos

/-- **The powers of `α` below `e` are independent over `ℤ`.** -/
theorem eq_zero_of_sum [AlphaRoot pα] (c : Fin (alphaDeg pα) → ℤ)
    (h : ∑ j, ofInt (pα := pα) (c j) * root ^ (j : ℕ) = 0) (j : Fin (alphaDeg pα)) : c j = 0 := by
  set g : Polynomial ℤ := ∑ j : Fin (alphaDeg pα), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have he : Polynomial.eval₂ (ofInt (pα := pα)) root g =
      ∑ j : Fin (alphaDeg pα), ofInt (pα := pα) (c j) * root ^ (j : ℕ) := by
    rw [← Polynomial.coe_eval₂RingHom, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have hg : toPolynomial pα ∣ g := AdjoinRoot.mk_eq_zero.mp ((eval₂_root g).symm.trans (he.trans h))
  have hdeg : g.degree < (toPolynomial pα).degree := by
    rw [Polynomial.degree_eq_natDegree (AlphaRoot.monic (p := pα)).ne_zero, natDegree_eq]
    exact Polynomial.degree_sum_fin_lt c
  have hg0 := Polynomial.eq_zero_of_dvd_of_degree_lt hg hdeg
  have := congrArg (fun q : Polynomial ℤ => q.coeff (j : ℕ)) hg0
  simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at this
  rwa [Finset.sum_eq_single j (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h).symm)
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl] at this

end ZAlpha

variable {pα : DensePoly ℤ} {n : ℕ}

/-- The value of a polynomial in `n + 1` variables, `α` last, over `ℤ[α]`: variable `i < n` is
`xᵢ`, and the last is `α`. -/
noncomputable def alphaEval (pα : DensePoly ℤ) (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Fin n) (ZAlpha pα) :=
  (Polynomial.eval₂RingHom (MvPolynomial.map ZAlpha.ofInt) (MvPolynomial.C ZAlpha.root)).comp
    (lastEquiv ℤ).toRingHom

theorem alphaEval_X_castSucc (i : Fin n) :
    alphaEval pα n (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp [alphaEval, lastEquiv_X_castSucc]

theorem alphaEval_X_last :
    alphaEval pα n (MvPolynomial.X (Fin.last n)) = MvPolynomial.C ZAlpha.root := by
  simp [alphaEval, lastEquiv_X_last]

/-- A polynomial in `α` over polynomials in the other variables, at `α`. -/
noncomputable def lastVal (pα : DensePoly ℤ) (A : DensePoly (Poly n)) :
    MvPolynomial (Fin n) (ZAlpha pα) :=
  Polynomial.eval₂ (MvPolynomial.map ZAlpha.ofInt) (MvPolynomial.C ZAlpha.root)
    (HexMvPolyTheory.recursiveMap A)

theorem lastVal_add (A B : DensePoly (Poly n)) :
    lastVal pα (A + B) = lastVal pα A + lastVal pα B := by
  rw [lastVal, HexMvPolyTheory.recursiveMap_add, Polynomial.eval₂_add]
  rfl

theorem lastVal_mul (A B : DensePoly (Poly n)) :
    lastVal pα (A * B) = lastVal pα A * lastVal pα B := by
  rw [lastVal, HexMvPolyTheory.recursiveMap_mul, Polynomial.eval₂_mul]
  rfl

/-- The value of a polynomial in the variables and `α`. -/
noncomputable def Poly.alphaVal (pα : DensePoly ℤ) (p : Poly (n + 1)) :
    MvPolynomial (Fin n) (ZAlpha pα) :=
  alphaEval pα n (HexMvPolyTheory.toMvPolynomial p)

theorem Poly.alphaVal_eq_lastVal (p : Poly (n + 1)) :
    p.alphaVal pα = lastVal pα (Poly.toLast p) := by
  rw [Poly.alphaVal, alphaEval, RingHom.comp_apply]
  change Polynomial.eval₂ _ _ (lastEquiv ℤ (HexMvPolyTheory.toMvPolynomial p)) = _
  rw [Poly.lastEquiv_toMvPolynomial]
  rfl

theorem coeff_recursiveMap (A : DensePoly (Poly n)) (j : ℕ) :
    (HexMvPolyTheory.recursiveMap A).coeff j = HexMvPolyTheory.toMvPolynomial (A.coeff j) := by
  rw [Bridge.recursiveMap_eq, Polynomial.coeff_map, coeff_toPolynomial]
  simp

/-- `lastVal` as a sum over the coefficients in `α`. -/
theorem lastVal_eq_sum (A : DensePoly (Poly n)) {N : ℕ} (hN : 0 < N) (hA : A.size ≤ N) :
    lastVal pα A = ∑ j ∈ Finset.range N,
      MvPolynomial.map ZAlpha.ofInt (HexMvPolyTheory.toMvPolynomial (A.coeff j)) *
        MvPolynomial.C ZAlpha.root ^ j := by
  rw [lastVal, Polynomial.eval₂_eq_sum_range' _ (n := N)]
  · simp only [coeff_recursiveMap]
  · rw [Bridge.recursiveMap_eq]
    refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
    rw [natDegree_toPolynomial, DensePoly.natDegree_eq_size_sub_one]
    omega

/-- **A polynomial in `α` with at most `e` coefficients is determined by its value.** -/
theorem lastVal_inj [AlphaRoot pα] {A B : DensePoly (Poly n)} (hA : A.size ≤ alphaDeg pα)
    (hB : B.size ≤ alphaDeg pα) (h : lastVal pα A = lastVal pα B) : A = B := by
  have he := ZAlpha.alphaDeg_pos (pα := pα)
  rw [lastVal_eq_sum A he hA, lastVal_eq_sum B he hB, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h
  apply DensePoly.ext_coeff
  intro j
  by_cases hj : j < alphaDeg pα
  · apply HexMvPolyTheory.toMvPolynomial_injective
    ext s
    have hcm : ∀ (P : MvPolynomial (Fin n) (ZAlpha pα)) (c : ZAlpha pα),
        (P * MvPolynomial.C c).coeff s = P.coeff s * c := fun P c => by
      rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
    have hs := congrArg (fun P : MvPolynomial (Fin n) (ZAlpha pα) => P.coeff s) h
    simp only [← sub_mul, ← map_sub, ← map_pow, MvPolynomial.coeff_sum, hcm,
      MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hs
    rw [Finset.sum_range (fun j => ZAlpha.ofInt ((HexMvPolyTheory.toMvPolynomial (A.coeff j) -
      HexMvPolyTheory.toMvPolynomial (B.coeff j)).coeff s) * ZAlpha.root ^ j)] at hs
    have := ZAlpha.eq_zero_of_sum (fun j : Fin (alphaDeg pα) =>
      (HexMvPolyTheory.toMvPolynomial (A.coeff j) -
        HexMvPolyTheory.toMvPolynomial (B.coeff j)).coeff s) hs ⟨j, hj⟩
    rwa [MvPolynomial.coeff_sub, sub_eq_zero] at this
  · rw [DensePoly.coeff_eq_zero_of_size_le A (by omega),
      DensePoly.coeff_eq_zero_of_size_le B (by omega)]

/-- Two polynomials in the variables and `α`, each with at most `e` coefficients in `α`, are
equal when their values are. -/
theorem Poly.eq_of_alphaVal [AlphaRoot pα] {p q : Poly (n + 1)}
    (hp : (Poly.toLast p).size ≤ alphaDeg pα) (hq : (Poly.toLast q).size ≤ alphaDeg pα)
    (h : p.alphaVal pα = q.alphaVal pα) : p = q :=
  Poly.toLast_injective (lastVal_inj hp hq (by
    rwa [← Poly.alphaVal_eq_lastVal, ← Poly.alphaVal_eq_lastVal]))

/-- `p` over the polynomials in the other variables is `0` at `α`. -/
theorem lastVal_alphaPoly : lastVal pα (alphaPoly pα n) = 0 := by
  have hr : HexMvPolyTheory.recursiveMap (alphaPoly pα n) =
      Polynomial.map MvPolynomial.C (toPolynomial pα) := by
    ext i : 2
    rw [coeff_recursiveMap, Polynomial.coeff_map, ← coeff_toPolynomial, alphaPoly,
      Bridge.coeff_toPolynomial_ofCoeffs_map Poly.C (by rfl), Poly.C,
      HexMvPolyTheory.toMvPolynomial_C]
  have hc : (MvPolynomial.map ZAlpha.ofInt).comp MvPolynomial.C =
      (MvPolynomial.C : ZAlpha pα →+* MvPolynomial (Fin n) (ZAlpha pα)).comp ZAlpha.ofInt :=
    RingHom.ext fun c => MvPolynomial.map_C _ _
  rw [lastVal, hr, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, ZAlpha.eval₂_root_self,
    map_zero]

theorem alphaPoly_coeff (i : ℕ) : (alphaPoly pα n).coeff i = Poly.C (pα.coeff i) := by
  rw [← coeff_toPolynomial, alphaPoly, Bridge.coeff_toPolynomial_ofCoeffs_map Poly.C (by rfl),
    coeff_toPolynomial]

theorem alphaPoly_ne_zero [AlphaRoot pα] : alphaPoly pα n ≠ 0 := fun h => by
  have hlc := (AlphaRoot.monic (p := pα)).leadingCoeff
  rw [Polynomial.leadingCoeff, coeff_toPolynomial] at hlc
  have := congrArg (DensePoly.coeff · ((toPolynomial pα).natDegree)) h
  simp only [alphaPoly_coeff, hlc, DensePoly.coeff_zero] at this
  exact Poly.C_one_ne_zero this

theorem size_alphaPoly_le : (alphaPoly pα n).size ≤ pα.size := by
  refine le_trans (DensePoly.size_ofCoeffs_le _) ?_
  simp only [Array.size_map, DensePoly.toArray]
  exact le_rfl

theorem leadingCoeff_alphaPoly [AlphaRoot pα] : (alphaPoly pα n).leadingCoeff = Poly.C 1 := by
  have hlc : pα.leadingCoeff = 1 := by
    rw [← HexPolyTheory.leadingCoeff_toPolynomial]
    exact (AlphaRoot.monic (p := pα)).leadingCoeff
  have hpos : 0 < pα.size := by
    by_contra h0
    have : pα = 0 := (DensePoly.size_eq_zero_iff pα).mp (by omega)
    rw [this] at hlc
    simp at hlc
  have hlast : (alphaPoly pα n).coeff (pα.size - 1) = Poly.C 1 := by
    rw [alphaPoly_coeff, ← DensePoly.leadingCoeff_eq_coeff_last pα hpos, hlc]
  have hsize : (alphaPoly pα n).size = pα.size := by
    refine le_antisymm size_alphaPoly_le
      (Nat.le_of_not_lt fun hlt => Poly.C_one_ne_zero (n := n) ?_)
    rw [← hlast]
    exact DensePoly.coeff_eq_zero_of_size_le _ (by omega)
  rw [DensePoly.leadingCoeff_eq_coeff_last _ (by omega), hsize, hlast]

theorem lastVal_scale (c : Poly n) (A : DensePoly (Poly n)) :
    lastVal pα (DensePoly.scale c A) =
      MvPolynomial.map ZAlpha.ofInt (HexMvPolyTheory.toMvPolynomial c) * lastVal pα A := by
  rw [lastVal, lastVal, Bridge.recursiveMap_eq, toPolynomial_scale, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Bridge.recursiveMap_eq]
  simp

/-- **Reduction keeps the value**, and leaves at most `e` coefficients in `α`. -/
theorem reduceLast_spec [AlphaRoot pα] (q : Poly (n + 1)) :
    (reduceLast pα q).alphaVal pα = q.alphaVal pα ∧
      (Poly.toLast (reduceLast pα q)).size ≤ alphaDeg pα := by
  unfold reduceLast
  split
  · exact ⟨rfl, Poly.size_toLast_le (by assumption)⟩
  · rw [Poly.alphaVal_eq_lastVal, Poly.alphaVal_eq_lastVal, Poly.toLast_ofLast]
    have hP := alphaPoly_ne_zero (pα := pα) (n := n)
    refine ⟨?_, ?_⟩
    · by_cases hlt : (Poly.toLast q).size < (alphaPoly pα n).size
      · rw [DensePoly.pseudoDivMod_of_size_lt _ _ hlt]
      · have h := DensePoly.pseudoDivMod_reconstruct (Poly.toLast q) _ hP (by omega)
        have h' := congrArg (lastVal pα) h
        rw [lastVal_scale, leadingCoeff_alphaPoly, lastVal_add, lastVal_mul, lastVal_alphaPoly,
          mul_zero, zero_add] at h'
        rw [← h']
        simp [Poly.C]
    · have := DensePoly.pseudoDivMod_remainder_lt (Poly.toLast q) _ hP
      have := size_alphaPoly_le (pα := pα) (n := n)
      unfold alphaDeg
      omega


namespace Poly

@[simp] theorem alphaVal_zero : (0 : Poly (n + 1)).alphaVal pα = 0 := by
  simp [alphaVal]

@[simp] theorem alphaVal_add (p q : Poly (n + 1)) :
    (p + q).alphaVal pα = p.alphaVal pα + q.alphaVal pα := by
  simp [alphaVal]

@[simp] theorem alphaVal_mul (p q : Poly (n + 1)) :
    (p * q).alphaVal pα = p.alphaVal pα * q.alphaVal pα := by
  simp [alphaVal]

@[simp] theorem alphaVal_neg (p : Poly (n + 1)) : (-p).alphaVal pα = -p.alphaVal pα := by
  simp [alphaVal]

@[simp] theorem alphaVal_sub (p q : Poly (n + 1)) :
    (p - q).alphaVal pα = p.alphaVal pα - q.alphaVal pα := by
  simp [alphaVal]

@[simp] theorem alphaVal_pow (p : Poly (n + 1)) (k : ℕ) :
    (p ^ k).alphaVal pα = p.alphaVal pα ^ k := by
  simp [alphaVal]

@[simp] theorem alphaVal_C (c : ℤ) :
    (C c : Poly (n + 1)).alphaVal pα = MvPolynomial.C (ZAlpha.ofInt c) := by
  simp [alphaVal, C]

end Poly

theorem reduceLast_eq_iff [AlphaRoot pα] (p q : Poly (n + 1)) :
    reduceLast pα p = reduceLast pα q ↔ p.alphaVal pα = q.alphaVal pα := by
  constructor
  · intro h
    rw [← (reduceLast_spec p).1, ← (reduceLast_spec q).1, h]
  · intro h
    exact Poly.eq_of_alphaVal (reduceLast_spec p).2 (reduceLast_spec q).2
      (by rw [(reduceLast_spec p).1, (reduceLast_spec q).1, h])

theorem reduceLast_zero [AlphaRoot pα] : reduceLast pα (0 : Poly (n + 1)) = 0 := by
  have h : Poly.degLast (0 : Poly (n + 1)) < alphaDeg pα := by
    simpa [Poly.degLast] using ZAlpha.alphaDeg_pos (pα := pα)
  simp [reduceLast, h]

theorem alphaVal_reduceLast [AlphaRoot pα] (q : Poly (n + 1)) :
    (reduceLast pα q).alphaVal pα = q.alphaVal pα :=
  (reduceLast_spec q).1


section Rep

namespace Alpha

/-- With `e ≥ 1`, `p` is the minimal polynomial of `α`. -/
theorem root [Alpha pα] (h : 0 < alphaDeg pα) : AlphaRoot pα :=
  (Alpha.spec (p := pα)).resolve_left fun h0 => by
    rw [h0, alphaDeg_none] at h
    exact Nat.lt_irrefl 0 h

/-- With `e = 0`, there is no algebraic constant. -/
theorem eq_zero [Alpha pα] (h : alphaDeg pα = 0) : pα = 0 :=
  (Alpha.spec (p := pα)).resolve_right fun hr => by
    have := hr
    have := ZAlpha.alphaDeg_pos (pα := pα)
    omega

end Alpha

namespace ZAlpha

theorem isPrime_span [Alpha pα] : (Ideal.span {toPolynomial pα}).IsPrime := by
  rcases Alpha.spec (p := pα) with h | h
  · rw [h, HexPolyTheory.toPolynomial_zero, Ideal.span_singleton_eq_bot.mpr rfl]
    exact Ideal.isPrime_bot
  · exact (Ideal.span_singleton_prime h.irreducible.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h.irreducible)

instance isDomain [Alpha pα] : IsDomain (ZAlpha pα) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr isPrime_span

theorem degree_ne_zero [Alpha pα] : (toPolynomial pα).degree ≠ 0 := by
  rcases Alpha.spec (p := pα) with h | h
  · rw [h, HexPolyTheory.toPolynomial_zero, Polynomial.degree_zero]
    exact WithBot.bot_ne_zero
  · rw [Polynomial.degree_eq_natDegree h.monic.ne_zero]
    exact_mod_cast (natDegree_pos (pα := pα)).ne'

/-- `ℤ` is inside `ℤ[α]`. -/
theorem ofInt_injective [Alpha pα] : Function.Injective (ofInt (pα := pα)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero degree_ne_zero

end ZAlpha

/-- The value of a polynomial in the `n` variables of `K n` over `ℤ[α]`: `α`, when it is a
variable, goes to `α`, and every other variable to itself. -/
noncomputable def repEval (pα : DensePoly ℤ) (n : ℕ) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZAlpha pα) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ZAlpha.ofInt) fun i =>
    if isAlphaVar pα i then MvPolynomial.C ZAlpha.root else MvPolynomial.X i

@[simp] theorem repEval_C (c : ℤ) :
    repEval pα n (MvPolynomial.C c) = MvPolynomial.C (ZAlpha.ofInt c) := by
  simp [repEval]

theorem repEval_X (i : Fin n) :
    repEval pα n (MvPolynomial.X i) =
      if isAlphaVar pα i then MvPolynomial.C ZAlpha.root else MvPolynomial.X i := by
  simp [repEval]

theorem repEval_X_of_not (i : Fin n) (hi : isAlphaVar pα i = false) :
    repEval pα n (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [repEval_X, hi]

/-- Without `α` among the variables, `repEval` only puts the coefficients in `ℤ[α]`. -/
theorem repEval_eq_map (h : ∀ i : Fin n, isAlphaVar pα i = false) :
    repEval pα n = MvPolynomial.map ZAlpha.ofInt :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [repEval_X_of_not i (h i)]

theorem isAlphaVar_of_alphaDeg (h : alphaDeg pα = 0) (i : Fin n) : isAlphaVar pα i = false := by
  simp [isAlphaVar, h]

/-- With `α` the last variable, `repEval` is `alphaEval` read in `n + 1` variables. -/
theorem repEval_succ (h : 0 < alphaDeg pα) (P : MvPolynomial (Fin (n + 1)) ℤ) :
    repEval pα (n + 1) P = MvPolynomial.rename Fin.castSucc (alphaEval pα n P) := by
  have e : repEval pα (n + 1) =
      (MvPolynomial.rename (R := ZAlpha pα) Fin.castSucc).toRingHom.comp (alphaEval pα n) :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [repEval_X, isAlphaVar, h, alphaEval_X_last]
      · rw [repEval_X_of_not _ (by simp [isAlphaVar, Fin.val_castSucc, j.isLt.ne])]
        simp [alphaEval_X_castSucc]
  rw [e]
  rfl

theorem repEval_injective_of_alphaDeg [Alpha pα] (h : alphaDeg pα = 0) :
    Function.Injective (repEval pα n) := by
  rw [repEval_eq_map (isAlphaVar_of_alphaDeg h)]
  exact MvPolynomial.map_injective _ ZAlpha.ofInt_injective

theorem repEval_zero_injective [Alpha pα] : Function.Injective (repEval pα 0) := by
  rw [repEval_eq_map fun i => i.elim0]
  exact MvPolynomial.map_injective _ ZAlpha.ofInt_injective

/-- The polynomials in the `n` variables of `K n` modulo the multiples of `p(α)`: those with the
same value over `ℤ[α]`. -/
def RepRing (pα : DensePoly ℤ) (n : ℕ) : Type :=
  MvPolynomial (Fin n) ℤ ⧸ RingHom.ker (repEval pα n)

noncomputable instance : CommRing (RepRing pα n) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker (repEval pα n)))

instance [Alpha pα] : IsDomain (RepRing pα n) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (RingHom.ker_isPrime _)

/-- A polynomial over `ℤ` in `RepRing p n`. -/
noncomputable def RepRing.mk (pα : DensePoly ℤ) (n : ℕ) : MvPolynomial (Fin n) ℤ →+* RepRing pα n :=
  Ideal.Quotient.mk _

theorem RepRing.mk_surjective : Function.Surjective (RepRing.mk pα n) :=
  Ideal.Quotient.mk_surjective

theorem RepRing.mk_eq_zero {P : MvPolynomial (Fin n) ℤ} :
    RepRing.mk pα n P = 0 ↔ repEval pα n P = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.trans RingHom.mem_ker

theorem RepRing.mk_eq_mk {P Q : MvPolynomial (Fin n) ℤ} :
    RepRing.mk pα n P = RepRing.mk pα n Q ↔ repEval pα n P = repEval pα n Q := by
  rw [← sub_eq_zero, ← map_sub, RepRing.mk_eq_zero, map_sub, sub_eq_zero]

/-- Evaluation at a point `x` of a commutative ring that sends `α` to a root `a` of `p`, through
`RepRing p n`: it factors through `repEval`, with `α` at `a`. -/
noncomputable def RepRing.evalAt {S : Type} [CommRing S] (a : S)
    (ha : Polynomial.eval₂ (Int.castRingHom S) a (toPolynomial pα) = 0) (x : Fin n → S)
    (hx : ∀ i, isAlphaVar pα i = true → x i = a) : RepRing pα n →+* S :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom S) x) fun P hP => by
    have e : MvPolynomial.eval₂Hom (Int.castRingHom S) x =
        (MvPolynomial.eval₂Hom (ZAlpha.lift a ha) x).comp (repEval pα n) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · simp
      · rw [RingHom.comp_apply, repEval_X]
        cases hi : isAlphaVar pα i
        · simp
        · simp [hx i hi]
    rw [e, RingHom.comp_apply, RingHom.mem_ker.mp hP, map_zero]

theorem RepRing.evalAt_mk {S : Type} [CommRing S] (a : S)
    (ha : Polynomial.eval₂ (Int.castRingHom S) a (toPolynomial pα) = 0) (x : Fin n → S)
    (hx : ∀ i, isAlphaVar pα i = true → x i = a) (P : MvPolynomial (Fin n) ℤ) :
    RepRing.evalAt a ha x hx (RepRing.mk pα n P) = MvPolynomial.eval₂Hom (Int.castRingHom S) x P :=
  Ideal.Quotient.lift_mk _ _ _

/-- The value of a representative of `K n`. -/
noncomputable def Poly.val (pα : DensePoly ℤ) (p : Poly n) : RepRing pα n :=
  RepRing.mk pα n (HexMvPolyTheory.toMvPolynomial p)

namespace Poly

@[simp] theorem val_zero : (0 : Poly n).val pα = 0 := by simp [val]

@[simp] theorem val_add (p q : Poly n) : (p + q).val pα = p.val pα + q.val pα := by
  simp [val]

@[simp] theorem val_mul (p q : Poly n) : (p * q).val pα = p.val pα * q.val pα := by
  simp [val]

@[simp] theorem val_neg (p : Poly n) : (-p).val pα = -p.val pα := by simp [val]

@[simp] theorem val_sub (p q : Poly n) : (p - q).val pα = p.val pα - q.val pα := by
  simp [val]

@[simp] theorem val_pow (p : Poly n) (k : ℕ) : (p ^ k).val pα = p.val pα ^ k := by
  simp [val]

@[simp] theorem val_C (c : ℤ) : (C c : Poly n).val pα = c := by
  simp [val, C, eq_intCast MvPolynomial.C c]

theorem val_eq_zero {p : Poly n} :
    p.val pα = 0 ↔ repEval pα n (HexMvPolyTheory.toMvPolynomial p) = 0 :=
  RepRing.mk_eq_zero

theorem val_eq_val {p q : Poly n} : p.val pα = q.val pα ↔
    repEval pα n (HexMvPolyTheory.toMvPolynomial p) =
      repEval pα n (HexMvPolyTheory.toMvPolynomial q) :=
  RepRing.mk_eq_mk

theorem val_surjective : Function.Surjective (Poly.val (n := n) pα) := fun z => by
  obtain ⟨P, rfl⟩ := RepRing.mk_surjective (pα := pα) z
  obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) P
  exact ⟨p, rfl⟩

end Poly

/-- Two representatives reduce to the same polynomial exactly when their values are equal. -/
theorem reduceAlpha_eq_iff [Alpha pα] (p q : Poly n) :
    reduceAlpha pα p = reduceAlpha pα q ↔ p.val pα = q.val pα := by
  rw [Poly.val_eq_val]
  cases n with
  | zero =>
    change p = q ↔ _
    rw [repEval_zero_injective.eq_iff, HexMvPolyTheory.toMvPolynomial_injective.eq_iff]
  | succ m =>
    by_cases h : alphaDeg pα = 0
    · simp only [reduceAlpha, h, ↓reduceIte]
      rw [(repEval_injective_of_alphaDeg h).eq_iff,
        HexMvPolyTheory.toMvPolynomial_injective.eq_iff]
    · have := Alpha.root (Nat.pos_of_ne_zero h)
      simp only [reduceAlpha, h, ↓reduceIte]
      rw [reduceLast_eq_iff, repEval_succ (Nat.pos_of_ne_zero h),
        repEval_succ (Nat.pos_of_ne_zero h),
        (MvPolynomial.rename_injective _ (Fin.castSucc_injective m)).eq_iff, Poly.alphaVal,
        Poly.alphaVal]

theorem reduceAlpha_zero [Alpha pα] : reduceAlpha pα (0 : Poly n) = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    by_cases h : alphaDeg pα = 0
    · simp [reduceAlpha, h]
    · have := Alpha.root (Nat.pos_of_ne_zero h)
      simp only [reduceAlpha, h, ↓reduceIte]
      exact reduceLast_zero

/-- **`isZeroAlpha` decides whether the value is `0`.** -/
theorem isZeroAlpha_iff [Alpha pα] (q : Poly n) : isZeroAlpha pα q = true ↔ q.val pα = 0 := by
  rw [isZeroAlpha, beq_iff_eq, Poly.termCount_eq_zero_iff, ← reduceAlpha_zero (pα := pα) (n := n),
    reduceAlpha_eq_iff, Poly.val_zero]

/-- **Reduction keeps the value.** -/
theorem val_reduceAlpha [Alpha pα] (q : Poly n) : (reduceAlpha pα q).val pα = q.val pα := by
  refine (reduceAlpha_eq_iff _ _).mp ?_
  cases n with
  | zero => rfl
  | succ m =>
    by_cases h : alphaDeg pα = 0
    · simp [reduceAlpha, h]
    · have := Alpha.root (Nat.pos_of_ne_zero h)
      simp only [reduceAlpha, h, ↓reduceIte]
      exact (reduceLast_eq_iff _ _).mpr (alphaVal_reduceLast q)

end Rep

section Operations

theorem isAlphaVar_succ (i : Fin n) : isAlphaVar pα i.succ = isAlphaVar pα i := by
  simp [isAlphaVar, Fin.val_succ]

/-- The new variable `0` commutes with the value over `ℤ[α]`. -/
theorem repEval_mvLift (P : MvPolynomial (Fin n) ℤ) :
    repEval pα (n + 1) (Poly.mvLift P) = Poly.mvLift (repEval pα n P) := by
  have h : (repEval pα (n + 1)).comp Poly.mvLift =
      (Poly.mvLift (R := ZAlpha pα) (n := n)).comp (repEval pα n) :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun i => by
      simp only [RingHom.comp_apply, Poly.mvLift_X, repEval_X, isAlphaVar_succ]
      split <;> simp [Poly.mvLift_C, Poly.mvLift_X]
  exact RingHom.congr_fun h P

/-- `RepRing p n` inside `RepRing p (n + 1)`, through the new variable `0`. -/
noncomputable def RepRing.lift : RepRing pα n →+* RepRing pα (n + 1) :=
  Ideal.Quotient.lift _ ((RepRing.mk pα (n + 1)).comp Poly.mvLift) fun P hP => by
    rw [RingHom.mem_ker] at hP
    rw [RingHom.comp_apply, RepRing.mk_eq_zero, repEval_mvLift, hP, map_zero]

@[simp] theorem RepRing.lift_mk (P : MvPolynomial (Fin n) ℤ) :
    RepRing.lift (RepRing.mk pα n P) = RepRing.mk pα (n + 1) (Poly.mvLift P) :=
  Ideal.Quotient.lift_mk _ _ _

theorem RepRing.lift_injective : Function.Injective (RepRing.lift (pα := pα) (n := n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := RepRing.mk_surjective z
  rw [RepRing.lift_mk, RepRing.mk_eq_zero, repEval_mvLift] at hz
  rw [RepRing.mk_eq_zero]
  exact Poly.mvLift_injective (hz.trans (map_zero _).symm)

theorem Poly.val_lift (p : Poly n) : (Poly.lift p).val pα = RepRing.lift (p.val pα) := by
  rw [Poly.val, Poly.val, RepRing.lift_mk, Poly.toMvPolynomial_lift]

/-- The partial derivative in a variable other than `α` commutes with the value over `ℤ[α]`. -/
theorem repEval_pderiv (i : Fin n) (hi : isAlphaVar pα i = false)
    (P : MvPolynomial (Fin n) ℤ) :
    repEval pα n (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (repEval pα n P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C, repEval_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hX : repEval pα n (MvPolynomial.pderiv i (MvPolynomial.X j)) =
        MvPolynomial.pderiv i (repEval pα n (MvPolynomial.X j)) := by
      by_cases hji : j = i
      · subst hji
        rw [repEval_X_of_not _ hi]
        simp
      · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero, repEval_X]
        split
        · rw [MvPolynomial.pderiv_C]
        · rw [MvPolynomial.pderiv_X_of_ne hji]
    rw [map_mul (repEval pα n), Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul (repEval pα n),
      map_mul (repEval pα n), hp, hX]

theorem isAlphaVar_zero [h : AlphaFits pα n] : isAlphaVar pα (0 : Fin (n + 1)) = false := by
  rcases h.fits with h | h
  · simp [isAlphaVar, h]
  · simp [isAlphaVar]
    omega

/-- Variable `0` comes out first, before the value over `ℤ[α]`, when it is not `α`. -/
theorem finSuccEquiv_repEval [AlphaFits pα n] (P : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv (ZAlpha pα) n (repEval pα (n + 1) P) =
      Polynomial.map (repEval pα n) (MvPolynomial.finSuccEquiv ℤ n P) := by
  have h : (MvPolynomial.finSuccEquiv (ZAlpha pα) n).toRingHom.comp (repEval pα (n + 1)) =
      (Polynomial.mapRingHom (repEval pα n)).comp
        (MvPolynomial.finSuccEquiv ℤ n).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    change MvPolynomial.finSuccEquiv (ZAlpha pα) n (repEval pα (n + 1) (MvPolynomial.X i)) =
      Polynomial.map (repEval pα n) (MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.X i))
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [repEval_X_of_not _ isAlphaVar_zero, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
    · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, repEval_X, repEval_X,
        isAlphaVar_succ]
      split
      · simp [MvPolynomial.finSuccEquiv_apply]
      · rw [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun h P

section Split

variable {nc : ℕ}

/-- The variables of `K (nc + n)` as the generators, the first `n`, and the constants, the last
`nc`. -/
def splitVar (i : Fin (nc + n)) : Fin n ⊕ Fin nc :=
  if h : i.val < n then .inl ⟨i, h⟩ else .inr ⟨i - n, by have := i.isLt; omega⟩

theorem splitVar_of_lt (i : Fin (nc + n)) (h : i.val < n) : splitVar i = .inl ⟨i, h⟩ := by
  simp [splitVar, h]

theorem splitVar_of_not_lt (i : Fin (nc + n)) (h : ¬ i.val < n) :
    splitVar i = .inr ⟨i - n, by have := i.isLt; omega⟩ := by
  simp [splitVar, h]

theorem splitVar_injective : Function.Injective (splitVar (nc := nc) (n := n)) := by
  intro i j h
  unfold splitVar at h
  apply Fin.ext
  split_ifs at h with hi hj hj <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h <;> omega

/-- The value over `ℤ[α]` of the constant variables, after the generators are taken out. -/
theorem map_repEval_sumAlgEquiv [AlphaFits pα nc] (P : MvPolynomial (Fin (nc + n)) ℤ) :
    MvPolynomial.map (repEval pα nc)
        (MvPolynomial.sumAlgEquiv ℤ (Fin n) (Fin nc) (MvPolynomial.rename splitVar P)) =
      MvPolynomial.sumAlgEquiv (ZAlpha pα) (Fin n) (Fin nc)
        (MvPolynomial.rename splitVar (repEval pα (nc + n) P)) := by
  have h : (MvPolynomial.map (repEval pα nc)).comp
      ((MvPolynomial.sumAlgEquiv ℤ (Fin n) (Fin nc)).toRingEquiv.toRingHom.comp
        (MvPolynomial.rename splitVar).toRingHom) =
      ((MvPolynomial.sumAlgEquiv (ZAlpha pα) (Fin n) (Fin nc)).toRingEquiv.toRingHom.comp
        (MvPolynomial.rename splitVar).toRingHom).comp (repEval pα (nc + n)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv, repEval_X]
      by_cases hi : i.val < n
      · have hα : isAlphaVar pα i = false := isAlphaVar_castLE (n := n) ⟨i, hi⟩
        simp [hα, splitVar_of_lt i hi, MvPolynomial.sumAlgEquiv_X_inl]
      · rw [isAlphaVar_inr i hi]
        cases hα : isAlphaVar pα (⟨i - n, by have := i.isLt; omega⟩ : Fin nc) <;>
          simp [splitVar_of_not_lt i hi, MvPolynomial.sumAlgEquiv_X_inr,
            MvPolynomial.sumAlgEquiv_C_inl, repEval_X, hα]
  exact RingHom.congr_fun h P

end Split

end Operations

end RepPart

/-! The field `K n` of a tower with `n` variables, `α` last when there is an algebraic constant:
fractions of two polynomials in the variables, as a quotient of `Frac n` by equality of value in
`KModel p n`, the field of fractions of `RepRing p n`. Its field instance is the arithmetic of
`Programs/Fraction`, and its laws are transported from that fraction field. -/

section FieldLawsPart

open Hex
open scoped HexMvPolyTheory

/-- The rational functions in `n` variables over `R`: the fractions of Mathlib's polynomials.
Over `ℤ` it is the model of `K n`, and over a field `k` the model of a tower. It is a definition, so
that all of its algebra comes from the instances below. -/
def Model (R : Type) [CommRing R] (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) R)

namespace Model

variable (R : Type) [CommRing R] [IsDomain R] (n : ℕ)

noncomputable instance : Field (Model R n) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial (Fin n) R)))

noncomputable instance : Algebra (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (Algebra _ (FractionRing (MvPolynomial (Fin n) R)))

instance : IsFractionRing (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (IsFractionRing _ (FractionRing (MvPolynomial (Fin n) R)))

noncomputable instance : Algebra R (Model R n) :=
  inferInstanceAs (Algebra R (FractionRing (MvPolynomial (Fin n) R)))

instance : IsScalarTower R (MvPolynomial (Fin n) R) (Model R n) :=
  inferInstanceAs (IsScalarTower R _ (FractionRing (MvPolynomial (Fin n) R)))

end Model

variable {n : ℕ} {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- The model of `K n`: the field of fractions of `RepRing p n`, the polynomials over `ℤ` in the
variables of `K n` modulo the multiples of `p(α)`. -/
def KModel (pα : Hex.DensePoly ℤ) (n : ℕ) : Type := FractionRing (RepRing pα n)

namespace KModel

noncomputable instance : Field (KModel pα n) :=
  inferInstanceAs (Field (FractionRing (RepRing pα n)))

noncomputable instance : Algebra (RepRing pα n) (KModel pα n) :=
  inferInstanceAs (Algebra _ (FractionRing (RepRing pα n)))

instance : IsFractionRing (RepRing pα n) (KModel pα n) :=
  inferInstanceAs (IsFractionRing _ (FractionRing (RepRing pα n)))

/-- `KModel p n` inside `KModel p (n + 1)`, through the new variable `0`. -/
noncomputable def lift : KModel pα n →+* KModel pα (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (RepRing pα (n + 1)) (KModel pα (n + 1))).comp RepRing.lift)
    ((IsFractionRing.injective _ (KModel pα (n + 1))).comp RepRing.lift_injective)

theorem lift_algebraMap (z : RepRing pα n) :
    lift (algebraMap (RepRing pα n) (KModel pα n) z) =
      algebraMap (RepRing pα (n + 1)) (KModel pα (n + 1)) (RepRing.lift z) :=
  IsFractionRing.lift_algebraMap _ _

end KModel

namespace Poly

/-- A polynomial in the variables of `K n` as an element of the model. -/
noncomputable def toModel (p : Poly n) : KModel pα n :=
  algebraMap (RepRing pα n) (KModel pα n) (p.val pα)

@[simp] theorem toModel_zero : (0 : Poly n).toModel (pα := pα) = 0 := by simp [toModel]

@[simp] theorem toModel_C (c : ℤ) : (C c : Poly n).toModel (pα := pα) = c := by
  rw [toModel, val_C, map_intCast]

@[simp] theorem toModel_one : (1 : Poly n).toModel (pα := pα) = 1 := by
  have h : (1 : Poly n) = C 1 := rfl
  rw [h, toModel_C, Int.cast_one]

@[simp] theorem toModel_add (p q : Poly n) :
    (p + q).toModel (pα := pα) = p.toModel + q.toModel := by
  simp [toModel]

@[simp] theorem toModel_mul (p q : Poly n) :
    (p * q).toModel (pα := pα) = p.toModel * q.toModel := by
  simp [toModel]

@[simp] theorem toModel_neg (p : Poly n) : (-p).toModel (pα := pα) = -p.toModel := by
  simp [toModel]

@[simp] theorem toModel_sub (p q : Poly n) :
    (p - q).toModel (pα := pα) = p.toModel - q.toModel := by
  simp [toModel]

@[simp] theorem toModel_pow (p : Poly n) (k : ℕ) :
    (p ^ k).toModel (pα := pα) = p.toModel ^ k := by
  simp [toModel]

theorem toModel_eq_zero_iff {p : Poly n} : p.toModel (pα := pα) = 0 ↔ p.val pα = 0 :=
  (map_eq_zero_iff _ (IsFractionRing.injective _ _))

theorem toModel_eq_iff {p q : Poly n} :
    p.toModel (pα := pα) = q.toModel ↔ p.val pα = q.val pα :=
  (IsFractionRing.injective _ _).eq_iff

@[simp] theorem toModel_reduceAlpha (p : Poly n) :
    (reduceAlpha pα p).toModel (pα := pα) = p.toModel := by
  rw [toModel, val_reduceAlpha, toModel]

theorem isZeroAlpha_iff_toModel (p : Poly n) :
    isZeroAlpha pα p = true ↔ p.toModel (pα := pα) = 0 := by
  rw [isZeroAlpha_iff, toModel_eq_zero_iff]

theorem toModel_C_one : (C 1 : Poly n).toModel (pα := pα) = 1 := by simp

theorem mul_ne_zero {p q : Poly n} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := fun h => by
  have h' := congrArg HexMvPolyTheory.toMvPolynomial h
  rw [HexMvPolyTheory.toMvPolynomial_mul, HexMvPolyTheory.toMvPolynomial_zero,
    _root_.mul_eq_zero] at h'
  rcases h' with h' | h'
  · exact hp (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))
  · exact hq (HexMvPolyTheory.toMvPolynomial_injective (h'.trans
      HexMvPolyTheory.toMvPolynomial_zero.symm))

theorem toModel_lift (p : Poly n) : (lift p).toModel (pα := pα) = KModel.lift p.toModel := by
  rw [toModel, val_lift, toModel, KModel.lift_algebraMap]

end Poly

/-- The rational functions in `n` variables over `R` inside those in `n + 1`, through
`Poly.mvLift`. -/
noncomputable def liftModel {R : Type} [CommRing R] [IsDomain R] : Model R n →+* Model R (n + 1) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) R) (Model R (n + 1))).comp Poly.mvLift)
    ((IsFractionRing.injective _ (Model R (n + 1))).comp Poly.mvLift_injective)

/-- The rational functions in `n` variables as an algebra under those in `n + 1`, by
`liftModel`. -/
noncomputable instance {R : Type} [CommRing R] [IsDomain R] :
    Algebra (Model R n) (Model R (n + 1)) :=
  liftModel.toAlgebra

theorem algebraMap_model {R : Type} [CommRing R] [IsDomain R] (z : Model R n) :
    algebraMap (Model R n) (Model R (n + 1)) z = liftModel z :=
  rfl

namespace Frac

/-- The value of a fraction in the model. A denominator that is `0` there gives `0`. -/
noncomputable def toModel (a : Frac n) : KModel pα n := a.num.toModel / a.den.toModel

@[simp] theorem toModel_mk (p q : Poly n) :
    (⟨p, q⟩ : Frac n).toModel (pα := pα) = p.toModel / q.toModel :=
  rfl

@[simp] theorem toModel_zero : (zero : Frac n).toModel (pα := pα) = 0 := by simp [zero]

@[simp] theorem toModel_one : (one : Frac n).toModel (pα := pα) = 1 := by simp [one]

@[simp] theorem toModel_ofPoly (p : Poly n) :
    (ofPoly pα p).toModel (pα := pα) = p.toModel := by
  simp [ofPoly]

@[simp] theorem toModel_norm (a : Frac n) : (a.norm pα).toModel (pα := pα) = a.toModel := by
  unfold norm
  split
  · rename_i h
    rw [Poly.isZeroAlpha_iff_toModel] at h
    simp [toModel, h, zero]
  · rfl

theorem norm_den_ne_zero (a : Frac n) : (a.norm pα).den.toModel (pα := pα) ≠ 0 := by
  unfold norm
  split
  · simp [zero]
  · rename_i h
    rwa [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZeroAlpha_iff_toModel] at h

/-- A fraction is `0` exactly when its numerator or its denominator reduces to `0`. -/
theorem toModel_eq_zero_iff (a : Frac n) :
    a.toModel (pα := pα) = 0 ↔ (isZeroAlpha pα a.num || isZeroAlpha pα a.den) = true := by
  simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, toModel, div_eq_zero_iff]

theorem sameValue_iff (a b : Frac n) :
    a.sameValue pα b = true ↔ a.toModel (pα := pα) = b.toModel := by
  have ha := toModel_eq_zero_iff (pα := pα) a
  have hb := toModel_eq_zero_iff (pα := pα) b
  unfold sameValue
  dsimp only
  split_ifs with hz h
  · rw [Bool.and_eq_true, ← ha, ← hb]
    rcases Bool.or_eq_true _ _ ▸ hz with hz | hz
    · rw [ha.mpr hz]
      exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
    · rw [hb.mpr hz]
      exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [beq_iff_eq, toModel, toModel, h.1, h.2, Poly.toModel_C_one, div_one, div_one,
      reduceAlpha_eq_iff, Poly.toModel_eq_iff]
  · simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, not_or] at hz
    rw [beq_iff_eq, reduceAlpha_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul,
      Poly.toModel_mul, toModel, toModel, div_eq_div_iff hz.1.2 hz.2.2]

@[simp] theorem toModel_neg (a : Frac n) : a.neg.toModel (pα := pα) = -a.toModel := by
  simp [neg, toModel, neg_div]

@[simp] theorem toModel_npow (a : Frac n) (k : ℕ) :
    (a.npow pα k).toModel (pα := pα) = a.toModel ^ k := by
  simp [npow, toModel, div_pow]

@[simp] theorem toModel_ofInt (k : ℤ) : (ofInt k : Frac n).toModel (pα := pα) = k := by
  simp [ofInt]

@[simp] theorem toModel_lift (a : Frac n) :
    a.lift.toModel (pα := pα) = KModel.lift a.toModel := by
  simp [lift, toModel, Poly.toModel_lift, map_div₀]

@[simp] theorem toModel_unitNorm (a : Frac n) :
    a.unitNorm.toModel (pα := pα) = a.toModel := by
  unfold unitNorm
  dsimp only
  split
  · rfl
  · have hu : (Poly.C (normUnit (MvPoly.leadingCoeff a.den) : ℤ) : Poly n).toModel
        (pα := pα) ≠ 0 := by
      rw [Poly.toModel_C]
      exact ((Units.isUnit _).map (Int.castRingHom (KModel pα n))).ne_zero
    rw [toModel_mk, Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hu]
    rfl

theorem toModel_cancel (p q g : Poly n) (hq : q.toModel (pα := pα) ≠ 0) :
    (cancel p q g).toModel (pα := pα) = p.toModel / q.toModel := by
  unfold cancel
  rw [toModel_unitNorm]
  split
  · rfl
  · dsimp only
    generalize Poly.exactDiv n p g = p'
    generalize Poly.exactDiv n q g = q'
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel (pα := pα) ≠ 0 := fun h0 =>
        hq (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
      rw [toModel_mk]
      conv_rhs => rw [← h1, ← h2]
      rw [Poly.toModel_mul, Poly.toModel_mul, mul_div_mul_right _ _ hg]
    · rfl

@[simp] theorem toModel_reduce (p q : Poly n) :
    (reduce pα p q).toModel (pα := pα) = p.toModel / q.toModel := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel] at h
    rcases h with h | h <;> simp [h]
  · rename_i h
    simp only [Bool.or_eq_true, Poly.isZeroAlpha_iff_toModel, not_or] at h
    split
    · rfl
    · exact toModel_cancel _ _ _ h.1

/-- **The inverse**: `den s / N` once `s num = N ≠ 0` checks modulo `p`, which is
`den / num`, and otherwise `den / num` itself. -/
@[simp] theorem toModel_inv (a : Frac n) : (a.inv pα).toModel (pα := pα) = a.toModel⁻¹ := by
  unfold inv
  split
  · rename_i s N _
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨hN, hs⟩ := h
      rw [reduceAlpha_eq_iff, ← Poly.toModel_eq_iff, Poly.toModel_mul] at hs
      have hN' : N.toModel (pα := pα) ≠ 0 := by
        rwa [Ne, ← Poly.isZeroAlpha_iff_toModel, Bool.not_eq_true]
      have hs0 : s.toModel (pα := pα) ≠ 0 := fun h0 => hN' (by rw [← hs, h0, zero_mul])
      rw [toModel_reduce, Poly.toModel_mul, toModel, ← hs, inv_div, mul_comm (s.toModel),
        mul_div_mul_right _ _ hs0]
    · simp [toModel]
  · simp [toModel]

@[simp] theorem toModel_zpow (a : Frac n) (k : ℤ) :
    (a.zpow pα k).toModel (pα := pα) = a.toModel ^ k := by
  cases k with
  | ofNat k => simp [zpow]
  | negSucc k => simp [zpow, zpow_negSucc]

@[simp] theorem toModel_divPoly (a : Frac n) (d s : Poly n) :
    (a.divPoly pα d s).toModel (pα := pα) = a.toModel / d.toModel := by
  unfold divPoly
  dsimp only
  split
  · rename_i h
    rw [Poly.isZeroAlpha_iff_toModel, Poly.toModel_mul, _root_.mul_eq_zero] at h
    rcases h with h | h <;> simp [toModel, h, zero]
  · rename_i h
    rw [Bool.not_eq_true, ← Bool.not_eq_true, Poly.isZeroAlpha_iff_toModel] at h
    rw [toModel_cancel _ _ _ h, Poly.toModel_mul, toModel, div_div]

@[simp] theorem toModel_add (a b : Frac n) :
    (add pα a b).toModel (pα := pα) = a.toModel + b.toModel := by
  rw [← toModel_norm (pα := pα) a, ← toModel_norm (pα := pα) b]
  have ha := norm_den_ne_zero (pα := pα) a
  have hb := norm_den_ne_zero (pα := pα) b
  unfold add
  generalize a.norm pα = a at ha
  generalize b.norm pα = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_add, Poly.toModel_C_one, div_one,
      div_one, div_one]
  split
  · rename_i h
    have h : a.den = b.den := by simpa using h
    rw [toModel_reduce, toModel, toModel, Poly.toModel_add, h, add_div]
  · generalize Poly.gcd n a.den b.den = g
    generalize hA : Poly.exactDiv n a.den g = ad
    generalize hB : Poly.exactDiv n b.den g = bd
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨h1, h2⟩ := hc
      have hg : g.toModel (pα := pα) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, mul_zero])
      have had : ad.toModel (pα := pα) ≠ 0 := fun h0 =>
        ha (by rw [← h1, Poly.toModel_mul, h0, zero_mul])
      have hbd : bd.toModel (pα := pα) ≠ 0 := fun h0 =>
        hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
      have key : (reduceAlpha pα (a.num * bd + b.num * ad)).toModel (pα := pα) /
          (ad * b.den).toModel = a.toModel + b.toModel := by
        simp only [toModel, ← h1, ← h2, Poly.toModel_reduceAlpha, Poly.toModel_add,
          Poly.toModel_mul]
        field_simp
      have hden : (ad * b.den).toModel (pα := pα) ≠ 0 := by
        rw [Poly.toModel_mul]; exact _root_.mul_ne_zero had hb
      split
      · rw [toModel_unitNorm]; exact key
      · rw [toModel_cancel _ _ _ hden]; exact key
    · rw [toModel_reduce, toModel, toModel, Poly.toModel_add, Poly.toModel_mul, Poly.toModel_mul,
        Poly.toModel_mul, div_add_div _ _ ha hb, mul_comm b.num.toModel]

@[simp] theorem toModel_mul (a b : Frac n) :
    (mul pα a b).toModel (pα := pα) = a.toModel * b.toModel := by
  rw [← toModel_norm (pα := pα) a, ← toModel_norm (pα := pα) b]
  have ha := norm_den_ne_zero (pα := pα) a
  have hb := norm_den_ne_zero (pα := pα) b
  unfold mul
  generalize a.norm pα = a at ha
  generalize b.norm pα = b at hb
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, denOne, Poly.isOne_iff] at h
    rw [toModel_mk, toModel, toModel, h.1, h.2, Poly.toModel_reduceAlpha, Poly.toModel_mul,
      Poly.toModel_C_one, div_one, div_one, div_one]
  generalize Poly.gcd n a.num b.den = g₁
  generalize Poly.gcd n b.num a.den = g₂
  generalize Poly.exactDiv n a.num g₁ = an
  generalize Poly.exactDiv n b.den g₁ = bd
  generalize Poly.exactDiv n b.num g₂ = bn
  generalize Poly.exactDiv n a.den g₂ = ad
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hg₁ : g₁.toModel (pα := pα) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, mul_zero])
    have hg₂ : g₂.toModel (pα := pα) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, mul_zero])
    have hbd : bd.toModel (pα := pα) ≠ 0 := fun h0 =>
      hb (by rw [← h2, Poly.toModel_mul, h0, zero_mul])
    have had : ad.toModel (pα := pα) ≠ 0 := fun h0 =>
      ha (by rw [← h4, Poly.toModel_mul, h0, zero_mul])
    rw [toModel_unitNorm, toModel_mk, toModel, toModel, Poly.toModel_reduceAlpha]
    conv_rhs => rw [← h1, ← h2, ← h3, ← h4]
    simp only [Poly.toModel_mul]
    field_simp
  · rw [toModel_reduce, toModel, toModel, Poly.toModel_reduceAlpha, Poly.toModel_mul,
      Poly.toModel_mul, div_mul_div_comm]

@[simp] theorem toModel_sub (a b : Frac n) :
    (sub pα a b).toModel (pα := pα) = a.toModel - b.toModel := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem toModel_div (a b : Frac n) :
    (div pα a b).toModel (pα := pα) = a.toModel / b.toModel := by
  simp [div, div_eq_mul_inv]

@[simp] theorem toModel_ofRat (q : ℚ) : (ofRat pα q : Frac n).toModel (pα := pα) = q := by
  simp [ofRat, Rat.cast_def]

@[simp] theorem toModel_ofNNRat (q : ℚ≥0) :
    (ofNNRat pα q : Frac n).toModel (pα := pα) = q := by
  simp [ofNNRat, NNRat.cast_def]

end Frac

/-- Fractions with the same value, compared by their reduced cross products. -/
def Frac.setoid (n : ℕ) : Setoid (Frac n) where
  r a b := a.sameValue pα b = true
  iseqv := by
    refine ⟨fun a => (Frac.sameValue_iff a a).mpr rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · exact (Frac.sameValue_iff _ _).mpr ((Frac.sameValue_iff _ _).mp h).symm
    · exact (Frac.sameValue_iff _ _).mpr
        (((Frac.sameValue_iff _ _).mp h₁).trans ((Frac.sameValue_iff _ _).mp h₂))

/-- The field of a tower with `n` generators, over `ℤ`, with the algebraic constant `α`, a root
of `pα`. -/
def K {pα : Hex.DensePoly ℤ} [Alpha pα] (n : ℕ) : Type :=
  Quotient (Frac.setoid (pα := pα) n)

namespace K

/-- The element a fraction stands for. -/
def mk (a : Frac n) : K n := Quotient.mk (Frac.setoid (pα := pα) n) a

/-- Two fractions stand for the same element exactly when their values agree. -/
theorem mk_eq_mk {a b : Frac n} : mk (pα := pα) a = mk b ↔ a.toModel (pα := pα) = b.toModel :=
  Quotient.eq.trans (Frac.sameValue_iff a b)

/-- The value in the model. -/
noncomputable def toModel : K n → KModel pα n :=
  Quotient.lift Frac.toModel fun a b h => (Frac.sameValue_iff a b).mp h

@[simp] theorem toModel_mk (a : Frac n) : toModel (mk (pα := pα) a) = a.toModel := rfl

theorem ind {motive : K n → Prop} (h : ∀ a, motive (mk a)) (x : K n) : motive x :=
  Quotient.inductionOn x h

theorem toModel_injective : Function.Injective (toModel (pα := pα) (n := n)) := by
  intro x y h
  induction x using ind
  induction y using ind
  exact mk_eq_mk.mpr h

/-- Equality is decided by the reduced cross products. -/
instance instDecidableEq : DecidableEq (K n) := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff (a.sameValue pα b = true) ⟨fun h => Quotient.sound h, Quotient.exact⟩

theorem respects₁ {m : ℕ} {f : Frac n → Frac m} {g : KModel pα n → KModel pα m}
    (hf : ∀ a, (f a).toModel (pα := pα) = g a.toModel) :
    ∀ a a' : Frac n, a.sameValue pα a' = true → (f a).sameValue pα (f a') = true :=
  fun a a' ha => (Frac.sameValue_iff _ _).mpr (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha])

theorem respects₂ {f : Frac n → Frac n → Frac n}
    {g : KModel pα n → KModel pα n → KModel pα n}
    (hf : ∀ a b, (f a b).toModel (pα := pα) = g a.toModel b.toModel) :
    ∀ a a' : Frac n, a.sameValue pα a' = true → ∀ b b' : Frac n, b.sameValue pα b' = true →
      (f a b).sameValue pα (f a' b') = true := fun a a' ha b b' hb =>
  (Frac.sameValue_iff _ _).mpr
    (by rw [hf, hf, (Frac.sameValue_iff a a').mp ha, (Frac.sameValue_iff b b').mp hb])

/-- The negation. -/
def neg : K n → K n := Quotient.map Frac.neg (respects₁ Frac.toModel_neg)

/-- The inverse; `0` is its own inverse. -/
def inv : K n → K n := Quotient.map (Frac.inv pα) (respects₁ Frac.toModel_inv)

/-- The power with a natural exponent. -/
def npow (x : K n) (k : ℕ) : K n :=
  Quotient.map (Frac.npow pα · k)
    (respects₁ (g := fun y : KModel pα n => y ^ k) (fun a => Frac.toModel_npow a k)) x

/-- The power with an integer exponent. -/
def zpow (x : K n) (k : ℤ) : K n :=
  Quotient.map (Frac.zpow pα · k)
    (respects₁ (g := fun y : KModel pα n => y ^ k) (fun a => Frac.toModel_zpow a k)) x

/-- The integer `k`. -/
def ofInt (k : ℤ) : K n := mk (Frac.ofInt k)

/-- A polynomial in the variables as an element of the field. -/
def ofPoly (p : Poly n) : K n := mk (Frac.ofPoly pα p)

/-- The variable `xᵢ`: a generator, or `α` when it is last and there is an algebraic constant. -/
def gen (i : Fin n) : K n := ofPoly (Poly.X i)

/-- The last variable of `K (m + 1)`: the algebraic constant `α`, a root of `pα`, when there is
one. -/
def alpha {m : ℕ} : K (pα := pα) (m + 1) := gen (Fin.last m)

@[simp] theorem toModel_negFn (x : K n) : (neg x).toModel = -x.toModel := by
  induction x using ind
  exact Frac.toModel_neg _

@[simp] theorem toModel_invFn (x : K n) : (inv x).toModel = x.toModel⁻¹ := by
  induction x using ind
  exact Frac.toModel_inv _

@[simp] theorem toModel_npowFn (x : K n) (k : ℕ) : (npow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_npow _ _

@[simp] theorem toModel_zpowFn (x : K n) (k : ℤ) : (zpow x k).toModel = x.toModel ^ k := by
  induction x using ind
  exact Frac.toModel_zpow _ _

@[simp] theorem toModel_ofIntFn (k : ℤ) : (ofInt k : K n).toModel = k := Frac.toModel_ofInt k

@[simp] theorem toModel_ofPoly (p : Poly n) : (ofPoly p : K n).toModel = p.toModel :=
  Frac.toModel_ofPoly p

@[simp] theorem toModel_gen (i : Fin n) :
    (gen i : K n).toModel =
      algebraMap (RepRing pα n) (KModel pα n) (RepRing.mk pα n (MvPolynomial.X i)) := by
  rw [gen, toModel_ofPoly, Poly.toModel, Poly.val, Poly.X, HexMvPolyTheory.toMvPolynomial_X]

theorem toModel_surjective : Function.Surjective (toModel (pα := pα) (n := n)) := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := RepRing pα n) z
  obtain ⟨p, rfl⟩ := Poly.val_surjective (pα := pα) a
  obtain ⟨q, rfl⟩ := Poly.val_surjective (pα := pα) b
  exact ⟨mk ⟨p, q⟩, rfl⟩

/-- The field `K n` inside `K (n + 1)`: no dependence on the newest generator. Its body is
visible only in this file; others use `lift_mk`, `toModel_lift` and the characterization
`lift_spec`. -/
@[elab_without_expected_type, no_expose]
def lift : K n → K (n + 1) := Quotient.map Frac.lift (respects₁ Frac.toModel_lift)

/-- `lift` acts on a representative. -/
theorem lift_mk (a : Frac n) : lift (mk (pα := pα) a) = mk a.lift := by
  unfold lift
  rfl

@[simp] theorem toModel_lift (x : K n) : (lift x).toModel = KModel.lift x.toModel := by
  induction x using ind
  exact Frac.toModel_lift _

/-- The sum. -/
def add : K n → K n → K n := Quotient.map₂ (Frac.add pα) (respects₂ Frac.toModel_add)

/-- The product. -/
def mul : K n → K n → K n := Quotient.map₂ (Frac.mul pα) (respects₂ Frac.toModel_mul)

/-- The difference. -/
def sub : K n → K n → K n := Quotient.map₂ (Frac.sub pα) (respects₂ Frac.toModel_sub)

/-- The quotient; division by `0` gives `0`. -/
def div : K n → K n → K n := Quotient.map₂ (Frac.div pα) (respects₂ Frac.toModel_div)

/-- The rational number `q`. -/
def ofRat (q : ℚ) : K n := mk (Frac.ofRat pα q)

/-- The nonnegative rational number `q`. -/
def ofNNRat (q : ℚ≥0) : K n := mk (Frac.ofNNRat pα q)

@[simp] theorem toModel_addFn (x y : K n) : (add x y).toModel = x.toModel + y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_add _ _

@[simp] theorem toModel_mulFn (x y : K n) : (mul x y).toModel = x.toModel * y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_mul _ _

@[simp] theorem toModel_subFn (x y : K n) : (sub x y).toModel = x.toModel - y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_sub _ _

@[simp] theorem toModel_divFn (x y : K n) : (div x y).toModel = x.toModel / y.toModel := by
  induction x using ind
  induction y using ind
  exact Frac.toModel_div _ _

@[simp] theorem toModel_ofRatFn (q : ℚ) : (ofRat q : K n).toModel = q := Frac.toModel_ofRat q

@[simp] theorem toModel_ofNNRatFn (q : ℚ≥0) : (ofNNRat q : K n).toModel = q :=
  Frac.toModel_ofNNRat q

/-- `x / d` for a polynomial `d` in the variables, cancelled only by the common divisor
of the numerator and `s`. -/
def divPoly (x : K n) (d s : Poly n) : K n :=
  Quotient.map (Frac.divPoly pα · d s)
    (respects₁ (g := fun y : KModel pα n => y / d.toModel)
      (fun a => Frac.toModel_divPoly a d s)) x

@[simp] theorem toModel_divPoly (x : K n) (d s : Poly n) :
    (divPoly x d s).toModel = x.toModel / d.toModel := by
  induction x using ind
  exact Frac.toModel_divPoly _ _ _

/-- The field laws, transported from the model. The instance below takes its operations from
`Frac` and only its proofs from here. -/
@[instance_reducible] noncomputable def fieldLaws : Field (K n) :=
  letI : Zero (K n) := ⟨mk Frac.zero⟩
  letI : One (K n) := ⟨mk Frac.one⟩
  letI : Add (K n) := ⟨add⟩
  letI : Mul (K n) := ⟨mul⟩
  letI : Neg (K n) := ⟨neg⟩
  letI : Sub (K n) := ⟨sub⟩
  letI : Inv (K n) := ⟨inv⟩
  letI : Div (K n) := ⟨div⟩
  letI : NatCast (K n) := ⟨fun k => ofInt k⟩
  letI : IntCast (K n) := ⟨ofInt⟩
  letI : NNRatCast (K n) := ⟨ofNNRat⟩
  letI : RatCast (K n) := ⟨ofRat⟩
  letI : SMul ℕ (K n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℤ (K n) := ⟨fun k x => mul (ofInt k) x⟩
  letI : SMul ℚ≥0 (K n) := ⟨fun q x => mul (ofNNRat q) x⟩
  letI : SMul ℚ (K n) := ⟨fun q x => mul (ofRat q) x⟩
  letI : Pow (K n) ℕ := ⟨npow⟩
  letI : Pow (K n) ℤ := ⟨zpow⟩
  Function.Injective.field toModel toModel_injective
    Frac.toModel_zero Frac.toModel_one toModel_addFn toModel_mulFn toModel_negFn toModel_subFn
    toModel_invFn toModel_divFn
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, nsmul_eq_mul, Int.cast_natCast])
    (fun k x => by
      change (mul (ofInt k) x).toModel = _
      rw [toModel_mulFn, toModel_ofIntFn, zsmul_eq_mul])
    (fun q x => by
      change (mul (ofNNRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofNNRatFn, NNRat.smul_def])
    (fun q x => by
      change (mul (ofRat q) x).toModel = _
      rw [toModel_mulFn, toModel_ofRatFn, Rat.smul_def])
    toModel_npowFn toModel_zpowFn
    (fun k => by
      change (ofInt k).toModel = _
      rw [toModel_ofIntFn, Int.cast_natCast])
    toModel_ofIntFn toModel_ofNNRatFn toModel_ofRatFn

/-- The field of a tower: the arithmetic of `Frac`, with the laws of `fieldLaws`. The laws are
proofs, so the instance computes with `Frac` alone. -/
instance instField : Field (K n) where
  zero := mk Frac.zero
  one := mk Frac.one
  add := add
  mul := mul
  neg := neg
  sub := sub
  inv := inv
  div := div
  nsmul := fun k x => mul (ofInt k) x
  zsmul := fun k x => mul (ofInt k) x
  nnqsmul := fun q x => mul (ofNNRat q) x
  qsmul := fun q x => mul (ofRat q) x
  npow := fun k x => npow x k
  zpow := fun k x => zpow x k
  natCast := fun k => ofInt k
  intCast := ofInt
  nnratCast := ofNNRat
  ratCast := ofRat
  add_assoc := by let _ := fieldLaws (pα := pα) (n := n); exact add_assoc
  zero_add := by let _ := fieldLaws (pα := pα) (n := n); exact zero_add
  add_zero := by let _ := fieldLaws (pα := pα) (n := n); exact add_zero
  nsmul_zero := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoid.nsmul_zero
  nsmul_succ := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoid.nsmul_succ
  add_comm := by let _ := fieldLaws (pα := pα) (n := n); exact add_comm
  mul_assoc := by let _ := fieldLaws (pα := pα) (n := n); exact mul_assoc
  one_mul := by let _ := fieldLaws (pα := pα) (n := n); exact one_mul
  mul_one := by let _ := fieldLaws (pα := pα) (n := n); exact mul_one
  npow_zero := by let _ := fieldLaws (pα := pα) (n := n); exact Monoid.npow_zero
  npow_succ := by let _ := fieldLaws (pα := pα) (n := n); exact Monoid.npow_succ
  zero_mul := by let _ := fieldLaws (pα := pα) (n := n); exact zero_mul
  mul_zero := by let _ := fieldLaws (pα := pα) (n := n); exact mul_zero
  left_distrib := by let _ := fieldLaws (pα := pα) (n := n); exact left_distrib
  right_distrib := by let _ := fieldLaws (pα := pα) (n := n); exact right_distrib
  natCast_zero := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by let _ := fieldLaws (pα := pα) (n := n); exact AddMonoidWithOne.natCast_succ
  sub_eq_add_neg := by
    let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.sub_eq_add_neg
  zsmul_zero' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_succ'
  zsmul_neg' := by let _ := fieldLaws (pα := pα) (n := n); exact SubNegMonoid.zsmul_neg'
  neg_add_cancel := by let _ := fieldLaws (pα := pα) (n := n); exact neg_add_cancel
  intCast_ofNat := by let _ := fieldLaws (pα := pα) (n := n); exact AddGroupWithOne.intCast_ofNat
  intCast_negSucc := by
    let _ := fieldLaws (pα := pα) (n := n); exact AddGroupWithOne.intCast_negSucc
  mul_comm := by let _ := fieldLaws (pα := pα) (n := n); exact mul_comm
  div_eq_mul_inv := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.div_eq_mul_inv
  zpow_zero' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_succ'
  zpow_neg' := by let _ := fieldLaws (pα := pα) (n := n); exact DivInvMonoid.zpow_neg'
  exists_pair_ne := by let _ := fieldLaws (pα := pα) (n := n); exact exists_pair_ne _
  mul_inv_cancel := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.mul_inv_cancel
  inv_zero := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.inv_zero
  nnratCast_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.nnratCast_def
  nnqsmul_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.nnqsmul_def
  ratCast_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.ratCast_def
  qsmul_def := by let _ := fieldLaws (pα := pα) (n := n); exact DivisionRing.qsmul_def

@[simp] theorem toModel_zero : (0 : K n).toModel (pα := pα) = 0 := Frac.toModel_zero

@[simp] theorem toModel_one : (1 : K n).toModel (pα := pα) = 1 := Frac.toModel_one

@[simp] theorem toModel_add (x y : K n) : (x + y).toModel = x.toModel + y.toModel :=
  toModel_addFn x y

@[simp] theorem toModel_mul (x y : K n) : (x * y).toModel = x.toModel * y.toModel :=
  toModel_mulFn x y

@[simp] theorem toModel_neg (x : K n) : (-x).toModel = -x.toModel := toModel_negFn x

@[simp] theorem toModel_sub (x y : K n) : (x - y).toModel = x.toModel - y.toModel :=
  toModel_subFn x y

@[simp] theorem toModel_inv (x : K n) : x⁻¹.toModel = x.toModel⁻¹ := toModel_invFn x

@[simp] theorem toModel_div (x y : K n) : (x / y).toModel = x.toModel / y.toModel :=
  toModel_divFn x y

@[simp] theorem toModel_pow (x : K n) (k : ℕ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_npowFn x k

@[simp] theorem toModel_zpow (x : K n) (k : ℤ) : (x ^ k).toModel = x.toModel ^ k :=
  toModel_zpowFn x k

@[simp] theorem toModel_natCast (k : ℕ) : (k : K n).toModel (pα := pα) = k := by
  change (ofInt k).toModel = _
  rw [toModel_ofIntFn, Int.cast_natCast]

@[simp] theorem toModel_intCast (k : ℤ) : (k : K n).toModel (pα := pα) = k := toModel_ofIntFn k

@[simp] theorem toModel_ratCast (q : ℚ) : (q : K n).toModel (pα := pα) = q := toModel_ofRatFn q

theorem ofPoly_add (p q : Poly n) : ofPoly (pα := pα) (p + q) = ofPoly p + ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_mul (p q : Poly n) : ofPoly (pα := pα) (p * q) = ofPoly p * ofPoly q :=
  toModel_injective (by simp)

theorem ofPoly_zero : ofPoly (pα := pα) (0 : Poly n) = 0 :=
  toModel_injective (by simp)

theorem ofPoly_C_one : ofPoly (pα := pα) (Poly.C 1 : Poly n) = 1 :=
  toModel_injective (by simp)

/-- `ofPoly p` is `0` exactly when the value of `p` is. -/
theorem ofPoly_eq_zero {p : Poly n} : ofPoly (pα := pα) p = 0 ↔ p.val pα = 0 := by
  rw [← Poly.toModel_eq_zero_iff, ← toModel_ofPoly, ← toModel_zero (n := n)]
  exact toModel_injective.eq_iff.symm

/-- `isZeroAlpha` decides whether `ofPoly` is `0`. -/
theorem isZeroAlpha_iff_ofPoly (p : Poly n) :
    isZeroAlpha pα p = true ↔ ofPoly (pα := pα) p = 0 :=
  (isZeroAlpha_iff p).trans ofPoly_eq_zero.symm

theorem ofPoly_eq_ofPoly {p q : Poly n} :
    ofPoly (pα := pα) p = ofPoly q ↔ p.val pα = q.val pα := by
  rw [← Poly.toModel_eq_iff, ← toModel_ofPoly, ← toModel_ofPoly]
  exact toModel_injective.eq_iff.symm

/-- `ofPoly` as a ring homomorphism. -/
def ofPolyHom : Poly n →+* K n where
  toFun := ofPoly
  map_one' := toModel_injective (by simp)
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

@[simp] theorem ofPolyHom_apply (p : Poly n) : ofPolyHom (pα := pα) p = ofPoly p := rfl

/-- The variable `xᵢ` is the polynomial `xᵢ`. -/
theorem gen_eq_ofPoly (i : Fin n) : gen (pα := pα) i = ofPoly (Poly.X i) := rfl

theorem divPoly_eq (x : K n) (d s : Poly n) : divPoly x d s = x / ofPoly d :=
  toModel_injective (by simp)

/-- Every element is the fraction its representative stands for. -/
theorem mk_eq_div (a : Frac n) : mk (pα := pα) a = ofPoly a.num / ofPoly a.den :=
  toModel_injective (by simp [Frac.toModel])

/-- The value in the model as a ring homomorphism. -/
noncomputable def toModelHom : K n →+* KModel pα n where
  toFun := toModel
  map_zero' := Frac.toModel_zero
  map_one' := Frac.toModel_one
  map_add' := toModel_addFn
  map_mul' := toModel_mulFn

@[simp] theorem toModelHom_apply (x : K n) : toModelHom x = x.toModel := rfl

/-- `K n` is the field of fractions of `RepRing p n`. -/
noncomputable def equiv : K n ≃+* KModel pα n :=
  RingEquiv.ofBijective toModelHom ⟨toModel_injective, toModel_surjective⟩

@[simp] theorem equiv_apply (x : K n) : equiv x = x.toModel := rfl

/-- Polynomials in `n` variables into `K n`. -/
noncomputable def polyEmbed : MvPolynomial (Fin n) ℤ →+* K n :=
  (equiv (n := n)).symm.toRingHom.comp
    ((algebraMap (RepRing pα n) (KModel pα n)).comp (RepRing.mk pα n))

theorem polyEmbed_eq_zero {P : MvPolynomial (Fin n) ℤ} :
    polyEmbed (pα := pα) P = 0 ↔ repEval pα n P = 0 := by
  change (equiv (n := n)).symm (algebraMap _ (KModel pα n) (RepRing.mk pα n P)) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv (n := n)).symm.injective,
    map_eq_zero_iff _ (IsFractionRing.injective _ _), RepRing.mk_eq_zero]

theorem polyEmbed_comp : (polyEmbed (pα := pα) (n := n)).comp (HexMvPolyTheory.equiv).toRingHom =
    ofPolyHom := by
  ext p
  apply (equiv (n := n)).injective
  simp [polyEmbed, Poly.toModel, Poly.val]

@[simp] theorem polyEmbed_X (i : Fin n) : polyEmbed (pα := pα) (MvPolynomial.X i) = gen i := by
  change equiv.symm (algebraMap _ (KModel pα n) (RepRing.mk pα n (MvPolynomial.X i))) = gen i
  rw [RingEquiv.symm_apply_eq, equiv_apply, toModel_gen]

/-- `lift` as a ring homomorphism. -/
def liftHom : K n →+* K (n + 1) where
  toFun := lift
  map_one' := toModel_injective (by simp)
  map_mul' _ _ := toModel_injective (by simp)
  map_zero' := toModel_injective (by simp)
  map_add' _ _ := toModel_injective (by simp)

@[simp] theorem liftHom_apply (x : K n) : liftHom x = lift x := rfl

/-- `x` at the height `b`, when `b` is its own height `a`, and `0` otherwise. Programs read the
constants `K nc` with it in a field whose height they compare with `nc`. -/
def recast {a b : ℕ} (x : K a) : K (pα := pα) b := if h : a = b then h ▸ x else 0

@[simp] theorem recast_self (x : K n) : recast (b := n) x = x := by simp [recast]

@[simp] theorem recast_eq_id : (recast : K n → K n) = id := funext recast_self

/-- A positive integer is not `0` in the tower. -/
theorem natCast_ne_zero {m j : ℕ} (hj : j ≠ 0) : (j : K (pα := pα) m) ≠ 0 := by
  intro h
  have h1 := congrArg K.toModel h
  rw [toModel_natCast, toModel_zero, ← Int.cast_natCast, ← Poly.toModel_C,
    Poly.toModel_eq_zero_iff, Poly.val_eq_zero, Poly.C, HexMvPolyTheory.toMvPolynomial_C,
    repEval_C, MvPolynomial.C_eq_zero, ← map_zero ZAlpha.ofInt] at h1
  exact hj (by exact_mod_cast ZAlpha.ofInt_injective h1)

/-- The tower has characteristic `0`. -/
instance instCharZero {m : ℕ} : CharZero (K (pα := pα) m) :=
  charZero_of_inj_zero fun j hj => by
    by_contra h
    exact natCast_ne_zero h hj

end K

end FieldLawsPart

/-! `lift` puts the field `K n` inside `K (n + 1)`, below the newest generator. Its body is
`@[no_expose]`: other files see `lift` through `lift_mk`, `toModel_lift` and the laws below.

It adds and multiplies, keeps `1`, and moves each variable `gen i` up to `gen i.succ`, which
leaves variable `0` to the newest generator and keeps `α` last (`LiftSpec`, `lift_spec`). It is
the only map that does (`lift_unique`): `K n` is the field of fractions of a quotient of the
polynomials over `ℤ` in its variables, so a ring homomorphism out of it is determined at the
variables (`ringHom_ext`). -/

section LiftPart

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

namespace K

variable {n : ℕ}

/-- The variable `gen i` is the variable `i` of the model. -/
theorem equiv_gen (i : Fin n) :
    equiv (gen i : K n) =
      algebraMap (RepRing pα n) (KModel pα n) (RepRing.mk pα n (MvPolynomial.X i)) := by
  rw [equiv_apply, toModel_gen]

/-- Ring homomorphisms out of `K n` are determined by their values at the variables. -/
theorem ringHom_ext {L : Type*} [Semiring L] {f g : K n →+* L}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  have hm : f.comp equiv.symm.toRingHom = g.comp equiv.symm.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (RepRing pα n))
      (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by
        change f (equiv.symm (algebraMap (RepRing pα n) (KModel pα n)
            (RepRing.mk pα n (MvPolynomial.X i)))) =
          g (equiv.symm (algebraMap (RepRing pα n) (KModel pα n)
            (RepRing.mk pα n (MvPolynomial.X i))))
        rw [← equiv_gen, RingEquiv.symm_apply_apply, h]))
  ext x
  obtain ⟨y, rfl⟩ := equiv.symm.surjective x
  exact RingHom.congr_fun hm y

/-- `lift` moves the variable `i` up to `i + 1`, below the newest generator `0`. -/
theorem lift_gen (i : Fin n) : lift (gen i : K n) = gen i.succ := by
  apply toModel_injective
  rw [toModel_lift, toModel_gen, toModel_gen, KModel.lift_algebraMap, RepRing.lift_mk,
    Poly.mvLift_X]

/-- **The field `K n` inside `K (n + 1)`**, below the newest generator: a map that adds and
multiplies, keeps `1`, and moves each variable `gen i` up to `gen i.succ`. -/
structure LiftSpec (φ : K n → K (pα := pα) (n + 1)) : Prop where
  /-- It keeps `1`. -/
  map_one : φ 1 = 1
  /-- It adds. -/
  map_add (x y : K n) : φ (x + y) = φ x + φ y
  /-- It multiplies. -/
  map_mul (x y : K n) : φ (x * y) = φ x * φ y
  /-- It moves each variable up by one. -/
  map_gen (i : Fin n) : φ (gen i) = gen i.succ

/-- **What `lift` is.** `lift` meets the specification of the field `K n` inside `K (n + 1)`. -/
theorem lift_spec : LiftSpec (lift (pα := pα) (n := n)) where
  map_one := map_one liftHom
  map_add := map_add liftHom
  map_mul := map_mul liftHom
  map_gen := lift_gen

/-- **`lift` is unique.** A map that meets the specification is `lift`: both are ring
homomorphisms out of `K n`, and they agree at the variables. -/
theorem lift_unique {φ : K n → K (pα := pα) (n + 1)} (h : LiftSpec φ) : φ = lift := by
  have hφ : RingHom.mk' ⟨⟨φ, h.map_one⟩, h.map_mul⟩ h.map_add = liftHom :=
    ringHom_ext fun i => (h.map_gen i).trans (lift_gen i).symm
  funext x
  exact RingHom.congr_fun hφ x

/-- `lift` is characterized by the specification. -/
theorem liftSpec_iff {φ : K n → K (pα := pα) (n + 1)} : LiftSpec φ ↔ φ = lift :=
  ⟨lift_unique, fun h => h ▸ lift_spec⟩

end K

end LiftPart

end SympyProofs.Calculus.RischExpLog
