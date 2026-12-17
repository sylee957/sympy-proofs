module

public import SympyProofs.Calculus.RischExpLog.Field.Program
public import SympyProofs.Calculus.RischExpLog.Poly.Last
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Degree.Domain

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

@[expose] public section

open HexPolyTheory (coeff_toPolynomial natDegree_toPolynomial toPolynomial toPolynomial_C
  toPolynomial_add toPolynomial_mul toPolynomial_scale)

namespace SympyProofs.Calculus.RischExpLog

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

theorem alphaEval_C (c : ℤ) :
    alphaEval pα n (MvPolynomial.C c) = MvPolynomial.C (ZAlpha.ofInt c) := by
  simp [alphaEval]

/-- Every polynomial over `ℤ[α]` is a value: a constant `g(α)` is the value of `g(x_last)`. -/
theorem alphaEval_surjective : Function.Surjective (alphaEval pα n) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective c
    refine ⟨Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.last n)) g, ?_⟩
    rw [Polynomial.hom_eval₂, alphaEval_X_last,
      RingHom.ext_int ((alphaEval pα n).comp MvPolynomial.C)
        ((MvPolynomial.C).comp ZAlpha.ofInt), ← Polynomial.hom_eval₂, ZAlpha.eval₂_root]
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * MvPolynomial.X i.castSucc, by rw [map_mul, alphaEval_X_castSucc]⟩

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

theorem Poly.alphaVal_surjective : Function.Surjective (Poly.alphaVal (n := n) pα) := by
  intro P
  obtain ⟨Q, rfl⟩ := alphaEval_surjective (pα := pα) P
  obtain ⟨p, rfl⟩ := HexMvPolyTheory.toMvPolynomial_surjective (cmp := lexArray) Q
  exact ⟨p, rfl⟩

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

theorem lastVal_zero : lastVal pα (0 : DensePoly (Poly n)) = 0 := by
  rw [lastVal, HexMvPolyTheory.recursiveMap_zero, Polynomial.eval₂_zero]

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

theorem alphaVal_C_one_ne_zero [AlphaRoot pα] : (C 1 : Poly (n + 1)).alphaVal pα ≠ 0 := by
  rw [alphaVal_C, map_one, MvPolynomial.C_1]
  exact one_ne_zero

theorem alphaVal_X_castSucc (i : Fin n) :
    (X i.castSucc : Poly (n + 1)).alphaVal pα = MvPolynomial.X i := by
  simp [alphaVal, X, alphaEval_X_castSucc]

theorem alphaVal_X_last :
    (X (Fin.last n) : Poly (n + 1)).alphaVal pα = MvPolynomial.C ZAlpha.root := by
  simp [alphaVal, X, alphaEval_X_last]

/-- A polynomial without `α` has its coefficients in `ℤ`. -/
theorem alphaVal_liftLast (p : Poly n) :
    (liftLast p).alphaVal pα =
      MvPolynomial.map ZAlpha.ofInt (HexMvPolyTheory.toMvPolynomial p) := by
  rw [alphaVal_eq_lastVal, liftLast, toLast_ofLast, lastVal, Bridge.recursiveMap_eq,
    toPolynomial_C, Polynomial.map_C, Polynomial.eval₂_C]
  simp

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

theorem reduceLast_eq_zero_iff [AlphaRoot pα] (q : Poly (n + 1)) :
    reduceLast pα q = 0 ↔ q.alphaVal pα = 0 := by
  rw [← reduceLast_zero (pα := pα) (n := n), reduceLast_eq_iff, Poly.alphaVal_zero]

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

theorem val_C_one_ne_zero [Alpha pα] : (C 1 : Poly n).val pα ≠ 0 := by
  rw [val_C, Int.cast_one]
  exact one_ne_zero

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

end SympyProofs.Calculus.RischExpLog
