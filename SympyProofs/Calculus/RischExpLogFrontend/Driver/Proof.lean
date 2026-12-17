module

public import SympyProofs.Calculus.RischExpLogFrontend.Driver.Program
public import SympyProofs.Calculus.RischExpLogFrontend.Tower.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Rules.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Proof
public import SympyProofs.Calculus.RischExpLogFrontend.Grades.Proof
public import SympyProofs.Calculus.RischExpLog.Main
public import SympyProofs.Calculus.RischExpLogFrontend.Constants.Alpha

/-! The driver is the verified integrator over `ℚ(γ₁, …, γₘ)`, which is `ℚ` for `m = 0`, and over
`ℚ(γ₁, …, γ_{m−1})(α)` with an algebraic constant `α`, complete in the towers that the frontend
builds, as `Tower.integrate_sound_gaussian` and `Tower.integrate_complete_gaussian` state over
`ℚ(i)`. A constant written in the atoms by `constExpr` has, where
it is regular, the value of the constant at the values of the atoms. And when a case stops at a
dependent generator, the integrand rewritten by its rules has, on an open interval where the
integrand is regular and the right sides of the rules of exponentials are somewhere, the values
of the integrand at values of the new free constants.

**Soundness**, `runCase_sound`: when a case ends with an answer that passes its check, on an open
interval where the integrand is regular there are values of the free constants of the rewrites
at which the rewrites up to any one hold, as long as their constants `e^κ` are regular at a
point; when all of them are, the answer has the derivative of the integrand on every open
interval inside where it is regular.

**The grade**, `runCase_nonelementary`: after `nonelementary`, `α`, the first algebraic atom when
there is one, is at a root of its minimal polynomial, and Schanuel's conjecture gives the
algebraic independence of the values of the other atoms over the algebraic numbers. -/

@[expose] public section

open HexPolyTheory (natDegree_toPolynomial toPolynomial toPolynomial_one)

namespace SympyProofs.Calculus.RischExpLogFrontend

open SympyProofs.Calculus.RischExpLog Filter Topology

/-- **The driver over `ℚ(γ₁, …, γₘ)`**, over `ℚ` for `m = 0`, and with an algebraic constant `α`,
the last of them, over `ℚ(γ₁, …, γ_{m−1})(α)`, is complete in the towers that the frontend
builds. -/
theorem transcendental_complete {pα : Hex.DensePoly ℤ} [Alpha pα] (m : ℕ) [AlphaFits pα m]
    (cExpr : K m → Option Expr)
    (raw : List ((Bool × Expr) × Expr)) (e : Expr)
    {b : Built m} {f : K (m + (b.n + 1))}
    (h : buildIn (gammaAtom m) cExpr raw e = .ok ⟨b, f⟩)
    (hi : b.tower.integrate f = .nonelementary) :
    ¬ HasElementaryIntegral (b.tower.derivation (AlgebraicClosure (K m)))
      (K.val (AlgebraicClosure (K m)) f) :=
  buildIn_complete _ _ raw e h hi

section Constants

variable {pα : Hex.DensePoly ℤ} [Alpha pα] (γ : ℕ → Expr) (ρ : Values) (s : ℝ)

theorem polyExpr_foldl_val {k : ℕ} (off : ℕ) (coef : K k → Expr) (P : Hex.DensePoly (K k)) :
    ∀ (l : List ℕ) (acc : Expr), (l.foldl (fun acc i =>
      let a := P.coeff i
      if a == 0 then acc else
      let t := if i == 0 then coef a
        else .mul (coef a) (if i == 1 then γ off else .pow (γ off) (i : ℤ))
      if acc == .num 0 then t else .add acc t) acc).val ρ s =
      acc.val ρ s + (l.map fun i =>
        if P.coeff i = 0 then 0 else (coef (P.coeff i)).val ρ s * (γ off).val ρ s ^ i).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, polyExpr_foldl_val off coef P l, List.map_cons, List.sum_cons]
    dsimp only
    by_cases ha : P.coeff i = 0
    · simp [ha]
    · have ht : (if i == 0 then coef (P.coeff i) else .mul (coef (P.coeff i))
          (if i == 1 then γ off else .pow (γ off) (i : ℤ))).val ρ s =
          (coef (P.coeff i)).val ρ s * (γ off).val ρ s ^ i := by
        by_cases h0 : i = 0
        · simp [h0]
        · by_cases h1 : i = 1
          · simp [h1, Expr.val]
          · simp [h0, h1, Expr.val]
      simp only [show (P.coeff i == 0) = false by simpa using ha, Bool.false_eq_true,
        ↓reduceIte, ha]
      split
      · rename_i hacc
        rw [beq_iff_eq.mp hacc, ht]
        simp [Expr.val]
      · rw [Expr.val, ht]
        ring

theorem polyExpr_foldl_regular {k : ℕ} (off : ℕ) (coef : K k → Expr) (P : Hex.DensePoly (K k)) :
    ∀ (l : List ℕ) (acc : Expr), (l.foldl (fun acc i =>
      let a := P.coeff i
      if a == 0 then acc else
      let t := if i == 0 then coef a
        else .mul (coef a) (if i == 1 then γ off else .pow (γ off) (i : ℤ))
      if acc == .num 0 then t else .add acc t) acc).Regular ρ s →
      acc.Regular ρ s ∧ ∀ i ∈ l, P.coeff i ≠ 0 → (coef (P.coeff i)).Regular ρ s
  | [], acc, h => ⟨h, by simp⟩
  | i :: l, acc, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := polyExpr_foldl_regular off coef P l _ h
    dsimp only at h1
    have ht : ∀ {E : Expr}, (if i == 0 then coef (P.coeff i) else .mul (coef (P.coeff i)) E).Regular
        ρ s → (coef (P.coeff i)).Regular ρ s := fun {E} hE => by
      split at hE
      · exact hE
      · exact hE.1
    by_cases ha : P.coeff i = 0
    · simp only [ha, beq_self_eq_true, ↓reduceIte] at h1
      refine ⟨h1, fun j hj hj0 => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd ha hj0
      · exact h2 j hj hj0
    · simp only [show (P.coeff i == 0) = false by simpa using ha, Bool.false_eq_true,
        ↓reduceIte] at h1
      have hacc : acc.Regular ρ s ∧ (coef (P.coeff i)).Regular ρ s := by
        split at h1
        · rename_i hacc
          rw [beq_iff_eq.mp hacc]
          exact ⟨trivial, ht h1⟩
        · exact ⟨h1.1, ht h1.2⟩
      refine ⟨hacc.1, fun j hj hj0 => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hacc.2
      · exact h2 j hj hj0

/-- `polyExpr` has the value of the polynomial in the newest generator where it is regular. -/
theorem polyExpr_hasValue {k : ℕ} (off : ℕ) (coef : K k → Expr) (P : Hex.DensePoly (K k))
    {v : Fin (k + 1) → ℂ} (hv : AlphaAt pα v) (hv0 : v 0 = (γ off).val ρ s)
    (hcoef : ∀ a, (coef a).Regular ρ s → HasValue (Fin.tail v) a ((coef a).val ρ s))
    (hreg : (polyExpr γ off coef P).Regular ρ s) :
    HasValue v (K.evalGen P) ((polyExpr γ off coef P).val ρ s) := by
  obtain ⟨-, hr⟩ := polyExpr_foldl_regular γ ρ s off coef P _ _ hreg
  rw [polyExpr, polyExpr_foldl_val, K.evalGen_eq_sum, ← list_sum_range]
  simp only [Expr.val, Nat.cast_zero, zero_add]
  refine hasValue_list_sum hv _ fun i hi => ?_
  by_cases ha : P.coeff i = 0
  · simp only [ha, ↓reduceIte, ← K.liftHom_apply, map_zero, zero_mul]
    exact hasValue_zero hv
  · simp only [ha, ↓reduceIte]
    refine (HasValue.lift_of hv (hcoef _ (hr i hi ha))).mul ?_
    rw [← hv0]
    exact (hasValue_gen hv 0).pow i

theorem polyExpr_foldl_hasX {k : ℕ} (off : ℕ) (coef : K k → Expr) (P : Hex.DensePoly (K k))
    (hγ : (γ off).hasX = false) (hc : ∀ a, (coef a).hasX = false) :
    ∀ (l : List ℕ) (acc : Expr), acc.hasX = false → (l.foldl (fun acc i =>
      let a := P.coeff i
      if a == 0 then acc else
      let t := if i == 0 then coef a
        else .mul (coef a) (if i == 1 then γ off else .pow (γ off) (i : ℤ))
      if acc == .num 0 then t else .add acc t) acc).hasX = false
  | [], _, h => h
  | i :: l, acc, h => by
    rw [List.foldl_cons]
    refine polyExpr_foldl_hasX off coef P hγ hc l _ ?_
    dsimp only
    split
    · exact h
    · have ht : (if i == 0 then coef (P.coeff i) else .mul (coef (P.coeff i))
          (if i == 1 then γ off else .pow (γ off) (i : ℤ))).hasX = false := by
        split
        · exact hc _
        · split <;> simp [Expr.hasX, hc, hγ]
      split
      · exact ht
      · simp only [Expr.hasX, h, ht, Bool.or_self]

theorem fracExpr_hasX {k : ℕ} {poly : Hex.DensePoly (K k) → Expr}
    (hpoly : ∀ P, (poly P).hasX = false) (c : K (k + 1)) : (fracExpr poly c).hasX = false := by
  simp only [fracExpr]
  split
  · exact hpoly _
  · simp [Expr.hasX, hpoly]

theorem constExpr_hasX (hγ : ∀ i, (γ i).hasX = false) :
    ∀ (k off : ℕ) (c : K k), (constExpr γ k off c).hasX = false
  | 0, _, c => Expr.hasX_ofRat _
  | 1, off, c => by
    have hpoly : ∀ P : Hex.DensePoly (K 0),
        (polyExpr γ off (constExpr γ 0 (off + 1)) P).hasX = false := fun P =>
      polyExpr_foldl_hasX γ off _ P (hγ off) (constExpr_hasX hγ 0 (off + 1)) _ _ rfl
    simp only [constExpr]
    split
    · exact hpoly _
    · exact fracExpr_hasX hpoly c
  | k + 2, off, c => fracExpr_hasX (fun P =>
      polyExpr_foldl_hasX γ off _ P (hγ off) (constExpr_hasX hγ (k + 1) (off + 1)) _ _ rfl) c

/-- `fracExpr` keeps values, by the values of the numerator and denominator that `poly`
writes. -/
theorem fracExpr_hasValue {k : ℕ} [AlphaFits pα k] {poly : Hex.DensePoly (K k) → Expr}
    {v : Fin (k + 1) → ℂ}
    (hpoly : ∀ P, (poly P).Regular ρ s → HasValue v (K.evalGen P) ((poly P).val ρ s))
    (c : K (k + 1)) (hreg : (fracExpr poly c).Regular ρ s) :
    HasValue v c ((fracExpr poly c).val ρ s) := by
  have hjs := K.join_split c
  simp only [fracExpr] at hreg ⊢
  split
  · rename_i h1
    simp only [h1, ↓reduceIte] at hreg
    have hq : K.evalGen (K.split c).2 = 1 := by
      have hm := K.split_snd_monic c
      have hd : (toPolynomial (K.split c).2).natDegree = 0 := by
        rw [natDegree_toPolynomial]
        simp [Hex.DensePoly.natDegree, Hex.DensePoly.degree?, beq_iff_eq.mp h1]
      have h1' : toPolynomial (K.split c).2 = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hm hd
      have : (K.split c).2 = 1 :=
        Bridge.toPolynomial_injective (by rw [h1', toPolynomial_one])
      rw [this]
      exact K.evalGen_one (nc := k) (n := 0)
    have hp := hpoly _ hreg
    rw [K.join, hq, div_one] at hjs
    rwa [hjs] at hp
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hreg
    obtain ⟨hr1, hr2, hne⟩ := hreg
    have := (hpoly _ hr1).div (hpoly _ hr2) hne
    rw [← K.join, hjs] at this
    simpa [Expr.val, div_eq_mul_inv] using this

/-- `alphaCoords` gives back the constant of `ℚ(α)`, evaluated at `α`. -/
theorem evalGen_alphaCoords (h : 0 < alphaDeg pα) (c : K 1) :
    K.evalGen (alphaCoords c) = c := by
  have := Alpha.root h
  have hP : toPolynomial (alphaCoords c) = (K.coordPoly c).map (Rat.castHom (K 0)) := by
    ext i
    rw [HexPolyTheory.coeff_toPolynomial, alphaCoords, Hex.DensePoly.coeff_ofCoeffs,
      Polynomial.coeff_map, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map]
    by_cases hi : i < alphaDeg pα
    · rw [List.getElem?_range hi, Option.map_some, Option.getD_some, K.coords_getD c hi]
      rfl
    · rw [List.getElem?_eq_none (by simpa using hi), Option.map_none, Option.getD_none,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := (K.coordPoly_spec c).2; omega),
        map_zero]
      rfl
  rw [K.evalGen_eq_eval₂, hP, Polynomial.eval₂_map]
  conv_rhs => rw [← (K.coordPoly_spec c).1, Polynomial.aeval_def]
  congr 1
  exact RingHom.ext_rat _ _

/-- **`constExpr` keeps values**: where it is regular, the expression has the value of the
constant at the values of its variables, when they send `α` to a root. -/
theorem constExpr_hasValue : ∀ (k off : ℕ) (c : K k),
    AlphaAt pα (fun i : Fin k => (γ (off + i)).val ρ s) → (constExpr γ k off c).Regular ρ s →
    HasValue (fun i : Fin k => (γ (off + i)).val ρ s) c ((constExpr γ k off c).val ρ s)
  | 0, off, c, hv, _ => by
    have h := hasValue_ratCast hv (K.toRat c)
    rw [K.ratCast_toRat] at h
    show HasValue _ c (Expr.val ρ (Expr.ofRat (K.toRat c)) s)
    rw [Expr.val_ofRat]
    exact h
  | k + 1, off, c, hv, hreg => by
    have hv0 : (fun i : Fin (k + 1) => (γ (off + i)).val ρ s) 0 = (γ off).val ρ s := by simp
    have htail : Fin.tail (fun i : Fin (k + 1) => (γ (off + i)).val ρ s) =
        fun i : Fin k => (γ (off + 1 + i)).val ρ s := by
      funext i
      simp only [Fin.tail, Fin.val_succ]
      congr 2
      omega
    have hcoef : ∀ a : K k, (constExpr γ k (off + 1) a).Regular ρ s →
        HasValue (Fin.tail (fun i : Fin (k + 1) => (γ (off + i)).val ρ s)) a
          ((constExpr γ k (off + 1) a).val ρ s) := fun a ha => by
      rw [htail]
      exact constExpr_hasValue k (off + 1) a (htail ▸ hv.tail) ha
    have hpoly := fun P => polyExpr_hasValue γ ρ s off (constExpr γ k (off + 1)) P hv hv0 hcoef
    cases k with
    | zero =>
      by_cases hα : 0 < alphaDeg pα
      · simp only [constExpr, hα, ↓reduceIte] at hreg ⊢
        have hp := hpoly _ hreg
        rwa [evalGen_alphaCoords hα] at hp
      · simp only [constExpr, hα, ↓reduceIte] at hreg ⊢
        have : AlphaFits pα 0 := ⟨Or.inl (by omega)⟩
        exact fracExpr_hasValue ρ s hpoly c hreg
    | succ k => exact fracExpr_hasValue ρ s hpoly c hreg

end Constants

section Atoms

variable {pα : Hex.DensePoly ℤ}

theorem gammaAtom_eq [Alpha pα] : ∀ (m i : ℕ) (h : i < m), gammaAtom m i = K.gen ⟨i, h⟩
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by simp [gammaAtom, h]

theorem gammaAtom_eq_zero [Alpha pα] : ∀ (m i : ℕ), m ≤ i → gammaAtom m i = 0
  | 0, _, _ => rfl
  | m + 1, i, h => by simp [gammaAtom, show ¬ i < m + 1 by omega]

/-- The point of the constants of the atoms `A` at the values `ρ`: each variable at the value of
the atom of which it is the variable. -/
noncomputable def constPoint (ρ : Values) (A : Array Atom) : Fin A.size → ℂ :=
  fun k => (ρ.withAtoms A).atom (atomVar A.size (alphaIndex A) k)

theorem alphaIndex_lt {A : Array Atom} {j : ℕ} (h : alphaIndex A = some j) : j < A.size :=
  (Array.findIdx?_eq_some_iff_getElem.mp h).1

theorem atomVar_lt {A : Array Atom} {i : ℕ} (hi : i < A.size) :
    atomVar A.size (alphaIndex A) i < A.size := by
  rcases h : alphaIndex A with _ | j
  · exact hi
  · have := alphaIndex_lt h
    simp only [atomVar]
    split_ifs <;> omega

theorem atomVar_of_le {A : Array Atom} {i : ℕ} (hi : A.size ≤ i) :
    atomVar A.size (alphaIndex A) i = i := by
  rcases h : alphaIndex A with _ | j
  · rfl
  · have := alphaIndex_lt h
    simp only [atomVar]
    split_ifs <;> omega

/-- The swap of `α` and the last atom is its own inverse. -/
theorem atomVar_atomVar (A : Array Atom) (i : ℕ) :
    atomVar A.size (alphaIndex A) (atomVar A.size (alphaIndex A) i) = i := by
  rcases h : alphaIndex A with _ | j
  · rfl
  · have := alphaIndex_lt h
    simp only [atomVar]
    split_ifs <;> omega

/-- The atoms of the constants have, at a point that sends `α` to a root, the values of the
atoms. -/
theorem atomGen_hasValue [Alpha pα] (A : Array Atom) (ρ : Values)
    (hv : AlphaAt pα (constPoint ρ A)) (i : ℕ) :
    HasValue (constPoint ρ A) (atomGen A i) ((ρ.withAtoms A).atom i) := by
  by_cases hi : i < A.size
  · have hl := atomVar_lt hi
    rw [atomGen, gammaAtom_eq A.size _ hl]
    refine (hasValue_gen hv ⟨_, hl⟩).congr ?_
    show (ρ.withAtoms A).atom (atomVar A.size (alphaIndex A) (atomVar A.size (alphaIndex A) i)) = _
    rw [atomVar_atomVar]
  · rw [atomGen, atomVar_of_le (by omega), gammaAtom_eq_zero A.size i (by omega)]
    have h0 : (ρ.withAtoms A).atom i = 0 := by
      simp [Values.withAtoms, Array.getElem?_eq_none (by omega : A.size ≤ i)]
    rw [h0]
    exact hasValue_zero hv

/-- The algebraic constant `pα` of a tower over the atoms `A`: there is room for it among them,
at the values of the atoms the point of the constants sends it to a root, and with an algebraic
atom it is monic and irreducible, the minimal polynomial of the first. -/
structure AtomsAlpha (pα : Hex.DensePoly ℤ) (A : Array Atom) : Prop where
  /-- Room for `α` among the constants. -/
  fits : AlphaFits pα A.size
  /-- The point of the constants sends `α` to a root. -/
  root : ∀ ρ, AlphaAt pα (constPoint ρ A)
  /-- No algebraic atom, or `pα` is monic and irreducible. -/
  minimal : alphaIndex A = none ∨ AlphaRoot pα

/-- Without an algebraic atom, no algebraic constant. -/
theorem atomsAlpha_none {A : Array Atom} (h : alphaIndex A = none) : AtomsAlpha 0 A :=
  ⟨AlphaFits.none, fun _ => alphaAt_none _, Or.inl h⟩

/-- The variable `α` of the constants is the atom of `alphaIndex`. -/
theorem atomVar_alpha {pα : Hex.DensePoly ℤ} {A : Array Atom} {j : ℕ}
    (hj : alphaIndex A = some j) {k : Fin A.size} (hk : isAlphaVar pα k = true) :
    atomVar A.size (alphaIndex A) k = j := by
  have hjl := alphaIndex_lt hj
  have hk' : k.val + 1 = A.size := by
    simp only [isAlphaVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    exact hk.2
  rw [hj]
  simp only [atomVar]
  split_ifs <;> omega

/-- With `I` as `α`, `t² + 1`: `I` is the last variable, a root. -/
theorem atomsAlpha_iPoly {A : Array Atom} {j : ℕ} (hj : alphaIndex A = some j)
    (hjI : A[j]? = some .I) : AtomsAlpha iPoly A := by
  have hjl := alphaIndex_lt hj
  refine ⟨⟨Or.inr (by omega)⟩, fun ρ => ⟨Complex.I, ?_, fun k hk => ?_⟩, Or.inr alphaRoot_iPoly⟩
  · rw [toPolynomial_iPoly]
    simp
  · show (ρ.withAtoms A).atom (atomVar A.size (alphaIndex A) k) = Complex.I
    rw [atomVar_alpha hj hk, Values.withAtoms_atom hjI]
    rfl

/-- With a radical `d c^{1/Q}` as `α`, `t^Q − n d^{Q−1}`, when it is irreducible: the radical is
the last variable, a root. -/
theorem atomsAlpha_root {A : Array Atom} {j : ℕ} {c : ℚ} {Q : ℕ} (hj : alphaIndex A = some j)
    (hjr : A[j]? = some (.root c Q)) (hc : 0 < c) (hQ : 0 < Q)
    (hm : AlphaRoot (rootPoly (rootA c Q) Q)) : AtomsAlpha (rootPoly (rootA c Q) Q) A := by
  have hjl := alphaIndex_lt hj
  refine ⟨⟨Or.inr (by omega)⟩, fun ρ => ⟨(rootReal c Q : ℂ), ?_, fun k hk => ?_⟩, Or.inr hm⟩
  · rw [toPolynomial_rootPoly]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, eq_intCast, Int.cast_natCast]
    rw [← Complex.ofReal_pow, rootReal_pow hc hQ]
    simp
  · show (ρ.withAtoms A).atom (atomVar A.size (alphaIndex A) k) = _
    rw [atomVar_alpha hj hk, Values.withAtoms_atom hjr, val_root ρ hc]

/-- The constants that the driver writes in the atoms are regular everywhere once they are
somewhere, with the values of the constants at the point of the constants, when it sends `α` to a
root. -/
theorem atomConst_spec [Alpha pα] {A : Array Atom} (hA : ∀ a ∈ A, a.toExpr.hasX = false)
    (ρ : Values) (hv : AlphaAt pα (constPoint ρ A)) :
    ∀ κc E, atomConst A κc = some E → ∀ s₀, E.Regular ρ s₀ → ∀ s, E.Regular ρ s ∧
      HasValue (constPoint ρ A) κc (E.val ρ s) := by
  intro κc E hE s₀ h₀ s
  simp only [atomConst, Option.some.injEq] at hE
  subst hE
  have hγ : ∀ i, ((A.map Atom.toExpr).getD (atomVar A.size (alphaIndex A) i) (.num 0)).hasX =
      false := by
    intro i
    generalize atomVar A.size (alphaIndex A) i = i'
    by_cases hi : i' < A.size
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
      exact hA _ (Array.getElem_mem hi)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_none (by omega : A.size ≤ i')]
      rfl
  have hx := constExpr_hasX _ hγ A.size 0 κc
  have hr := Expr.regular_of_hasX ρ _ hx (s := s₀) (t := s) h₀
  refine ⟨hr, ?_⟩
  have hpt : (fun j : Fin A.size =>
      ((A.map Atom.toExpr).getD (atomVar A.size (alphaIndex A) (0 + j)) (.num 0)).val ρ s) =
      constPoint ρ A := by
    funext j
    have hl := atomVar_lt j.isLt
    rw [constPoint, Values.withAtoms_atom (Array.getElem?_eq_getElem hl), zero_add,
      Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hl]
    exact Expr.val_eq_of_hasX ρ _ (hA _ (Array.getElem_mem hl)) s 0
  have h := constExpr_hasValue
    (fun k => (A.map Atom.toExpr).getD (atomVar A.size (alphaIndex A) k) (.num 0)) ρ s A.size 0 κc
    (by rw [hpt]; exact hv) hr
  rwa [hpt] at h

end Atoms

section Rewrite

/-- The values `ρ` with the free constants from `k` on at `c₀`. -/
def Values.setFree (ρ : Values) (k : ℕ) (c₀ : ℕ → ℂ) : Values where
  atom := ρ.atom
  free j := if k ≤ j then c₀ (j - k) else ρ.free j

theorem freeStart_foldl : ∀ (rules : List Rule) (k₀ : ℕ),
    k₀ ≤ rules.foldl (fun k r => max k (max r.1.2.nextFree r.2.nextFree)) k₀ ∧
      ∀ r ∈ rules, r.1.2.nextFree ≤ rules.foldl (fun k r => max k (max r.1.2.nextFree
        r.2.nextFree)) k₀ ∧ r.2.nextFree ≤ rules.foldl (fun k r => max k (max r.1.2.nextFree
          r.2.nextFree)) k₀
  | [], _ => ⟨le_rfl, by simp⟩
  | r :: rules, k₀ => by
    obtain ⟨h1, h2⟩ := freeStart_foldl rules (max k₀ (max r.1.2.nextFree r.2.nextFree))
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1,
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1⟩
    · exact h2 r' hr'

/-- `freeStart` is past the free constants of the integrand and of the rules. -/
theorem freeStart_le (e : Expr) (rules : List Rule) :
    e.nextFree ≤ freeStart e rules ∧ ∀ r ∈ rules,
      r.1.2.nextFree ≤ freeStart e rules ∧ r.2.nextFree ≤ freeStart e rules :=
  freeStart_foldl rules e.nextFree

/-- **Rewriting keeps values.** When an attempt at `e` stops at a dependent generator, on an open
interval `I` where `e` is regular and where the right side of each rule of an exponential is
regular at a point, there are values `c₀` of the new free constants, from any `k` past those of
`e` and the rules, at which every rule holds on `I`, and the rewritten integrand is regular on `I`,
with the values of `e`. With `d` and `λ` of the rule of a logarithm, past `k` too, its free
constant has `exp(d cₖ) = λ` where `λ` is regular on `I`. -/
theorem rewriteWith_spec {pα : Hex.DensePoly ℤ} [Alpha pα] {e e' : Expr} {st : ConstState}
    (he : e.AtomFree) (hw : withAtoms e = .ok (e', st)) (hα : AtomsAlpha pα st.atoms)
    {stop : Stop} (hb : buildIn (atomGen st.atoms) (atomConst st.atoms) st.raw e' = .error stop)
    {ρ : Values} {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hreg : ∀ s ∈ I, e.Regular ρ s)
    (hexp : ∀ r ∈ stop.rules, r.1.1 = true → ∃ s₀ ∈ I, r.2.Regular ρ s₀)
    {k : ℕ} (hk : freeStart e stop.rules ≤ k) :
    ∃ c₀ : ℕ → ℂ, (∀ r ∈ withFree k stop.rules, Rule.HoldsOn (ρ.setFree k c₀) I r) ∧
      (∀ s ∈ I, (rewriteWith e (withFree k stop.rules)).val (ρ.setFree k c₀) s = e.val ρ s ∧
        (rewriteWith e (withFree k stop.rules)).Regular (ρ.setFree k c₀) s) ∧
      ∀ d E, stop.lam = some (d, E) → E.nextFree ≤ k →
        k < freeAfter k (withFree k stop.rules) ∧ 0 < d ∧ ∀ s ∈ I, E.Regular (ρ.setFree k c₀) s →
          Complex.exp (d * (ρ.setFree k c₀).free k) = E.val (ρ.setFree k c₀) s := by
  have := hα.fits
  obtain ⟨v1, v2, v3⟩ := withAtoms_spec ρ he hw
  obtain ⟨g1, g2⟩ := withAtoms_gens he hw
  have hvalid := buildIn_rules (ρ := ρ) (ρ' := ρ.withAtoms st.atoms) (I := I)
    (c := constPoint ρ st.atoms)
    (fun i => atomGen_hasValue st.atoms ρ (hα.root ρ) i) hIo hIc
    (atomConst_spec g2 ρ (hα.root ρ))
    (fun r hr s => (v3 r hr s).symm) (fun r hr s hsI => (g1 r hr).regular ρ (hreg s hsI))
    (fun s hsI => v2 s (hreg s hsI)) hb
  -- the constant of each rule of a logarithm
  have hch : ∀ r : Rule, ∃ c₀ : ℂ, r ∈ stop.rules → r.1.1 = false → ∀ s ∈ I,
      (Expr.ofGen r.1).val ρ s = r.2.val ρ s + c₀ ∧ r.2.Regular ρ s := by
    intro r
    by_cases hr : r ∈ stop.rules ∧ r.1.1 = false
    · obtain ⟨c₀, hc₀⟩ := (hvalid r hr.1).2 hr.2
      exact ⟨c₀, fun _ _ => hc₀⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  choose f hf using hch
  obtain ⟨hk1, hk2⟩ := freeStart_le e stop.rules
  refine ⟨fun i => (stop.rules[i]?.map f).getD 0, ?_⟩
  set ρ₁ := ρ.setFree k (fun i => (stop.rules[i]?.map f).getD 0)
  have hfree : ∀ y : Expr, y.nextFree ≤ k →
      (∀ s, y.val ρ₁ s = y.val ρ s) ∧ ∀ s, y.Regular ρ₁ s ↔ y.Regular ρ s := by
    intro y hy
    have hj : ∀ j < y.nextFree, ρ₁.free j = ρ.free j := fun j hj => by
      show (if k ≤ j then _ else ρ.free j) = ρ.free j
      simp only [show ¬ k ≤ j by omega, ↓reduceIte]
    exact ⟨Expr.val_congr_free ρ (ρ' := ρ₁) rfl y hj,
      Expr.regular_congr_free ρ (ρ' := ρ₁) rfl y hj⟩
  -- each rule, with its free constant, holds on `I`
  have hhold : ∀ r ∈ withFree k stop.rules, Rule.HoldsOn ρ₁ I r := by
    intro r hr
    obtain ⟨⟨r₀, i⟩, hri, rfl⟩ := List.mem_map.mp hr
    have hr₀ : stop.rules[i]? = some r₀ := by simpa using List.mem_zipIdx_iff_getElem?.mp hri
    have hmem : r₀ ∈ stop.rules := List.mem_of_getElem? hr₀
    obtain ⟨hlhs, hrhs⟩ := hk2 r₀ hmem
    have hgen : (Expr.ofGen r₀.1).nextFree ≤ k := by
      unfold Expr.ofGen
      split <;> simpa [Expr.nextFree] using hlhs.trans hk
    dsimp only
    split
    · rename_i hex
      intro s hsI
      obtain ⟨h1, h2⟩ := (hvalid r₀ hmem).1 hex (hexp r₀ hmem hex) s hsI
      exact ⟨by rw [(hfree _ hgen).1 s, (hfree _ (hrhs.trans hk)).1 s, h1],
        ((hfree _ (hrhs.trans hk)).2 s).mpr h2⟩
    · rename_i hlog
      intro s hsI
      obtain ⟨h1, h2⟩ := hf r₀ hmem (by simpa using hlog) s hsI
      refine ⟨?_, ((hfree _ (hrhs.trans hk)).2 s).mpr h2, trivial⟩
      simp only [Expr.val]
      rw [(hfree _ hgen).1 s, (hfree _ (hrhs.trans hk)).1 s, h1]
      show _ = _ + (if k ≤ k + i then (stop.rules[k + i - k]?.map f).getD 0 else ρ.free (k + i))
      simp [hr₀]
  -- the free constant of the rule of a logarithm with `λ` has `exp(d cₖ) = λ`
  have hlam : ∀ d E, stop.lam = some (d, E) → E.nextFree ≤ k →
      k < freeAfter k (withFree k stop.rules) ∧ 0 < d ∧
        ∀ s ∈ I, E.Regular ρ₁ s → Complex.exp (d * ρ₁.free k) = E.val ρ₁ s := by
    intro d E hl hE
    obtain ⟨r, hrs, hr1, hd, hexpE⟩ := buildIn_lam (ρ := ρ) (ρ' := ρ.withAtoms st.atoms) (I := I)
      (c := constPoint ρ st.atoms)
      (fun i => atomGen_hasValue st.atoms ρ (hα.root ρ) i)
      (atomConst_spec g2 ρ (hα.root ρ))
      (fun r hr s => (v3 r hr s).symm) (fun r hr s hsI => (g1 r hr).regular ρ (hreg s hsI))
      (fun s hsI => v2 s (hreg s hsI)) hb hl
    have hk0 : ρ₁.free k = f r := by
      show (if k ≤ k then (stop.rules[k - k]?.map f).getD 0 else ρ.free k) = f r
      simp [hrs]
    refine ⟨?_, hd, fun s hsI hEr => ?_⟩
    · rw [hrs]
      simp [withFree, freeAfter, hr1, Expr.nextFree]
    · have hEr' : E.Regular ρ s := ((hfree E hE).2 s).mp hEr
      obtain ⟨h1, -⟩ := hf r (by rw [hrs]; exact List.mem_singleton_self r) hr1 s hsI
      rw [(hfree E hE).1 s, ← hexpE s hsI hEr', hk0, h1, add_sub_cancel_left]
  obtain ⟨hv, hr⟩ := Expr.foldl_rewrite_holdsOn ρ₁ hIo (withFree k stop.rules) hhold e
  refine ⟨hhold, fun s hsI => ?_, hlam⟩
  have hes : e.Regular ρ₁ s := ((hfree e (hk1.trans hk)).2 s).mpr (hreg s hsI)
  obtain ⟨hsr, hsv⟩ := Expr.simpConst_spec ρ₁ _ (hr s hsI hes)
  refine ⟨?_, hsr⟩
  rw [rewriteWith, hsv s, hv s hsI, (hfree e (hk1.trans hk)).1 s]

end Rewrite

section Soundness

/-- `alphaEnd` ends as `towerEnd` with an algebraic constant that fits the atoms, or stops. -/
theorem alphaEnd_cases {st : ConstState} {e' : Expr} {lines : List String} {ng : Option String}
    {out : List String × AttemptEnd} (h : alphaEnd st e' lines ng = out) :
    (∃ (pα : Hex.DensePoly ℤ) (_ : Alpha pα), AtomsAlpha pα st.atoms ∧
      towerEnd pα st e' lines ng = out) ∨
    ∃ reason, out = (lines, .stop "out of scope" reason) := by
  subst h
  unfold alphaEnd
  split
  · rename_i hj
    exact Or.inl ⟨0, Alpha.none, atomsAlpha_none hj, rfl⟩
  · rename_i j hj
    split
    · rename_i hI
      exact Or.inl ⟨iPoly, alpha_iPoly, atomsAlpha_iPoly hj hI, rfl⟩
    · rename_i c Q hr
      split
      · rename_i hcQ
        split
        · rename_i hc
          exact Or.inl ⟨_, Alpha.ofCheck hc,
            atomsAlpha_root hj hr hcQ.1 hcQ.2 (alphaRoot_of_check hc), rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- An attempt that ends with rules: the integrand has no atom, and its tower, over the constants
with an algebraic constant that fits its atoms, stops at a dependent generator with those rules
and that `λ`. -/
theorem attemptAt_rules {lams : List FreeLam} {e : Expr} {lines : List String} {rs : List Rule}
    {lam : Option (ℕ × Expr)} (h : attemptAt lams e = (lines, .rules rs lam)) :
    e.AtomFree ∧ ∃ e' st stop, withAtoms e = .ok (e', st) ∧
      ∃ (pα : Hex.DensePoly ℤ) (_ : Alpha pα), AtomsAlpha pα st.atoms ∧
        buildIn (atomGen st.atoms) (atomConst st.atoms) st.raw e' = .error stop ∧
        stop.rules = rs ∧ stop.lam = lam := by
  unfold attemptAt at h
  split at h
  · cases h
  · rename_i hfree
    have he := (atomFree_iff e).mp (by simpa using hfree)
    split at h
    · cases h
    · rename_i e' st hw
      dsimp only at h
      split at h
      · cases h
      · rcases alphaEnd_cases h with ⟨pα, inst, hα, h⟩ | ⟨reason, h⟩
        · unfold towerEnd at h
          split at h
          · rename_i stop hb
            obtain ⟨-, h⟩ := Prod.mk.inj h
            split at h
            · cases h
            · simp only [AttemptEnd.rules.injEq] at h
              exact ⟨he, e', st, stop, hw, pα, inst, hα, hb, h.1, h.2⟩
          · cases h
        · cases h

/-- An attempt that ends with laws: the integrand has no atom, and they are the laws of its
atoms. -/
theorem attemptAt_laws {lams : List FreeLam} {e : Expr} {lines : List String} {ls : List Rule}
    (h : attemptAt lams e = (lines, .laws ls)) :
    e.AtomFree ∧ ∃ e' st, withAtoms e = .ok (e', st) ∧ constLaws st = some ls := by
  unfold attemptAt at h
  split at h
  · cases h
  · rename_i hfree
    split at h
    · cases h
    · rename_i e' st hw
      dsimp only at h
      split at h
      · rename_i ls' hl
        simp only [Prod.mk.injEq, AttemptEnd.laws.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨(atomFree_iff e).mp (by simpa using hfree), e', st, hw, hl⟩
      · rcases alphaEnd_cases h with ⟨pα, inst, hα, h⟩ | ⟨reason, h⟩
        · unfold towerEnd at h
          split at h
          · obtain ⟨-, h⟩ := Prod.mk.inj h
            split at h <;> cases h
          · cases h
        · cases h

/-- An attempt that ends with a tower: the integrand has no atom, its tower is that one, over
the constants with an algebraic constant that fits its atoms, and why its atoms have no grade is
`noGrade`. -/
theorem attemptAt_tower {pα : Hex.DensePoly ℤ} [Alpha pα] {lams : List FreeLam} {e : Expr}
    {lines : List String} {atoms : Array Atom} {b : Built atoms.size}
    {f : K (atoms.size + (b.n + 1))} {ng : Option String}
    (h : attemptAt lams e = (lines, .tower pα atoms b f ng)) :
    e.AtomFree ∧ ∃ e' st, withAtoms e = .ok (e', st) ∧ ∃ _ : st.atoms = atoms,
      AtomsAlpha pα atoms ∧
      buildIn (atomGen atoms) (atomConst atoms) st.raw e' = .ok ⟨b, f⟩ ∧
        noGrade st lams = ng := by
  unfold attemptAt at h
  split at h
  · cases h
  · rename_i hfree
    have he := (atomFree_iff e).mp (by simpa using hfree)
    split at h
    · cases h
    · rename_i e' st hw
      dsimp only at h
      split at h
      · cases h
      · rcases alphaEnd_cases h with ⟨pα', inst', hα, h⟩ | ⟨reason, h⟩
        · unfold towerEnd at h
          split at h
          · obtain ⟨-, h⟩ := Prod.mk.inj h
            split at h <;> cases h
          · rename_i b₀ f₀ hb
            simp only [Prod.mk.injEq, AttemptEnd.tower.injEq] at h
            obtain ⟨-, rfl, rfl, hb', hf', hg⟩ := h
            obtain rfl := eq_of_heq hb'
            obtain rfl := eq_of_heq hf'
            exact ⟨he, e', st, hw, rfl, hα, hb, hg⟩
        · cases h

theorem freeAfter_foldl : ∀ (rules : List Rule) (k : ℕ),
    k ≤ rules.foldl (fun n r => max n r.2.nextFree) k ∧
      ∀ r ∈ rules, r.2.nextFree ≤ rules.foldl (fun n r => max n r.2.nextFree) k
  | [], _ => ⟨le_rfl, by simp⟩
  | r :: rules, k => by
    obtain ⟨h1, h2⟩ := freeAfter_foldl rules (max k r.2.nextFree)
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 r' hr'

/-- The rules of `withFree` are those given, with a free constant on those of logarithms. -/
theorem mem_withFree {k : ℕ} {rules : List Rule} {r : Rule} (hr : r ∈ withFree k rules) :
    ∃ r₀ ∈ rules, r.1 = r₀.1 ∧ (r₀.1.1 = true → r = r₀) := by
  obtain ⟨⟨r₀, i⟩, hri, rfl⟩ := List.mem_map.mp hr
  have hr₀ : rules[i]? = some r₀ := by simpa using List.mem_zipIdx_iff_getElem?.mp hri
  refine ⟨r₀, List.mem_of_getElem? hr₀, ?_, fun hex => ?_⟩
  · dsimp only
    split <;> rfl
  · dsimp only
    simp [hex]

/-- `withFree` keeps the rules of exponentials as they are. -/
theorem exp_mem_withFree {k : ℕ} {rules : List Rule} {r : Rule} (hr : r ∈ rules)
    (hex : r.1.1 = true) : r ∈ withFree k rules := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  refine List.mem_map.mpr ⟨(r, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi), ?_⟩
  dsimp only
  simp [hex]

/-- A rule that holds at `ρ` holds at values that agree with `ρ` on the atoms and on the free
constants of the rule. -/
theorem holdsOn_congr {ρ ρ' : Values} {I : Set ℝ} {r : Rule} {N : ℕ} (ha : ρ'.atom = ρ.atom)
    (hfr : ∀ j < N, ρ'.free j = ρ.free j) (h1 : (Expr.ofGen r.1).nextFree ≤ N)
    (h2 : r.2.nextFree ≤ N) (h : Rule.HoldsOn ρ I r) : Rule.HoldsOn ρ' I r := by
  intro s hs
  obtain ⟨hv, hreg⟩ := h s hs
  refine ⟨?_, (Expr.regular_congr_free ρ ha r.2 (fun j hj => hfr j (by omega)) s).mpr hreg⟩
  rw [Expr.val_congr_free ρ ha _ (fun j hj => hfr j (by omega)) s,
    Expr.val_congr_free ρ ha r.2 (fun j hj => hfr j (by omega)) s, hv]

theorem nextFree_ofGen (p : Bool × Expr) : (Expr.ofGen p).nextFree = p.2.nextFree := by
  unfold Expr.ofGen
  split <;> rfl

/-- The right side of each rewrite of an exponential in `rws`, a constant `e^κ` times powers of
generators, is regular at a point of `I`. -/
def ExpRegular (ρ : Values) (I : Set ℝ) (rws : List (List Rule)) : Prop :=
  ∀ rs ∈ rws, ∀ r ∈ rs, r.1.1 = true → ∃ s₀ ∈ I, r.2.Regular ρ s₀

/-- Each rewrite in `rws` holds on `I`. -/
def RewritesHold (ρ : Values) (I : Set ℝ) (rws : List (List Rule)) : Prop :=
  ∀ rs ∈ rws, ∀ r ∈ rs, Rule.HoldsOn ρ I r

/-- The free constant `q = (k, d, λ)` of a rewrite has `exp(d cₖ) = λ` at the values `ρ`, at
each point of `I` where `λ` is regular, with `d ≥ 1`. -/
def LamHolds (ρ : Values) (I : Set ℝ) (q : FreeLam) : Prop :=
  0 < q.2.1 ∧ ∀ s ∈ I, q.2.2.Regular ρ s → Complex.exp (q.2.1 * ρ.free q.1) = q.2.2.val ρ s

/-- `exp(d cₖ) = λ` holds at values that agree on the atoms, on `cₖ` and on the free constants
of `λ`. -/
theorem lamHolds_congr {ρ ρ' : Values} {I : Set ℝ} {q : FreeLam} {N : ℕ} (ha : ρ'.atom = ρ.atom)
    (hfr : ∀ j < N, ρ'.free j = ρ.free j) (h1 : q.1 < N) (h2 : q.2.2.nextFree ≤ N)
    (h : LamHolds ρ I q) : LamHolds ρ' I q := by
  refine ⟨h.1, fun s hs hreg => ?_⟩
  rw [hfr _ h1, Expr.val_congr_free ρ ha q.2.2 (fun j hj => hfr j (by omega)) s]
  exact h.2 s hs ((Expr.regular_congr_free ρ ha q.2.2 (fun j hj => hfr j (by omega)) s).mp hreg)

/-- **The attempts keep values.** On an open interval `I` where the integrand `e` is regular,
with the free constants `lams` of the rewrites so far before `next` and with `exp(d cₖ) = λ`,
when the attempts end with a tower, there are values of the free constants from `next` on such
that the rewrites up to any one hold on `I` when the right sides of their rewrites of
exponentials are regular at a point of `I`. When all of them are, the last integrand, with that
tower and `noGrade` of its atoms with the free constants of all the rewrites, is regular on `I`,
with the values of `e`, and each of those free constants has `exp(d cₖ) = λ`. -/
theorem attemptsFrom_spec {pα : Hex.DensePoly ℤ} [inst : Alpha pα] {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) :
    ∀ (fuel next : ℕ) (lams : List FreeLam) (e : Expr) (ρ : Values) {lines : List String}
      {rws : List (List Rule)} {atoms : Array Atom} {b : Built atoms.size}
      {f : K (atoms.size + (b.n + 1))} {ng : Option String},
      attemptsFrom fuel next lams e = (lines, rws, .tower pα atoms b f ng) →
      (∀ s ∈ I, e.Regular ρ s) →
      (∀ q ∈ lams, LamHolds ρ I q ∧ q.1 < next ∧ q.2.2.nextFree ≤ next) →
      ∃ ρ₁ : Values, ρ₁.atom = ρ.atom ∧ (∀ j < next, ρ₁.free j = ρ.free j) ∧
        (∀ i, ExpRegular ρ₁ I (rws.take i) → RewritesHold ρ₁ I (rws.take i)) ∧
        (ExpRegular ρ₁ I rws →
          ∃ eN eN' st lamsN, eN.AtomFree ∧ withAtoms eN = .ok (eN', st) ∧
            ∃ _ : st.atoms = atoms, AtomsAlpha pα atoms ∧
            buildIn (atomGen atoms) (atomConst atoms) st.raw eN' = .ok ⟨b, f⟩ ∧
            noGrade st lamsN = ng ∧ (∀ q ∈ lamsN, LamHolds ρ₁ I q) ∧
            ∀ s ∈ I, eN.Regular ρ₁ s ∧ eN.val ρ₁ s = e.val ρ s)
  | 0, next, lams, e, ρ, lines, rws, atoms, b, f, g, h, _, _ => by simp [attemptsFrom] at h
  | fuel + 1, next, lams, e, ρ, lines, rws, atoms, b, f, g, h, hreg, hlams => by
    simp only [attemptsFrom] at h
    rcases hae : attemptAt lams e with
      ⟨lines₀, _ | ⟨rs, lam⟩ | ls | ⟨pα₀, atoms₀, b₀, f₀, g₀⟩⟩
    · rw [hae] at h
      simp at h
    · rw [hae] at h
      dsimp only at h
      obtain ⟨hfree, e', st, stop, hw, pβ, instβ, hαβ, hb, rfl, rfl⟩ := attemptAt_rules hae
      generalize hk : max next (max (freeStart e stop.rules) (lamFree stop.lam)) = k at h
      have hkk : freeStart e stop.rules ≤ k :=
        hk ▸ le_trans (le_max_left _ _) (le_max_right _ _)
      have hnk : next ≤ k := hk ▸ le_max_left _ _
      have hlk : lamFree stop.lam ≤ k := hk ▸ le_trans (le_max_right _ _) (le_max_right _ _)
      rcases hr : attemptsFrom fuel (freeAfter k (withFree k stop.rules)) (addLam lams k stop.lam)
        (rewriteWith e (withFree k stop.rules)) with ⟨lines₁, rws₁, a₁⟩
      rw [hr] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      by_cases hexp : ∀ r ∈ stop.rules, r.1.1 = true → ∃ s₀ ∈ I, r.2.Regular ρ s₀
      · obtain ⟨c₀, hhold, hval, hlam⟩ := rewriteWith_spec hfree hw hαβ hb hIo hIc hreg hexp hkk
        have hN := freeAfter_foldl (withFree k stop.rules) k
        have hkN : k ≤ freeAfter k (withFree k stop.rules) := hN.1
        -- the free constants so far, and the new one, have `exp(d cₖ) = λ` at the new values
        have hold : ∀ q ∈ lams, LamHolds (ρ.setFree k c₀) I q ∧
            q.1 < freeAfter k (withFree k stop.rules) ∧
            q.2.2.nextFree ≤ freeAfter k (withFree k stop.rules) := by
          intro q hq
          obtain ⟨hq1, hq2, hq3⟩ := hlams q hq
          refine ⟨lamHolds_congr (ρ := ρ) rfl (N := k) (fun j hj => ?_) (by omega) (by omega) hq1,
            by omega, by omega⟩
          simp [Values.setFree, show ¬ k ≤ j by omega]
        have hlams' : ∀ q ∈ addLam lams k stop.lam, LamHolds (ρ.setFree k c₀) I q ∧
            q.1 < freeAfter k (withFree k stop.rules) ∧
            q.2.2.nextFree ≤ freeAfter k (withFree k stop.rules) := by
          intro q hq
          rcases hl : stop.lam with _ | ⟨d, E⟩
          · rw [hl] at hq
            exact hold q hq
          · rw [hl] at hq
            simp only [addLam, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hold q hq
            · have hE : E.nextFree ≤ k := by simpa [lamFree, hl] using hlk
              obtain ⟨hk', hd, hexpE⟩ := hlam d E hl hE
              exact ⟨⟨hd, hexpE⟩, hk', le_of_lt (lt_of_le_of_lt hE hk')⟩
        obtain ⟨ρ₁, ha₁, hfr₁, hpre₁, himp⟩ :=
          attemptsFrom_spec (inst := inst) hIo hIc fuel _ _ _ (ρ.setFree k c₀) hr
            (fun s hs => (hval s hs).2) hlams'
        -- the rules of this attempt hold at `ρ₁`, which agrees with `ρ.setFree k c₀` on them
        have hhead : ∀ r ∈ withFree k stop.rules, Rule.HoldsOn ρ₁ I r := by
          intro r hr
          obtain ⟨r₀, hr₀, h1, -⟩ := mem_withFree hr
          refine holdsOn_congr ha₁ hfr₁ ?_ (hN.2 r hr) (hhold r hr)
          rw [nextFree_ofGen, h1]
          exact le_trans ((freeStart_le e stop.rules).2 r₀ hr₀).1 (le_trans hkk hN.1)
        refine ⟨ρ₁, ha₁, fun j hj => ?_, fun i => ?_, fun hpre => ?_⟩
        · rw [hfr₁ j (lt_of_lt_of_le hj (le_trans hnk hN.1))]
          simp [Values.setFree, show ¬ k ≤ j by omega]
        · cases i with
          | zero => simp [RewritesHold]
          | succ i =>
            rw [List.take_succ_cons]
            intro hpre rs hrs r hr
            rcases List.mem_cons.mp hrs with rfl | hrs
            · exact hhead r hr
            · exact hpre₁ i (fun rs hrs => hpre rs (List.mem_cons_of_mem _ hrs)) rs hrs r hr
        · obtain ⟨eN, eN', st', lamsN, hN1, hN2, hN3, hNα, hN4, hNg, hNl, hN5⟩ :=
            himp fun rs hrs => hpre rs (List.mem_cons_of_mem _ hrs)
          exact ⟨eN, eN', st', lamsN, hN1, hN2, hN3, hNα, hN4, hNg, hNl,
            fun s hs => ⟨(hN5 s hs).1, (hN5 s hs).2.trans (hval s hs).1⟩⟩
      · have hno : ∀ rws, ¬ ExpRegular ρ I (withFree k stop.rules :: rws) := fun rws hpre =>
          hexp fun r hr hex => hpre _ List.mem_cons_self r (exp_mem_withFree hr hex) hex
        refine ⟨ρ, rfl, fun _ _ => rfl, fun i => ?_, fun hpre => absurd hpre (hno _)⟩
        cases i with
        | zero => simp [RewritesHold]
        | succ i =>
          rw [List.take_succ_cons]
          exact fun hpre => absurd hpre (hno _)
    · rw [hae] at h
      dsimp only at h
      obtain ⟨hfree, e', st, hw, hl⟩ := attemptAt_laws hae
      rcases hr : attemptsFrom fuel next lams (rewriteWith e ls) with ⟨lines₁, rws₁, a₁⟩
      rw [hr] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      -- the laws hold where `e` is regular, so the rewritten integrand keeps its values
      have hhold : ∀ r ∈ ls, Rule.HoldsOn ρ I r := fun r hr' s hs =>
        constLaws_holdsOn hfree hw hl ρ r hr' s (hreg s hs)
      obtain ⟨hv, hrg⟩ := Expr.foldl_rewrite_holdsOn ρ hIo ls hhold e
      have hval : ∀ s ∈ I, (rewriteWith e ls).val ρ s = e.val ρ s ∧
          (rewriteWith e ls).Regular ρ s := by
        intro s hs
        obtain ⟨hsr, hsv⟩ := Expr.simpConst_spec ρ _ (hrg s hs (hreg s hs))
        exact ⟨by rw [rewriteWith, hsv s, hv s hs], hsr⟩
      obtain ⟨ρ₁, ha₁, hfr₁, hpre₁, himp⟩ :=
        attemptsFrom_spec (inst := inst) hIo hIc fuel next lams _ ρ hr
          (fun s hs => (hval s hs).2) hlams
      refine ⟨ρ₁, ha₁, hfr₁, hpre₁, fun hpre => ?_⟩
      obtain ⟨eN, eN', st', lamsN, hN1, hN2, hN3, hNα, hN4, hNg, hNl, hN5⟩ := himp hpre
      exact ⟨eN, eN', st', lamsN, hN1, hN2, hN3, hNα, hN4, hNg, hNl,
        fun s hs => ⟨(hN5 s hs).1, (hN5 s hs).2.trans (hval s hs).1⟩⟩
    · rw [hae] at h
      dsimp only at h
      simp only [Prod.mk.injEq, AttemptEnd.tower.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, hb', hf', rfl⟩ := h
      obtain rfl := eq_of_heq hb'
      obtain rfl := eq_of_heq hf'
      obtain ⟨hfree, e', st, hw, hst, hα, hbuild, hg⟩ := attemptAt_tower hae
      exact ⟨ρ, rfl, fun _ _ => rfl, fun i _ => by simp [RewritesHold], fun _ =>
        ⟨e, e', st, lams, hfree, hw, hst, hα, hbuild, hg, fun q hq => (hlams q hq).1,
          fun s hs => ⟨hreg s hs, rfl⟩⟩⟩

/-- The integrand of the first attempt has the values of `e`, and is regular where `e` is. -/
theorem startOf_spec {ρ : Values} {e : Expr} {s : ℝ} (h : e.Regular ρ s) :
    (startOf e).Regular ρ s ∧ ∀ s', (startOf e).val ρ s' = e.val ρ s' := by
  unfold startOf
  split
  · obtain ⟨h1, h2⟩ := Expr.simpConst_spec ρ _ (Expr.regular_pairIPi ρ e h)
    exact ⟨h1, fun s' => (h2 s').trans (Expr.val_pairIPi ρ e s')⟩
  · exact Expr.simpConst_spec ρ e h

/-- A case that ends with an answer that passes its check: its attempts end with a tower, and
the derivative of the answer there is the integrand. -/
theorem runCase_answer {pα : Hex.DensePoly ℤ} [Alpha pα] {e : Expr} {atoms : Array Atom}
    {b : Built atoms.size} {G : Elementary (atoms.size + (b.n + 1))}
    (h : (runCase e).ending = .answer pα atoms b G true) :
    ∃ lines f g, attemptsOf e = (lines, (runCase e).rewrites, .tower pα atoms b f g) ∧
      G.deriv (K.der b.tower.der) = some f := by
  unfold runCase at h ⊢
  rcases hA : attemptsOf e with ⟨lines, rws, _ | _ | _ | ⟨pα₀, atoms₀, b₀, f₀, g₀⟩⟩
  · simp [hA] at h
  · simp [hA] at h
  · simp [hA] at h
  · simp only [hA, towerCase] at h ⊢
    split at h
    · split at h <;> cases h
    · rename_i G₀ hG₀
      simp only [CaseEnd.answer.injEq] at h
      obtain ⟨rfl, rfl, hb, hG, hc⟩ := h
      obtain rfl := eq_of_heq hb
      obtain rfl := eq_of_heq hG
      refine ⟨lines, f₀, g₀, rfl, ?_⟩
      simp only [checkAnswer] at hc
      rw [Tower.derArray_fn] at hc
      exact beq_iff_eq.mp hc

/-- The point of an answer in the tower `b` over `atoms` at `s`: the values at `ρ` of the
generators, newest first, then `s` for `x`, then the point of the constants. -/
noncomputable def answerPoint {pα : Hex.DensePoly ℤ} [Alpha pα] (ρ : Values) (atoms : Array Atom)
    (b : Built atoms.size) (s : ℝ) : Fin (atoms.size + (b.n + 1)) → ℂ :=
  genPoint (ρ.withAtoms atoms) (constPoint ρ atoms) s b.n b.gens

/-- **Soundness.** When the frontend reports `verified` for `e` with the answer `G`, take an open
interval `I` where `e` is regular at the values `ρ`. There are values `ρ₁` of the free constants of
the rewrites, with the atoms and the free constants of `e` as in `ρ`, such that the rewrites up to
any one hold on `I` when the constants `e^κ` of their rewrites of exponentials are regular at a
point of `I`: each free constant `cₖ` is `log aₖ − rₖ` there. When all of them are, on every open
interval `J ⊆ I` where `G` at `ρ₁` is regular, `G′ = e`. No independence of the atoms is
assumed. -/
theorem runCase_sound {pα : Hex.DensePoly ℤ} [Alpha pα] {e : Expr} {atoms : Array Atom}
    {b : Built atoms.size} {G : Elementary (atoms.size + (b.n + 1))}
    (h : (runCase e).ending = .answer pα atoms b G true)
    (ρ : Values) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hreg : ∀ s ∈ I, e.Regular ρ s) :
    ∃ ρ₁ : Values, ρ₁.atom = ρ.atom ∧ (∀ j < e.nextFree, ρ₁.free j = ρ.free j) ∧
      (∀ i, ExpRegular ρ₁ I ((runCase e).rewrites.take i) →
        RewritesHold ρ₁ I ((runCase e).rewrites.take i)) ∧
      (ExpRegular ρ₁ I (runCase e).rewrites → ∀ J ⊆ I, IsOpen J → IsPreconnected J →
        (∀ s ∈ J, AnswerRegularAt (answerPoint ρ₁ atoms b) G s) → ∀ t ∈ J,
          HasDerivAt (fun s => answerValue (answerPoint ρ₁ atoms b s) G) (e.val ρ t) t) := by
  obtain ⟨lines, f, g, hA, hg⟩ := runCase_answer h
  obtain ⟨ρ₁, ha₁, hfr₁, hpre₁, himp⟩ := attemptsFrom_spec hIo hIc 16 e.nextFree [] (startOf e) ρ
    hA (fun s hs => (startOf_spec (hreg s hs)).1) (by simp)
  refine ⟨ρ₁, ha₁, hfr₁, hpre₁, fun hexp J hJI hJo hJc hG t ht => ?_⟩
  obtain ⟨eN, eN', st, -, hfree, hw, hst, hα, hbuild, -, -, hN⟩ := himp hexp
  subst hst
  have := hα.fits
  obtain ⟨v1, v2, -⟩ := withAtoms_spec ρ₁ hfree hw
  have hatom := atomGen_hasValue st.atoms ρ₁ (hα.root ρ₁)
  obtain ⟨-, hd⟩ := buildIn_answer_hasDerivAt hatom hbuild hJo hJc
    (fun s hs => v2 s (hN s (hJI hs)).1) hG hg ht
  have hv := buildIn_hasValue hatom hbuild (v2 t (hN t (hJI ht)).1)
  have hval : valueAt (answerPoint ρ₁ st.atoms b t) f = e.val ρ t :=
    hv.valueAt_eq.trans (by rw [v1, (hN t (hJI ht)).2, (startOf_spec (hreg t (hJI ht))).2])
  rw [← hval]
  exact hd

/-- A case that ends with `nonelementary`: its attempts end with a tower whose atoms pass their
checks. -/
theorem runCase_nonelementary_tower {pα : Hex.DensePoly ℤ} [Alpha pα] {e : Expr}
    {atoms : Array Atom} {b : Built atoms.size}
    (h : (runCase e).ending = .nonelementary pα atoms b) :
    ∃ lines f, attemptsOf e = (lines, (runCase e).rewrites, .tower pα atoms b f none) := by
  unfold runCase at h ⊢
  rcases hA : attemptsOf e with ⟨lines, rws, _ | _ | _ | ⟨pα₀, atoms₀, b₀, f₀, ng₀⟩⟩
  · simp [hA] at h
  · simp [hA] at h
  · simp [hA] at h
  · simp only [hA, towerCase] at h ⊢
    cases ng₀ with
    | some why => split at h <;> cases h
    | none =>
      split at h
      · simp only [CaseEnd.nonelementary.injEq] at h
        obtain ⟨rfl, rfl, hb⟩ := h
        obtain rfl := eq_of_heq hb
        exact ⟨lines, f₀, rfl⟩
      · cases h

/-- **The grade of `nonelementary`.** When the frontend reports `nonelementary` for `e`, take an
open interval `I` where `e` is regular at the values `ρ`. There are values `ρ₁` of the free
constants of the rewrites, as in `runCase_sound`, such that when the constants `e^κ` of the
rewrites of exponentials are regular at a point of `I`, the last integrand, with the atoms of the
last tower, has the values of `e` on `I`; the algebraic constant `pα` of the tower fits its atoms,
with `α`, the first algebraic atom when there is one, at a root of `pα`, its minimal polynomial;
the free constants of the rewrites with `λ` have `exp(d cₖ) = λ`; and when those `λ` are regular
at `s₀`, Schanuel's conjecture gives the algebraic independence of the values of the atoms other
than `α`, the free constants among them, over the algebraic numbers, and so over `ℚ(α)`. -/
theorem runCase_nonelementary {pα : Hex.DensePoly ℤ} [Alpha pα] {e : Expr} {atoms : Array Atom}
    {b : Built atoms.size} (h : (runCase e).ending = .nonelementary pα atoms b) (ρ : Values)
    {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hreg : ∀ s ∈ I, e.Regular ρ s) :
    ∃ ρ₁ : Values, ρ₁.atom = ρ.atom ∧ (∀ j < e.nextFree, ρ₁.free j = ρ.free j) ∧
      (∀ i, ExpRegular ρ₁ I ((runCase e).rewrites.take i) →
        RewritesHold ρ₁ I ((runCase e).rewrites.take i)) ∧
      (ExpRegular ρ₁ I (runCase e).rewrites → ∃ eN eN' st, ∃ lams : List FreeLam,
        withAtoms eN = .ok (eN', st) ∧ st.atoms = atoms ∧ AtomsAlpha pα atoms ∧
        (∀ s ∈ I, eN.Regular ρ₁ s ∧ eN.val ρ₁ s = e.val ρ s) ∧
        (∀ q ∈ lams, LamHolds ρ₁ I q) ∧ ((∀ q ∈ lams, q.2.2.Regular ρ₁ s₀) →
          SchanuelConjecture →
            AlgebraicIndependent (algebraicClosure ℚ ℂ) (gradedPoint ρ₁ st))) := by
  obtain ⟨lines, f, hA⟩ := runCase_nonelementary_tower h
  obtain ⟨ρ₁, ha₁, hfr₁, hpre₁, himp⟩ := attemptsFrom_spec hIo hIc 16 e.nextFree [] (startOf e) ρ
    hA (fun s hs => (startOf_spec (hreg s hs)).1) (by simp)
  refine ⟨ρ₁, ha₁, hfr₁, hpre₁, fun hexp => ?_⟩
  obtain ⟨eN, eN', st, lams, hfree, hw, hst, hα, -, hg, hlam, hN⟩ := himp hexp
  refine ⟨eN, eN', st, lams, hw, hst, hα, fun s hs => ⟨(hN s hs).1, ?_⟩, hlam, fun hlr hS =>
    (noGrade_spec hfree hw ρ₁ (hN s₀ hs₀).1
      (fun q hq => ⟨hlr q hq, (hlam q hq).2 s₀ hs₀ (hlr q hq)⟩) hg hS).extendScalars _⟩
  rw [(hN s hs).2, (startOf_spec (hreg s hs)).2]

end Soundness

end SympyProofs.Calculus.RischExpLogFrontend

namespace SympyProofs.Calculus.RischExpLog

section Gaussian

attribute [local instance] RischExpLogFrontend.alpha_iPoly

variable {n : ℕ} (k : Type) [Field k] [IsAlgClosed k] [Algebra (K 1) k]

/-- **Soundness over `ℚ(i)`**, the constants `K 1` with `α = i`, a root of `t² + 1`. In a tower
over them that passes its check, an elementary answer is an integral of `f` over every
algebraically closed `k` that contains them. -/
theorem Tower.integrate_sound_gaussian (t : Tower 1 n) (ht : t.admissible = true)
    {f : K (1 + n)} {e : Elementary (1 + n)} (h : t.integrate f = .elementary e) :
    (e.toModel k).Integrates (t.derivation k) (K.val k f) :=
  Tower.integrate_sound_transcendental k t ht h

/-- **Completeness over `ℚ(i)`**, the constants `K 1` with `α = i`, a root of `t² + 1`. In a
tower over them that passes its check, after `nonelementary` the integrand has no antiderivative
in an elementary extension of the model over any algebraically closed `k` that contains them. -/
theorem Tower.integrate_complete_gaussian (t : Tower 1 n) (ht : t.admissible = true)
    {f : K (1 + n)} (h : t.integrate f = .nonelementary) :
    ¬ HasElementaryIntegral (t.derivation k) (K.val k f) :=
  Tower.integrate_complete_transcendental k t ht h

end Gaussian

end SympyProofs.Calculus.RischExpLog
