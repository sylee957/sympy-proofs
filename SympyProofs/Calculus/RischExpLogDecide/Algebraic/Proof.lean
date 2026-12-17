module

public import HexNumberFieldTheory
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import SympyProofs.Calculus.RischExpLogDecide.Algebraic.Program
public import SympyProofs.Calculus.RischExpLogDecide.Expr.Proof

/-! The values of the algebraic numbers of an integrand.

* `Expr.algebraic_val`: Hex's number has the value of the expression.
* `NumField.Valid`: each generator's coordinates have the value of its expression. It holds for
  `NumField.ofKeys` and `NumField.ofExpr` (`ofKeys_valid`), and then `Expr.coords_val` gives
  the value of the coordinates of every algebraic expression.
* `kummer?_log`: `log β = (log c)/d + 2πi q` for the answer of `kummer?`. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Hex

/-- The radical has the principal value. -/
theorem radical_toComplex (a : AlgebraicNumber) (q : ℚ) :
    (radical a q).toComplex = a.toComplex ^ (q : ℂ) := by
  have hr : (if q.den = 1 then a else a.nthRoot q.den).toComplex =
      a.toComplex ^ ((q.den : ℂ)⁻¹) := by
    split_ifs with h
    · simp [h]
    · rw [AlgebraicNumber.nthRoot_toComplex]
  have hp : ∀ r : AlgebraicNumber, (if q.num = 1 then r else r ^ q.num).toComplex =
      r.toComplex ^ q.num := by
    intro r
    split_ifs with h
    · simp [h]
    · exact AlgebraicNumber.intPow_toComplex _ _
  unfold radical
  rw [hp, hr, ← Complex.cpow_mul_int]
  congr 1
  conv_rhs => rw [← Rat.num_div_den q]
  push_cast
  ring

namespace Expr

/-- Hex's number has the value of the expression. -/
theorem algebraic_val {e : Expr} {a : AlgebraicNumber} (h : e.algebraic = some a) (t : ℝ) :
    a.toComplex = e.val t := by
  fun_induction Expr.algebraic e generalizing a with
  | case1 q => cases h; simp [val]
  | case2 => cases h; exact AlgebraicNumber.I_toComplex
  | case3 b c ihb ihc =>
    cases hb : b.algebraic <;> cases hc : c.algebraic <;> simp [hb, hc] at h
    subst h
    rw [AlgebraicNumber.add_toComplex, ihb hb, ihc hc]
    rfl
  | case4 b c ihb ihc =>
    cases hb : b.algebraic <;> cases hc : c.algebraic <;> simp [hb, hc] at h
    subst h
    rw [AlgebraicNumber.mul_toComplex, ihb hb, ihc hc]
    rfl
  | case5 b ih =>
    cases hb : b.algebraic <;> simp [hb] at h
    subst h
    rw [AlgebraicNumber.neg_toComplex, ih hb]
    rfl
  | case6 b ih =>
    cases hb : b.algebraic <;> simp [hb] at h
    subst h
    rw [AlgebraicNumber.inv_toComplex, ih hb]
    rfl
  | case7 b k ih =>
    cases hb : b.algebraic <;> simp [hb] at h
    subst h
    change (AlgebraicNumber.intPow _ _).toComplex = _
    rw [AlgebraicNumber.intPow_toComplex, ih hb]
    rfl
  | case8 q b ih =>
    cases hb : b.algebraic with
    | none => simp [hb] at h
    | some v =>
      by_cases hv : v.isZero = true
      · simp [hb, hv] at h
      · simp [hb, hv] at h
        subst h
        have hv0 : v.toComplex ≠ 0 := fun h0 => hv ((AlgebraicNumber.isZero_iff v).2 h0)
        rw [radical_toComplex, Complex.cpow_def_of_ne_zero hv0, ih hb, mul_comm]
        rfl
  | case9 => cases h

end Expr

section Coords

variable {a : AlgebraicNumber}

/-- The value of coordinates in `ℚ(a)`: their polynomial at `a`. -/
noncomputable def coordVal (c : QAdjoin a) : ℂ := PolyQuot.toComplex c a.rep a.rep_mk

theorem coordVal_eq_toComplex (c : QAdjoin a) : coordVal c = c.toAlgebraicNumber.toComplex :=
  (PolyQuot.toAlgebraicNumber_toComplex c _ _).symm

theorem coordVal_zero : coordVal (0 : QAdjoin a) = 0 := PolyQuot.map_zero _ _

theorem coordVal_one : coordVal (1 : QAdjoin a) = 1 := PolyQuot.map_one _ _

theorem coordVal_add (c d : QAdjoin a) : coordVal (c + d) = coordVal c + coordVal d :=
  PolyQuot.map_add c d _ _

theorem coordVal_mul (c d : QAdjoin a) : coordVal (c * d) = coordVal c * coordVal d :=
  PolyQuot.map_mul c d _ _

theorem coordVal_neg (c : QAdjoin a) : coordVal (-c) = -coordVal c := PolyQuot.map_neg c _ _

theorem coordVal_inv (c : QAdjoin a) : coordVal c⁻¹ = (coordVal c)⁻¹ := PolyQuot.map_inv c _ _

theorem coordVal_smul (q : ℚ) (c : QAdjoin a) : coordVal (q • c) = q * coordVal c :=
  PolyQuot.map_smul q c _ _

theorem coordVal_pow (c : QAdjoin a) (n : ℕ) : coordVal (c ^ n) = coordVal c ^ n :=
  PolyQuot.map_natPow c n _ _

theorem coordVal_zpow (c : QAdjoin a) (n : ℤ) : coordVal (c ^ n) = coordVal c ^ n :=
  PolyQuot.map_intPow c n _ _

/-- The value of coordinates is the sum of their terms at `a`. -/
theorem coordVal_eq_sum (c : QAdjoin a) :
    coordVal c = ∑ i ∈ Finset.range c.coeffs.size, (c.coeffs.coeff i : ℂ) * a.toComplex ^ i := by
  rw [coordVal, PolyQuot.toComplex, HexPolyTheory.eval₂_toPolynomial]
  simp only [eq_ratCast]
  rfl

theorem coordVal_foldl {b : AlgebraicNumber} (θ' : QAdjoin b) (c : QAdjoin a) (n : ℕ)
    (s : QAdjoin b) :
    coordVal ((List.range n).foldl (fun s i => s + c.coeffs.coeff i • θ' ^ i) s) =
      coordVal s + ∑ i ∈ Finset.range n, (c.coeffs.coeff i : ℂ) * coordVal θ' ^ i := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, coordVal_add, ih,
      coordVal_smul, coordVal_pow, Finset.sum_range_succ, add_assoc]

/-- Mapped coordinates keep their value, when `θ'` has the value of `a`. -/
theorem coordVal_mapCoords {b : AlgebraicNumber} {θ' : QAdjoin b}
    (hθ : coordVal θ' = a.toComplex) (c : QAdjoin a) :
    coordVal (NumField.mapCoords θ' c) = coordVal c := by
  rw [NumField.mapCoords, coordVal_foldl, coordVal_zero, zero_add, hθ, coordVal_eq_sum]

/-- The two entries of Hex's common field of two numbers have their values. -/
theorem coordVal_common (b c : AlgebraicNumber) :
    coordVal ((QAdjoin.common #[b, c]).entries.getD 0 0) = b.toComplex ∧
      coordVal ((QAdjoin.common #[b, c]).entries.getD 1 0) = c.toComplex := by
  have hs : (QAdjoin.common #[b, c]).entries.size = 2 := by simp
  constructor
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      coordVal_eq_toComplex, QAdjoin.common_get #[b, c] 0 (by simp)]
    rfl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      coordVal_eq_toComplex, QAdjoin.common_get #[b, c] 1 (by simp)]
    rfl

end Coords

namespace NumField

/-- Each generator's coordinates have the value of its expression. -/
def Valid (F : NumField) : Prop := ∀ g ∈ F.gens, ∀ t, coordVal g.2 = g.1.val t

theorem rat_valid : rat.Valid := fun g hg => absurd hg (Array.not_mem_empty g)

theorem extend_valid {F : NumField} {k : Expr} {v γ : AlgebraicNumber} {θ' w : QAdjoin γ}
    (hF : F.Valid) (hv : ∀ t, v.toComplex = k.val t) (hθ : coordVal θ' = F.gen.toComplex)
    (hw : coordVal w = v.toComplex) : (F.extend k γ θ' w).Valid := by
  intro g hg t
  rcases Array.mem_push.1 hg with hg | rfl
  · obtain ⟨g₀, hg₀, rfl⟩ := Array.mem_map.1 hg
    exact (coordVal_mapCoords hθ g₀.2).trans (hF g₀ hg₀ t)
  · exact hw.trans (hv t)

theorem adjoin_valid {F : NumField} {k : Expr} {v : AlgebraicNumber} (hF : F.Valid)
    (hv : ∀ t, v.toComplex = k.val t) : (F.adjoin k v).Valid := by
  unfold adjoin
  split
  · exact extend_valid hF hv (coordVal_common v F.gen).2 (coordVal_common v F.gen).1
  · exact extend_valid hF hv (coordVal_common F.gen v).1 (coordVal_common F.gen v).2

/-- The field of any keys is valid. -/
theorem ofKeys_valid (keys : Array Expr) : (ofKeys keys).Valid := by
  rw [ofKeys, ← Array.foldl_toList]
  suffices h : ∀ (l : List Expr) (F : NumField), F.Valid →
      (l.foldl (fun F k => match k.algebraic with
        | some v => F.adjoin k v
        | none => F) F).Valid from h _ _ rat_valid
  intro l
  induction l with
  | nil => exact fun _ hF => hF
  | cons k l ih =>
    intro F hF
    rw [List.foldl_cons]
    apply ih
    split
    · next v hv => exact adjoin_valid hF (Expr.algebraic_val hv)
    · exact hF

theorem ofExpr_valid (e : Expr) : (ofExpr e).Valid := ofKeys_valid _

theorem find_mem {F : NumField} {k : Expr} {c : QAdjoin F.gen} (h : F.find k = some c) :
    (k, c) ∈ F.gens := by
  rw [find, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, rfl⟩ := h
  have h1 := Array.find?_some hg
  have hk : g.1 = k := by simpa using h1
  rw [← hk]
  exact Array.mem_of_find?_eq_some hg

end NumField

namespace Expr

/-- The coordinates have the value of the expression. -/
theorem coords_val {F : NumField} (hF : F.Valid) {e : Expr} {c : QAdjoin F.gen}
    (h : e.coords F = some c) (t : ℝ) : coordVal c = e.val t := by
  fun_induction Expr.coords F e generalizing c with
  | case1 q =>
    cases h
    rw [coordVal_smul, coordVal_one, mul_one]
    rfl
  | case2 => exact hF _ (NumField.find_mem h) t
  | case3 a b iha ihb =>
    cases ha : a.coords F <;> cases hb : b.coords F <;> simp [ha, hb] at h
    subst h
    rw [coordVal_add, iha ha, ihb hb]
    rfl
  | case4 a b iha ihb =>
    cases ha : a.coords F <;> cases hb : b.coords F <;> simp [ha, hb] at h
    subst h
    rw [coordVal_mul, iha ha, ihb hb]
    rfl
  | case5 a ih =>
    cases ha : a.coords F <;> simp [ha] at h
    subst h
    rw [coordVal_neg, ih ha]
    rfl
  | case6 a ih =>
    cases ha : a.coords F <;> simp [ha] at h
    subst h
    rw [coordVal_inv, ih ha]
    rfl
  | case7 a k ih =>
    cases ha : a.coords F <;> simp [ha] at h
    subst h
    rw [coordVal_zpow, ih ha]
    rfl
  | case8 q a =>
    cases hk : F.find (radicalKey a q.den) <;> simp [hk] at h
    subst h
    rw [coordVal_zpow, hF _ (NumField.find_mem hk) t]
    change Complex.exp (((1 / q.den : ℚ) : ℂ) * Complex.log (a.val t)) ^ q.num =
      Complex.exp ((q : ℂ) * Complex.log (a.val t))
    rw [← Complex.exp_int_mul, ← mul_assoc]
    congr 2
    conv_rhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  | case9 => cases h

end Expr

open Real in
/-- The answer of `kummer?` is checked: `β = e^{2πiq} · c^{1/d}`, with `c > 0`, `d ≥ 1` and
`−1/2 < q ≤ 1/2`. -/
theorem kummer?_spec {β : AlgebraicNumber} {r : KummerLog} (h : kummer? β = some r) :
    0 < r.c ∧ 0 < r.d ∧ -1 / 2 < r.q ∧ r.q ≤ 1 / 2 ∧
      β.toComplex = Complex.exp (2 * π * Complex.I * r.q) * (r.c : ℂ) ^ ((r.d : ℂ)⁻¹) := by
  rw [kummer?, Option.filter_eq_some_iff] at h
  have hc := h.2
  simp only [KummerLog.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hc0, hd0⟩, hq0⟩, hq1⟩, hβ⟩ := hc
  refine ⟨hc0, hd0, hq0, hq1, ?_⟩
  rw [hβ, AlgebraicNumber.mul_toComplex, AlgebraicNumber.rootOfUnity_toComplex,
    AlgebraicNumber.nthRoot_toComplex, AlgebraicNumber.ofRat_toComplex]

open Real in
/-- The logarithm of `β` for the answer of `kummer?`: `log β = (log c)/d + 2πi q`. -/
theorem kummer?_log {β : AlgebraicNumber} {r : KummerLog} (h : kummer? β = some r) :
    Complex.log β.toComplex = ((Real.log r.c / r.d : ℝ) : ℂ) + 2 * π * Complex.I * r.q := by
  obtain ⟨hc0, hd0, hq0, hq1, hβ⟩ := kummer?_spec h
  have hc : (0 : ℝ) < r.c := by exact_mod_cast hc0
  have hroot : (r.c : ℂ) ^ ((r.d : ℂ)⁻¹) = Complex.exp ((Real.log r.c / r.d : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'),
      ← Complex.ofReal_ratCast, ← Complex.ofReal_log hc.le]
    push_cast
    ring_nf
  rw [hβ, hroot, ← Complex.exp_add, Complex.log_exp]
  · ring
  all_goals
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ratCast_re,
      Complex.ratCast_im, Complex.mul_re]
    have hq0' : (-1 / 2 : ℝ) < r.q := by exact_mod_cast hq0
    have hq1' : (r.q : ℝ) ≤ 1 / 2 := by
      have h1 := (Rat.cast_le (K := ℝ)).2 hq1
      push_cast at h1
      exact h1
    nlinarith [mul_lt_mul_of_pos_left hq0' pi_pos, mul_le_mul_of_nonneg_left hq1' pi_pos.le]

end SympyProofs.Calculus.RischExpLogDecide
