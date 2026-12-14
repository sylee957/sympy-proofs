module

public import HexResultantTheory.Specialize

public section

/-! Facts about Hex's resultants that `HexResultantTheory` lacks.

* `natDegree_specialize_le`: specialization does not raise the outer degree.
* `resultant_scale_C`: scaling `f` by `C c` and `g` by `C e` scales `resultant f g` by
  `c ^ deg g · e ^ deg f`, by Mathlib's `resultant_C_mul_left` and `resultant_C_mul_right`.
-/

namespace SympyProofs.Calculus.RischExpLog.Bridge.DensePoly

open Hex Hex.DensePoly

universe u

variable {R : Type u}

/-- Specialization does not raise the outer degree. -/
theorem natDegree_specialize_le [CommRing R] [DecidableEq R]
    (f : DensePoly (DensePoly R)) (a : R) :
    (specialize f a).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [natDegree_eq_size_sub_one] at hn
  rw [coeff_specialize, coeff_eq_zero_of_size_le f (by omega)]
  exact eval_zero a

/-- Scaling the first input by a constant `C c` and the second by `C e` scales the resultant by
`c ^ deg g · e ^ deg f`, when the scalings keep the outer degrees. -/
theorem resultant_scale_C [CommRing R] [DecidableEq R] [Div R] [Hex.ExactDivLaws R]
    (f g : DensePoly (DensePoly R)) (c e : R)
    (hf : (scale (C c) f).natDegree = f.natDegree)
    (hg : (scale (C e) g).natDegree = g.natDegree) :
    resultant (scale (C c) f) (scale (C e) g) =
      scale (c ^ g.natDegree * e ^ f.natDegree) (resultant f g) := by
  let _ : CommRing (DensePoly R) := HexPolyTheory.commRingOfGrind
  rw [toPolynomial_resultant (R := DensePoly R) (scale (C c) f) (scale (C e) g),
    toPolynomial_resultant (R := DensePoly R) f g, hf, hg, HexPolyTheory.toPolynomial_scale,
    HexPolyTheory.toPolynomial_scale, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_C_mul_right]
  apply (HexPolyTheory.equiv (R := R)).injective
  rw [← mul_assoc, map_mul, map_mul, map_pow, map_pow]
  simp only [HexPolyTheory.equiv_apply]
  rw [HexPolyTheory.toPolynomial_scale, HexPolyTheory.toPolynomial_C,
    HexPolyTheory.toPolynomial_C, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_mul]

end SympyProofs.Calculus.RischExpLog.Bridge.DensePoly
