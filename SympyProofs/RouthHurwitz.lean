import SympyProofs.RouthHurwitz.Algorithms.Exact.Correctness
import SympyProofs.RouthHurwitz.Coefficients.DensePoly
import SympyProofs.RouthHurwitz.Algorithms.Parametric.Correctness
import SympyProofs.ComplexRouthHurwitz

/-!
# Verified Routh–Hurwitz interfaces

The real and Gaussian-integer runners take a `Hex.DensePoly`, so they can be executed. Their
theorems speak about the roots of `HexPolyTheory.toPolynomial p`, the same polynomial in Mathlib.

* `Exact.run`: fraction-free numeric arithmetic in a coefficient domain, using
  exact quotients and Mathlib ordered-ring comparisons. The
  runtime never converts its rows to real or rational coefficients. The theorems count complex
  roots and characterize strict stability. They read coefficients through `algebraMap A ℝ`, and
  `SMulPosStrictMono A ℝ` makes the two orders agree.
* `Parametric.run`: one unsigned previous-pivot pass returns the table, whose first column is a
  conjunction of strict inequalities. It holds exactly when the specialized leading
  coefficient is nonzero and the specialized polynomial is Hurwitz stable.

* `ComplexRouth.run`: a direct complex-coefficient table returning fixed-width coefficient
  vector pairs, real pivots, and right/axis root counts.
  The left count is the degree minus the two returned counts.
  `ComplexRouth.run_counts_correct` counts roots with multiplicity, including
  exceptional repairs; `ComplexRouth.run_stable_iff` characterizes strict stability.
  Both theorems assume the input polynomial is nonzero.
  Nonzero deficient rows use imaginary translation and reciprocal reversal.
  No conjugate-product reduction or root enumeration is used by the runner.

`Div` supplies division; `MulDivCancelClass` certifies cancellation on exact products.
Backends cover Euclidean domains and polynomial rings. Open scoped
`RouthHurwitz.Exact` to enable the polynomial backend. `Coefficients.DensePoly` is the
ring of dense polynomials with Hex's division, for parameters in executable runs;
several parameters are nested dense polynomials.

The programs need only the operations they use; laws such as `MulDivCancelClass` are assumptions of
the theorems. Each folder of `Algorithms` holds one algorithm in `Basic` and its main theorems in
`Correctness`. They share `Coefficients` (exact division), `Table` (rows as dense polynomials, their
mathematics, and the invariant of the real table), `Minors` (the Hurwitz minors that make the
divisions exact, and the determinant criterion), and `Roots` (complex root counts and continuity).
-/
