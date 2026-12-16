import SympyProofs.RouthHurwitz.Imperative.Correctness
import SympyProofs.RouthHurwitz.Exact.Correctness
import SympyProofs.RouthHurwitz.Exact.DensePoly
import SympyProofs.RouthHurwitz.Exact.Polynomial
import SympyProofs.RouthHurwitz.Parametric.Correctness
import SympyProofs.ComplexRouthHurwitz

/-!
# Verified Routh–Hurwitz interfaces

The real runners take a `Hex.DensePoly`, so they can be executed. Their theorems speak about the
roots of `HexPolyTheory.toPolynomial p`, the same polynomial in Mathlib.

* `Imperative.run`: the reference Routh table over real coefficients. Its
  correctness theorems count complex roots and characterize strict stability.
* `Exact.run`: fraction-free numeric arithmetic in a coefficient domain, using
  exact quotients and Mathlib ordered-ring comparisons. `Exact.RealDomain`
  supplies a compatible real embedding for correctness proofs. Integer and rational models are
  provided; the runtime never converts its rows to real or rational coefficients.
* `Parametric.run`: one unsigned previous-pivot pass returns the generated
  rows and a conjunction of strict inequalities. It holds exactly when the specialized leading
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
`RouthHurwitz.Exact` to enable the polynomial backends. `Exact.DensePoly` is the
ring of dense polynomials with Hex's division, for parameters in executable runs;
several parameters are nested dense polynomials. `Exact.Polynomial` covers Mathlib's
`Polynomial` and finite `MvPolynomial` rings by explicit leading-term cancellation;
their arithmetic is noncomputable, and Mathlib's field-coefficient division takes priority.

`Parametric.run` contains the order-free certificate loop. `Parametric.Correctness`
relates its rows to Hurwitz minors and proves every reached division exact. `FractionFree.Stability`
connects those minors to the shared root mathematics. The other `FractionFree`
modules provide the verified real model used to transport numeric correctness.
`Table` contains local row mathematics and the semantic loop invariant; `Roots`
contains complex root-count and continuity lemmas.
-/
