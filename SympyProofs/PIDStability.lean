import SympyProofs.PIDStability.Correctness

/-!
# Exact stability regions of PID loops

For a plant `N/D` with integer coefficients and a rational `kp`, `PIDStability.regions` describes
all real `(ki, kd)` that stabilize the loop, as a list of lists of linear inequalities: the gains
are good when they satisfy every inequality of at least one list. Nothing is approximated. The
coefficients of an inequality are rational numbers, or rational polynomials evaluated at one real
root of an integer polynomial, which is named by an isolating interval. A list may have no solution.

For the plant `1/(s + 1)³` and `kp = 1` the result is
`[[ki > 0, 14/9 - ki + 2/3*kd > 0, 1 > 0]]`.

* `Evaluate`: signs of integer polynomials at rational points, computed on integers.
* `Inequality`: inequalities with exact coefficients, their meaning `Holds`, and how they are
  printed.
* `Program`: the algorithm, on plain data.
* `Turn`: a continuous argument of a polynomial along the imaginary axis.
* `Index`: the generalized Hermite–Biehler theorem, `rootBalance_eq_index`.
* `Criterion`: stability as signs at fixed points, `stable_iff_signs`.
* `Cast` and `Isolation`: the meaning of the integer polynomials and of the isolating intervals.
* `Multiplier`: the polynomial that makes the numerator even has the properties the criterion needs.
* `ClosedLoop`: the characteristic polynomial `closedLoop` and its values on the imaginary axis.
* `Meaning`: the inequalities of the program are conditions on the sign of the real part.
* `Correctness`: `regions_correct` and `regions_correct_of_degree_lt`. By `regions_named`, every
  interval in the result holds exactly one root of its polynomial.

`regions` is total: it has an answer for every plant and every `kp`, and the theorems have no
hypothesis about the run of the program.
-/
