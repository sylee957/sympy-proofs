# RischExpLog

A verified decision procedure for elementary integration in towers of logarithms and
exponentials, built on [Hex](https://github.com/leanprover/hex).

A tower is `x, t₁, …, tₙ` with `x′ = 1`. Each `tᵢ` is either `log a`, with `tᵢ′ = a′ / a`, or
`exp u`, with `tᵢ′ = u′ tᵢ`, for `a` and `u` in the field below it. For `f` in the field of a tower
`t`, `t.integrate f` returns an elementary antiderivative or `nonelementary`, and both answers are
theorems. There is no third answer.

[`RischExpLogDecide`](../RischExpLogDecide/README.md) reads expressions, builds their towers and
runs the integrator in them.

## Scope

* **Constants.** `ℚ(γ₁, …, γₘ)` for independent `γᵢ`, which is `ℚ` for `m = 0`, and
  `ℚ(γ₁, …, γₘ)(α)` for an algebraic integer `α`, given by its minimal polynomial over `ℤ`. An `α`
  that is algebraic only over the `γᵢ`, such as `√(π³ + 1)`, is not covered.
* **Generators.** `x`, logarithms and exponentials. There are no algebraic generators, and no
  tangents; over constants that contain `i`, a tangent is a quotient in `exp(2iu)`.
* **Answers.** `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)`. The residues `β` stay roots of the polynomials
  `Rⱼ` over the constants, so the constants are never extended.

## Theorems

They are in [`Proofs/Main.lean`](Proofs/Main.lean), and are stated in a model of the tower: the
rational functions in its generators over an algebraically closed field `k` that contains the
constants, with the derivation of the tower. A tower is admissible when it adds no constants.

* `Tower.integrate_sound`: an elementary answer is an integral of `f`.
* `Tower.integrate_complete`: after `nonelementary`, `f` has no antiderivative in any elementary
  extension of the model, that is, any finite tower of algebraic, logarithmic and exponential steps
  that adds no constants.
* `Tower.integrate_eq_nonelementary_iff`: `nonelementary` is the answer exactly when there is no
  such antiderivative.
* `Tower.solve_spec`: `t.solve` gives exactly the solutions `(y, c)` of `y′ + f y = Σⱼ cⱼ gⱼ`.
* `Tower.admissible_iff`: the check `t.admissible` decides admissibility. So the first two hold
  for every tower that passes it: `Tower.integrate_sound_transcendental` and
  `Tower.integrate_complete_transcendental`.

Liouville's theorem is proved in [`Proofs/Liouville.lean`](Proofs/Liouville.lean), with its
converse. Mathlib supplies the algebraic step.

## Layout

`Programs/` holds what is computed, and `Proofs/` holds why it is correct. Each file begins with
a description of its mathematics.

| Program | Contents | Proofs |
| --- | --- | --- |
| [`Polynomial`](Programs/Polynomial.lean) | polynomials over `ℤ` in the variables of a tower: exact division, the heuristic gcd, roots modulo a prime | [`Polynomial`](Proofs/Polynomial.lean) |
| [`Fraction`](Programs/Fraction.lean) | the algebraic constant `α`, and fractions of two polynomials | [`Field`](Proofs/Field.lean): the field `K n` |
| [`Step`](Programs/Step.lean) | an element of `K (n + 1)` over `K n`, the derivation, monic gcds, the resultant in `z` | [`Step`](Proofs/Step.lean), [`Derivation`](Proofs/Derivation.lean), [`Constants`](Proofs/Constants.lean) |
| [`Tower`](Programs/Tower.lean) | towers and the derivatives of their generators | [`Model`](Proofs/Model.lean) |
| [`Linear`](Programs/Linear.lean) | linear systems over the constants, natural roots, elimination over `ℚ` | [`Linear`](Proofs/Linear.lean) |
| [`Integrate`](Programs/Integrate.lean) | Hermite reduction, the logarithmic part, the polynomial part, the check of an answer | [`Hermite`](Proofs/Hermite.lean), [`Elementary`](Proofs/Elementary.lean), [`LogPart`](Proofs/LogPart.lean), [`Integrate`](Proofs/Integrate.lean) |
| [`LogRelations`](Programs/LogRelations.lean) | the integers that make a combination a logarithmic derivative | [`LogStep`](Proofs/LogStep.lean), [`LogResidue`](Proofs/LogResidue.lean), [`LogRecursion`](Proofs/LogRecursion.lean) |
| [`Risch`](Programs/Risch.lean) | the parametric Risch equation | [`Denominator`](Proofs/Denominator.lean), [`PolyRisch`](Proofs/PolyRisch.lean), [`Risch`](Proofs/Risch.lean) |
| [`Level`](Programs/Level.lean) | the recursion on the height, and the check of a tower | [`Level`](Proofs/Level.lean), [`Main`](Proofs/Main.lean) |

[`Proofs/Normal.lean`](Proofs/Normal.lean) holds the mathematics of one step that has no program:
normal polynomials, orders at an irreducible, and Liouville forms.

## Design

### The field

`K n` is the field of fractions of the polynomials over `ℤ` in `n` variables, for every height.
There are no nested fractions, and no recursion on the height in the type. Variable `0` is the
newest generator and the constants are the last variables, so a tower with `d` generators over
`nc` constants has the field `K (nc + d)`. `K n` is a Mathlib `Field`, so Hex's programs and
theorems apply to `DensePoly (K n)`.

Common divisors are not trusted. The gcd is heuristic, and every use checks the division by
multiplying back, so no theorem depends on how good it is.

With an algebraic constant, `α` is the last variable. Numerators are reduced modulo its minimal
polynomial `p`, and the inverse keeps denominators free of `α`. `p` is part of the type of `K n`,
and the class `Alpha p` says that it is `0`, for no `α`, or monic and irreducible.

`split` reads an element as a coprime numerator and monic denominator in the newest generator. It
first tests coprimality by a resultant at a point modulo a prime, with `α` at a root of `p`, and
takes the gcd over `K n` only when the test fails.

### The recursion

The proof follows Risch (1969): one induction on the height covers integration and the parametric
equation together. A `Level` holds three solvers.

* `integrate f` integrates.
* `solve f gs` describes every solution of `y′ + f y = Σⱼ cⱼ gⱼ` with constants `cⱼ`: a basis, and
  linear equations over the constants.
* `logRelations p` finds the integers `λⱼ` that make `b + Σⱼ λⱼ wⱼ` a logarithmic derivative, when
  there is exactly one choice.

`Level.base` is the level of the constants, where the derivation is `0`. `Level.step` builds the
level of `F(θ)` from the level of `F`, so each algorithm is written and proved once, for any
field below. `Level.Spec` says what a level must answer, and `Tower.level_spec` proves it for every
level of an admissible tower.

| At a step | Uses from the level below |
| --- | --- |
| Hermite reduction and the logarithmic part | nothing |
| the polynomial part | `solve`, and `integrate` for the coefficient of `θ⁰` |
| `solve` | `solve`, and `logRelations` at an exponential |
| `logRelations` | `logRelations`, and `solve` at a logarithm |
| the check that `θ` adds no constants | `solve` at a logarithm, `logRelations` at an exponential |

An elementary answer is differentiated and compared with the integrand before it is returned. So
soundness assumes nothing of the levels below, and only completeness needs their specifications.

### Constants

The algorithms need three things from the constants: whether a linear system over them has a
solution, the rational relations among them, and the natural roots of a polynomial over them. All
three are read off the representation. `constRows` writes `Σⱼ cⱼ aⱼ = 0` as equations over the
constants, one for each coefficient, and `ratRows` goes on down to equations over `ℚ`. No
factorization is needed.

## Conventions

* Programs work on plain data, with no proof argument; only the class `Alpha p` is a proposition.
  The few definitions that need a proof, such as the quotient `K n`, are in `Proofs/`.
* Programs are total, by structural recursion or fuel.
* Hex computes and Mathlib proves. Facts about Hex's data come through its correspondences with
  Mathlib's `Polynomial` and `MvPolynomial`.
* A definition whose body is a choice of implementation is `@[no_expose]`, such as `K.lift`,
  `K.der` and `evalGen`. Other files use its laws.
* Lean's module system: `module`, `public import`, `@[expose] public section`.
* No `sorry`, `axiom`, `native_decide` or `set_option`, and no warnings.
* Lines of at most 100 characters. Every definition and main theorem has a docstring.
* Sections declare only the variables that their theorems use.
* Tests are small, one case per run, with a hard time limit. Benchmark answers are checked exactly
  by differentiating.
