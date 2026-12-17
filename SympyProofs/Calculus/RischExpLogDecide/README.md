# RischExpLogDecide

Given an exp-log expression `e` in a real variable `x` and a rational point `x₀`,
`rischexplog-decide` decides whether `e` has an elementary antiderivative on the interval around
`x₀`, or shows that `e` is not regular at `x₀`. It is a frontend of
[`RischExpLog`](../RischExpLog/README.md): it parses the input, decides every constant exactly,
builds a tower of exponentials and logarithms, and runs the core's verified integration in it.

```
$ .lake/build/bin/rischexplog-decide 'exp(x**2*log(x**2) - 2*x**2*log(x))' --at -1
rewrite: log(x) = (((1/2) * log(x**(2))) + log((-1)))
...
atom: log((-1))
...
nonelementary
```

Constants and branches can change the answer. `exp(x² log 2 − x² log(4)/2)` is just `1`, because
`log 4 = 2 log 2`. And `exp(x² log(x²) − 2x² log x)` is `1` for `x > 0` but `exp(−2πi x²)` for
`x < 0`, since there `log(x²) = 2 log x − 2πi`. So relations among constants are found by exact
checks, and branches are fixed by certified enclosures at `x₀`. No answer has a free constant or
an assumed atom.

It imports `RischExpLog/` only.

## What is proved

The answer is `elementary A`, `nonelementary`, `not regular`, or a refusal with a reason. Nothing
is claimed about refusals. Write `F` for the field of the last tower over an algebraically closed
`k` that contains the constants, `[e] ∈ F` for the integrand in it, and `I₀` for the interval
around `x₀` on which the integrand and every rewrite stay regular.

* `decide_sound`: after `elementary A`, the symbolic derivative of `A` is `[e]`. For functions,
  `decide_sound_val`: with `SchanuelConjecture`, the value of `A`, with principal logarithms, is
  an antiderivative of `e` on every open subinterval of `I₀` where `A` is regular.
* `decide_complete`: after `nonelementary`, no elementary term has the symbolic derivative `[e]`
  in any differential field over `F` with no new constants. `decide_iff` puts the two together.
* `decide_complete_functions`: with `SchanuelConjecture`, after `nonelementary`, no elementary
  term, with any choice of branches, denotes an antiderivative of `e` on any nonempty open subset
  of `I₀`.
* `decide_notRegular`: with `SchanuelConjecture`, after `not regular`, `e` is not regular at
  `x₀`. `decide_notRegular_zero`: after `not regular` at a zero, without it.

Schanuel's conjecture makes the constant atoms, such as `π` or `log 2`, algebraically
independent at their values. The theorems about values need it three times: a check of
regularity at `x₀` that the enclosures leave open is decided in the constant field, whether an
argument of a logarithm is real near `x₀` is decided in a tower, and the last tower is mapped into
functions near a point of `I₀`. The theorems about `F` and `decide_notRegular_zero` do not use
it.
`SchanuelConjecture` is a statement in `Prop`, worded as in OpenAI's `schanuel`, and the theorems
take it as a hypothesis.

The parser is not covered by any theorem: it defines what the input means.

## Input

SymPy's `str` syntax:

```
c ::= q | I | pi | E | c + c | c - c | c*c | c/c | c**c | sqrt(c) | exp(c) | log(c)
f ::= x | c | f + f | f - f | f*f | f/f | f**g | sqrt(f) | exp(f) | log(f)
    | sin | cos | tan | cot | sec | csc | sinh | cosh | tanh | coth | sech | csch (f)
    | atan | acot | atanh | acoth | asin | acos | asinh | acosh (f)
```

The parser writes everything in `x`, rationals, `I`, `π`, `+`, `*`, `−`, `⁻¹`, integer powers,
`exp` and `log`. `E` is `exp 1`, `sqrt(f)` is `f**(1/2)`, and `f**g` is `exp(g log f)` unless `g`
has an integer value. The named functions take their exp/log forms, as SymPy's `rewrite(exp)`
gives them, for example `sin f = (exp(I f) − exp(−I f)) / (2I)`. Floats and other names are parse
errors.

Values are complex, with `Complex.exp` and the principal `Complex.log`. `e` is regular at `x` when
no divisor vanishes there and every `log a` has the derivative `a′/a`, that is, `a(x)` lies off
`(−∞, 0]`, or `a` is real and negative near `x`.

## How it decides

**The point.** `x₀` is given, and its regularity is decided one check at a time: each divisor and
base of a negative power is nonzero at `x₀`, and each argument of a logarithm lies off `(−∞, 0]`
there or is real and negative near `x₀`. A check is first tried with boxes in `ℂ`, rounded outward:
`exp` by Taylor series, `log` from `|z|` and the argument, `π` by Machin's formula. Each question is
asked again at higher precision until the boxes settle it, up to fuel.

The endpoints of a box are floating-point numbers `m · 2ᵉ` with integers `m` and `e` of any size, or
infinite. So `exp(-exp(8))` keeps its leading bits, the exponent of `exp(exp(exp(5)))` is a number
of 215 bits, and `exp(exp(exp(exp(5))))`, whose exponent could not be written, is still known to be
positive and large. Every expression has a box, at worst all of `ℂ`.

When the boxes leave a check open, the decider puts `x₀` in for `x` and decides the constant exactly
with the constants pass below. A zero answers `not regular`: `1/log(x)` at `1`, `log(x**2 - 1)` at
`−1`, and `1/(log(-x) - log(x) - log(-1))` at `2`, where the divisor is `(log 2 + iπ) − log 2 − iπ`.
A nonzero element of the constant field has a nonzero value, by Schanuel's conjecture, so a divisor
or a base passes its check. An argument of a logarithm that is not `0` but that the boxes do not
place is not decided, and the decider tries 64, 512 and 4096 bits before it refuses.

**The cut.** An argument `a` of a logarithm that is negative at `x₀` must be real near `x₀`. The
decider writes the conjugate `ā` as an expression: `I` becomes `−I`, and `log b` becomes
`log b − 2 log(−1)` when `b` is negative at `x₀`. Then `a − ā` is `0` near `x₀` exactly when
`a` is real there. It is decided regular at `x₀` and its tower is built, and in the last tower
its integrand is `0` exactly when `a − ā` is `0` near `x₀`. The checks of `a − ā` use the same
test, at most three deep. So `log(-1 + (log(-x) - log(x) - log(-1))*(x - 1))` at `1` is regular,
since its argument is `−1` for `x > 0`, and `log(-1 + log(-1)*(x - 1))` at `1` is not: the answer
is `not regular` with the argument on the cut.

**Constants.** The constant field is `ℚ(γ₁, …, γₘ)(α)`, with the atoms `γᵢ` as indeterminates, and
one `α` that is algebraic over them when the integrand has algebraic constants.

The algebraic numbers are `I` and radicals `a^q` of algebraic numbers `a`, such as `√2`, `7^(1/3)`,
`cos(π/5)` or `√(3 + 2√2)`. They come first. Radicals of rationals are first written over pairwise
coprime bases, so `√6 √8` becomes `√3 (√2)⁴`. When more than one is left,
[Hex](https://github.com/leanprover/hex) finds a primitive element of their field, and each becomes
a polynomial in `α`. So `√2 √3 − √6` and `√(3 + 2√2) − 1 − √2` are `0` in the constant field.

The candidates for atoms are `π`, and the other `exp c` and `log c` for constants `c`, innermost
first. Each is checked against the atoms before it:

* `exp c` is a new atom when `c` is not a rational combination of the earlier exponents and
  logarithms;
* `log c` is a new atom when no power of `c` is a rational times a product of powers of the
  earlier exponentials and the arguments of the earlier logarithms;
* the logarithm of a rational is written over the bases of the earlier atoms `log b`, which are
  pairwise coprime naturals: `log q = Σ k_b log b + log n − log d`, with the rests `n` and `d`
  coprime to the bases, and `log(−1) = iπ` for the sign. A rest that shares a factor `g` with a
  base `b` splits that atom as `log g + log(b/g)` instead. Nothing is factored: `log 12` stays an
  atom until `log 2` or `log 3` appears.

A candidate that fails its check gives a law, checked exactly, such as `log 4 = 2 log 2` or
`exp(2π) = exp(π)²`. The law rewrites the integrand and the pass starts again. Where a law needs a
branch, as in `log((iπ)³) = 3 log(iπ) − 2 log(−1)`, the multiple of `2πi` is read from an
enclosure. A fractional power of an algebraic number, as in `exp(log(2)/2)`, is a radical and joins
`α`. The logarithm of an algebraic number with a rational power comes from that power:
`(1 + I)⁸ = 16` gives `log(1 + I) = (log 16 + 2 log(−1))/8`. Beside a constant that is not real by
its form, such as `I` or `log(−1)`, `π` is `−I log(−1)`.

A radical `a^(1/n)` of any other constant, such as `√π`, `√(π³ + 1)` or `√(1 + √π)`, is a candidate
too, and joins `α`. With `β = a^(1/n)` and `b` the denominator of `a`, the new algebraic constant
is `b β + k α` for a small integer `k`, and its polynomial comes from the subresultants of `p` and
`tⁿ − bⁿ a`. It is accepted when it is irreducible with integers put in for the `γᵢ`. Radicals of
one constant are first written in one, so `√π` is the square of `π^(1/4)` beside it. A radical that
is not independent of the others gives laws:

* the radicands that are free of `α` are split into squarefree and pairwise coprime polynomials in
  the atoms, as in `√(π² + π) = √π √(π + 1)` and `√(π²) = π`;
* when nothing splits, a multiplicative relation between the radicands is used, as in
  `√(4 + 4√π) = 2√(1 + √π)`.

The sign, or the root of unity, of such a law is read from an enclosure.

The checks of the atoms are complete. With Schanuel's conjecture, atoms that pass them are
algebraically independent. The radicals do not matter for this, since they are algebraic over the
atoms. Each atom has a logarithm `z`: `c` for `exp c`, `log c` itself for a logarithm, and `iπ` for
`π`. By induction the `z` stay linearly independent over `ℚ`, and Schanuel's conjecture then gives
the transcendence degree. The logarithms of naturals and `iπ` are told apart by their imaginary
parts, and coprime naturals by the `p`-adic valuation at a prime factor of one of them.

**The tower.** The exponentials and logarithms in `x`, innermost first, become generators, each
added only after the core checks that it brings no new constant. A generator that fails is related
to those below it by the structure theorem, and the relation rewrites the integrand:

* a dependent logarithm is `log a = Σⱼ cⱼ ηⱼ + κ`, with the constant `κ` read at `x₀` from an
  enclosure. This is where the two answers for `exp(x² log(x²) − 2x² log x)` come from;
* a dependent exponential is `exp u = e^κ Πⱼ θⱼ^{cⱼ}`, with fractional exponents handled by a
  lattice basis;
* in a dependent exponential, a logarithm `log a` with a fractional coefficient gives a radical
  of `a`. It is factored in the tower and taken out when it can be: `√(x²)` is `x` from `x₀ = 1`
  and `−x` from `x₀ = −1`.

Every tower built is admissible, so the core's integration is sound and complete in it, and every
answer is checked again by differentiating in the tower.

**What is refused.**

* Logarithms of algebraic numbers with no rational power, such as `log(1 + √2)` and `log(2 + I)`.
* Dependent radicals with neither kind of law: a radicand that is a power only with another radical
  in it, as in `√((1 + √π)²)`. And radicals whose polynomial is not irreducible at any of the
  integers tried.
* Algebraic constants whose radicals have indices with a product above 16. Below that, finding the
  field can still take longer than the deadline: `√2`, `√3` and `√5` together take 0.7 s, and degree
  12 takes 1 to 8 s.
* Radicals that do not come out of the tower, such as `√x`, and so `asin`, `acos`, `asinh` and
  `acosh` unless the square root is a perfect square.
* Points that are neither decided regular nor shown not regular: a check whose constant the
  constants pass refuses, and an argument on the cut whose conjugate test does not end in a tower.
* A branch or sign the enclosures do not settle, and exhausted fuel.

## How the proofs go

**Elementary terms.** Theorems speak of terms

```
G ::= x | c | G + G | G * G | −G | G⁻¹ | exp G | log G | root(G₀, …, G_d)
```

with constants `c ∈ k`. `root(G₀, …, G_d)` is a root of `G₀ + G₁ r + ⋯ + G_d rᵈ`, so the terms
cover every algebraic function, every power and every trigonometric function and its inverse.
`Elem.deriv` is the symbolic derivative. A term gets values in a differential field `E` over `F`
from a valuation of its exponentials, logarithms and roots, one value per subterm. An exponential
is fixed only up to a constant factor and a logarithm up to a constant, which is the algebraic form
of a choice of branch. One value per subterm matters: if the two `exp x` in the derivative of
`exp(x) log(x)` could take the values `eˣ` and `2eˣ`, the derivative would be `eˣ(log x + 2/x)`,
which has no elementary integral.

**Soundness.** The answer `A` is read back as a term, and its exponentials and logarithms take the
values of the generators they match. Its new logarithms are adjoined to `F`, which adds no
constants. Under that valuation, the check in the tower says that the symbolic derivative of `A`
is `[e]`. For functions, the coefficients and roots in `A` are constants of the tower, so they are
constant on each interval where `A` is regular, and the derivative of the value of `A` is the
value of `e`.

**Completeness in fields.** The values of the subterms of a term, adjoined innermost first, form an
elementary extension of `F` in the core's sense, adding no constants. So an elementary integral as
a term is an elementary integral for the core, and the core's completeness excludes it after
`nonelementary`.

**Completeness for functions.** Two steps take this to an arbitrary antiderivative with arbitrary
branches.

* `interp_val`: on `I₀`, `[e]` has the values of `e`. A rule's constant `κ` has derivative `0` on
  `I₀`, so it keeps the value it had at `x₀`, where the enclosure fixed it.
* Germs: for `y ∈ I₀`, `𝓜 y` is the field of germs at `y` of functions meromorphic at `y`, with
  `d/dx` and constants `ℂ`. Once the atoms are independent, the last tower maps into `𝓜 y`. Each
  generator's germ is transcendental over the field below, because otherwise its minimal
  polynomial would give the tower a new constant, which admissibility excludes. A term that
  denotes an antiderivative on an open set around `y` gives a valid valuation in `𝓜 y`, so it
  would be an elementary integral there, which `decide_complete` excludes.

**Regular.** A check that the boxes settle holds by the enclosures. For one they leave open, the
constant at `x₀` is regular everywhere, and the constants pass keeps its value. With Schanuel's
conjecture the atoms of the pass are algebraically independent at their values, so evaluation at
them embeds the constant field in `ℂ`, and the image of a nonzero element is nonzero.

**Real near `x₀`.** Where a check holds, the conjugate the decider writes has the conjugate
values near `x₀`; at a logarithm on the cut, `log b̄ = log b − 2πi` for `b` negative. For `a − ā`
decided regular at `x₀`, the integrand of its last tower has its values on a neighborhood of
`x₀`. So `0` in the tower gives `0` near `x₀`. The other way, as in completeness for functions,
the last tower maps into `𝓜 x₀`, injectively, with the integrand going to the germ of `a − ā`.
By induction on the depth, the test is right (`realNear_ok`).

**Not regular.** At a regular point, the divisor, base of a negative power or argument of a
logarithm where a check fails is regular and nonzero, and with `x₀` put in for `x` it is a
constant that is regular everywhere. The constants pass keeps the values of a regular constant,
and `0` in the constant field has the value `0`, so the zero found contradicts regularity. No
conjecture is needed for a zero. An argument on the cut is negative at `x₀` and, by the test
above, not real near `x₀`, so its logarithm is not regular there.

## Layout

`Programs/` holds what is computed, and `Proofs/` holds why it is correct. Each file begins with
a description of its mathematics.

| Program | Contents | Proofs |
| --- | --- | --- |
| [`Expr`](Programs/Expr.lean) | expressions, their evaluation in a field, rewriting, subexpressions | [`Expr`](Proofs/Expr.lean): values, regular points and derivatives |
| [`Parser`](Programs/Parser.lean) | SymPy's syntax | none |
| [`BigFloat`](Programs/BigFloat.lean) | binary floating-point numbers with integers of any size, rounded down | [`BigFloat`](Proofs/BigFloat.lean) |
| [`Interval`](Programs/Interval.lean) | boxes in `ℂ` with `exp`, `log`, `arg` and `π`, and refinement | [`Interval`](Proofs/Interval.lean) |
| [`Algebraic`](Programs/Algebraic.lean) | algebraic numbers and their number fields, by Hex | [`Algebraic`](Proofs/Algebraic.lean) |
| [`Rational`](Programs/Rational.lean) | rationals over pairwise coprime bases, and their logarithms | [`Rational`](Proofs/Rational.lean) |
| [`Keys`](Programs/Keys.lean) | `I` and the radicals of algebraic numbers, written in one | [`Keys`](Proofs/Keys.lean) |
| [`Field`](Programs/Field.lean) | the constant field, with new atoms and new radicals | [`Field`](Proofs/Field.lean), [`Radical`](Proofs/Radical.lean), [`Values`](Proofs/Values.lean) |
| [`Constants`](Programs/Constants.lean) | the checks of the atoms and radicals, their laws, and the constants pass | [`Constants`](Proofs/Constants.lean): the laws; [`Checks`](Proofs/Checks.lean): the checks find every relation |
| [`Point`](Programs/Point.lean) | regularity at `x₀` by boxes and exact zero tests, the conjugate, and `κ` at `x₀` | [`Point`](Proofs/Point.lean) |
| [`Tower`](Programs/Tower.lean) | generators, their rules, factorization in the tower, and building the tower | [`Tower`](Proofs/Tower.lean), [`Rules`](Proofs/Rules.lean), [`ToExpr`](Proofs/ToExpr.lean) |
| [`Decide`](Programs/Decide.lean) | `decide`, and realness near `x₀` | [`Attempts`](Proofs/Attempts.lean), [`Main`](Proofs/Main.lean) |
| [`Report`](Programs/Report.lean) | what the executable prints | none |

The rest of `Proofs/` is mathematics with no program:

* [`Elem`](Proofs/Elem.lean), [`Elementary`](Proofs/Elementary.lean),
  [`Terms`](Proofs/Terms.lean) and [`Answers`](Proofs/Answers.lean): elementary terms, the
  extensions they generate, and the integrand and the answer as terms and as functions.
* [`Schanuel`](Proofs/Schanuel.lean), [`MulRel`](Proofs/MulRel.lean),
  [`Atoms`](Proofs/Atoms.lean) and [`Independence`](Proofs/Independence.lean):
  `SchanuelConjecture`, and the independence of the atoms.
* [`Germs`](Proofs/Germs.lean), [`Denotes`](Proofs/Denotes.lean) and
  [`GermMap`](Proofs/GermMap.lean): the field `𝓜 y`, what a term denotes, and the tower in `𝓜 y`.

`Bench/` holds the executable `rischexplog-decide`, `suite.py` and `known.txt`.

## Design

* **One evaluator.** `Expr.evalBy` evaluates an expression in a field from the values of its
  leaves. The rational value, the coordinates in a number field, the elements of the constant field
  and those of a tower are instances, and `Expr.evalBy_rec` is the one induction behind their
  theorems.
* **One rewriter.** `Expr.replace` does all rewriting: by laws of constants, by rules of the
  tower, and `x₀` for `x`.
* **One list of subexpressions.** The keys, the candidates for atoms and the generators of a tower
  are filters of `Expr.subs` and `Expr.nodes`, innermost first.
* **A failed check is a law.** A constant or a generator that depends on the ones before it gives
  laws that rewrite the integrand, and the pass starts again. Each kind of law has one theorem,
  that its sides have the same value and its right side is regular.

## Benchmark

```
lake build rischexplog-decide
B=SympyProofs/Calculus/RischExpLogDecide/Bench
python3 $B/suite.py hebisch.jsonl --jobs 4 --all-elementary
python3 $B/suite.py $B/known.txt
```

The executable takes an integrand and `--at q`. It prints the rewrites, the atoms, the generators
and the answer, ending with `elementary`, `nonelementary`, `wrong derivative`, `not regular` with
the zero or the argument on the cut, or `refused` with the reason. `suite.py` runs one process per
case with deadlines of 1 s to build the tower, 1 s to integrate and 10 s to check, prints a JSON
line per case, and prints the totals at the end. A case without a point, as in the Hebisch suite, is
tried at `1, 2, 1/2, 3, 1/3, −1, −2, −1/2, −3, −1/3` in turn, or at the points of `--at`, moving on
after `not regular` or a refusal for the point.

The Hebisch suite, `data/hebisch/hebisch.jsonl` in
[`sympy/integration-test-suites`](https://github.com/sympy/integration-test-suites), has 10,335
integrands, all with elementary antiderivatives, so any `nonelementary` there is a bug. With 4
jobs it takes 2 to 3 ms per case at the median to build the tower and integrate, after about 30 ms
to start the process:

| Result | Cases |
| --- | --- |
| elementary | 10,311 |
| refused: radical of `x` | 14 |
| refused: other radical | 10 |
| nonelementary, or wrong derivative | 0 |

`known.txt` holds integrands with known answers at given points: classical ones such as `exp(x**2)`,
`x**x` and `sin(x)/x`, the examples above whose answers depend on the constants or on the point,
points that are not regular, logarithms on the cut, and integrands with `I`, with radicals of
rationals and with radicals of other constants. Every answer agrees with the known one.

Algebraic constants cost time. A fifth of the Hebisch cases, with a factor `1 + I`, take 1.8 times
as long in total, and all are decided as without it. Of 940 cases, 913 are decided within 3 seconds
with `√2 x` for `x`, 904 with `√π x`, and 844 with `x + 2^(1/3)`.

## Conventions

Those of [the core](../RischExpLog/README.md#conventions): the module system; no `sorry`,
`axiom`, `native_decide` or `set_option`; no warnings; programs on plain data with propositions
only in theorems; small tests with a hard time limit; modules built by name.
