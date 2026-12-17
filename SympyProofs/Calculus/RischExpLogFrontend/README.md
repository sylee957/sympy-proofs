# RischExpLogFrontend

The frontend and benchmark driver of [`RischExpLog`](../RischExpLog/README.md). An integrand in
SymPy's syntax is read, its constants pick the constant field, and the verified integrator over
that field runs in the tower of its exponentials and logarithms.

* **What is verified.** Every tower that the frontend builds is admissible, since each step is added
  only after its check, so an elementary answer is a Liouville form and after `nonelementary` there
  is no antiderivative in an elementary extension (`Tower/Proof.lean`, `Driver/Proof.lean`). Each
  answer is also checked by differentiating it in the tower. The constants pass keeps the values of
  the integrand, with principal branches, and its regular points (`Atoms/Proof.lean`), and the laws
  of a dependent constant hold where the integrand is regular (`Constants/Proof.lean`). In its tower
  the integrand has its values where it is regular, and where the generators are regular the
  derivation of the tower is the derivative of values (`Semantics/Proof.lean`). The rules of a
  dependent generator keep values: on an open interval where the integrand is regular, and the
  constants `e^κ` of its rules are, the rewritten integrand has its values at constant values of the
  new free constants (`Rules/Proof.lean`, `Driver/Proof.lean`). An answer, its log terms over the
  roots in `ℂ`, has where it is regular the value of its check as the derivative of its value
  (`Semantics/Proof.lean`). Together, by [Soundness](#soundness-with-principal-branches)
  (`runCase_sound`, `Driver/Proof.lean`): a verified answer is an antiderivative of the input, with
  principal branches, on every open interval where both are regular and so are the constants `e^κ`
  of the rewrites, at the values of the free constants that the rewrites define, with no
  independence of the atoms assumed. A `nonelementary` is reported over atoms that pass their
  checks, the free constants of the rewrites among them with `exp(d cₖ) = λ` at their values, and
  at most one algebraic constant `α`, at a root of its minimal polynomial; Schanuel's conjecture
  gives the algebraic independence of the values of the atoms other than `α` over the algebraic
  numbers (`runCase_nonelementary`, `Grades/Proof.lean`).
* **What is not.** That `nonelementary` in the tower means no elementary antiderivative of the
  actual integrand, which needs Liouville's theorem for functions on an interval; the parser,
  which defines the input; and the printing of `integralCase`, which calls the functions of
  `runCase` phase by phase.

## Design

* **Expressions.** `x`, natural numbers, `I`, `pi` and `E`, `+ - * /`, `**` with a constant
  rational exponent, and `exp` and `log` (or `ln`). A fractional power is the principal power
  `a ** q = exp(q log a)`, as in SymPy. The parser is total on fuel and rejects other names,
  floating-point numbers and other exponents with a reason.
* **Atoms.** The constants beyond `ℚ` become atoms. These are `e^{1/L}` for the exponentials of
  rational numbers, with `L` their common denominator from a first pass, and `exp q` for a
  rational `q` whose denominator does not divide `L`; `log p` for the primes of a rational
  logarithm, and `iπ = log(−1)` for a negative one; in a product, `Iᵃ πᵇ` as `iᵃ⁻ᵇ (iπ)ᵇ`, with
  `π` an atom when `I` does not occur; and `exp c` and `log c` for the other constants `c`. The
  integrator treats the atoms as indeterminates, and the
  [grade](#independence-of-the-constants) of their independence over `ℚ` says what makes them so.
  A remaining `I` is an atom too, and the algebraic constant of the
  [integrator](../RischExpLog/README.md#algebraic-constants-over-ℤ): see below.
* **Radicals.** A radical `β^q = exp(q log β)` of a positive rational is `r αᵏ`, with `r`
  rational and `α = d c^{1/Q}` one atom for all the radicals of the integrand: their one base
  `c > 1`, not a perfect power, with denominator `d`, and `Q` the common denominator of their
  exponents in `c`, from a first pass. Each is checked by its `N`-th power in `ℚ`, for
  `N = Q den q`. A rational radical, such as `4**(1/2)`, is that rational; radicals of several
  bases are out of scope.
* **Laws of constants.** Before atoms are taken, a summand `k log b` of the argument of the
  exponential of a constant, for an integer `k`, is taken out as `bᵏ`, and a factor `(exp b)ᵏ`
  of the argument of a logarithm as `k b`, for a `b` that is real by its syntax, since
  `log (exp b) = b` needs `−π < Im b ≤ π`. So no atom is the exponential of a multiple of a
  logarithm or the logarithm of the exponential of a real constant; the other summands or
  factors stay in one atom.
  Any other exponential of fractional multiples of logarithms alone, an algebraic number, is out
  of scope.
* **The constant field.** The verified integrator runs over `ℚ(γ₁, …, γₘ)` for `m` atoms, as
  indeterminates, which is `ℚ` for `m = 0`: the constants `K m`, with the `γᵢ` its variables.
  `transcendental_complete` is its completeness, with any algebraic constant `α`, and over
  `ℚ(i)` `Tower.integrate_complete_gaussian`. The towers, their values, the rules and the
  constants written in the atoms hold for any algebraic constant `α`, a root of `p` and the last
  variable of the constants (`AlphaFits`), with values at the points that send `α` to a root of
  `p` in `ℂ` (`AlphaAt`); a constant of `K 1 = ℚ(α)` is written by its coordinates in `α`. Each
  attempt takes its first algebraic atom as `α` (`alphaEnd`): `I` with `p = t² + 1` (`iPoly`, the
  fourth cyclotomic polynomial), or the radical `d c^{1/Q}` with `p = t^Q − n d^{Q−1}`, for
  `c = n / d`, checked irreducible by `alphaCheck`; with no algebraic atom, `p = 0`. Only in the
  tower of the integrand, `α` swaps places with the last atom (`atomVar`), so that it is the
  last variable; the integrator then runs over `ℚ(γ₁, …, γₘ₋₁)(α)`. A first algebraic atom that
  cannot be `α` stops the case out of scope. The constant tower takes the algebraic atoms as
  indeterminates, which keeps its checks sound. The [grades](#independence-of-the-constants) leave
  `α` out; another algebraic atom has no grade, so a `nonelementary` with one is rejected.

* **The tower.** The generators are the exponentials and logarithms in `x`, innermost first.
  Each is added after the check of its step from the level below.
* **Dependent generators.** A generator that fails its check is related to those below by the
  structure theorem: its logarithmic derivative is `Σⱼ cⱼ wⱼ` over theirs, with rational `cⱼ`,
  solved over `ℚ` from the rational rows of the constant system, since the `wⱼ` can be
  dependent over the constants. Then `exp u = e^κ Πⱼ θⱼ^{cⱼ}`, with the constant `κ` read in
  `C`, which checks the relation; a `κ` that is not rational is written in the atoms, from the
  canonical numerator and denominator of `split`, and taken as an atom `exp κ` by the laws
  above. And `log a = Σⱼ cⱼ ηⱼ + cₖ`, with the relation checked in `K` and a free constant `cₖ`
  new to the integrand, its rules and the earlier rewrites, so that each keeps its definition.
  The integrand is rewritten and the case starts again, at most 16 times with the laws of
  [dependent constants](#independence-of-the-constants).
* **Fractional coefficients.** The exponentials below with fractional exponents are replaced by
  a basis of the lattice that their arguments and `u` generate, from an echelon form over `ℤ`,
  with coordinates in the basis checked by multiplying back; with one of them, it is a root of
  the generator. So `exp(x² − 3x)`, `exp(27x²)` and `exp(x)` become `exp(x)` and
  `exp(x² − 3x)`. A logarithm with one fractional coefficient `±1/d`, on a logarithm below,
  replaces that one with integer coefficients: `log x` after `log(⅔x²)` makes
  `log(⅔x²) = 2 log x + c₀`.
* **Branches.** `exp u = e^κ Πⱼ θⱼ^{cⱼ}` holds as functions where `e^κ`, written in the atoms,
  is regular, which it is unless the atoms are dependent. `log a − Σⱼ cⱼ ηⱼ` has derivative
  `0`, but with principal branches it is `(log λ + 2πik)/d`, for a constant `λ` and an integer
  `k` that can differ between intervals. So it is the free constant `cₖ`: a new atom, which is
  an indeterminate and not an assumption. An answer `F(x, cₖ)` for every constant `cₖ` is, with
  `cₖ` put back as `log a − Σⱼ cⱼ ηⱼ`, an antiderivative on every interval where it is defined,
  and never off by a multiple of `2πi/d`. It is undefined where the value of `cₖ` is a pole of
  `F`: `exp(x log x² − 2x log x)` becomes `exp(c₀x)`, with the answer `exp(c₀x)/c₀` and `c₀ = 0`
  for `x > 0`. And `nonelementary` with `cₖ` an indeterminate needs its value independent of the
  other constants: `exp(x² log x² − 2x² log x)` is `nonelementary` as `exp(c₀x²)`, but it is `1`
  for `x > 0`. So `cₖ` is [graded](#independence-of-the-constants) by `exp(d cₖ) = λ`, and with
  `exp(c₀) = 1` that case is rejected.
* **The answer** is checked by differentiating it in the tower.
* **The driver.** `runCase` is a pure function: the attempts (`attemptsOf`), then integration
  in the last tower and the check. It returns the lines to report, the rewrites with their free
  constants, and the end: a status with its reason, `nonelementary` in the last tower with the
  grade of its atoms, or the answer there with its check. `nonelementary` over atoms with no
  grade is rejected. The executable calls the same functions phase by
  phase, to print and time each phase. Each attempt checks that its integrand has no atom, which
  the parser never makes, and prints its atoms with their checks, the laws of a dependent
  constant, or the grade of its atoms and the generators of its tower. A rewrite of a logarithm
  prints its free constant with `λ`, which the attempts carry to the grades of the later ones.

## Layout

| Directory | `Program.lean` | `Proof.lean` |
| --- | --- | --- |
| `Expr/` | `Expr`, with the free constants `cₖ`; the parser of SymPy's syntax, with fractional powers as principal powers; rational values, printing, and the rewriting of a generator by a rule | values at a real point with the principal logarithm, and regular points; at a regular point a value has the derivative `dval`, by the rules of differentiation |
| `Atoms/` | integer multiples of logarithms taken out of the exponentials of constants, and exponentials out of their logarithms; the constants and the free constants as atoms, with `I` and `π` paired in products and rational logarithms factored; the radicals of positive rationals as `r αᵏ` in the atom of their root (`rootOf`, `radicalIn`, checked by `radicalCheck`); the constant field of the atoms | the constants pass keeps values: pairing `I` and `π` at every point, `simpConst` at every point once the integrand is regular at one, and `withAtoms` with each atom at the value of its expression, keeping regular points and the values of the generators it records, and each radical by its check (`radicalCheck_spec`, from equal `N`-th powers of positive reals); its atoms are regular where the integrand is |
| `Constants/` | in `Alpha.lean`, `t² + 1` as `iPoly`, with `Alpha iPoly` from the fourth cyclotomic polynomial, and `t^Q − A` as `rootPoly`; in `AlphaCheck.lean`, `alphaCheck`, a polynomial over `ℤ` monic and irreducible by Hex's factorization, which gives `Alpha p` (`Alpha.ofCheck`); the constant tower: the `z` of each atom, with `e^z` in the field of the earlier atoms, its check against theirs by rows over `ℚ`, and the laws of a dependent constant, checked in `K m` by multiplying back; the lines that report the atoms, the laws and the generators | the laws of a dependent constant hold where the integrand is regular, with the atoms at their values (`constLaws_holdsOn`): an exponential's as an identity of `exp`, and a logarithm's where its argument, `r` and its factors are positive |
| `Grades/` | the grade of the atoms, with the free constants last with `z = d cₖ` and `e^z = λ`, and `π` as `iπ`: Schanuel's conjecture when each passes its checks against the graded atoms before it, with its argument written in them other than `π`; else none, naming the first atom that fails and its check | `SchanuelConjecture` as a statement; it gives the algebraic independence over `ℚ` of the values of the graded atoms that pass their checks (`noGrade_spec`), where the free constants have `exp(d cₖ) = λ`: by induction over them at their values with `iπ` in place of `π`, with the checks complete (`outsideSpan_spec`, `noPowerRelation_spec`) and a relation of values a relation in `K` once the earlier atoms are independent (`Below.eq_zero`), and then at their values, as `i` is algebraic (`algebraicIndependent_of_mul`) |
| `Tower/` | the tower of an integrand over `C = K nc`, with the field `K (nc + (n + 1))` for `n + 1` generators: the generators, each step added after its check, and the evaluation of an expression in the tower; for a generator that fails its check, the rules of the structure theorem, checked: the relation of a logarithm in `K`, that of an exponential by `constValue`, and the coordinates in the lattice basis by multiplying back, with the constants that are not rational written in the atoms; `λ` of the rule of a logarithm, checked constant by `constValue` and written as a rational or in the atoms | every tower that the frontend builds is admissible, so an elementary answer is a Liouville form and after `nonelementary` there is no antiderivative in an elementary extension |
| `Semantics/` | none | values at a point of `ℂ` that sends `α` to a root of `p` (`AlphaAt`), for any `p`: of a polynomial, and of an element of `K` from any fraction with a denominator that is nonzero there; the point of a tower at `t`, with its generators at their values; `evalIn` keeps values, and where the generators are regular the derivation of the tower is the derivative of values, by the chain rule; the value of an answer over the roots in `ℂ`, and where it is regular the value of its check as its derivative, with the inverse of each `Sⱼ` modulo `Rⱼ` among the elements with a value, by the resultant |
| `Rules/` | none | the rules of a dependent generator keep values on an open interval where the generators are regular: an exponential's where its constant `e^κ` is regular, and a logarithm's with one constant, from the relation in the tower, which has `exp(d cₖ) = λ` where `λ` is regular (`buildIn_lam`); a case that stops at a dependent generator stops in a tower that the frontend builds |
| `Driver/` | `runCase`, the case as a pure function: the attempts, each finding the atoms and building the tower, and on a dependent constant or generator rewriting the integrand by its laws or rules, `rewriteWith`, with a free constant for each rewritten logarithm new to the integrand, its rules, its `λ` and the earlier rewrites, carried with its `λ` to the later grades, then integrating and checking, with the first algebraic atom, `I` or a radical, as `α` (`alphaEnd`, `towerEnd`, `towerCase`); `integralCase`, which prints it phase by phase; a constant of `K m` written in the atoms, by its coordinates in `α` at `K 1 = ℚ(α)`, with `α` moved last (`atomVar`) | the integrator over `ℚ(γ₁, …, γₘ)`, which is `ℚ` for `m = 0`, is complete in the towers that the frontend builds; a constant written in the atoms has its value where it is regular, for any `p`; the `p` of each attempt fits its atoms and has a root at the values of the constants (`AtomsAlpha`), `i` for `I` and the real root for a radical (`alphaEnd_cases`); `rewriteWith` keeps the values of the integrand on an open interval where it is regular, at values of the new free constants; soundness, `runCase_sound`, by induction over the attempts, with the laws of dependent constants holding where the integrand is regular; the grade of `nonelementary`, `runCase_nonelementary`, with `exp(d cₖ) = λ` for each free constant on the interval (`LamHolds`) |
| `Bench/` | `Integral.lean`, the executable `rischexplog-integral`; `suite.py`, the runner | none |

## Benchmark

`Bench/Integral.lean` is the executable `rischexplog-integral`. It reads one integrand in SymPy's
syntax, finds the constant field of the integrand's atoms, builds the tower,
integrates, and checks the answer by differentiating in the tower. `Bench/suite.py` starts it once
per case and enforces the deadlines: 1 s for building, 1 s for integrating, and 10 s for the
check, which is not charged to the integrator.

```
lake build rischexplog-integral
.lake/build/bin/rischexplog-integral 'x*exp(x)'
python3 SympyProofs/Calculus/RischExpLogFrontend/Bench/suite.py hebisch.jsonl --jobs 4
```

The Hebisch suite of `sympy/integration-test-suites` has 10,335 integrands, all with elementary
integrals. Compiled, with 2 jobs:

| Status | `ℚ`, no atoms | `ℚ(γ₁, …, γₘ)`, `m ≥ 1` | before the constants | Total |
| --- | --- | --- | --- | --- |
| verified | 4,658 | 5,649 | | 10,307 |
| rejected | 16 | 11 | | 27 |
| out of scope | | | 1 | 1 |
| total | 4,674 | 5,660 | 1 | 10,335 |

* No answer is wrong, and none is `nonelementary`. No integrand has `I` other than in `iπ`.
* The radicals of one rational base, as `α`, verify 1915, 6363, 7293, 9827 and 10002, building and
  integrating each in at most 20 ms. 7244, `(√3 (e^{2x})^{1/2})^{1/5} / 5`, verifies by rewriting
  `log(e^{2x})` and then `log(√3 e^{x + c0/2})`, with free constants `c0` and `c1`, `exp(c1) = √3`.
* 725 of the verified integrands had dependent generators rewritten by the structure theorem,
  326 of them a logarithm, with a free constant. In two of those answers, 5785 and 6554, the
  free constant is in a constant factor of a denominator, with poles at values that it does not
  take. Of the 331 free constants, 206 have a rational `λ` other than `±1`, 83 have `λ = ±1`, 74
  of them `1`, and 42 have a `λ` written in the atoms.
* 781 atoms, in 686 integrands, pass their checks against the earlier atoms. Three constants
  are dependent and rewritten by their laws: `log(2 log 2)` in 136 and `log(2 log 5)` in 2992,
  and in 6121 `exp(2(4 + log log(5/3)) − 4)`, by `exp(4 + 2 log log(5/3))`. The logarithms
  related across a branch, kept as atoms, are `log(−e⁵) = 5 + iπ` in 4004, `log(−e⁸) = 8 + iπ`
  in 7498, and `log(2 log 2) = log(−2 log 2) − iπ` in 8449. The exponentials related to the
  atoms before them by a fractional power, kept as atoms too, are `e^{(log 2 − 1)/2}` in 4112 and
  `e^{1 + (log 2)/2}` in 9910.
* The atoms of the last attempt other than `α` have the grade of Schanuel's conjecture in 5,516
  integrands, 3,868 of them with one atom `E`, `e^{1/L}`, `log p` or `iπ`, among them 7293 with `E`
  and `α = 3^{1/4}`, and 191 with a free constant; 4,675 have no atom, and 5 only `α`, a radical,
  with nothing to grade: 1915, 3679, 6363, 9827 and 10002. 139 have no grade, naming the first atom
  that fails and its check: a free constant whose `λ` has a power relation with the earlier `e^z`,
  81 with `λ = ±1`, such as 292, and 7 with `λ` a rational times a power of `e^{1/L}`, such as `e⁵`
  in 3107; 28 whose `λ` is not written in the atoms of the last attempt, such as `e³` in 3604; 17
  whose rational `λ` shares a prime with an earlier one, such as `9` with `log 3` in 716; the
  exponentials of a free constant, `exp(c0)` in 1871, `exp(c0 − 5)` in 6785 and `exp(−c0)` in 3948,
  whose argument holds a later atom; and the three logarithms related across a branch. Only 3948 is
  `nonelementary` in its last tower, and it is rejected, as its atoms have no grade; so no verdict
  carries a grade.
* A verified case takes a median of 2 ms to build and integrate, 9 ms at the 90th percentile
  and 40 ms at the 99th.
* Multiplied by `1 + i`, the 4,658 integrands that verify over `ℚ` verify over `ℚ(i)` but for
  5478, which times out integrating: building and integrating take a median of 5 ms against 2 ms
  over `ℚ`, and 74 ms against 36 ms at the 99th percentile, with six jobs for each at the same
  time.
* The one out of scope, 4200, has radicals of two bases, `√3 √2`. Of the 27 rejected, 26 relate a
  generator to those below through a fractional multiple of a logarithm, a radical of a function,
  15 of them written as fractional powers; and 3948, with `(e^{x/2}/x²)^{1/2}`, is
  `nonelementary` over atoms with no grade.

## Soundness with principal branches

The theorem of stages 30 to 36, `runCase_sound`: every verified answer is an antiderivative of
the input, with principal branches, on every interval where both are defined.

* **Values.** `Expr.val ρ e x` is the value at a real `x`, in `ℂ`, with `Complex.exp`, the
  principal `Complex.log`, `I` and `π`, and `ρ` the values of the atoms and the free constants.
  An atom has the value of its expression, `Atom.toExpr`.
* **Regular points.** `e` is regular at `x` when each divisor and each base of a negative power
  is nonzero at `x`, and each `log a` has the derivative `a′ / a` along the real line: `a(x)` is
  in the slit plane `ℂ ∖ (−∞, 0]`, or `a` is real and negative near `x`. So `log x` is regular
  at every `x ≠ 0`, with the value `log |x| + iπ` for `x < 0`. Regularity excludes the values
  that Lean gives to `z / 0` and `log 0`.
* **Values in a tower.** An element of `K` has a value at `x` when one of its fractions has a
  denominator that is nonzero there, with `x`, the generators and the constants at their values;
  any two such fractions give the same value. With `I` among the atoms, `α` is `I` and has the
  value `i`, a root of `t² + 1`. Where the generators are regular, the derivation of
  the tower is the derivative of values, from `(exp u)′ = u′ exp u` and `(log a)′ = a′ / a`.
* **Rules.** An exp rule is an identity of `K`, `u = κ + Σⱼ cⱼ ηⱼ`, and so of values where
  `e^κ`, written in the atoms, is regular. A log rule `log a = r + cₖ` has `(log a − r)′ = 0`,
  checked in `K`, so on an open interval where the integrand is regular `log a − r` is one
  constant `c₀ₖ`, and the rewritten integrand at `cₖ = c₀ₖ` has the values of the integrand.
* **Laws of constants.** A law of a dependent constant holds wherever the integrand is regular,
  with no free constant: `exp z = exp(q₀ + Σᵢ qᵢ zᵢ) Πᵢ (e^{zᵢ})^{qᵢ}` from the relation of the
  `z` in `K m`, with the terms of logarithms in the first factor, and
  `log c = (log r + Σᵢ kᵢ zᵢ) / M` from `c^M = r Πᵢ (e^{zᵢ})^{kᵢ}` with each factor positive.
* **Answers.** The value of `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` at `x` is that of `v` plus the sums
  over the roots of `Rⱼ` in `ℂ`, with multiplicity. Where `v` and the coefficients have values
  and each `log Sⱼ(α)` is regular, its derivative is the value of `Elementary.deriv`. The elements
  with a value form a local ring; the resultant of `Rⱼ` and `Sⱼ` has a nonzero value there, so
  `Sⱼ` has an inverse modulo `Rⱼ` with a value; and for `P` monic of degree `m` and a polynomial
  `h`, `coeff_{m−1}(h P′ mod P) = Σ_{P(α) = 0} h(α)`, since `P′ = Σ_α P / (z − α)` and
  `h P / (z − α) ≡ h(α) P / (z − α) mod P`.
* **The theorem.** When the frontend reports `verified`, take an open interval where the input
  `e` is regular, with the atoms and any free constants of `e` at given values. The free
  constants of the rewrites have values there, found one rewrite at a time: the rewrites up to
  any one hold on the interval when the constants `e^κ` of their exp rules are regular at a
  point of it, so each `cₖ` is `log aₖ − rₖ` there. When all of them are, on every open interval
  inside it where the answer `G` at those values is regular, `G′ = e`. No independence of the
  atoms is assumed: dependent atoms can only make `G` or an `e^κ` undefined.
* **Not covered.** `nonelementary`, whose grade is in
  [Independence of the constants](#independence-of-the-constants); and the parser, which defines
  the input.

## Independence of the constants

The constant tower, the free constants and the grade are stages 36 to 39. `nonelementary` is
decided in a tower whose constants are indeterminates, so it speaks of the actual integrand only
when the actual constants satisfy no other relation. The frontend uses every relation it can see,
grades the independence it relies on by Schanuel's conjecture, and prints both.

* **The constant tower.** Each atom has a `z` with `e^z` in the field of the earlier atoms: the
  argument of an exponential, a logarithm itself, `1/L` for `e^{1/L}`, and `iπ` itself, with
  `e^{iπ} = −1`; `π` and the free constants have none. Each atom is checked against the earlier
  ones, as a generator is against those below, in `K m` with the atoms as variables. The `z` of an
  exponential lies outside the `ℚ`-span of `1` and the earlier `z`, by rows over `ℚ`. The argument
  `c` of a logarithm has no relation `c^M = r Πᵢ (e^{zᵢ})^{kᵢ}` with a rational `r`, by rows over
  `ℚ` of the partial logarithmic derivatives in the atoms, which vanish exactly on `ℚ`. A relation,
  checked by multiplying back, rewrites the first dependent constant by laws that keep values, and
  the case starts again: `exp(π) = exp(π/2)²`, `log π = log(π²) / 2`, `log π = log(2π) + log(1/2)`.
  Fractional multiples of the `z` of exponentials take a lattice basis, as for a dependent
  generator: `exp(2π)` before `exp(π)` gives `exp(2π) = exp(π)²`, with `exp(π)` as `exp(2π / 2)`. A
  law of a logarithm needs `c`, `r` and its factors positive by their syntax, since only then is the
  logarithm of a product the sum of the logarithms; otherwise the atom is kept, as related across a
  branch, as is an exponential related by a fractional multiple of a logarithm, a
  [radical](#radicals).
* **The grade.** Schanuel's conjecture is the one grade. The atoms other than `α`, with the free
  constants last, each pass their checks against the graded atoms before it: its argument is written
  in them, other than `π`; the `z` of an exponential lies outside the `ℚ`-span of their `z`; no
  power of its `e^z`, or of the argument of a logarithm, is a rational times integer powers of their
  `e^z`; the primes of the rational `e^z`, `p` for `log p` and a rational `λ`, are coprime; and `iπ`
  occurs once. Then the `z` are linearly independent over `ℚ`, so by Schanuel's conjecture
  `ℚ(z, e^z)`, inside the field of the atoms, has transcendence degree their number, and they are
  algebraically independent. With no atom to grade, nothing is assumed. The conjecture implies the
  Hermite–Lindemann theorem and Nesterenko's for `π` and `e^π`, which in Lean would be hypotheses as
  well, since neither is in Mathlib.
* **`π`.** `π` enters as `iπ`, with `z = iπ` and `e^z = −1`, and no other atom's argument holds
  it: the values with `iπ` in place of `π` are algebraically independent exactly when those with
  `π` are, as `i` is algebraic. So `exp(πx²)` has the grade, and `π` with `e^{rπ}` has none.
* **`α`.** The algebraic constant, `I` or a radical, is not graded: its value is a root of `p`,
  monic and irreducible over `ℤ`, and the values of the other atoms, algebraically independent
  over `ℚ`, are so over the algebraic numbers, and over `ℚ(α)`. So `p` stays irreducible over the
  field of their values, and the constants `ℚ(γ₁, …, γₘ₋₁)(α)` of the tower are the actual ones.
  An argument written with `α`, as in `exp(√2)`, fails its check, `an argument outside the
  earlier atoms`. So `√2 exp(x²)` and `π √2 exp(x²)` are `nonelementary`, and `√2 i exp(x²)` is
  rejected, as `I` is then an atom with no grade.
* **No grade.** An atom that fails a check, or that has no `z` in the atoms, leaves the atoms with
  no grade, and a `nonelementary` over them is rejected, naming the first such atom and its check,
  as `c0: a power relation with the earlier e^z`. So do a logarithm related across a branch, such
  as `log(−e⁵) = 5 + iπ`, and an atom related to the earlier ones by a fractional power, which can
  be dependent; such an atom whose `z` holds a rational that no atom carries, as
  `e^{1 + (log 2)/2} = e √2` with no `e^{1/L}`, passes the checks. Nothing is assumed.
* **Free constants.** A log rule `log a = Σⱼ cⱼ ηⱼ + cₖ` has `exp(d cₖ) = λ`, for `d` the common
  denominator of the `cⱼ` and `λ = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}`, so `cₖ = (log λ + 2πik)/d` on each
  interval. A rule that rewrites a logarithm `log h` below, for a coefficient `±1/d` on it, has
  `d = 1` and `λ = h a^{∓d} Πⱼ (e^{ηⱼ})^{±d cⱼ}` over the other `j`. `λ` is checked constant in
  `K`, by `constValue`, and written as a rational or in the atoms; the rewrite prints
  `free constant: exp(d * cₖ) = λ`. `cₖ` is graded as `log λ`, with `z = d cₖ` and `e^z = λ`: a
  rational `λ` other than `±1` as `log p` is, by its primes, and another `λ` as the argument of a
  logarithm. `λ = ±1`, and a `λ` that depends on the other constants, fail the check of `cₖ`,
  since `cₖ` then takes values in their field: `0` for `λ = 1`, in
  `exp(x**2*log(x**2) - 2*x**2*log(x))`; `−2 log 3` for `λ = 1/9` with `log 3`, in
  `log(3)*exp(x**2*log(9*x) - x**2*log(x))`; and `3` for `λ = e³`, in
  `exp(x**2*(log(exp(3)/x) + log(x)))`. A free constant with no `λ`, or with a `λ` that cannot
  be written in the atoms of the attempt, has no `z`.
* **Verdicts.** `nonelementary` is reported over atoms that pass their checks: by Schanuel's
  conjecture their values other than `α`, with each free constant at a value with
  `exp(d cₖ) = λ`, are algebraically independent over the algebraic numbers, and `α` is at a root
  of its minimal polynomial, so the constants of the tower are the actual ones, with no other
  relation (`runCase_nonelementary`). Over atoms with no grade it is rejected. `verified`
  needs no independence, since `runCase_sound` assumes none.
* **Printing.** Each attempt prints its atoms with their checks and its dependent constants with
  their laws, and an attempt with atoms to grade that builds a tower `independence: Schanuel`, or
  `independence: none` with the atom and its check, and the generators of its tower; each rewrite
  of a logarithm prints its free constant with `λ`. A `nonelementary` with atoms to grade is
  preceded by `grade: Schanuel`. `suite.py` records them.
* **Lean.** `SchanuelConjecture`, with Mathlib's transcendence degree, is the one hypothesis of
  `runCase_nonelementary`. `noGrade_spec` derives the independence from it by induction over the
  graded atoms, at their values with `iπ` in place of `π`: once the first `k` are independent, a
  fraction of polynomials in them has a value, and only `0` has the value `0` (`Below.eq_zero`),
  so a relation among the `z` of the first `k + 1`, or among their `e^z` after exponentiating, is
  a relation in `K`. The checks rule it out, as they are complete (`outsideSpan_spec`,
  `noPowerRelation_spec`, by `solveRows_none`), or for `log p`, a rational `λ` and `iπ` `p`-adic
  valuations do. The arguments of the other atoms avoid `π`, so they keep their values there
  (`gradedAtomZ_piPoint`), and the values with `π` stay independent, as `i` is algebraic
  (`algebraicIndependent_of_mul`). A free constant enters with `z = d cₖ` and `e^z = λ`, from
  `exp(d cₖ) = λ` at its value: `buildIn_lam` for the rule, `rewriteWith_spec` for the value of
  `cₖ` it defines, and `LamHolds` through the later attempts. `runCase_nonelementary` states the
  independence over the algebraic numbers (`AlgebraicIndependent.extendScalars`), with
  `AtomsAlpha`: `α` at a root of `p`, monic and irreducible when there is an algebraic atom.
* **Not covered.** That `nonelementary` in the tower means no elementary antiderivative of the
  actual integrand: the map from the tower to functions on an interval, injective when the
  constants are independent, and Liouville's theorem there.

## Radicals

SymPy's fractional powers, with principal branches: the values and the radicals of one rational
base are done, in stage 29 of [`RischExpLog`](../RischExpLog/README.md); the rest is planned in
stages 40 to 42. The 28 cases that do not verify all have radicals of functions, or, in 4200, of
two rational bases.

* **Values.** `a ** (p/q)` is the principal power `exp((p/q) log a)`, as in SymPy, regular where
  `log a` is. The parser writes it so, and the values, regular points and derivatives of
  radicals are those of `exp` and `log`.
* **Constants.** A radical of a positive rational is `r αᵏ`, with `α` the algebraic constant of the
  integrand's radicals when they have one base, as in [Design](#design). Radicals of several bases,
  such as `√3 √2` in 4200, and of other constants, such as `√(log 2)`, are out of scope. As `α`, a
  radical is not graded. Planned: a radical of another constant as an atom, which, being algebraic,
  has no grade of [independence](#independence-of-the-constants), so that a case with one answers
  `rejected` where it would answer `nonelementary`. A radical of a negative rational is out of
  scope.
* **Splitting a logarithm.** An exponential whose relation has a fractional coefficient `r` on a
  logarithm `log u` of the tower is a radical of `u`. Then `u` is factored in the tower,
  `u = c Πᵢ fᵢ^{kᵢ} exp b`, by the squarefree decomposition of its numerator and denominator in
  each generator, checked by multiplying back, and the rule
  `log u = log c + Σᵢ kᵢ log fᵢ + b + cₖ`, with a free constant as for a dependent logarithm,
  rewrites the integrand. The radical then has the coefficients `r kᵢ`, integers for a perfect
  power, which is then a product of powers: `√(x² e^{2+x}) = x e^{1 + x/2} e^{cₖ/2}`. A
  fractional coefficient left on `log f`, for an `f` other than `x`, is a radical of an
  algebraic function, out of scope with the reason `a radical of f`.
* **Radicals of `x`.** When the fractional coefficients left are on `log x`, with common
  denominator `Q`, the case continues in a real variable `t`: `x = (ωt)^Q`,
  `log x = Q log(ωt)` and `dx = Q ω^Q t^{Q−1} dt`, with `t = (x²)^{1/(2Q)} = |x|^{1/Q}` and the
  free constant `ω = x^{1/Q} / t`, which is `1` for `x > 0` and `e^{iπ/Q}` for `x < 0`. Every
  radical of `x` is then a power of `ωt`, and an answer `G` in `t` gives `G(t(x))` in `x`. There
  is one substitution per case; a radical of `t` after it is out of scope.
* **Soundness.** The theorem of [Soundness](#soundness-with-principal-branches) holds with
  radicals: the radical atoms at their values, and `cₖ` and `ω` at the values of their
  definitions, constant on an open interval without `0` where the integrand is regular; and
  `(G ∘ t)′ = e` by the chain rule, with `t′ = t / (Q x)`. `ω` is a root of unity, a free
  constant with special values, so a case with a substitution answers `rejected` where it would
  answer `nonelementary`.
* **Not covered.** Radicals of algebraic functions, each a radical of an `f` other than `x`:
  735, 832, 974, 3679, 3877, 4602, 5065, 5284, 5641, 5995, 8481 and 9339.

## Plan and status

| Stage | Contents | Done when | Status |
| --- | --- | --- | --- |
| 30 | `Expr/Proof.lean`: `Expr.val`, regular points, and derivatives of values at regular points: `exp`, the principal `log` on the slit plane and on real negative values, powers and quotients; a function with derivative `0` on an open interval is constant there, by `IsOpen.is_const_of_deriv_eq_zero` | the derivative lemmas proved | done; `hasDerivAt_val`: at a regular point the value has the derivative `dval`, with `LogRegularAt.hasDerivAt` for the principal `log` on the slit plane and on real negative values; `eq_of_hasDerivAt_zero`; `regular_log_x` and `val_log_x_of_neg`: `log x` is regular at every `x ≠ 0`, and is `log(−x) + iπ` for `x < 0` |
| 31 | `Atoms/`: the constants pass keeps values: `Iᵃ πᵇ = iᵃ⁻ᵇ (iπ)ᵇ` with `iπ = log(−1)`, `exp(k log b) = bᵏ`, `log q = Σ_p v_p(q) log p`, with `iπ` for `q < 0`, `log(q e^{k/L}) = log q + k/L`, and atoms at the values of their expressions. A factor `(exp b)ᵏ` leaves a logarithm only for a `b` that is real by a syntactic test, since `log(exp b) = b` needs `−π < Im b ≤ π`; otherwise the logarithm is an atom | `withAtoms e = .ok (e', st)` gives `e'.val = e.val` at every point, with the atoms of `st` at their values; the suite measured at the same time as the previous version | done; `val_pairIPi`, `simpConst_spec` and `withAtoms_spec`, each with its regular points kept, and no independence of the atoms used. An exponential of a rational whose denominator `L` misses, which the floor gave a wrong value, is an atom; `logRat` is a recursion over the factors; `Expr` and `Atom` derive `DecidableEq`, for a lawful `==`. The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites or status, and the same times |
| 32 | `Semantics/Proof.lean`: values of `Poly`, `Frac` and `K` at a point, from the values of `x`, the generators and the constants; the value of an element of `K` from any fraction with a denominator that is nonzero there; the derivation of a tower and the derivative of values | `evalIn` of an expression regular at `x` has a value there, the value of the expression; the derivation and the derivative agree where the generators are regular | done; `evalIn_hasValue`: `evalIn` of an expression regular at `t` has its value at the point of `t`; `der_evalIn_hasValue`: its derivation has the value of `dval` where the derivatives of the variables have the values of theirs, which `DerValues.step` keeps for each generator that the frontend adds; `hasDerivAt_valueAt`: an element with a value has the value of its derivation as the derivative of its values, by the chain rule `hasDerivAt_aeval`. For the towers that `buildIn` builds, `buildIn_hasValue`, `buildIn_der_hasValue` and `buildIn_hasDerivAt`, with the generators regular wherever the integrand is. No program changed |
| 33 | `Rules/` and `Driver/`: the rules keep values. The relation `w = Σⱼ cⱼ wⱼ` checked in `K`, and the coordinates of the lattice basis checked by multiplying back; exp rules from `u = κ + Σⱼ cⱼ ηⱼ` in `K`, by `constValue_some`, with `κ` written in the atoms by `constExpr` with its value; log rules from `(log a − r)′ = 0` and stage 30 | on an open interval where an integrand is regular, its rewriting at `cₖ = c₀ₖ` has its values; the suite measured at the same time as the previous version | done; `Built.relation_spec` and `buildIn_rules`: every rule of a dependent generator is valid on an open interval where the generators are regular, an exponential's (`expRules_spec`) once its right side is regular at a point, and a logarithm's (`logRules_spec`) with one constant, by `log_sub_const`; `constExpr_hasValue`: a constant written in the atoms has its value where it is regular; `rewriteWith_spec`: the rewritten integrand is regular on the interval, with the values of the integrand at values of the new free constants. The constants pass records generators that are subexpressions of the integrand and makes atoms without `x` (`withAtoms_gens`). The program checks the relation of a logarithm in `K` and the lattice coordinates by multiplying back; `buildIn` stops on a generator without its parsed argument, `gammaAtom` is `0` past the atoms, and the free constants start past those of the integrand and its rules (`freeStart`). The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites or status, and the same times; 5478 integrates in about 0.99 s, at the deadline |
| 34 | `Semantics/`: the value of an answer, its log terms over the roots in `ℂ` of each `Rⱼ`, with multiplicity; the identity `coeff_{m−1}(h P′ mod P) = Σ_{P(α) = 0} h(α)` for a monic `P` | `e.deriv D = some f` gives the derivative of the value of `e` at a point where `e` is regular: the value of `f` | done; `answerValue_hasDerivAt`: on an open interval where the derivation agrees with the derivative of values and the answer is regular (`AnswerRegularAt`), `e.deriv D = some f` gives `f` a value, the derivative of `answerValue`; `logDerivAt_hasValue`: the check of a log term has the value `Σ_{R(α) = 0} α S′(α) / S(α)`, with the inverse of `S` modulo `R` among the elements with a value (`valueSubring`), since the resultant is a unit there (`isCoprime_of_roots`); the roots of each `R` stay the same on the interval, as `D` is `0` on its coefficients. For the towers that `buildIn` builds, `buildIn_answer_hasDerivAt`. No program changed |
| 35 | `Driver/`: the attempts as a pure function, which returns the status, the last tower, the answer and each free constant with its definition, and which the executable prints; the theorem of [Soundness](#soundness-with-principal-branches), from `rewriteWith_spec` for each attempt | the theorem proved, with no independence of the atoms assumed; the suite measured at the same time as the previous version | done; `runCase_sound`: on an open interval `I` where `e` is regular at the values `ρ`, there are values of the new free constants, with the atoms and the free constants of `e` as in `ρ`, at which the rewrites up to any one hold on `I` (`RewritesHold`) when their `e^κ` are regular at a point of `I` (`ExpRegular`); when all of them are, on every open interval inside `I` where the answer is regular (`AnswerRegularAt` at `answerPoint`), its value has the derivative `e`. `attemptsFrom_spec` is the induction over the attempts, with `rewriteWith_spec` for each and `holdsOn_congr` for the values that later attempts set; `runCase_answer` reads the tower and the check of a verified case. The program: `runCase` returns the lines, the rewrites with their free constants, and the end (`CaseEnd`), and shares `attemptsOf` with `integralCase`, which prints it phase by phase; the free constants of a rewrite start past those of `e`, of the integrand and its rules, and of the earlier rewrites (`freeAfter`); each attempt checks that its integrand has no atom (`Expr.atomFree`). The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites, reason or status, and the same times; 5478 integrates in about 0.97 s |
| 36 | `Atoms/`, `Driver/`: the constants as a checked tower, as in [Independence of the constants](#independence-of-the-constants): the `z` of each atom outside the `ℚ`-span of the earlier ones, by rows over `ℚ` for an exponential and a coprime base for a logarithm, and a dependent constant rewritten by its relation; each attempt prints its atoms, its dependent constants with their laws, and its generators with their checks | `withAtoms_spec` with the new laws; `exp(x**2*(exp(2*pi) - exp(pi)**2))`, `exp(x**2*(log(pi**2) - 2*log(pi)))` and `exp(x**2*(log(2*pi) - log(2) - log(pi)))` verified; the suite measured at the same time as the previous version | done; `constLaws_holdsOn`: for `withAtoms e = .ok (e', st)`, the laws of the first dependent atom of `st` hold at every regular point of `e`, with the atoms at their values (`withAtoms_atom_val`, `atomZ_spec`). An exponential's from the relation of its `z` checked in `K m` (`zRelation_spec`, `expLaws_holdsOn`), with the lattice rules for fractional multiples of exponentials; a logarithm's from `c^M = r Πᵢ wᵢ^{kᵢ}` checked in `K m`, with every factor positive by `realPos` (`logLaws_holdsOn`). `attemptsFrom_spec` covers the laws, which hold wherever the integrand is regular, so `runCase_sound` keeps its statement. The program: `Constants/`, with `checkAtom` and `constLaws`; `atom:`, `dependent:` and `generator:` lines, which `suite.py` records as lists; `realPos` takes `log n` for `n > 1` as positive; at most 16 attempts. The three examples verify, and so does `exp(x**2*(exp(pi/2)**2 - exp(pi)))`. The suite verifies 10,301 of 10,335, as before, with no case changing its rewrites, tower or status, and the same times; 136, 2992 and 6121 have a dependent constant rewritten and a smaller constant field; 5478 integrates in about 0.99 s |
| 37 | `Grades/`, `Driver/`: the grades: the table of theorems, then `Schanuel` for atoms that pass their checks, then `assumed`; the grade of the atoms of each attempt and of each `nonelementary` printed, and recorded by `suite.py` | each grade's hypothesis gives the algebraic independence over `ℚ` of the values of the atoms, `SchanuelConjecture` from the checks by induction over the atoms; the suite measured at the same time as the previous version | done; `gradeOf_spec`: for the atoms of `withAtoms` of an integrand regular at a point, the hypothesis of each grade (`Grade.Hyp`) gives the algebraic independence over `ℚ` of the values of the atoms other than the free constants: `HermiteLindemann` for one atom `π`, `iπ`, `e^{1/L}` or `log p`, `Nesterenko` for `π` with `e^{rπ}`, `SchanuelConjecture` by induction over the atoms (`SchanuelFacts.algebraicIndependent`), and for `assumed` the independence itself; `runCase_nonelementary` carries it to the last tower of a `nonelementary`. The checks are complete (`outsideSpan_spec`, `noPowerRelation_spec`, by `solveRows_none`); a fraction of polynomials in independent atoms has the value `0` only when it is `0` (`Below.eq_zero`); `log p` and `iπ` by `p`-adic valuations. The program: `Grades/`, with `gradeOf`, `gradeCheck`, `outsideSpan` and `noPowerRelation`; `independence:` for each attempt with a tower, in place of `assumption:`, and `grade:` before `nonelementary`, which over atoms with no grade is rejected; the checks of the atoms computed once for each attempt (`atomChecks`). The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites, tower or status; the total time is 0.7% longer, from building, and 5478 integrates in about 0.99 s. The grades of the last attempts: 3,963 Hermite–Lindemann, 1,474 Schanuel, 5 assumed |
| 38 | `Tower/`, `Rules/`, `Driver/`: `λ` of each log rule, with `exp(d cₖ) = λ` and `λ` checked constant in `K`; `cₖ` graded as the atom `log λ`; `rejected` where a free constant with special values would give `nonelementary` | `exp(d cₖ) = λ` at the values on an open interval; `exp(x**2*log(x**2) - 2*x**2*log(x))` rejected with its reason; the suite measured at the same time as the previous version | done; `buildIn_lam`: a stop with `λ` has one rule, of a logarithm `log a = r + cₖ`, with `exp(d (log a − r)) = λ` on an open interval where `λ` is regular (`Built.relation_lam`, `logLam_spec`, from `logLam_general` for `λ = a^d Πⱼ (e^{ηⱼ})^{−d cⱼ}` and `logLam_variant` for the rule that replaces a lower logarithm); `rewriteWith_spec` gives the value of `cₖ` that it defines `exp(d cₖ) = λ`, and `attemptsFrom_spec` carries it through the later attempts (`LamHolds`); `gradeOf_spec` grades the atoms with the free constants last, `z = d cₖ` and `e^z = λ` (`gradedAtomZ_spec`, `kindOf_cases`), a rational `λ` by `p`-adic valuations as `log p`; `runCase_nonelementary` gives the independence of all the atoms of the last tower where the `λ` are regular at a point. The program: `Stop.lam` and `logLam` in `Tower/`, with `λ` checked constant by `constValue` and written by `ratOfC` or in the atoms; `gradedAtoms`, `gradedAtomZ`, `freeRat` and `specialFree` in `Grades/`; `attemptsFrom` carries the free constants with their `λ` (`FreeLam`) and prints `free constant: exp(d * cₖ) = λ`, which `suite.py` records. The example is rejected with `independence: none, [c0] with exp(d c) = 1 or -1, which take special values` and the reason `nonelementary over constants with no grade`; `exp(x**2*log(2*x) - x**2*log(x))`, with `exp(c0) = 1/2`, is `nonelementary` with the grade Schanuel. The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites, tower or status; the total time is 0.7% longer, from building, and 5478 integrates in about 0.98 s. The grades of the last attempts: 3,863 Hermite–Lindemann, 1,647 Schanuel, 55 assumed, 82 none for `λ = ±1`; 27 of the free constants assumed depend on the other constants at their values |
| 39 | `Grades/`, `Driver/`: [one grade](#independence-of-the-constants), Schanuel's conjecture, with `π` as `iπ` when no other atom holds it; the theorem table, the assumed atoms and the special values removed, and a failed check rejecting `nonelementary`, naming the atom and its check | `runCase_nonelementary` with `SchanuelConjecture` as its one hypothesis; `exp(pi*x**2)` `nonelementary` with the grade Schanuel; `exp(x**2*log(x**2) - 2*x**2*log(x))`, `log(3)*exp(x**2*log(9*x) - x**2*log(x))` and `exp(x**2*(log(exp(3)/x) + log(x)))` rejected, each naming `c0` and its check; the suite measured at the same time as the previous version | done; `noGrade_spec`: when the graded atoms pass their checks, Schanuel's conjecture gives the algebraic independence over `ℚ` of their values, by `SchanuelFacts.algebraicIndependent` at their values with `iπ` in place of `π` (`piPoint`, `gradedAtomZ_piPoint`, from `constK_hasValue_piPoint` and `Expr.val_congr_atomsIn`), then at their values by `algebraicIndependent_of_mul`, through the algebraic closure of `ℚ` in `ℂ`, as `i` is algebraic; `runCase_nonelementary` with `SchanuelConjecture` as its one hypothesis. The program: `noGrade`, with the checks named by what their failure finds (`gradeChecks`, `failedCheck`); `π` as `iπ` in `gradedAtomZ`, with the arguments written in the earlier atoms other than `π`; `Thm`, `Grade`, `tableTheorem`, the assumed atoms and the special values removed; `CaseEnd.nonelementary` with no grade, and a rejected `nonelementary` naming the atom and its check in its reason. `exp(pi*x**2)` is `nonelementary` with the grade Schanuel; the three examples are rejected with `c0: a power relation with the earlier e^z`, `c0: a prime of an earlier rational e^z` and `c0: a power relation with the earlier e^z`; `exp(pi*x**2)*exp(exp(pi)*x)`, with `π` and `e^π`, has no grade. The suite verifies 10,301 of 10,335, as before, with no case changing its constants, rewrites, tower or status, and the same times; 5478 integrates in about 0.99 s. The last attempts: 5,510 Schanuel, 137 with no grade, 4,688 with no atom |
| 40 | `Expr/`, `Atoms/`: [radicals](#radicals) parsed as principal powers; radicals of positive rationals as powers of the atoms `p^{1/Q}`, and of other constants as atoms; radical atoms with no grade of independence, with `rejected` where the answer would be `nonelementary` | `withAtoms_spec` with the radical atoms at their values; 1915, 4200, 6363, 7244, 7293, 9827 and 10002 verified; the suite measured at the same time as the previous version | in part, by stage 29 of `RischExpLog`: radicals parsed as principal powers, and the radicals of one rational base as powers of the algebraic constant `α`, which the grades leave out; 1915, 6363, 7244, 7293, 9827 and 10002 verified. Left: radicals of several bases, as in 4200, and of other constants |
| 41 | `Tower/`, `Rules/`: the logarithm of the base of a radical split in the tower, by the squarefree decomposition of the base checked by multiplying back, as a rule with a free constant; `a radical of f` for a fractional coefficient left on another `log f` | the rule valid with one constant, from the factorization checked in `K` and `log_sub_const`, and `runCase_sound` with these rules; 187, 1146 and 3948 verified; the suite measured at the same time as the previous version | planned |
| 42 | `Driver/`: radicals of `x` by the substitution `x = (ωt)^Q`, with `t = (x²)^{1/(2Q)}` and the free constant `ω = x^{1/Q} / t` | `ω` constant on an open interval without `0`, and `runCase_sound` for the answer `G(t(x))`, by the chain rule; 1262, 2014, 2445, 2703, 3833, 3845, 5427, 5640, 6740, 7560, 7680 and 8598 verified; the suite measured at the same time as the previous version, verifying 10,323 of 10,335 | planned |

## Conventions

Those of [`RischExpLog`](../RischExpLog/README.md#conventions): the module system, no `sorry`,
`axiom`, `native_decide` or `set_option`, no warnings, lines of at most 100 characters, a
docstring for every definition and main theorem, total programs, and no proof in a
`Program.lean`.
