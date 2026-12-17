# RischExpLog

A verified decision procedure for elementary integration in towers of logarithms and
exponentials over a general field of constants. Polynomial arithmetic and its theory come from
[Hex](https://github.com/leanprover/hex).

A tower is `x, t₁, …, tₙ` with `x′ = 1`. Each `tᵢ` is either `log aᵢ`, with
`tᵢ′ = aᵢ′ / aᵢ`, or `exp uᵢ`, with `tᵢ′ = uᵢ′ · tᵢ`, where `aᵢ, uᵢ ∈ Kᵢ₋₁`. For `f ∈ Kₙ`,
`t.integrate f` returns an elementary antiderivative or `nonelementary`, and both answers are
theorems.

This file is the design and the plan. The [status table](#plan-and-status) is kept current.

## Scope

* **Generators.** `x`, then logarithms and exponentials of elements of the field below.
  * There are no general primitives or hyperexponentials, where `θ′` or `θ′/θ` would be an
    arbitrary element.
  * There are no tangents. Over constants that contain `i`, a tangent can be written as
    `exp(2iu)`.
  * There are no algebraic generators.
* **Answers.** An antiderivative has the form `v₀ + Σᵢ Σ_{Rᵢ(α) = 0} α · log Sᵢ(α, t)`.
  Residues stay as roots of `Rᵢ ∈ C[z]`, so the constants are never extended.
* **Theorems.** Soundness and completeness. There is no `unknown`.
* **Not at first.** The analytic meaning over `ℂ`, and real forms with `arctan`.
* **Frontend.** Integrands in SymPy's syntax are read, and run in the integrator over the
  constant field that their constants match, by
  [`RischExpLogFrontend/`](../RischExpLogFrontend/README.md), with the benchmark.

## Constants

* **Model constants `k`.** The theorems take place over `k`, any field of characteristic zero
  that contains `C`, for example `ℂ`. Completeness assumes `k` is algebraically closed.
* **Computational constants `C`.** The program computes over `C = K nc`, the fractions in `nc`
  constant variables over `ℤ`, which make `C = ℚ(γ₁, …, γ_{nc})`. An algebraic constant `α` is
  the last of them, so `C = ℚ(γ₁, …, γ_{nc−1})(α)`, which needs `nc ≥ 1` (`AlphaFits`). The
  constants are the last `nc` variables of every field of a tower, with derivative `0`, so the
  field at height `d` is `K (nc + d)`. `ℝ` and `ℂ` can be models but not computational constants.

The rational relations among the constants come from their representation. `ratRows` writes
`Σⱼ qⱼ cⱼ = 0`, for constants `cⱼ` of `C = K m`, as rows over `ℚ`. Without `α`, `constRows` of
`K m` goes down to `K 0 = ℚ`, one row for each monomial in the `γ`s, read in `ℚ` (`K.toRat`).
With `α`, it stops at `K 1 = ℚ(α)`, and each row is read in its `e` coordinates in
`1, α, …, α^{e−1}` (`K.coords`).

```lean
def ratRows {m : ℕ} (cs : List (K m)) : List (List ℚ) :=
  if alphaDeg pα = 0 then (constRows (nc := 0) m cs).map (·.map K.toRat)
  else (constRows (nc := 1) m cs).flatMap fun row =>
    let cr := row.map K.coords
    (List.range (alphaDeg pα)).map fun k => cr.map (·.getD k 0)
```

The coordinates of `a / d` in `ℚ(α)` are those of `a s mod p` divided by `N`, from the Bézout
identity `s d + t p = N` over `ℚ` with `N` a nonzero rational, since `p` is irreducible over `ℚ`
by Gauss's lemma (`Frac.coordPoly_spec`).

Each row has one entry per constant (`ratRows_length`), and an integer vector `z` satisfies the
rows exactly when `Σ zⱼ·cⱼ = 0` in `C` (`ratRows_iff`, by `constRows_spec` over `ℚ` or `ℚ(α)`,
with room for `α` in `K m`). So a
rational vector `q` satisfies them exactly when `Σ qⱼ·cⱼ = 0` in any field of characteristic
zero that contains `C` (`ratRows_iff_field`). Everything else is derived:

* **Constants of `K (nc + d)`.** A constant `c` is read in `C` from the constant system of
  `x₀ c + x₁ = 0`, which has the solution `(1, −c)` (`constValue`). The constant systems go down
  the tower by `split` to the height `nc` of the constants `K nc` (`constRows`).
* **Natural numbers.** When `y = m`, every row `r` of `[y, 1]` satisfies `r₀ = m r₁`, and some
  row has `r₁ ≠ 0`, so `m` is read off and checked (`natValue`). Degree bounds use it.
* **Natural-number roots of `Σ cⱼ zʲ`.** A root `m` makes `(mʲ)ⱼ` an integer relation, so it is a
  root of every row polynomial over `ℚ`, and some row is nonzero. A linear row polynomial has the
  one root `−q₀ / q₁`. Otherwise no root reaches a `B ≥ 1` at which the leading term dominates,
  `Σ_{i<d} |qᵢ| Bⁱ < |q_d| Bᵈ`, found by doubling from `1`, and every `B > Σ_{i<d} |qᵢ| / |q_d|`
  is one; the numbers below `B` are checked (`natRoots`). Over `K (nc + d)`, `r(m) = 0` is the
  constant system
  `Σⱼ mʲ rⱼ = 0`, and a nonzero row over `C` gives the candidates (`natRootsK`). Weak
  normalization uses them.
* **Integer roots of `Σ cⱼ zʲ`.** These are the natural roots at `z` and at `−z`. The residues
  of `logRelations` use them.
* **Factorization over `C`.** It is not needed; see [`logRelations`](#logrelations).

A gcd over `ℤ` only keeps fractions small. Common divisors are checked, not trusted.

| Constants | `nc` | `rows` | Stage |
| --- | --- | --- | --- |
| `ℚ(γ₁, …, γₘ)`, for example `ℚ(π, e)` with `π, e` independent, and `ℚ` for `m = 0` | `m`, the `γᵢ` the constant variables | one row per monomial in the `γ`s, from `constRows` of `K m` over `K 0`, read in `ℚ`; for `m = 0`, the rational values | 2, 9, 12 |
| `ℚ(γ₁, …, γₘ)(α)`, for example `ℚ(π)(i)` | `m + 1`, `α` the last constant variable | one row per monomial in the `γ`s times `αʲ`, from `constRows` of `K (m + 1)` over `K 1`, read in the coordinates of `ℚ(α)` | 27, 28 |

`RischExpLogFrontend` gives `α` for `I` and for radicals of rationals; the design is in
[Algebraic constants over `ℤ`](#algebraic-constants-over-ℤ).

With the constants as variables, `K (nc + d)` has one numerator and one denominator over `ℤ`,
and the tests of coprimality at a point evaluate the `γᵢ` with the generators. With `α` the test
sends `α` to a root of `p` modulo a prime, and `resNatRoots` sets every variable but `α` at two
points, the `γᵢ` included, and takes the natural roots over `K 1 = ℚ(α)`. In the model the
constant variables are elements of `k`: `K.val k : K (nc + d) →+* Model k d` sends each to its
value under `K nc →+* k`, and the generators to the variables of `Model k d`.

## Representation

```lean
K n   -- fractions p / q of two Hex.MvPoly n ℤ, a quotient by p * q' = p' * q
```

* **One type former applied to a number.** `K n` is not defined by recursion on the height.
* **No nested fractions.** One numerator and one denominator over `ℤ`.
* **A lawful Mathlib `Field`.** Hex's theorems on division, gcd and Bézout apply to
  `Hex.DensePoly (K n)`.
* **One `grind` ring on `ℤ`.** Hex's programs take Lean's `grind` ring structure. Lean's own
  instance on `ℤ` is not definitionally equal to the one that Mathlib derives from `CommRing ℤ`,
  which Mathlib's theorems about the programs use, so `intGrindCommRing` makes Mathlib's the
  instance, ahead of Lean's.
* **Monomials compared in place.** `Poly n` is Hex's `MvPoly` in the order `lexArray`, which
  reads the two exponent vectors entry by entry from variable `0`. Hex's `Mono.lex` is the same
  order but compares the lists of the vectors, which compiled code builds at every comparison in
  the tree of terms. `lexArray_eq_lex` gives Hex's instances of a monomial order to `lexArray`.
* **Checked divisors.** Fractions are reduced by a common divisor that is checked by exact
  division, not trusted. Its leading coefficient is normalized, so a constant divisor is `1`. A
  monomial and a polynomial share the gcd of all coefficients times the smallest exponents.
  Otherwise the divisor over `ℤ` below answers, always in one variable. When it gives up in more,
  two polynomials whose resultant in variable `0` is nonzero at a point share only the gcd of
  their coefficients; otherwise the divisor comes from Hex's subresultant chain, with contents
  removed recursively.
* **Exact division on terms.** `Poly.exactDiv` divides on Hex's sparse terms in the
  lexicographic order. Each step divides the leading term of the remainder by that of the
  divisor and subtracts that term times the divisor. It stops early when a leading term does not
  divide within the degrees of a quotient or does not cancel. Every use checks the quotient by
  multiplying back.
* **The divisor over `ℤ`** is the gcd of the contents times one of the following for the
  primitive parts.
  * In one variable, Euclid's algorithm modulo a prime that divides neither leading coefficient
    gives the degree of the gcd modulo the prime. Degree `0` shows the polynomials coprime, and
    the degree of the smaller one is followed by a check that it divides the other. Otherwise
    the heuristic gcd reads a divisor back from the balanced base-`ξ` digits of the gcd of the
    values at a large `ξ`, checked by division, and the subresultant chain is the last resort.
  * In more variables, one polynomial when it seems to divide the other; otherwise the heuristic
    gcd of Char, Geddes and Gonnet. It sets variable `0` to a large `ξ`, takes the gcd of the
    values in the other variables in the same way, and reads a candidate back from its digits.
    A candidate seems to divide when its value at a point, if large, divides the value of the
    other polynomial, and otherwise by exact division; callers check every divisor anyway. The
    answer is `none` when the heuristic gives up after six points.
* **Henrici's arithmetic.** A sum cancels the gcd of the two denominators first. A product
  cancels each numerator against the other denominator. Only gcds of the inputs are
  computed.
* **Units.** A reduced fraction is multiplied through by `normUnit` of the leading coefficient
  of its denominator, so that the leading coefficient is positive. Sums, products and
  comparisons of fractions with denominator `1` take no gcd, and a comparison with `0` reads
  the term counts of the numerator and the denominator.
* **Monic gcds.** Every gcd of `DensePoly (K n)` but the one in the canonical form of `split`
  is `gcdMonic`, Euclid's algorithm with each remainder made monic before it divides. Hex's
  `DensePoly.gcd` returns the last remainder as it comes; over fractions its leading coefficient
  is a large fraction, which squarefree parts, Yun's factors, normal denominators and the
  quotients of Rothstein's SPDE would carry into every later product.
* **Resultants over cleared denominators.** `resZ d A B` is `res_θ(d, A − z B)` over `F[z]`. Its
  subresultant chain runs on `c d` and `e A − z e B`, for common multiples `c` and `e` of the
  denominators of representatives of the coefficients of `d` and of `A` and `B`. Every
  coefficient then has denominator `1`, so the chain's arithmetic takes no gcd, and the result
  divided by `cᴺ eᴹ`, for the degrees `M` of `d` and `N` of `A − z B` in `θ`, is the resultant.
  The scaling holds for all nonzero `c` and `e`, so the representatives are read into the
  subtype of the resultant, which has one element. Weak normalization, the Rothstein–Trager test
  and the residues on the pieces of `LogResidue/` take their resultants this way.
* **One step's view.** `stepHom : K (n + 1) →+* RatFunc (K n)` is injective and sends
  the newest generator, variable `0`, to `X`.
  * `split f` is the coprime numerator and monic denominator of `f`, as `DensePoly (K n)`,
    specified as `RatFunc.num` and `RatFunc.denom` of `stepHom f`. When the parts of the
    representative are coprime, as a nonzero resultant at a point shows, only the leading
    coefficient of the denominator is divided out; otherwise Hex's gcd over `K n` is taken.
    The resultant at the point is taken modulo the prime `2³¹ − 1` first, in Hex's `ZMod64`,
    where a value that is not `0` shows the integer resultant not `0`, and exactly only when
    that value is `0`.
  * `join N D` evaluates `N / D` at the newest generator, and `join (split f) = f`.
  * `K.valueNewest t f` is `f` at the integer `t` in the newest generator, in `K n`, and none
    at a pole. On a representative `P / Q` it is `P(t) / Q(t)`, unreduced, when `Q(t) ≠ 0`, and
    none when only `Q(t)` vanishes; only when both vanish does it take `split`. It is the value
    from `split`, whose coprime denominator divides `Q`. When the newest variable is `α`, there
    is no value.
* **The derivation.** `der v f = Σᵢ ∂f/∂tᵢ · vᵢ`, where `vᵢ` is the derivative of generator
  `i`. It is one formula at every height.
  * The quotient rule first cancels the repeated part of the denominator,
    `g = gcd(q, ∂q/∂t₀, …)`. With `q̄ = q / g` and `D q = g · w`, it computes
    `D (p / q) = (D p · q̄ − p · w) / (q · q̄)`.
  * Only special factors, which divide their own derivative once denominators are cleared,
    could cancel further. An example is `t = eᵘ`. Each is a factor of `q̄`, so a gcd of the
    numerator with `q̄` cancels them, and the numerator meets no other gcd.

## Principles

1. **Hex computes, Mathlib proves.** Theorems about Hex's `DensePoly` and `MvPoly` come
   through Hex's correspondences with `Polynomial` and `MvPolynomial`, from `HexPolyTheory`,
   `HexMvPolyTheory` and `HexResultantTheory`. `Bridge/` adds the facts their public API lacks.
   Row reduction enters through `HexRowReduce`'s own contracts, read as finite sums.
2. **Mathlib's classes are the interface.** There is no class of our own: the rows of the
   constants are a function of their representation, `ratRows`.
3. **Our data carries no proofs.** Hex's normalized representations carry Hex's own
   invariant.
4. **Programs are total.** Recursion is structural or on fuel.
5. **One recursion.** As in Risch (1969), the proof is a simultaneous induction on the height,
   covering (a) integration and (b) the parametric equation `y′ + f y = Σ cⱼ gⱼ`.
   Generality and completeness come before speed.
6. **Programs and proofs live in separate files.** See [Layout](#layout).

## The recursion

A level holds the solvers at one height. The step builds the next level from the one below,
so each algorithm is written and proved once, for an arbitrary field below.

```lean
/-- `x`, then logarithms and exponentials, over the constants `K nc`. A tower with `d`
generators has the field `K (nc + d)`, and `nc + (d + 1)` is `(nc + d) + 1`, so each generator
is the variable `0`. -/
inductive Tower (nc : ℕ) : ℕ → Type
  | x : Tower nc 1                                                     -- x′ = 1
  | log {d} (t : Tower nc (d + 1)) (a : K (nc + (d + 1))) : Tower nc (d + 2)   -- θ′ = a′ / a
  | exp {d} (t : Tower nc (d + 1)) (u : K (nc + (d + 1))) : Tower nc (d + 2)   -- θ′ = u′ θ

structure Level (R : Type) (nc n : ℕ) where
  integrate : K n → Result n                       -- (a)
  solve : K n → List (K n) → Solution nc n       -- (b): constraints over C
  logRelations : LogProblem R nc n → Option (List ℤ)   -- log-derivative exponents

def Level.below (L : Level nc n) : Below nc n   -- the oracles of the next step
def Level.base : Level nc nc                      -- the constants, D = 0
def Level.step (B : Below nc n) (v : Fin ng → K n) (m : Monomial (K n))
    (arg : Option (K n)) : Level nc (n + 1)    -- one step, with B as oracles
def Level.x : Level nc (nc + 1)                   -- x′ = 1, with D = 0 below
def Tower.level : Tower nc d → Level nc (nc + d)  -- each step with the level below as oracles
def Tower.admissible : Tower nc d → Bool          -- no step adds constants
```

The programs have one height `n`, that of the field `K n`. The number `nc` of constants is a
second index only where constants are stored: `Solution`, `LogProblem`, `Below` and `Level`
take rows and coefficients over `K nc`. Only a tower counts its generators, so that its
induction lines up with the model, and its field is `K (nc + d)`.

* **Derivations.** A derivation is given by the derivatives of its `ng` generators,
  `v : Fin ng → K n`, and `K.der v` treats every later variable as a constant.
* **Crossing to the constants.** `K.ofBase` lifts a constant of `K nc` to `K n`, and
  `constRows` goes down by `split` until the height is `nc`. Both read the constants there with
  `K.recast`, the identity of a field read at an equal height, and `0` at any other.
* **Theorems.** They are stated in the model at `n = nc + d`. `K.val k (K.der v f)` is the
  derivative of `K.val k f` in the model whose generator `i` has derivative `K.val k (v i)`, with
  nothing to assume about the constants. The programs one height up (`lift`, `evalGen`, `join`,
  `Monomial.tower`, `liftZ`, `toZPoly`) are elaborated without the expected type, so their
  heights stay `nc + d` in the model.
* **Derivatives of a tower.** `Tower.derArray` holds the derivatives of the generators, each
  computed once from those below; `Tower.der` is its specification.

The level below sees `limitedIntegrate` and `risch` through `solve` (`Below.ofSolve`).

At the base, `D = 0` on the constants `K nc`. Only `0` has an elementary integral there, and
`f y = Σ cⱼ gⱼ` is linear algebra. Rational integration is the step `x`, the primitive case
with `x′ = 1`.

| At height `n + 1` | Calls at height `n` | Uses of `rows` |
| --- | --- | --- |
| Hermite reduction | none (gcd and Bézout in `DensePoly (K n)`) | none |
| the logarithmic part: the Rothstein–Trager test, then Euclid's algorithm modulo the squarefree part `Q` of the resultant | none (a resultant in `t` over `K n [z]`, gcds in `t` over `K n [z]/(Q)`) | none |
| logarithm or `x`: the polynomial part | `solve` with `f = 0` (limited integration); `integrate` for degree 0 | none |
| exponential: the polynomial and `t`-adic parts | `solve` for each power of `t`; `integrate` for degree 0 | none |
| `solve`: weak normalization, normal and special denominators, degree bounds, Rothstein's SPDE, the cancellation cases | `solve`; `logRelations` at an exponential | natural roots, rational relations |
| `logRelations` | `logRelations`; `solve` at a logarithm | rational relations, natural roots |
| a new generator has no new constants | `logRelations` at an exponential; `solve` at a primitive | rational relations |

### `logRelations`

This is the structure theorem in executable form.

```lean
structure LogProblem (R : Type) (nc n : ℕ) where
  b : K n                      -- the fixed element
  ws : List (K n)              -- w₁, …, wₘ, one for each unknown integer λⱼ
  logs : List (K n)            -- logarithm arguments ℓₖ
  coeffs : List (List (K nc))  -- cⱼₖ, the multiple of ℓₖ′/ℓₖ in wⱼ
```

`logRelations p` returns the `λ ∈ ℤᵐ` that makes `x(λ) = b + Σⱼ λⱼ wⱼ` a logarithmic derivative
when exactly one vector does.

* **Specification**, read in the model. An answer is a solution. A problem is well formed when
  each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` is a derivative and each `ℓₖ` is nonzero, and rational combinations
  of the `wⱼ` keep it well formed. For a well-formed problem an answer is the only solution, and a
  solution is the answer when it is the only one.
* **Uses.** `solve` asks `⟨α, [u′], [], [[]]⟩`, which has at most one solution since `exp u` is a
  new monomial. A step `exp u` is admissible exactly when `⟨0, [u′], [], [[]]⟩` has the answer
  `[0]`.
* **At the constants,** `x(λ) = 0` is a linear system over `C`. Its rows over `ℚ` at `(1, λ)` are
  solved exactly, and the answer is the solution when it is a single point and integral. This
  needs no well-formedness.
* **Elimination.** A linear condition over `C` on the integers `λ` is a set of rows over `ℚ`, by
  `rows`. Hex's row reduction gives a particular solution `λ₀` that vanishes at the free
  coordinates and a nullspace basis `N` that is the identity there. The problem continues in the
  free coordinates `μ`, as `b + Σⱼ λ₀ⱼ wⱼ` with the columns `Σⱼ Nⱼₗ wⱼ`. An answer `μ` gives
  `λ = λ₀ + N μ`, which is checked to be integral. The integer solutions of the rows are exactly
  these `λ` with `μ` integral.
* **Elimination keeps solutions.** When every solution meets the rows, the solutions in `μ` give
  all the solutions, and one is unique exactly when the other is. Two solutions in `μ` give a
  direction `δ` with `b + Σⱼ (λⱼ + D δⱼ) wⱼ` a logarithmic derivative for the integer `D` that
  clears its denominators, since logarithmic derivatives are closed under integer combinations.

At a step `F(θ)`, a logarithmic derivative is `z′/z` with `z = c θ^{e₀} ∏ P^{e_P}`. So `x(λ)` is
one exactly when three conditions hold. The first two are rows, eliminated in turn, and the last is
a problem one level down.

1. **Shape.** Over the common denominator `M` of `b` and the `wⱼ`, let `d` be the squarefree part
   of the normal part of `M`, and `M = S d`. With `gᵢ = Pᵢ / M` and `Pᵢ = S Qᵢ + Rᵢ`, the element
   `d Σᵢ cᵢ gᵢ` is a polynomial of degree at most `deg d` exactly when `Σᵢ cᵢ Rᵢ = 0` and
   `Σᵢ cᵢ Qᵢ` has no coefficient above `deg d`. These are rows at `(1, λ)`.
   * A logarithmic derivative meets them. For `θ′` of degree at most `1`, `D a = κ a + r` with
     `κ ∈ F` and `deg r < deg a`, so `z′/z` is `κ + R / E` with `deg R < deg E`. At an
     irreducible `P` it is `e D P / P` up to an integral term, so it is integral when `P ∣ D P`
     and has at most a simple pole when `P` is normal, and every normal factor of `M` divides `d`.
   * After the rows, `b` and the `wⱼ` are `Q / d` with `deg Q ≤ deg d`, the quotients `Q`
     combining like the elements. `d` is squarefree and normal.
   * Each `ℓₖ` is then checked to be nonzero and each `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` to have no normal
     pole. In an admissible tower a well-formed problem passes: `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` is a
     derivative with at most simple normal poles, so it has none.
2. **Integer residues.** The pieces refine `d` by `gcd`s with the chains `p, gcd(p, ∂p), …` of
   the numerators and denominators of the `ℓₖ`, so that on a piece `Q` each `ℓₖ` has a single
   order `νₖ(Q)`. At a root `β` of `Q`, the residue of `x(λ)` is the residue `ρ_β` of `b` plus
   `Σⱼ λⱼ γⱼ(Q)`, where `γⱼ(Q) = Σₖ cⱼₖ νₖ(Q)` is the residue of `wⱼ`, since
   `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` has no normal pole.
   * `γⱼ(Q)` is `Qⱼ / D d mod Q`, for `wⱼ = Qⱼ / d`, checked to be a constant.
   * The `ρ_β` are the roots of the monic `S = res_θ(Q, Q_b − z D d)`, for `b = Q_b / d`. They
     must be constants congruent modulo `ℤ`.
   * With `N = deg Q` and `ρ̄` the mean of the roots, the roots of `N^N S(ρ̄ + z / N)` are then
     integers congruent modulo `N`. They are found as natural roots at `z` and at `−z`, and this
     is checked.
   * A root `ρ_Q` gives the row `ρ_Q + Σⱼ λⱼ γⱼ(Q) − e_Q = 0`, with a new integer unknown `e_Q`
     that is eliminated first.
   * Where the rows hold at integers, every residue of `x(λ)` is an integer, so `x(λ) − κ + E w`
     is a logarithmic derivative, for `κ ∈ F` the polynomial part of `x(λ)`, an integer `E`, and
     `w = u′` at `exp u`, `w = 0` at a primitive `θ`.
3. **Recursion.** The residue unknowns `e` are placed first, each with `w = 0`, and the residue rows
   are eliminated. Then `b` and the `wⱼ` are still `Q / d` with `deg Q ≤ deg d`, and their
   polynomial parts `κ = Q_{deg d} / lc d` are a problem one level down, with the leading
   coefficients `lc ℓₖ` of the `ℓₖ` as arguments and the same constants `cⱼₖ`.
   * At `log a`, `a` joins them, with the multiple `c` in `κⱼ − Σₖ cⱼₖ (lc ℓₖ)′/lc ℓₖ = y′ + c a′/a`
     from limited integration below, checked to be a constant of `C`.
   * At `exp u`, a new unknown joins, with `u′`. It is the exponent `−(e₀ + Σ_P e_P deg P)`.
   * At `x`, the problem is at the constants.
   * An answer below, without the new unknown, is substituted back through both eliminations, each
     checked to be integral.

In an admissible tower every solution meets the rows: the residue of a logarithmic derivative at
a normal place is an integer, and a derivative has none. Where the rows hold at integers, `x(λ)`
is a logarithmic derivative exactly when its polynomial part plus an integer multiple of `θ′/θ` is
one below, since `D z / z` is `D l / l + e θ′/θ` plus a proper fraction for `l ∈ F`.

* **The problem below is well formed** at `log a` and `exp u`. `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ = D y` has no
  normal pole, so `y` has none. The polynomial part of `D y` is `D y₀ + c a′/a` at `log a`, as
  `y = y₀ + c θ`, and `D y₀` at `exp u`, for the coefficient `y₀` of `θ⁰`. The polynomial part of
  `ℓ′/ℓ` is `(lc ℓ)′/lc ℓ` plus an integer multiple of `θ′/θ`, and `u′ = D u`.
* **At `x`** the constants decide every problem, well formed or not.
* **The unknowns below are unique when those above are.** From two solutions below, a multiple of
  their difference that clears the denominators of both back substitutions gives a second
  solution above. The residue rows fix the residue unknowns, and the new unknown at `exp u` is
  unique since `θ` is a new monomial.

### `solve`

`solve f [g₁, …, gₘ]` describes every solution of `y′ + f y = Σⱼ cⱼ gⱼ` with `y ∈ K` and constants
`cⱼ`:

```lean
structure Solution (R : Type) (nc n : ℕ) where
  basis : List (K n)         -- h₁, …, h_r
  rows : List (List (K nc))  -- equations Σⱼ aⱼ cⱼ + Σₗ bₗ dₗ = 0 over C
```

The solutions are `y = Σₗ dₗ hₗ` for the constants `(c, d)` that satisfy the rows. In the model
this holds with `y` in `Model k d` and the constants in `k`, for the field `K (nc + d)`. Rows accumulate unreduced through the
recursion.

* **Linear algebra over `C`** is Hex's row reduction (`HexRowReduce`). Its answers are
  certificates that also hold over `k`: a solution, or a combination of the rows that contradicts
  the system.
* **Constant systems.** `Σⱼ cⱼ aⱼ = 0` with `aⱼ ∈ K n` holds exactly when, over a common
  denominator, it holds for the coefficient of every monomial of the numerators. These are rows
  over `R ⊂ C`.
* **Limited integration and the Risch equation** are `solve` with `c₁ = 1`.

At a step `K = F(θ)`, `solve` is Bronstein's parametric Risch algorithm:

1. **Weak normalization.** `f` becomes `f − q′/q` and `y` becomes `q y`, so that no simple normal
   pole of `f` has a positive integer residue. Let `f = a / d`, let `d₁` be the product of the
   factors of `d` of multiplicity one, `d = d₁ d₂`, `A = a mod d₁` and `B = d₂ D d₁ mod d₁`. At a
   factor `P` of `d₁` the residue of `f` is `c` exactly when `P ∣ A − c B`. So the integers are the
   natural roots of `res_θ(d₁, A − z B)`, and `q = ∏ₙ gcd(A − n B, d₁)ⁿ`. They are found among the
   natural roots of the gcd of the resultants of `d₁`, `A` and `B` with every variable, the
   constants included, at two integer points, which keep every natural root. An algebraic
   constant `α` stays, and the gcd is taken over `ℚ(α)`.
2. **Normal denominator.** Let `d` and `e` be the normal denominators of `f` and of the `gⱼ`, and
   `p = gcd(d, e)`. Every solution times `h = gcd(e, ∂e) / gcd(p, ∂p)` has no normal pole: a pole
   of order `μ` at a normal `P` forces `μ + max(1, ν_P(d)) ≤ ν_P(e)`. Writing `y = q / h` gives
   `a q′ + b q = Σⱼ cⱼ Gⱼ` with `a = d h`, `b = d h f − d h′` and `Gⱼ = d h² gⱼ`.
3. **Special denominator.** For `θ = exp u`, the order of `y` at `θ` is bounded by the orders of
   `b` and the `Gⱼ`. With `b = bₙ / θ^{k_b}`, `θ ∤ bₙ` or `k_b = 0`, and `e` the largest order of a
   pole of a `Gⱼ` at `θ`, a pole of order `t` forces `t + k_b ≤ e`. The exception is `k_b = 0` with
   `−bₙ(0) / a(0) + t u′` a logarithmic derivative; that `t` is the integer `λ` from below. With
   `s` the larger bound, `r = θˢ q` is a polynomial.
4. **Polynomial right side.** The canonical representation writes each `Gⱼ` as `Lⱼ + Fⱼ`, with `Lⱼ`
   a polynomial over a power of `θ` and `Fⱼ` a proper fraction with a normal denominator. The `Fⱼ`
   cancel, which is a constant system. Then `A r′ + B r = Σⱼ cⱼ Hⱼ` with `A = θ^{k_b} a`,
   `B = bₙ − s u′ θ^{k_b} a` and the polynomials `Hⱼ = θ^{s + k_b} Lⱼ`.
5. **Degree bound** of a solution `q` of `a q′ + b q = Σⱼ cⱼ Gⱼ`, with `A = deg a`, `B = deg b`,
   `c = maxⱼ deg Gⱼ` and `α = −lc b / lc a`:

   | `θ` | Case | Bound on `deg q` |
   | --- | --- | --- |
   | primitive | `B > A` | `c − B` |
   | primitive | `B < A − 1` | `max(0, c − A + 1)` |
   | primitive | `B = A − 1` | `max(0, c − A + 1, m)`, `m` the integer with `α = z′ + m θ′` (limited integration below) |
   | primitive | `B = A` | `max(0, c − A + 1, m)`, `m` the integer with `β = z′ + m θ′`, `β = (a_{A−1} lc b / lc a − b_{A−1}) / lc a` |
   | `exp u` | `B > A` | `c − B` |
   | `exp u` | `B < A` | `max(0, c − A)` |
   | `exp u` | `B = A` | `max(0, c − A, −λ)`, `λ` the integer that makes `α + λ u′` a logarithmic derivative below |

   An integer that does not exist, or is negative, drops out of the bound. For `b = 0` the rows
   `B < A − 1` and `B < A` apply.
6. **Rothstein's SPDE** reduces `a` to `1`. Where `gcd(a, b)` must divide the right side, that is a
   constant system. Then `q = a h + Σⱼ cⱼ rⱼ` with `b rⱼ + a sⱼ = Gⱼ`, and `h` solves
   `a h′ + (b + a′) h = Σⱼ cⱼ (sⱼ − rⱼ′)` with `deg h ≤ N − deg a`; for `N < deg a`, `h = 0`.
7. **The equation `q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`.**
   * `deg b ≥ 1`: no cancellation. The coefficients of `q` follow from the top by division, and
     the remainder is a constant system.
   * `b ∈ F`, `θ` primitive: from the top, `qᵢ′ + b qᵢ = Gᵢ − (i + 1) θ′ qᵢ₊₁`, each by `solve`
     below.
   * `b ∈ F`, `θ = exp u`: each `qᵢ′ + (b + i u′) qᵢ = Gᵢ` by `solve` below.
   * In both cancellation cases the basis found so far is passed below as parameters, so after
     each coefficient the solutions are reduced: the coefficients `d` of the basis are eliminated
     by the rows, one pivot `x_a = −Σ_{j ≠ a} σⱼ xⱼ` at a time for a row `σ` with `σₐ = 1`. The
     terms in `c` become offsets `Σⱼ cⱼ uⱼ`, which rejoin the basis with parameters equal to `c`.
     Without it the basis doubles with every coefficient.
8. **Assembly.** The polynomial solutions `Σₗ dₗ rₗ` of steps 6 and 7 give the basis
   `rₗ / (θˢ h q)`. The rows are those of steps 4, 6 and 7, and rows that make the coefficients of
   `Σₗ dₗ rₗ` above the degree bound vanish, since a basis element may exceed it.

The integers `λ` of steps 3 and 5 come from `logRelations` below. The level below enters as the
oracles `solve`, `logRelations` and `integrate`, and limited integration and the Risch equation
derived from `solve` meet the specifications that the integration steps assume.

## Specification

* **The model.** For a field `k` that is a `C`-algebra, `Model k n` is the field of rational
  functions in `n` variables over `k`. `modelDer w` is its derivation that vanishes on `k` and
  sends generator `i` to `w i`. `K.val k : K (nc + n) →+* Model k n` sends the generators to
  the variables and each constant variable to its value under `K nc →+* k`. It is injective,
  and `val (der v f) = modelDer (val ∘ v) (val f)` for `v : Fin n → K (nc + n)`.
* **The step in the model.** `Model k (n + 1)` is the field of fractions of `(Model k n)[X]`,
  with `X` the newest generator.
  * When the lower generators keep their derivatives, the derivation is `stepDer`: the
    derivation of `F(θ)` that extends the one of `F` by `θ′`.
  * Step theorems are stated for any field of fractions `L` of `F[X]`.
  * `stepVal` reads `K.stepHom` in the model, so `split f` describes `val f`.
* **Admissible towers.** The generators are independent variables, so each is transcendental
  over the field below. The derivation of a tower `t`, read in its model over `k`, is
  `t.derivation k`, and `t` is admissible over `k`, `Admissible k t`, when it adds no constants:
  `ConstantsAre k (t.derivation k)`, as at height `0`. A Boolean check is proved equivalent, one step at a
  time, when the constants below are `k` and the level below meets its specification: a
  primitive `θ′ = w` is admissible exactly when `w` is not a derivative below, that is when
  `risch 0 w` fails, and `exp u` exactly when `logRelations ⟨0, [u′], [], [[]]⟩ = some [0]`.
* **Liouville forms.** A Liouville form of `f` is an identity `f = Σⱼ cⱼ · uⱼ′/uⱼ + v′` with
  constants `cⱼ`. This is the form in Mathlib's `IsLiouville`. For an admissible tower the
  constants are `k`.
* **Answers are checked.** An answer `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` is differentiated
  without its roots, as the coefficient of `z^{m−1}` in `z Sⱼ′ Sⱼ⁻¹ Rⱼ′ mod Rⱼ`, and compared
  with the integrand. Soundness therefore assumes nothing of the level below, whose answers are
  only candidates. Completeness assumes its specifications.
* **Derivations.** Derivations are over `ℤ`, with the `ℤ`-algebra structure of the field, as
  in Mathlib's `Differential`.
  * A derivation of a field of fractions is built by the quotient rule, from a derivation of
    the ring (`extendFrac`).
  * `Model` is a definition rather than an abbreviation of `FractionRing`. Otherwise the
    `ℤ`-algebra of `FractionRing` would compete with the field's.
  * For the same reason, no derivation is taken on `RatFunc`.

The theorems of the integrator are in `Main.lean`. They are stated with the notions of
`Model/Forms.lean`, for any field `F` with a derivation `D` and without towers or Hex:

* `HasLiouvilleForm D f`: `f = Σⱼ cⱼ · D uⱼ / uⱼ + D v` with constants `cⱼ`.
* `ElementaryForm F`: `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` with `Rⱼ, Sⱼ ∈ F[X]`, and
  `a.Integrates D f`: the roots `β` are constants, no `Sⱼ(β)` vanishes, and
  `D v + Σⱼ Σ β · D (Sⱼ(β)) / Sⱼ(β) = f`. It gives a Liouville form of `f`.
* `IsElementary F E`: `E` is a finite tower of steps over `F`, each finite, or generated by a
  logarithm `θ′ = a′ / a` or an exponential `θ′ = u′ θ` of an element of the field below, and
  each adding no constants. `HasElementaryIntegral D f`: `f` has an antiderivative in an
  elementary extension of `F`.

An answer `e` is read in the model by `e.toModel k`, with each polynomial read by `polyVal`. For
an admissible tower and an algebraically closed `k`:

* `Tower.integrate_sound`: if `t.integrate f = .elementary e`, then
  `(e.toModel k).Integrates (t.derivation k) (val f)`. It needs nothing of the levels below.
* `Tower.integrate_complete`: if `t.integrate f = .nonelementary`, then `val f` has no
  antiderivative in an elementary extension of `Model k n`:
  `¬ HasElementaryIntegral (t.derivation k) (val f)`.
* `Tower.integrate_eq_nonelementary_iff`: `t.integrate f = .nonelementary` exactly when
  `¬ HasElementaryIntegral (t.derivation k) (val f)`.
* `Tower.solve_spec`: `t.solve` returns exactly the solutions `(y, c)` of
  `y′ + f y = Σ cⱼ gⱼ`.

Over `ℚ(γ₁, …, γₘ)`, which is `ℚ` for `m = 0`, the first two hold for every tower that passes
its check `t.admissible`, and every algebraically closed `k` that contains the constants:
`Tower.integrate_sound_transcendental` and `Tower.integrate_complete_transcendental`.

They follow from two theorems of `Level/`:

* `Tower.level_spec`: every level of an admissible tower meets its specification, by
  induction: if a level meets its specification, so does the level after one admissible step,
  `log a` or `exp u`.
* `Tower.admissible_iff`: the check `t.admissible` holds exactly when `t` is admissible, and
  `x` is admissible.

Completeness passes from Liouville forms to elementary integrals by
`hasElementaryIntegral_iff`: in characteristic `0`, `f` has an elementary integral exactly when it
has a Liouville form.

* `IsElementary.hasLiouvilleForm`, Liouville's theorem: an element of `F` with an
  antiderivative in an elementary extension has a Liouville form over `F`. Mathlib supplies the
  algebraic step (`isLiouville_of_finiteDimensional`) and the composition of steps
  (`IsLiouville.trans`). The logarithm and exponential steps are proved here
  (`isLiouville_of_log`, `isLiouville_of_exp`).
* `HasLiouvilleForm.hasElementaryIntegral`, the converse: `f = Σⱼ cⱼ uⱼ′/uⱼ + v′` has the
  antiderivative `v + Σⱼ cⱼ log uⱼ`. Each logarithm is already in the field when `uⱼ′/uⱼ` is a
  derivative there, and otherwise is adjoined in `FracPoly E`, the rational functions over the
  field so far, a logarithm that adds no constants (`noNewConstants_prim`).

## Layout

Each component is a directory with two files.

* `Program.lean` holds the computation on plain data. It contains no theorem, no proposition
  in a type and no proof argument.
* `Proof.lean` holds the theorems and the maps into Mathlib that state them. It also holds each
  definition that cannot be written without a proof: the quotient `K n`, an operation lifted
  to it from representatives, and an instance with laws.

A component may split its proofs by topic into further files beside `Proof.lean`, such as
`Field/Alpha.lean`, `Field/Rep.lean`, `Field/Lift.lean`, `Poly/Last.lean`, `Der/Spec.lean`,
`Step/EvalGen.lean`, `Model/ExtendFrac.lean`,
`Model/ModelDer.lean`, `Model/StepDer.lean`, `Model/Forms.lean`, `Monomial/Tower.lean` and
`Liouville/AdjoinLog.lean`.

`Main.lean`, beside the components, states the theorems of the integrator, each proved in a few
lines from the components. What they use is in `Model/Forms.lean`, `Model/Proof.lean` and
`Elementary.toModel`, besides the programs `Tower`, `Elementary` and `Tower.integrate`.

A program whose code is a choice of implementation is `@[no_expose]`, such as `K.lift`, `K.der`,
`evalGen`, `Monomial.tower` and `Tower.der`. Other
components see its type and its characterization, and only the proofs of its component see its
body, through `import all`. `modelDer` and `stepDer` are `@[no_expose]` as well: their bodies
are constructions, and other files use their specifications.

A program may use what an earlier `Proof.lean` defines. The quotient rule in
`Der/Program.lean`, for example, computes in the field `K n`. A proof may use a later program
that imports little: `Model/Proof.lean` defines `Admissible k t` for the towers of
`Tower/Program.lean`, which needs only `Monomial/Program.lean`.

| Directory | `Program.lean` | `Proof.lean` |
| --- | --- | --- |
| `Lex/` | `lexArray`, the lexicographic order on exponent vectors, variable `0` most significant, read from the arrays in place | `lexArray` is Hex's `Mono.lex` (`lexArray_eq_lex`), so it is a monomial order with Hex's instances |
| `Poly/` | `Poly n`, Hex's `MvPoly` in the order `lexArray`; exact division on its terms, from the leading terms, and by a constant on each coefficient; the checked common divisor, with monomials directly and a test of coprimality at a point; the divisor over `ℤ`, Euclid's algorithm modulo a prime and the heuristic gcd, in one variable and in several; `intGrindCommRing`, Mathlib's `grind` ring on `ℤ`; `toLast`, a polynomial in its last variable, with `ofLast`, `liftLast`, `dropLast` and `degLast` | Hex's derivative is `MvPolynomial.pderiv`; `lift` is the inclusion of the coefficients in variable `0`; in `Last.lean`, `toLast` is Mathlib's view in the last variable (`lastEquiv`), so it adds and multiplies |
| `Field/` | `Alpha p`, the algebraic constant or none (`p = 0`), `isAlphaVar`, the last variable of `K n` for `n ≥ 1` when there is one, and `AlphaFits p n`, room for `α` at the height `n`, in `Alpha.lean`; `Frac n`, a numerator and a denominator in the `n` variables, `α` the last of them, with Henrici's arithmetic, the unit of the denominator normalized, denominators `1` without gcds, and zero and equality decided after reduction modulo `p` in `α` (`reduceAlpha`, `isZeroAlpha`); the inverse of a numerator with `α`, `den s / N`, from `invCofactor`, the last entry `s q + t p = N` of Hex's extended subresultant chain in `α`, once `s q ≡ N ≠ 0` checks modulo `p`; `denLcm`, a common multiple of denominators | in `Rep.lean`, `ZAlpha p = ℤ[t]/(p)`, a domain, `repEval`, which sends `α` to the root of `p` in `ZAlpha p` and the other variables to themselves, and `RepRing p n`, the polynomials over `ℤ` modulo its kernel, a domain, and `RepRing.evalAt`, the evaluation at a point of a commutative ring that sends `α` to a root of `p`; reduction keeps the value, which is `0` for a reduced polynomial only when the polynomial is; without `α`, `repEval` is injective; the quotient `K n`, its `Field` instance, the equivalence `K.equiv` with `KModel p n`, the field of fractions of `RepRing p n`, characteristic `0`, `ofRep` and `ofPoly`, a representative with and without `α`, `gen i` and `alpha`, `lift : K n →+* K (n + 1)`; `K.recast`, a field read at an equal height; `K.withDenMultiple`, a common multiple of the denominators of representatives, for a target with one element; `lift` is `@[no_expose]`, with `lift_mk` and `toModel_lift`; in `Lift.lean`, `lift` is the field `K n` inside `K (n + 1)`: it adds and multiplies, keeps `1` and `α`, and moves each generator `gen i` up to `gen i.succ` (`LiftSpec`), and it is the only such map (`lift_unique`), since a ring homomorphism out of `K n` is determined at the generators and `α` (`K.ringHom_ext`) |
| `Der/` | the derivation of a polynomial, with `α` a constant, the quotient rule | `der` on `K n`, as a `Derivation`, `@[no_expose]` with `der_mk`; it depends only on the value of a representative (`polyDer_congr`); in `Spec.lean`, `der v` by its property: it adds, satisfies Leibniz's rule, and gives each generator `i < ng` the derivative `vᵢ`, each later variable `0` and `α` `0` (`K.DerSpec`), and it is the only such map (`K.der_unique`), since a derivation of `K n` is determined at the variables and `α` (`K.derivation_ext`) |
| `Modular/` | `modPrime`, the prime `2³¹ − 1`; `rootMod`, a root of `p` modulo a prime `q` by Cantor–Zassenhaus, from `gcd(Xᵠ − X, p)` over `𝔽_q` split by `gcd((X + a)^((q − 1)/2) − 1, ·)`, checked by evaluation | `ZMod64 q` a field for `modPrime` and the seven primes below it, each prime by Hex's trial division; `rootMod_spec`, from the check alone; a resultant over `T` is not `0` when its image under a ring map to `ZMod64 q` that keeps the degrees is not (`resultant_ne_zero_of_map`, and `resultant_ne_zero_of_mod` with `T = S`) |
| `Step/` | the view of a polynomial in the newest generator over `K n`, the canonical form, `join`; `coprimeAt`, coprimality by a resultant at a point, modulo `modPrime` first (`modCoprime`), and with an algebraic constant, `alphaCoprimeAt`, the resultant at the point with `α` at a root of `p` modulo one of eight primes; otherwise the canonical form | `stepHom`, `split`, `join (split f) = f`; a nonzero resultant at a point, or modulo `modPrime`, makes the two parts coprime over `K n`; with `α`, the value at the point with `α` at `r` is a ring map `modAlphaHom` from `RepRing p n`, since `r` is a root of `p` modulo `q`, and `RepRing p n` is inside `K n` (`repHom`), so a nonzero resultant modulo `q` makes the two parts coprime (`alphaCoprimeAt_spec`); in `EvalGen.lean`, the interface of `evalGen`, whose body is `@[no_expose]`: it is evaluation at the newest generator `θ`, which adds and multiplies and takes a coefficient `a` to `lift a` and `θ` to `gen 0` (`EvalGenSpec`), it is the only such map (`evalGen_unique`), through the bridge it is Mathlib's `eval₂ liftHom (gen 0)` (`evalGen_eq_eval₂`), so `Σᵢ lift (P.coeff i) θⁱ` (`evalGen_eq_sum`), and it is injective (`evalGen_eq_zero`) |
| `Eval/` | `K.splitValue`, an element at an integer in the newest generator from `split`; `Frac.valueNewest`, the same on a representative, `P(t) / Q(t)` when `Q(t) ≠ 0` and no value when only `Q(t)` vanishes, with `0` tested modulo `p`, and no value when the newest variable is `α` | the elements `x` with `x ε(D) = ε(N)` for `D(t) ≠ 0`, for an injective `ε : F[X] →+* L`, form a subring on which `N(t) / D(t)` is a ring homomorphism; the value from `split` is that value; on a representative it is the value from `split`, so it lifts to `K.valueNewest` |
| `Gcd/` | `toMonic`, a polynomial over a field divided by its leading coefficient; `gcdMonic`, Euclid's algorithm with monic remainders | the divisors of `gcdMonic p q` are the common divisors of `p` and `q`, since each step multiplies the divisor by a nonzero constant and reduces modulo it, and `q.size + 1` steps suffice; so it is associated with Mathlib's gcd |
| `Constants/` | the value of a row at a vector; the natural roots of a polynomial over `ℚ`: the root of a linear one, or those below the bound at which its leading term dominates, found by doubling; `Frac.coordPoly`, the coordinates of a constant of `K 1 = ℚ(α)` in `1, α, …, α^{e−1}` | the coordinates are exact (`Frac.coordPoly_spec`), and the rows they give hold exactly when the combination is `0` (`K.coords_rows_iff`); `K.toRat`, the rational value of a constant of `K 0 = ℚ` (`K.ratEquiv`); an integer vector from a rational one by a common denominator; the natural roots over `ℚ` are exact, since no root reaches a bound at which the leading term dominates |
| `Model/` | none | `Model k n`; in `ExtendFrac.lean`, the extension of a derivation of a domain to its field of fractions by the quotient rule (`extendFrac`), the only derivation that agrees with it on the domain; in `ModelDer.lean`, `modelDer`, the one derivation that vanishes on `k` and sends generator `i` to `w i` (`ModelDerSpec`, `modelDer_unique`), built as `extendFrac` of `mkDerivation`; in `StepDer.lean`, `stepDer D θ′`, the one derivation of `F(θ)` that extends `D` and sends `θ` to `θ′` (`StepDerSpec`, `stepDer_unique`), built as `extendFrac` of `D` on the coefficients plus `p′(θ) θ′`; `K.val`, which sends `α` to the image of its root in `k` (`K.val_alpha`), and `val_der`, the step in the model (`modelDer_step`, `stepVal`); the derivation of a tower of `Tower/` in the model (`Tower.derivation`), one generator at a time by `stepDer`, and by its property, level by level: `k` has derivative `0` and `x′ = 1`, `(log a)′ = a′ / a` and `(exp u)′ = u′ exp u`, and each level extends the one below (`Tower.DerivationSpec`); it is the only one (`Tower.derivation_unique`, by `stepDer_unique`: a derivation of `F(θ)` is fixed by its values on `F` and at `θ`); its admissibility (`Admissible k t`); `polyVal`, a polynomial over the field of a tower read in the model; in `Forms.lean`, for any field with a derivation: `ConstantsAre`, Liouville forms (`HasLiouvilleForm`), elementary forms `v + Σⱼ Σ_{Rⱼ(β) = 0} β log Sⱼ(β)` with `Integrates`, which gives a Liouville form, and elementary extensions (`IsElementary`) with `HasElementaryIntegral` |
| `Monomial/` | the newest generator as a primitive or hyperexponential monomial, the derivatives `tower` of the generators of `F(θ)`, the derivation `polyD` of `F[θ]` | `polyD` is the derivation of the tower on polynomials in `θ`; in `Tower.lean`, the interface of the derivatives `tower` of the generators of `F(θ)`, whose body is `@[no_expose]`: `θ′` for `θ` and the lift of `v i` below it (`tower_zero`, `tower_succ`); in the model their derivation is the step derivation with `θ′` (`modelDer_tower`), so it restricts to the one of `F` (`K.der_tower_lift`); `tower` gives `θ′` for `θ` and its derivation extends the one of `F` (`TowerSpec`), and it is the only one (`tower_unique`) |
| `Tower/` | `Tower`: `x`, then logarithms `log a` and exponentials `exp u`; the derivatives of the generators `Tower.der`, whose body is `@[no_expose]`, and `Tower.derArray` computing each once | `derArray` holds the derivatives; the interface of `Tower.der`: its equations (`Tower.der_x`, `Tower.der_log`, `Tower.der_exp`), and its property, generator by generator: `x′ = 1`, `(log a)′ = a′ / a` and `(exp u)′ = u′ exp u` with `a′` and `u′` in the field below, and the generators below keep their derivatives (`Tower.DerSpec`); it is the only one (`Tower.der_unique`), and the derivation of each level extends the one below (`Tower.der_log_lift`, `Tower.der_exp_lift`); in the model, `Tower.derivation` gives generator `i` the derivative `t.der i` (`Tower.derivation_eq_modelDer`, `Tower.admissible_iff_modelDer`) |
| `Hermite/` | the canonical representation, Yun's squarefree factorization, Hermite reduction; Bézout steps from Hex's extended Euclidean algorithm with monic remainders; every exact division and the simplicity of the result checked | `f = D g + h + r` for every result, with the special part of degree below `k`; the canonical representation has a proper normal part; when every squarefree normal polynomial is coprime to its derivative, as in an admissible tower, the checks pass and `hermiteReduce` never fails |
| `Resultant/` | `constZ`, `subZMul`: `d` and `A − z B` with coefficients in `F[z]`; `resScaled`, `res_θ(d, A − z B)` read off `res_θ(c d, e A − z e B)` | their coefficients and values at a point; `resScaled c e` is the resultant for nonzero `c` and `e`, by `resultant_scale_C`; `resZ`, at multiples of the denominators of representatives |
| `LogPart/` | the Rothstein–Trager resultant `r` and its test, above the constants first from `resAbove` with the exact `r` when that logarithmic part fails its checks; Euclid's algorithm for `d` and `a − z D d` over `F[z]/(Q)`, for the squarefree part `Q` of `r`, splitting `Q` where a leading coefficient is a zero divisor, which gives the pairs `(Rᵢ, Sᵢ)`; and `L = Σᵢ Σ_{Rᵢ(α) = 0} α Sᵢ(α)′/Sᵢ(α)` computed without the roots, as the coefficient of `z^{m−1}` in `z Sᵢ′ Sᵢ⁻¹ Rᵢ′ mod Rᵢ` | the sum over roots as that coefficient; `h − L` a polynomial, and `L` the sum over the residues in `k`, from any `r` (`logPartWith_spec`); only the exact `r` answers `nonconstant` or `failed` (`logPart_eq`) |
| `LogRelations/` | `LogProblem`; `Σₖ cₖ ℓₖ′/ℓₖ`; `eliminate`, rows over `ℚ` at `(1, λ)` solved by Hex's row reduction, with the problem in the free coordinates (`LogProblem.subst`) and the integral back substitution; the rows over `ℚ` of rows over `C`; `logRelations` at the constants | every rational solution of the rows is `λ₀ + Σₗ μₗ Nₗ` with `μ` its free coordinates, so integral with it and determined by it; a unique integer solution leaves no basis; the substituted problem at `μ` is the problem at `λ`; at a rational vector the rows over `ℚ` hold exactly when the rows over `C` do; well-formed problems, kept well formed by the substitution; at the constants the answer is exactly the unique integer solution |
| `LogStep/` | the shape of `b` and the `wⱼ` at a step over a common denominator `M = S d`, with `d` the squarefree part of its normal part, and its rows; the quotients after the substitution; the check of the logarithm arguments | for `θ′` of degree at most `1` a logarithmic derivative is `κ + R / E` with `deg R < deg E`, integral at a special irreducible and with at most a simple pole at a normal one, so it meets the rows; where they hold, `Σᵢ cᵢ gᵢ = (Σᵢ cᵢ Qᵢ) / d` with `deg Σᵢ cᵢ Qᵢ ≤ deg d`, and `d` is squarefree and normal; the check gives no normal pole, and passes on a well-formed problem in an admissible tower; elimination by rows that every solution meets keeps the solutions and their uniqueness |
| `LogResidue/` | the pieces of `d`, by `gcd`s with the chains of the numerators and denominators of the `ℓₖ`; on each piece `Q`, `D d` inverted modulo `Q`, the residues `γⱼ(Q) = Qⱼ / D d mod Q` checked to be constants, `S = res_θ(Q, Q_b − z D d)` made monic and checked to have constant coefficients, and the representative `ρ_Q` from the integer roots of `N^N S(ρ̄ + z / N)`; the rows `ρ_Q − e_Q + Σⱼ λⱼ γⱼ(Q) = 0` at `(1, e, λ)` | the pieces divide `d`, cover its roots and fix the order of every `ℓₖ`; every root of `S` is `ρ_Q` plus an integer, and the check passes when the roots are constants differing by integers; where the rows hold at integers every residue is an integer, and `x − κ + E w` is a logarithmic derivative; in an admissible tower, when no `wⱼ − Σₖ cⱼₖ ℓₖ′/ℓₖ` has a normal pole, as the check of the logarithm arguments gives, every piece passes its checks and every solution meets the rows |
| `LogRecursion/` | the residue unknowns placed first with `w = 0` and the residue rows eliminated; the polynomial parts `Q_{deg d} / lc d` with the leading coefficients of the `ℓₖ` as the problem below; at `exp u` a new unknown with `u′`, at `log a` the argument `a` with the multiples of `a′/a` from limited integration below, checked to be constants; the back substitution through both eliminations; `logRelationsStep` | where the residue rows hold at integers, `x(λ)` is a logarithmic derivative when its polynomial part plus an integer multiple of `θ′/θ` is one below, so every answer is a solution; an element of `F` that is a logarithmic derivative in `F(θ)` is one in `F` up to such a multiple, so every solution goes down to one below; in an admissible tower the problem below of a well-formed problem is well formed at `log a` and `exp u`, and at `x` the constants decide every problem; a unique solution stays unique below; so the answer to a well-formed problem is its only solution, and a unique solution is found |
| `Admissible/` | `stepAdmissible`, the check that a step adds no constants: for a primitive `θ′ = w`, the Risch equation `y′ = w` below has no solution; for `θ′ = w θ`, `logRelations` below answers `[0]` for `⟨0, [w], [], [[]]⟩` | with the constants `k` below, a primitive `θ` adds no constants exactly when `w` is not a derivative, since then a nonconstant polynomial has `D p ≠ 0`, every irreducible is normal and a constant has no pole; `θ′ = w θ` adds none exactly when only `λ = 0` makes `λ w` a logarithmic derivative, since then every `P` with `P(0) ≠ 0` is normal and a constant is a Laurent polynomial of one term; the check passes exactly then, by the specification of the level below, at `exp u` with `w = u′`; the constants of height `0` are `k` |
| `Level/` | `Level`, and its oracles `Level.below` through `Below.ofSolve`; the level of the constants, one step with the level below as oracles, the level of `x` and `Tower.level`; the check `Tower.admissible`; `Tower.integrate` and `Tower.solve` | the level of the constants meets its specification, and so does the level after one admissible step, a logarithm of a nonzero argument, so every level of an admissible tower does; an answer of integration passes the check of its derivative in every tower, so it integrates the integrand in an admissible one; `nonelementary` means no Liouville form, and `solve` is exact; the check holds exactly for admissible towers, and `x` is admissible |
| `Liouville/` | none | `F(θ)` with `θ` transcendental and no new constants is a field of fractions of `F[X]` with the derivation `stepDer`, and a transcendental logarithm or exponential is a Liouville extension, by the coefficient problems of `Reduced/`; elementary extensions, towers of algebraic, logarithmic and exponential steps adding no constants, are Liouville, with Mathlib's algebraic step and composition; so an element with no Liouville form has no antiderivative in an elementary extension; in `AdjoinLog.lean`, the converse: a Liouville form gives an elementary integral, by adjoining its logarithms one at a time in `FracPoly E`, so `HasElementaryIntegral` is `HasLiouvilleForm` (`hasElementaryIntegral_iff`) |
| `Elementary/` | answers `v + Σⱼ Σ_{Rⱼ(α) = 0} α log Sⱼ(α)` and their derivative computed without the roots; `Below`, the level below as oracles: limited integration, the Risch equation `y′ + f y = g`, `integrate`, `solve` and `logRelations`; `Below.ofSolve`, with the first two derived from `solve` | an answer read in the model (`Elementary.toModel`) that passes the check integrates the integrand, so it is a Liouville form of it; `Below.Spec`, the specification of the level below, which the level of the constants meets, and `Below.ofSolve` meets when `solve`, `integrate` and `logRelations` meet theirs; the answer a step assembles passes the check, the log terms of the logarithmic part with the computation of `logDeriv` and those from below once lifted |
| `Primitive/` | the polynomial part for a primitive `θ`, by limited integration below; integration at a primitive step | its answers pass the check; when the level below meets its specification and `θ` is `x` over the constants or a logarithm, the coefficient problems of `Reduced/` are solved below and `nonelementary` means no Liouville form |
| `Hyperexp/` | the Laurent part `Σᵢ pᵢ θⁱ` for a hyperexponential `θ` with `θ′ = w₀ θ`, each power `i ≠ 0` integrated as `yᵢ θⁱ` with `yᵢ′ + i w₀ yᵢ = pᵢ` from the Risch equation below, and `p₀` integrated below; integration at a hyperexponential step | its answers pass the check; when the level below meets its specification and `θ = exp u`, the Risch equations of `Reduced/` are solved below, `p₀` is integrated below, and `nonelementary` means no Liouville form |
| `Solve/` | `Solution`; `solveRows`, a solution of rows over `C` with given first coordinates, by `HexRowReduce`; `K.ofBase`, a constant of `C` in `K n`; `constRows`, constant systems through `split` down the tower to the height `nc`; `constValue`, a constant of `K n` in `C`; `ratRows`, the rational relations among constants of `ℚ(γ₁, …, γₘ)`, from `constRows` read in `ℚ`, or of `ℚ(γ₁, …, γₘ)(α)`, from `constRows` read in the coordinates of `ℚ(α)`; `natValue`, the natural number equal to a constant of `C`, and `natRoots`, the natural roots of `Σ cⱼ zʲ` over `C`, from a nonzero row; `natRootsK`, the natural roots of a polynomial over `K n`; limited integration and the Risch equation from `solve`; `solve` at the constants | `Solution.Exact`, the specification of `solve`; the answers of `solveRows` are certificates over any field that contains `C`; constant systems, `constValue` and `natRootsK` are exact; the law of `ratRows`, by `constRows_spec` over `ℚ` or `ℚ(α)`, and the rational relations in a field of characteristic zero; `natValue` finds every natural number, and `natRoots` exactly the natural roots; the derived oracles are sound and complete; `solve` at the constants is exact |
| `ParamRde/` | `solveStep`, `solve` at a step: `normalReduce`, `specialReduce`, `degreeBound` and `polyRdeA`, with the basis `rₗ / (θˢ h q)` and rows for the coefficients above the bound | exact at one step in an admissible tower when the level below meets its specification: a solution gives a polynomial `θˢ h q y` within the degree bound, and each reduction is an equivalence |
| `PolyRde/` | `q′ + b q = Σⱼ cⱼ Gⱼ` for `q ∈ F[θ]` with `deg q ≤ N`: division from the top for `deg b ≥ 1`, and for `b ∈ F` the coefficients from the top by `solve` below, each step reduced by eliminating the coefficients of the basis with the rows; `a q′ + b q = Σⱼ cⱼ Gⱼ` by Rothstein's SPDE: divide out `gcd(a, b)`, then `q = a h + Σⱼ cⱼ rⱼ` from `b rⱼ + a sⱼ = Gⱼ` | exact for every `N`: a solution minus the quotients would have its leading coefficient where the remainders vanish, and the coefficients from the top keep an invariant, which the reduction keeps since an elimination step loses a coordinate of every solution and gives it back as `−Σ_{j ≠ a} σⱼ xⱼ` (`reduce_values`); SPDE by coprimality of `a` and `b`, each step lowering the bound by `deg a ≥ 1` |
| `Specialize/` | `valueAbove`, every variable above a height `b` at an integer point, the newest first; `valuesAt`, the values in `K b` of `d`, `A` and `B` when the degrees in `θ` are kept; `resAtPoints`, the gcd of the nonzero resultants of the values at two points, or the first alone when the values agree; `natRootsAbove`, the natural roots of that gcd, or of the resultant itself; `resNatRoots`, `natRootsAbove` at `K 0 = ℚ`, or at `K 1 = ℚ(α)` with an algebraic constant; `liftAbove` and `resAbove`, the monic resultant with only the variables above the constants at a point, read in `K n` | at `z = c` the resultant is the Sylvester determinant of `d` and `A − c B` at the degrees in `θ`; over the subring of `Eval/` it maps to the determinant of the values, by `resultant_map_map`, one variable at a time, each at a height of at least `b`, which has room for `α` (`AlphaFits.of_le`); so every natural root of `res_θ(d, A − z B) ≠ 0` is among `natRootsAbove` and `resNatRoots` |
| `Denominator/` | the weak normalizer `q = ∏ₙ gcd(A − n B, d₁)ⁿ` over the positive candidates of `resNatRoots`; the normal denominator `h = gcd(e, ∂e) / gcd(p, ∂p)`; the reduced equation `a z′ + b z = Σⱼ cⱼ Gⱼ` for `z = h q y` | at a normal irreducible `P`, orders are multiplicities of a root of `P`; `f − q′/q` has no positive integer residue at a simple pole; for a weakly normalized `f`, a pole of order `μ` of a solution forces `μ + max(1, ν_P(d)) ≤ ν_P(e)`, so `h y` has no normal pole; the reduced equation is equivalent, with `a(0) ≠ 0` for `θ = exp u`, and in an admissible tower `z` is a polynomial, divided by a power of `θ` for `θ = exp u` |
| `Special/` | the Laurent parts and proper fractions of the right sides from the canonical representation, and their rows; `b = bₙ / θ^{k_b}` reduced; the special denominator `θˢ`, with the integer from `logRelations` below; the polynomial equation `A r′ + B r = Σⱼ cⱼ Hⱼ` for `r = θˢ z` | a combination of proper fractions with normal denominators is `0` once it is a polynomial over a power of `θ`; given the rows, the polynomial equation is equivalent; for `θ = exp u` in an admissible tower, every solution has `θˢ z` a polynomial: a pole above the bound leaves `θ` dividing the lowest term, unless `−bₙ(0) / a(0) + t u′` is a logarithmic derivative, and then `t` comes from `logRelations` |
| `Bound/` | `degreeBound`, a bound on `deg q` for `a q′ + b q = Σⱼ cⱼ Gⱼ` from `deg a`, `deg b` and the `deg Gⱼ`, with the natural numbers from limited integration and `logRelations` below | in an admissible tower, every solution in the model is within the bound: the coefficients of degree `deg a + deg q` and `deg a + deg q − 1` vanish above the `Gⱼ` unless an equation below holds, since `θ′` is not a derivative for a primitive `θ`, `y θⁿ` is not a constant for `θ = exp u`, and the integer from `logRelations` is unique |
| `Normal/` | none | for a step `F(θ)` with no new constants: the normal polynomials of a primitive or hyperexponential `θ`, orders at an irreducible, and the poles of derivatives; at a normal `P`, a Liouville form has no pole of its potential and a constant residue |
| `Reduced/` | none | a polynomial, for a primitive `θ`, or a Laurent polynomial, for a hyperexponential `θ`, has a Liouville form only as `D q + g`, or `D q + g + c w`, with `q` of the same kind and `g` a Liouville form over `F`; its coefficient problems below are solvable; the residue at a normal `P` dividing a squarefree denominator is a constant |
| `Squarefree/` | none, Yun's algorithm is in `Hermite/` | root multiplicities over an algebraic closure, through which divisibility, coprimality, squarefreeness and the gcd are read; the squarefree part `f / gcd(f, f′)` and Yun's factorization are correct in characteristic `0` |
| `Residue/` | none | the resultant of `logPart` in an algebraic closure, `lc(d)ᴺ ∏_{d(β) = 0} (a(β) − z (D d)(β))`, from Hex's specialization of resultants at every point of `K n`; at each root `β` the residue `a(β) / (D d)(β)` is a constant, in `k` for an admissible tower; so when the integrand has a Liouville form the monic resultant has constant coefficients and `logPart` does not answer `nonconstant` |
| `Euclid/` | none, Euclid's algorithm over `F[z]/(Q)` is in `LogPart/` | at every root `α` of the modulus in the model, each step acts on the polynomials at `z = α` as Euclid's algorithm over the model; the factors multiply to the modulus up to a unit, and at each root `α` of its factor a remainder `G` is nonzero with exactly the common divisors of the two inputs at `α` |
| `Simple/` | none | a simple `a / d` is a polynomial plus `Σ α D G_α / G_α` when the `α` are distinct constants of `F`, each `G_α` divides `d` and `a − α D d`, and every root of `d` is a root of some `G_α`; in an admissible tower a monic resultant with constant coefficients splits over `k`, its squarefree part has the residues as simple roots, the checks of `logTerms`, `logDeriv` and `h − L` pass, and `logPart` never fails |

Later stages add one directory per algorithm of the recursion, in the same shape. Hex's
correspondence `DensePoly ↔ Polynomial`, its Euclidean algorithm, the recursive view of `MvPoly`
and the specialization of resultants come from Hex's own theory: `HexPolyTheory`,
`HexMvPolyTheory` and `HexResultantTheory`. `Bridge/` holds, in the namespace `Bridge`, what
their public API lacks: `Bridge/Extra.lean` coefficient maps, exact division and the equation of
the recursive view's comparison map, and `Bridge/Resultant.lean` the outer degree of a
specialization and the scaling of a resultant by constants.

## Plan and status

| Stage | Contents | Done when | Status |
| --- | --- | --- | --- |
| 0 | this design | reviewed | done |
| 1 | `Poly/`, `Field/`, `Der/`, `Step/`: `K n` on `MvPoly`, the checked common divisor, the `Field` instance, the equivalence, `split`, `join`, `der` | laws proved; compiled timings of `+`, `×`, `⁻¹` and `D` at heights up to 3 recorded here | done; timings below |
| 2 | `Constants/`: `RationalRelations`, its law, `ℤ` | the rows proved for `ℤ` | done |
| 3 | `Model/`: the model, `val`, the step in the model, admissibility, Liouville forms | `val` is an injective hom commuting with `der` | done |
| 4a | `Monomial/`, `Hermite/`: the derivation of `F[θ]`, the canonical representation, Yun's squarefree factorization, Hermite reduction with checked steps | `f = D g + h + r` whenever a result is returned, with `h` simple and `r` reduced | done |
| 4b | `LogPart/`: the Rothstein–Trager resultant, the test that its roots are constants, Euclid's algorithm over `F[z]/(Q)` for the pairs `(Rᵢ, Sᵢ)`, the derivative `L` of the logarithmic part, and the check that `h − L` is a polynomial | `h = (h − L) + Σᵢ Σ_{Rᵢ(α) = 0} α Sᵢ(α)′/Sᵢ(α)` in the model, with every residue in `k` | done |
| 4c | `Elementary/`, `Primitive/`: answers and their check, the oracles of the level below, the polynomial part for a primitive `θ`, integration at a primitive step | every elementary answer a Liouville form, with nothing assumed below | done |
| 4d | `Hyperexp/`: the Laurent part for a hyperexponential `θ`, by the Risch equation below, and integration at a hyperexponential step | every elementary answer a Liouville form, with nothing assumed below | done |
| 4e1 | `Normal/`: normal polynomials, orders at an irreducible, the poles of derivatives | at a normal `P`, a Liouville form has no pole of its potential and a constant residue | done |
| 4e2 | `Reduced/`: Liouville forms of reduced elements, and the residue criterion | a reduced element has a Liouville form only with a reduced potential and logarithms over `F`, and its coefficient problems below are solvable | done |
| 4e3 | `Squarefree/`, `Hermite/`: Yun's squarefree factorization correct, the Hex checks of Hermite reduction passing, normality from admissibility | in an admissible tower `hermiteReduce` never fails | done |
| 4e4 | `Residue/`, `Bridge/Resultant.lean`: Hex's specialization of resultants; `res(d, a − z Dd)` as a product over the roots of `d`; the residues constant | `nonconstant` means no Liouville form | done |
| 4e5 | `Euclid/`, `Simple/`: Euclid's algorithm over `F[z]/(Q)` correct at every root of `Q`; a simple element with constant residues as a polynomial plus its logarithmic part; the checks of `logPart` passing | in an admissible tower `logPart` never fails | done |
| 4e6 | `Elementary/`, `Primitive/`, `Hyperexp/`: `Below.Spec`, the specification of the level below; the assembled answers passing the check; the steps complete | `nonelementary` at a step means no Liouville form | done |
| 5a | `Solve/`: `Solution` and its specification; linear algebra over `C` by `HexRowReduce`, with certificates; limited integration and the Risch equation from `solve`; `solve` at the constants | the derived oracles meet `Below.Spec`, and `solve` at the constants is exact | done |
| 5b | `Solve/`, `PolyRde/`: constant systems; `q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N`: no cancellation, and the cancellation cases by `solve` below | exact for every `N` | done |
| 5c | `PolyRde/`: Rothstein's SPDE, reducing `a q′ + b q = Σⱼ cⱼ Gⱼ` to `a = 1` | `a q′ + b q = Σⱼ cⱼ Gⱼ` with `deg q ≤ N` exact | done |
| 5d | `Bound/`, `Constants/`: degree bounds; `logRelations` below as an oracle; natural numbers among the constants from the rows of `C` | every solution of `a q′ + b q = Σⱼ cⱼ Gⱼ` within the bound | done |
| 5e | `Denominator/`, `Constants/`, `Solve/`: weak normalization, with natural roots from the rows; normal denominators | every solution within the normal denominator | done |
| 5f | `Special/`: special denominators; the polynomial right side | every solution within the special denominator | done |
| 5g | `ParamRde/`: `solve` at a step | `solve` proved exact at one step | done |
| 6a | `LogRelations/`, `Elementary/`: `LogProblem` with logarithm arguments; elimination of rows over `ℚ` by Hex's row reduction; `logRelations` at the constants; the specification with uniqueness | elimination exact on integer solutions; `logRelations` at the constants exact; `solve` adapted | done |
| 6b | `LogStep/`: the Laurent part and simple poles as the shape rows over a common denominator; the check of the logarithm arguments | a logarithmic derivative meets the rows, and after them `b` and the `wⱼ` are simple | done |
| 6c | `LogResidue/`: the pieces, the residues on each piece, integer residues as rows | a logarithmic derivative meets the rows, and with them the normal part is a logarithmic derivative | done |
| 6d | `LogRecursion/`: the recursion at `x`, `log a` and `exp u`; `logRelations` at a step | the specification met at one admissible step | done |
| 6e | `Admissible/`: the check of a step | equivalent to no new constants | done |
| 7 | `Level/`: `Level`, `Tower.level`, the induction | `Tower.level_spec`, `integrate_sound`, `integrate_complete`, `solve_spec` | done |
| 8 | `Liouville/`: Liouville's theorem for the logarithm and exponential steps | no elementary antiderivative after `nonelementary` | done |
| 9 | `NumField/`, `ConstantFields/`: `ℚ(γ₁, …, γₘ)`, number fields and algebraic numbers as constants; a benchmark driver with one verified integrator per constant field, in [`RischExpLogFrontend/`](../RischExpLogFrontend/README.md) | instances lawful; Hebisch cases measured at 1 s | done |
| 10 | `PolyRde/`: the solutions of each coefficient step reduced to a basis of their solution space before the next | the basis within the parameters plus one; the Hebisch timeouts measured again | done; `solve (−1) [xᵏ log x]` over `ℚ(x, log x)` keeps a basis of one element, and the Hebisch suite verifies 9,649 of 10,335 |
| 11 | `Poly/`, `Step/`, `Level/`, `Hermite/`: coprimality by a resultant at a point, in the checked common divisor and in `split`; common divisors with a normalized leading coefficient; the derivatives of the generators computed once per level; Hex's gcd without cofactors, and one cofactor where one is used | `split` proved as before; the Hebisch timeouts measured again | done; the Hebisch suite verifies 10,034 of 10,335 |
| 12 | Constants as variables: `C = K nc`, the last `nc` variables of each field, with derivative `0`. The programs at one height `n`, with `nc` an index of the structures that store constants, derivations on the generators, and `K.ofBase` and `constRows` reading the constants at the height `nc` with `K.recast`; towers by their number of generators `d`, with the field `K (nc + d)`; `K.val k : K (nc + d) →+* Model k d`, the constant variables in `k`. `ℚ(γ₁, …, γₘ)` over `R = ℤ`, and `ℚ` its case `m = 0`, with one rows instance on `K m`. Removed: the coefficient field `K m` and its rows through `K.toBase`, the rows of `ℤ` and `K 0`, and the frontend's separate version over `ℚ` | the theorems of towers, levels and constants stated in the model at `nc + d` and proved; the Hebisch suite measured again | done; the Hebisch suite verifies 10,142 of 10,335, with a median of 5 ms for a verified case |
| 13 | `Constants/`: the natural roots of a row polynomial, the root of a linear one directly and otherwise those below the first `B` of `1, 2, 4, …` at which the leading term dominates, with the bound from the coefficients as the fallback | `natRootsQ_mem` proved as before; the Hebisch timeouts measured again | done; three timeouts in weak normalization verify, and with the frontend the suite verifies 10,235 of 10,335 |
| 14 | `Poly/`: the common divisor in one variable from a data class with one instance for each coefficient ring and none in general; over `ℤ`, coprimality modulo a prime, then the heuristic gcd from the values at a large integer, then the subresultant chain | the proofs unchanged, since every divisor is checked by exact division; the Hebisch timeouts measured again | done; with the frontend the suite verifies 10,249 of 10,335 |
| 15 | `Poly/`: `PolyGcd`, the class of row 14 for every number of variables, asked after the tests for zero, units and monomials, with monomials taken directly; over `ℤ`, the degree of the gcd modulo one prime in one variable, with a division check when it is the degree of the smaller polynomial, and the heuristic gcd of Char, Geddes and Gonnet in several, with one polynomial taken when it seems to divide the other | the proofs unchanged, since every divisor is checked by exact division; the Hebisch timeouts profiled and the suite measured again | done; the share of the common divisor in the remaining timeouts falls from 0.70 to 0.28, and with the frontend the suite verifies 10,262 of 10,335 |
| 16 | `Resultant/`, `Field/`: `res_θ(d, A − z B)` over cleared denominators, with the multiples of the denominators taken from representatives read into the subtype of the resultant, in weak normalization, the Rothstein–Trager test and the residues of `LogResidue/` | the proofs take the resultant unchanged, by `resZ_eq`; the suite measured at the same time as the previous version | done; the share of fraction reduction in the time of the resultant falls from 0.40 to under 0.01, and with the frontend the suite verifies 10,265 of 10,335, against 10,262, with no case lost and the cases above 100 ms 16% faster |
| 17 | `Eval/`, `Specialize/`, `Denominator/`: the natural roots of `res_θ(d₁, A − z B)` in weak normalization from its values at two integer points, every variable at an integer, the constants included: one variable at a time from the newest, `P(t) / Q(t)` on the representative and `split` only when both vanish; the natural roots of the gcd of the two resultants, read in `K nc`, and the resultant itself when a point fails or there is no variable | `weakNormalizer_spec` proved as before, every natural root of the resultant being a root at both points; the timeouts and the suite measured at the same time as the previous version | done; of the 35 remaining timeouts, 26 verify within 10 s against 20, with 4197 and 8067 24 and 4 times faster, and with the frontend the suite verifies 10,265 of 10,335, against 10,262, gaining 4197, 4619 and 8193 and losing none, with the cases above 100 ms 8% faster |
| 18 | `Hermite/`: the Bézout steps of Hermite reduction and Rothstein's SPDE from Hex's extended Euclidean algorithm with monic remainders, `xgcdLeftMonic`, and without a final check, since `b p + c q = r` follows from the Bézout identity once the gcd is a constant | `solveBezout_spec`, `solveBezout_fst_degree` and `solveBezout_isSome` proved from `xgcdLeftMonic_bezout` and `xgcdLeftMonic_dvd`; the suite measured at the same time as the previous version | done; the 11 remaining timeouts led by Bézout steps are 1.14 to 1.89 times faster, and with the frontend the suite verifies 10,270 of 10,335, against 10,268, gaining 8812 and 8896 and losing none, with the cases above 100 ms 6% faster |
| 19 | `Gcd/`: `gcdMonic`, Euclid's algorithm with monic remainders, for every gcd of `DensePoly (K n)` but the canonical form of `split`: squarefree parts, Yun's factors, coprimality, weak normalization, normal denominators, Rothstein's SPDE, the Rothstein–Trager squarefree part and its Euclid over `F[z]/(Q)`, the pieces of `LogResidue/`, and the gcd of the two resultants of `Specialize/` | `toPolynomial_gcdMonic_associated`, and the proofs at the call sites through the same lemmas as for Hex's gcd; the suite measured at the same time as the previous version | done; of the 27 remaining timeouts, 26 verify within 10 s against 18, most within 0.1 s, and with the frontend the suite verifies 10,292 of 10,335, against 10,270, gaining 22 and losing none, with the cases above 100 ms 2.7 times faster and the total time of integration falling from 105 to 79 s |
| 20 | `Specialize/`, `LogPart/`: the Rothstein–Trager resultant above the constants first at a point of the variables above them, which leaves a resultant with constant coefficients unchanged; the logarithmic part from it when it passes its checks, and otherwise from the exact resultant | `logPartWith_spec` for any `r`, and the completeness theorems for the exact resultant, since only it answers `nonconstant` or `failed`; the suite measured at the same time as the previous version | done; 3377 falls from 1.0 s to 0.21 s and 5478 from over 10 s to 4.4 s, and with the frontend the suite verifies 10,293 of 10,335, against 10,292, gaining 3377 and losing none, with the cases above 100 ms 20% faster |
| 21 | `LogPart/`, `LogResidue/`, `Elementary/`: the inverses modulo a polynomial, in Euclid's algorithm over `F[z]/(Q)`, the derivative of the log terms, the residues on a piece and the check of an answer, from Hex's extended Euclidean algorithm with monic remainders, `xgcdLeftMonic` | `xgcd_inv` and the inverse step of `gcdMod` proved from `xgcdLeftMonic_bezout` and `xgcdLeftMonic_dvd`; the suite measured at the same time as the previous version | done; 5478 falls from 4.4 to 2.0 s and 8212 from 0.65 to 0.41 s, and with the frontend the suite verifies 10,293 of 10,335, as before, with the cases above 100 ms 6% faster |
| 22 | `Field/`: `Frac.sameValue` decides a comparison with `0` from the term counts of the numerators and denominators before it normalizes and multiplies across | `sameValue_iff`, a fraction being `0` exactly when its numerator or its denominator has no term; the suite measured at the same time as the previous version | done; the eliminations of `PolyRde/` are 1.6 to 1.8 times faster, and with the frontend the suite verifies 10,293 of 10,335, as before, with the cases above 20 ms 1.15 times faster and the total time of integration falling from 80 to 69 s |
| 23 | `Poly/`: exact division on Hex's terms in the lexicographic order, from the leading terms of the remainders, instead of Hex's dense division in variable `0` over the other variables, whose every zero test of a coefficient compared term lists | none needed, since no proof unfolds `exactDiv` and every use checks the quotient by multiplying back; the suite measured at the same time as the previous version | done; 8149 falls from 4.9 s to 36 ms and 8212 from 0.41 to 0.14 s, and with the frontend the suite verifies 10,295 of 10,335, against 10,293, gaining 350 and 8149 and losing none, with the cases above 20 ms 1.73 times faster and the total time of integration falling from 68 to 43 s and of building from 20 to 13 s |
| 24 | `Lex/`, `Poly/`: `Poly n` in the order `lexArray`, Hex's lexicographic order read from the exponent arrays in place, instead of `Mono.lex`, which compares their lists and so builds two lists at every comparison in the tree of terms | `lexArray_eq_lex`, and from it Hex's instances of a monomial order; the proofs unchanged but for the four comparators they name; the suite measured at the same time as the previous version | done; 5478 falls from 1.8 to 0.97 s, 10116 from 0.91 to 0.58 s and 9709 from 0.42 to 0.23 s, and with the frontend the suite verifies 10,296 of 10,335, against 10,295, gaining 5478 and losing none, with the cases above 20 ms 1.23 times faster and the total time of integration falling from 44 to 38 s |
| 25 | all directories: `ℤ` as the coefficient ring. `K`, `Frac` and `Poly` lose the ring `R`, and `Model` keeps one, `ℤ` for `K` and `k` for the model of a tower; `PolyGcd` goes and the divisor over `ℤ` is called directly; `intGrindCommRing` gives Hex's programs the `grind` ring on `ℤ` that Mathlib's theorems use; `K n` has characteristic `0` without an assumption; the number fields as coefficient rings, `NumField/`, their instances in `ConstantFields/` and the `ℚ(i)` version of the frontend are removed, the last until stage 29 | the build over `ℤ` alone; the suite measured at the same time as the previous version, verifying as many | done; without `Bridge/` the code falls from 25,146 to 24,264 lines, with no `PolyGcd`, `NumField`, `NormalizedGCDMonoid` or `CharZero` assumption left, and binders of a ring only in six lemmas over any ring; with the frontend the suite verifies 10,296 of 10,335, as before, with the cases above 20 ms 1.05 times faster and the total time of integration falling from 39 to 38 s |
| 26 | `Modular/`, `Step/`: the coprimality test of `split` modulo a prime first: the values at the point reduced modulo `modPrime = 2³¹ − 1` and the resultant taken in Hex's `ZMod64 modPrime`, and the exact resultant when it is `0` | `coprimeAt_spec` from `resultant_ne_zero_of_mod`, by the reduction `ℤ → 𝔽_q`, `resultant_map_map` and Hex's resultant over `𝔽_q`; the suite measured at the same time as the previous version | done; 3733 falls from 6.5 s to 0.69 s to build and from 5.7 s to 78 ms to integrate, and with the frontend the suite verifies 10,297 of 10,335, against 10,296, gaining 3733 and losing none, with no timeout left |
| 27 | `Poly/`, `Field/`: the algebraic constant `α` of [Algebraic constants over `ℤ`](#algebraic-constants-over-ℤ): numerators reduced modulo `p` in `α`, denominators free of `α`, and the inverse from `res_α(n, p)` and its cofactor | the `Field` instance of `K` with `α` from its model, the field of fractions of `ℤ[x₁, …][α]/(p)`; without `α` the suite unchanged | in progress: `Alpha p` is part of the type of `K` (`Field/Alpha.lean`), with `p = 0` for no algebraic constant, which the frontends give by a scoped instance. With one, `α` is the last variable of `K n` for `n ≥ 1` and `K 0 = ℚ`, so a tower with `α` needs a constant variable for it, which its theorems take as the instance `AlphaFits p nc`, and the programs need none. The model is `KModel p n`, the field of fractions of the polynomials over `ℤ` modulo the kernel of `repEval`, which sends `α` to its root in `ℤ[α]` (`Field/Rep.lean`); tests of `0` and of equality reduce modulo `p` first, and `K`, `der`, `lift`, `split` and `K.val` are proved for every `p`. The inverse of a numerator with `α` is `den s / N` from the last entry of Hex's extended subresultant chain, checked modulo `p` (`Frac.toModel_inv`), so denominators are free of `α`; without `α` it is the swap as before, and measured at the same time as the version before it the suite verifies the same cases, in 34.9 s of integration against 35.7 s. Without `α` the suite verifies 10,301 of 10,335, as before, and measured at the same time as the version with `p = t` and `K 0 = ℚ(α)`, the integration time of the cases both verify falls from 74.6 to 62.7 s, with six jobs each |
| 28 | `Modular/`, `Step/`, `Specialize/`, `Constants/`, `Model/`: points and constants with `α`: the coprimality test with `α` at a root of `p` modulo a prime; natural roots with every variable but `α` at a point; the rows of `ℚ(γ₁, …, γₘ)(α)` by coordinates in `1, α, …, α^{e−1}`; `K.val` with `α` at a root of `p` in `k` | `coprimeAt_spec`, `resNatRoots_mem` and the laws of the rows with `α`, `K.val` a ring map | done: the rows by coordinates in `K 1 = ℚ(α)` (`ratRows`, `K.coords_rows_iff`), and `K.val` with `α` at its value in `k`. With `α`, `coprimeAt` sends `α` to a root of `p` modulo `modPrime` or one of the seven primes below it, found by Cantor–Zassenhaus over `𝔽_q` and checked (`rootMod`, `alphaCoprimeAt_spec`); measured on `t² + 1`, a call takes 38 µs against 2.5 µs without `α`, most of it finding the root again. `K.valueNewest` has no value when the newest variable is `α`, so `resNatRoots` stops at `K 1 = ℚ(α)`: every other variable at two points, the gcd of the two resultants over `ℚ(α)` and its natural roots there (`natRootsAbove`, `natRootsAbove_mem`); on eleven cases with and without `α` it finds the natural roots of the exact resultant, and on a cubic in `θ` over `ℚ(γ)(i)(x)` it takes 1.4 ms a call against 2.0 ms for the exact resultant. Without `α` the points stop at `K 0` as before, and measured at the same time as the version before it the suite verifies the same 10,301 cases, in 33.4 s of integration against 33.6 s |
| 29 | [`RischExpLogFrontend/`](../RischExpLogFrontend/README.md): `I` and the radicals of rationals as `α`, the radicals of one base as powers of one root, and the irreducibility of `p` checked; one version over `ℤ` for every constant field | its completeness theorem for `ℚ(γ₁, …, γₘ)(α)`, which gives back `gaussian_complete`; the cases that verify over `ℚ`, multiplied by `1 + i`, measured against `ℚ`; 1915, 6363, 7293, 9827 and 10002, with radicals of one rational base, verified | done: `alphaCheck` in the frontend's `Constants/AlphaCheck.lean` checks `p` monic and irreducible by Hex's Berlekamp–Zassenhaus factorization, proved correct, and gives `Alpha p` (`Alpha.ofCheck`); it takes 16 µs for `t² + 1` and 124 µs for `t¹² − 3`, and rejects `t⁴ + 4` and `t⁶ − 64`. The frontend's towers, their values, its rules and `constExpr` hold for any `p`, with values at the points that send `α` to a root of `p` (`AlphaAt`, through `RepRing.evalAt`), and `constExpr` writes a constant of `K 1 = ℚ(α)` by its coordinates. Each attempt of the frontend picks its `p`: `t² + 1` when `I` is among its atoms, `Alpha` from the fourth cyclotomic polynomial, with `I` moved to the last variable in the tower of the integrand, and `0` otherwise; `runCase_sound` holds for any `p` of an attempt, at the root `i`; the constant tower and the grades take `I` as an indeterminate. Measured at the same time as the version before it, the suite verifies the same 10,301 cases with the same lines, in 33.5 s of integration for both, six jobs each. The 4,658 cases that verify over `ℚ`, multiplied by `1 + i`, verify over `ℚ(i)` but for 5478, which times out integrating, against 0.66 s over `ℚ`: building takes 14.0 s against 5.3 s and integrating 27.4 s against 14.9 s, with medians of 5 ms against 2 ms and 99th percentiles of 74 ms against 36 ms; 5478 inverts in `gcdMod` leading coefficients `a + bα` of growing size, each by the norm `a² + b²`. The radicals of a positive rational `c = n/d`, not a perfect power, are written `r αᵏ` with `r` rational and `α = d c^{1/Q}`, the frontend's atom `Atom.root`, a root of `t^Q − n d^{Q−1}`, where `Q` is the common denominator of their exponents in `c`; a radical `β^q` is checked by its `N`-th power in `ℚ`, for `N = Q den q`, as equal positive reals with equal powers are equal (`radicalCheck_spec`, `radical_spec`). An attempt takes the first algebraic atom: `I` gives `t² + 1`, and a radical `t^Q − n d^{Q−1}` when `alphaCheck` passes, and stops out of scope when it does not (`alphaEnd`, `atomsAlpha_root`); radicals of several bases are out of scope, and a radical, being algebraic, has no grade. Measured at the same time as the version before it, the suite verifies 10,307 cases, losing none: 1915, 6363, 7293, 9827 and 10002, each built and integrated in at most 20 ms, and 7244, by two log rules; of the other 17 cases out of scope before, 4200, with radicals of `2` and `3`, stays out of scope and 16, with radicals of functions, are rejected. The times are the same, 33.9 s against 33.5 s of integration and 14.5 s of building for both, and the executable grows from 109 MB to 116 MB, linking the factorization theory of `alphaCheck`. The grades leave `α`, the first algebraic atom, out: after `nonelementary`, `runCase_nonelementary` gives `α` at a root of `p`, monic and irreducible (`AtomsAlpha`), and by Schanuel's conjecture the algebraic independence of the values of the other atoms over the algebraic numbers, so over `ℚ(α)` (`AlgebraicIndependent.extendScalars`); an argument written with `α` fails its check, another algebraic atom has no grade, and a first algebraic atom that cannot be `α` stops the case. The frontend's completeness, `transcendental_complete`, holds for any `p` that fits, and over `ℚ(i)` it is `Tower.integrate_complete_gaussian`, with `Tower.integrate_sound_gaussian`. `√2 exp(x²)`, `i exp(x²)` and `π √2 exp(x²)` are `nonelementary`, and `√2 i exp(x²)` is rejected. Measured at the same time as the version before it, on a loaded machine, the suite gives the same statuses and times, 60.7 s against 60.8 s of integration; only the grades of the six radical cases change: 7293 has Schanuel, and the other five, with `α` alone, have nothing to grade |
| 30 | `Constants/`, `Solve/`, all directories: the rows of the constants as `ratRows`, a function of their representation, in place of the class `RationalRelations`, since `ℚ(γ₁, …, γₘ)` as `K m` is the one constant field from stage 25 | its law proved after `constRows_spec`; no instance argument for the constants; RischExpLog, the frontend and `rischexplog-integral` built with no warning | done; `ratRows` follows `constRows` in `Solve/Program`, with `natValue` and `natRoots`, and `ratRows_length`, `ratRows_iff` and `ratRows_iff_field` follow `constRows_spec` in `Solve/Proof`, with what `natValue` and `natRoots` find; `Constants/` keeps the arithmetic over `ℚ` and `K.toRat`, and `ConstantFields/` the theorems with the check of a tower. `RationalRelations` and `LawfulRationalRelations` go, with their 142 instance arguments here and in the frontend, and the frontend's 10 omits of them. The programs compute the same rows |

Compiled timings in `K n` at stage 1, in microseconds per operation. The tower is
`x, eˣ, log x`. `f` and `g` are a quadratic over a quadratic and a quartic over a cubic in
all the generators.

| Height | `f + g` | `f · g` | `g⁻¹` | `D f` | `D² g` | `split g` |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 15 | 25 | 0.5 | 45 | 128 | 96 |
| 2 | 66 | 90 | 0.6 | 137 | 757 | 1,149 |
| 3 | 150 | 585 | 0.8 | 572 | 22,168 | 5,478 |

### Algebraic constants over `ℤ`

Stages 26 to 29 add an algebraic constant over `ℤ`, in place of the number fields as coefficient
rings that stage 25 removed. On the 4,719 cases that verify over `ℚ`, each multiplied by
`1 + i`, a prototype measured the two at the same time. Over `NumField (t² + 1)` they verified
4,695, in 9.2 times the integration time of `ℚ`. Over `ℤ`, with `i` a constant variable, they
verified 4,705, in 1.4 times. The number field spent its time in common divisors without a fast
path and in its rational arithmetic.

* **Constants.** `ℚ(γ₁, …, γₘ)(α)`: the transcendental atoms as before, and at most one
  algebraic constant `α`, the last constant variable, with derivative `0`. It is an algebraic
  integer that generates the algebraic numbers of the integrand, with a monic irreducible
  minimal polynomial `p ∈ ℤ[t]` of degree `e`, part of the type of `K`. `Alpha p`, a class in
  `Prop` with `p` an `outParam`, says that `p` is monic and irreducible; `K n` takes it, and finds
  `p` from the instance. The frontend proves it for `t² + 1`, the fourth cyclotomic
  polynomial, and otherwise by a checked test. Without `α`, `p = 0`
  (`Alpha.none`). With `α`, it is the last variable of `K n` for `n ≥ 1`, and `K 0 = ℚ` in both
  cases; a tower with `α` over `K nc` needs `nc ≥ 1`, which its theorems take as the instance
  `AlphaFits p nc`.
* **Representation.** A numerator is reduced modulo `p` in `α`, to degree below `e`, which takes
  no division since `p` is monic. A denominator is free of `α`. Cross multiplication still
  decides equality, and a common divisor over `ℤ`, with `α` one more variable, still cancels,
  since it divides a denominator free of `α`.
* **Inverses.** `(n / d)⁻¹ = d s / N`, with `N = ± res_α(n, p)` free of `α` and `s n + t p = N`,
  from the last entry of Hex's extended subresultant chain in `α` over the other variables
  (`invCofactor`). For `e = 2`, `s` is the conjugate of `n`. The scalar divisions of the chain are
  `Poly.exactDiv`, whose exactness is not proved, so `inv` checks `N ≠ 0` and `s n ≡ N` modulo `p`,
  and otherwise takes `d / n`; the law needs only the check. The operands grow with `N`, so inverses
  are the cost: measured for `e = 2`, the prototype was slower than the number field in one case of
  4,695, where extended Euclid inverts at every step.
* **Laws.** The model of `K` is the field of fractions of `ℤ[x₁, …][α]/(p)`, a domain for an
  irreducible `p`. Reduction is the identity there, and `s n = N` holds there.
* **Points.** No value at a point sets `α` to an integer, which would not respect
  `p(α) = 0`. The coprimality test of `split` reduces modulo a prime `q < 2³¹` at which `p` has a
  root `r`, found by Cantor–Zassenhaus over `𝔽_q`, sends `α` to `r` and the other variables to
  the point, and takes the resultant in `ZMod64 q`. The natural roots of weak normalization set
  every other variable, the `γ`s included, and stop at `K 1 = ℚ(α)`.
* **Rows.** One row per monomial in the `γ`s times `αʲ`, `j < e`: the coordinates of the reduced
  numerator over its denominator, read in `ℚ`. Going down the constant variables, `split`
  stops at `α`, which is read by coordinates.
* **Model constants.** `K.val k` sends `α` to a root of `p` in `k`.
* **Frontend.** `I` and the radicals of rationals become `α`. The radicals of the rational powers
  of one base `c > 1`, not a perfect power, with denominator `d`, are the products `r αᵏ` with
  `r` rational and `α = d c^{1/Q}`, an algebraic integer, and `p = t^Q − d^Q c`. The grades leave
  `α` out: the values of the other atoms, algebraically independent over `ℚ` by Schanuel's
  conjecture, are so over the algebraic numbers, so the constants of a tower are the actual ones.

## Conventions

* Lean 4 with the module system: `module`, `public import`, `@[expose] public section`.
* No `sorry`, `axiom`, `native_decide` or `set_option`, and no warnings.
* Lines of at most 100 characters. Every definition and main theorem has a docstring.
* Sections declare only the variables that their theorems use, each instance from the first
  theorem that needs it on, so no theorem needs `omit`.
* Tests are small and fast: one case per run with a hard time limit. A small case that takes
  more than a second is profiled, not waited for.
* A module is built by name. Benchmark answers are checked exactly by differentiating.
