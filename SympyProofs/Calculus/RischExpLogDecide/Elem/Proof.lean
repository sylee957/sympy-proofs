module

public import SympyProofs.Calculus.RischExpLogDecide.Expr.Program
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.FieldTheory.Differential.Basic

/-! Elementary terms and their symbolic derivative.

* `Elem k` is the language of elementary terms with constants in `k`: `x`, constants, `+`, `*`,
  `−`, `⁻¹`, `exp`, `log` and `root d G`, a root `r` of `G₀ + G₁ r + ⋯ + G_d rᵈ`.
* `Elem.deriv` is the symbolic derivative, by the rules of differentiation, with
  `r′ = −(Σᵢ Gᵢ′ rⁱ) · (Σᵢ i Gᵢ rⁱ⁻¹)⁻¹` for a root.
* A term has values in a differential field `E` given by a valuation `ρ` of its exponentials,
  logarithms and roots: `Elem.eval` computes the value, and `Elem.Valid` says that `ρ` solves
  their equations, `θ′ = h′ θ`, `θ′ = h′ / h` and a simple root, with every inverse of a nonzero
  value. Equal subterms have equal values, as the valuation is a function of the term.
* `Elem.valid_deriv`: the symbolic derivative is valid under a valid valuation, and its value is
  the derivative of the value.
* `Expr.toElem` reads an expression as a term, with constants for `I` and `π`, and
  `Expr.toElemAt` with the constants of its atoms.
* **A valuation by values** (`Elem.valOf`): an exponential or a logarithm whose argument has the
  value of the argument of a generator of its kind has the value of that generator. When the
  generators solve their equations and those of one kind have distinct arguments
  (`GenVals.Spec`), it is valid for the exponentials and logarithms of generators. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open Differential Finset

/-- An elementary term in `x` with constants in `k`. -/
inductive Elem (k : Type) where
  /-- The variable. -/
  | x
  /-- A constant. -/
  | const (c : k)
  /-- A sum. -/
  | add (G H : Elem k)
  /-- A product. -/
  | mul (G H : Elem k)
  /-- A negation. -/
  | neg (G : Elem k)
  /-- An inverse. -/
  | inv (G : Elem k)
  /-- An exponential. -/
  | exp (G : Elem k)
  /-- A logarithm. -/
  | log (G : Elem k)
  /-- A root `r` of `G₀ + G₁ r + ⋯ + G_d rᵈ`. -/
  | root (d : ℕ) (G : Fin (d + 1) → Elem k)

namespace Elem

variable {k : Type} [Field k]

/-- `Gⁿ` as a product. -/
def npow (G : Elem k) : ℕ → Elem k
  | 0 => const 1
  | n + 1 => mul (G.npow n) G

/-- The sum of a list of terms. -/
def sum : List (Elem k) → Elem k
  | [] => const 0
  | G :: Gs => add G (sum Gs)

/-- The product of a list of terms. -/
def prod : List (Elem k) → Elem k
  | [] => const 1
  | G :: Gs => mul G (prod Gs)

/-- `Σᵢ Gᵢ rⁱ`. -/
def poly {d : ℕ} (G : Fin (d + 1) → Elem k) (r : Elem k) : Elem k :=
  sum (List.ofFn fun i => mul (G i) (r.npow i))

/-- `Σᵢ i Gᵢ rⁱ⁻¹`, the derivative of `Σᵢ Gᵢ rⁱ` in `r`. -/
def polyDeriv {d : ℕ} (G : Fin (d + 1) → Elem k) (r : Elem k) : Elem k :=
  sum (List.ofFn fun i => mul (const ((i : ℕ) : k)) (mul (G i) (r.npow ((i : ℕ) - 1))))

/-- The symbolic derivative, by the rules of differentiation. -/
def deriv : Elem k → Elem k
  | x => const 1
  | const _ => const 0
  | add G H => add G.deriv H.deriv
  | mul G H => add (mul G.deriv H) (mul G H.deriv)
  | neg G => neg G.deriv
  | inv G => neg (mul G.deriv (inv (mul G G)))
  | exp G => mul G.deriv (exp G)
  | log G => mul G.deriv (inv G)
  | root d G => neg (mul (poly (fun i => (G i).deriv) (root d G)) (inv (polyDeriv G (root d G))))
termination_by structural G => G

section Eval

variable {E : Type} [CommRing E] [Inv E]

/-- The value of a term in `E`, a commutative ring with an inverse such as a field or the
functions `ℝ → ℂ`: `ι` maps the constants, `ξ` is the value of `x`, and the valuation `ρ` gives
the values of the exponentials, logarithms and roots. -/
def eval (ι : k →+* E) (ξ : E) (ρ : Elem k → E) : Elem k → E
  | x => ξ
  | const c => ι c
  | add G H => G.eval ι ξ ρ + H.eval ι ξ ρ
  | mul G H => G.eval ι ξ ρ * H.eval ι ξ ρ
  | neg G => -G.eval ι ξ ρ
  | inv G => (G.eval ι ξ ρ)⁻¹
  | exp G => ρ (exp G)
  | log G => ρ (log G)
  | root d G => ρ (root d G)
termination_by structural G => G

variable {ι : k →+* E} {ξ : E} {ρ : Elem k → E}

theorem eval_npow (G : Elem k) : ∀ n, (G.npow n).eval ι ξ ρ = G.eval ι ξ ρ ^ n
  | 0 => by simp [npow, eval]
  | n + 1 => by rw [npow, eval, eval_npow G n, pow_succ]

theorem eval_sum : ∀ L : List (Elem k), (sum L).eval ι ξ ρ = (L.map (eval ι ξ ρ)).sum
  | [] => by simp [sum, eval]
  | G :: Gs => by rw [sum, eval, eval_sum Gs, List.map_cons, List.sum_cons]

theorem eval_prod : ∀ L : List (Elem k), (prod L).eval ι ξ ρ = (L.map (eval ι ξ ρ)).prod
  | [] => by simp [prod, eval]
  | G :: Gs => by rw [prod, eval, eval_prod Gs, List.map_cons, List.prod_cons]

theorem eval_poly {d : ℕ} (G : Fin (d + 1) → Elem k) (r : Elem k) :
    (poly G r).eval ι ξ ρ = ∑ i : Fin (d + 1), (G i).eval ι ξ ρ * r.eval ι ξ ρ ^ (i : ℕ) := by
  rw [poly, eval_sum, List.map_ofFn, List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, eval, eval_npow]

theorem eval_polyDeriv {d : ℕ} (G : Fin (d + 1) → Elem k) (r : Elem k) :
    (polyDeriv G r).eval ι ξ ρ =
      ∑ i : Fin (d + 1), ((i : ℕ) : E) * (G i).eval ι ξ ρ * r.eval ι ξ ρ ^ ((i : ℕ) - 1) := by
  rw [polyDeriv, eval_sum, List.map_ofFn, List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, eval, eval_npow, map_natCast, mul_assoc]

end Eval

variable {E : Type} [Field E] [Differential E]

/-- The valuation `ρ` is valid for the term: every inverse is of a nonzero value, every
exponential `θ` of `h` is nonzero with `θ′ = h′ θ`, every logarithm `θ` of `h` has `h ≠ 0` and
`θ′ = h′ / h`, and every root is a simple root of its polynomial. -/
def Valid (ι : k →+* E) (ξ : E) (ρ : Elem k → E) : Elem k → Prop
  | x => True
  | const _ => True
  | add G H => G.Valid ι ξ ρ ∧ H.Valid ι ξ ρ
  | mul G H => G.Valid ι ξ ρ ∧ H.Valid ι ξ ρ
  | neg G => G.Valid ι ξ ρ
  | inv G => G.Valid ι ξ ρ ∧ G.eval ι ξ ρ ≠ 0
  | exp G => G.Valid ι ξ ρ ∧ ρ (exp G) ≠ 0 ∧ (ρ (exp G))′ = (G.eval ι ξ ρ)′ * ρ (exp G)
  | log G => G.Valid ι ξ ρ ∧ G.eval ι ξ ρ ≠ 0 ∧ (ρ (log G))′ = (G.eval ι ξ ρ)′ / G.eval ι ξ ρ
  | root d G => (∀ i, (G i).Valid ι ξ ρ) ∧
      ∑ i : Fin (d + 1), (G i).eval ι ξ ρ * ρ (root d G) ^ (i : ℕ) = 0 ∧
      ∑ i : Fin (d + 1), ((i : ℕ) : E) * (G i).eval ι ξ ρ * ρ (root d G) ^ ((i : ℕ) - 1) ≠ 0
termination_by structural G => G

variable {ι : k →+* E} {ξ : E} {ρ : Elem k → E}

theorem valid_npow {G : Elem k} (hG : G.Valid ι ξ ρ) : ∀ n, (G.npow n).Valid ι ξ ρ
  | 0 => trivial
  | n + 1 => ⟨valid_npow hG n, hG⟩

theorem valid_sum : ∀ {L : List (Elem k)}, (∀ G ∈ L, G.Valid ι ξ ρ) → (sum L).Valid ι ξ ρ
  | [], _ => trivial
  | G :: _, h => ⟨h G List.mem_cons_self, valid_sum fun H hH => h H (List.mem_cons_of_mem G hH)⟩

theorem valid_prod : ∀ {L : List (Elem k)}, (∀ G ∈ L, G.Valid ι ξ ρ) → (prod L).Valid ι ξ ρ
  | [], _ => trivial
  | G :: _, h => ⟨h G List.mem_cons_self, valid_prod fun H hH => h H (List.mem_cons_of_mem G hH)⟩

theorem valid_poly {d : ℕ} {G : Fin (d + 1) → Elem k} {r : Elem k}
    (hG : ∀ i, (G i).Valid ι ξ ρ) (hr : r.Valid ι ξ ρ) : (poly G r).Valid ι ξ ρ :=
  valid_sum fun H hH => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hH
    exact ⟨hG i, valid_npow hr _⟩

theorem valid_polyDeriv {d : ℕ} {G : Fin (d + 1) → Elem k} {r : Elem k}
    (hG : ∀ i, (G i).Valid ι ξ ρ) (hr : r.Valid ι ξ ρ) : (polyDeriv G r).Valid ι ξ ρ :=
  valid_sum fun H hH => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hH
    exact ⟨trivial, hG i, valid_npow hr _⟩

/-- The derivative of `Σᵢ gᵢ rⁱ` is `Σᵢ gᵢ′ rⁱ + (Σᵢ i gᵢ rⁱ⁻¹) r′`. -/
theorem deriv_sum_mul_pow {d : ℕ} (g : Fin (d + 1) → E) (r : E) :
    (∑ i : Fin (d + 1), g i * r ^ (i : ℕ))′ = ∑ i : Fin (d + 1), (g i)′ * r ^ (i : ℕ) +
      (∑ i : Fin (d + 1), ((i : ℕ) : E) * g i * r ^ ((i : ℕ) - 1)) * r′ := by
  rw [map_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    nsmul_eq_mul]
  ring

/-- **The symbolic derivative.** Under a valid valuation, with constants of derivative `0` and
`ξ′ = 1`, the valuation is valid for `G.deriv`, and the value of `G.deriv` is the derivative of
the value of `G`. -/
theorem valid_deriv (hι : ∀ c, (ι c)′ = 0) (hξ : ξ′ = 1) (G : Elem k) (hG : G.Valid ι ξ ρ) :
    G.deriv.Valid ι ξ ρ ∧ G.deriv.eval ι ξ ρ = (G.eval ι ξ ρ)′ := by
  induction G with
  | x => exact ⟨trivial, by simp [deriv, eval, hξ]⟩
  | const c => exact ⟨trivial, by simp [deriv, eval, hι]⟩
  | add G H ihG ihH =>
    obtain ⟨hG1, hG2⟩ := ihG hG.1
    obtain ⟨hH1, hH2⟩ := ihH hG.2
    exact ⟨⟨hG1, hH1⟩, by simp only [deriv, eval, hG2, hH2, map_add]⟩
  | mul G H ihG ihH =>
    obtain ⟨hG1, hG2⟩ := ihG hG.1
    obtain ⟨hH1, hH2⟩ := ihH hG.2
    refine ⟨⟨⟨hG1, hG.2⟩, hG.1, hH1⟩, ?_⟩
    simp only [deriv, eval, hG2, hH2]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  | neg G ih =>
    obtain ⟨h1, h2⟩ := ih hG
    exact ⟨h1, by simp only [deriv, eval, h2, map_neg]⟩
  | inv G ih =>
    obtain ⟨h1, h2⟩ := ih hG.1
    refine ⟨⟨h1, ⟨hG.1, hG.1⟩, mul_ne_zero hG.2 hG.2⟩, ?_⟩
    simp only [deriv, eval, h2]
    rw [Derivation.leibniz_inv, smul_eq_mul]
    ring
  | exp G ih =>
    obtain ⟨h1, h2⟩ := ih hG.1
    refine ⟨⟨h1, hG⟩, ?_⟩
    simp only [deriv, eval, h2]
    exact hG.2.2.symm
  | log G ih =>
    obtain ⟨h1, h2⟩ := ih hG.1
    refine ⟨⟨h1, hG.1, hG.2.1⟩, ?_⟩
    simp only [deriv, eval, h2]
    rw [hG.2.2, div_eq_mul_inv]
  | root d G ih =>
    have hi := fun i => ih i (hG.1 i)
    have hpd : (polyDeriv G (root d G)).eval ι ξ ρ ≠ 0 := by
      rw [eval_polyDeriv]; exact hG.2.2
    refine ⟨⟨valid_poly (fun i => (hi i).1) hG, valid_polyDeriv hG.1 hG, hpd⟩, ?_⟩
    simp only [deriv, eval]
    rw [eval_poly, eval_polyDeriv]
    simp only [eval, fun i => (hi i).2]
    have h0 := deriv_sum_mul_pow (fun i => (G i).eval ι ξ ρ) (ρ (root d G))
    rw [hG.2.1, map_zero] at h0
    have hr : (∑ i : Fin (d + 1), ((i : ℕ) : E) * (G i).eval ι ξ ρ *
        ρ (root d G) ^ ((i : ℕ) - 1)) * (ρ (root d G))′ =
        -∑ i : Fin (d + 1), ((G i).eval ι ξ ρ)′ * ρ (root d G) ^ (i : ℕ) := by
      linear_combination -h0
    rw [← inv_mul_cancel_left₀ hG.2.2 (ρ (root d G))′, hr]
    ring

end Elem

namespace Elem

section Valuation

variable {k : Type} [Field k]

/-- Generators in `E`, for a valuation by values: exponentials and logarithms `θ j` of
`arg j`. -/
structure GenVals (E : Type) (n : ℕ) where
  /-- Whether generator `j` is an exponential. -/
  isExp : Fin n → Bool
  /-- The argument of generator `j`. -/
  arg : Fin n → E
  /-- The value of generator `j`. -/
  θ : Fin n → E

variable {E : Type} [Field E] {n : ℕ}

open Classical in
/-- **A valuation by values.** The value of a term with the operations of `E`: an exponential
or a logarithm of a term whose value is the argument of a generator of its kind has the value
of that generator, another logarithm the value `lg` of its argument, another exponential and a
root `0`. -/
noncomputable def valOf (ι : k →+* E) (ξ : E) (γ : GenVals E n) (lg : E → E) : Elem k → E
  | x => ξ
  | const c => ι c
  | add G H => G.valOf ι ξ γ lg + H.valOf ι ξ γ lg
  | mul G H => G.valOf ι ξ γ lg * H.valOf ι ξ γ lg
  | neg G => -G.valOf ι ξ γ lg
  | inv G => (G.valOf ι ξ γ lg)⁻¹
  | exp G =>
    if h : ∃ j, γ.isExp j = true ∧ γ.arg j = G.valOf ι ξ γ lg then γ.θ h.choose else 0
  | log G =>
    if h : ∃ j, γ.isExp j = false ∧ γ.arg j = G.valOf ι ξ γ lg then γ.θ h.choose
    else lg (G.valOf ι ξ γ lg)
  | root _ _ => 0
termination_by structural G => G

variable {ι : k →+* E} {ξ : E} {γ : GenVals E n} {lg : E → E}

/-- The value of a term under the valuation by values is its value by values. -/
theorem eval_valOf (G : Elem k) : G.eval ι ξ (valOf ι ξ γ lg) = G.valOf ι ξ γ lg := by
  induction G with
  | x | const _ | exp _ _ | log _ _ | root _ _ _ => simp only [eval, valOf]
  | add G H ihG ihH => simp only [eval, valOf, ihG, ihH]
  | mul G H ihG ihH => simp only [eval, valOf, ihG, ihH]
  | neg G ih => simp only [eval, valOf, ih]
  | inv G ih => simp only [eval, valOf, ih]

theorem valOf_npow (G : Elem k) : ∀ m, (G.npow m).valOf ι ξ γ lg = G.valOf ι ξ γ lg ^ m
  | 0 => by simp [npow, valOf]
  | m + 1 => by rw [npow, valOf, valOf_npow G m, pow_succ]

variable [Differential E]

/-- Generators that solve their equations: nonzero, with `θ′ = h′ θ` for an exponential of `h`
and `θ′ = h′ / h` for a logarithm, of a nonzero `h`; and distinct generators of one kind have
distinct arguments. -/
structure GenVals.Spec (γ : GenVals E n) : Prop where
  /-- Each generator is nonzero. -/
  ne_zero : ∀ j, γ.θ j ≠ 0
  /-- Its derivative. -/
  der : ∀ j, (γ.θ j)′ = if γ.isExp j then (γ.arg j)′ * γ.θ j else (γ.arg j)′ / γ.arg j
  /-- The argument of a logarithm is nonzero. -/
  arg_ne_zero : ∀ j, γ.isExp j = false → γ.arg j ≠ 0
  /-- Distinct generators of one kind have distinct arguments. -/
  unique : ∀ j j', γ.isExp j = γ.isExp j' → γ.arg j = γ.arg j' → j = j'

/-- An exponential of a term whose value is the argument of an exponential generator has the
value of that generator. -/
theorem valOf_exp (hγ : γ.Spec) {G : Elem k} {j : Fin n} (hE : γ.isExp j = true)
    (ha : γ.arg j = G.valOf ι ξ γ lg) : (exp G).valOf ι ξ γ lg = γ.θ j := by
  have h : ∃ j, γ.isExp j = true ∧ γ.arg j = G.valOf ι ξ γ lg := ⟨j, hE, ha⟩
  rw [valOf, dite_eq_left h]
  exact congrArg γ.θ (hγ.unique _ _ (h.choose_spec.1.trans hE.symm)
    (h.choose_spec.2.trans ha.symm))

/-- A logarithm of a term whose value is the argument of a logarithmic generator has the value
of that generator. -/
theorem valOf_log (hγ : γ.Spec) {G : Elem k} {j : Fin n} (hE : γ.isExp j = false)
    (ha : γ.arg j = G.valOf ι ξ γ lg) : (log G).valOf ι ξ γ lg = γ.θ j := by
  have h : ∃ j, γ.isExp j = false ∧ γ.arg j = G.valOf ι ξ γ lg := ⟨j, hE, ha⟩
  rw [valOf, dite_eq_left h]
  exact congrArg γ.θ (hγ.unique _ _ (h.choose_spec.1.trans hE.symm)
    (h.choose_spec.2.trans ha.symm))

/-- The valuation by values is valid for an exponential of a term whose value is the argument of
an exponential generator. -/
theorem valid_exp_valOf (hγ : γ.Spec) {G : Elem k} (hG : G.Valid ι ξ (valOf ι ξ γ lg))
    {j : Fin n} (hE : γ.isExp j = true) (ha : γ.arg j = G.valOf ι ξ γ lg) :
    (exp G).Valid ι ξ (valOf ι ξ γ lg) := by
  refine ⟨hG, ?_, ?_⟩
  · rw [valOf_exp hγ hE ha]
    exact hγ.ne_zero j
  · rw [valOf_exp hγ hE ha, eval_valOf, ← ha, hγ.der j, hE, ite_eq_left rfl]

/-- The valuation by values is valid for a logarithm of a term of nonzero value whose value is
the argument of a logarithmic generator, or has a logarithm `lg`. -/
theorem valid_log_valOf (hγ : γ.Spec) {G : Elem k} (hG : G.Valid ι ξ (valOf ι ξ γ lg))
    (h0 : G.valOf ι ξ γ lg ≠ 0)
    (hlg : (¬∃ j, γ.isExp j = false ∧ γ.arg j = G.valOf ι ξ γ lg) →
      (lg (G.valOf ι ξ γ lg))′ = (G.valOf ι ξ γ lg)′ / G.valOf ι ξ γ lg) :
    (log G).Valid ι ξ (valOf ι ξ γ lg) := by
  refine ⟨hG, by rwa [eval_valOf], ?_⟩
  rw [eval_valOf]
  by_cases h : ∃ j, γ.isExp j = false ∧ γ.arg j = G.valOf ι ξ γ lg
  · rw [valOf, dite_eq_left h, hγ.der, h.choose_spec.1, h.choose_spec.2]
    rfl
  · rw [valOf, dite_eq_right h]
    exact hlg h

end Valuation

end Elem

namespace Expr

/-- The expression as an elementary term, with the constants `i` for `I` and `p` for `π`. -/
def toElem {k : Type} [Field k] (i p : k) : Expr → Elem k
  | .x => .x
  | .rat q => .const q
  | .I => .const i
  | .pi => .const p
  | .add a b => .add (a.toElem i p) (b.toElem i p)
  | .mul a b => .mul (a.toElem i p) (b.toElem i p)
  | .neg a => .neg (a.toElem i p)
  | .inv a => .inv (a.toElem i p)
  | .pow a n =>
    if 0 ≤ n then (a.toElem i p).npow n.natAbs else .inv ((a.toElem i p).npow n.natAbs)
  | .exp a => .exp (a.toElem i p)
  | .log a => .log (a.toElem i p)

/-- The expression as an elementary term, with the constants that `atom` reads: an exponential,
a logarithm, `I` or `π` that `atom` reads is its constant, and `I` or `π` that it does not is
`0`. -/
def toElemAt {k : Type} [Field k] (atom : Expr → Option k) : Expr → Elem k
  | .x => .x
  | .rat q => .const q
  | .I => .const ((atom .I).getD 0)
  | .pi => .const ((atom .pi).getD 0)
  | .add a b => .add (a.toElemAt atom) (b.toElemAt atom)
  | .mul a b => .mul (a.toElemAt atom) (b.toElemAt atom)
  | .neg a => .neg (a.toElemAt atom)
  | .inv a => .inv (a.toElemAt atom)
  | .pow a n =>
    if 0 ≤ n then (a.toElemAt atom).npow n.natAbs else .inv ((a.toElemAt atom).npow n.natAbs)
  | .exp a =>
    match atom (.exp a) with
    | some c => .const c
    | none => .exp (a.toElemAt atom)
  | .log a =>
    match atom (.log a) with
    | some c => .const c
    | none => .log (a.toElemAt atom)

end Expr

end SympyProofs.Calculus.RischExpLogDecide
