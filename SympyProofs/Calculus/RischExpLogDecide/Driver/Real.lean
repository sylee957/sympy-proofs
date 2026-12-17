module

public import SympyProofs.Calculus.RischExpLogDecide.Driver.Keeps
public import SympyProofs.Calculus.RischExpLogDecide.Germs.Tower
public import SympyProofs.Calculus.RischExpLogDecide.Independence.Schanuel

/-! Real near the point, and the attempts with the oracle `realNear`.

* **The zero test** (`attemptsAt_zero_iff`). With Schanuel's conjecture, the attempts from an
  integrand `g` regular at `t` end in a last attempt whose integrand is `0` in its tower exactly
  when `g` is `0` near `t`. On a neighborhood of `t` the integrand of the last attempt has the
  values of `g`, so `0` gives `0`. The other way, the atoms are algebraically independent, the
  model of the tower over `ℂ` maps into `𝓜 t`, and the germ of `g` at `t` is the image of the
  integrand in the tower, so it is `0` only when the integrand is.
* **The oracle is right** (`realNear_ok`). By induction on the depth: `a − ā`, with the
  conjugate that `conjE` writes, is `0` near `t` exactly when `a` is real near `t`.
* **The point** (`decide_valid`, `decide_notRegular`). With Schanuel's conjecture, after
  `elementary` or `nonelementary` the integrand of the last attempt is regular at the point, and
  after `not regular` the input is not regular there. -/

@[expose] public section

namespace SympyProofs.Calculus.RischExpLogDecide

open SympyProofs.Calculus.RischExpLog Filter Topology

variable {pα : Hex.DensePoly ℤ} [Alpha pα]

/-- **The zero test.** With Schanuel's conjecture and an oracle that is right at `t`, the attempts
at `t` from `g`, regular at `t`, end in a last attempt whose integrand is `0` in its tower exactly
when `g` is `0` near `t`. -/
theorem attemptsAt_zero_iff (hS : SchanuelConjecture) {real : Expr → Option Bool} {t : ℚ}
    {p fuel : ℕ} (hreal : RealOK real t) {g : Expr} (hg : g.Regular t) {ls : List String}
    {c : Final pα} (h : attemptsAt real t p fuel [] g = (ls, .final pα c)) :
    c.f = 0 ↔ ∀ᶠ s in 𝓝 (t : ℝ), g.val s = 0 := by
  obtain ⟨-, hreg, hpass, hbuild⟩ := attemptsAt_final hS hreal hg h
  obtain ⟨rs', -, hrs, hkeep⟩ := attemptsAt_keeps hS hreal hg h
  set U := connectedComponentIn {s | g.Regular s ∧ ∀ l ∈ rs', l.2.Regular s} (t : ℝ)
  have hUo : IsOpen U := (isOpen_setOf_rules g rs').connectedComponentIn
  have htU : (t : ℝ) ∈ U := mem_connectedComponentIn ⟨hg, hrs⟩
  have hk := hkeep U hUo isPreconnected_connectedComponentIn htU fun s hs =>
    connectedComponentIn_subset _ _ hs
  obtain ⟨hb, hev, hgens⟩ := build_steps hbuild
  have hA : AtomsOK pα c.A := pass_atoms hreg hpass
  have hval : ∀ s ∈ U, HasValue (pointOf (c.b.gens ++ [Expr.x] ++ c.A) s) c.f (g.val s) :=
    fun s hs => (hk s hs).2 ▸ evalIn_hasValue c.A hb.length (hA.alpha s) c.e hev (hk s hs).1
  constructor
  · intro hf
    filter_upwards [hUo.mem_nhds htU] with s hs
    exact (hval s hs).unique (hf ▸ hasValue_zero (pointOf_alpha hb.length (hA.alpha s)))
  intro hz
  have hind := atoms_independent hS hreg hpass
  let _ : Algebra (K c.A.length) ℂ := (K.evalAt hind).toAlgebra
  have hatom : ∀ (j : ℕ) (hj : j < c.A.length) (s : ℝ),
      c.A[j].val s = algebraMap (K c.A.length) ℂ (K.gen ⟨j, hj⟩) := by
    intro j hj s
    rw [RingHom.algebraMap_toAlgebra, K.evalAt_gen]
    exact Expr.val_eq_of_hasX _ (hA.const _ (List.getElem_mem hj)).1 s 0
  have hgreg : ∀ s ∈ U, ∀ g' ∈ c.b.gens, g'.Regular s := fun s hs g' hg' =>
    (hgens g' hg').2 s (hk s hs).1
  obtain ⟨φ, hφ⟩ := hb.exists_germMap hA.alpha hatom hUo htU (build_admissible_check hbuild) hgreg
  have hU' : ∀ᶠ s in 𝓝[≠] (t : ℝ), s ∈ U := nhdsWithin_le_nhds (hUo.mem_nhds htU)
  have h0 : Mero.val (t : ℝ) (φ (K.val ℂ c.f)) = (fun _ => 0 : ℝ → ℂ) :=
    hb.germMap_val hatom hφ ((hU'.and (nhdsWithin_le_nhds hz)).mono fun s hs =>
      hs.2 ▸ hval s hs.1)
  have h1 : φ (K.val ℂ c.f) = 0 := Mero.val_injective (h0.trans (by rw [map_zero]; rfl))
  exact K.val_injective ℂ ((map_eq_zero_iff φ φ.injective).1 h1 |>.trans (map_zero _).symm)

/-- **The oracle is right.** With Schanuel's conjecture, `realNear` at every depth is right at
`x₀`. -/
theorem realNear_ok (hS : SchanuelConjecture) (x₀ : ℚ) (p : ℕ) :
    ∀ d, RealOK (realNear d x₀ p) x₀
  | 0 => fun a => ⟨by simp [realNear], by simp [realNear]⟩
  | d + 1 => by
    intro a
    have ih := realNear_ok hS x₀ p d
    have hc := Consts.make_valid p
    cases hcg : (Expr.add a (.neg (a.conjE (Consts.make p) x₀ p))).certify (Consts.make p) x₀ p
        (realNear d x₀ p) with
    | error f =>
      have h : realNear (d + 1) x₀ p a = none := by simp [realNear, hcg]
      exact ⟨by simp [h], by simp [h]⟩
    | ok r =>
      obtain ⟨hgr, -, -⟩ := Expr.certify_spec hS hc ih _ hcg
      obtain ⟨ra, ha, -⟩ := Expr.bind_eq_ok hcg
      obtain ⟨-, -, hac⟩ := Expr.certify_spec hS hc ih a ha
      cases hat : (attemptsAt (realNear d x₀ p) x₀ p 16 []
          (Expr.add a (.neg (a.conjE (Consts.make p) x₀ p)))).2
      case final pα _ cf =>
        have h : realNear (d + 1) x₀ p a = some (Decidable.decide (cf.f = 0)) := by
          simp [realNear, hcg, hat]
        have hz := attemptsAt_zero_iff hS ih hgr (Prod.ext rfl hat :
          attemptsAt (realNear d x₀ p) x₀ p 16 [] (Expr.add a (.neg (a.conjE (Consts.make p) x₀ p)))
            = (_, .final pα cf))
        rw [h]
        refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
        · have hf : cf.f = 0 := by simpa using h1
          filter_upwards [hz.1 hf, hac] with s hs hs'
          exact im_eq_zero_of_sub_conj hs'.1 hs
        · have hf : cf.f ≠ 0 := by simpa using h1
          refine hf (hz.2 ?_)
          filter_upwards [h2, hac] with s hs hs'
          simp only [Expr.val, hs'.1, Complex.conj_eq_iff_im.2 hs, add_neg_cancel]
      all_goals
        have h : realNear (d + 1) x₀ p a = none := by simp [realNear, hcg, hat]
        exact ⟨by simp [h], by simp [h]⟩

/-- With Schanuel's conjecture, the attempts at the precisions `ps` end in a valid last attempt
at `x₀`. -/
theorem attemptsFrom_final (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} :
    ∀ {reason : String} {ps : List ℕ} {c : Final pα},
    (attemptsFrom e x₀ reason ps).2 = .final pα c → c.x₀ = x₀ ∧ c.Valid
  | _, [], _, h => by simp [attemptsFrom] at h
  | _, p :: ps, c, h => by
    unfold attemptsFrom at h
    split at h
    · simp at h
    · simp at h
    · exact attemptsFrom_final hS h
    · rename_i r hc
      split at h
      · exact attemptsFrom_final hS h
      · rename_i ls' r' _ hr
        have h2 : r' = .final pα c := h
        subst h2
        have hreal := realNear_ok hS x₀ p realDepth
        exact attemptsAt_final hS hreal
          (Expr.certify_spec hS (Consts.make_valid p) hreal e hc).1 hr

/-- With Schanuel's conjecture, after `not regular` the attempts at the precisions `ps` are from
an integrand that is not regular at `x₀`. -/
theorem attemptsFrom_notRegular (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {a : Expr}
    {b : Bool} : ∀ {reason : String} {ps : List ℕ},
    (attemptsFrom e x₀ reason ps).2 = .notRegular a b → ¬ e.Regular x₀
  | _, [], h => by simp [attemptsFrom] at h
  | _, p :: ps, h => by
    unfold attemptsFrom at h
    split at h
    · rename_i a' hc
      exact Expr.certify_zero e hc
    · rename_i a' hc
      exact Expr.certify_cut hS (Consts.make_valid p) (realNear_ok hS x₀ p realDepth) e hc
    · exact attemptsFrom_notRegular hS h
    · split at h
      · exact attemptsFrom_notRegular hS h
      · rename_i ls' r _ hr
        have h2 : r = .notRegular a b := h
        subst h2
        exact absurd (congrArg Prod.snd hr) attemptsAt_ne_notRegular

/-- With Schanuel's conjecture, the attempts end in a valid last attempt at the point. -/
theorem attempts_final (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (attempts e x₀).2 = .final pα c) : c.Valid ∧ c.x₀ = x₀ :=
  (attemptsFrom_final hS h).symm

/-- **The last attempt is valid**, with Schanuel's conjecture, after `elementary` or
`nonelementary`, and at the given point. -/
theorem decide_valid (hS : SchanuelConjecture) {e : Expr} {x₀ : ℚ} {c : Final pα}
    (h : (∃ G, decide e x₀ = .elementary pα c G) ∨ decide e x₀ = .nonelementary pα c) :
    c.Valid ∧ c.x₀ = x₀ := by
  rcases h with ⟨G, h⟩ | h
  · exact attempts_final hS (decide_elementary h).1
  · exact attempts_final hS (decide_nonelementary h).1

/-- **Not regular.** With Schanuel's conjecture, after `not regular` the input is not regular at
the point: a divisor, base of a negative power or argument of a logarithm is `0` there, or a
logarithm is on the cut, with an argument that is real and negative at the point and not real
near it. -/
theorem decide_notRegular (hS : SchanuelConjecture) {e a : Expr} {x₀ : ℚ} {b : Bool}
    (h : decide e x₀ = .notRegular a b) : ¬ e.Regular x₀ := fun he =>
  attemptsFrom_notRegular hS (decide_notRegular_attempts h) (Expr.regular_pairIPi he)

end SympyProofs.Calculus.RischExpLogDecide
